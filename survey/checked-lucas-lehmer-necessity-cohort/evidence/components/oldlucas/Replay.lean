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
  peanis_table% "v n5
z
= 0 1
v n2
s 1
s 4
s 5
s 6
= 3 7
imp 2 8
v n0
+ 4 10
v n6
= 11 12
bot
imp 13 14
all 15
imp 16 14
v n3
s 18
+ 19 10
= 20 12
imp 21 14
all 22
imp 23 14
* 12 10
+ 25 18
= 26 7
imp 27 14
all 28
imp 29 14
imp 30 14
imp 24 31
imp 32 14
imp 17 33
imp 34 14
imp 9 35
imp 36 14
v n1
* 4 38
s 39
= 20 40
imp 41 14
all 42
imp 43 14
* 10 40
+ 45 18
= 3 46
imp 47 14
all 48
imp 49 14
imp 50 14
imp 44 51
imp 52 14
s 3
+ 54 10
= 55 1
imp 56 14
all 57
imp 58 14
s 38
+ 60 10
* 54 18
s 62
= 61 63
imp 64 14
all 65
imp 66 14
v n4
* 10 63
+ 69 38
= 68 70
imp 71 14
all 72
imp 73 14
imp 74 14
imp 67 75
imp 76 14
v n8
= 78 1
* 38 38
v n7
+ 80 81
= 10 82
imp 79 83
v n9
= 11 85
imp 86 14
all 87
imp 88 14
= 61 85
imp 90 14
all 91
imp 92 14
* 85 10
+ 94 38
* 3 3
+ 96 78
= 95 97
imp 98 14
all 99
imp 100 14
imp 101 14
imp 93 102
imp 103 14
imp 89 104
imp 105 14
imp 84 106
imp 107 14
s 19
* 109 68
s 110
= 61 111
imp 112 14
all 113
imp 114 14
* 10 111
+ 116 38
= 0 117
imp 118 14
all 119
imp 120 14
imp 121 14
imp 115 122
imp 123 14
imp 124 14
imp 108 125
imp 126 14
imp 127 14
all 128
imp 129 14
imp 77 130
imp 59 131
all 132
all 133
s 68
+ 135 10
= 136 40
imp 137 14
all 138
imp 139 14
+ 45 68
= 3 141
imp 142 14
all 143
imp 144 14
imp 145 14
imp 140 146
imp 147 14
imp 148 14
imp 134 149
imp 150 14
imp 151 14
imp 53 152
imp 153 14
imp 154 14
imp 37 155
imp 156 14
imp 157 14
all 158
imp 159 14
imp 160 14
all 161
imp 162 14
imp 163 14
all 164
imp 165 14
= 3 1
= 10 7
imp 167 168
= 11 18
imp 170 14
all 171
imp 172 14
= 61 18
imp 174 14
all 175
imp 176 14
* 18 10
+ 178 38
= 179 7
imp 180 14
all 181
imp 182 14
imp 183 14
imp 177 184
imp 185 14
imp 173 186
imp 187 14
imp 169 188
imp 189 14
imp 166 190
all 191
all 192
all 193
= 12 1
imp 195 8
= 11 81
imp 197 14
all 198
imp 199 14
= 20 81
imp 201 14
all 202
imp 203 14
* 81 10
+ 205 18
= 206 7
imp 207 14
all 208
imp 209 14
imp 210 14
imp 204 211
imp 212 14
imp 200 213
imp 214 14
imp 196 215
imp 216 14
s 81
= 55 218
imp 219 14
all 220
imp 221 14
= 85 1
+ 80 78
= 10 224
imp 223 225
v n10
= 11 227
imp 228 14
all 229
imp 230 14
= 61 227
imp 232 14
all 233
imp 234 14
* 227 10
+ 236 38
+ 96 85
= 237 238
imp 239 14
all 240
imp 241 14
imp 242 14
imp 235 243
imp 244 14
imp 231 245
imp 246 14
imp 226 247
imp 248 14
imp 249 125
imp 250 14
imp 251 14
all 252
imp 253 14
imp 77 254
imp 222 255
all 256
all 257
s 0
s 259
* 260 38
s 261
= 136 262
imp 263 14
all 264
imp 265 14
* 10 262
+ 267 68
= 3 268
imp 269 14
all 270
imp 271 14
imp 272 14
imp 266 273
imp 274 14
imp 275 14
imp 258 276
imp 277 14
imp 278 14
imp 53 279
imp 280 14
imp 281 14
imp 217 282
imp 283 14
imp 284 14
all 285
imp 286 14
imp 287 14
all 288
imp 289 14
imp 290 14
all 291
imp 292 14
= 81 1
imp 294 8
= 11 78
imp 296 14
all 297
imp 298 14
= 20 78
imp 300 14
all 301
imp 302 14
* 78 10
+ 304 18
= 305 7
imp 306 14
all 307
imp 308 14
imp 309 14
imp 303 310
imp 311 14
imp 299 312
imp 313 14
imp 295 314
imp 315 14
= 55 78
imp 317 14
all 318
imp 319 14
= 227 1
+ 80 85
= 10 322
imp 321 323
v n11
= 11 325
imp 326 14
all 327
imp 328 14
= 61 325
imp 330 14
all 331
imp 332 14
* 325 10
+ 334 38
+ 96 227
= 335 336
imp 337 14
all 338
imp 339 14
imp 340 14
imp 333 341
imp 342 14
imp 329 343
imp 344 14
imp 324 345
imp 346 14
imp 347 125
imp 348 14
imp 349 14
all 350
imp 351 14
imp 77 352
imp 320 353
all 354
all 355
s 12
* 357 38
s 358
= 136 359
imp 360 14
all 361
imp 362 14
* 10 359
+ 364 68
= 3 365
imp 366 14
all 367
imp 368 14
imp 369 14
imp 363 370
imp 371 14
imp 372 14
imp 356 373
imp 374 14
imp 375 14
imp 53 376
imp 377 14
imp 378 14
imp 316 379
imp 380 14
imp 381 14
all 382
imp 383 14
imp 384 14
all 385
imp 386 14
imp 387 14
all 388
imp 389 14
= 68 1
* 10 10
+ 392 18
= 38 393
imp 391 394
= 11 0
imp 396 14
all 397
imp 398 14
= 55 0
imp 400 14
all 401
imp 402 14
* 0 10
+ 404 3
+ 80 68
= 405 406
imp 407 14
all 408
imp 409 14
imp 410 14
imp 403 411
imp 412 14
imp 399 413
imp 414 14
imp 395 415
imp 416 14
imp 417 14
imp 390 418
imp 419 14
imp 420 14
all 421
imp 422 14
imp 293 423
all 424
all 425
all 426
all 427
= 404 68
imp 429 14
all 430
imp 431 14
+ 5 10
= 433 68
imp 434 14
all 435
imp 436 14
+ 5 3
= 438 18
imp 437 439
+ 68 10
= 441 5
imp 442 14
all 443
imp 444 14
imp 445 167
imp 446 14
imp 440 447
imp 448 14
= 18 1
+ 80 3
= 10 451
imp 450 452
= 11 68
imp 454 14
all 455
imp 456 14
= 61 68
imp 458 14
all 459
imp 460 14
* 68 10
+ 462 38
+ 96 18
= 463 464
imp 465 14
all 466
imp 467 14
imp 468 14
imp 461 469
imp 470 14
imp 457 471
imp 472 14
imp 453 473
imp 474 14
+ 3 5
* 12 38
+ 476 477
* 18 18
+ 479 25
= 478 480
imp 481 14
all 482
imp 483 14
imp 484 14
all 485
imp 486 14
imp 475 487
imp 449 488
imp 437 489
imp 432 490
all 491
all 492
all 493
all 494
all 495
* 0 0
+ 497 477
* 68 68
* 6 499
+ 4 500
+ 501 25
= 498 502
imp 503 14
all 504
imp 505 14
imp 506 14
all 507
imp 508 14
+ 497 500
+ 510 477
+ 18 25
= 511 512
imp 513 14
all 514
imp 515 14
imp 516 14
all 517
imp 518 14
* 0 68
* 68 0
+ 520 521
+ 522 477
+ 3 25
= 523 524
imp 525 14
all 526
imp 527 14
imp 528 14
all 529
imp 530 14
imp 531 14
imp 519 532
imp 533 14
* 5 18
+ 535 5
+ 536 477
* 5 0
* 538 538
+ 539 25
= 537 540
imp 541 14
all 542
imp 543 14
imp 544 14
all 545
imp 546 14
imp 534 547
imp 509 548
all 549
all 550
all 551
all 552
all 553
= 433 18
imp 555 14
all 556
imp 557 14
= 178 3
imp 559 14
all 560
imp 561 14
= 433 3
imp 563 14
all 564
imp 565 14
= 433 38
imp 566 567
+ 3 10
= 569 5
imp 570 14
all 571
imp 572 14
= 10 1
imp 573 574
imp 575 14
imp 568 576
imp 577 14
= 433 40
imp 579 14
all 580
imp 581 14
+ 45 4
= 3 583
imp 584 14
all 585
imp 586 14
imp 587 14
imp 582 588
imp 589 14
= 55 85
imp 591 14
all 592
imp 593 14
* 38 5
s 595
+ 596 10
s 54
* 598 18
s 599
= 597 600
imp 601 14
all 602
imp 603 14
* 10 600
+ 605 595
= 68 606
imp 607 14
all 608
imp 609 14
imp 610 14
imp 604 611
imp 612 14
imp 77 613
imp 594 614
all 615
all 616
+ 357 10
* 218 38
s 619
= 618 620
imp 621 14
all 622
imp 623 14
* 10 620
+ 625 12
= 3 626
imp 627 14
all 628
imp 629 14
imp 630 14
imp 624 631
imp 632 14
imp 633 14
imp 617 634
imp 635 14
imp 636 14
imp 590 637
imp 638 14
imp 639 14
all 640
imp 641 14
imp 642 14
all 643
imp 644 14
imp 223 8
= 20 227
imp 647 14
all 648
imp 649 14
+ 236 18
= 651 7
imp 652 14
all 653
imp 654 14
imp 655 14
imp 650 656
imp 657 14
imp 231 658
imp 659 14
imp 646 660
imp 661 14
= 55 227
imp 663 14
all 664
imp 665 14
v n12
= 667 1
+ 80 325
= 10 669
imp 668 670
v n13
= 11 672
imp 673 14
all 674
imp 675 14
= 61 672
imp 677 14
all 678
imp 679 14
* 672 10
+ 681 38
+ 96 667
= 682 683
imp 684 14
all 685
imp 686 14
imp 687 14
imp 680 688
imp 689 14
imp 676 690
imp 691 14
imp 671 692
imp 693 14
imp 694 125
imp 695 14
imp 696 14
all 697
imp 698 14
imp 77 699
imp 666 700
all 701
all 702
s 78
* 704 38
s 705
= 618 706
imp 707 14
all 708
imp 709 14
* 10 706
+ 711 12
= 3 712
imp 713 14
all 714
imp 715 14
imp 716 14
imp 710 717
imp 718 14
imp 719 14
imp 703 720
imp 721 14
imp 722 14
imp 53 723
imp 724 14
imp 725 14
imp 662 726
imp 727 14
imp 728 14
all 729
imp 730 14
imp 731 14
all 732
imp 733 14
imp 734 14
all 735
imp 736 14
* 4 18
s 738
= 433 739
imp 740 14
all 741
imp 742 14
* 10 739
+ 744 4
= 68 745
imp 746 14
all 747
imp 748 14
imp 749 14
imp 743 750
imp 751 14
= 11 40
imp 753 14
all 754
imp 755 14
+ 45 1
= 3 757
imp 758 14
all 759
imp 760 14
imp 761 14
imp 756 762
imp 763 14
+ 259 10
= 765 672
imp 766 14
all 767
imp 768 14
* 259 78
s 770
= 136 771
imp 772 14
all 773
imp 774 14
* 10 771
+ 776 68
= 85 777
imp 778 14
all 779
imp 780 14
imp 781 14
imp 775 782
imp 783 14
* 259 12
s 785
= 20 786
imp 787 14
all 788
imp 789 14
* 10 786
+ 791 18
= 81 792
imp 793 14
all 794
imp 795 14
imp 796 14
imp 790 797
imp 798 14
* 260 78
s 800
= 55 801
imp 802 14
all 803
imp 804 14
* 10 801
+ 806 3
= 85 807
imp 808 14
all 809
imp 810 14
imp 811 14
imp 805 812
imp 813 14
* 260 12
s 815
= 61 816
imp 817 14
all 818
imp 819 14
* 10 816
+ 821 38
= 81 822
imp 823 14
all 824
imp 825 14
imp 826 14
imp 820 827
imp 828 14
v n17
= 55 830
imp 831 14
all 832
imp 833 14
= 61 830
imp 835 14
all 836
imp 837 14
imp 838 14
imp 834 839
imp 840 14
* 6 68
+ 538 842
v n18
* 844 38
+ 843 845
* 844 10
+ 18 847
= 846 848
imp 849 14
all 850
imp 851 14
imp 852 14
all 853
imp 854 14
* 5 68
+ 0 856
+ 857 845
+ 3 847
= 858 859
imp 860 14
all 861
imp 862 14
imp 863 14
all 864
imp 865 14
imp 866 14
imp 855 867
imp 868 14
imp 869 14
imp 841 870
imp 871 14
imp 829 872
imp 814 873
imp 799 874
imp 784 875
imp 769 876
all 877
all 878
all 879
all 880
all 881
* 704 18
s 883
= 618 884
imp 885 14
all 886
imp 887 14
* 10 884
+ 889 12
= 68 890
imp 891 14
all 892
imp 893 14
imp 894 14
imp 888 895
imp 896 14
= 765 706
imp 898 14
all 899
imp 900 14
+ 711 0
= 3 902
imp 903 14
all 904
imp 905 14
imp 906 14
imp 901 907
imp 908 14
imp 909 14
imp 897 910
imp 911 14
imp 912 14
imp 882 913
imp 914 14
imp 915 14
imp 764 916
imp 917 14
imp 918 14
imp 752 919
imp 920 14
imp 921 14
all 922
imp 923 14
imp 924 14
all 925
imp 926 14
imp 927 14
all 928
imp 929 14
imp 930 14
all 931
imp 932 14
* 85 38
+ 68 934
+ 535 94
= 935 936
imp 937 14
all 938
imp 939 14
imp 940 14
all 941
imp 942 14
imp 933 943
imp 737 944
imp 645 945
all 946
all 947
all 948
all 949
all 950
imp 578 951
imp 566 952
imp 562 953
imp 558 954
all 955
all 956
all 957
imp 958 14
imp 554 959
imp 960 14
imp 961 14
imp 496 962
imp 963 14
imp 964 14
imp 428 965
imp 966 14
imp 967 14
imp 194 968
imp 969 14"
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
= 59 0
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
= 7 17
imp 221 89
all 222
imp 223 89
imp 205 224
all 225
all 226
s 132
+ 228 1
v n5
s 230
= 229 231
imp 232 89
all 233
imp 234 89
* 228 5
+ 236 117
= 237 230
* 228 1
+ 239 17
= 240 230
imp 241 209
imp 238 242
imp 235 243
all 244
all 245
all 246
all 247
all 248
all 249
s 117
= 174 251
imp 252 89
all 253
imp 254 89
* 251 1
+ 256 17
= 257 132
imp 258 89
all 259
imp 260 89
imp 261 89
imp 255 262
imp 263 89
= 7 251
imp 265 89
all 266
imp 267 89
+ 256 5
= 269 132
imp 270 89
all 271
imp 272 89
imp 273 89
imp 268 274
imp 275 89
imp 276 109
imp 264 277
all 278
all 279
all 280
all 281
* 173 117
s 283
= 7 284
imp 285 89
all 286
imp 287 89
* 1 284
+ 289 5
= 132 290
imp 291 89
all 292
imp 293 89
imp 294 89
imp 288 295
imp 296 89
* 284 1
+ 298 5
= 299 132
imp 300 89
all 301
imp 302 89
imp 303 89
imp 288 304
imp 305 89
imp 297 306
all 307
all 308
all 309
all 310
* 251 132
s 312
= 174 313
imp 314 89
all 315
imp 316 89
* 1 313
+ 318 17
= 230 319
imp 320 89
all 321
imp 322 89
imp 323 89
imp 317 324
imp 325 89
= 7 313
imp 327 89
all 328
imp 329 89
+ 318 5
= 230 331
imp 332 89
all 333
imp 334 89
imp 335 89
imp 330 336
imp 337 89
imp 338 109
imp 326 339
all 340
all 341
all 342
all 343
all 344
= 230 0
s 51
s 347
s 348
= 17 349
imp 346 350
+ 51 1
v n6
= 352 353
imp 354 89
all 355
imp 356 89
+ 251 1
= 358 353
imp 359 89
all 360
imp 361 89
* 353 1
+ 363 117
= 364 349
imp 365 89
all 366
imp 367 89
imp 368 89
imp 362 369
imp 370 89
imp 357 371
imp 372 89
imp 351 373
imp 374 89
* 51 5
s 376
= 358 377
imp 378 89
all 379
imp 380 89
* 1 377
+ 382 117
= 17 383
imp 384 89
all 385
imp 386 89
imp 387 89
imp 381 388
imp 389 89
= 174 0
imp 391 89
all 392
imp 393 89
v n8
= 395 0
* 5 5
v n7
+ 397 398
= 1 399
imp 396 400
v n9
= 352 402
imp 403 89
all 404
imp 405 89
= 7 402
imp 407 89
all 408
imp 409 89
* 402 1
+ 411 5
* 17 17
+ 413 395
= 412 414
imp 415 89
all 416
imp 417 89
imp 418 89
imp 410 419
imp 420 89
imp 406 421
imp 422 89
imp 401 423
imp 424 89
s 251
* 426 132
s 427
= 7 428
imp 429 89
all 430
imp 431 89
* 1 428
+ 433 5
= 230 434
imp 435 89
all 436
imp 437 89
imp 438 89
imp 432 439
imp 440 89
imp 441 89
imp 425 442
imp 443 89
imp 444 89
all 445
imp 446 89
imp 297 447
imp 394 448
all 449
all 450
= 229 377
imp 452 89
all 453
imp 454 89
+ 382 132
= 17 456
imp 457 89
all 458
imp 459 89
imp 460 89
imp 455 461
imp 462 89
imp 463 89
imp 451 464
imp 465 89
imp 466 89
imp 390 467
imp 468 89
imp 469 89
imp 375 470
imp 471 89
imp 472 89
all 473
imp 474 89
imp 475 89
all 476
imp 477 89
imp 478 89
all 479
imp 480 89
= 17 0
= 1 349
imp 482 483
= 352 117
imp 485 89
all 486
imp 487 89
= 7 117
imp 489 89
all 490
imp 491 89
* 117 1
+ 493 5
= 494 349
imp 495 89
all 496
imp 497 89
imp 498 89
imp 492 499
imp 500 89
imp 488 501
imp 502 89
imp 484 503
imp 504 89
imp 481 505
all 506
all 507
all 508
= 352 6
imp 510 89
all 511
imp 512 89
all 513
= 269 17
imp 515 89
all 516
imp 517 89
imp 518 89
imp 268 519
imp 520 89
imp 521 89
all 522
imp 523 89
all 524
all 525
imp 306 297
all 527
all 528
all 529
all 530
imp 297 89
all 532
imp 533 89
all 534
all 535
all 536
= 353 0
imp 538 350
= 352 398
imp 540 89
all 541
imp 542 89
= 358 398
imp 544 89
all 545
imp 546 89
* 398 1
+ 548 117
= 549 349
imp 550 89
all 551
imp 552 89
imp 553 89
imp 547 554
imp 555 89
imp 543 556
imp 557 89
imp 539 558
imp 559 89
s 398
= 174 561
imp 562 89
all 563
imp 564 89
= 402 0
+ 397 395
= 1 567
imp 566 568
v n10
= 352 570
imp 571 89
all 572
imp 573 89
= 7 570
imp 575 89
all 576
imp 577 89
* 570 1
+ 579 5
+ 413 402
= 580 581
imp 582 89
all 583
imp 584 89
imp 585 89
imp 578 586
imp 587 89
imp 574 588
imp 589 89
imp 569 590
imp 591 89
imp 592 442
imp 593 89
imp 594 89
all 595
imp 596 89
imp 297 597
imp 565 598
all 599
all 600
s 231
* 602 5
s 603
= 229 604
imp 605 89
all 606
imp 607 89
* 1 604
+ 609 132
= 17 610
imp 611 89
all 612
imp 613 89
imp 614 89
imp 608 615
imp 616 89
imp 617 89
imp 601 618
imp 619 89
imp 620 89
imp 390 621
imp 622 89
imp 623 89
imp 560 624
imp 625 89
imp 626 89
all 627
imp 628 89
imp 629 89
all 630
imp 631 89
imp 632 89
all 633
imp 634 89
= 398 0
imp 636 350
= 352 395
imp 638 89
all 639
imp 640 89
= 358 395
imp 642 89
all 643
imp 644 89
* 395 1
+ 646 117
= 647 349
imp 648 89
all 649
imp 650 89
imp 651 89
imp 645 652
imp 653 89
imp 641 654
imp 655 89
imp 637 656
imp 657 89
= 174 395
imp 659 89
all 660
imp 661 89
= 570 0
+ 397 402
= 1 664
imp 663 665
v n11
= 352 667
imp 668 89
all 669
imp 670 89
= 7 667
imp 672 89
all 673
imp 674 89
* 667 1
+ 676 5
+ 413 570
= 677 678
imp 679 89
all 680
imp 681 89
imp 682 89
imp 675 683
imp 684 89
imp 671 685
imp 686 89
imp 666 687
imp 688 89
imp 689 442
imp 690 89
imp 691 89
all 692
imp 693 89
imp 297 694
imp 662 695
all 696
all 697
s 353
* 699 5
s 700
= 229 701
imp 702 89
all 703
imp 704 89
* 1 701
+ 706 132
= 17 707
imp 708 89
all 709
imp 710 89
imp 711 89
imp 705 712
imp 713 89
imp 714 89
imp 698 715
imp 716 89
imp 717 89
imp 390 718
imp 719 89
imp 720 89
imp 658 721
imp 722 89
imp 723 89
all 724
imp 725 89
imp 726 89
all 727
imp 728 89
imp 729 89
all 730
imp 731 89
= 132 0
* 1 1
+ 734 117
= 5 735
imp 733 736
= 352 230
imp 738 89
all 739
imp 740 89
= 174 230
imp 742 89
all 743
imp 744 89
* 230 1
+ 746 17
+ 397 132
= 747 748
imp 749 89
all 750
imp 751 89
imp 752 89
imp 745 753
imp 754 89
imp 741 755
imp 756 89
imp 737 757
imp 758 89
imp 759 89
imp 732 760
imp 761 89
imp 762 89
all 763
imp 764 89
imp 635 765
all 766
all 767
all 768
all 769
* 132 1
= 771 117
imp 772 89
all 773
imp 774 89
* 132 5
+ 117 776
+ 17 771
= 777 778
imp 779 89
all 780
imp 781 89
imp 782 89
all 783
imp 784 89
* 230 5
+ 117 786
+ 17 746
= 787 788
imp 789 89
all 790
imp 791 89
imp 792 89
all 793
imp 794 89
imp 785 795
imp 775 796
all 797
all 798
all 799
all 800
+ 132 786
+ 117 746
= 802 803
imp 804 89
all 805
imp 806 89
imp 807 89
all 808
imp 809 89
= 802 788
imp 811 89
all 812
imp 813 89
imp 814 89
all 815
imp 816 89
imp 795 817
imp 810 818
all 819
all 820
all 821
all 822
= 25 117
imp 824 89
all 825
imp 826 89
imp 827 206
imp 122 196
imp 829 89
imp 828 830
imp 831 89
imp 832 828
all 833
all 834
all 835
+ 138 786
+ 117 17
+ 838 746
= 837 839
imp 840 89
all 841
imp 842 89
imp 843 89
all 844
imp 845 89
imp 810 846
all 847
all 848
all 849
all 850
+ 17 132
+ 852 786
+ 17 117
+ 854 746
= 853 855
imp 856 89
all 857
imp 858 89
imp 859 89
all 860
imp 861 89
imp 810 862
all 863
all 864
all 865
all 866
* 353 5
+ 230 868
+ 132 363
= 869 870
imp 871 89
all 872
imp 873 89
imp 874 89
all 875
imp 876 89
+ 117 868
+ 17 363
= 878 879
imp 880 89
all 881
imp 882 89
imp 883 89
all 884
imp 885 89
+ 230 117
+ 887 868
+ 138 363
= 888 889
imp 890 89
all 891
imp 892 89
imp 893 89
all 894
imp 895 89
imp 886 896
imp 877 897
all 898
all 899
all 900
all 901
all 902
= 352 5
imp 904 89
all 905
imp 906 89
imp 907 202
all 908
+ 69 1
= 910 117
imp 911 89
imp 492 912
imp 913 89
imp 914 89
all 915
imp 916 89
imp 917 89
all 918
imp 919 89
imp 907 920
all 921
all 922
= 5 0
imp 482 924
= 7 132
imp 926 89
all 927
imp 928 89
* 117 17
+ 930 1
= 931 132
imp 932 89
imp 929 933
imp 934 89
imp 935 89
all 936
imp 937 89
imp 488 938
imp 939 89
imp 925 940
imp 941 89
imp 914 942
all 943
all 944
all 945
all 946
imp 924 196
= 352 17
imp 949 89
all 950
imp 951 89
imp 952 917
imp 953 89
imp 948 954
imp 955 89
imp 956 89
all 957
imp 958 89
all 959
all 960
= 358 230
imp 962 89
all 963
imp 964 89
* 132 117
+ 966 17
= 967 230
imp 968 89
imp 965 969
imp 970 89
= 7 230
imp 972 89
all 973
imp 974 89
+ 776 1
= 976 230
imp 977 89
imp 975 978
imp 979 89
= 117 5
= 17 1
imp 982 89
imp 981 983
imp 984 89
imp 980 985
imp 971 986
all 987
all 988
all 989
all 990
all 991
all 992
= 1 117
imp 482 994
= 494 132
imp 996 89
all 997
imp 998 89
imp 999 89
imp 492 1000
imp 1001 89
imp 488 1002
imp 1003 89
imp 995 1004
imp 1005 89
imp 1006 914
imp 942 1007
imp 488 1008
all 1009
all 1010
all 1011
all 1012
imp 1006 911
imp 942 1014
all 1015
all 1016
all 1017
all 1018
= 1 17
imp 924 1020
+ 70 5
= 1022 117
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
imp 224 1027
imp 1028 89
imp 952 1029
imp 1030 89
imp 1021 1031
imp 1032 89
+ 17 153
+ 132 493
= 1034 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
imp 1033 1042
all 1043
all 1044
all 1045
+ 17 493
= 1034 1047
imp 1048 89
all 1049
imp 1050 89
imp 1051 89
all 1052
imp 1053 89
all 1054
all 1055
= 746 132
imp 1057 89
all 1058
imp 1059 89
+ 347 1
= 1061 132
imp 1062 89
all 1063
imp 1064 89
+ 347 17
= 1066 117
imp 1065 1067
= 133 347
imp 1069 89
all 1070
imp 1071 89
imp 1072 482
imp 1073 89
imp 1068 1074
imp 1075 89
= 117 0
+ 397 17
= 1 1078
imp 1077 1079
= 352 132
imp 1081 89
all 1082
imp 1083 89
+ 771 5
+ 413 117
= 1085 1086
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
imp 929 1091
imp 1092 89
imp 1084 1093
imp 1094 89
imp 1080 1095
imp 1096 89
+ 17 347
+ 1098 868
* 117 117
+ 1100 363
= 1099 1101
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
imp 1097 1108
imp 1076 1109
imp 1065 1110
imp 1060 1111
all 1112
all 1113
all 1114
all 1115
all 1116
+ 151 786
+ 930 746
= 1118 1119
imp 1120 89
all 1121
imp 1122 89
imp 1123 89
all 1124
imp 1125 89
imp 810 1126
all 1127
all 1128
all 1129
all 1130
* 17 132
+ 1132 786
* 17 117
+ 1134 746
= 1133 1135
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
all 1140
imp 1141 89
imp 810 1142
all 1143
all 1144
all 1145
all 1146
* 230 117
+ 1148 868
+ 151 363
= 1149 1150
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
imp 886 1157
imp 877 1158
all 1159
all 1160
all 1161
all 1162
all 1163
+ 17 776
+ 117 771
= 1165 1166
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
imp 785 1173
all 1174
all 1175
all 1176
* 230 230
+ 1178 868
* 132 132
* 348 1180
+ 51 1181
+ 1182 363
= 1179 1183
imp 1184 89
all 1185
imp 1186 89
imp 1187 89
all 1188
imp 1189 89
+ 1178 1181
+ 1191 868
+ 117 363
= 1192 1193
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
all 1198
imp 1199 89
* 230 132
* 132 230
+ 1201 1202
+ 1203 868
= 1204 879
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
imp 1200 1212
imp 1213 89
* 347 117
+ 1215 347
+ 1216 868
* 347 230
* 1218 1218
+ 1219 363
= 1217 1220
imp 1221 89
all 1222
imp 1223 89
imp 1224 89
all 1225
imp 1226 89
imp 1214 1227
imp 1190 1228
all 1229
all 1230
all 1231
all 1232
all 1233
* 51 117
s 1235
= 1061 1236
imp 1237 89
all 1238
imp 1239 89
* 1 1236
+ 1241 51
= 132 1242
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
imp 1240 1247
imp 1248 89
= 352 377
imp 1250 89
all 1251
imp 1252 89
+ 382 0
= 17 1254
imp 1255 89
all 1256
imp 1257 89
imp 1258 89
imp 1253 1259
imp 1260 89
+ 231 1
v n12
s 1263
= 1262 1264
imp 1265 89
all 1266
imp 1267 89
* 231 395
s 1269
= 229 1270
imp 1271 89
all 1272
imp 1273 89
* 1 1270
+ 1275 132
= 402 1276
imp 1277 89
all 1278
imp 1279 89
imp 1280 89
imp 1274 1281
imp 1282 89
* 231 353
s 1284
= 358 1285
imp 1286 89
all 1287
imp 1288 89
* 1 1285
+ 1290 117
= 398 1291
imp 1292 89
all 1293
imp 1294 89
imp 1295 89
imp 1289 1296
imp 1297 89
* 602 395
s 1299
= 174 1300
imp 1301 89
all 1302
imp 1303 89
* 1 1300
+ 1305 17
= 402 1306
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
imp 1304 1311
imp 1312 89
* 602 353
s 1314
= 7 1315
imp 1316 89
all 1317
imp 1318 89
* 1 1315
+ 1320 5
= 398 1321
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
imp 1319 1326
imp 1327 89
v n13
= 174 1329
imp 1330 89
all 1331
imp 1332 89
= 7 1329
imp 1334 89
all 1335
imp 1336 89
imp 1337 89
imp 1333 1338
imp 1339 89
* 348 132
+ 1218 1341
v n14
* 1343 5
+ 1342 1344
* 1343 1
+ 117 1346
= 1345 1347
imp 1348 89
all 1349
imp 1350 89
imp 1351 89
all 1352
imp 1353 89
* 347 132
+ 230 1355
+ 1356 1344
+ 17 1346
= 1357 1358
imp 1359 89
all 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
imp 1354 1366
imp 1367 89
imp 1368 89
imp 1340 1369
imp 1370 89
imp 1328 1371
imp 1313 1372
imp 1298 1373
imp 1283 1374
imp 1268 1375
all 1376
all 1377
all 1378
all 1379
all 1380
+ 699 1
s 561
* 1383 117
s 1384
= 1382 1385
imp 1386 89
all 1387
imp 1388 89
* 1 1385
+ 1390 353
= 132 1391
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
imp 1389 1396
imp 1397 89
* 1383 5
s 1399
= 1262 1400
imp 1401 89
all 1402
imp 1403 89
* 1 1400
+ 1405 230
= 17 1406
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
imp 1404 1411
imp 1412 89
imp 1413 89
imp 1398 1414
imp 1415 89
imp 1416 89
imp 1381 1417
imp 1418 89
imp 1419 89
imp 1261 1420
imp 1421 89
imp 1422 89
imp 1249 1423
imp 1424 89
imp 1425 89
all 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
= 1262 1343
imp 1438 89
all 1439
imp 1440 89
v n15
= 174 1442
imp 1443 89
all 1444
imp 1445 89
= 7 1442
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
imp 1446 1451
imp 1452 89
v n16
* 1454 5
+ 1342 1455
* 1454 1
+ 117 1457
= 1456 1458
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
+ 1356 1455
+ 17 1457
= 1466 1467
imp 1468 89
all 1469
imp 1470 89
imp 1471 89
all 1472
imp 1473 89
imp 1474 89
imp 1465 1475
imp 1476 89
imp 1477 89
imp 1453 1478
imp 1479 89
imp 1328 1480
imp 1313 1481
imp 1298 1482
imp 1283 1483
imp 1441 1484
all 1485
all 1486
all 1487
all 1488
all 1489
s 402
* 1491 117
s 1492
= 1382 1493
imp 1494 89
all 1495
imp 1496 89
* 1 1493
+ 1498 353
= 132 1499
imp 1500 89
all 1501
imp 1502 89
imp 1503 89
imp 1497 1504
imp 1505 89
* 1491 5
s 1507
= 1262 1508
imp 1509 89
all 1510
imp 1511 89
* 1 1508
+ 1513 230
= 17 1514
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
imp 1512 1519
imp 1520 89
imp 1521 89
imp 1506 1522
imp 1523 89
imp 1524 89
imp 1490 1525
imp 1526 89
imp 1527 89
imp 1261 1528
imp 1529 89
imp 1530 89
imp 1249 1531
imp 1532 89
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
all 1537
imp 1538 89
imp 1539 89
all 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
= 229 353
imp 1546 89
all 1547
imp 1548 89
imp 362 89
imp 1549 1550
imp 1551 89
* 348 17
+ 1215 1553
* 398 5
+ 1554 1555
+ 230 548
= 1556 1557
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
* 347 17
+ 117 1565
+ 1566 1555
+ 132 548
= 1567 1568
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
imp 1564 1576
imp 1577 89
imp 1578 89
imp 1552 1579
imp 1580 89
imp 1581 89
imp 1545 1582
imp 1583 89
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
imp 1437 1590
all 1591
all 1592
all 1593
all 1594
= 1262 0
imp 1596 89
all 1597
imp 1598 89
= 174 1263
imp 1600 89
all 1601
imp 1602 89
= 7 1263
imp 1604 89
all 1605
imp 1606 89
imp 1607 89
imp 1603 1608
imp 1609 89
* 1329 5
+ 1342 1611
* 1329 1
+ 117 1613
= 1612 1614
imp 1615 89
all 1616
imp 1617 89
imp 1618 89
all 1619
imp 1620 89
+ 1356 1611
+ 17 1613
= 1622 1623
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
imp 1621 1631
imp 1632 89
imp 1633 89
imp 1610 1634
imp 1635 89
imp 1328 1636
imp 1313 1637
imp 1298 1638
imp 1283 1639
imp 1599 1640
all 1641
all 1642
all 1643
all 1644
all 1645
= 1382 1236
imp 1647 89
all 1648
imp 1649 89
+ 1241 353
= 132 1651
imp 1652 89
all 1653
imp 1654 89
imp 1655 89
imp 1650 1656
imp 1657 89
= 1262 377
imp 1659 89
all 1660
imp 1661 89
+ 382 230
= 17 1663
imp 1664 89
all 1665
imp 1666 89
imp 1667 89
imp 1662 1668
imp 1669 89
imp 1670 89
imp 1658 1671
imp 1672 89
imp 1673 89
imp 1646 1674
imp 1675 89
imp 1676 89
imp 1261 1677
imp 1678 89
imp 1679 89
imp 1249 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
all 1692
imp 1693 89
= 5 51
imp 1695 197
imp 1696 89
imp 1694 1697
all 1698
all 1699
all 1700
= 25 69
imp 1702 89
all 1703
imp 1704 89
imp 907 1705
all 1706
all 1707
= 70 5
imp 1709 89
all 1710
imp 1711 89
imp 197 113
imp 1712 1713
all 1714
all 1715
= 8 0
imp 1717 89
all 1718
imp 1719 89
imp 1720 196
all 1721
= 493 17
imp 1723 89
all 1724
imp 1725 89
= 493 18
imp 1727 89
all 1728
imp 1729 89
= 493 5
imp 1731 89
all 1732
imp 1733 89
imp 1730 1734
imp 1726 1735
all 1736
all 1737
all 1738
imp 1730 1726
imp 1734 1740
all 1741
all 1742
all 1743
+ 0 493
= 1034 1745
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 1752 1712
all 1753
all 1754
imp 862 810
all 1756
all 1757
all 1758
all 1759
imp 1712 1752
all 1761
all 1762
+ 838 771
= 777 1764
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
imp 1771 1734
imp 1734 1771
imp 1773 89
imp 1772 1774
imp 1775 89
all 1776
all 1777
all 1778
+ 854 1
= 1780 5
imp 1781 89
all 1782
imp 1783 89
imp 191 1784
imp 785 1785
all 1786
all 1787
all 1788
+ 5 117
= 174 1790
imp 1791 89
all 1792
imp 1793 89
imp 1794 113
imp 785 1795
all 1796
all 1797
all 1798
= 174 117
imp 1800 89
all 1801
imp 1802 89
imp 492 109
imp 1803 1804
imp 785 1805
all 1806
all 1807
all 1808
= 229 398
imp 1810 89
all 1811
imp 1812 89
imp 547 89
imp 1813 1814
imp 1815 89
= 174 398
imp 1817 89
all 1818
imp 1819 89
= 7 398
imp 1821 89
all 1822
imp 1823 89
imp 1824 89
imp 1820 1825
imp 1826 89
* 347 398
* 348 353
+ 1828 1829
* 395 5
+ 1830 1831
+ 230 646
= 1832 1833
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
* 347 353
+ 398 1841
+ 1842 1831
+ 132 646
= 1843 1844
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
all 1849
imp 1850 89
imp 1851 89
imp 1840 1852
imp 1853 89
+ 117 646
= 1832 1855
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
+ 17 646
= 1843 1863
imp 1864 89
all 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
imp 1862 1871
imp 1872 89
imp 1873 985
imp 1854 1874
imp 1827 1875
imp 1816 1876
all 1877
all 1878
all 1879
all 1880
all 1881
all 1882
all 1883
s 395
+ 1885 1
= 1886 1493
imp 1887 89
all 1888
imp 1889 89
+ 1498 395
= 132 1891
imp 1892 89
all 1893
imp 1894 89
imp 1895 89
imp 1890 1896
imp 1897 89
+ 561 1
= 1899 1508
imp 1900 89
all 1901
imp 1902 89
+ 1513 398
= 17 1904
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
imp 1903 1909
imp 1910 89
imp 1911 89
imp 1898 1912
imp 1913 89
imp 1914 89
imp 1490 1915
imp 1916 89
imp 1917 89
imp 1261 1918
imp 1919 89
imp 1920 89
imp 1249 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
all 1933
imp 1934 89
imp 1545 985
imp 1935 1936
all 1937
all 1938
all 1939
all 1940
all 1941
all 1942
s 1343
= 1262 1944
imp 1945 89
all 1946
imp 1947 89
imp 1948 1484
all 1949
all 1950
all 1951
all 1952
all 1953
s 1491
* 1955 117
s 1956
= 1382 1957
imp 1958 89
all 1959
imp 1960 89
* 1 1957
+ 1962 353
= 132 1963
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
imp 1961 1968
imp 1969 89
* 1955 5
s 1971
= 1262 1972
imp 1973 89
all 1974
imp 1975 89
* 1 1972
+ 1977 230
= 17 1978
imp 1979 89
all 1980
imp 1981 89
imp 1982 89
imp 1976 1983
imp 1984 89
imp 1985 89
imp 1970 1986
imp 1987 89
imp 1988 89
imp 1954 1989
imp 1990 89
imp 1991 89
imp 1261 1992
imp 1993 89
imp 1994 89
imp 1249 1995
imp 1996 89
imp 1997 89
all 1998
imp 1999 89
imp 2000 89
all 2001
imp 2002 89
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
= 174 353
imp 2010 89
all 2011
imp 2012 89
= 7 353
imp 2014 89
all 2015
imp 2016 89
imp 2017 89
imp 2013 2018
imp 2019 89
+ 1342 1555
+ 117 548
= 2021 2022
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
+ 1356 1555
+ 17 548
= 2030 2031
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
imp 2029 2039
imp 2040 89
imp 2041 89
imp 2020 2042
imp 2043 89
imp 2009 2044
imp 1935 2045
all 2046
all 2047
all 2048
all 2049
all 2050
all 2051
= 174 570
imp 2053 89
all 2054
imp 2055 89
imp 578 89
imp 2056 2057
imp 2058 89
* 667 5
+ 1342 2060
+ 117 676
= 2061 2062
imp 2063 89
all 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
+ 1356 2060
+ 17 676
= 2070 2071
imp 2072 89
all 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
imp 2069 2079
imp 2080 89
imp 2081 89
imp 2059 2082
imp 2083 89
imp 1328 2084
imp 1313 2085
imp 1298 2086
imp 1283 2087
imp 1599 2088
all 2089
all 2090
all 2091
all 2092
all 2093
imp 1261 89
imp 1249 2095
imp 2096 89
imp 2097 89
imp 2094 2098
imp 2099 89
imp 2100 89
imp 1261 2101
imp 2102 89
imp 2103 89
imp 1249 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
imp 2112 89
all 2113
imp 2114 89
imp 2115 89
all 2116
imp 2117 89
all 2118
= 1061 377
imp 2120 89
all 2121
imp 2122 89
+ 382 51
= 17 2124
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
imp 2123 2129
imp 2130 89
* 5 353
s 2132
+ 2133 1
s 173
* 2135 117
s 2136
= 2134 2137
imp 2138 89
all 2139
imp 2140 89
* 1 2137
+ 2142 2132
= 132 2143
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
imp 2141 2148
imp 2149 89
imp 297 2150
imp 394 2151
all 2152
all 2153
imp 390 89
imp 2154 2155
imp 2156 89
imp 2157 89
imp 2131 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
= 1 51
imp 2166 2167
all 2168
all 2169
= 174 699
imp 2171 89
all 2172
imp 2173 89
* 5 398
s 2175
+ 2176 1
= 2177 2137
imp 2178 89
all 2179
imp 2180 89
+ 2142 2175
= 132 2182
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
imp 2181 2187
imp 2188 89
imp 297 2189
imp 2174 2190
all 2191
all 2192
s 228
* 2194 5
s 2195
= 358 2196
imp 2197 89
all 2198
imp 2199 89
* 1 2196
+ 2201 117
= 17 2202
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
imp 2200 2207
imp 2208 89
imp 2209 89
imp 2193 2210
imp 2211 89
imp 2212 89
imp 2131 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
all 2219
imp 2220 89
* 5 395
s 2222
+ 2223 1
= 2224 2137
imp 2225 89
all 2226
imp 2227 89
+ 2142 2222
= 132 2229
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
imp 2228 2234
imp 2235 89
imp 297 2236
imp 1820 2237
all 2238
all 2239
* 231 5
s 2241
= 358 2242
imp 2243 89
all 2244
imp 2245 89
* 1 2242
+ 2247 117
= 17 2248
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
imp 2246 2253
imp 2254 89
imp 2255 89
imp 2240 2256
imp 2257 89
imp 2258 89
imp 2131 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
* 1 117
= 5 2268
imp 2269 89
imp 2267 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
imp 2221 2275
all 2276
all 2277
all 2278
imp 914 1006
all 2280
all 2281
all 2282
all 2283
imp 1033 89
all 2285
imp 2286 89
all 2287
all 2288
imp 975 89
imp 745 2290
imp 2291 89
+ 1342 868
= 2293 1193
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
+ 1356 868
= 2301 879
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
imp 2300 2309
imp 2310 89
imp 2311 89
imp 2292 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
imp 488 2320
all 2321
all 2322
all 2323
= 352 69
imp 2325 89
all 2326
imp 2327 89
imp 907 2328
imp 952 2329
all 2330
all 2331
= 493 69
imp 2333 89
all 2334
imp 2335 89
imp 1726 2336
all 2337
all 2338
all 2339
imp 178 113
all 2341
all 2342
= 8 117
imp 2344 89
all 2345
imp 2346 89
= 59 17
imp 2348 89
all 2349
imp 2350 89
imp 2347 2351
imp 907 2352
all 2353
imp 126 89
imp 2354 2355
imp 2356 89
imp 2357 89
imp 907 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
all 2363
all 2364
* 5 397
s 2366
= 58 2367
imp 2368 89
all 2369
imp 2370 89
imp 907 2371
all 2372
* 930 59
* 153 70
= 2374 2375
all 2376
all 2377
all 2378
all 2379
= 8 132
imp 2381 89
all 2382
imp 2383 89
= 59 230
imp 2385 89
all 2386
imp 2387 89
imp 2384 2388
imp 907 2389
all 2390
* 173 230
s 2392
* 2393 5
* 251 230
s 2395
* 2396 1
s 2397
= 2394 2398
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
imp 224 2405
imp 827 2406
imp 2391 2407
imp 1084 2408
all 2409
all 2410
all 2411
all 2412
s 70
* 5 2414
+ 2415 1
* 17 2416
s 2417
s 69
* 2419 2414
= 2418 2420
all 2421
all 2422
all 2423
= 59 117
imp 2425 89
all 2426
imp 2427 89
imp 209 2428
imp 907 2429
all 2430
* 6 132
s 2432
* 2433 1
* 313 17
s 2435
= 2434 2436
imp 2437 89
all 2438
imp 2439 89
imp 492 2440
all 2441
imp 2442 89
all 2443
imp 2444 89
imp 2431 2445
imp 952 2446
all 2447
all 2448
s 256
+ 930 5
* 2450 2451
+ 17 2452
* 1 2451
+ 2454 17
* 2455 251
+ 2456 5
= 2453 2457
all 2458
all 2459
all 2460
all 2461
* 313 1
= 2463 5
imp 2464 89
all 2465
imp 2466 89
+ 230 5
= 2468 319
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
imp 317 2473
imp 2474 89
imp 2467 2475
imp 326 2476
all 2477
all 2478
all 2479
all 2480
all 2481
= 59 132
imp 2483 89
all 2484
imp 2485 89
imp 2347 2486
imp 907 2487
all 2488
= 5 319
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
imp 317 2494
imp 2495 89
* 173 353
s 2497
= 7 2498
imp 2499 89
all 2500
imp 2501 89
* 1 2498
+ 2503 5
= 398 2504
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
imp 2502 2509
imp 2510 89
= 117 2504
imp 2512 89
all 2513
imp 2514 89
imp 2515 89
imp 2502 2516
imp 2517 89
imp 2511 2518
imp 745 2519
all 2520
all 2521
imp 2522 89
imp 2496 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 2347 2528
imp 2489 2529
imp 488 2530
all 2531
all 2532
all 2533
all 2534
imp 297 2384
all 2536
all 2537
all 2538
all 2539
= 133 5
imp 2541 89
all 2542
imp 2543 89
* 173 132
s 2545
= 7 2546
imp 2547 89
all 2548
imp 2549 89
* 1 2546
+ 2551 5
= 117 2552
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
imp 2550 2557
imp 2558 89
imp 2511 2559
imp 745 2560
all 2561
all 2562
imp 2563 89
all 2564
imp 2565 89
imp 2544 2566
imp 2354 2567
imp 907 2568
all 2569
all 2570
all 2571
all 2572
s 236
= 358 2574
imp 2575 89
all 2576
imp 2577 89
* 1 2574
+ 2579 117
= 17 2580
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
imp 2578 2585
imp 2586 89
* 173 398
s 2588
= 7 2589
imp 2590 89
all 2591
imp 2592 89
* 1 2589
+ 2594 5
= 395 2595
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
imp 2593 2600
imp 2601 89
imp 2602 297
imp 2013 2603
all 2604
all 2605
imp 2606 89
imp 2587 2607
imp 2608 89
imp 2609 89
all 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
all 2615
all 2616
all 2617
all 2618
* 173 395
s 2620
= 7 2621
imp 2622 89
all 2623
imp 2624 89
* 1 2621
+ 2626 5
= 402 2627
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
imp 2625 2632
imp 2633 89
imp 2634 2511
imp 745 2635
all 2636
all 2637
= 230 2552
imp 2639 89
all 2640
imp 2641 89
imp 2642 89
imp 2550 2643
imp 2644 89
imp 2645 2511
imp 1803 2646
imp 2638 2647
all 2648
all 2649
all 2650
all 2651
all 2652
all 2653
all 2654
imp 2041 2009
imp 2020 2656
imp 1935 2657
all 2658
all 2659
all 2660
all 2661
all 2662
all 2663
= 1262 1263
imp 2665 89
all 2666
imp 2667 89
imp 2668 1375
all 2669
all 2670
all 2671
all 2672
all 2673
* 561 117
s 2675
= 1382 2676
imp 2677 89
all 2678
imp 2679 89
* 1 2676
+ 2681 353
= 132 2682
imp 2683 89
all 2684
imp 2685 89
imp 2686 89
imp 2680 2687
imp 2688 89
* 561 5
s 2690
= 1262 2691
imp 2692 89
all 2693
imp 2694 89
* 1 2691
+ 2696 230
= 17 2697
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
imp 2695 2702
imp 2703 89
imp 2704 89
imp 2689 2705
imp 2706 89
imp 2707 89
imp 2674 2708
imp 2709 89
imp 2710 89
imp 1261 2711
imp 2712 89
imp 2713 89
imp 1249 2714
imp 2715 89
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
all 2734
imp 907 2735
all 2736
+ 1100 868
* 348 413
+ 51 2739
+ 2740 363
= 2738 2741
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
imp 2311 2748
imp 1190 2749
all 2750
all 2751
all 2752
all 2753
all 2754
+ 1100 786
+ 2740 746
= 2756 2757
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
all 2762
imp 2763 89
imp 2728 2764
all 2765
all 2766
all 2767
all 2768
* 117 51
* 17 0
* 348 2771
+ 2770 2772
+ 2773 776
= 2774 1166
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
* 117 0
* 17 51
+ 2782 2783
+ 2784 776
= 2785 778
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
imp 2781 2793
imp 2794 89
all 2795
all 2796
all 2797
* 667 402
* 570 395
* 348 2800
+ 2799 2801
* 1263 5
+ 2802 2803
* 1263 1
+ 230 2805
= 2804 2806
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
all 2811
imp 2812 89
* 667 395
* 570 402
+ 2814 2815
+ 2816 2803
+ 132 2805
= 2817 2818
imp 2819 89
all 2820
imp 2821 89
imp 2822 89
all 2823
imp 2824 89
imp 2825 89
imp 2813 2826
imp 2827 89
* 347 402
* 348 395
+ 2829 2830
+ 2831 2803
+ 398 2805
= 2832 2833
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
* 347 395
+ 402 2841
+ 2842 2803
+ 353 2805
= 2843 2844
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
imp 2840 2852
imp 2853 89
+ 1342 2803
+ 117 2805
= 2855 2856
imp 2857 89
all 2858
imp 2859 89
imp 2860 89
all 2861
imp 2862 89
+ 1356 2803
+ 17 2805
= 2864 2865
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
imp 2863 2873
imp 2874 89
* 667 398
* 570 353
* 348 2877
+ 2876 2878
+ 2879 2803
= 2880 2856
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
* 667 353
* 570 398
+ 2888 2889
+ 2890 2803
= 2891 2865
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
imp 2887 2899
imp 2900 89
imp 2875 2901
imp 2854 2902
imp 2828 2903
all 2904
all 2905
all 2906
all 2907
all 2908
all 2909
all 2910
all 2911
all 2912
all 2913
all 2914
v n18
= 174 2916
imp 2917 89
all 2918
imp 2919 89
= 7 2916
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
imp 2920 2925
imp 2926 89
v n19
* 2928 5
+ 1342 2929
* 2928 1
+ 117 2931
= 2930 2932
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
+ 1356 2929
+ 17 2931
= 2940 2941
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
imp 2939 2949
imp 2950 89
imp 2951 89
imp 2927 2952
imp 2953 89
imp 1328 2954
imp 1313 2955
imp 1298 2956
imp 1283 2957
imp 1441 2958
all 2959
all 2960
all 2961
all 2962
all 2963
imp 2964 1915
imp 2965 89
imp 2966 89
imp 1261 2967
imp 2968 89
imp 2969 89
imp 1249 2970
imp 2971 89
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
all 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
v n17
+ 2985 1343
= 1262 2986
imp 2987 89
all 2988
imp 2989 89
imp 2990 2958
all 2991
all 2992
all 2993
all 2994
all 2995
+ 1263 402
s 2997
* 2998 117
s 2999
= 1382 3000
imp 3001 89
all 3002
imp 3003 89
* 1 3000
+ 3005 353
= 132 3006
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
imp 3004 3011
imp 3012 89
* 2998 5
s 3014
= 1262 3015
imp 3016 89
all 3017
imp 3018 89
* 1 3015
+ 3020 230
= 17 3021
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
imp 3019 3026
imp 3027 89
imp 3028 89
imp 3013 3029
imp 3030 89
imp 3031 89
imp 2996 3032
imp 3033 89
imp 3034 89
imp 1261 3035
imp 3036 89
imp 3037 89
imp 1249 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
imp 3049 89
all 3050
imp 3051 89
* 395 230
* 398 132
* 348 3054
+ 3053 3055
* 570 5
+ 3056 3057
+ 117 579
= 3058 3059
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
* 395 132
* 398 230
+ 3067 3068
+ 3069 3057
+ 17 579
= 3070 3071
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
imp 3066 3079
imp 3080 89
imp 3052 3081
imp 2984 3082
all 3083
all 3084
all 3085
all 3086
all 3087
imp 2728 3088
all 3089
all 3090
all 3091
all 3092
= 1061 117
imp 3094 89
all 3095
imp 3096 89
= 1061 17
imp 3098 89
all 3099
imp 3100 89
= 1061 5
imp 3101 3102
= 25 347
imp 3104 89
all 3105
imp 3106 89
imp 3107 196
imp 3108 89
imp 3103 3109
imp 3110 89
= 174 402
imp 3112 89
all 3113
imp 3114 89
* 5 347
s 3116
+ 3117 1
= 3118 2137
imp 3119 89
all 3120
imp 3121 89
+ 2142 3116
= 132 3123
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
imp 3122 3128
imp 3129 89
imp 297 3130
imp 3115 3131
all 3132
all 3133
= 1382 2691
imp 3135 89
all 3136
imp 3137 89
+ 2696 353
= 17 3139
imp 3140 89
all 3141
imp 3142 89
imp 3143 89
imp 3138 3144
imp 3145 89
imp 3146 89
imp 3134 3147
imp 3148 89
imp 3149 89
imp 2131 3150
imp 3151 89
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
all 3156
imp 3157 89
imp 566 350
= 358 570
imp 3160 89
all 3161
imp 3162 89
+ 579 117
= 3164 349
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
imp 3163 3169
imp 3170 89
imp 574 3171
imp 3172 89
imp 3159 3173
imp 3174 89
= 1263 0
+ 397 667
= 1 3177
imp 3176 3178
= 352 1329
imp 3180 89
all 3181
imp 3182 89
+ 1613 5
+ 413 1263
= 3184 3185
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
imp 1337 3190
imp 3191 89
imp 3183 3192
imp 3193 89
imp 3179 3194
imp 3195 89
imp 3196 442
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
imp 297 3201
imp 2056 3202
all 3203
all 3204
* 1885 5
s 3206
= 1382 3207
imp 3208 89
all 3209
imp 3210 89
* 1 3207
+ 3212 353
= 17 3213
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
imp 3211 3218
imp 3219 89
imp 3220 89
imp 3205 3221
imp 3222 89
imp 3223 89
imp 390 3224
imp 3225 89
imp 3226 89
imp 3175 3227
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
all 3236
imp 3237 89
= 1262 1329
imp 3239 89
all 3240
imp 3241 89
= 174 2985
imp 3243 89
all 3244
imp 3245 89
= 7 2985
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
imp 3246 3251
imp 3252 89
* 2916 5
+ 1342 3254
* 2916 1
+ 117 3256
= 3255 3257
imp 3258 89
all 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
+ 1356 3254
+ 17 3256
= 3265 3266
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
all 3271
imp 3272 89
imp 3273 89
imp 3264 3274
imp 3275 89
imp 3276 89
imp 3253 3277
imp 3278 89
imp 1328 3279
imp 1313 3280
imp 1298 3281
imp 1283 3282
imp 3242 3283
all 3284
all 3285
all 3286
all 3287
all 3288
* 1885 117
s 3290
= 1382 3291
imp 3292 89
all 3293
imp 3294 89
* 1 3291
+ 3296 353
= 132 3297
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
imp 3295 3302
imp 3303 89
= 1262 3207
imp 3305 89
all 3306
imp 3307 89
+ 3212 230
= 17 3309
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
imp 3308 3314
imp 3315 89
imp 3316 89
imp 3304 3317
imp 3318 89
imp 3319 89
imp 3289 3320
imp 3321 89
imp 3322 89
imp 1261 3323
imp 3324 89
imp 3325 89
imp 1249 3326
imp 3327 89
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
imp 3337 89
all 3338
imp 3339 89
* 402 5
+ 132 3341
+ 1215 411
= 3342 3343
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
imp 3340 3350
imp 3238 3351
imp 3158 3352
all 3353
all 3354
all 3355
all 3356
all 3357
imp 3111 3358
imp 3101 3359
imp 1726 3360
imp 3097 3361
all 3362
all 3363
all 3364
imp 3365 89
imp 1234 3366
imp 3367 89
imp 3368 89
imp 1117 3369
imp 3370 89
imp 3371 89
imp 770 3372
imp 3373 89
hyp
mp 509 3375 3375
mp 770 3375 3375
mp 1117 3375 3375
mp 1234 3375 3375
mp 3365 3379 3375
intro 3380
mp 3368 3378 3381
intro 3382
mp 3371 3377 3383
intro 3384
mp 3374 3376 3385
intro 3386
intro 3387
= 174 1491
imp 3389 89
all 3390
imp 3391 89
imp 3392 3131
all 3393
all 3394
= 1382 1400
imp 3396 89
all 3397
imp 3398 89
+ 1405 353
= 17 3400
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
imp 3399 3405
imp 3406 89
imp 3407 89
imp 3395 3408
imp 3409 89
imp 3410 89
imp 2131 3411
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
s 570
= 174 3420
imp 3421 89
all 3422
imp 3423 89
imp 3424 3202
all 3425
all 3426
s 1885
* 3428 5
s 3429
= 1382 3430
imp 3431 89
all 3432
imp 3433 89
* 1 3430
+ 3435 353
= 17 3436
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
imp 3434 3441
imp 3442 89
imp 3443 89
imp 3427 3444
imp 3445 89
imp 3446 89
imp 390 3447
imp 3448 89
imp 3449 89
imp 3175 3450
imp 3451 89
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
imp 3461 3351
imp 3419 3462
all 3463
all 3464
all 3465
all 3466
imp 3357 3467
all 3468
imp 394 3131
all 3470
all 3471
= 1382 377
imp 3473 89
all 3474
imp 3475 89
+ 382 353
= 17 3477
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
imp 3476 3482
imp 3483 89
imp 3484 89
imp 3472 3485
imp 3486 89
imp 3487 89
imp 2131 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
imp 3493 89
all 3494
imp 3495 89
imp 396 350
= 358 402
imp 3498 89
all 3499
imp 3500 89
+ 411 117
= 3502 349
imp 3503 89
all 3504
imp 3505 89
imp 3506 89
imp 3501 3507
imp 3508 89
imp 406 3509
imp 3510 89
imp 3497 3511
imp 3512 89
= 667 0
+ 397 570
= 1 3515
imp 3514 3516
= 352 1263
imp 3518 89
all 3519
imp 3520 89
+ 2805 5
+ 413 667
= 3522 3523
imp 3524 89
all 3525
imp 3526 89
imp 3527 89
imp 1607 3528
imp 3529 89
imp 3521 3530
imp 3531 89
imp 3517 3532
imp 3533 89
imp 3534 442
imp 3535 89
imp 3536 89
all 3537
imp 3538 89
imp 297 3539
imp 394 3540
all 3541
all 3542
imp 3543 3485
imp 3544 89
imp 3545 89
imp 390 3546
imp 3547 89
imp 3548 89
imp 3513 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
all 3558
imp 3559 89
= 174 1454
imp 3561 89
all 3562
imp 3563 89
= 7 1454
imp 3565 89
all 3566
imp 3567 89
imp 3568 89
imp 3564 3569
imp 3570 89
* 2985 5
+ 1342 3572
* 2985 1
+ 117 3574
= 3573 3575
imp 3576 89
all 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
+ 1356 3572
+ 17 3574
= 3583 3584
imp 3585 89
all 3586
imp 3587 89
imp 3588 89
all 3589
imp 3590 89
imp 3591 89
imp 3582 3592
imp 3593 89
imp 3594 89
imp 3571 3595
imp 3596 89
imp 1328 3597
imp 1313 3598
imp 1298 3599
imp 1283 3600
imp 3242 3601
all 3602
all 3603
all 3604
all 3605
all 3606
imp 3607 3320
imp 3608 89
imp 3609 89
imp 1261 3610
imp 3611 89
imp 3612 89
imp 1249 3613
imp 3614 89
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
+ 132 1831
+ 1215 646
= 3628 3629
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
imp 3627 3636
imp 3560 3637
imp 3496 3638
all 3639
all 3640
all 3641
all 3642
ind 3357
+ 349 1831
= 3645 3629
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
+ 349 646
= 3628 3653
imp 3654 89
all 3655
imp 3656 89
imp 3657 89
all 3658
imp 3659 89
+ 230 3341
+ 349 411
= 3661 3662
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
+ 349 3341
+ 17 411
= 3670 3671
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
= 3661 3671
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
imp 3678 3685
imp 3669 3686
* 347 5
+ 353 3057
= 3689 3059
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
+ 117 3057
= 3697 3071
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
= 3689 3071
imp 3705 89
all 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
imp 3704 3711
imp 3696 3712
all 3713
+ 132 2060
= 3715 2062
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
+ 117 2060
= 3723 2071
imp 3724 89
all 3725
imp 3726 89
imp 3727 89
all 3728
imp 3729 89
= 3715 2071
imp 3731 89
all 3732
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
imp 3730 3737
imp 3722 3738
all 3739
all 3740
spec 822 353 3375
spec 3741 17 3742
spec 3714 349 3743
spec 3687 3688 3744
+ 132 1555
+ 349 548
= 3746 3747
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
= 548 353
imp 3755 89
all 3756
imp 3757 89
= 646 398
imp 3759 89
all 3760
imp 3761 89
+ 230 1831
= 3763 1863
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
imp 3770 3685
imp 3762 3771
= 411 395
imp 3773 89
all 3774
imp 3775 89
+ 117 3341
= 3777 3671
imp 3778 89
all 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3784 3704
imp 3776 3785
all 3786
= 579 117
imp 3788 89
all 3789
imp 3790 89
imp 785 3730
imp 3791 3792
all 3793
all 3794
spec 800 353 3375
spec 3795 230 3796
spec 3787 17 3797
spec 3772 349 3798
mp 3758 3799 3375
imp 538 483
+ 548 5
= 3802 349
imp 3803 89
all 3804
imp 3805 89
imp 3806 89
imp 1824 3807
imp 3808 89
imp 543 3809
imp 3810 89
imp 3801 3811
imp 3812 89
+ 17 1831
= 3814 3653
imp 3815 89
all 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
imp 3813 3821
imp 924 483
= 1022 349
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
imp 224 3828
imp 3829 89
imp 952 3830
imp 3831 89
imp 3823 3832
imp 3833 89
+ 349 493
= 1034 3835
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
all 3840
imp 3841 89
imp 3834 3842
all 3843
spec 1045 349 3375
spec 3844 230 3845
spec 3822 17 3846
imp 394 3202
all 3848
all 3849
imp 3850 464
imp 3851 89
imp 3852 89
imp 390 3853
imp 3854 89
imp 3855 89
imp 3175 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
imp 3867 3813
imp 663 350
= 358 667
imp 3870 89
all 3871
imp 3872 89
+ 676 117
= 3874 349
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
imp 3873 3879
imp 3880 89
imp 671 3881
imp 3882 89
imp 3869 3883
imp 3884 89
= 1329 0
imp 3886 400
= 352 1343
imp 3888 89
all 3889
imp 3890 89
= 7 1343
imp 3892 89
all 3893
imp 3894 89
+ 1346 5
= 3896 414
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
imp 3895 3901
imp 3902 89
imp 3891 3903
imp 3904 89
imp 3887 3905
imp 3906 89
imp 3907 442
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
imp 297 3912
imp 394 3913
all 3914
all 3915
imp 3916 464
imp 3917 89
imp 3918 89
imp 390 3919
imp 3920 89
imp 3921 89
imp 3885 3922
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
imp 636 483
= 7 395
imp 3935 89
all 3936
imp 3937 89
+ 646 5
= 3939 349
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
imp 3938 3944
imp 3945 89
imp 641 3946
imp 3947 89
imp 3934 3948
imp 3949 89
imp 3933 3950
all 3951
spec 508 230 3375
spec 3952 132 3953
spec 3868 17 3954
mp 3560 3955 3375
mp 375 3847 3956
mp 3754 3800 3957
mp 3660 3745 3958
refl 3688
law 3960
+ 17 3341
+ 1355 411
= 3962 3963
imp 3964 89
all 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
* 347 347
= 3971 1
+ 51 51
+ 51 3973
+ 51 3974
= 349 1
+ 3974 51
= 3977 1
+ 3973 51
+ 51 3979
= 3980 352
+ 3973 1
+ 51 352
= 3982 3983
+ 51 5
+ 3985 1
+ 51 8
= 3986 3987
all 3988
spec 23 51 3375
spec 3989 51 3990
spec 3984 51 3991
refl 3980
law 3993
subst 3981 3979 3974 3992 3994
+ 3974 1
+ 51 3982
= 3996 3997
spec 3989 3973 3990
spec 3998 51 3999
subst 3978 3980 3975 3995 4000
s 3974
= 1 3977
+ 3974 0
s 4004
= 4005 198
add0 3974
law 4007
refl 4005
law 4009
subst 4006 4004 3974 4008 4010
addS 3974 0
law 4012
subst 3978 4005 4002 4011 4013
refl 3977
law 4015
subst 4003 3977 4002 4014 4016
= 349 198
= 348 1
s 3973
= 1 3979
= 3979 1
+ 3973 0
s 4023
= 4024 198
add0 3973
law 4026
refl 4024
law 4028
subst 4025 4023 3973 4027 4029
addS 3973 0
law 4031
subst 4022 4024 4020 4030 4032
refl 3979
law 4034
subst 4021 3979 4020 4033 4035
= 348 198
= 1 3973
= 3973 1
+ 51 0
s 4040
= 4041 198
add0 51
law 4043
refl 4041
law 4045
subst 4042 4040 51 4044 4046
addS 51 0
law 4048
subst 4039 4041 347 4047 4049
refl 3973
law 4051
subst 4038 3973 347 4050 4052
refl 348
law 4054
subst 4037 347 3973 4053 4055
subst 4019 4020 3979 4036 4056
subst 4019 3979 3974 3992 4057
refl 349
law 4059
subst 4018 348 3974 4058 4060
subst 3976 4002 3977 4017 4061
subst 3976 3977 3975 4001 4062
subst 483 349 3975 4063 4060
* 3973 3973
= 4065 1
+ 3973 3973
spec 3984 3973 3991
* 51 3973
+ 4069 4069
= 4070 1
+ 3973 4069
= 4072 3982
= 4069 1
* 51 51
+ 4075 4075
= 4076 1
+ 51 4075
= 4078 352
spec 56 51 3375
refl 4078
law 4081
subst 4079 4075 51 4080 4082
+ 1 4075
= 4076 4084
refl 4076
law 4086
subst 4085 4075 51 4080 4087
subst 4077 4078 3973 4083 4088
* 51 352
+ 4075 55
= 4090 4091
* 51 8
+ 376 55
= 4093 4094
all 4095
spec 74 51 3375
spec 4096 51 4097
spec 4092 51 4098
subst 4074 4076 3973 4089 4099
refl 4072
law 4101
subst 4073 4069 3973 4100 4102
+ 1 4069
= 4070 4104
refl 4070
law 4106
subst 4105 4069 3973 4100 4107
subst 4071 4072 4067 4103 4108
* 3973 1
+ 55 55
= 4110 4111
* 3985 1
+ 55 59
= 4113 4114
all 4115
spec 80 51 3375
spec 4116 51 4117
spec 4112 3973 4118
subst 4066 4070 4067 4109 4119
subst 4066 4067 3975 4068 4120
* 3973 347
= 4122 4110
refl 4122
law 4124
subst 4123 347 3973 4053 4125
* 1 347
= 3971 4127
refl 3971
law 4129
subst 4128 347 3973 4053 4130
subst 3972 4122 4065 4126 4131
subst 3972 4065 3975 4121 4132
subst 3972 3975 349 4064 4133
+ 347 1831
= 4135 1855
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
+ 347 646
= 4135 4143
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
all 4148
imp 4149 89
+ 347 3341
+ 347 411
= 4151 4152
imp 4153 89
all 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
= 4151 3671
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
+ 3971 3341
+ 1565 411
= 4167 4168
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
imp 4166 4175
imp 4159 4176
+ 347 3057
+ 347 579
= 4178 4179
imp 4180 89
all 4181
imp 4182 89
imp 4183 89
all 4184
imp 4185 89
+ 1215 3057
+ 1565 579
= 4187 4188
imp 4189 89
all 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
imp 3704 4195
imp 4186 4196
all 4197
+ 347 2060
+ 132 676
= 4199 4200
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
+ 1215 2060
+ 151 676
= 4208 4209
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
imp 3730 4216
imp 4207 4217
all 4218
all 4219
+ 230 2803
= 4221 2818
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
+ 117 2803
= 4229 2865
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
+ 1148 2803
+ 151 2805
= 4237 4238
imp 4239 89
all 4240
imp 4241 89
imp 4242 89
all 4243
imp 4244 89
imp 4236 4245
imp 4228 4246
all 4247
all 4248
all 4249
spec 1163 353 3375
spec 4250 347 4251
spec 4220 347 4252
spec 4198 347 4253
spec 4177 5 4254
= 3962 3671
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
spec 1055 353 3375
spec 4262 347 4263
mp 4150 4255 4264
refl 5
law 4266
+ 132 411
= 3962 4268
imp 4269 89
all 4270
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
* 347 51
* 348 0
+ 4276 4277
= 4278 1
= 1 347
refl 347
law 4281
subst 4280 347 3973 4053 4282
+ 3973 4277
= 4284 3982
= 4277 1
* 3974 0
mul0 3974
law 4288
* 1 0
= 4277 4290
refl 4277
law 4292
subst 4291 348 3974 4058 4293
subst 4286 4287 0 4289 4294
refl 4284
law 4296
subst 4285 4277 0 4295 4297
+ 1 4277
= 4278 4299
= 4276 1
* 3973 51
= 4302 1
spec 4112 51 4118
subst 4303 4076 3973 4089 4304
= 4276 52
refl 4276
law 4307
subst 4306 347 3973 4053 4308
subst 4301 4302 3973 4305 4309
refl 4278
law 4311
subst 4300 4276 3973 4310 4312
subst 4279 4284 4023 4298 4313
subst 4279 4023 3973 4027 4314
subst 4279 3973 347 4283 4315
+ 4278 1831
= 4317 1855
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
* 347 0
+ 51 4325
+ 4326 1831
= 4327 1863
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
all 4332
imp 4333 89
imp 4334 89
imp 4324 4335
imp 4336 89
imp 4337 89
imp 1827 4338
= 1262 51
imp 4340 89
all 4341
imp 4342 89
imp 4343 3601
all 4344
all 4345
all 4346
all 4347
all 4348
s 1215
= 1382 4350
imp 4351 89
all 4352
imp 4353 89
* 1 4350
+ 4355 353
= 132 4356
imp 4357 89
all 4358
imp 4359 89
imp 4360 89
imp 4354 4361
imp 4362 89
s 3688
= 1262 4364
imp 4365 89
all 4366
imp 4367 89
* 1 4364
+ 4369 230
= 17 4370
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
imp 4368 4375
imp 4376 89
imp 4377 89
imp 4363 4378
imp 4379 89
imp 4380 89
imp 4349 4381
imp 4382 89
imp 4383 89
imp 1261 4384
imp 4385 89
imp 4386 89
imp 1249 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
imp 1599 3601
all 4402
all 4403
all 4404
all 4405
all 4406
imp 4407 2098
imp 4408 89
imp 4409 89
imp 1261 4410
imp 4411 89
imp 4412 89
imp 1249 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
all 4425
imp 4426 89
imp 1599 3283
all 4428
all 4429
all 4430
all 4431
all 4432
imp 4433 2098
imp 4434 89
imp 4435 89
imp 1261 4436
imp 4437 89
imp 4438 89
imp 1249 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
all 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 4343 3283
all 4454
all 4455
all 4456
all 4457
all 4458
= 1899 4350
imp 4460 89
all 4461
imp 4462 89
+ 4355 398
= 132 4464
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
imp 4463 4469
imp 4470 89
imp 4471 4378
imp 4472 89
imp 4473 89
imp 4459 4474
imp 4475 89
imp 4476 89
imp 1261 4477
imp 4478 89
imp 4479 89
imp 1249 4480
imp 4481 89
imp 4482 89
all 4483
imp 4484 89
imp 4485 89
all 4486
imp 4487 89
imp 4488 89
all 4489
imp 4490 89
imp 4491 89
all 4492
imp 4493 89
imp 3938 89
imp 645 4495
imp 4496 89
+ 4278 3341
= 4498 4268
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
all 4503
imp 4504 89
+ 4326 3341
= 4506 3671
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
imp 4505 4514
imp 4515 89
imp 4516 89
imp 4497 4517
imp 4518 89
imp 4494 4519
imp 4453 4520
imp 1599 2958
all 4522
all 4523
all 4524
all 4525
all 4526
imp 4527 2098
imp 4528 89
imp 4529 89
imp 1261 4530
imp 4531 89
imp 4532 89
imp 1249 4533
imp 4534 89
imp 4535 89
all 4536
imp 4537 89
imp 4538 89
all 4539
imp 4540 89
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
all 4545
imp 4546 89
imp 4343 2958
all 4548
all 4549
all 4550
all 4551
all 4552
imp 4553 4381
imp 4554 89
imp 4555 89
imp 1261 4556
imp 4557 89
imp 4558 89
imp 1249 4559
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
imp 410 89
imp 3115 4574
imp 4575 89
+ 4278 3057
= 4577 3059
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
all 4582
imp 4583 89
+ 4326 3057
= 4585 3071
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
imp 4584 4593
imp 4594 89
imp 4595 89
imp 4576 4596
imp 4597 89
imp 4573 4598
imp 4547 4599
all 4600
= 174 2928
imp 4602 89
all 4603
imp 4604 89
= 7 2928
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
imp 4605 4610
imp 4611 89
v n20
* 4613 5
+ 1342 4614
* 4613 1
+ 117 4616
= 4615 4617
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
+ 1356 4614
+ 17 4616
= 4625 4626
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
imp 4624 4634
imp 4635 89
imp 4636 89
imp 4612 4637
imp 4638 89
imp 1328 4639
imp 1313 4640
imp 1298 4641
imp 1283 4642
imp 1599 4643
all 4644
all 4645
all 4646
all 4647
all 4648
= 1899 377
imp 4650 89
all 4651
imp 4652 89
+ 382 398
= 17 4654
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
imp 4653 4659
imp 4660 89
imp 4661 89
imp 1249 4662
imp 4663 89
imp 4664 89
imp 4649 4665
imp 4666 89
imp 4667 89
imp 1261 4668
imp 4669 89
imp 4670 89
imp 1249 4671
imp 4672 89
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
imp 4343 4643
all 4686
all 4687
all 4688
all 4689
all 4690
imp 4691 4381
imp 4692 89
imp 4693 89
imp 1261 4694
imp 4695 89
imp 4696 89
imp 1249 4697
imp 4698 89
imp 4699 89
all 4700
imp 4701 89
imp 4702 89
all 4703
imp 4704 89
imp 4705 89
all 4706
imp 4707 89
imp 4708 89
all 4709
imp 4710 89
+ 4276 1341
+ 4712 2060
= 4713 2062
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
all 4718
imp 4719 89
+ 51 1355
+ 4721 2060
= 4722 2071
imp 4723 89
all 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
imp 4720 4730
imp 4731 89
imp 4732 89
imp 2059 4733
imp 4734 89
imp 4711 4735
imp 4685 4736
all 4737
all 4738
= 174 4613
imp 4740 89
all 4741
imp 4742 89
= 7 4613
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
imp 4743 4748
imp 4749 89
v n21
* 4751 5
+ 1342 4752
* 4751 1
+ 117 4754
= 4753 4755
imp 4756 89
all 4757
imp 4758 89
imp 4759 89
all 4760
imp 4761 89
+ 1356 4752
+ 17 4754
= 4763 4764
imp 4765 89
all 4766
imp 4767 89
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
imp 4762 4772
imp 4773 89
imp 4774 89
imp 4750 4775
imp 4776 89
imp 1328 4777
imp 1313 4778
imp 1298 4779
imp 1283 4780
imp 1599 4781
all 4782
all 4783
all 4784
all 4785
all 4786
= 1886 1236
imp 4788 89
all 4789
imp 4790 89
+ 1241 395
= 132 4792
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
imp 4791 4797
imp 4798 89
imp 4799 4662
imp 4800 89
imp 4801 89
imp 4787 4802
imp 4803 89
imp 4804 89
imp 1261 4805
imp 4806 89
imp 4807 89
imp 1249 4808
imp 4809 89
imp 4810 89
all 4811
imp 4812 89
imp 4813 89
all 4814
imp 4815 89
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
all 4820
imp 4821 89
imp 4343 4781
all 4823
all 4824
all 4825
all 4826
all 4827
imp 4828 4381
imp 4829 89
imp 4830 89
imp 1261 4831
imp 4832 89
imp 4833 89
imp 1249 4834
imp 4835 89
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
= 174 667
imp 4849 89
all 4850
imp 4851 89
imp 675 89
imp 4852 4853
imp 4854 89
imp 2875 89
imp 4855 4856
imp 4857 89
imp 4848 4858
imp 4822 4859
all 4860
all 4861
all 4862
= 174 4751
imp 4864 89
all 4865
imp 4866 89
= 7 4751
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
imp 4867 4872
imp 4873 89
v n22
* 4875 5
+ 1342 4876
* 4875 1
+ 117 4878
= 4877 4879
imp 4880 89
all 4881
imp 4882 89
imp 4883 89
all 4884
imp 4885 89
+ 1356 4876
+ 17 4878
= 4887 4888
imp 4889 89
all 4890
imp 4891 89
imp 4892 89
all 4893
imp 4894 89
imp 4895 89
imp 4886 4896
imp 4897 89
imp 4898 89
imp 4874 4899
imp 4900 89
imp 1328 4901
imp 1313 4902
imp 1298 4903
imp 1283 4904
imp 1441 4905
all 4906
all 4907
all 4908
all 4909
all 4910
imp 4911 1915
imp 4912 89
imp 4913 89
imp 1261 4914
imp 4915 89
imp 4916 89
imp 1249 4917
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
imp 1948 4905
all 4932
all 4933
all 4934
all 4935
all 4936
imp 4937 1989
imp 4938 89
imp 4939 89
imp 1261 4940
imp 4941 89
imp 4942 89
imp 1249 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
imp 4948 89
all 4949
imp 4950 89
imp 4951 89
all 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 4957 1636
imp 4931 4958
all 4959
all 4960
all 4961
all 4962
spec 2051 353 3375
spec 4963 0 4964
spec 4863 51 4965
spec 4739 0 4966
spec 4601 5 4967
spec 4521 1 4968
spec 2118 353 3375
mp 4427 4969 4970
= 1262 570
imp 4972 89
all 4973
imp 4974 89
imp 4975 3283
all 4976
all 4977
all 4978
all 4979
all 4980
* 231 117
s 4982
= 1899 4983
imp 4984 89
all 4985
imp 4986 89
* 1 4983
+ 4988 398
= 132 4989
imp 4990 89
all 4991
imp 4992 89
imp 4993 89
imp 4987 4994
imp 4995 89
= 1382 2242
imp 4997 89
all 4998
imp 4999 89
+ 2247 353
= 17 5001
imp 5002 89
all 5003
imp 5004 89
imp 5005 89
imp 5000 5006
imp 5007 89
imp 5008 89
imp 4996 5009
imp 5010 89
imp 5011 89
imp 4981 5012
imp 5013 89
imp 5014 89
imp 1261 5015
imp 5016 89
imp 5017 89
imp 1249 5018
imp 5019 89
imp 5020 89
all 5021
imp 5022 89
imp 5023 89
all 5024
imp 5025 89
imp 5026 89
all 5027
imp 5028 89
imp 5029 89
all 5030
imp 5031 89
imp 3472 2155
imp 5033 89
imp 5034 89
imp 2131 5035
imp 5036 89
imp 5037 89
all 5038
imp 5039 89
imp 5040 89
all 5041
imp 5042 89
imp 5043 2167
spec 2169 347 3375
spec 5044 117 5045
mp 3496 5046 3375
subst 5032 117 51 5047 3375
mp 4401 4971 5048
mp 4337 3375 3375
intro 5050
intro 5051
mp 4339 5049 5052
intro 5053
dne 5054
mp 4324 3375 3375
intro 5056
intro 5057
mp 4336 5055 5058
intro 5059
dne 5060
subst 4275 4278 347 4316 5061
subst 4166 5 5 4267 5062
mp 4142 4265 5063
subst 3970 3971 349 4134 5064
subst 3678 3688 3688 3961 5065
mp 3652 3959 5066
intro 5067
intro 5068
intro 5069
gen 5070
gen 5071
gen 5072
gen 5073
mp 3643 3644 5074
imp 2056 3131
all 5076
all 5077
= 358 3207
imp 5079 89
all 5080
imp 5081 89
+ 3212 117
= 17 5083
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
imp 5082 5088
imp 5089 89
imp 5090 89
imp 5078 5091
imp 5092 89
imp 5093 89
imp 2131 5094
imp 5095 89
imp 5096 89
all 5097
imp 5098 89
imp 5099 89
all 5100
imp 5101 89
= 132 4127
imp 5103 89
imp 5102 5104
imp 5105 89
imp 5106 89
all 5107
imp 3424 3131
all 5109
all 5110
= 358 3430
imp 5112 89
all 5113
imp 5114 89
+ 3435 117
= 17 5116
imp 5117 89
all 5118
imp 5119 89
imp 5120 89
imp 5115 5121
imp 5122 89
imp 5123 89
imp 5111 5124
imp 5125 89
imp 5126 89
imp 2131 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
imp 5132 89
all 5133
imp 5134 89
imp 4852 3131
all 5136
all 5137
= 358 1508
imp 5139 89
all 5140
imp 5141 89
+ 1513 117
= 17 5143
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
imp 5142 5148
imp 5149 89
imp 5150 89
imp 5138 5151
imp 5152 89
imp 5153 89
imp 2131 5154
imp 5155 89
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
all 5160
imp 5161 89
= 5 4127
imp 5163 89
imp 5162 5164
imp 5165 89
imp 5166 89
all 5167
imp 5168 89
imp 5135 5169
imp 2174 3131
all 5171
all 5172
imp 5173 2210
imp 5174 89
imp 5175 89
imp 2131 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
imp 1820 3131
all 5185
all 5186
imp 5187 2256
imp 5188 89
imp 5189 89
imp 2131 5190
imp 5191 89
imp 5192 89
all 5193
imp 5194 89
imp 5195 89
all 5196
imp 5197 89
imp 5198 5164
imp 5199 89
imp 5200 89
all 5201
imp 5202 89
imp 5184 5203
all 5204
spec 2278 347 3375
spec 5205 132 5206
spec 5170 117 5207
mp 3419 5208 3375
+ 230 3057
+ 1355 579
= 5210 5211
imp 5212 89
all 5213
imp 5214 89
imp 5215 89
all 5216
imp 5217 89
imp 3514 350
= 358 1263
imp 5220 89
all 5221
imp 5222 89
+ 2805 117
= 5224 349
imp 5225 89
all 5226
imp 5227 89
imp 5228 89
imp 5223 5229
imp 5230 89
imp 3521 5231
imp 5232 89
imp 5219 5233
imp 5234 89
= 1343 0
+ 397 1329
= 1 5237
imp 5236 5238
= 352 1442
imp 5240 89
all 5241
imp 5242 89
* 1442 1
+ 5244 5
+ 413 1343
= 5245 5246
imp 5247 89
all 5248
imp 5249 89
imp 5250 89
imp 1450 5251
imp 5252 89
imp 5243 5253
imp 5254 89
imp 5239 5255
imp 5256 89
imp 5257 442
imp 5258 89
imp 5259 89
all 5260
imp 5261 89
imp 297 5262
imp 1603 5263
all 5264
all 5265
* 3420 5
s 5267
= 229 5268
imp 5269 89
all 5270
imp 5271 89
* 1 5268
+ 5273 132
= 17 5274
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
imp 5272 5279
imp 5280 89
imp 5281 89
imp 5266 5282
imp 5283 89
imp 5284 89
imp 390 5285
imp 5286 89
imp 5287 89
imp 5235 5288
imp 5289 89
imp 5290 89
all 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
+ 734 398
= 132 5300
imp 396 5301
= 1262 402
imp 5303 89
all 5304
imp 5305 89
+ 411 230
= 5307 567
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
imp 5306 5312
imp 5313 89
imp 406 5314
imp 5315 89
imp 5302 5316
imp 5317 89
imp 5318 89
imp 5299 5319
imp 5320 89
imp 5321 89
all 5322
s 667
= 174 5324
imp 5325 89
all 5326
imp 5327 89
+ 397 1263
= 1 5329
imp 3886 5330
+ 413 1329
= 3896 5332
imp 5333 89
all 5334
imp 5335 89
imp 5336 89
imp 3895 5337
imp 5338 89
imp 3891 5339
imp 5340 89
imp 5331 5341
imp 5342 89
imp 5343 442
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
imp 297 5348
imp 5328 5349
all 5350
all 5351
= 1899 1972
imp 5353 89
all 5354
imp 5355 89
+ 1977 398
= 17 5357
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
imp 5356 5362
imp 5363 89
imp 5364 89
imp 5352 5365
imp 5366 89
imp 5367 89
imp 390 5368
imp 5369 89
imp 5370 89
imp 3885 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
imp 5379 89
all 5380
imp 5381 89
= 174 1264
imp 5383 89
all 5384
imp 5385 89
imp 5386 5263
all 5387
all 5388
s 3420
* 5390 5
s 5391
= 229 5392
imp 5393 89
all 5394
imp 5395 89
* 1 5392
+ 5397 132
= 17 5398
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
imp 5396 5403
imp 5404 89
imp 5405 89
imp 5389 5406
imp 5407 89
imp 5408 89
imp 390 5409
imp 5410 89
imp 5411 89
imp 5235 5412
imp 5413 89
imp 5414 89
all 5415
imp 5416 89
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
all 5421
imp 5422 89
imp 3176 350
= 358 1329
imp 5425 89
all 5426
imp 5427 89
+ 1613 117
= 5429 349
imp 5430 89
all 5431
imp 5432 89
imp 5433 89
imp 5428 5434
imp 5435 89
imp 3183 5436
imp 5437 89
imp 5424 5438
imp 5439 89
= 1442 0
+ 397 1343
= 1 5442
imp 5441 5443
= 352 1454
imp 5445 89
all 5446
imp 5447 89
+ 1457 5
+ 413 1442
= 5449 5450
imp 5451 89
all 5452
imp 5453 89
imp 5454 89
imp 3568 5455
imp 5456 89
imp 5448 5457
imp 5458 89
imp 5444 5459
imp 5460 89
imp 5461 442
imp 5462 89
imp 5463 89
all 5464
imp 5465 89
imp 297 5466
imp 1333 5467
all 5468
all 5469
* 5324 5
s 5471
= 229 5472
imp 5473 89
all 5474
imp 5475 89
* 1 5472
+ 5477 132
= 17 5478
imp 5479 89
all 5480
imp 5481 89
imp 5482 89
imp 5476 5483
imp 5484 89
imp 5485 89
imp 5470 5486
imp 5487 89
imp 5488 89
imp 390 5489
imp 5490 89
imp 5491 89
imp 5440 5492
imp 5493 89
imp 5494 89
all 5495
imp 5496 89
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
+ 734 395
= 5 5504
imp 566 5505
+ 579 17
= 5507 664
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
imp 2056 5512
imp 5513 89
imp 574 5514
imp 5515 89
imp 5506 5516
imp 5517 89
imp 5518 89
imp 5503 5519
imp 5520 89
imp 5521 89
all 5522
imp 5523 89
imp 5423 5524
imp 565 5467
all 5526
all 5527
imp 5528 618
imp 5529 89
imp 5530 89
imp 390 5531
imp 5532 89
imp 5533 89
imp 5440 5534
imp 5535 89
imp 5536 89
all 5537
imp 5538 89
imp 5539 89
all 5540
imp 5541 89
imp 5542 89
all 5543
imp 5544 89
imp 3886 350
= 358 1343
imp 5547 89
all 5548
imp 5549 89
+ 1346 117
= 5551 349
imp 5552 89
all 5553
imp 5554 89
imp 5555 89
imp 5550 5556
imp 5557 89
imp 3891 5558
imp 5559 89
imp 5546 5560
imp 5561 89
= 1454 0
+ 397 1442
= 1 5564
imp 5563 5565
= 352 2985
imp 5567 89
all 5568
imp 5569 89
+ 3574 5
+ 413 1454
= 5571 5572
imp 5573 89
all 5574
imp 5575 89
imp 5576 89
imp 3250 5577
imp 5578 89
imp 5570 5579
imp 5580 89
imp 5566 5581
imp 5582 89
imp 5583 442
imp 5584 89
imp 5585 89
all 5586
imp 5587 89
imp 297 5588
imp 662 5589
all 5590
all 5591
imp 5592 715
imp 5593 89
imp 5594 89
imp 390 5595
imp 5596 89
imp 5597 89
imp 5562 5598
imp 5599 89
imp 5600 89
all 5601
imp 5602 89
imp 5603 89
all 5604
imp 5605 89
imp 5606 89
all 5607
imp 5608 89
+ 734 402
= 5 5610
imp 663 5611
+ 676 17
= 5613 3515
imp 5614 89
all 5615
imp 5616 89
imp 5617 89
imp 4852 5618
imp 5619 89
imp 671 5620
imp 5621 89
imp 5612 5622
imp 5623 89
imp 5624 89
imp 5609 5625
imp 5626 89
imp 5627 89
all 5628
imp 5629 89
imp 5545 5630
all 5631
imp 5563 568
= 5571 581
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
imp 3250 5638
imp 5639 89
imp 5570 5640
imp 5641 89
imp 5633 5642
imp 5643 89
imp 5644 442
imp 5645 89
imp 5646 89
all 5647
imp 5648 89
imp 297 5649
imp 565 5650
all 5651
all 5652
imp 5653 618
imp 5654 89
imp 5655 89
imp 390 5656
imp 5657 89
imp 5658 89
imp 5562 5659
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
imp 5236 350
= 358 1442
imp 5672 89
all 5673
imp 5674 89
+ 5244 117
= 5676 349
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
imp 5675 5681
imp 5682 89
imp 5243 5683
imp 5684 89
imp 5671 5685
imp 5686 89
= 2985 0
imp 5688 665
= 352 2916
imp 5690 89
all 5691
imp 5692 89
+ 3256 5
= 5694 678
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
imp 2924 5699
imp 5700 89
imp 5693 5701
imp 5702 89
imp 5689 5703
imp 5704 89
imp 5705 442
imp 5706 89
imp 5707 89
all 5708
imp 5709 89
imp 297 5710
imp 662 5711
all 5712
all 5713
imp 5714 715
imp 5715 89
imp 5716 89
imp 390 5717
imp 5718 89
imp 5719 89
imp 5687 5720
imp 5721 89
imp 5722 89
all 5723
imp 5724 89
imp 5725 89
all 5726
imp 5727 89
imp 5728 89
all 5729
imp 5730 89
imp 3514 736
+ 2805 17
= 5733 748
imp 5734 89
all 5735
imp 5736 89
imp 5737 89
imp 1603 5738
imp 5739 89
imp 3521 5740
imp 5741 89
imp 5732 5742
imp 5743 89
imp 5744 89
imp 5731 5745
imp 5746 89
imp 5747 89
all 5748
imp 5749 89
imp 5670 5750
all 5751
all 5752
spec 769 398 3375
spec 5753 353 5754
spec 5632 230 5755
spec 5525 117 5756
mp 5382 5757 3375
+ 353 2060
+ 1218 676
= 5759 5760
imp 5761 89
all 5762
imp 5763 89
imp 5764 89
all 5765
imp 5766 89
imp 3242 4905
all 5768
all 5769
all 5770
all 5771
all 5772
imp 5773 3320
imp 5774 89
imp 5775 89
imp 1261 5776
imp 5777 89
imp 5778 89
imp 1249 5779
imp 5780 89
imp 5781 89
all 5782
imp 5783 89
imp 5784 89
all 5785
imp 5786 89
imp 5787 89
all 5788
imp 5789 89
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
all 5794
imp 5795 89
imp 5796 89
all 5797
= 174 4875
imp 5799 89
all 5800
imp 5801 89
= 7 4875
imp 5803 89
all 5804
imp 5805 89
imp 5806 89
imp 5802 5807
imp 5808 89
v n23
* 5810 5
+ 1342 5811
* 5810 1
+ 117 5813
= 5812 5814
imp 5815 89
all 5816
imp 5817 89
imp 5818 89
all 5819
imp 5820 89
+ 1356 5811
+ 17 5813
= 5822 5823
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
imp 5830 89
imp 5821 5831
imp 5832 89
imp 5833 89
imp 5809 5834
imp 5835 89
imp 1328 5836
imp 1313 5837
imp 1298 5838
imp 1283 5839
imp 2668 5840
all 5841
all 5842
all 5843
all 5844
all 5845
imp 5846 2708
imp 5847 89
imp 5848 89
imp 1261 5849
imp 5850 89
imp 5851 89
imp 1249 5852
imp 5853 89
imp 5854 89
all 5855
imp 5856 89
imp 5857 89
all 5858
imp 5859 89
imp 5860 89
all 5861
imp 5862 89
imp 5863 89
all 5864
imp 5865 89
imp 5866 89
all 5867
imp 5868 89
imp 5869 89
all 5870
imp 5871 89
spec 2736 402 3375
= 1061 570
imp 5874 89
all 5875
imp 5876 89
= 352 347
imp 5878 89
all 5879
imp 5880 89
imp 3102 89
all 5882
imp 5883 89
imp 5884 907
imp 5881 5885
imp 113 907
imp 952 5887
all 5888
spec 130 51 3375
spec 5889 347 5890
spec 5886 402 5891
spec 107 51 3375
mp 5881 5892 5893
mp 5877 5894 3375
mp 574 5873 5895
spec 5872 5 5896
+ 398 2803
+ 1841 2805
= 5898 5899
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
all 5904
imp 5905 89
+ 395 1611
+ 1828 1613
= 5907 5908
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
all 5913
imp 5914 89
+ 347 395
+ 5916 1611
+ 347 1828
+ 5918 1613
= 5917 5919
imp 5920 89
all 5921
imp 5922 89
imp 5923 89
all 5924
imp 5925 89
+ 17 402
+ 5927 1344
+ 17 2841
+ 5929 1346
= 5928 5930
imp 5931 89
all 5932
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
+ 402 1344
+ 2841 1346
= 5938 5939
imp 5940 89
all 5941
imp 5942 89
imp 5943 89
all 5944
imp 5945 89
imp 5937 5946
+ 17 570
* 1442 5
+ 5948 5949
+ 854 5244
= 5950 5951
imp 5952 89
all 5953
imp 5954 89
imp 5955 89
all 5956
imp 5957 89
+ 570 5949
+ 117 5244
= 5959 5960
imp 5961 89
all 5962
imp 5963 89
imp 5964 89
all 5965
imp 5966 89
imp 5958 5967
all 5968
+ 852 1455
+ 854 1457
= 5970 5971
imp 5972 89
all 5973
imp 5974 89
imp 5975 89
all 5976
imp 5977 89
+ 132 1455
= 5979 1458
imp 5980 89
all 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
imp 5978 5986
all 5987
all 5988
spec 1759 667 3375
spec 5989 353 5990
spec 5969 1218 5991
spec 5947 347 5992
+ 347 402
+ 5994 1344
= 5995 1358
imp 5996 89
all 5997
imp 5998 89
imp 5999 89
all 6000
imp 6001 89
+ 1218 347
+ 347 1218
+ 1841 347
= 6005 1
+ 230 230
+ 51 6007
+ 51 6008
+ 347 1841
= 1 6010
= 6010 1
+ 3973 6007
spec 3984 6007 3991
+ 3973 1218
+ 3973 1841
= 6016 3982
= 1841 1
* 3973 230
* 3973 353
= 6020 1
* 51 230
+ 6022 6022
* 51 353
+ 6024 6024
= 6025 1
+ 230 6022
+ 353 6024
+ 353 1
= 6028 6029
spec 56 230 3375
refl 6027
law 6032
subst 6030 6022 230 6031 6033
+ 1 6024
= 6025 6035
refl 6023
law 6037
subst 6036 6022 230 6031 6038
subst 6026 6027 6007 6034 6039
spec 4112 230 4118
subst 6021 6023 6007 6040 6041
* 1 353
= 1841 6043
refl 1218
law 6045
subst 6044 347 3973 4053 6046
subst 6018 6019 6007 6042 6047
refl 6015
law 6049
subst 6017 1218 6007 6048 6050
+ 1 1841
= 6010 6052
refl 6004
law 6054
subst 6053 347 3973 4053 6055
subst 6012 6015 6013 6051 6056
subst 6012 6013 6009 6014 6057
subst 6011 6004 6009 6058 6055
+ 6007 3973
+ 353 353
+ 6061 3973
= 6062 1
+ 51 230
+ 51 6064
+ 230 6065
+ 51 353
+ 51 6067
+ 353 6068
= 6069 1
+ 230 6064
+ 51 6071
+ 353 6067
+ 51 6073
= 6074 352
+ 353 352
+ 51 6029
= 6076 6077
+ 398 8
+ 398 1
+ 5 6080
= 6079 6081
all 6082
spec 34 230 3375
spec 6083 51 6084
spec 6078 230 6085
refl 6072
law 6087
subst 6075 6071 6008 6086 6088
spec 6078 6064 6085
subst 6070 6072 6009 6089 6090
+ 230 3973
+ 230 6092
+ 353 3973
+ 353 6094
= 6095 6029
= 6094 1
+ 230 51
+ 51 6098
+ 353 51
+ 51 6100
= 6101 352
+ 1 353
= 6029 6103
spec 15 230 3375
spec 6104 51 6105
refl 6099
law 6107
subst 6102 6098 6064 6106 6108
spec 6078 51 6085
subst 6097 6099 6065 6109 6110
refl 6093
law 6112
subst 6096 6092 6065 6111 6113
+ 6061 1
+ 353 6029
= 6115 6116
+ 398 5
+ 6118 1
= 6119 6079
all 6120
spec 23 230 3375
spec 6121 230 6122
spec 6117 3973 6123
subst 6063 6093 6066 6114 6124
subst 6063 6066 6009 6091 6125
+ 6007 347
+ 6061 347
= 6128 6115
refl 6127
law 6130
subst 6129 347 3973 4053 6131
+ 1 347
= 6005 6133
refl 6003
law 6135
subst 6134 1218 6007 6048 6136
subst 6006 6127 6060 6132 6137
subst 6006 6060 6009 6126 6138
subst 6006 6009 6004 6059 6139
+ 17 1344
+ 2841 347
+ 6142 1346
= 6141 6143
imp 6144 89
all 6145
imp 6146 89
imp 6147 89
all 6148
imp 6149 89
+ 353 347
+ 347 353
+ 398 347
= 6153 1
+ 347 398
= 1 6155
= 6155 1
+ 3973 353
spec 3984 353 3991
+ 1 398
= 6155 6160
refl 6152
law 6162
subst 6161 347 3973 4053 6163
subst 6157 6158 6068 6159 6164
subst 6156 6152 6068 6165 6163
+ 398 3973
= 6167 1
+ 398 51
+ 51 6169
= 6170 352
= 6080 6160
spec 15 353 3375
spec 6172 51 6173
refl 6101
law 6175
subst 6171 6100 6067 6174 6176
+ 398 352
+ 51 6080
= 6178 6179
+ 395 8
+ 395 1
+ 5 6182
= 6181 6183
all 6184
spec 34 353 3375
spec 6185 51 6186
spec 6180 51 6187
subst 6168 6101 6068 6177 6188
= 6153 6080
refl 6151
law 6191
subst 6190 347 3973 4053 6192
subst 6154 6094 6068 6189 6193
subst 6154 6068 6152 6166 6194
+ 1180 1611
+ 1828 347
+ 6197 1613
= 6196 6198
imp 6199 89
all 6200
imp 6201 89
imp 6202 89
all 6203
imp 6204 89
+ 395 347
+ 6206 1611
+ 1180 1613
= 6207 6208
imp 6209 89
all 6210
imp 6211 89
imp 6212 89
all 6213
imp 6214 89
+ 402 347
+ 6216 1344
+ 1178 1346
= 6217 6218
imp 6219 89
all 6220
imp 6221 89
imp 6222 89
all 6223
imp 6224 89
+ 1178 1344
= 6226 1358
imp 6227 89
all 6228
imp 6229 89
imp 6230 89
all 6231
imp 6232 89
= 6217 1358
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
imp 6233 6240
imp 6225 6241
+ 570 347
+ 6243 5949
= 6244 5960
imp 6245 89
all 6246
imp 6247 89
imp 6248 89
all 6249
imp 6250 89
+ 117 5949
+ 17 5244
= 6252 6253
imp 6254 89
all 6255
imp 6256 89
imp 6257 89
all 6258
imp 6259 89
= 6244 6253
imp 6261 89
all 6262
imp 6263 89
imp 6264 89
all 6265
imp 6266 89
imp 6260 6267
imp 6251 6268
all 6269
+ 117 1455
= 6271 1467
imp 6272 89
all 6273
imp 6274 89
imp 6275 89
all 6276
imp 6277 89
= 5979 1467
imp 6279 89
all 6280
imp 6281 89
imp 6282 89
all 6283
imp 6284 89
imp 6278 6285
imp 5986 6286
all 6287
all 6288
spec 822 667 3375
spec 6289 6151 6290
spec 6270 413 6291
spec 6242 6003 6292
= 353 581
imp 663 6294
= 1899 667
imp 6296 89
all 6297
imp 6298 89
+ 676 398
+ 1100 570
= 6300 6301
imp 6302 89
all 6303
imp 6304 89
imp 6305 89
imp 6299 6306
imp 6307 89
imp 671 6308
imp 6309 89
imp 6295 6310
imp 6311 89
= 1061 667
imp 6313 89
all 6314
imp 6315 89
= 5994 570
imp 6316 6317
+ 667 1
= 6319 347
imp 6320 89
all 6321
imp 6322 89
imp 6323 566
imp 6324 89
imp 6318 6325
imp 6326 89
= 2805 667
imp 6328 89
all 6329
imp 6330 89
= 1613 1263
imp 6332 89
all 6333
imp 6334 89
= 1061 1263
imp 6336 89
all 6337
imp 6338 89
+ 347 570
= 6340 667
imp 6339 6341
+ 1263 1
= 6343 347
imp 6344 89
all 6345
imp 6346 89
imp 6347 663
imp 6348 89
imp 6342 6349
imp 6350 89
= 1 6301
imp 3514 6352
+ 1180 667
= 3522 6354
imp 6355 89
all 6356
imp 6357 89
imp 6358 89
imp 1607 6359
imp 6360 89
imp 3521 6361
imp 6362 89
imp 6353 6363
imp 6364 89
+ 1098 1344
= 6366 6218
imp 6367 89
all 6368
imp 6369 89
imp 6370 89
all 6371
imp 6372 89
imp 6365 6373
imp 6351 6374
imp 6339 6375
imp 6335 6376
= 1346 1329
imp 6378 89
all 6379
imp 6380 89
= 1061 1329
imp 6382 89
all 6383
imp 6384 89
+ 347 667
= 6386 1263
imp 6385 6387
+ 1329 1
= 6389 347
imp 6390 89
all 6391
imp 6392 89
imp 6393 3514
imp 6394 89
imp 6388 6395
imp 6396 89
+ 1098 5949
+ 1100 5244
= 6398 6399
imp 6400 89
all 6401
imp 6402 89
imp 6403 89
all 6404
imp 6405 89
imp 3196 6406
imp 6397 6407
imp 6385 6408
imp 6381 6409
all 6410
= 5244 1343
imp 6412 89
all 6413
imp 6414 89
= 1061 1343
imp 6416 89
all 6417
imp 6418 89
= 1066 1329
imp 6419 6420
+ 1343 1
= 6422 347
imp 6423 89
all 6424
imp 6425 89
imp 6426 482
imp 6427 89
imp 6421 6428
imp 6429 89
imp 3886 1079
= 3896 1086
imp 6432 89
all 6433
imp 6434 89
imp 6435 89
imp 3895 6436
imp 6437 89
imp 3891 6438
imp 6439 89
imp 6431 6440
imp 6441 89
+ 1098 1455
+ 1100 1457
= 6443 6444
imp 6445 89
all 6446
imp 6447 89
imp 6448 89
all 6449
imp 6450 89
imp 6442 6451
imp 6430 6452
imp 6419 6453
imp 6415 6454
all 6455
all 6456
= 1457 132
imp 6458 89
all 6459
imp 6460 89
+ 1098 3572
+ 1100 3574
= 6462 6463
imp 6464 89
all 6465
imp 6466 89
imp 6467 89
all 6468
imp 6469 89
imp 1097 6470
imp 1076 6471
imp 1065 6472
imp 6461 6473
all 6474
all 6475
all 6476
spec 1116 667 3375
spec 6477 570 6478
spec 6457 402 6479
spec 6411 17 6480
spec 6377 353 6481
mp 6331 6482 3375
mp 6316 6483 3375
mp 6327 6484 3375
mp 6312 6485 3375
mp 6215 6293 6486
* 1215 1215
+ 6488 1611
= 6489 6198
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
all 6494
imp 6495 89
+ 6488 1613
= 6196 6497
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
all 6502
imp 6503 89
* 1355 1355
+ 6505 1346
= 6226 6506
imp 6507 89
all 6508
imp 6509 89
imp 6510 89
all 6511
imp 6512 89
+ 6505 1344
= 6514 1358
imp 6515 89
all 6516
imp 6517 89
imp 6518 89
all 6519
imp 6520 89
imp 6521 6233
imp 6513 6522
* 353 353
+ 6524 5949
= 6525 5960
imp 6526 89
all 6527
imp 6528 89
imp 6529 89
all 6530
imp 6531 89
= 6525 6253
imp 6533 89
all 6534
imp 6535 89
imp 6536 89
all 6537
imp 6538 89
imp 6260 6539
imp 6532 6540
all 6541
* 3688 3688
spec 6289 413 6290
spec 6542 6543 6544
spec 6523 6003 6545
+ 132 1611
+ 1215 1613
= 6547 6548
imp 6549 89
all 6550
imp 6551 89
imp 6552 89
all 6553
imp 6554 89
+ 230 1344
+ 1355 1346
= 6556 6557
imp 6558 89
all 6559
imp 6560 89
imp 6561 89
all 6562
imp 6563 89
= 6556 1358
imp 6565 89
all 6566
imp 6567 89
imp 6568 89
all 6569
imp 6570 89
* 1355 17
+ 6572 1346
= 6226 6573
imp 6574 89
all 6575
imp 6576 89
imp 6577 89
all 6578
imp 6579 89
imp 6571 6580
imp 6564 6581
+ 353 5949
+ 1218 5244
= 6583 6584
imp 6585 89
all 6586
imp 6587 89
imp 6588 89
all 6589
imp 6590 89
* 353 117
+ 6592 5949
* 1218 17
+ 6594 5244
= 6593 6595
imp 6596 89
all 6597
imp 6598 89
imp 6599 89
all 6600
imp 6601 89
imp 6260 6602
imp 6591 6603
all 6604
+ 398 1455
+ 132 1457
= 6606 6607
imp 6608 89
all 6609
imp 6610 89
imp 6611 89
all 6612
imp 6613 89
* 398 117
+ 6615 1455
+ 151 1457
= 6616 6617
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
all 6622
imp 6623 89
imp 6278 6624
imp 6614 6625
all 6626
all 6627
+ 230 3572
+ 132 3574
= 6629 6630
imp 6631 89
all 6632
imp 6633 89
imp 6634 89
all 6635
imp 6636 89
+ 117 3572
= 6638 3584
imp 6639 89
all 6640
imp 6641 89
imp 6642 89
all 6643
imp 6644 89
+ 1148 3572
+ 151 3574
= 6646 6647
imp 6648 89
all 6649
imp 6650 89
imp 6651 89
all 6652
imp 6653 89
imp 6645 6654
imp 6637 6655
all 6656
all 6657
all 6658
spec 1163 667 3375
spec 6659 17 6660
spec 6628 3688 6661
spec 6605 17 6662
spec 6582 3688 6663
= 174 1343
imp 6665 89
all 6666
imp 6667 89
imp 6668 5589
all 6669
all 6670
* 1264 5
s 6672
= 1382 6673
imp 6674 89
all 6675
imp 6676 89
* 1 6673
+ 6678 353
= 17 6679
imp 6680 89
all 6681
imp 6682 89
imp 6683 89
imp 6677 6684
imp 6685 89
imp 6686 89
imp 6671 6687
imp 6688 89
imp 6689 89
imp 390 6690
imp 6691 89
imp 6692 89
imp 5562 6693
imp 6694 89
imp 6695 89
all 6696
imp 6697 89
imp 6698 89
all 6699
imp 6700 89
imp 6701 89
all 6702
imp 6703 89
imp 1333 3131
all 6705
all 6706
= 1382 5472
imp 6708 89
all 6709
imp 6710 89
+ 5477 353
= 17 6712
imp 6713 89
all 6714
imp 6715 89
imp 6716 89
imp 6711 6717
imp 6718 89
imp 6719 89
imp 6707 6720
imp 6721 89
imp 6722 89
imp 2131 6723
imp 6724 89
imp 6725 89
all 6726
imp 6727 89
imp 6728 89
all 6729
imp 6730 89
imp 6668 3131
all 6732
all 6733
= 1899 6673
imp 6735 89
all 6736
imp 6737 89
+ 6678 398
= 17 6739
imp 6740 89
all 6741
imp 6742 89
imp 6743 89
imp 6738 6744
imp 6745 89
imp 6746 89
imp 6734 6747
imp 6748 89
imp 6749 89
imp 2131 6750
imp 6751 89
imp 6752 89
all 6753
imp 6754 89
imp 6755 89
all 6756
imp 6757 89
+ 397 1454
= 1 6759
imp 5688 6760
+ 413 2985
= 5694 6762
imp 6763 89
all 6764
imp 6765 89
imp 6766 89
imp 2924 6767
imp 6768 89
imp 5693 6769
imp 6770 89
imp 6761 6771
imp 6772 89
imp 6773 442
imp 6774 89
imp 6775 89
all 6776
imp 6777 89
imp 297 6778
imp 1446 6779
all 6780
all 6781
s 1329
* 6783 5
s 6784
= 1899 6785
imp 6786 89
all 6787
imp 6788 89
* 1 6785
+ 6790 398
= 17 6791
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
imp 6789 6796
imp 6797 89
imp 6798 89
imp 6782 6799
imp 6800 89
imp 6801 89
imp 390 6802
imp 6803 89
imp 6804 89
imp 5687 6805
imp 6806 89
imp 6807 89
all 6808
imp 6809 89
imp 6810 89
all 6811
imp 6812 89
imp 6813 89
all 6814
imp 6815 89
imp 1441 5840
all 6817
all 6818
all 6819
all 6820
all 6821
= 1899 1493
imp 6823 89
all 6824
imp 6825 89
+ 1498 398
= 132 6827
imp 6828 89
all 6829
imp 6830 89
imp 6831 89
imp 6826 6832
imp 6833 89
imp 6834 1522
imp 6835 89
imp 6836 89
imp 6822 6837
imp 6838 89
imp 6839 89
imp 1261 6840
imp 6841 89
imp 6842 89
imp 1249 6843
imp 6844 89
imp 6845 89
all 6846
imp 6847 89
imp 6848 89
all 6849
imp 6850 89
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
all 6855
imp 6856 89
imp 6857 6564
imp 6816 6858
imp 6758 6859
imp 1446 3131
all 6861
all 6862
= 1886 6785
imp 6864 89
all 6865
imp 6866 89
+ 6790 395
= 17 6868
imp 6869 89
all 6870
imp 6871 89
imp 6872 89
imp 6867 6873
imp 6874 89
imp 6875 89
imp 6863 6876
imp 6877 89
imp 6878 89
imp 2131 6879
imp 6880 89
imp 6881 89
all 6882
imp 6883 89
imp 6884 89
all 6885
imp 6886 89
imp 5441 350
= 358 1454
imp 6889 89
all 6890
imp 6891 89
+ 1457 117
= 6893 349
imp 6894 89
all 6895
imp 6896 89
imp 6897 89
imp 6892 6898
imp 6899 89
imp 5448 6900
imp 6901 89
imp 6888 6902
imp 6903 89
= 2916 0
+ 397 2985
= 1 6906
imp 6905 6907
= 352 2928
imp 6909 89
all 6910
imp 6911 89
+ 2931 5
+ 413 2916
= 6913 6914
imp 6915 89
all 6916
imp 6917 89
imp 6918 89
imp 4609 6919
imp 6920 89
imp 6912 6921
imp 6922 89
imp 6908 6923
imp 6924 89
imp 6925 442
imp 6926 89
imp 6927 89
all 6928
imp 6929 89
imp 297 6930
imp 3564 6931
all 6932
all 6933
* 1944 5
s 6935
= 1886 6936
imp 6937 89
all 6938
imp 6939 89
* 1 6936
+ 6941 395
= 17 6942
imp 6943 89
all 6944
imp 6945 89
imp 6946 89
imp 6940 6947
imp 6948 89
imp 6949 89
imp 6934 6950
imp 6951 89
imp 6952 89
imp 390 6953
imp 6954 89
imp 6955 89
imp 6904 6956
imp 6957 89
imp 6958 89
all 6959
imp 6960 89
imp 6961 89
all 6962
imp 6963 89
imp 6964 89
all 6965
imp 6966 89
= 1262 1442
imp 6968 89
all 6969
imp 6970 89
= 174 5810
imp 6972 89
all 6973
imp 6974 89
= 7 5810
imp 6976 89
all 6977
imp 6978 89
imp 6979 89
imp 6975 6980
imp 6981 89
v n24
* 6983 5
+ 1342 6984
* 6983 1
+ 117 6986
= 6985 6987
imp 6988 89
all 6989
imp 6990 89
imp 6991 89
all 6992
imp 6993 89
+ 1356 6984
+ 17 6986
= 6995 6996
imp 6997 89
all 6998
imp 6999 89
imp 7000 89
all 7001
imp 7002 89
imp 7003 89
imp 6994 7004
imp 7005 89
imp 7006 89
imp 6982 7007
imp 7008 89
imp 1328 7009
imp 1313 7010
imp 1298 7011
imp 1283 7012
imp 6971 7013
all 7014
all 7015
all 7016
all 7017
all 7018
* 3420 117
s 7020
= 1382 7021
imp 7022 89
all 7023
imp 7024 89
* 1 7021
+ 7026 353
= 132 7027
imp 7028 89
all 7029
imp 7030 89
imp 7031 89
imp 7025 7032
imp 7033 89
= 1262 5268
imp 7035 89
all 7036
imp 7037 89
+ 5273 230
= 17 7039
imp 7040 89
all 7041
imp 7042 89
imp 7043 89
imp 7038 7044
imp 7045 89
imp 7046 89
imp 7034 7047
imp 7048 89
imp 7049 89
imp 7019 7050
imp 7051 89
imp 7052 89
imp 1261 7053
imp 7054 89
imp 7055 89
imp 1249 7056
imp 7057 89
imp 7058 89
all 7059
imp 7060 89
imp 7061 89
all 7062
imp 7063 89
imp 7064 89
all 7065
imp 7066 89
imp 7067 89
all 7068
imp 7069 89
+ 1215 5244
= 6583 7071
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
all 7076
imp 7077 89
imp 7070 7078
imp 6967 7079
imp 6887 7080
all 7081
imp 3564 3131
all 7083
all 7084
+ 1491 1
= 7086 6936
imp 7087 89
all 7088
imp 7089 89
+ 6941 402
= 17 7091
imp 7092 89
all 7093
imp 7094 89
imp 7095 89
imp 7090 7096
imp 7097 89
imp 7098 89
imp 7085 7099
imp 7100 89
imp 7101 89
imp 2131 7102
imp 7103 89
imp 7104 89
all 7105
imp 7106 89
imp 7107 89
all 7108
imp 7109 89
imp 5563 350
= 358 2985
imp 7112 89
all 7113
imp 7114 89
+ 3574 117
= 7116 349
imp 7117 89
all 7118
imp 7119 89
imp 7120 89
imp 7115 7121
imp 7122 89
imp 5570 7123
imp 7124 89
imp 7111 7125
imp 7126 89
= 2928 0
+ 397 2916
= 1 7129
imp 7128 7130
= 352 4613
imp 7132 89
all 7133
imp 7134 89
+ 4616 5
+ 413 2928
= 7136 7137
imp 7138 89
all 7139
imp 7140 89
imp 7141 89
imp 4747 7142
imp 7143 89
imp 7135 7144
imp 7145 89
imp 7131 7146
imp 7147 89
imp 7148 442
imp 7149 89
imp 7150 89
all 7151
imp 7152 89
imp 297 7153
imp 3246 7154
all 7155
all 7156
s 1442
* 7158 5
s 7159
= 1382 7160
imp 7161 89
all 7162
imp 7163 89
* 1 7160
+ 7165 353
= 17 7166
imp 7167 89
all 7168
imp 7169 89
imp 7170 89
imp 7164 7171
imp 7172 89
imp 7173 89
imp 7157 7174
imp 7175 89
imp 7176 89
imp 390 7177
imp 7178 89
imp 7179 89
imp 7127 7180
imp 7181 89
imp 7182 89
all 7183
imp 7184 89
imp 7185 89
all 7186
imp 7187 89
imp 7188 89
all 7189
imp 7190 89
= 1262 1454
imp 7192 89
all 7193
imp 7194 89
= 174 6983
imp 7196 89
all 7197
imp 7198 89
= 7 6983
imp 7200 89
all 7201
imp 7202 89
imp 7203 89
imp 7199 7204
imp 7205 89
v n25
* 7207 5
+ 1342 7208
* 7207 1
+ 117 7210
= 7209 7211
imp 7212 89
all 7213
imp 7214 89
imp 7215 89
all 7216
imp 7217 89
+ 1356 7208
+ 17 7210
= 7219 7220
imp 7221 89
all 7222
imp 7223 89
imp 7224 89
all 7225
imp 7226 89
imp 7227 89
imp 7218 7228
imp 7229 89
imp 7230 89
imp 7206 7231
imp 7232 89
imp 1328 7233
imp 1313 7234
imp 1298 7235
imp 1283 7236
imp 7195 7237
all 7238
all 7239
all 7240
all 7241
all 7242
* 5324 117
s 7244
= 1382 7245
imp 7246 89
all 7247
imp 7248 89
* 1 7245
+ 7250 353
= 132 7251
imp 7252 89
all 7253
imp 7254 89
imp 7255 89
imp 7249 7256
imp 7257 89
= 1262 5472
imp 7259 89
all 7260
imp 7261 89
+ 5477 230
= 17 7263
imp 7264 89
all 7265
imp 7266 89
imp 7267 89
imp 7262 7268
imp 7269 89
imp 7270 89
imp 7258 7271
imp 7272 89
imp 7273 89
imp 7243 7274
imp 7275 89
imp 7276 89
imp 1261 7277
imp 7278 89
imp 7279 89
imp 1249 7280
imp 7281 89
imp 7282 89
all 7283
imp 7284 89
imp 7285 89
all 7286
imp 7287 89
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
all 7292
imp 7293 89
+ 1215 1457
= 5979 7295
imp 7296 89
all 7297
imp 7298 89
imp 7299 89
all 7300
imp 7301 89
imp 7294 7302
imp 7191 7303
imp 7110 7304
all 7305
all 7306
imp 3246 3131
all 7308
all 7309
imp 7310 7174
imp 7311 89
imp 7312 89
imp 2131 7313
imp 7314 89
imp 7315 89
all 7316
imp 7317 89
imp 7318 89
all 7319
imp 7320 89
imp 5688 350
= 358 2916
imp 7323 89
all 7324
imp 7325 89
+ 3256 117
= 7327 349
imp 7328 89
all 7329
imp 7330 89
imp 7331 89
imp 7326 7332
imp 7333 89
imp 5693 7334
imp 7335 89
imp 7322 7336
imp 7337 89
= 4613 0
+ 397 2928
= 1 7340
imp 7339 7341
= 352 4751
imp 7343 89
all 7344
imp 7345 89
+ 4754 5
+ 413 4613
= 7347 7348
imp 7349 89
all 7350
imp 7351 89
imp 7352 89
imp 4871 7353
imp 7354 89
imp 7346 7355
imp 7356 89
imp 7342 7357
imp 7358 89
imp 7359 442
imp 7360 89
imp 7361 89
all 7362
imp 7363 89
imp 297 7364
imp 2920 7365
all 7366
all 7367
s 1454
* 7369 5
s 7370
= 1382 7371
imp 7372 89
all 7373
imp 7374 89
* 1 7371
+ 7376 353
= 17 7377
imp 7378 89
all 7379
imp 7380 89
imp 7381 89
imp 7375 7382
imp 7383 89
imp 7384 89
imp 7368 7385
imp 7386 89
imp 7387 89
imp 390 7388
imp 7389 89
imp 7390 89
imp 7338 7391
imp 7392 89
imp 7393 89
all 7394
imp 7395 89
imp 7396 89
all 7397
imp 7398 89
imp 7399 89
all 7400
imp 7401 89
= 174 7207
imp 7403 89
all 7404
imp 7405 89
= 7 7207
imp 7407 89
all 7408
imp 7409 89
imp 7410 89
imp 7406 7411
imp 7412 89
v n26
* 7414 5
+ 1342 7415
* 7414 1
+ 117 7417
= 7416 7418
imp 7419 89
all 7420
imp 7421 89
imp 7422 89
all 7423
imp 7424 89
+ 1356 7415
+ 17 7417
= 7426 7427
imp 7428 89
all 7429
imp 7430 89
imp 7431 89
all 7432
imp 7433 89
imp 7434 89
imp 7425 7435
imp 7436 89
imp 7437 89
imp 7413 7438
imp 7439 89
imp 1328 7440
imp 1313 7441
imp 1298 7442
imp 1283 7443
imp 3242 7444
all 7445
all 7446
all 7447
all 7448
all 7449
imp 7450 3320
imp 7451 89
imp 7452 89
imp 1261 7453
imp 7454 89
imp 7455 89
imp 1249 7456
imp 7457 89
imp 7458 89
all 7459
imp 7460 89
imp 7461 89
all 7462
imp 7463 89
imp 7464 89
all 7465
imp 7466 89
imp 7467 89
all 7468
imp 7469 89
+ 132 3572
+ 1215 3574
= 7471 7472
imp 7473 89
all 7474
imp 7475 89
imp 7476 89
all 7477
imp 7478 89
imp 7470 7479
imp 7402 7480
imp 7321 7481
all 7482
all 7483
all 7484
spec 7485 117 3375
spec 7307 17 7486
spec 7082 5 7487
spec 6860 1 7488
mp 6731 7489 3375
mp 6704 7490 3375
mp 5793 7491 3375
mp 6555 6664 7492
mp 6555 7493 7492
mp 6504 6546 7494
+ 6197 1611
= 7496 6497
imp 7497 89
all 7498
imp 7499 89
imp 7500 89
all 7501
imp 7502 89
+ 6142 1344
= 7504 1358
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
all 7509
imp 7510 89
imp 7511 6150
+ 17 5949
= 7513 5960
imp 7514 89
all 7515
imp 7516 89
imp 7517 89
all 7518
imp 7519 89
imp 6260 7520
all 7521
spec 1176 667 3375
spec 7522 6003 7523
spec 7512 6543 7524
+ 1100 2739
+ 7526 1611
+ 398 1613
= 7527 7528
imp 7529 89
all 7530
imp 7531 89
imp 7532 89
all 7533
imp 7534 89
+ 930 1134
+ 7536 1611
+ 353 1613
= 7537 7538
imp 7539 89
all 7540
imp 7541 89
imp 7542 89
all 7543
imp 7544 89
imp 7545 89
imp 7535 7546
imp 7547 89
+ 1100 1611
+ 2740 1613
= 7549 7550
imp 7551 89
all 7552
imp 7553 89
imp 7554 89
all 7555
imp 7556 89
+ 1180 1344
* 348 1100
+ 51 7559
+ 7560 1346
= 7558 7561
imp 7562 89
all 7563
imp 7564 89
imp 7565 89
all 7566
imp 7567 89
+ 1180 7559
+ 7569 1344
+ 395 1346
= 7570 7571
imp 7572 89
all 7573
imp 7574 89
imp 7575 89
all 7576
imp 7577 89
* 117 132
+ 966 7579
+ 7580 1344
= 7581 1358
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
all 7586
imp 7587 89
imp 7588 89
imp 7578 7589
imp 7590 89
= 7504 6506
imp 7592 89
all 7593
imp 7594 89
imp 7595 89
all 7596
imp 7597 89
imp 7591 7598
imp 7568 7599
+ 1178 5949
+ 1182 5244
= 7601 7602
imp 7603 89
all 7604
imp 7605 89
imp 7606 89
all 7607
imp 7608 89
+ 1191 5949
= 7610 5960
imp 7611 89
all 7612
imp 7613 89
imp 7614 89
all 7615
imp 7616 89
+ 1203 5949
= 7618 6253
imp 7619 89
all 7620
imp 7621 89
imp 7622 89
all 7623
imp 7624 89
imp 7625 89
imp 7617 7626
imp 7627 89
+ 1216 5949
+ 1219 5244
= 7629 7630
imp 7631 89
all 7632
imp 7633 89
imp 7634 89
all 7635
imp 7636 89
imp 7628 7637
imp 7609 7638
all 7639
+ 6524 1455
+ 1182 1457
= 7641 7642
imp 7643 89
all 7644
imp 7645 89
imp 7646 89
all 7647
imp 7648 89
+ 6524 1181
+ 7650 1455
= 7651 1458
imp 7652 89
all 7653
imp 7654 89
imp 7655 89
all 7656
imp 7657 89
* 353 132
* 132 353
+ 7659 7660
+ 7661 1455
= 7662 1467
imp 7663 89
all 7664
imp 7665 89
imp 7666 89
all 7667
imp 7668 89
imp 7669 89
imp 7658 7670
imp 7671 89
+ 1216 1455
* 1841 1841
+ 7674 1457
= 7673 7675
imp 7676 89
all 7677
imp 7678 89
imp 7679 89
all 7680
imp 7681 89
imp 7672 7682
imp 7649 7683
all 7684
all 7685
+ 1178 3572
+ 1182 3574
= 7687 7688
imp 7689 89
all 7690
imp 7691 89
imp 7692 89
all 7693
imp 7694 89
+ 1191 3572
= 7696 3575
imp 7697 89
all 7698
imp 7699 89
imp 7700 89
all 7701
imp 7702 89
+ 1203 3572
= 7704 3584
imp 7705 89
all 7706
imp 7707 89
imp 7708 89
all 7709
imp 7710 89
imp 7711 89
imp 7703 7712
imp 7713 89
+ 1216 3572
+ 1219 3574
= 7715 7716
imp 7717 89
all 7718
imp 7719 89
imp 7720 89
all 7721
imp 7722 89
imp 7714 7723
imp 7695 7724
all 7725
all 7726
all 7727
spec 1233 667 3375
spec 7728 5 7729
spec 7686 1 7730
spec 7640 230 7731
spec 7600 132 7732
+ 2740 1346
= 7558 7734
imp 7735 89
all 7736
imp 7737 89
imp 7738 89
all 7739
imp 7740 89
imp 6857 7741
+ 1100 5949
+ 2740 5244
= 7743 7744
imp 7745 89
all 7746
imp 7747 89
imp 7748 89
all 7749
imp 7750 89
imp 7070 7751
all 7752
imp 2668 7237
all 7754
all 7755
all 7756
all 7757
all 7758
imp 7759 2708
imp 7760 89
imp 7761 89
imp 1261 7762
imp 7763 89
imp 7764 89
imp 1249 7765
imp 7766 89
imp 7767 89
all 7768
imp 7769 89
imp 7770 89
all 7771
imp 7772 89
imp 7773 89
all 7774
imp 7775 89
imp 7776 89
all 7777
imp 7778 89
+ 1100 1455
+ 2740 1457
= 7780 7781
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
all 7786
imp 7787 89
imp 7779 7788
all 7789
all 7790
spec 2768 667 3375
spec 7791 117 7792
spec 7753 5 7793
spec 7742 1 7794
mp 5793 7795 3375
mp 7557 7733 7796
+ 1329 1329
= 1262 7798
imp 7799 89
all 7800
imp 7801 89
imp 7802 4905
all 7803
all 7804
all 7805
all 7806
all 7807
+ 3420 1
+ 395 395
s 7810
* 7811 117
s 7812
= 7809 7813
imp 7814 89
all 7815
imp 7816 89
* 1 7813
+ 7818 570
= 132 7819
imp 7820 89
all 7821
imp 7822 89
imp 7823 89
imp 7817 7824
imp 7825 89
* 7811 5
s 7827
= 7086 7828
imp 7829 89
all 7830
imp 7831 89
* 1 7828
+ 7833 402
= 17 7834
imp 7835 89
all 7836
imp 7837 89
imp 7838 89
imp 7832 7839
imp 7840 89
imp 7841 89
imp 7826 7842
imp 7843 89
imp 7844 89
imp 7808 7845
imp 7846 89
imp 7847 89
imp 1261 7848
imp 7849 89
imp 7850 89
imp 1249 7851
imp 7852 89
imp 7853 89
all 7854
imp 7855 89
imp 7856 89
all 7857
imp 7858 89
imp 7859 89
all 7860
imp 7861 89
imp 7862 89
all 7863
imp 7864 89
= 1382 1508
imp 7866 89
all 7867
imp 7868 89
+ 1513 353
= 17 7870
imp 7871 89
all 7872
imp 7873 89
imp 7874 89
imp 7869 7875
imp 7876 89
imp 7877 89
imp 6834 7878
imp 7879 89
imp 7880 89
imp 6822 7881
imp 7882 89
imp 7883 89
imp 1261 7884
imp 7885 89
imp 7886 89
imp 1249 7887
imp 7888 89
imp 7889 89
all 7890
imp 7891 89
imp 7892 89
all 7893
imp 7894 89
imp 7895 89
all 7896
imp 7897 89
imp 7898 89
all 7899
imp 7900 89
+ 1343 1343
= 1262 7902
imp 7903 89
all 7904
imp 7905 89
imp 7906 5840
all 7907
all 7908
all 7909
all 7910
all 7911
+ 5324 1
+ 402 402
s 7914
* 7915 117
s 7916
= 7913 7917
imp 7918 89
all 7919
imp 7920 89
* 1 7917
+ 7922 667
= 132 7923
imp 7924 89
all 7925
imp 7926 89
imp 7927 89
imp 7921 7928
imp 7929 89
* 7915 5
s 7931
= 1262 7932
imp 7933 89
all 7934
imp 7935 89
* 1 7932
+ 7937 230
= 17 7938
imp 7939 89
all 7940
imp 7941 89
imp 7942 89
imp 7936 7943
imp 7944 89
imp 7945 89
imp 7930 7946
imp 7947 89
imp 7948 89
imp 7912 7949
imp 7950 89
imp 7951 89
imp 1261 7952
imp 7953 89
imp 7954 89
imp 1249 7955
imp 7956 89
imp 7957 89
all 7958
imp 7959 89
imp 7960 89
all 7961
imp 7962 89
imp 7963 89
all 7964
imp 7965 89
imp 7966 89
all 7967
imp 7968 89
imp 7969 7591
imp 7901 7970
= 1886 7021
imp 7972 89
all 7973
imp 7974 89
+ 7026 395
= 132 7976
imp 7977 89
all 7978
imp 7979 89
imp 7980 89
imp 7975 7981
imp 7982 89
= 1899 5268
imp 7984 89
all 7985
imp 7986 89
+ 5273 398
= 17 7988
imp 7989 89
all 7990
imp 7991 89
imp 7992 89
imp 7987 7993
imp 7994 89
imp 7995 89
imp 7983 7996
imp 7997 89
imp 7998 89
imp 7019 7999
imp 8000 89
imp 8001 89
imp 1261 8002
imp 8003 89
imp 8004 89
imp 1249 8005
imp 8006 89
imp 8007 89
all 8008
imp 8009 89
imp 8010 89
all 8011
imp 8012 89
imp 8013 89
all 8014
imp 8015 89
imp 8016 89
all 8017
imp 8018 89
+ 1442 1442
= 1262 8020
imp 8021 89
all 8022
imp 8023 89
imp 8024 7013
all 8025
all 8026
all 8027
all 8028
all 8029
+ 570 570
s 8031
* 8032 117
s 8033
= 1382 8034
imp 8035 89
all 8036
imp 8037 89
* 1 8034
+ 8039 353
= 132 8040
imp 8041 89
all 8042
imp 8043 89
imp 8044 89
imp 8038 8045
imp 8046 89
* 8032 5
s 8048
= 1262 8049
imp 8050 89
all 8051
imp 8052 89
* 1 8049
+ 8054 230
= 17 8055
imp 8056 89
all 8057
imp 8058 89
imp 8059 89
imp 8053 8060
imp 8061 89
imp 8062 89
imp 8047 8063
imp 8064 89
imp 8065 89
imp 8030 8066
imp 8067 89
imp 8068 89
imp 1261 8069
imp 8070 89
imp 8071 89
imp 1249 8072
imp 8073 89
imp 8074 89
all 8075
imp 8076 89
imp 8077 89
all 8078
imp 8079 89
imp 8080 89
all 8081
imp 8082 89
imp 8083 89
all 8084
imp 8085 89
imp 8086 7628
imp 8019 8087
all 8088
= 7086 7245
imp 8090 89
all 8091
imp 8092 89
+ 7250 402
= 132 8094
imp 8095 89
all 8096
imp 8097 89
imp 8098 89
imp 8093 8099
imp 8100 89
= 1899 5472
imp 8102 89
all 8103
imp 8104 89
+ 5477 398
= 17 8106
imp 8107 89
all 8108
imp 8109 89
imp 8110 89
imp 8105 8111
imp 8112 89
imp 8113 89
imp 8101 8114
imp 8115 89
imp 8116 89
imp 7243 8117
imp 8118 89
imp 8119 89
imp 1261 8120
imp 8121 89
imp 8122 89
imp 1249 8123
imp 8124 89
imp 8125 89
all 8126
imp 8127 89
imp 8128 89
all 8129
imp 8130 89
imp 8131 89
all 8132
imp 8133 89
imp 8134 89
all 8135
imp 8136 89
+ 1454 1454
= 1262 8138
imp 8139 89
all 8140
imp 8141 89
imp 8142 7237
all 8143
all 8144
all 8145
all 8146
all 8147
+ 667 667
s 8149
* 8150 117
s 8151
= 1382 8152
imp 8153 89
all 8154
imp 8155 89
* 1 8152
+ 8157 353
= 132 8158
imp 8159 89
all 8160
imp 8161 89
imp 8162 89
imp 8156 8163
imp 8164 89
* 8150 5
s 8166
= 1262 8167
imp 8168 89
all 8169
imp 8170 89
* 1 8167
+ 8172 230
= 17 8173
imp 8174 89
all 8175
imp 8176 89
imp 8177 89
imp 8171 8178
imp 8179 89
imp 8180 89
imp 8165 8181
imp 8182 89
imp 8183 89
imp 8148 8184
imp 8185 89
imp 8186 89
imp 1261 8187
imp 8188 89
imp 8189 89
imp 1249 8190
imp 8191 89
imp 8192 89
all 8193
imp 8194 89
imp 8195 89
all 8196
imp 8197 89
imp 8198 89
all 8199
imp 8200 89
imp 8201 89
all 8202
imp 8203 89
* 348 1201
+ 6524 8205
+ 8206 1455
= 8207 1458
imp 8208 89
all 8209
imp 8210 89
imp 8211 89
all 8212
imp 8213 89
* 230 353
+ 7659 8215
+ 8216 1455
= 8217 1467
imp 8218 89
all 8219
imp 8220 89
imp 8221 89
all 8222
imp 8223 89
imp 8224 89
imp 8214 8225
imp 8226 89
imp 8204 8227
imp 8137 8228
all 8229
all 8230
= 1262 2985
imp 8232 89
all 8233
imp 8234 89
imp 8235 7444
all 8236
all 8237
all 8238
all 8239
all 8240
* 1264 117
s 8242
= 1886 8243
imp 8244 89
all 8245
imp 8246 89
* 1 8243
+ 8248 395
= 132 8249
imp 8250 89
all 8251
imp 8252 89
imp 8253 89
imp 8247 8254
imp 8255 89
imp 8256 6747
imp 8257 89
imp 8258 89
imp 8241 8259
imp 8260 89
imp 8261 89
imp 1261 8262
imp 8263 89
imp 8264 89
imp 1249 8265
imp 8266 89
imp 8267 89
all 8268
imp 8269 89
imp 8270 89
all 8271
imp 8272 89
imp 8273 89
all 8274
imp 8275 89
imp 8276 89
all 8277
imp 8278 89
+ 2985 2985
= 1262 8280
imp 8281 89
all 8282
imp 8283 89
imp 8284 7444
all 8285
all 8286
all 8287
all 8288
all 8289
+ 1263 1263
s 8291
* 8292 117
s 8293
= 1382 8294
imp 8295 89
all 8296
imp 8297 89
* 1 8294
+ 8299 353
= 132 8300
imp 8301 89
all 8302
imp 8303 89
imp 8304 89
imp 8298 8305
imp 8306 89
* 8292 5
s 8308
= 1262 8309
imp 8310 89
all 8311
imp 8312 89
* 1 8309
+ 8314 230
= 17 8315
imp 8316 89
all 8317
imp 8318 89
imp 8319 89
imp 8313 8320
imp 8321 89
imp 8322 89
imp 8307 8323
imp 8324 89
imp 8325 89
imp 8290 8326
imp 8327 89
imp 8328 89
imp 1261 8329
imp 8330 89
imp 8331 89
imp 1249 8332
imp 8333 89
imp 8334 89
all 8335
imp 8336 89
imp 8337 89
all 8338
imp 8339 89
imp 8340 89
all 8341
imp 8342 89
imp 8343 89
all 8344
imp 8345 89
* 348 7659
+ 3068 8347
+ 8348 3572
= 8349 3575
imp 8350 89
all 8351
imp 8352 89
imp 8353 89
all 8354
imp 8355 89
* 353 230
+ 3054 8357
+ 8358 3572
= 8359 3584
imp 8360 89
all 8361
imp 8362 89
imp 8363 89
all 8364
imp 8365 89
imp 8366 89
imp 8356 8367
imp 8368 89
imp 8346 8369
imp 8279 8370
all 8371
all 8372
all 8373
= 174 7414
imp 8375 89
all 8376
imp 8377 89
= 7 7414
imp 8379 89
all 8380
imp 8381 89
imp 8382 89
imp 8378 8383
imp 8384 89
v n27
* 8386 5
+ 1342 8387
* 8386 1
+ 117 8389
= 8388 8390
imp 8391 89
all 8392
imp 8393 89
imp 8394 89
all 8395
imp 8396 89
+ 1356 8387
+ 17 8389
= 8398 8399
imp 8400 89
all 8401
imp 8402 89
imp 8403 89
all 8404
imp 8405 89
imp 8406 89
imp 8397 8407
imp 8408 89
imp 8409 89
imp 8385 8410
imp 8411 89
imp 1328 8412
imp 1313 8413
imp 1298 8414
imp 1283 8415
imp 1441 8416
all 8417
all 8418
all 8419
all 8420
all 8421
imp 8422 1915
imp 8423 89
imp 8424 89
imp 1261 8425
imp 8426 89
imp 8427 89
imp 1249 8428
imp 8429 89
imp 8430 89
all 8431
imp 8432 89
imp 8433 89
all 8434
imp 8435 89
imp 8436 89
all 8437
imp 8438 89
imp 8439 89
all 8440
imp 8441 89
+ 2916 1343
= 1262 8443
imp 8444 89
all 8445
imp 8446 89
imp 8447 8416
all 8448
all 8449
all 8450
all 8451
all 8452
+ 1329 402
s 8454
* 8455 117
s 8456
= 1382 8457
imp 8458 89
all 8459
imp 8460 89
* 1 8457
+ 8462 353
= 132 8463
imp 8464 89
all 8465
imp 8466 89
imp 8467 89
imp 8461 8468
imp 8469 89
* 8455 5
s 8471
= 1262 8472
imp 8473 89
all 8474
imp 8475 89
* 1 8472
+ 8477 230
= 17 8478
imp 8479 89
all 8480
imp 8481 89
imp 8482 89
imp 8476 8483
imp 8484 89
imp 8485 89
imp 8470 8486
imp 8487 89
imp 8488 89
imp 8453 8489
imp 8490 89
imp 8491 89
imp 1261 8492
imp 8493 89
imp 8494 89
imp 1249 8495
imp 8496 89
imp 8497 89
all 8498
imp 8499 89
imp 8500 89
all 8501
imp 8502 89
imp 8503 89
all 8504
imp 8505 89
imp 8506 89
all 8507
imp 8508 89
+ 3056 3254
= 8510 3257
imp 8511 89
all 8512
imp 8513 89
imp 8514 89
all 8515
imp 8516 89
+ 3069 3254
= 8518 3266
imp 8519 89
all 8520
imp 8521 89
imp 8522 89
all 8523
imp 8524 89
imp 8525 89
imp 8517 8526
imp 8527 89
imp 8509 8528
imp 8442 8529
all 8530
all 8531
all 8532
all 8533
= 174 8386
imp 8535 89
all 8536
imp 8537 89
= 7 8386
imp 8539 89
all 8540
imp 8541 89
imp 8542 89
imp 8538 8543
imp 8544 89
v n28
* 8546 5
+ 1342 8547
* 8546 1
+ 117 8549
= 8548 8550
imp 8551 89
all 8552
imp 8553 89
imp 8554 89
all 8555
imp 8556 89
+ 1356 8547
+ 17 8549
= 8558 8559
imp 8560 89
all 8561
imp 8562 89
imp 8563 89
all 8564
imp 8565 89
imp 8566 89
imp 8557 8567
imp 8568 89
imp 8569 89
imp 8545 8570
imp 8571 89
imp 1328 8572
imp 1313 8573
imp 1298 8574
imp 1283 8575
imp 1441 8576
all 8577
all 8578
all 8579
all 8580
all 8581
imp 8582 1915
imp 8583 89
imp 8584 89
imp 1261 8585
imp 8586 89
imp 8587 89
imp 1249 8588
imp 8589 89
imp 8590 89
all 8591
imp 8592 89
imp 8593 89
all 8594
imp 8595 89
imp 8596 89
all 8597
imp 8598 89
imp 8599 89
all 8600
imp 8601 89
+ 2928 1343
= 1262 8603
imp 8604 89
all 8605
imp 8606 89
imp 8607 8576
all 8608
all 8609
all 8610
all 8611
all 8612
+ 1343 402
s 8614
* 8615 117
s 8616
= 1382 8617
imp 8618 89
all 8619
imp 8620 89
* 1 8617
+ 8622 353
= 132 8623
imp 8624 89
all 8625
imp 8626 89
imp 8627 89
imp 8621 8628
imp 8629 89
* 8615 5
s 8631
= 1262 8632
imp 8633 89
all 8634
imp 8635 89
* 1 8632
+ 8637 230
= 17 8638
imp 8639 89
all 8640
imp 8641 89
imp 8642 89
imp 8636 8643
imp 8644 89
imp 8645 89
imp 8630 8646
imp 8647 89
imp 8648 89
imp 8613 8649
imp 8650 89
imp 8651 89
imp 1261 8652
imp 8653 89
imp 8654 89
imp 1249 8655
imp 8656 89
imp 8657 89
all 8658
imp 8659 89
imp 8660 89
all 8661
imp 8662 89
imp 8663 89
all 8664
imp 8665 89
imp 8666 89
all 8667
imp 8668 89
* 402 230
+ 8670 3055
+ 8671 2929
= 8672 2932
imp 8673 89
all 8674
imp 8675 89
imp 8676 89
all 8677
imp 8678 89
* 402 132
+ 8680 3068
+ 8681 2929
= 8682 2941
imp 8683 89
all 8684
imp 8685 89
imp 8686 89
all 8687
imp 8688 89
imp 8689 89
imp 8679 8690
imp 8691 89
imp 8669 8692
imp 8602 8693
all 8694
all 8695
all 8696
all 8697
all 8698
imp 6857 8699
= 174 8546
imp 8701 89
all 8702
imp 8703 89
= 7 8546
imp 8705 89
all 8706
imp 8707 89
imp 8708 89
imp 8704 8709
imp 8710 89
v n29
* 8712 5
+ 1342 8713
* 8712 1
+ 117 8715
= 8714 8716
imp 8717 89
all 8718
imp 8719 89
imp 8720 89
all 8721
imp 8722 89
+ 1356 8713
+ 17 8715
= 8724 8725
imp 8726 89
all 8727
imp 8728 89
imp 8729 89
all 8730
imp 8731 89
imp 8732 89
imp 8723 8733
imp 8734 89
imp 8735 89
imp 8711 8736
imp 8737 89
imp 1328 8738
imp 1313 8739
imp 1298 8740
imp 1283 8741
imp 1441 8742
all 8743
all 8744
all 8745
all 8746
all 8747
imp 8748 1915
imp 8749 89
imp 8750 89
imp 1261 8751
imp 8752 89
imp 8753 89
imp 1249 8754
imp 8755 89
imp 8756 89
all 8757
imp 8758 89
imp 8759 89
all 8760
imp 8761 89
imp 8762 89
all 8763
imp 8764 89
imp 8765 89
all 8766
imp 8767 89
+ 4613 1343
= 1262 8769
imp 8770 89
all 8771
imp 8772 89
imp 8773 8742
all 8774
all 8775
all 8776
all 8777
all 8778
+ 1442 402
s 8780
* 8781 117
s 8782
= 1382 8783
imp 8784 89
all 8785
imp 8786 89
* 1 8783
+ 8788 353
= 132 8789
imp 8790 89
all 8791
imp 8792 89
imp 8793 89
imp 8787 8794
imp 8795 89
* 8781 5
s 8797
= 1262 8798
imp 8799 89
all 8800
imp 8801 89
* 1 8798
+ 8803 230
= 17 8804
imp 8805 89
all 8806
imp 8807 89
imp 8808 89
imp 8802 8809
imp 8810 89
imp 8811 89
imp 8796 8812
imp 8813 89
imp 8814 89
imp 8779 8815
imp 8816 89
imp 8817 89
imp 1261 8818
imp 8819 89
imp 8820 89
imp 1249 8821
imp 8822 89
imp 8823 89
all 8824
imp 8825 89
imp 8826 89
all 8827
imp 8828 89
imp 8829 89
all 8830
imp 8831 89
imp 8832 89
all 8833
imp 8834 89
+ 3056 4614
= 8836 4617
imp 8837 89
all 8838
imp 8839 89
imp 8840 89
all 8841
imp 8842 89
+ 3069 4614
= 8844 4626
imp 8845 89
all 8846
imp 8847 89
imp 8848 89
all 8849
imp 8850 89
imp 8851 89
imp 8843 8852
imp 8853 89
imp 8835 8854
imp 8768 8855
all 8856
all 8857
all 8858
all 8859
all 8860
imp 7070 8861
all 8862
= 174 8712
imp 8864 89
all 8865
imp 8866 89
= 7 8712
imp 8868 89
all 8869
imp 8870 89
imp 8871 89
imp 8867 8872
imp 8873 89
v n30
* 8875 5
+ 1342 8876
* 8875 1
+ 117 8878
= 8877 8879
imp 8880 89
all 8881
imp 8882 89
imp 8883 89
all 8884
imp 8885 89
+ 1356 8876
+ 17 8878
= 8887 8888
imp 8889 89
all 8890
imp 8891 89
imp 8892 89
all 8893
imp 8894 89
imp 8895 89
imp 8886 8896
imp 8897 89
imp 8898 89
imp 8874 8899
imp 8900 89
imp 1328 8901
imp 1313 8902
imp 1298 8903
imp 1283 8904
imp 1441 8905
all 8906
all 8907
all 8908
all 8909
all 8910
imp 8911 1915
imp 8912 89
imp 8913 89
imp 1261 8914
imp 8915 89
imp 8916 89
imp 1249 8917
imp 8918 89
imp 8919 89
all 8920
imp 8921 89
imp 8922 89
all 8923
imp 8924 89
imp 8925 89
all 8926
imp 8927 89
imp 8928 89
all 8929
imp 8930 89
imp 2990 8905
all 8932
all 8933
all 8934
all 8935
all 8936
imp 8937 3032
imp 8938 89
imp 8939 89
imp 1261 8940
imp 8941 89
imp 8942 89
imp 1249 8943
imp 8944 89
imp 8945 89
all 8946
imp 8947 89
imp 8948 89
all 8949
imp 8950 89
imp 8951 89
all 8952
imp 8953 89
imp 8954 89
all 8955
imp 8956 89
+ 3056 4752
= 8958 4755
imp 8959 89
all 8960
imp 8961 89
imp 8962 89
all 8963
imp 8964 89
+ 3069 4752
= 8966 4764
imp 8967 89
all 8968
imp 8969 89
imp 8970 89
all 8971
imp 8972 89
imp 8973 89
imp 8965 8974
imp 8975 89
imp 8957 8976
imp 8931 8977
all 8978
all 8979
all 8980
all 8981
all 8982
imp 7779 8983
all 8984
all 8985
spec 3092 667 3375
spec 8986 117 8987
spec 8863 5 8988
spec 8700 1 8989
mp 5793 8990 3375
spec 8534 117 8991
spec 8374 5 8992
spec 8231 1 8993
spec 8089 230 8994
spec 7971 132 8995
mp 5793 8996 3375
imp 4975 5840
all 8998
all 8999
all 9000
all 9001
all 9002
= 7913 4983
imp 9004 89
all 9005
imp 9006 89
+ 4988 667
= 132 9008
imp 9009 89
all 9010
imp 9011 89
imp 9012 89
imp 9007 9013
imp 9014 89
= 7809 2242
imp 9016 89
all 9017
imp 9018 89
+ 2247 570
= 17 9020
imp 9021 89
all 9022
imp 9023 89
imp 9024 89
imp 9019 9025
imp 9026 89
imp 9027 89
imp 9015 9028
imp 9029 89
imp 9030 89
imp 9003 9031
imp 9032 89
imp 9033 89
imp 1261 9034
imp 9035 89
imp 9036 89
imp 1249 9037
imp 9038 89
imp 9039 89
all 9040
imp 9041 89
imp 9042 89
all 9043
imp 9044 89
imp 9045 89
all 9046
imp 9047 89
imp 9048 89
all 9049
imp 9050 89
+ 117 117
= 395 1
* 117 347
* 132 347
= 9055 1
* 117 3973
* 132 3973
= 9058 1
+ 2770 2770
* 132 51
+ 9061 9061
= 9062 1
+ 117 2770
+ 132 9061
= 9065 133
spec 53 117 3375
refl 9064
law 9068
subst 9066 2770 117 9067 9069
+ 1 9061
= 9062 9071
refl 9060
law 9073
subst 9072 2770 117 9067 9074
subst 9063 9064 9052 9070 9075
* 132 352
+ 9061 771
= 9077 9078
* 230 8
+ 786 746
= 9080 9081
all 9082
spec 74 117 3375
spec 9083 51 9084
spec 9079 51 9085
subst 9059 9060 9052 9076 9086
= 9055 771
refl 9054
law 9089
subst 9088 347 3973 4053 9090
subst 9056 9057 9052 9087 9091
subst 9053 9054 9052 9092 3375
subst 9051 398 9052 9093 3375
mp 7865 8997 9094
mp 7548 7797 9095
mp 7503 7525 9096
mp 6496 7495 9097
mp 6205 6487 9098
subst 6150 6151 6152 6195 9099
subst 6002 6003 6004 6140 9100
mp 5926 5993 9101
mp 5915 3375 9102
intro 9103
gen 9104
mp 5795 3375 9105
intro 9106
dne 9107
mp 5906 3375 9108
intro 9109
gen 9110
mp 5798 5897 9111
intro 9112
dne 9113
intro 9114
mp 5318 3375 3375
intro 9116
intro 9117
mp 5320 3375 9118
intro 9119
dne 9120
mp 5318 9115 9121
intro 9122
mp 5299 3375 3375
intro 9124
intro 9125
mp 5320 3375 9126
intro 9127
dne 9128
mp 5299 9123 9129
intro 9130
mp 5321 9131 3375
mp 5767 3375 9132
intro 9133
gen 9134
mp 5323 5758 9135
intro 9136
dne 9137
intro 9138
mp 5103 3375 3375
intro 9140
intro 9141
mp 5105 3375 9142
intro 9143
dne 9144
mp 5103 9139 9145
intro 9146
mp 5102 3375 3375
intro 9148
intro 9149
mp 5105 3375 9150
intro 9151
dne 9152
mp 5102 9147 9153
intro 9154
mp 5106 9155 3375
mp 5218 3375 9156
intro 9157
gen 9158
mp 5108 5209 9159
intro 9160
dne 9161
intro 9162
intro 9163
intro 9164
gen 9165
gen 9166
gen 9167
gen 9168
intro 9169
gen 9170
mp 3469 5075 9171
intro 9172
intro 9173
intro 9174
intro 9175
gen 9176
gen 9177
gen 9178
mp 3365 3388 9179
intro 9180
imp 1948 2958
all 9182
all 9183
all 9184
all 9185
all 9186
= 1886 1957
imp 9188 89
all 9189
imp 9190 89
+ 1962 395
= 132 9192
imp 9193 89
all 9194
imp 9195 89
imp 9196 89
imp 9191 9197
imp 9198 89
imp 9199 5365
imp 9200 89
imp 9201 89
imp 9187 9202
imp 9203 89
imp 9204 89
imp 1261 9205
imp 9206 89
imp 9207 89
imp 1249 9208
imp 9209 89
imp 9210 89
all 9211
imp 9212 89
imp 9213 89
all 9214
imp 9215 89
imp 9216 89
all 9217
imp 9218 89
imp 9219 89
all 9220
imp 9221 89
+ 2985 1944
= 1262 9223
imp 9224 89
all 9225
imp 9226 89
imp 9227 2958
all 9228
all 9229
all 9230
all 9231
all 9232
+ 1263 1491
s 9234
* 9235 117
s 9236
= 1382 9237
imp 9238 89
all 9239
imp 9240 89
* 1 9237
+ 9242 353
= 132 9243
imp 9244 89
all 9245
imp 9246 89
imp 9247 89
imp 9241 9248
imp 9249 89
* 9235 5
s 9251
= 1262 9252
imp 9253 89
all 9254
imp 9255 89
* 1 9252
+ 9257 230
= 17 9258
imp 9259 89
all 9260
imp 9261 89
imp 9262 89
imp 9256 9263
imp 9264 89
imp 9265 89
imp 9250 9266
imp 9267 89
imp 9268 89
imp 9233 9269
imp 9270 89
imp 9271 89
imp 1261 9272
imp 9273 89
imp 9274 89
imp 1249 9275
imp 9276 89
imp 9277 89
all 9278
imp 9279 89
imp 9280 89
all 9281
imp 9282 89
imp 9283 89
all 9284
imp 9285 89
imp 9286 89
all 9287
imp 9288 89
imp 9289 3081
imp 9222 9290
all 9291
all 9292
all 9293
all 9294
imp 3087 9295
all 9296
imp 4433 4802
imp 9298 89
imp 9299 89
imp 1261 9300
imp 9301 89
imp 9302 89
imp 1249 9303
imp 9304 89
imp 9305 89
all 9306
imp 9307 89
imp 9308 89
all 9309
imp 9310 89
imp 9311 89
all 9312
imp 9313 89
imp 9314 89
all 9315
imp 9316 89
+ 1454 0
= 1262 9318
imp 9319 89
all 9320
imp 9321 89
imp 9322 3283
all 9323
all 9324
all 9325
all 9326
all 9327
+ 667 0
s 9329
* 9330 117
s 9331
= 1382 9332
imp 9333 89
all 9334
imp 9335 89
* 1 9332
+ 9337 353
= 132 9338
imp 9339 89
all 9340
imp 9341 89
imp 9342 89
imp 9336 9343
imp 9344 89
* 9330 5
s 9346
= 1262 9347
imp 9348 89
all 9349
imp 9350 89
* 1 9347
+ 9352 230
= 17 9353
imp 9354 89
all 9355
imp 9356 89
imp 9357 89
imp 9351 9358
imp 9359 89
imp 9360 89
imp 9345 9361
imp 9362 89
imp 9363 89
imp 9328 9364
imp 9365 89
imp 9366 89
imp 1261 9367
imp 9368 89
imp 9369 89
imp 1249 9370
imp 9371 89
imp 9372 89
all 9373
imp 9374 89
imp 9375 89
all 9376
imp 9377 89
imp 9378 89
all 9379
imp 9380 89
imp 9381 89
all 9382
imp 9383 89
+ 8348 3341
+ 117 411
= 9385 9386
imp 9387 89
all 9388
imp 9389 89
imp 9390 89
all 9391
imp 9392 89
+ 8358 3341
= 9394 3671
imp 9395 89
all 9396
imp 9397 89
imp 9398 89
all 9399
imp 9400 89
imp 9401 89
imp 9393 9402
imp 9403 89
imp 9384 9404
imp 9317 9405
all 9406
all 9407
all 9408
all 9409
ind 3087
* 395 353
* 398 17
* 348 9413
+ 9412 9414
+ 9415 3057
+ 132 579
= 9416 9417
imp 9418 89
all 9419
imp 9420 89
imp 9421 89
all 9422
imp 9423 89
* 395 17
* 398 353
+ 9425 9426
+ 9427 3057
= 9428 3059
imp 9429 89
all 9430
imp 9431 89
imp 9432 89
all 9433
imp 9434 89
imp 9435 89
imp 9424 9436
imp 9437 89
= 117 51
imp 482 89
imp 9439 9440
= 7086 1236
imp 9442 89
all 9443
imp 9444 89
+ 1241 402
= 132 9446
imp 9447 89
all 9448
imp 9449 89
imp 9450 89
imp 9445 9451
imp 9452 89
imp 9453 1671
imp 9454 89
imp 9455 89
imp 4527 9456
imp 9457 89
imp 9458 89
imp 1261 9459
imp 9460 89
imp 9461 89
imp 1249 9462
imp 9463 89
imp 9464 89
all 9465
imp 9466 89
imp 9467 89
all 9468
imp 9469 89
imp 9470 89
all 9471
imp 9472 89
imp 9473 89
all 9474
imp 9475 89
= 132 51
imp 9477 197
imp 9478 89
imp 9476 9479
imp 4649 1674
imp 9481 89
imp 9482 89
imp 1261 9483
imp 9484 89
imp 9485 89
imp 1249 9486
imp 9487 89
imp 9488 89
all 9489
imp 9490 89
imp 9491 89
all 9492
imp 9493 89
imp 9494 89
all 9495
imp 9496 89
imp 9497 89
all 9498
imp 9499 89
imp 9500 1697
all 9501
spec 1700 398 3375
spec 9502 117 9503
spec 9480 17 9504
mp 9317 9505 3375
mp 482 3375 3375
intro 9507
intro 9508
mp 9441 9506 9509
intro 9510
dne 9511
refl 17
law 9513
subst 994 17 0 9512 9514
* 398 0
* 348 9516
+ 9425 9517
+ 9518 3057
= 9519 9417
imp 9520 89
all 9521
imp 9522 89
imp 9523 89
all 9524
imp 9525 89
* 395 0
+ 9527 9413
+ 9528 3057
= 9529 3059
imp 9530 89
all 9531
imp 9532 89
imp 9533 89
all 9534
imp 9535 89
imp 9536 89
imp 9526 9537
imp 9538 89
= 1 132
mp 9439 3375 3375
intro 9541
intro 9542
mp 9441 9506 9543
intro 9544
dne 9545
refl 117
law 9547
subst 9540 117 51 9546 9548
* 395 51
+ 9550 9517
+ 9551 3057
= 9552 9417
imp 9553 89
all 9554
imp 9555 89
imp 9556 89
all 9557
imp 9558 89
* 398 51
+ 9527 9560
+ 9561 3057
= 9562 3071
imp 9563 89
all 9564
imp 9565 89
imp 9566 89
all 9567
imp 9568 89
imp 9569 89
imp 9559 9570
imp 9571 89
= 230 5
= 132 1
imp 9574 89
imp 9573 9575
imp 7195 3283
all 9577
all 9578
all 9579
all 9580
all 9581
imp 9582 7274
imp 9583 89
imp 9584 89
imp 1261 9585
imp 9586 89
imp 9587 89
imp 1249 9588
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
= 7809 7245
imp 9603 89
all 9604
imp 9605 89
+ 7250 570
= 132 9607
imp 9608 89
all 9609
imp 9610 89
imp 9611 89
imp 9606 9612
imp 9613 89
= 7086 5472
imp 9615 89
all 9616
imp 9617 89
+ 5477 402
= 17 9619
imp 9620 89
all 9621
imp 9622 89
imp 9623 89
imp 9618 9624
imp 9625 89
imp 9626 89
imp 9614 9627
imp 9628 89
imp 9629 89
imp 9582 9630
imp 9631 89
imp 9632 89
imp 1261 9633
imp 9634 89
imp 9635 89
imp 1249 9636
imp 9637 89
imp 9638 89
all 9639
imp 9640 89
imp 9641 89
all 9642
imp 9643 89
imp 9644 89
all 9645
imp 9646 89
imp 9647 89
all 9648
imp 9649 89
imp 8235 2958
all 9651
all 9652
all 9653
all 9654
all 9655
= 7913 8243
imp 9657 89
all 9658
imp 9659 89
+ 8248 667
= 132 9661
imp 9662 89
all 9663
imp 9664 89
imp 9665 89
imp 9660 9666
imp 9667 89
= 7809 6673
imp 9669 89
all 9670
imp 9671 89
+ 6678 570
= 17 9673
imp 9674 89
all 9675
imp 9676 89
imp 9677 89
imp 9672 9678
imp 9679 89
imp 9680 89
imp 9668 9681
imp 9682 89
imp 9683 89
imp 9656 9684
imp 9685 89
imp 9686 89
imp 1261 9687
imp 9688 89
imp 9689 89
imp 1249 9690
imp 9691 89
imp 9692 89
all 9693
imp 9694 89
imp 9695 89
all 9696
imp 9697 89
imp 9698 89
all 9699
imp 9700 89
imp 9701 89
all 9702
imp 9703 89
= 1899 8243
imp 9705 89
all 9706
imp 9707 89
+ 8248 398
= 132 9709
imp 9710 89
all 9711
imp 9712 89
imp 9713 89
imp 9708 9714
imp 9715 89
= 1262 6673
imp 9717 89
all 9718
imp 9719 89
+ 6678 230
= 17 9721
imp 9722 89
all 9723
imp 9724 89
imp 9725 89
imp 9720 9726
imp 9727 89
imp 9728 89
imp 9716 9729
imp 9730 89
imp 9731 89
imp 9656 9732
imp 9733 89
imp 9734 89
imp 1261 9735
imp 9736 89
imp 9737 89
imp 1249 9738
imp 9739 89
imp 9740 89
all 9741
imp 9742 89
imp 9743 89
all 9744
imp 9745 89
imp 9746 89
all 9747
imp 9748 89
imp 9749 89
all 9750
imp 9751 89
= 353 17
= 230 1
imp 9754 89
imp 9753 9755
imp 9756 89
imp 9752 9757
imp 9704 9758
= 1262 2916
imp 9760 89
all 9761
imp 9762 89
imp 9763 4643
all 9764
all 9765
all 9766
all 9767
all 9768
+ 1264 1
* 6783 117
s 9771
= 9770 9772
imp 9773 89
all 9774
imp 9775 89
* 1 9772
+ 9777 1263
= 132 9778
imp 9779 89
all 9780
imp 9781 89
imp 9782 89
imp 9776 9783
imp 9784 89
= 7913 6785
imp 9786 89
all 9787
imp 9788 89
+ 6790 667
= 17 9790
imp 9791 89
all 9792
imp 9793 89
imp 9794 89
imp 9789 9795
imp 9796 89
imp 9797 89
imp 9785 9798
imp 9799 89
imp 9800 89
imp 9769 9801
imp 9802 89
imp 9803 89
imp 1261 9804
imp 9805 89
imp 9806 89
imp 1249 9807
imp 9808 89
imp 9809 89
all 9810
imp 9811 89
imp 9812 89
all 9813
imp 9814 89
imp 9815 89
all 9816
imp 9817 89
imp 9818 89
all 9819
imp 9820 89
= 1382 9772
imp 9822 89
all 9823
imp 9824 89
+ 9777 353
= 132 9826
imp 9827 89
all 9828
imp 9829 89
imp 9830 89
imp 9825 9831
imp 9832 89
= 1262 6785
imp 9834 89
all 9835
imp 9836 89
+ 6790 230
= 17 9838
imp 9839 89
all 9840
imp 9841 89
imp 9842 89
imp 9837 9843
imp 9844 89
imp 9845 89
imp 9833 9846
imp 9847 89
imp 9848 89
imp 9769 9849
imp 9850 89
imp 9851 89
imp 1261 9852
imp 9853 89
imp 9854 89
imp 1249 9855
imp 9856 89
imp 9857 89
all 9858
imp 9859 89
imp 9860 89
all 9861
imp 9862 89
imp 9863 89
all 9864
imp 9865 89
imp 9866 89
all 9867
imp 9868 89
= 398 5
= 353 1
imp 9871 89
imp 9870 9872
imp 9873 89
imp 9869 9874
imp 9821 9875
all 9876
= 1262 2928
imp 9878 89
all 9879
imp 9880 89
imp 9881 4781
all 9882
all 9883
all 9884
all 9885
all 9886
+ 6783 1
* 1944 117
s 9889
= 9888 9890
imp 9891 89
all 9892
imp 9893 89
* 1 9890
+ 9895 1329
= 132 9896
imp 9897 89
all 9898
imp 9899 89
imp 9900 89
imp 9894 9901
imp 9902 89
= 1899 6936
imp 9904 89
all 9905
imp 9906 89
+ 6941 398
= 17 9908
imp 9909 89
all 9910
imp 9911 89
imp 9912 89
imp 9907 9913
imp 9914 89
imp 9915 89
imp 9903 9916
imp 9917 89
imp 9918 89
imp 9887 9919
imp 9920 89
imp 9921 89
imp 1261 9922
imp 9923 89
imp 9924 89
imp 1249 9925
imp 9926 89
imp 9927 89
all 9928
imp 9929 89
imp 9930 89
all 9931
imp 9932 89
imp 9933 89
all 9934
imp 9935 89
imp 9936 89
all 9937
imp 9938 89
= 1382 9890
imp 9940 89
all 9941
imp 9942 89
+ 9895 353
= 132 9944
imp 9945 89
all 9946
imp 9947 89
imp 9948 89
imp 9943 9949
imp 9950 89
= 1262 6936
imp 9952 89
all 9953
imp 9954 89
+ 6941 230
= 17 9956
imp 9957 89
all 9958
imp 9959 89
imp 9960 89
imp 9955 9961
imp 9962 89
imp 9963 89
imp 9951 9964
imp 9965 89
imp 9966 89
imp 9887 9967
imp 9968 89
imp 9969 89
imp 1261 9970
imp 9971 89
imp 9972 89
imp 1249 9973
imp 9974 89
imp 9975 89
all 9976
imp 9977 89
imp 9978 89
all 9979
imp 9980 89
imp 9981 89
all 9982
imp 9983 89
imp 9984 89
all 9985
imp 9986 89
= 395 5
imp 9988 983
imp 9989 89
imp 9987 9990
imp 9939 9991
all 9992
all 9993
= 1262 4613
imp 9995 89
all 9996
imp 9997 89
imp 9998 4905
all 9999
all 10000
all 10001
all 10002
all 10003
* 7158 117
s 10005
= 1886 10006
imp 10007 89
all 10008
imp 10009 89
* 1 10006
+ 10011 395
= 132 10012
imp 10013 89
all 10014
imp 10015 89
imp 10016 89
imp 10010 10017
imp 10018 89
= 1899 7160
imp 10020 89
all 10021
imp 10022 89
+ 7165 398
= 17 10024
imp 10025 89
all 10026
imp 10027 89
imp 10028 89
imp 10023 10029
imp 10030 89
imp 10031 89
imp 10019 10032
imp 10033 89
imp 10034 89
imp 10004 10035
imp 10036 89
imp 10037 89
imp 1261 10038
imp 10039 89
imp 10040 89
imp 1249 10041
imp 10042 89
imp 10043 89
all 10044
imp 10045 89
imp 10046 89
all 10047
imp 10048 89
imp 10049 89
all 10050
imp 10051 89
imp 10052 89
all 10053
imp 10054 89
= 1382 10006
imp 10056 89
all 10057
imp 10058 89
+ 10011 353
= 132 10060
imp 10061 89
all 10062
imp 10063 89
imp 10064 89
imp 10059 10065
imp 10066 89
= 1262 7160
imp 10068 89
all 10069
imp 10070 89
+ 7165 230
= 17 10072
imp 10073 89
all 10074
imp 10075 89
imp 10076 89
imp 10071 10077
imp 10078 89
imp 10079 89
imp 10067 10080
imp 10081 89
imp 10082 89
imp 10004 10083
imp 10084 89
imp 10085 89
imp 1261 10086
imp 10087 89
imp 10088 89
imp 1249 10089
imp 10090 89
imp 10091 89
all 10092
imp 10093 89
imp 10094 89
all 10095
imp 10096 89
imp 10097 89
all 10098
imp 10099 89
imp 10100 89
all 10101
imp 10102 89
imp 10103 985
imp 10055 10104
all 10105
all 10106
all 10107
imp 6822 1915
imp 10109 89
imp 10110 89
imp 1261 10111
imp 10112 89
imp 10113 89
imp 1249 10114
imp 10115 89
imp 10116 89
all 10117
imp 10118 89
imp 10119 89
all 10120
imp 10121 89
imp 10122 89
all 10123
imp 10124 89
imp 10125 89
all 10126
imp 10127 89
imp 6822 1525
imp 10129 89
imp 10130 89
imp 1261 10131
imp 10132 89
imp 10133 89
imp 1249 10134
imp 10135 89
imp 10136 89
all 10137
imp 10138 89
imp 10139 89
all 10140
imp 10141 89
imp 10142 89
all 10143
imp 10144 89
imp 10145 89
all 10146
imp 10147 89
imp 10148 985
imp 10128 10149
all 10150
all 10151
all 10152
all 10153
spec 1942 398 3375
spec 10154 353 10155
spec 10108 230 10156
spec 9994 132 10157
spec 9877 5 10158
spec 9759 1 10159
mp 9650 10160 3375
imp 4975 2958
all 10162
all 10163
all 10164
all 10165
all 10166
imp 10167 5012
imp 10168 89
imp 10169 89
imp 1261 10170
imp 10171 89
imp 10172 89
imp 1249 10173
imp 10174 89
imp 10175 89
all 10176
imp 10177 89
imp 10178 89
all 10179
imp 10180 89
imp 10181 89
all 10182
imp 10183 89
imp 10184 89
all 10185
imp 10186 89
+ 353 0
add0 353
law 10189
subst 10187 10188 353 10190 3375
mp 9602 10161 10191
mp 9574 3375 3375
intro 10193
intro 10194
mp 9576 10192 10195
intro 10196
dne 10197
= 9552 3071
imp 10199 89
all 10200
imp 10201 89
imp 10202 89
all 10203
imp 10204 89
+ 398 579
= 9562 10206
imp 10207 89
all 10208
imp 10209 89
imp 10210 89
all 10211
imp 10212 89
imp 10213 89
imp 10205 10214
imp 10215 89
mp 9573 3375 3375
intro 10217
intro 10218
mp 9576 10192 10219
intro 10220
dne 10221
+ 9550 2772
+ 10223 3057
+ 395 579
= 10224 10225
imp 10226 89
all 10227
imp 10228 89
imp 10229 89
all 10230
imp 10231 89
+ 9527 2783
+ 10233 3057
= 10234 3071
imp 10235 89
all 10236
imp 10237 89
imp 10238 89
all 10239
imp 10240 89
imp 10241 89
imp 10232 10242
imp 10243 89
+ 2773 2060
= 10245 2062
imp 10246 89
all 10247
imp 10248 89
imp 10249 89
all 10250
imp 10251 89
+ 2784 2060
= 10253 2071
imp 10254 89
all 10255
imp 10256 89
imp 10257 89
all 10258
imp 10259 89
imp 10260 89
imp 10252 10261
imp 10262 89
all 10263
spec 2797 398 3375
spec 10264 230 10265
spec 10244 132 10266
subst 10216 230 5 10222 10267
subst 9572 132 1 10198 10268
subst 9539 51 117 9549 10269
subst 9438 0 17 9515 10270
intro 10271
intro 10272
gen 10273
gen 10274
gen 10275
gen 10276
mp 9410 9411 10277
imp 7195 4781
all 10279
all 10280
all 10281
all 10282
all 10283
imp 10284 7274
imp 10285 89
imp 10286 89
imp 1261 10287
imp 10288 89
imp 10289 89
imp 1249 10290
imp 10291 89
imp 10292 89
all 10293
imp 10294 89
imp 10295 89
all 10296
imp 10297 89
imp 10298 89
all 10299
imp 10300 89
imp 10301 89
all 10302
imp 10303 89
= 1382 667
imp 10305 89
all 10306
imp 10307 89
= 1262 667
imp 10309 89
all 10310
imp 10311 89
imp 10312 89
imp 10308 10313
imp 10314 89
+ 1554 2803
= 10316 2833
imp 10317 89
all 10318
imp 10319 89
imp 10320 89
all 10321
imp 10322 89
+ 1566 2803
= 10324 2844
imp 10325 89
all 10326
imp 10327 89
imp 10328 89
all 10329
imp 10330 89
imp 10331 89
imp 10323 10332
imp 10333 89
imp 10334 89
imp 10315 10335
imp 10336 89
imp 10337 89
imp 10304 10338
imp 10339 89
imp 10340 89
all 10341
imp 10342 89
imp 10343 89
all 10344
= 1262 7158
imp 10346 89
all 10347
imp 10348 89
imp 10349 4643
all 10350
all 10351
all 10352
all 10353
all 10354
* 5390 117
s 10356
= 7086 10357
imp 10358 89
all 10359
imp 10360 89
* 1 10357
+ 10362 402
= 132 10363
imp 10364 89
all 10365
imp 10366 89
imp 10367 89
imp 10361 10368
imp 10369 89
= 1262 5392
imp 10371 89
all 10372
imp 10373 89
+ 5397 230
= 17 10375
imp 10376 89
all 10377
imp 10378 89
imp 10379 89
imp 10374 10380
imp 10381 89
imp 10382 89
imp 10370 10383
imp 10384 89
imp 10385 89
imp 10355 10386
imp 10387 89
imp 10388 89
imp 1261 10389
imp 10390 89
imp 10391 89
imp 1249 10392
imp 10393 89
imp 10394 89
all 10395
imp 10396 89
imp 10397 89
all 10398
imp 10399 89
imp 10400 89
all 10401
imp 10402 89
imp 10403 89
all 10404
imp 10405 89
imp 8235 4905
all 10407
all 10408
all 10409
all 10410
all 10411
= 1382 8243
imp 10413 89
all 10414
imp 10415 89
+ 8248 353
= 132 10417
imp 10418 89
all 10419
imp 10420 89
imp 10421 89
imp 10416 10422
imp 10423 89
imp 10424 9729
imp 10425 89
imp 10426 89
imp 10412 10427
imp 10428 89
imp 10429 89
imp 1261 10430
imp 10431 89
imp 10432 89
imp 1249 10433
imp 10434 89
imp 10435 89
all 10436
imp 10437 89
imp 10438 89
all 10439
imp 10440 89
imp 10441 89
all 10442
imp 10443 89
imp 10444 89
all 10445
imp 10446 89
= 1899 1263
imp 10448 89
all 10449
imp 10450 89
imp 5223 89
imp 10451 10452
imp 10453 89
+ 1554 1611
+ 395 1613
= 10455 10456
imp 10457 89
all 10458
imp 10459 89
imp 10460 89
all 10461
imp 10462 89
+ 1566 1611
+ 132 1613
= 10464 10465
imp 10466 89
all 10467
imp 10468 89
imp 10469 89
all 10470
imp 10471 89
imp 10472 89
imp 10463 10473
imp 10474 89
imp 10475 89
imp 10454 10476
imp 10477 89
imp 10478 89
imp 10447 10479
imp 10480 89
imp 10481 89
all 10482
imp 10483 89
imp 10484 89
all 10485
imp 10486 89
imp 10406 10487
= 1262 7369
imp 10489 89
all 10490
imp 10491 89
imp 10492 4781
all 10493
all 10494
all 10495
all 10496
all 10497
s 5324
* 10499 117
s 10500
= 1382 10501
imp 10502 89
all 10503
imp 10504 89
* 1 10501
+ 10506 353
= 132 10507
imp 10508 89
all 10509
imp 10510 89
imp 10511 89
imp 10505 10512
imp 10513 89
* 10499 5
s 10515
= 1262 10516
imp 10517 89
all 10518
imp 10519 89
* 1 10516
+ 10521 230
= 17 10522
imp 10523 89
all 10524
imp 10525 89
imp 10526 89
imp 10520 10527
imp 10528 89
imp 10529 89
imp 10514 10530
imp 10531 89
imp 10532 89
imp 10498 10533
imp 10534 89
imp 10535 89
imp 1261 10536
imp 10537 89
imp 10538 89
imp 1249 10539
imp 10540 89
imp 10541 89
all 10542
imp 10543 89
imp 10544 89
all 10545
imp 10546 89
imp 10547 89
all 10548
imp 10549 89
imp 10550 89
all 10551
imp 10552 89
imp 9763 5840
all 10554
all 10555
all 10556
all 10557
all 10558
imp 10559 9849
imp 10560 89
imp 10561 89
imp 1261 10562
imp 10563 89
imp 10564 89
imp 1249 10565
imp 10566 89
imp 10567 89
all 10568
imp 10569 89
imp 10570 89
all 10571
imp 10572 89
imp 10573 89
all 10574
imp 10575 89
imp 10576 89
all 10577
imp 10578 89
= 229 1329
imp 10580 89
all 10581
imp 10582 89
imp 5428 89
imp 10583 10584
imp 10585 89
+ 1554 1344
+ 230 1346
= 10587 10588
imp 10589 89
all 10590
imp 10591 89
imp 10592 89
all 10593
imp 10594 89
+ 1566 1344
+ 132 1346
= 10596 10597
imp 10598 89
all 10599
imp 10600 89
imp 10601 89
all 10602
imp 10603 89
imp 10604 89
imp 10595 10605
imp 10606 89
imp 10607 89
imp 10586 10608
imp 10609 89
imp 10610 89
imp 10579 10611
imp 10612 89
imp 10613 89
all 10614
imp 10615 89
imp 10616 89
all 10617
imp 10618 89
imp 10553 10619
all 10620
imp 1268 4905
all 10622
all 10623
all 10624
all 10625
all 10626
imp 10627 1417
imp 10628 89
imp 10629 89
imp 1261 10630
imp 10631 89
imp 10632 89
imp 1249 10633
imp 10634 89
imp 10635 89
all 10636
imp 10637 89
imp 10638 89
all 10639
imp 10640 89
imp 10641 89
all 10642
imp 10643 89
imp 10644 89
all 10645
imp 10646 89
imp 1441 7013
all 10648
all 10649
all 10650
all 10651
all 10652
imp 10653 1525
imp 10654 89
imp 10655 89
imp 1261 10656
imp 10657 89
imp 10658 89
imp 1249 10659
imp 10660 89
imp 10661 89
all 10662
imp 10663 89
imp 10664 89
all 10665
imp 10666 89
imp 10667 89
all 10668
imp 10669 89
imp 10670 89
all 10671
imp 10672 89
= 229 1343
imp 10674 89
all 10675
imp 10676 89
imp 5550 89
imp 10677 10678
imp 10679 89
+ 1554 5949
+ 230 5244
= 10681 10682
imp 10683 89
all 10684
imp 10685 89
imp 10686 89
all 10687
imp 10688 89
+ 1566 5949
+ 132 5244
= 10690 10691
imp 10692 89
all 10693
imp 10694 89
imp 10695 89
all 10696
imp 10697 89
imp 10698 89
imp 10689 10699
imp 10700 89
imp 10701 89
imp 10680 10702
imp 10703 89
imp 10704 89
imp 10673 10705
imp 10706 89
imp 10707 89
all 10708
imp 10709 89
imp 10710 89
all 10711
imp 10712 89
imp 10647 10713
all 10714
all 10715
spec 1594 395 3375
spec 10716 132 10717
spec 10621 117 10718
spec 10488 17 10719
mp 9222 10720 3375
* 402 353
* 348 3053
+ 10722 10723
+ 10724 2060
= 10725 4200
imp 10726 89
all 10727
imp 10728 89
imp 10729 89
all 10730
imp 10731 89
+ 8670 9412
+ 10733 2060
= 10734 2062
imp 10735 89
all 10736
imp 10737 89
imp 10738 89
all 10739
imp 10740 89
imp 10741 89
imp 10732 10742
imp 10743 89
* 348 10722
+ 2889 10745
+ 10746 2803
= 10747 2806
imp 10748 89
all 10749
imp 10750 89
imp 10751 89
all 10752
imp 10753 89
* 402 398
+ 2877 10755
+ 10756 2803
= 10757 2818
imp 10758 89
all 10759
imp 10760 89
imp 10761 89
all 10762
imp 10763 89
imp 10764 89
imp 10754 10765
imp 10766 89
+ 4751 2916
= 1262 10768
imp 10769 89
all 10770
imp 10771 89
imp 10772 5840
all 10773
all 10774
all 10775
all 10776
all 10777
+ 1454 1329
s 10779
* 10780 117
s 10781
= 1382 10782
imp 10783 89
all 10784
imp 10785 89
* 1 10782
+ 10787 353
= 132 10788
imp 10789 89
all 10790
imp 10791 89
imp 10792 89
imp 10786 10793
imp 10794 89
* 10780 5
s 10796
= 1262 10797
imp 10798 89
all 10799
imp 10800 89
* 1 10797
+ 10802 230
= 17 10803
imp 10804 89
all 10805
imp 10806 89
imp 10807 89
imp 10801 10808
imp 10809 89
imp 10810 89
imp 10795 10811
imp 10812 89
imp 10813 89
imp 10778 10814
imp 10815 89
imp 10816 89
imp 1261 10817
imp 10818 89
imp 10819 89
imp 1249 10820
imp 10821 89
imp 10822 89
all 10823
imp 10824 89
imp 10825 89
all 10826
imp 10827 89
imp 10828 89
all 10829
imp 10830 89
imp 10831 89
all 10832
imp 10833 89
= 1382 1329
imp 10835 89
all 10836
imp 10837 89
imp 3242 89
imp 10838 10839
imp 10840 89
+ 398 1346
= 10587 10842
imp 10843 89
all 10844
imp 10845 89
imp 10846 89
all 10847
imp 10848 89
+ 353 1346
= 10596 10850
imp 10851 89
all 10852
imp 10853 89
imp 10854 89
all 10855
imp 10856 89
imp 10857 89
imp 10849 10858
imp 10859 89
imp 10860 89
imp 10841 10861
imp 10862 89
imp 10863 89
imp 10834 10864
imp 10865 89
imp 10866 89
all 10867
imp 10868 89
imp 10869 89
all 10870
+ 2928 1454
s 10872
= 1262 10873
imp 10874 89
all 10875
imp 10876 89
imp 10877 4781
all 10878
all 10879
all 10880
all 10881
all 10882
+ 1343 667
s 10884
s 10885
* 10886 117
s 10887
= 1886 10888
imp 10889 89
all 10890
imp 10891 89
* 1 10888
+ 10893 395
= 132 10894
imp 10895 89
all 10896
imp 10897 89
imp 10898 89
imp 10892 10899
imp 10900 89
* 10886 5
s 10902
= 1899 10903
imp 10904 89
all 10905
imp 10906 89
* 1 10903
+ 10908 398
= 17 10909
imp 10910 89
all 10911
imp 10912 89
imp 10913 89
imp 10907 10914
imp 10915 89
imp 10916 89
imp 10901 10917
imp 10918 89
imp 10919 89
imp 10883 10920
imp 10921 89
imp 10922 89
imp 1261 10923
imp 10924 89
imp 10925 89
imp 1249 10926
imp 10927 89
imp 10928 89
all 10929
imp 10930 89
imp 10931 89
all 10932
imp 10933 89
imp 10934 89
all 10935
imp 10936 89
imp 10937 89
all 10938
imp 10939 89
+ 4613 2985
s 10941
= 1262 10942
imp 10943 89
all 10944
imp 10945 89
imp 10946 4905
all 10947
all 10948
all 10949
all 10950
all 10951
+ 1442 1263
s 10953
s 10954
* 10955 117
s 10956
= 7086 10957
imp 10958 89
all 10959
imp 10960 89
* 1 10957
+ 10962 402
= 132 10963
imp 10964 89
all 10965
imp 10966 89
imp 10967 89
imp 10961 10968
imp 10969 89
* 10955 5
s 10971
= 1262 10972
imp 10973 89
all 10974
imp 10975 89
* 1 10972
+ 10977 230
= 17 10978
imp 10979 89
all 10980
imp 10981 89
imp 10982 89
imp 10976 10983
imp 10984 89
imp 10985 89
imp 10970 10986
imp 10987 89
imp 10988 89
imp 10952 10989
imp 10990 89
imp 10991 89
imp 1261 10992
imp 10993 89
imp 10994 89
imp 1249 10995
imp 10996 89
imp 10997 89
all 10998
imp 10999 89
imp 11000 89
all 11001
imp 11002 89
imp 11003 89
all 11004
imp 11005 89
imp 11006 89
all 11007
imp 11008 89
+ 4875 2928
= 1262 11010
imp 11011 89
all 11012
imp 11013 89
imp 11014 7013
all 11015
all 11016
all 11017
all 11018
all 11019
s 2986
* 11021 117
s 11022
= 1382 11023
imp 11024 89
all 11025
imp 11026 89
* 1 11023
+ 11028 353
= 132 11029
imp 11030 89
all 11031
imp 11032 89
imp 11033 89
imp 11027 11034
imp 11035 89
* 11021 5
s 11037
= 1262 11038
imp 11039 89
all 11040
imp 11041 89
* 1 11038
+ 11043 230
= 17 11044
imp 11045 89
all 11046
imp 11047 89
imp 11048 89
imp 11042 11049
imp 11050 89
imp 11051 89
imp 11036 11052
imp 11053 89
imp 11054 89
imp 11020 11055
imp 11056 89
imp 11057 89
imp 1261 11058
imp 11059 89
imp 11060 89
imp 1249 11061
imp 11062 89
imp 11063 89
all 11064
imp 11065 89
imp 11066 89
all 11067
imp 11068 89
imp 11069 89
all 11070
imp 11071 89
imp 11072 89
all 11073
imp 11074 89
= 1899 1343
imp 11076 89
all 11077
imp 11078 89
imp 11079 10678
imp 11080 89
+ 395 5244
= 10681 11082
imp 11083 89
all 11084
imp 11085 89
imp 11086 89
all 11087
imp 11088 89
imp 11089 10699
imp 11090 89
imp 11091 89
imp 11081 11092
imp 11093 89
imp 11094 89
imp 11075 11095
imp 11096 89
imp 11097 89
all 11098
imp 11099 89
imp 11100 89
all 11101
imp 11102 89
imp 11009 11103
s 10768
= 1262 11105
imp 11106 89
all 11107
imp 11108 89
imp 11109 5840
all 11110
all 11111
all 11112
all 11113
all 11114
s 10780
* 11116 117
s 11117
= 1382 11118
imp 11119 89
all 11120
imp 11121 89
* 1 11118
+ 11123 353
= 132 11124
imp 11125 89
all 11126
imp 11127 89
imp 11128 89
imp 11122 11129
imp 11130 89
* 11116 5
s 11132
= 1262 11133
imp 11134 89
all 11135
imp 11136 89
* 1 11133
+ 11138 230
= 17 11139
imp 11140 89
all 11141
imp 11142 89
imp 11143 89
imp 11137 11144
imp 11145 89
imp 11146 89
imp 11131 11147
imp 11148 89
imp 11149 89
imp 11115 11150
imp 11151 89
imp 11152 89
imp 1261 11153
imp 11154 89
imp 11155 89
imp 1249 11156
imp 11157 89
imp 11158 89
all 11159
imp 11160 89
imp 11161 89
all 11162
imp 11163 89
imp 11164 89
all 11165
imp 11166 89
imp 11167 89
all 11168
imp 11169 89
+ 5810 4613
= 1262 11171
imp 11172 89
all 11173
imp 11174 89
imp 11175 7237
all 11176
all 11177
all 11178
all 11179
all 11180
+ 2916 1442
s 11182
* 11183 117
s 11184
= 1382 11185
imp 11186 89
all 11187
imp 11188 89
* 1 11185
+ 11190 353
= 132 11191
imp 11192 89
all 11193
imp 11194 89
imp 11195 89
imp 11189 11196
imp 11197 89
* 11183 5
s 11199
= 1262 11200
imp 11201 89
all 11202
imp 11203 89
* 1 11200
+ 11205 230
= 17 11206
imp 11207 89
all 11208
imp 11209 89
imp 11210 89
imp 11204 11211
imp 11212 89
imp 11213 89
imp 11198 11214
imp 11215 89
imp 11216 89
imp 11181 11217
imp 11218 89
imp 11219 89
imp 1261 11220
imp 11221 89
imp 11222 89
imp 1249 11223
imp 11224 89
imp 11225 89
all 11226
imp 11227 89
imp 11228 89
all 11229
imp 11230 89
imp 11231 89
all 11232
imp 11233 89
imp 11234 89
all 11235
imp 11236 89
= 229 1442
imp 11238 89
all 11239
imp 11240 89
imp 5675 89
imp 11241 11242
imp 11243 89
+ 1554 1455
+ 230 1457
= 11245 11246
imp 11247 89
all 11248
imp 11249 89
imp 11250 89
all 11251
imp 11252 89
+ 1566 1455
= 11254 6607
imp 11255 89
all 11256
imp 11257 89
imp 11258 89
all 11259
imp 11260 89
imp 11261 89
imp 11253 11262
imp 11263 89
imp 11264 89
imp 11244 11265
imp 11266 89
imp 11267 89
imp 11237 11268
imp 11269 89
imp 11270 89
all 11271
imp 11272 89
imp 11273 89
all 11274
imp 11275 89
imp 11170 11276
all 11277
imp 1268 7013
all 11279
all 11280
all 11281
all 11282
all 11283
imp 11284 1417
imp 11285 89
imp 11286 89
imp 1261 11287
imp 11288 89
imp 11289 89
imp 1249 11290
imp 11291 89
imp 11292 89
all 11293
imp 11294 89
imp 11295 89
all 11296
imp 11297 89
imp 11298 89
all 11299
imp 11300 89
imp 11301 89
all 11302
imp 11303 89
imp 1441 7444
all 11305
all 11306
all 11307
all 11308
all 11309
imp 11310 1525
imp 11311 89
imp 11312 89
imp 1261 11313
imp 11314 89
imp 11315 89
imp 1249 11316
imp 11317 89
imp 11318 89
all 11319
imp 11320 89
imp 11321 89
all 11322
imp 11323 89
imp 11324 89
all 11325
imp 11326 89
imp 11327 89
all 11328
imp 11329 89
= 229 1454
imp 11331 89
all 11332
imp 11333 89
imp 6892 89
imp 11334 11335
imp 11336 89
+ 1554 3572
+ 230 3574
= 11338 11339
imp 11340 89
all 11341
imp 11342 89
imp 11343 89
all 11344
imp 11345 89
+ 1566 3572
= 11347 6630
imp 11348 89
all 11349
imp 11350 89
imp 11351 89
all 11352
imp 11353 89
imp 11354 89
imp 11346 11355
imp 11356 89
imp 11357 89
imp 11337 11358
imp 11359 89
imp 11360 89
imp 11330 11361
imp 11362 89
imp 11363 89
all 11364
imp 11365 89
imp 11366 89
all 11367
imp 11368 89
imp 11304 11369
all 11370
all 11371
+ 402 353
spec 1594 570 3375
spec 11372 11373 11374
spec 11278 117 11375
spec 11104 17 11376
imp 4975 4905
all 11378
all 11379
all 11380
all 11381
all 11382
= 7086 4983
imp 11384 89
all 11385
imp 11386 89
+ 4988 402
= 132 11388
imp 11389 89
all 11390
imp 11391 89
imp 11392 89
imp 11387 11393
imp 11394 89
= 1886 2242
imp 11396 89
all 11397
imp 11398 89
+ 2247 395
= 17 11400
imp 11401 89
all 11402
imp 11403 89
imp 11404 89
imp 11399 11405
imp 11406 89
imp 11407 89
imp 11395 11408
imp 11409 89
imp 11410 89
imp 11383 11411
imp 11412 89
imp 11413 89
imp 1261 11414
imp 11415 89
imp 11416 89
imp 1249 11417
imp 11418 89
imp 11419 89
all 11420
imp 11421 89
imp 11422 89
all 11423
imp 11424 89
imp 11425 89
all 11426
imp 11427 89
imp 11428 89
all 11429
imp 11430 89
+ 402 699
s 11373
+ 570 561
= 11434 1
+ 353 402
+ 51 11436
+ 570 398
s 11438
= 1 11439
= 11439 1
+ 11436 51
+ 398 570
+ 11443 51
= 11444 1
+ 51 402
+ 353 11446
spec 6180 402 6187
+ 402 51
+ 353 11449
+ 570 51
+ 398 11451
= 11452 6080
+ 570 1
+ 1 570
= 11454 11455
spec 15 402 3375
spec 11456 51 11457
refl 11450
law 11459
subst 11453 11449 11446 11458 11460
+ 11443 1
+ 398 11454
= 11462 11463
+ 395 5
+ 11465 1
= 11466 6181
all 11467
spec 23 353 3375
spec 11468 402 11469
spec 11464 51 11470
subst 11445 11450 11447 11461 11471
subst 11445 11447 11437 11448 11472
s 11436
= 1 11444
+ 11436 0
s 11476
+ 11443 0
s 11478
= 11479 198
add0 11436
law 11481
refl 11477
law 11483
subst 11480 11476 11436 11482 11484
addS 11436 0
law 11486
subst 11445 11477 11474 11485 11487
refl 11442
law 11489
subst 11475 11442 11474 11488 11490
= 11439 198
spec 11456 353 11457
refl 11433
law 11494
subst 11492 11373 11436 11493 11495
subst 11441 11474 11442 11491 11496
subst 11441 11442 11437 11473 11497
subst 11440 11433 11437 11498 11495
+ 402 6067
+ 51 398
+ 570 11501
= 11502 1
+ 51 11373
+ 51 11438
= 11505 352
refl 11504
law 11507
subst 11506 11373 11436 11493 11508
+ 570 352
+ 51 11454
= 11510 11511
+ 667 8
+ 5 6319
= 11513 11514
all 11515
spec 34 402 3375
spec 11516 51 11517
spec 11512 353 11518
subst 11503 11504 11437 11509 11519
= 11434 11454
= 561 1
= 1 6169
= 6169 1
s 10188
+ 398 0
s 11526
= 11527 198
refl 11525
law 11529
subst 11528 10188 353 10190 11530
addS 353 0
law 11532
subst 11524 11525 699 11531 11533
refl 6100
law 11535
subst 11523 6100 699 11534 11536
subst 11522 6100 6067 6174 11537
refl 11432
law 11539
subst 11521 699 6067 11538 11540
subst 11435 11500 11437 11520 11541
subst 11435 11437 11433 11499 11542
subst 11431 11432 11433 11543 3375
mp 10940 11377 11544
* 348 2889
+ 2814 11546
+ 11547 1611
= 11548 7538
imp 11549 89
all 11550
imp 11551 89
imp 11552 89
all 11553
imp 11554 89
+ 2876 2800
+ 11556 1611
+ 230 1613
= 11557 11558
imp 11559 89
all 11560
imp 11561 89
imp 11562 89
all 11563
imp 11564 89
imp 11565 89
imp 11555 11566
imp 11567 89
* 1263 402
* 348 2814
+ 11569 11570
+ 11571 1344
= 11572 10842
imp 11573 89
all 11574
imp 11575 89
imp 11576 89
all 11577
imp 11578 89
* 1263 395
+ 11580 2799
+ 11581 1344
= 11582 10850
imp 11583 89
all 11584
imp 11585 89
imp 11586 89
all 11587
imp 11588 89
imp 11589 89
imp 11579 11590
imp 11591 89
+ 402 1346
= 1345 11593
imp 11594 89
all 11595
imp 11596 89
imp 11597 89
all 11598
imp 11599 89
= 1357 7571
imp 11601 89
all 11602
imp 11603 89
imp 11604 89
all 11605
imp 11606 89
imp 11607 89
imp 11600 11608
imp 11609 89
* 1263 230
* 667 132
* 348 11612
+ 11611 11613
+ 11614 1344
= 11615 1347
imp 11616 89
all 11617
imp 11618 89
imp 11619 89
all 11620
imp 11621 89
* 1263 132
* 667 230
+ 11623 11624
+ 11625 1344
= 11626 1358
imp 11627 89
all 11628
imp 11629 89
imp 11630 89
all 11631
imp 11632 89
imp 11633 89
imp 11622 11634
imp 11635 89
* 1329 353
* 348 11611
+ 11637 11638
+ 11639 5949
= 11640 10691
imp 11641 89
all 11642
imp 11643 89
imp 11644 89
all 11645
imp 11646 89
* 1329 230
* 1263 353
+ 11648 11649
+ 11650 5949
= 11651 5960
imp 11652 89
all 11653
imp 11654 89
imp 11655 89
all 11656
imp 11657 89
imp 11658 89
imp 11647 11659
imp 11660 89
* 348 230
+ 1841 11662
+ 11663 5949
+ 570 5244
= 11664 11665
imp 11666 89
all 11667
imp 11668 89
imp 11669 89
all 11670
imp 11671 89
+ 353 1218
+ 11673 5949
+ 402 5244
= 11674 11675
imp 11676 89
all 11677
imp 11678 89
imp 11679 89
all 11680
imp 11681 89
imp 11682 89
imp 11672 11683
imp 11684 89
* 348 117
+ 1355 11686
+ 11687 5949
= 11688 11082
imp 11689 89
all 11690
imp 11691 89
imp 11692 89
all 11693
imp 11694 89
+ 132 1215
+ 11696 5949
= 11697 6253
imp 11698 89
all 11699
imp 11700 89
imp 11701 89
all 11702
imp 11703 89
imp 11704 89
imp 11695 11705
imp 11706 89
* 1329 570
* 348 11569
+ 11708 11709
+ 11710 5949
= 11711 11082
imp 11712 89
all 11713
imp 11714 89
imp 11715 89
all 11716
imp 11717 89
* 1329 402
* 1263 570
+ 11719 11720
+ 11721 5949
= 11722 6253
imp 11723 89
all 11724
imp 11725 89
imp 11726 89
all 11727
imp 11728 89
imp 11729 89
imp 11718 11730
imp 11731 89
imp 11707 11732
imp 11685 11733
imp 11661 11734
* 1343 398
* 348 11637
+ 11736 11737
+ 11738 1455
= 11739 11246
imp 11740 89
all 11741
imp 11742 89
imp 11743 89
all 11744
imp 11745 89
* 1343 353
* 1329 398
+ 11747 11748
+ 11749 1455
= 11750 6607
imp 11751 89
all 11752
imp 11753 89
imp 11754 89
all 11755
imp 11756 89
imp 11757 89
imp 11746 11758
imp 11759 89
+ 1830 1455
+ 667 1457
= 11761 11762
imp 11763 89
all 11764
imp 11765 89
imp 11766 89
all 11767
imp 11768 89
+ 1842 1455
+ 570 1457
= 11770 11771
imp 11772 89
all 11773
imp 11774 89
imp 11775 89
all 11776
imp 11777 89
imp 11778 89
imp 11769 11779
imp 11780 89
* 1343 667
* 348 11708
+ 11782 11783
+ 11784 1455
= 11785 1458
imp 11786 89
all 11787
imp 11788 89
imp 11789 89
all 11790
imp 11791 89
* 1343 570
* 1329 667
+ 11793 11794
+ 11795 1455
= 11796 1467
imp 11797 89
all 11798
imp 11799 89
imp 11800 89
all 11801
imp 11802 89
imp 11803 89
imp 11792 11804
imp 11805 89
imp 1477 11806
imp 11781 11807
imp 11760 11808
all 11809
* 1442 395
* 348 11736
+ 11811 11812
+ 11813 3572
+ 353 3574
= 11814 11815
imp 11816 89
all 11817
imp 11818 89
imp 11819 89
all 11820
imp 11821 89
* 1442 398
* 1343 395
+ 11823 11824
+ 11825 3572
= 11826 6630
imp 11827 89
all 11828
imp 11829 89
imp 11830 89
all 11831
imp 11832 89
imp 11833 89
imp 11822 11834
imp 11835 89
* 348 398
+ 2841 11837
+ 11838 3572
+ 1263 3574
= 11839 11840
imp 11841 89
all 11842
imp 11843 89
imp 11844 89
all 11845
imp 11846 89
+ 395 1828
+ 11848 3572
+ 667 3574
= 11849 11850
imp 11851 89
all 11852
imp 11853 89
imp 11854 89
all 11855
imp 11856 89
imp 11857 89
imp 11847 11858
imp 11859 89
+ 1841 1341
+ 11861 3572
= 11862 3575
imp 11863 89
all 11864
imp 11865 89
imp 11866 89
all 11867
imp 11868 89
+ 353 1355
+ 11870 3572
= 11871 3584
imp 11872 89
all 11873
imp 11874 89
imp 11875 89
all 11876
imp 11877 89
imp 11878 89
imp 11869 11879
imp 11880 89
* 1442 1263
* 348 11782
+ 11882 11883
+ 11884 3572
= 11885 3575
imp 11886 89
all 11887
imp 11888 89
imp 11889 89
all 11890
imp 11891 89
* 1442 667
* 1343 1263
+ 11893 11894
+ 11895 3572
= 11896 3584
imp 11897 89
all 11898
imp 11899 89
imp 11900 89
all 11901
imp 11902 89
imp 11903 89
imp 11892 11904
imp 11905 89
imp 11881 11906
imp 11860 11907
imp 11836 11908
all 11909
all 11910
* 1454 402
* 348 11811
+ 11912 11913
+ 11914 3254
+ 230 3256
= 11915 11916
imp 11917 89
all 11918
imp 11919 89
imp 11920 89
all 11921
imp 11922 89
* 1454 395
* 1442 402
+ 11924 11925
+ 11926 3254
+ 132 3256
= 11927 11928
imp 11929 89
all 11930
imp 11931 89
imp 11932 89
all 11933
imp 11934 89
imp 11935 89
imp 11923 11936
imp 11937 89
+ 2831 3254
+ 1329 3256
= 11939 11940
imp 11941 89
all 11942
imp 11943 89
imp 11944 89
all 11945
imp 11946 89
+ 2842 3254
+ 1263 3256
= 11948 11949
imp 11950 89
all 11951
imp 11952 89
imp 11953 89
all 11954
imp 11955 89
imp 11956 89
imp 11947 11957
imp 11958 89
* 1454 1329
* 348 11882
+ 11960 11961
+ 11962 3254
= 11963 3257
imp 11964 89
all 11965
imp 11966 89
imp 11967 89
all 11968
imp 11969 89
* 1454 1263
* 1442 1329
+ 11971 11972
+ 11973 3254
= 11974 3266
imp 11975 89
all 11976
imp 11977 89
imp 11978 89
all 11979
imp 11980 89
imp 11981 89
imp 11970 11982
imp 11983 89
imp 3276 11984
imp 11959 11985
imp 11938 11986
all 11987
all 11988
all 11989
* 2985 570
* 348 11912
+ 11991 11992
+ 11993 2929
+ 230 2931
= 11994 11995
imp 11996 89
all 11997
imp 11998 89
imp 11999 89
all 12000
imp 12001 89
* 2985 402
* 1454 570
+ 12003 12004
+ 12005 2929
+ 132 2931
= 12006 12007
imp 12008 89
all 12009
imp 12010 89
imp 12011 89
all 12012
imp 12013 89
imp 12014 89
imp 12002 12015
imp 12016 89
* 347 570
* 348 402
+ 12018 12019
+ 12020 2929
+ 1343 2931
= 12021 12022
imp 12023 89
all 12024
imp 12025 89
imp 12026 89
all 12027
imp 12028 89
+ 570 2829
+ 12030 2929
+ 353 2931
= 12031 12032
imp 12033 89
all 12034
imp 12035 89
imp 12036 89
all 12037
imp 12038 89
imp 12039 89
imp 12029 12040
imp 12041 89
* 2985 1343
* 1454 353
* 348 12044
+ 12043 12045
+ 12046 2929
= 12047 2932
imp 12048 89
all 12049
imp 12050 89
imp 12051 89
all 12052
imp 12053 89
* 2985 353
* 1454 1343
+ 12055 12056
+ 12057 2929
= 12058 2941
imp 12059 89
all 12060
imp 12061 89
imp 12062 89
all 12063
imp 12064 89
imp 12065 89
imp 12054 12066
imp 12067 89
imp 2951 12068
imp 12042 12069
imp 12017 12070
all 12071
all 12072
all 12073
all 12074
* 2916 667
* 348 11991
+ 12076 12077
+ 12078 4614
+ 230 4616
= 12079 12080
imp 12081 89
all 12082
imp 12083 89
imp 12084 89
all 12085
imp 12086 89
* 2916 570
* 2985 667
+ 12088 12089
+ 12090 4614
+ 132 4616
= 12091 12092
imp 12093 89
all 12094
imp 12095 89
imp 12096 89
all 12097
imp 12098 89
imp 12099 89
imp 12087 12100
imp 12101 89
* 347 667
* 348 570
+ 12103 12104
+ 12105 4614
+ 398 4616
= 12106 12107
imp 12108 89
all 12109
imp 12110 89
imp 12111 89
all 12112
imp 12113 89
+ 667 12018
+ 12115 4614
+ 353 4616
= 12116 12117
imp 12118 89
all 12119
imp 12120 89
imp 12121 89
all 12122
imp 12123 89
imp 12124 89
imp 12114 12125
imp 12126 89
* 2916 398
* 348 12055
+ 12128 12129
+ 12130 4614
= 12131 4617
imp 12132 89
all 12133
imp 12134 89
imp 12135 89
all 12136
imp 12137 89
* 2916 353
* 2985 398
+ 12139 12140
+ 12141 4614
= 12142 4626
imp 12143 89
all 12144
imp 12145 89
imp 12146 89
all 12147
imp 12148 89
imp 12149 89
imp 12138 12150
imp 12151 89
imp 4636 12152
imp 12127 12153
imp 12102 12154
all 12155
all 12156
all 12157
all 12158
all 12159
* 2928 1263
* 2916 395
* 348 12162
+ 12161 12163
+ 12164 4752
+ 230 4754
= 12165 12166
imp 12167 89
all 12168
imp 12169 89
imp 12170 89
all 12171
imp 12172 89
* 2928 395
* 2916 1263
+ 12174 12175
+ 12176 4752
+ 132 4754
= 12177 12178
imp 12179 89
all 12180
imp 12181 89
imp 12182 89
all 12183
imp 12184 89
imp 12185 89
imp 12173 12186
imp 12187 89
* 347 1263
+ 12189 2830
+ 12190 4752
+ 398 4754
= 12191 12192
imp 12193 89
all 12194
imp 12195 89
imp 12196 89
all 12197
imp 12198 89
+ 1263 2841
+ 12200 4752
+ 353 4754
= 12201 12202
imp 12203 89
all 12204
imp 12205 89
imp 12206 89
all 12207
imp 12208 89
imp 12209 89
imp 12199 12210
imp 12211 89
* 2928 398
* 348 12139
+ 12213 12214
+ 12215 4752
= 12216 4755
imp 12217 89
all 12218
imp 12219 89
imp 12220 89
all 12221
imp 12222 89
* 2928 353
+ 12224 12128
+ 12225 4752
= 12226 4764
imp 12227 89
all 12228
imp 12229 89
imp 12230 89
all 12231
imp 12232 89
imp 12233 89
imp 12223 12234
imp 12235 89
imp 4774 12236
imp 12212 12237
imp 12188 12238
all 12239
all 12240
all 12241
all 12242
all 12243
all 12244
* 4613 402
* 348 12174
+ 12246 12247
+ 12248 4876
+ 230 4878
= 12249 12250
imp 12251 89
all 12252
imp 12253 89
imp 12254 89
all 12255
imp 12256 89
* 4613 395
* 2928 402
+ 12258 12259
+ 12260 4876
+ 132 4878
= 12261 12262
imp 12263 89
all 12264
imp 12265 89
imp 12266 89
all 12267
imp 12268 89
imp 12269 89
imp 12257 12270
imp 12271 89
+ 2831 4876
+ 398 4878
= 12273 12274
imp 12275 89
all 12276
imp 12277 89
imp 12278 89
all 12279
imp 12280 89
+ 2842 4876
+ 353 4878
= 12282 12283
imp 12284 89
all 12285
imp 12286 89
imp 12287 89
all 12288
imp 12289 89
imp 12290 89
imp 12281 12291
imp 12292 89
* 4613 398
* 348 12224
+ 12294 12295
+ 12296 4876
= 12297 4879
imp 12298 89
all 12299
imp 12300 89
imp 12301 89
all 12302
imp 12303 89
* 4613 353
+ 12305 12213
+ 12306 4876
= 12307 4888
imp 12308 89
all 12309
imp 12310 89
imp 12311 89
all 12312
imp 12313 89
imp 12314 89
imp 12304 12315
imp 12316 89
imp 4898 12317
imp 12293 12318
imp 12272 12319
all 12320
all 12321
all 12322
all 12323
all 12324
all 12325
all 12326
* 4751 402
+ 12328 2801
+ 12329 5811
+ 230 5813
= 12330 12331
imp 12332 89
all 12333
imp 12334 89
imp 12335 89
all 12336
imp 12337 89
* 4751 395
+ 12339 2815
+ 12340 5811
+ 132 5813
= 12341 12342
imp 12343 89
all 12344
imp 12345 89
imp 12346 89
all 12347
imp 12348 89
imp 12349 89
imp 12338 12350
imp 12351 89
+ 2831 5811
+ 398 5813
= 12353 12354
imp 12355 89
all 12356
imp 12357 89
imp 12358 89
all 12359
imp 12360 89
+ 2842 5811
+ 353 5813
= 12362 12363
imp 12364 89
all 12365
imp 12366 89
imp 12367 89
all 12368
imp 12369 89
imp 12370 89
imp 12361 12371
imp 12372 89
* 4751 398
+ 12374 2878
+ 12375 5811
= 12376 5814
imp 12377 89
all 12378
imp 12379 89
imp 12380 89
all 12381
imp 12382 89
* 4751 353
+ 12384 2889
+ 12385 5811
= 12386 5823
imp 12387 89
all 12388
imp 12389 89
imp 12390 89
all 12391
imp 12392 89
imp 12393 89
imp 12383 12394
imp 12395 89
imp 5833 12396
imp 12373 12397
imp 12352 12398
all 12399
all 12400
all 12401
all 12402
all 12403
all 12404
all 12405
all 12406
+ 2802 6984
+ 230 6986
= 12408 12409
imp 12410 89
all 12411
imp 12412 89
imp 12413 89
all 12414
imp 12415 89
+ 2816 6984
+ 132 6986
= 12417 12418
imp 12419 89
all 12420
imp 12421 89
imp 12422 89
all 12423
imp 12424 89
imp 12425 89
imp 12416 12426
imp 12427 89
+ 2831 6984
+ 398 6986
= 12429 12430
imp 12431 89
all 12432
imp 12433 89
imp 12434 89
all 12435
imp 12436 89
+ 2842 6984
+ 353 6986
= 12438 12439
imp 12440 89
all 12441
imp 12442 89
imp 12443 89
all 12444
imp 12445 89
imp 12446 89
imp 12437 12447
imp 12448 89
+ 2879 6984
= 12450 6987
imp 12451 89
all 12452
imp 12453 89
imp 12454 89
all 12455
imp 12456 89
+ 2890 6984
= 12458 6996
imp 12459 89
all 12460
imp 12461 89
imp 12462 89
all 12463
imp 12464 89
imp 12465 89
imp 12457 12466
imp 12467 89
imp 7006 12468
imp 12449 12469
imp 12428 12470
all 12471
all 12472
all 12473
all 12474
all 12475
all 12476
all 12477
all 12478
all 12479
spec 2914 1263 3375
spec 12480 570 12481
spec 12407 402 12482
spec 12327 117 12483
spec 12245 17 12484
spec 12160 398 12485
spec 12075 353 12486
spec 11990 5 12487
spec 11911 1 12488
spec 11810 230 12489
spec 11735 132 12490
= 1886 9772
imp 12492 89
all 12493
imp 12494 89
+ 9777 395
= 132 12496
imp 12497 89
all 12498
imp 12499 89
imp 12500 89
imp 12495 12501
imp 12502 89
imp 12503 6799
imp 12504 89
imp 12505 89
imp 10559 12506
imp 12507 89
imp 12508 89
imp 1261 12509
imp 12510 89
imp 12511 89
imp 1249 12512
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
imp 9881 7013
all 12527
all 12528
all 12529
all 12530
all 12531
= 7086 9890
imp 12533 89
all 12534
imp 12535 89
+ 9895 402
= 132 12537
imp 12538 89
all 12539
imp 12540 89
imp 12541 89
imp 12536 12542
imp 12543 89
imp 12544 6950
imp 12545 89
imp 12546 89
imp 12532 12547
imp 12548 89
imp 12549 89
imp 1261 12550
imp 12551 89
imp 12552 89
imp 1249 12553
imp 12554 89
imp 12555 89
all 12556
imp 12557 89
imp 12558 89
all 12559
imp 12560 89
imp 12561 89
all 12562
imp 12563 89
imp 12564 89
all 12565
imp 12566 89
= 1899 11023
imp 12568 89
all 12569
imp 12570 89
+ 11028 398
= 132 12572
imp 12573 89
all 12574
imp 12575 89
imp 12576 89
imp 12571 12577
imp 12578 89
imp 12579 11052
imp 12580 89
imp 12581 89
imp 11020 12582
imp 12583 89
imp 12584 89
imp 1261 12585
imp 12586 89
imp 12587 89
imp 1249 12588
imp 12589 89
imp 12590 89
all 12591
imp 12592 89
imp 12593 89
all 12594
imp 12595 89
imp 12596 89
all 12597
imp 12598 89
imp 12599 89
all 12600
imp 12601 89
= 11651 6253
imp 12603 89
all 12604
imp 12605 89
imp 12606 89
all 12607
imp 12608 89
imp 12609 89
imp 11647 12610
imp 12611 89
imp 12602 12612
imp 12567 12613
imp 9998 7237
all 12615
all 12616
all 12617
all 12618
all 12619
= 7809 10006
imp 12621 89
all 12622
imp 12623 89
+ 10011 570
= 132 12625
imp 12626 89
all 12627
imp 12628 89
imp 12629 89
imp 12624 12630
imp 12631 89
= 7086 7160
imp 12633 89
all 12634
imp 12635 89
+ 7165 402
= 17 12637
imp 12638 89
all 12639
imp 12640 89
imp 12641 89
imp 12636 12642
imp 12643 89
imp 12644 89
imp 12632 12645
imp 12646 89
imp 12647 89
imp 12620 12648
imp 12649 89
imp 12650 89
imp 1261 12651
imp 12652 89
imp 12653 89
imp 1249 12654
imp 12655 89
imp 12656 89
all 12657
imp 12658 89
imp 12659 89
all 12660
imp 12661 89
imp 12662 89
all 12663
imp 12664 89
imp 12665 89
all 12666
imp 12667 89
= 11739 1458
imp 12669 89
all 12670
imp 12671 89
imp 12672 89
all 12673
imp 12674 89
= 11750 1467
imp 12676 89
all 12677
imp 12678 89
imp 12679 89
all 12680
imp 12681 89
imp 12682 89
imp 12675 12683
imp 12684 89
imp 11237 12685
imp 12668 12686
all 12687
= 1262 4751
imp 12689 89
all 12690
imp 12691 89
imp 12692 7444
all 12693
all 12694
all 12695
all 12696
all 12697
* 7369 117
s 12699
= 7913 12700
imp 12701 89
all 12702
imp 12703 89
* 1 12700
+ 12705 667
= 132 12706
imp 12707 89
all 12708
imp 12709 89
imp 12710 89
imp 12704 12711
imp 12712 89
= 1899 7371
imp 12714 89
all 12715
imp 12716 89
+ 7376 398
= 17 12718
imp 12719 89
all 12720
imp 12721 89
imp 12722 89
imp 12717 12723
imp 12724 89
imp 12725 89
imp 12713 12726
imp 12727 89
imp 12728 89
imp 12698 12729
imp 12730 89
imp 12731 89
imp 1261 12732
imp 12733 89
imp 12734 89
imp 1249 12735
imp 12736 89
imp 12737 89
all 12738
imp 12739 89
imp 12740 89
all 12741
imp 12742 89
imp 12743 89
all 12744
imp 12745 89
imp 12746 89
all 12747
imp 12748 89
+ 6983 4751
= 1262 12750
imp 12751 89
all 12752
imp 12753 89
imp 12754 7444
all 12755
all 12756
all 12757
all 12758
all 12759
* 10873 117
s 12761
= 1382 12762
imp 12763 89
all 12764
imp 12765 89
* 1 12762
+ 12767 353
= 132 12768
imp 12769 89
all 12770
imp 12771 89
imp 12772 89
imp 12766 12773
imp 12774 89
* 10873 5
s 12776
= 1262 12777
imp 12778 89
all 12779
imp 12780 89
* 1 12777
+ 12782 230
= 17 12783
imp 12784 89
all 12785
imp 12786 89
imp 12787 89
imp 12781 12788
imp 12789 89
imp 12790 89
imp 12775 12791
imp 12792 89
imp 12793 89
imp 12760 12794
imp 12795 89
imp 12796 89
imp 1261 12797
imp 12798 89
imp 12799 89
imp 1249 12800
imp 12801 89
imp 12802 89
all 12803
imp 12804 89
imp 12805 89
all 12806
imp 12807 89
imp 12808 89
all 12809
imp 12810 89
imp 12811 89
all 12812
imp 12813 89
* 1343 132
* 348 12815
+ 11811 12816
+ 12817 3572
= 12818 3575
imp 12819 89
all 12820
imp 12821 89
imp 12822 89
all 12823
imp 12824 89
* 1442 132
+ 12826 11824
+ 12827 3572
= 12828 3584
imp 12829 89
all 12830
imp 12831 89
imp 12832 89
all 12833
imp 12834 89
imp 12835 89
imp 12825 12836
imp 12837 89
imp 12814 12838
imp 12749 12839
all 12840
all 12841
= 1262 4875
imp 12843 89
all 12844
imp 12845 89
imp 12846 8416
all 12847
all 12848
all 12849
all 12850
all 12851
s 2985
* 12853 117
s 12854
= 1886 12855
imp 12856 89
all 12857
imp 12858 89
* 1 12855
+ 12860 395
= 132 12861
imp 12862 89
all 12863
imp 12864 89
imp 12865 89
imp 12859 12866
imp 12867 89
* 12853 5
s 12869
= 1899 12870
imp 12871 89
all 12872
imp 12873 89
* 1 12870
+ 12875 398
= 17 12876
imp 12877 89
all 12878
imp 12879 89
imp 12880 89
imp 12874 12881
imp 12882 89
imp 12883 89
imp 12868 12884
imp 12885 89
imp 12886 89
imp 12852 12887
imp 12888 89
imp 12889 89
imp 1261 12890
imp 12891 89
imp 12892 89
imp 1249 12893
imp 12894 89
imp 12895 89
all 12896
imp 12897 89
imp 12898 89
all 12899
imp 12900 89
imp 12901 89
all 12902
imp 12903 89
imp 12904 89
all 12905
imp 12906 89
+ 7207 4875
= 1262 12908
imp 12909 89
all 12910
imp 12911 89
imp 12912 8416
all 12913
all 12914
all 12915
all 12916
all 12917
* 10942 117
s 12919
= 1382 12920
imp 12921 89
all 12922
imp 12923 89
* 1 12920
+ 12925 353
= 132 12926
imp 12927 89
all 12928
imp 12929 89
imp 12930 89
imp 12924 12931
imp 12932 89
* 10942 5
s 12934
= 1262 12935
imp 12936 89
all 12937
imp 12938 89
* 1 12935
+ 12940 230
= 17 12941
imp 12942 89
all 12943
imp 12944 89
imp 12945 89
imp 12939 12946
imp 12947 89
imp 12948 89
imp 12933 12949
imp 12950 89
imp 12951 89
imp 12918 12952
imp 12953 89
imp 12954 89
imp 1261 12955
imp 12956 89
imp 12957 89
imp 1249 12958
imp 12959 89
imp 12960 89
all 12961
imp 12962 89
imp 12963 89
all 12964
imp 12965 89
imp 12966 89
all 12967
imp 12968 89
imp 12969 89
all 12970
imp 12971 89
* 1454 230
* 348 12826
+ 12973 12974
+ 12975 3254
= 12976 3257
imp 12977 89
all 12978
imp 12979 89
imp 12980 89
all 12981
imp 12982 89
* 1454 132
* 1442 230
+ 12984 12985
+ 12986 3254
= 12987 3266
imp 12988 89
all 12989
imp 12990 89
imp 12991 89
all 12992
imp 12993 89
imp 12994 89
imp 12983 12995
imp 12996 89
imp 12972 12997
imp 12907 12998
all 12999
all 13000
all 13001
spec 13002 117 3375
spec 12842 17 13003
spec 12688 5 13004
spec 12614 1 13005
mp 12526 13006 3375
mp 10834 13007 3375
mp 11636 12491 13008
mp 11610 13009 3375
mp 10860 13010 3375
intro 13011
mp 10860 3375 3375
intro 13013
intro 13014
mp 10862 3375 13015
intro 13016
dne 13017
mp 10860 13012 13018
intro 13019
mp 10841 3375 3375
intro 13021
intro 13022
mp 10862 3375 13023
intro 13024
dne 13025
mp 10841 13020 13026
intro 13027
mp 10863 3375 3375
intro 13029
intro 13030
mp 10865 3375 13031
intro 13032
dne 13033
mp 10863 13028 13034
intro 13035
mp 10834 3375 3375
intro 13037
intro 13038
mp 10865 3375 13039
intro 13040
dne 13041
mp 10834 13036 13042
intro 13043
mp 10866 13044 3375
mp 11592 3375 13045
intro 13046
gen 13047
mp 10868 3375 13048
intro 13049
dne 13050
mp 11568 3375 13051
intro 13052
gen 13053
mp 10871 11545 13054
intro 13055
dne 13056
intro 13057
mp 10334 3375 3375
intro 13059
intro 13060
mp 10336 3375 13061
intro 13062
dne 13063
mp 10334 13058 13064
intro 13065
mp 10315 3375 3375
intro 13067
intro 13068
mp 10336 3375 13069
intro 13070
dne 13071
mp 10315 13066 13072
intro 13073
mp 10337 3375 3375
intro 13075
intro 13076
mp 10339 3375 13077
intro 13078
dne 13079
mp 10337 13074 13080
intro 13081
mp 10304 3375 3375
intro 13083
intro 13084
mp 10339 3375 13085
intro 13086
dne 13087
mp 10304 13082 13088
intro 13089
mp 10340 13090 3375
mp 10767 3375 13091
intro 13092
gen 13093
mp 10342 3375 13094
intro 13095
dne 13096
mp 10744 3375 13097
intro 13098
gen 13099
mp 10345 10721 13100
intro 13101
dne 13102
intro 13103
intro 13104
gen 13105
gen 13106
gen 13107
gen 13108
intro 13109
gen 13110
mp 9297 10278 13111
intro 13112
gen 13113
gen 13114
gen 13115
gen 13116
mp 3093 9181 13117
intro 13118
+ 1342 2805
= 2880 13120
imp 13121 89
all 13122
imp 13123 89
imp 13124 89
all 13125
imp 13126 89
* 348 2876
+ 11580 13128
+ 13129 1611
+ 11663 1613
= 13130 13131
imp 13132 89
all 13133
imp 13134 89
imp 13135 89
all 13136
imp 13137 89
+ 11663 1611
= 13139 1623
imp 13140 89
all 13141
imp 13142 89
imp 13143 89
all 13144
imp 13145 89
= 13130 1623
imp 13147 89
all 13148
imp 13149 89
imp 13150 89
all 13151
imp 13152 89
imp 13146 13153
imp 13138 13154
* 348 11580
+ 11719 13156
+ 13157 1344
= 13158 1347
imp 13159 89
all 13160
imp 13161 89
imp 13162 89
all 13163
imp 13164 89
+ 117 1344
= 13166 1358
imp 13167 89
all 13168
imp 13169 89
imp 13170 89
all 13171
imp 13172 89
= 13158 1358
imp 13174 89
all 13175
imp 13176 89
imp 13177 89
all 13178
imp 13179 89
imp 13173 13180
imp 13165 13181
all 13182
+ 132 5949
= 13184 5960
imp 13185 89
all 13186
imp 13187 89
imp 13188 89
all 13189
imp 13190 89
= 13184 6253
imp 13192 89
all 13193
imp 13194 89
imp 13195 89
all 13196
imp 13197 89
imp 6260 13198
imp 13191 13199
all 13200
all 13201
* 348 3067
+ 8670 13203
spec 822 570 3375
spec 13202 13204 13205
spec 13183 1554 13206
spec 13155 5 13207
* 347 2802
* 348 2816
+ 13209 13210
+ 13211 2803
= 13212 13120
imp 13213 89
all 13214
imp 13215 89
imp 13216 89
all 13217
imp 13218 89
+ 13211 2805
= 2880 13220
imp 13221 89
all 13222
imp 13223 89
imp 13224 89
all 13225
imp 13226 89
* 348 2799
+ 11720 13228
* 347 13229
* 667 570
+ 11569 13231
* 348 13232
+ 13230 13233
+ 13234 1613
= 13130 13235
imp 13236 89
all 13237
imp 13238 89
imp 13239 89
all 13240
imp 13241 89
+ 13234 1611
= 13243 1623
imp 13244 89
all 13245
imp 13246 89
imp 13247 89
all 13248
imp 13249 89
imp 13250 13153
imp 13242 13251
* 348 9412
+ 10755 13253
* 347 13254
* 395 398
+ 10722 13256
* 348 13257
+ 13255 13258
spec 13183 13259 13206
spec 13252 1554 13260
* 402 1830
* 2830 1842
+ 13262 13263
* 570 11838
* 12019 11848
+ 13265 13266
= 13267 1
* 353 395
* 353 402
* 398 395
* 398 402
+ 13272 13272
+ 13271 13273
+ 13271 13274
+ 13271 13275
+ 13270 13276
+ 13270 13277
+ 13270 13278
+ 13269 13279
+ 13269 13280
+ 13269 13281
+ 13269 13282
+ 13269 13283
+ 13269 13284
* 348 10755
+ 2800 13286
* 347 13287
* 402 395
+ 2889 13289
* 348 13290
+ 13288 13291
= 1 13292
= 13292 1
+ 13269 13273
+ 13269 13295
+ 13269 13296
+ 13269 13297
+ 13269 13298
+ 13269 13299
+ 13271 13271
+ 13271 13301
+ 13270 13302
+ 13270 13303
+ 13270 13304
+ 13300 13305
* 395 570
+ 13307 13307
+ 13272 13308
+ 13272 13309
+ 13272 13310
+ 13272 13311
+ 13272 13312
+ 13272 13313
* 398 570
* 395 402
+ 13316 13316
+ 13316 13317
+ 13315 13318
+ 13315 13319
+ 13315 13320
+ 13314 13321
= 13322 1
+ 13299 13305
+ 13269 13324
+ 13313 13321
+ 13272 13326
+ 13272 1
= 13327 13328
= 13326 1
+ 13298 13305
+ 13269 13331
+ 13312 13321
+ 13272 13333
= 13334 13328
= 13333 1
+ 13297 13305
+ 13269 13337
+ 13311 13321
+ 13272 13339
= 13340 13328
= 13339 1
+ 13296 13305
+ 13269 13343
+ 13310 13321
+ 13272 13345
= 13346 13328
= 13345 1
+ 13295 13305
+ 13269 13349
+ 13309 13321
+ 13272 13351
= 13352 13328
= 13351 1
+ 13273 13305
+ 13269 13355
+ 13308 13321
+ 13272 13357
= 13358 13328
= 13357 1
+ 13271 13272
+ 13271 13361
+ 13271 13362
+ 13270 13363
+ 13270 13364
+ 13270 13365
+ 13272 13366
+ 13316 13307
+ 13316 13368
+ 13316 13369
+ 13315 13370
+ 13315 13371
+ 13315 13372
+ 13307 13373
= 13374 1
+ 13272 13365
+ 13270 13376
+ 13307 13372
+ 13315 13378
+ 13315 1
= 13379 13380
= 13378 1
+ 13272 13364
+ 13270 13383
+ 13307 13371
+ 13315 13385
= 13386 13380
= 13385 1
+ 13272 13363
+ 13270 13389
+ 13307 13370
+ 13315 13391
= 13392 13380
= 13391 1
+ 13272 13362
+ 13271 13395
+ 13307 13369
+ 13316 13397
+ 13316 1
= 13398 13399
= 13397 1
+ 13272 13361
+ 13271 13402
+ 13307 13368
+ 13316 13404
= 13405 13399
+ 13307 13399
+ 13307 1
+ 13316 13408
= 13407 13409
* 402 667
+ 13411 8
+ 13411 1
+ 5 13413
= 13412 13414
all 13415
spec 34 13272 3375
spec 13416 13271 13417
spec 13410 13272 13418
refl 13403
law 13420
subst 13406 13402 13274 13419 13421
spec 13410 13361 13418
subst 13401 13403 13275 13422 13423
refl 13396
law 13425
subst 13400 13395 13275 13424 13426
spec 13410 13362 13418
subst 13394 13396 13276 13427 13428
refl 13390
law 13430
subst 13393 13389 13276 13429 13431
+ 13307 13380
+ 13315 13408
= 13433 13434
spec 13416 13270 13417
spec 13435 13363 13436
subst 13388 13390 13277 13432 13437
refl 13384
law 13439
subst 13387 13383 13277 13438 13440
spec 13435 13364 13436
subst 13382 13384 13278 13441 13442
refl 13377
law 13444
subst 13381 13376 13278 13443 13445
spec 13435 13365 13436
subst 13375 13377 13279 13446 13447
+ 13272 13305
+ 13272 13449
+ 13307 13321
+ 13307 13451
= 13452 13408
= 13451 1
+ 13272 13304
+ 13270 13455
+ 13307 13320
+ 13315 13457
= 13458 13380
= 13457 1
+ 13272 13303
+ 13270 13461
+ 13307 13319
+ 13315 13463
= 13464 13380
= 13463 1
+ 13272 13302
+ 13270 13467
+ 13307 13318
+ 13315 13469
= 13470 13380
= 13469 1
+ 13272 13301
+ 13271 13473
+ 13307 13317
+ 13316 13475
= 13476 13399
= 13475 1
+ 13272 13271
+ 13271 13479
+ 13307 13316
+ 13316 13481
= 13482 13399
+ 1 13307
= 13408 13484
spec 15 13272 3375
spec 13485 13271 13486
refl 13480
law 13488
subst 13483 13479 13361 13487 13489
spec 13410 13271 13418
subst 13478 13480 13362 13490 13491
refl 13474
law 13493
subst 13477 13473 13362 13492 13494
spec 13410 13301 13418
subst 13472 13474 13363 13495 13496
refl 13468
law 13498
subst 13471 13467 13363 13497 13499
spec 13435 13302 13436
subst 13466 13468 13364 13500 13501
refl 13462
law 13503
subst 13465 13461 13364 13502 13504
spec 13435 13303 13436
subst 13460 13462 13365 13505 13506
refl 13456
law 13508
subst 13459 13455 13365 13507 13509
spec 13435 13304 13436
subst 13454 13456 13366 13510 13511
refl 13450
law 13513
subst 13453 13449 13366 13512 13514
+ 13308 1
+ 13307 13408
= 13516 13517
+ 13411 5
+ 13519 1
= 13520 13412
all 13521
spec 23 13272 3375
spec 13522 13272 13523
spec 13518 13305 13524
subst 13360 13450 13367 13515 13525
subst 13360 13367 13279 13448 13526
refl 13356
law 13528
subst 13359 13355 13279 13527 13529
+ 13309 1
+ 13272 13516
= 13531 13532
+ 13307 5
+ 13534 1
+ 13307 8
= 13535 13536
all 13537
spec 23 13269 3375
spec 13538 13273 13539
spec 13533 13305 13540
subst 13354 13356 13280 13530 13541
refl 13350
law 13543
subst 13353 13349 13280 13542 13544
+ 13310 1
+ 13272 13531
= 13546 13547
spec 13538 13295 13539
spec 13548 13305 13549
subst 13348 13350 13281 13545 13550
refl 13344
law 13552
subst 13347 13343 13281 13551 13553
+ 13311 1
+ 13272 13546
= 13555 13556
spec 13538 13296 13539
spec 13557 13305 13558
subst 13342 13344 13282 13554 13559
refl 13338
law 13561
subst 13341 13337 13282 13560 13562
+ 13312 1
+ 13272 13555
= 13564 13565
spec 13538 13297 13539
spec 13566 13305 13567
subst 13336 13338 13283 13563 13568
refl 13332
law 13570
subst 13335 13331 13283 13569 13571
+ 13313 1
+ 13272 13564
= 13573 13574
spec 13538 13298 13539
spec 13575 13305 13576
subst 13330 13332 13284 13572 13577
refl 13325
law 13579
subst 13329 13324 13284 13578 13580
+ 13314 1
+ 13272 13573
= 13582 13583
spec 13538 13299 13539
spec 13584 13305 13585
subst 13323 13325 13285 13581 13586
+ 13300 13258
+ 13314 13291
= 13589 13582
= 13291 1
+ 13270 13271
* 3974 13592
+ 13315 13316
* 3974 13594
= 13595 1
+ 13270 13301
+ 13270 13597
+ 13592 13598
+ 13315 13317
+ 13315 13600
+ 13594 13601
= 13602 1
+ 13271 13598
+ 13270 13604
+ 13316 13601
+ 13315 13606
= 13607 13380
= 13606 1
+ 13271 13597
+ 13270 13610
+ 13316 13600
+ 13315 13612
= 13613 13380
+ 13316 13380
+ 13315 13399
= 13615 13616
* 402 570
+ 13618 8
+ 13618 1
+ 5 13620
= 13619 13621
all 13622
spec 34 13271 3375
spec 13623 13270 13624
spec 13617 13301 13625
refl 13611
law 13627
subst 13614 13610 13303 13626 13628
spec 13617 13597 13625
subst 13609 13611 13304 13629 13630
refl 13605
law 13632
subst 13608 13604 13304 13631 13633
+ 13594 1
= 13635 13616
* 395 667
+ 13637 5
+ 13638 1
+ 13637 8
= 13639 13640
all 13641
spec 23 13270 3375
spec 13642 13271 13643
spec 13636 13598 13644
subst 13603 13605 13305 13634 13645
* 51 13592
* 3973 13592
+ 13647 13648
* 51 13594
* 3973 13594
+ 13650 13651
= 13652 1
+ 13592 13648
+ 13594 13651
= 13655 13635
= 13651 1
+ 13592 13592
+ 13594 13594
= 13659 1
+ 13271 13592
+ 13270 13661
+ 13316 13594
+ 13315 13663
= 13664 13380
spec 13617 13271 13625
refl 13662
law 13667
subst 13665 13661 13597 13666 13668
spec 13636 13592 13644
subst 13660 13662 13598 13669 13670
+ 13647 13647
+ 13650 13650
= 13673 1
+ 13592 13647
+ 13594 13650
= 13676 13635
= 13650 1
* 51 13270
* 51 13271
+ 13679 13680
* 51 13315
* 51 13316
+ 13682 13683
= 13684 1
+ 13270 13680
+ 13315 13683
= 13687 13380
spec 56 13271 3375
refl 13686
law 13690
subst 13688 13680 13271 13689 13691
+ 1 13683
= 13684 13693
spec 56 13270 3375
refl 13681
law 13696
subst 13694 13679 13270 13695 13697
subst 13685 13686 13592 13692 13698
* 51 13380
+ 13682 55
= 13700 13701
spec 4096 13270 4097
spec 13702 13271 13703
subst 13678 13681 13592 13699 13704
refl 13675
law 13706
subst 13677 13647 13592 13705 13707
+ 1 13650
= 13673 13709
refl 13672
law 13711
subst 13710 13647 13592 13705 13712
subst 13674 13675 13658 13708 13713
spec 4112 13592 4118
subst 13657 13672 13658 13714 13715
subst 13657 13658 13598 13671 13716
refl 13654
law 13718
subst 13656 13648 13598 13717 13719
+ 1 13651
= 13652 13721
refl 13649
law 13723
subst 13722 13647 13592 13705 13724
subst 13653 13654 13599 13720 13725
* 3974 1
+ 55 4110
= 13727 13728
spec 4116 3973 4117
spec 13729 13592 13730
subst 13596 13649 13599 13726 13731
subst 13596 13599 13305 13646 13732
* 3974 13257
* 3974 13290
= 13735 13727
= 13290 1
+ 13270 13256
+ 13315 13289
= 13739 13380
* 1 402
= 411 13741
spec 66 395 3375
spec 13742 398 13743
refl 13738
law 13745
subst 13740 13256 13271 13744 13746
+ 1 13289
= 13290 13748
* 1 570
= 579 13750
spec 66 402 3375
spec 13751 353 13752
refl 13257
law 13754
subst 13749 10722 13270 13753 13755
subst 13737 13738 13592 13747 13756
refl 13734
law 13758
subst 13736 13257 13592 13757 13759
* 1 13290
= 13291 13761
refl 13258
law 13763
subst 13762 348 3974 4058 13764
subst 13591 13734 13593 13760 13765
subst 13591 13593 13305 13733 13766
refl 13588
law 13768
subst 13590 13258 13305 13767 13769
+ 1 13291
= 13292 13771
= 13288 1
+ 13269 13272
+ 13269 13774
+ 13269 13775
* 3973 13776
+ 13272 13307
+ 13272 13778
+ 13272 13779
* 3973 13780
= 13781 1
+ 13776 13776
+ 13780 13780
= 13784 1
+ 13775 13776
+ 13269 13786
+ 13779 13780
+ 13272 13788
= 13789 13328
= 13788 1
+ 13774 13776
+ 13269 13792
+ 13778 13780
+ 13272 13794
= 13795 13328
= 13794 1
+ 13272 13776
+ 13269 13798
+ 13307 13780
+ 13272 13800
= 13801 13328
= 13800 1
+ 13272 13775
+ 13269 13804
+ 13307 13779
+ 13272 13806
= 13807 13328
= 13806 1
+ 13272 13774
+ 13269 13810
+ 13307 13778
+ 13272 13812
= 13813 13328
+ 13307 13328
+ 13272 13408
= 13815 13816
spec 13416 13269 13417
spec 13817 13272 13818
refl 13811
law 13820
subst 13814 13810 13295 13819 13821
spec 13817 13774 13818
subst 13809 13811 13296 13822 13823
refl 13805
law 13825
subst 13808 13804 13296 13824 13826
spec 13817 13775 13818
subst 13803 13805 13297 13827 13828
refl 13799
law 13830
subst 13802 13798 13297 13829 13831
+ 13778 1
= 13833 13816
spec 13538 13272 13539
spec 13834 13776 13835
subst 13797 13799 13298 13832 13836
refl 13793
law 13838
subst 13796 13792 13298 13837 13839
+ 13779 1
+ 13272 13833
= 13841 13842
spec 13538 13774 13539
spec 13843 13776 13844
subst 13791 13793 13299 13840 13845
refl 13787
law 13847
subst 13790 13786 13299 13846 13848
+ 13780 1
+ 13272 13841
= 13850 13851
spec 13538 13775 13539
spec 13852 13776 13853
subst 13785 13787 13300 13849 13854
* 51 13776
+ 13856 13856
* 51 13780
+ 13858 13858
= 13859 1
+ 13776 13856
+ 13780 13858
= 13862 13850
= 13858 1
* 51 13269
* 51 13775
+ 13865 13866
* 51 13272
* 51 13779
+ 13868 13869
= 13870 1
+ 13269 13866
+ 13272 13869
= 13873 13328
= 13869 1
* 51 13774
+ 13865 13876
* 51 13778
+ 13868 13878
= 13879 1
+ 13269 13876
+ 13272 13878
= 13882 13328
= 13878 1
+ 13865 13868
* 51 13307
+ 13868 13886
= 13887 1
+ 13269 13868
+ 13272 13886
= 13890 13328
spec 56 13272 3375
refl 13889
law 13893
subst 13891 13868 13272 13892 13894
+ 1 13886
= 13887 13896
spec 56 13269 3375
refl 13885
law 13899
subst 13897 13865 13269 13898 13900
subst 13888 13889 13774 13895 13901
* 51 13328
+ 13868 55
= 13903 13904
spec 4096 13269 4097
spec 13905 13272 13906
subst 13884 13885 13774 13902 13907
refl 13881
law 13909
subst 13883 13876 13774 13908 13910
+ 1 13878
= 13879 13912
refl 13877
law 13914
subst 13913 13865 13269 13898 13915
subst 13880 13881 13775 13911 13916
spec 13905 13774 13906
subst 13875 13877 13775 13917 13918
refl 13872
law 13920
subst 13874 13866 13775 13919 13921
+ 1 13869
= 13870 13923
refl 13867
law 13925
subst 13924 13865 13269 13898 13926
subst 13871 13872 13776 13922 13927
spec 13905 13775 13906
subst 13864 13867 13776 13928 13929
refl 13861
law 13931
subst 13863 13856 13776 13930 13932
+ 1 13858
= 13859 13934
refl 13857
law 13936
subst 13935 13856 13776 13930 13937
subst 13860 13861 13783 13933 13938
spec 4112 13776 4118
subst 13782 13857 13783 13939 13940
subst 13782 13783 13300 13855 13941
* 3973 13254
* 3973 13287
= 13944 4110
= 13287 1
+ 13269 13269
+ 13269 13947
+ 13272 13948
+ 13272 13273
+ 13307 13950
= 13951 1
+ 13272 13947
+ 13269 13953
+ 13307 13273
+ 13272 13955
= 13956 13328
= 13955 1
+ 13272 13269
+ 13269 13959
+ 13307 13272
+ 13272 13961
= 13962 13328
spec 13485 13269 13486
refl 13960
law 13965
subst 13963 13959 13774 13964 13966
spec 13817 13269 13818
subst 13958 13960 13775 13967 13968
refl 13954
law 13970
subst 13957 13953 13775 13969 13971
spec 13817 13947 13818
subst 13952 13954 13776 13972 13973
+ 13272 13253
+ 13307 13286
= 13976 13408
= 13286 1
* 3974 13269
* 3974 13272
= 13980 1
* 3973 13269
+ 13865 13982
* 3973 13272
+ 13868 13984
= 13985 1
+ 13269 13982
+ 13272 13984
= 13988 13328
= 13984 1
+ 13865 13865
+ 13868 13868
= 13992 1
+ 13269 13865
+ 13272 13868
= 13995 13328
refl 13994
law 13997
subst 13996 13865 13269 13898 13998
+ 1 13868
= 13992 14000
refl 13991
law 14002
subst 14001 13865 13269 13898 14003
subst 13993 13994 13947 13999 14004
spec 4112 13269 4118
subst 13990 13991 13947 14005 14006
refl 13987
law 14008
subst 13989 13982 13947 14007 14009
+ 1 13984
= 13985 14011
refl 13983
law 14013
subst 14012 13865 13269 13898 14014
subst 13986 13987 13948 14010 14015
spec 13729 13269 13730
subst 13981 13983 13948 14016 14017
* 3974 9412
* 3974 10755
= 14020 13727
spec 13742 353 13743
refl 14019
law 14023
subst 14021 9412 13269 14022 14024
* 1 10755
= 13286 14026
refl 13253
law 14028
subst 14027 348 3974 4058 14029
subst 13978 14019 13979 14025 14030
subst 13978 13979 13948 14018 14031
refl 13975
law 14033
subst 13977 13253 13948 14032 14034
+ 1 13286
= 13287 14036
spec 13751 398 13752
refl 13254
law 14039
subst 14037 10755 13272 14038 14040
subst 13946 13975 13949 14035 14041
subst 13946 13949 13776 13974 14042
refl 13943
law 14044
subst 13945 13254 13776 14043 14045
* 1 13287
= 13288 14047
refl 13255
law 14049
subst 14048 347 3973 4053 14050
subst 13773 13943 13777 14046 14051
subst 13773 13777 13300 13942 14052
refl 13259
law 14054
subst 13772 13255 13300 14053 14055
subst 13294 13588 13306 13770 14056
subst 13294 13306 13285 13587 14057
subst 13293 13259 13285 14058 14055
+ 13270 13273
+ 13270 14060
+ 13270 14061
+ 13269 13302
+ 13269 14063
+ 13269 14064
+ 13269 14065
+ 13269 14066
+ 13269 14067
+ 14062 14068
+ 13315 13308
+ 13315 14070
+ 13315 14071
+ 13272 13318
+ 13272 14073
+ 13272 14074
+ 13272 14075
+ 13272 14076
+ 13272 14077
+ 14072 14078
= 14079 1
+ 13269 13278
+ 13269 14081
+ 13269 14082
+ 13269 14083
+ 13269 14084
+ 13269 14085
+ 13270 14086
+ 13316 13308
+ 13316 14088
+ 13316 14089
+ 13315 14090
+ 13315 14091
+ 13272 14092
+ 13272 14093
+ 13272 14094
+ 13272 14095
+ 13272 14096
+ 13272 14097
+ 13315 14098
= 14099 1
+ 13270 14085
+ 13269 14101
+ 13315 14097
+ 13272 14103
= 14104 13328
= 14103 1
+ 13270 14084
+ 13269 14107
+ 13315 14096
+ 13272 14109
= 14110 13328
= 14109 1
+ 13270 14083
+ 13269 14113
+ 13315 14095
+ 13272 14115
= 14116 13328
= 14115 1
+ 13270 14082
+ 13269 14119
+ 13315 14094
+ 13272 14121
= 14122 13328
= 14121 1
+ 13270 14081
+ 13269 14125
+ 13315 14093
+ 13272 14127
= 14128 13328
+ 13315 13328
+ 13272 13380
= 14130 14131
+ 13637 1
+ 5 14133
= 13640 14134
all 14135
spec 34 13270 3375
spec 14136 13269 14137
spec 14132 13278 14138
refl 14126
law 14140
subst 14129 14125 13280 14139 14141
spec 14132 14081 14138
subst 14124 14126 13281 14142 14143
refl 14120
law 14145
subst 14123 14119 13281 14144 14146
spec 14132 14082 14138
subst 14118 14120 13282 14147 14148
refl 14114
law 14150
subst 14117 14113 13282 14149 14151
spec 14132 14083 14138
subst 14112 14114 13283 14152 14153
refl 14108
law 14155
subst 14111 14107 13283 14154 14156
spec 14132 14084 14138
subst 14106 14108 13284 14157 14158
refl 14102
law 14160
subst 14105 14101 13284 14159 14161
spec 14132 14085 14138
subst 14100 14102 13285 14162 14163
+ 14061 14068
+ 13270 14165
+ 14071 14078
+ 13315 14167
= 14168 13380
= 14167 1
+ 13269 13277
+ 13269 14171
+ 13269 14172
+ 13269 14173
+ 13269 14174
+ 13269 14175
+ 13270 14176
+ 13272 14091
+ 13272 14178
+ 13272 14179
+ 13272 14180
+ 13272 14181
+ 13272 14182
+ 13315 14183
= 14184 1
+ 13270 14175
+ 13269 14186
+ 13315 14182
+ 13272 14188
= 14189 13328
= 14188 1
+ 13270 14174
+ 13269 14192
+ 13315 14181
+ 13272 14194
= 14195 13328
= 14194 1
+ 13270 14173
+ 13269 14198
+ 13315 14180
+ 13272 14200
= 14201 13328
= 14200 1
+ 13270 14172
+ 13269 14204
+ 13315 14179
+ 13272 14206
= 14207 13328
= 14206 1
+ 13270 14171
+ 13269 14210
+ 13315 14178
+ 13272 14212
= 14213 13328
spec 14132 13277 14138
refl 14211
law 14216
subst 14214 14210 14081 14215 14217
spec 14132 14171 14138
subst 14209 14211 14082 14218 14219
refl 14205
law 14221
subst 14208 14204 14082 14220 14222
spec 14132 14172 14138
subst 14203 14205 14083 14223 14224
refl 14199
law 14226
subst 14202 14198 14083 14225 14227
spec 14132 14173 14138
subst 14197 14199 14084 14228 14229
refl 14193
law 14231
subst 14196 14192 14084 14230 14232
spec 14132 14174 14138
subst 14191 14193 14085 14233 14234
refl 14187
law 14236
subst 14190 14186 14085 14235 14237
spec 14132 14175 14138
subst 14185 14187 14086 14238 14239
+ 14060 14068
+ 13270 14241
+ 14070 14078
+ 13315 14243
= 14244 13380
= 14243 1
+ 13269 13276
+ 13269 14247
+ 13269 14248
+ 13269 14249
+ 13269 14250
+ 13269 14251
+ 13270 14252
+ 13272 14090
+ 13272 14254
+ 13272 14255
+ 13272 14256
+ 13272 14257
+ 13272 14258
+ 13315 14259
= 14260 1
+ 13270 14251
+ 13269 14262
+ 13315 14258
+ 13272 14264
= 14265 13328
= 14264 1
+ 13270 14250
+ 13269 14268
+ 13315 14257
+ 13272 14270
= 14271 13328
= 14270 1
+ 13270 14249
+ 13269 14274
+ 13315 14256
+ 13272 14276
= 14277 13328
= 14276 1
+ 13270 14248
+ 13269 14280
+ 13315 14255
+ 13272 14282
= 14283 13328
= 14282 1
+ 13270 14247
+ 13269 14286
+ 13315 14254
+ 13272 14288
= 14289 13328
spec 14132 13276 14138
refl 14287
law 14292
subst 14290 14286 14171 14291 14293
spec 14132 14247 14138
subst 14285 14287 14172 14294 14295
refl 14281
law 14297
subst 14284 14280 14172 14296 14298
spec 14132 14248 14138
subst 14279 14281 14173 14299 14300
refl 14275
law 14302
subst 14278 14274 14173 14301 14303
spec 14132 14249 14138
subst 14273 14275 14174 14304 14305
refl 14269
law 14307
subst 14272 14268 14174 14306 14308
spec 14132 14250 14138
subst 14267 14269 14175 14309 14310
refl 14263
law 14312
subst 14266 14262 14175 14311 14313
spec 14132 14251 14138
subst 14261 14263 14176 14314 14315
+ 13273 14068
+ 13270 14317
+ 13308 14078
+ 13315 14319
= 14320 13380
= 14319 1
+ 13269 13363
+ 13269 14323
+ 13269 14324
+ 13269 14325
+ 13269 14326
+ 13269 14327
+ 13272 14328
+ 13272 13370
+ 13272 14330
+ 13272 14331
+ 13272 14332
+ 13272 14333
+ 13272 14334
+ 13307 14335
= 14336 1
+ 13272 14327
+ 13269 14338
+ 13307 14334
+ 13272 14340
= 14341 13328
= 14340 1
+ 13272 14326
+ 13269 14344
+ 13307 14333
+ 13272 14346
= 14347 13328
= 14346 1
+ 13272 14325
+ 13269 14350
+ 13307 14332
+ 13272 14352
= 14353 13328
= 14352 1
+ 13272 14324
+ 13269 14356
+ 13307 14331
+ 13272 14358
= 14359 13328
= 14358 1
+ 13272 14323
+ 13269 14362
+ 13307 14330
+ 13272 14364
= 14365 13328
= 14364 1
+ 13269 13389
+ 13272 13391
= 14369 13328
refl 14368
law 14371
subst 14370 13389 13276 13429 14372
spec 13817 13363 13818
subst 14367 14368 14247 14373 14374
refl 14363
law 14376
subst 14366 14362 14247 14375 14377
spec 13817 14323 13818
subst 14361 14363 14248 14378 14379
refl 14357
law 14381
subst 14360 14356 14248 14380 14382
spec 13817 14324 13818
subst 14355 14357 14249 14383 14384
refl 14351
law 14386
subst 14354 14350 14249 14385 14387
spec 13817 14325 13818
subst 14349 14351 14250 14388 14389
refl 14345
law 14391
subst 14348 14344 14250 14390 14392
spec 13817 14326 13818
subst 14343 14345 14251 14393 14394
refl 14339
law 14396
subst 14342 14338 14251 14395 14397
spec 13817 14327 13818
subst 14337 14339 14252 14398 14399
+ 13272 14068
+ 13272 14401
+ 13307 14078
+ 13307 14403
= 14404 13408
= 14403 1
+ 13272 14067
+ 13269 14407
+ 13307 14077
+ 13272 14409
= 14410 13328
= 14409 1
+ 13272 14066
+ 13269 14413
+ 13307 14076
+ 13272 14415
= 14416 13328
= 14415 1
+ 13272 14065
+ 13269 14419
+ 13307 14075
+ 13272 14421
= 14422 13328
= 14421 1
+ 13272 14064
+ 13269 14425
+ 13307 14074
+ 13272 14427
= 14428 13328
= 14427 1
+ 13272 14063
+ 13269 14431
+ 13307 14073
+ 13272 14433
= 14434 13328
= 14433 1
+ 13269 13467
+ 13272 13469
= 14438 13328
refl 14437
law 14440
subst 14439 13467 13363 13497 14441
spec 13817 13302 13818
subst 14436 14437 14323 14442 14443
refl 14432
law 14445
subst 14435 14431 14323 14444 14446
spec 13817 14063 13818
subst 14430 14432 14324 14447 14448
refl 14426
law 14450
subst 14429 14425 14324 14449 14451
spec 13817 14064 13818
subst 14424 14426 14325 14452 14453
refl 14420
law 14455
subst 14423 14419 14325 14454 14456
spec 13817 14065 13818
subst 14418 14420 14326 14457 14458
refl 14414
law 14460
subst 14417 14413 14326 14459 14461
spec 13817 14066 13818
subst 14412 14414 14327 14462 14463
refl 14408
law 14465
subst 14411 14407 14327 14464 14466
spec 13817 14067 13818
subst 14406 14408 14328 14467 14468
refl 14402
law 14470
subst 14405 14401 14328 14469 14471
spec 13518 14068 13524
subst 14322 14402 14329 14472 14473
subst 14322 14329 14252 14400 14474
refl 14318
law 14476
subst 14321 14317 14252 14475 14477
+ 14070 1
+ 13315 13516
= 14479 14480
spec 13642 13273 13643
spec 14481 14068 14482
subst 14246 14318 14253 14478 14483
subst 14246 14253 14176 14316 14484
refl 14242
law 14486
subst 14245 14241 14176 14485 14487
+ 14071 1
+ 13315 14479
= 14489 14490
spec 13642 14060 13643
spec 14491 14068 14492
subst 14170 14242 14177 14488 14493
subst 14170 14177 14086 14240 14494
refl 14166
law 14496
subst 14169 14165 14086 14495 14497
+ 14072 1
+ 13315 14489
= 14499 14500
spec 13642 14061 13643
spec 14501 14068 14502
subst 14080 14166 14087 14498 14503
subst 14080 14087 13285 14164 14504
+ 14062 13263
+ 14072 13266
= 14507 14499
= 13266 1
+ 395 7810
+ 353 398
+ 353 14511
* 14510 14512
+ 402 7914
+ 398 395
+ 398 14515
* 14514 14516
= 14517 1
+ 13269 13271
+ 13269 14519
+ 13269 13301
+ 13269 14521
+ 13269 14522
+ 13269 14523
+ 14520 14524
+ 13272 13316
+ 13272 14526
+ 13272 13317
+ 13272 14528
+ 13272 14529
+ 13272 14530
+ 14527 14531
= 14532 1
+ 14519 14524
+ 13269 14534
+ 14526 14531
+ 13272 14536
= 14537 13328
= 14536 1
+ 13271 14524
+ 13269 14540
+ 13316 14531
+ 13272 14542
= 14543 13328
= 14542 1
+ 13271 14523
+ 13269 14546
+ 13316 14530
+ 13272 14548
= 14549 13328
= 14548 1
+ 13271 14522
+ 13269 14552
+ 13316 14529
+ 13272 14554
= 14555 13328
= 14554 1
+ 13271 14521
+ 13269 14558
+ 13316 14528
+ 13272 14560
= 14561 13328
+ 13316 13328
+ 13272 13399
= 14563 14564
spec 13623 13269 13624
spec 14565 13301 14566
refl 14559
law 14568
subst 14562 14558 14063 14567 14569
spec 14565 14521 14566
subst 14557 14559 14064 14570 14571
refl 14553
law 14573
subst 14556 14552 14064 14572 14574
spec 14565 14522 14566
subst 14551 14553 14065 14575 14576
refl 14547
law 14578
subst 14550 14546 14065 14577 14579
spec 14565 14523 14566
subst 14545 14547 14066 14580 14581
refl 14541
law 14583
subst 14544 14540 14066 14582 14584
+ 14526 1
= 14586 14564
spec 13538 13271 13539
spec 14587 14524 14588
subst 14539 14541 14067 14585 14589
refl 14535
law 14591
subst 14538 14534 14067 14590 14592
+ 14527 1
+ 13272 14586
= 14594 14595
spec 13538 14519 13539
spec 14596 14524 14597
subst 14533 14535 14068 14593 14598
* 395 14512
* 7810 14512
+ 14600 14601
* 402 14516
* 7914 14516
+ 14603 14604
= 14605 1
+ 14520 14601
+ 14527 14604
= 14608 14594
= 14604 1
+ 14520 14520
+ 14527 14527
= 14612 1
+ 14519 14520
+ 13269 14614
+ 14526 14527
+ 13272 14616
= 14617 13328
= 14616 1
+ 13271 14520
+ 13269 14620
+ 13316 14527
+ 13272 14622
= 14623 13328
= 14622 1
+ 13271 14519
+ 13269 14626
+ 13316 14526
+ 13272 14628
= 14629 13328
spec 14565 13271 14566
refl 14627
law 14632
subst 14630 14626 14521 14631 14633
spec 14565 14519 14566
subst 14625 14627 14522 14634 14635
refl 14621
law 14637
subst 14624 14620 14522 14636 14638
spec 14587 14520 14588
subst 14619 14621 14523 14639 14640
refl 14615
law 14642
subst 14618 14614 14523 14641 14643
spec 14596 14520 14597
subst 14613 14615 14524 14644 14645
+ 14600 14600
+ 14603 14603
= 14648 1
+ 14520 14600
+ 14527 14603
= 14651 14594
= 14603 1
* 395 14511
+ 9412 14654
* 402 14515
+ 10755 14656
= 14657 1
+ 13269 14654
+ 13272 14656
= 14660 13328
= 14656 1
+ 9412 13256
+ 10755 13289
= 14664 1
+ 13269 13256
+ 13272 13289
= 14667 13328
refl 14666
law 14669
subst 14668 13256 13271 13744 14670
= 14664 13748
refl 14663
law 14673
subst 14672 9412 13269 14022 14674
subst 14665 14666 14519 14671 14675
* 402 6080
+ 10755 411
= 14677 14678
* 570 8
+ 3057 579
= 14680 14681
all 14682
spec 74 395 3375
spec 14683 353 14684
spec 14679 398 14685
subst 14662 14663 14519 14676 14686
refl 14659
law 14688
subst 14661 14654 14519 14687 14689
+ 1 14656
= 14657 14691
refl 14655
law 14693
subst 14692 9412 13269 14022 14694
subst 14658 14659 14520 14690 14695
spec 14679 14511 14685
subst 14653 14655 14520 14696 14697
refl 14650
law 14699
subst 14652 14600 14520 14698 14700
+ 1 14603
= 14648 14702
refl 14647
law 14704
subst 14703 14600 14520 14698 14705
subst 14649 14650 14611 14701 14706
* 7914 1
+ 411 411
= 14708 14709
+ 570 5
* 14711 1
+ 579 59
= 14712 14713
all 14714
spec 80 395 3375
spec 14715 395 14716
spec 14710 14512 14717
subst 14610 14647 14611 14707 14718
subst 14610 14611 14524 14646 14719
refl 14607
law 14721
subst 14609 14601 14524 14720 14722
+ 1 14604
= 14605 14724
refl 14602
law 14726
subst 14725 14600 14520 14698 14727
subst 14606 14607 14525 14723 14728
* 14514 1
+ 411 14708
= 14730 14731
spec 14715 7810 14716
spec 14732 14512 14733
subst 14518 14602 14525 14729 14734
subst 14518 14525 14068 14599 14735
* 14510 1842
* 14514 11848
= 14738 14730
= 11848 1
+ 398 6061
+ 398 398
+ 395 14742
= 14743 1
+ 398 353
+ 353 14745
+ 395 398
+ 398 14747
= 14748 6080
+ 1 395
= 6182 14750
spec 15 398 3375
spec 14751 353 14752
refl 14746
law 14754
subst 14749 14745 14511 14753 14755
+ 395 6080
+ 398 6182
= 14757 14758
+ 402 8
+ 402 1
+ 5 14761
= 14760 14762
all 14763
spec 34 398 3375
spec 14764 353 14765
spec 14759 353 14766
subst 14744 14746 14512 14756 14767
= 11848 6182
= 1828 1
* 3973 398
= 14771 1
* 51 398
+ 14773 14773
= 14774 1
+ 398 14773
= 14776 6080
spec 56 353 3375
refl 6028
law 14779
subst 14777 6024 353 14778 14780
+ 1 14773
= 14774 14782
refl 6025
law 14784
subst 14783 6024 353 14778 14785
subst 14775 6028 6061 14781 14786
spec 4112 353 4118
subst 14772 6025 6061 14787 14788
* 1 398
= 1828 14790
refl 1841
law 14792
subst 14791 347 3973 4053 14793
subst 14770 6020 6061 14789 14794
refl 1842
law 14796
subst 14769 1841 6061 14795 14797
subst 14740 14741 14512 14768 14798
refl 14737
law 14800
subst 14739 1842 14512 14799 14801
* 1 11848
= 13266 14803
= 12019 1
* 3974 395
* 3974 402
= 14807 1
* 51 395
* 3973 395
+ 14809 14810
* 51 402
* 3973 402
+ 14812 14813
= 14814 1
+ 395 14810
+ 402 14813
= 14817 14761
= 14813 1
+ 14809 14809
+ 14812 14812
= 14821 1
+ 395 14809
+ 402 14812
= 14824 14761
spec 56 395 3375
refl 14823
law 14827
subst 14825 14809 395 14826 14828
+ 1 14812
= 14821 14830
refl 14820
law 14832
subst 14831 14809 395 14826 14833
subst 14822 14823 7810 14829 14834
spec 4112 395 4118
subst 14819 14820 7810 14835 14836
refl 14816
law 14838
subst 14818 14810 7810 14837 14839
+ 1 14813
= 14814 14841
refl 14811
law 14843
subst 14842 14809 395 14826 14844
subst 14815 14816 14510 14840 14845
spec 13729 395 13730
subst 14808 14811 14510 14846 14847
= 12019 13741
refl 2830
law 14850
subst 14849 348 3974 4058 14851
subst 14805 14806 14510 14848 14852
refl 13263
law 14854
subst 14804 2830 14510 14853 14855
subst 14509 14737 14513 14802 14856
subst 14509 14513 14068 14736 14857
refl 14506
law 14859
subst 14508 13263 14068 14858 14860
+ 1 13266
= 13267 14862
= 13265 1
+ 353 14742
+ 353 14865
+ 353 14866
* 402 14867
+ 398 7810
+ 398 14869
+ 398 14870
* 570 14871
= 14872 1
* 402 14866
+ 10722 14874
* 570 14870
+ 2889 14876
= 14877 1
+ 13270 14874
+ 13315 14876
= 14880 13380
= 14876 1
* 402 14865
+ 10722 14883
* 570 14869
+ 2889 14885
= 14886 1
+ 13270 14883
+ 13315 14885
= 14889 13380
= 14885 1
* 402 14742
+ 10722 14892
* 570 7810
+ 2889 14894
= 14895 1
+ 13270 14892
+ 13315 14894
= 14898 13380
= 14894 1
+ 10755 10755
+ 2800 2800
= 14902 1
+ 13272 10755
+ 13307 2800
= 14905 13408
refl 14904
law 14907
subst 14906 10755 13272 14038 14908
+ 1 2800
= 14902 14910
refl 14901
law 14912
subst 14911 10755 13272 14038 14913
subst 14903 14904 13273 14909 14914
* 570 6182
+ 2800 579
= 14916 14917
* 667 8
+ 2060 676
= 14919 14920
all 14921
spec 74 402 3375
spec 14922 398 14923
spec 14918 398 14924
subst 14900 14901 13273 14915 14925
refl 14897
law 14927
subst 14899 14892 13273 14926 14928
+ 1 14894
= 14895 14930
refl 14893
law 14932
subst 14931 10722 13270 13753 14933
subst 14896 14897 14060 14929 14934
* 570 6080
+ 2889 579
= 14936 14937
spec 14922 353 14923
spec 14938 14742 14939
subst 14891 14893 14060 14935 14940
refl 14888
law 14942
subst 14890 14883 14060 14941 14943
+ 1 14885
= 14886 14945
refl 14884
law 14947
subst 14946 10722 13270 13753 14948
subst 14887 14888 14061 14944 14949
spec 14938 14865 14939
subst 14882 14884 14061 14950 14951
refl 14879
law 14953
subst 14881 14874 14061 14952 14954
+ 1 14876
= 14877 14956
refl 14875
law 14958
subst 14957 10722 13270 13753 14959
subst 14878 14879 14062 14955 14960
spec 14938 14866 14939
subst 14873 14875 14062 14961 14962
= 13265 579
= 11838 1
+ 353 6061
+ 14742 14966
+ 398 14742
+ 7810 14968
= 14969 1
+ 353 14512
+ 398 14971
+ 398 14516
+ 395 14973
= 14974 1
+ 398 14512
+ 353 14976
+ 395 14516
+ 398 14978
= 14979 6080
= 14978 1
+ 398 14511
+ 353 14982
+ 395 14515
+ 398 14984
= 14985 6080
spec 14759 398 14766
refl 14983
law 14988
subst 14986 14982 14865 14987 14989
spec 14759 14511 14766
subst 14981 14983 14866 14990 14991
refl 14977
law 14993
subst 14980 14976 14866 14992 14994
spec 14759 14512 14766
subst 14975 14977 14867 14995 14996
+ 398 14966
+ 398 14998
+ 395 14968
+ 395 15000
= 15001 6182
= 15000 1
+ 353 14741
+ 398 14743
= 15005 6080
refl 15004
law 15007
subst 15006 14741 14512 14768 15008
spec 14759 6061 14766
subst 15003 15004 14971 15009 15010
refl 14999
law 15012
subst 15002 14998 14971 15011 15013
+ 7810 1
+ 395 6182
= 15015 15016
+ 402 5
+ 15018 1
= 15019 14760
all 15020
spec 23 398 3375
spec 15021 398 15022
spec 15017 14966 15023
subst 14970 14999 14972 15014 15024
subst 14970 14972 14867 14997 15025
+ 14742 1829
+ 7810 11837
= 15028 15015
= 11837 1
* 3974 353
* 3974 398
= 15032 1
+ 6024 6020
+ 14773 14771
= 15035 1
+ 353 6020
+ 398 14771
= 15038 6080
refl 15037
law 15040
subst 15039 6020 6061 14789 15041
+ 1 14771
= 15035 15043
refl 15034
law 15045
subst 15044 6024 353 14778 15046
subst 15036 15037 14966 15042 15047
spec 13729 353 13730
subst 15033 15034 14966 15048 15049
= 11837 14790
refl 1829
law 15052
subst 15051 348 3974 4058 15053
subst 15030 15031 14966 15050 15054
refl 15027
law 15056
subst 15029 1829 14966 15055 15057
+ 1 11837
= 11838 15059
= 2841 1
= 14810 1
= 14820 1
= 14823 6182
spec 56 398 3375
refl 14776
law 15066
subst 15064 14773 398 15065 15067
+ 1 14809
= 14820 15069
refl 14774
law 15071
subst 15070 14773 398 15065 15072
subst 15063 14776 14742 15068 15073
spec 4112 398 4118
subst 15062 14774 14742 15074 15075
* 1 395
= 2841 15077
refl 1828
law 15079
subst 15078 347 3973 4053 15080
subst 15061 14771 14742 15076 15081
refl 1830
law 15083
subst 15060 1828 14742 15082 15084
subst 14965 15027 14967 15058 15085
subst 14965 14967 14867 15026 15086
refl 13262
law 15088
subst 14964 1830 14867 15087 15089
subst 14864 14868 14062 14963 15090
refl 13264
law 15092
subst 14863 13262 14062 15091 15093
subst 13268 14506 14069 14861 15094
subst 13268 14069 13285 14505 15095
subst 13268 13285 13259 14059 15096
+ 17 1611
* 1263 12020
* 348 667
* 15100 12030
+ 15099 15101
+ 15102 1613
= 15098 15103
imp 15104 89
all 15105
imp 15106 89
imp 15107 89
all 15108
imp 15109 89
* 2830 132
+ 8670 15111
* 12019 230
+ 2877 15113
= 15114 1
* 132 395
* 230 402
+ 15116 15117
+ 15116 15118
+ 15116 15119
* 348 8670
+ 2877 15121
= 1 15122
= 15122 1
+ 15116 15116
+ 15116 15125
+ 15117 15126
* 353 570
+ 15117 15117
+ 15117 15129
+ 15128 15130
= 15131 1
+ 15117 15125
+ 15116 15133
+ 15128 15129
+ 15117 15135
+ 15117 1
= 15136 15137
= 15135 1
+ 15117 15116
+ 15116 15140
+ 15128 15117
+ 15117 15142
= 15143 15137
+ 15128 1
+ 1 15128
= 15145 15146
spec 15 15117 3375
spec 15147 15116 15148
refl 15141
law 15150
subst 15144 15140 15118 15149 15151
+ 15128 15137
+ 15117 15145
= 15153 15154
* 398 667
+ 15156 8
+ 15156 1
+ 5 15158
= 15157 15159
all 15160
spec 34 15117 3375
spec 15161 15116 15162
spec 15155 15116 15163
subst 15139 15141 15119 15152 15164
refl 15134
law 15166
subst 15138 15133 15119 15165 15167
spec 15155 15125 15163
subst 15132 15134 15120 15168 15169
+ 15117 13203
+ 15128 15121
= 15172 15145
= 15121 1
* 3974 15116
* 3974 15117
= 15176 1
* 51 15116
* 3973 15116
+ 15178 15179
* 51 15117
* 3973 15117
+ 15181 15182
= 15183 1
+ 15116 15179
+ 15117 15182
= 15186 15137
= 15182 1
+ 15178 15178
+ 15181 15181
= 15190 1
+ 15116 15178
+ 15117 15181
= 15193 15137
spec 56 15116 3375
refl 15192
law 15196
subst 15194 15178 15116 15195 15197
+ 1 15181
= 15190 15199
refl 15189
law 15201
subst 15200 15178 15116 15195 15202
subst 15191 15192 15125 15198 15203
spec 4112 15116 4118
subst 15188 15189 15125 15204 15205
refl 15185
law 15207
subst 15187 15179 15125 15206 15208
+ 1 15182
= 15183 15210
refl 15180
law 15212
subst 15211 15178 15116 15195 15213
subst 15184 15185 15126 15209 15214
spec 13729 15116 13730
subst 15177 15180 15126 15215 15216
* 3974 3067
* 3974 8670
= 15219 13727
spec 13742 132 13743
refl 15218
law 15222
subst 15220 3067 15116 15221 15223
* 1 8670
= 15121 15225
refl 13203
law 15227
subst 15226 348 3974 4058 15228
subst 15174 15218 15175 15224 15229
subst 15174 15175 15126 15217 15230
refl 15171
law 15232
subst 15173 13203 15126 15231 15233
+ 1 15121
= 15122 15235
spec 13751 230 13752
refl 13204
law 15238
subst 15236 8670 15117 15237 15239
subst 15124 15171 15127 15234 15240
subst 15124 15127 15120 15170 15241
subst 15123 13204 15120 15242 15239
+ 15117 15111
+ 15128 15113
= 15245 15145
= 15113 1
* 14510 132
* 14514 230
= 15249 1
* 7810 132
+ 3067 15251
* 7914 230
+ 8670 15253
= 15254 1
+ 15116 15251
+ 15117 15253
= 15257 15137
= 15253 1
+ 3067 3067
+ 8670 8670
= 15261 1
+ 15116 3067
+ 15117 8670
= 15264 15137
refl 15263
law 15266
subst 15265 3067 15116 15221 15267
+ 1 8670
= 15261 15269
refl 15260
law 15271
subst 15270 3067 15116 15221 15272
subst 15262 15263 15125 15268 15273
spec 14710 132 14717
subst 15259 15260 15125 15274 15275
refl 15256
law 15277
subst 15258 15251 15125 15276 15278
+ 1 15253
= 15254 15280
refl 15252
law 15282
subst 15281 3067 15116 15221 15283
subst 15255 15256 15126 15279 15284
spec 14732 132 14733
subst 15250 15252 15126 15285 15286
* 1 230
= 15113 15288
refl 15111
law 15290
subst 15289 2830 14510 14853 15291
subst 15247 15248 15126 15287 15292
refl 15244
law 15294
subst 15246 15111 15126 15293 15295
+ 1 15113
= 15114 15297
refl 15112
law 15299
subst 15298 8670 15117 15237 15300
subst 15115 15244 15127 15296 15301
subst 15115 15127 15120 15170 15302
subst 15115 15120 13204 15243 15303
* 12104 353
+ 15305 2803
* 12104 2842
+ 15307 2805
= 15306 15308
imp 15309 89
all 15310
imp 15311 89
imp 15312 89
all 15313
imp 15314 89
+ 2876 2803
* 667 2831
+ 15317 2805
= 15316 15318
imp 15319 89
all 15320
imp 15321 89
imp 15322 89
all 15323
imp 15324 89
+ 11580 1611
+ 15099 1613
= 15326 15327
imp 15328 89
all 15329
imp 15330 89
imp 15331 89
all 15332
imp 15333 89
* 15100 398
+ 15335 1611
= 15336 1623
imp 15337 89
all 15338
imp 15339 89
imp 15340 89
all 15341
imp 15342 89
+ 11580 15335
+ 15344 1611
+ 15099 17
+ 15346 1613
= 15345 15347
imp 15348 89
all 15349
imp 15350 89
imp 15351 89
all 15352
imp 15353 89
imp 15343 15354
imp 15334 15355
+ 11719 1344
* 1329 12105
+ 15358 1346
= 15357 15359
imp 15360 89
all 15361
imp 15362 89
imp 15363 89
all 15364
imp 15365 89
+ 11719 117
+ 15367 1344
+ 15358 17
+ 15369 1346
= 15368 15370
imp 15371 89
all 15372
imp 15373 89
imp 15374 89
all 15375
imp 15376 89
imp 13173 15377
imp 15366 15378
all 15379
+ 11793 5949
= 15381 10691
imp 15382 89
all 15383
imp 15384 89
imp 15385 89
all 15386
imp 15387 89
+ 11793 117
+ 15389 5949
+ 138 5244
= 15390 15391
imp 15392 89
all 15393
imp 15394 89
imp 15395 89
all 15396
imp 15397 89
imp 6260 15398
imp 15388 15399
all 15400
all 15401
+ 230 1455
= 15403 6607
imp 15404 89
all 15405
imp 15406 89
imp 15407 89
all 15408
imp 15409 89
+ 887 1455
+ 138 1457
= 15411 15412
imp 15413 89
all 15414
imp 15415 89
imp 15416 89
all 15417
imp 15418 89
imp 6278 15419
imp 15410 15420
all 15421
all 15422
all 15423
spec 902 570 3375
spec 15424 8670 15425
spec 15402 13262 15426
spec 15380 15111 15427
spec 15356 13263 15428
+ 2831 2805
= 5898 15430
imp 15431 89
all 15432
imp 15433 89
imp 15434 89
all 15435
imp 15436 89
+ 667 2803
+ 667 2805
= 15438 15439
imp 15440 89
all 15441
imp 15442 89
imp 15443 89
all 15444
imp 15445 89
+ 1263 1611
+ 1263 1613
= 15447 15448
imp 15449 89
all 15450
imp 15451 89
imp 15452 89
all 15453
imp 15454 89
= 5907 1623
imp 15456 89
all 15457
imp 15458 89
imp 15459 89
all 15460
imp 15461 89
* 1263 17
+ 15463 1613
= 15326 15464
imp 15465 89
all 15466
imp 15467 89
imp 15468 89
all 15469
imp 15470 89
imp 15462 15471
imp 15455 15472
+ 1329 1344
+ 1329 1346
= 15474 15475
imp 15476 89
all 15477
imp 15478 89
imp 15479 89
all 15480
imp 15481 89
* 1329 117
+ 15483 1344
* 1329 17
+ 15485 1346
= 15484 15486
imp 15487 89
all 15488
imp 15489 89
imp 15490 89
all 15491
imp 15492 89
imp 13173 15493
imp 15482 15494
all 15495
+ 1343 5949
= 15497 10691
imp 15498 89
all 15499
imp 15500 89
imp 15501 89
all 15502
imp 15503 89
* 1343 117
+ 15505 5949
+ 151 5244
= 15506 15507
imp 15508 89
all 15509
imp 15510 89
imp 15511 89
all 15512
imp 15513 89
imp 6260 15514
imp 15504 15515
all 15516
all 15517
+ 1148 1455
= 15519 6617
imp 15520 89
all 15521
imp 15522 89
imp 15523 89
all 15524
imp 15525 89
imp 6278 15526
imp 15410 15527
all 15528
all 15529
all 15530
spec 1163 570 3375
spec 15531 402 15532
spec 15518 402 15533
spec 15496 230 15534
spec 15473 1830 15535
= 15098 1623
imp 15537 89
all 15538
imp 15539 89
imp 15540 89
all 15541
imp 15542 89
spec 1055 570 3375
spec 15543 402 15544
mp 15446 15536 15545
+ 12020 1611
= 15547 1623
imp 15548 89
all 15549
imp 15550 89
imp 15551 89
all 15552
imp 15553 89
+ 12020 1613
= 15098 15555
imp 15556 89
all 15557
imp 15558 89
imp 15559 89
all 15560
imp 15561 89
imp 15554 15562
= 6141 1347
imp 15564 89
all 15565
imp 15566 89
imp 15567 89
all 15568
imp 15569 89
imp 13173 15570
all 15571
spec 1176 570 3375
spec 15572 1830 15573
spec 15563 230 15574
mp 2840 3375 3375
intro 15576
intro 15577
mp 2853 3375 15578
intro 15579
dne 15580
mp 2840 15575 15581
mp 15437 15546 15582
mp 15325 15429 15583
+ 353 2803
+ 2842 2805
= 15585 15586
imp 15587 89
all 15588
imp 15589 89
imp 15590 89
all 15591
imp 15592 89
+ 12104 2803
+ 12104 2805
= 15594 15595
imp 15596 89
all 15597
imp 15598 89
imp 15599 89
all 15600
imp 15601 89
+ 15100 1611
+ 15100 1613
= 15603 15604
imp 15605 89
all 15606
imp 15607 89
imp 15608 89
all 15609
imp 15610 89
+ 398 1611
= 15612 1623
imp 15613 89
all 15614
imp 15615 89
imp 15616 89
all 15617
imp 15618 89
* 15100 17
+ 15620 1613
= 15336 15621
imp 15622 89
all 15623
imp 15624 89
imp 15625 89
all 15626
imp 15627 89
imp 15619 15628
imp 15611 15629
* 348 1263
+ 15631 1344
+ 15631 1346
= 15632 15633
imp 15634 89
all 15635
imp 15636 89
imp 15637 89
all 15638
imp 15639 89
* 15631 117
+ 15641 1344
* 15631 17
+ 15643 1346
= 15642 15644
imp 15645 89
all 15646
imp 15647 89
imp 15648 89
all 15649
imp 15650 89
imp 13173 15651
imp 15640 15652
all 15653
* 348 1329
+ 15655 5949
= 15656 10691
imp 15657 89
all 15658
imp 15659 89
imp 15660 89
all 15661
imp 15662 89
* 15655 117
+ 15664 5949
= 15665 15507
imp 15666 89
all 15667
imp 15668 89
imp 15669 89
all 15670
imp 15671 89
imp 6260 15672
imp 15663 15673
all 15674
all 15675
spec 15531 2830 15532
spec 15676 2830 15677
spec 15654 132 15678
spec 15630 1842 15679
spec 15543 2830 15544
mp 15602 15680 15681
+ 12030 1611
= 15683 1623
imp 15684 89
all 15685
imp 15686 89
imp 15687 89
all 15688
imp 15689 89
+ 12030 1613
= 15098 15691
imp 15692 89
all 15693
imp 15694 89
imp 15695 89
all 15696
imp 15697 89
imp 15690 15698
spec 15572 1842 15573
spec 15699 132 15700
mp 2851 3375 3375
intro 15702
intro 15703
mp 2853 3375 15704
intro 15705
dne 15706
mp 2851 15701 15707
mp 15593 15682 15708
mp 15315 15584 15709
subst 15110 15112 13204 15304 15710
subst 13153 13264 13259 15097 15711
mp 13227 13261 15712
+ 13210 2803
+ 1341 2805
= 15714 15715
imp 15716 89
all 15717
imp 15718 89
imp 15719 89
all 15720
imp 15721 89
+ 13209 2803
+ 1218 2805
= 15723 15724
imp 15725 89
all 15726
imp 15727 89
imp 15728 89
all 15729
imp 15730 89
+ 13230 1611
+ 1841 1613
= 15732 15733
imp 15734 89
all 15735
imp 15736 89
imp 15737 89
all 15738
imp 15739 89
+ 13233 1611
= 15741 1623
imp 15742 89
all 15743
imp 15744 89
imp 15745 89
all 15746
imp 15747 89
+ 1841 17
+ 15749 1613
= 13243 15750
imp 15751 89
all 15752
imp 15753 89
imp 15754 89
all 15755
imp 15756 89
imp 15748 15757
imp 15740 15758
* 348 11720
+ 11794 15760
* 347 15761
+ 15762 1344
+ 1828 1346
= 15763 15764
imp 15765 89
all 15766
imp 15767 89
imp 15768 89
all 15769
imp 15770 89
+ 15762 117
+ 15772 1344
+ 1828 17
+ 15774 1346
= 15773 15775
imp 15776 89
all 15777
imp 15778 89
imp 15779 89
all 15780
imp 15781 89
imp 13173 15782
imp 15771 15783
all 15784
* 348 11794
+ 11894 15786
* 347 15787
+ 15788 5949
= 15789 10691
imp 15790 89
all 15791
imp 15792 89
imp 15793 89
all 15794
imp 15795 89
+ 15788 117
+ 15797 5949
= 15798 15391
imp 15799 89
all 15800
imp 15801 89
imp 15802 89
all 15803
imp 15804 89
imp 6260 15805
imp 15796 15806
all 15807
all 15808
spec 15424 13255 15425
spec 15809 1215 15810
spec 15785 13258 15811
spec 15759 1553 15812
+ 347 2803
+ 347 2805
= 15814 15815
imp 15816 89
all 15817
imp 15818 89
imp 15819 89
all 15820
imp 15821 89
+ 347 1611
+ 347 1613
= 15823 15824
imp 15825 89
all 15826
imp 15827 89
imp 15828 89
all 15829
imp 15830 89
+ 13229 1611
= 15832 1623
imp 15833 89
all 15834
imp 15835 89
imp 15836 89
all 15837
imp 15838 89
+ 1565 1613
= 15732 15840
imp 15841 89
all 15842
imp 15843 89
imp 15844 89
all 15845
imp 15846 89
imp 15839 15847
imp 15831 15848
+ 347 1344
+ 347 1346
= 15850 15851
imp 15852 89
all 15853
imp 15854 89
imp 15855 89
all 15856
imp 15857 89
+ 1215 1344
+ 1565 1346
= 15859 15860
imp 15861 89
all 15862
imp 15863 89
imp 15864 89
all 15865
imp 15866 89
imp 13173 15867
imp 15858 15868
all 15869
+ 347 5949
= 15871 10691
imp 15872 89
all 15873
imp 15874 89
imp 15875 89
all 15876
imp 15877 89
+ 1215 5949
= 15879 15507
imp 15880 89
all 15881
imp 15882 89
imp 15883 89
all 15884
imp 15885 89
imp 6260 15886
imp 15878 15887
all 15888
all 15889
spec 15531 347 15532
spec 15890 347 15891
spec 15870 13254 15892
spec 15849 117 15893
spec 15543 347 15544
mp 15822 15894 15895
mp 2813 3375 3375
intro 15897
intro 15898
mp 2827 3375 15899
intro 15900
dne 15901
mp 2813 15896 15902
mp 15731 15813 15903
+ 348 2803
+ 348 2805
= 15905 15906
imp 15907 89
all 15908
imp 15909 89
imp 15910 89
all 15911
imp 15912 89
+ 348 1611
+ 348 1613
= 15914 15915
imp 15916 89
all 15917
imp 15918 89
imp 15919 89
all 15920
imp 15921 89
+ 13232 1611
= 15923 1623
imp 15924 89
all 15925
imp 15926 89
imp 15927 89
all 15928
imp 15929 89
+ 1553 1613
= 15741 15931
imp 15932 89
all 15933
imp 15934 89
imp 15935 89
all 15936
imp 15937 89
imp 15930 15938
imp 15922 15939
+ 348 1344
+ 348 1346
= 15941 15942
imp 15943 89
all 15944
imp 15945 89
imp 15946 89
all 15947
imp 15948 89
+ 11686 1344
+ 1553 1346
= 15950 15951
imp 15952 89
all 15953
imp 15954 89
imp 15955 89
all 15956
imp 15957 89
imp 13173 15958
imp 15949 15959
all 15960
+ 348 5949
= 15962 10691
imp 15963 89
all 15964
imp 15965 89
imp 15966 89
all 15967
imp 15968 89
+ 11686 5949
= 15970 15507
imp 15971 89
all 15972
imp 15973 89
imp 15974 89
all 15975
imp 15976 89
imp 6260 15977
imp 15969 15978
all 15979
all 15980
spec 15531 348 15532
spec 15981 348 15982
spec 15961 13257 15983
spec 15940 17 15984
spec 15543 348 15544
mp 15913 15985 15986
mp 2825 3375 3375
intro 15988
intro 15989
mp 2827 3375 15990
intro 15991
dne 15992
mp 2825 15987 15993
mp 15722 15904 15994
mp 13219 15713 15995
mp 13127 13208 15996
mp 2863 3375 3375
intro 15998
intro 15999
mp 2874 3375 16000
intro 16001
dne 16002
mp 2863 15997 16003
mp 2887 3375 16004
+ 1356 2805
= 2891 16006
imp 16007 89
all 16008
imp 16009 89
imp 16010 89
all 16011
imp 16012 89
* 1263 398
+ 16014 2814
+ 16015 1611
+ 11673 1613
= 16016 16017
imp 16018 89
all 16019
imp 16020 89
imp 16021 89
all 16022
imp 16023 89
+ 11673 1611
= 16025 1623
imp 16026 89
all 16027
imp 16028 89
imp 16029 89
all 16030
imp 16031 89
= 16016 1623
imp 16033 89
all 16034
imp 16035 89
imp 16036 89
all 16037
imp 16038 89
imp 16032 16039
imp 16024 16040
* 1329 395
+ 16042 11569
+ 16043 1344
= 16044 1347
imp 16045 89
all 16046
imp 16047 89
imp 16048 89
all 16049
imp 16050 89
= 16044 1358
imp 16052 89
all 16053
imp 16054 89
imp 16055 89
all 16056
imp 16057 89
imp 13173 16058
imp 16051 16059
all 16060
+ 8680 3053
spec 13202 16062 13205
spec 16061 1566 16063
spec 16041 1 16064
* 347 2816
+ 2802 16066
+ 16067 2803
= 16068 16006
imp 16069 89
all 16070
imp 16071 89
imp 16072 89
all 16073
imp 16074 89
+ 16067 2805
= 2891 16076
imp 16077 89
all 16078
imp 16079 89
imp 16080 89
all 16081
imp 16082 89
* 347 13232
+ 13229 16084
+ 16085 1613
= 16016 16086
imp 16087 89
all 16088
imp 16089 89
imp 16090 89
all 16091
imp 16092 89
+ 16085 1611
= 16094 1623
imp 16095 89
all 16096
imp 16097 89
imp 16098 89
all 16099
imp 16100 89
imp 16101 16039
imp 16093 16102
* 347 13257
+ 13254 16104
spec 16061 16105 16063
spec 16103 1566 16106
* 402 1842
* 395 1830
+ 16108 16109
* 570 11848
* 402 11838
+ 16111 16112
= 16113 1
+ 13270 13362
+ 13270 16115
+ 13269 16116
+ 13269 16117
+ 13269 16118
* 347 13290
+ 13287 16120
= 1 16121
= 16121 1
+ 13776 13598
+ 13780 13601
= 16125 1
+ 13775 13598
+ 13269 16127
+ 13779 13601
+ 13272 16129
= 16130 13328
= 16129 1
+ 13774 13598
+ 13269 16133
+ 13778 13601
+ 13272 16135
= 16136 13328
= 16135 1
+ 13272 13598
+ 13269 16139
+ 13307 13601
+ 13272 16141
= 16142 13328
= 16141 1
+ 13272 13597
+ 13270 16145
+ 13307 13600
+ 13315 16147
= 16148 13380
= 16147 1
+ 13270 13473
+ 13315 13475
= 16152 13380
refl 16151
law 16154
subst 16153 13473 13362 13492 16155
spec 13435 13301 13436
subst 16150 16151 16115 16156 16157
refl 16146
law 16159
subst 16149 16145 16115 16158 16160
spec 13435 13597 13436
subst 16144 16146 16116 16161 16162
refl 16140
law 16164
subst 16143 16139 16116 16163 16165
spec 13834 13598 13835
subst 16138 16140 16117 16166 16167
refl 16134
law 16169
subst 16137 16133 16117 16168 16170
spec 13843 13598 13844
subst 16132 16134 16118 16171 16172
refl 16128
law 16174
subst 16131 16127 16118 16173 16175
spec 13852 13598 13853
subst 16126 16128 16119 16176 16177
+ 13776 16104
+ 13780 16120
= 16180 13850
= 16120 1
* 3973 13257
* 3973 13290
= 16184 4110
refl 16183
law 16186
subst 16185 13257 13592 13757 16187
= 16120 13761
refl 16104
law 16190
subst 16189 347 3973 4053 16191
subst 16182 16183 13648 16188 16192
subst 16182 13648 13598 13717 16193
refl 16179
law 16195
subst 16181 16104 13598 16194 16196
+ 1 16120
= 16121 16198
refl 16105
law 16200
subst 16199 13254 13776 14043 16201
subst 16123 16179 16124 16197 16202
subst 16123 16124 16119 16178 16203
subst 16122 16105 16119 16204 16201
+ 13270 13272
+ 13270 16206
+ 16207 14523
+ 13315 13307
+ 13315 16209
+ 16210 14530
= 16211 1
+ 13269 16115
+ 13269 16213
+ 13269 16214
+ 13270 16215
+ 13315 13369
+ 13272 16217
+ 13272 16218
+ 13272 16219
+ 13315 16220
= 16221 1
+ 13270 16214
+ 13269 16223
+ 13315 16219
+ 13272 16225
= 16226 13328
= 16225 1
+ 13270 16213
+ 13269 16229
+ 13315 16218
+ 13272 16231
= 16232 13328
spec 14132 16115 14138
refl 16230
law 16235
subst 16233 16229 16117 16234 16236
spec 14132 16213 14138
subst 16228 16230 16118 16237 16238
refl 16224
law 16240
subst 16227 16223 16118 16239 16241
spec 14132 16214 14138
subst 16222 16224 16119 16242 16243
+ 16206 14523
+ 13270 16245
+ 16209 14530
+ 13315 16247
= 16248 13380
= 16247 1
+ 13269 13362
+ 13269 16251
+ 13269 16252
+ 13270 16253
+ 13272 13369
+ 13272 16255
+ 13272 16256
+ 13315 16257
= 16258 1
+ 13270 16252
+ 13269 16260
+ 13315 16256
+ 13272 16262
= 16263 13328
= 16262 1
+ 13270 16251
+ 13269 16266
+ 13315 16255
+ 13272 16268
= 16269 13328
spec 14132 13362 14138
refl 16267
law 16272
subst 16270 16266 16213 16271 16273
spec 14132 16251 14138
subst 16265 16267 16214 16274 16275
refl 16261
law 16277
subst 16264 16260 16214 16276 16278
spec 14132 16252 14138
subst 16259 16261 16215 16279 16280
+ 13272 14523
+ 13270 16282
+ 13307 14530
+ 13315 16284
= 16285 13380
= 16284 1
+ 13272 14522
+ 13269 16288
+ 13307 14529
+ 13272 16290
= 16291 13328
= 16290 1
+ 13272 14521
+ 13269 16294
+ 13307 14528
+ 13272 16296
= 16297 13328
= 16296 1
+ 13269 13473
+ 13272 13475
= 16301 13328
refl 16300
law 16303
subst 16302 13473 13362 13492 16304
spec 13817 13301 13818
subst 16299 16300 16251 16305 16306
refl 16295
law 16308
subst 16298 16294 16251 16307 16309
spec 13817 14521 13818
subst 16293 16295 16252 16310 16311
refl 16289
law 16313
subst 16292 16288 16252 16312 16314
spec 13817 14522 13818
subst 16287 16289 16253 16315 16316
refl 16283
law 16318
subst 16286 16282 16253 16317 16319
+ 16209 1
= 16321 13434
spec 13642 13272 13643
spec 16322 14523 16323
subst 16250 16283 16254 16320 16324
subst 16250 16254 16215 16281 16325
refl 16246
law 16327
subst 16249 16245 16215 16326 16328
+ 16210 1
+ 13315 16321
= 16330 16331
spec 13642 16206 13643
spec 16332 14523 16333
subst 16212 16246 16216 16329 16334
subst 16212 16216 16119 16244 16335
+ 16207 16109
+ 16210 16112
= 16338 16330
= 16112 1
* 395 14867
* 402 14871
= 16342 1
* 395 14866
+ 9412 16344
* 402 14870
+ 10755 16346
= 16347 1
+ 13269 16344
+ 13272 16346
= 16350 13328
= 16346 1
* 395 14865
+ 9412 16353
* 402 14869
+ 10755 16355
= 16356 1
+ 13269 16353
+ 13272 16355
= 16359 13328
= 16355 1
* 395 14742
+ 9412 16362
* 402 7810
+ 10755 16364
= 16365 1
+ 13269 16362
+ 13272 16364
= 16368 13328
= 16364 1
+ 13256 13256
+ 13289 13289
= 16372 1
+ 13271 13256
+ 13316 13289
= 16375 13399
refl 16374
law 16377
subst 16376 13256 13271 13744 16378
= 16372 13748
refl 16371
law 16381
subst 16380 13256 13271 13744 16382
subst 16373 16374 13301 16379 16383
* 402 6182
+ 13289 411
= 16385 16386
spec 14683 398 14684
spec 16387 398 16388
subst 16370 16371 13301 16384 16389
refl 16367
law 16391
subst 16369 16362 13301 16390 16392
+ 1 16364
= 16365 16394
refl 16363
law 16396
subst 16395 9412 13269 14022 16397
subst 16366 16367 14521 16393 16398
spec 14679 14742 14685
subst 16361 16363 14521 16399 16400
refl 16358
law 16402
subst 16360 16353 14521 16401 16403
+ 1 16355
= 16356 16405
refl 16354
law 16407
subst 16406 9412 13269 14022 16408
subst 16357 16358 14522 16404 16409
spec 14679 14865 14685
subst 16352 16354 14522 16410 16411
refl 16349
law 16413
subst 16351 16344 14522 16412 16414
+ 1 16346
= 16347 16416
refl 16345
law 16418
subst 16417 9412 13269 14022 16419
subst 16348 16349 14523 16415 16420
spec 14679 14866 14685
subst 16343 16345 14523 16421 16422
= 16112 411
refl 16109
law 16425
subst 16424 1830 14867 15087 16426
subst 16340 16341 14523 16423 16427
refl 16337
law 16429
subst 16339 16109 14523 16428 16430
+ 1 16112
= 16113 16432
= 16111 1
* 402 14512
* 570 14516
= 16436 1
* 402 14511
+ 10722 16438
* 570 14515
+ 2889 16440
= 16441 1
+ 13270 16438
+ 13315 16440
= 16444 13380
= 16440 1
+ 10722 10755
+ 2889 2800
= 16448 1
+ 13270 10755
+ 13315 2800
= 16451 13380
refl 16450
law 16453
subst 16452 10755 13272 14038 16454
= 16448 14910
refl 16447
law 16457
subst 16456 10722 13270 13753 16458
subst 16449 16450 16206 16455 16459
spec 14938 398 14939
subst 16446 16447 16206 16460 16461
refl 16443
law 16463
subst 16445 16438 16206 16462 16464
+ 1 16440
= 16441 16466
refl 16439
law 16468
subst 16467 10722 13270 13753 16469
subst 16442 16443 16207 16465 16470
spec 14938 14511 14939
subst 16437 16439 16207 16471 16472
= 16111 579
refl 16108
law 16475
subst 16474 1842 14512 14799 16476
subst 16434 16435 16207 16473 16477
refl 16110
law 16479
subst 16433 16108 16207 16478 16480
subst 16114 16337 16208 16431 16481
subst 16114 16208 16119 16336 16482
subst 16114 16119 16105 16205 16483
* 1263 12030
* 667 12020
+ 16485 16486
+ 16487 1613
= 15098 16488
imp 16489 89
all 16490
imp 16491 89
imp 16492 89
all 16493
imp 16494 89
refl 16062
law 16496
+ 2889 2803
* 570 2831
+ 16499 2805
= 16498 16500
imp 16501 89
all 16502
imp 16503 89
imp 16504 89
all 16505
imp 16506 89
+ 2888 2803
* 667 2842
+ 16509 2805
= 16508 16510
imp 16511 89
all 16512
imp 16513 89
imp 16514 89
all 16515
imp 16516 89
+ 16014 1611
+ 16485 1613
= 16518 16519
imp 16520 89
all 16521
imp 16522 89
imp 16523 89
all 16524
imp 16525 89
+ 2814 1611
= 16527 1623
imp 16528 89
all 16529
imp 16530 89
imp 16531 89
all 16532
imp 16533 89
+ 16485 17
+ 16535 1613
= 16016 16536
imp 16537 89
all 16538
imp 16539 89
imp 16540 89
all 16541
imp 16542 89
imp 16534 16543
imp 16526 16544
+ 16042 1344
* 1329 12115
+ 16547 1346
= 16546 16548
imp 16549 89
all 16550
imp 16551 89
imp 16552 89
all 16553
imp 16554 89
+ 16042 117
+ 16556 1344
+ 16547 17
+ 16558 1346
= 16557 16559
imp 16560 89
all 16561
imp 16562 89
imp 16563 89
all 16564
imp 16565 89
imp 13173 16566
imp 16555 16567
all 16568
* 1343 402
+ 16570 5949
= 16571 10691
imp 16572 89
all 16573
imp 16574 89
imp 16575 89
all 16576
imp 16577 89
+ 16570 117
+ 16579 5949
= 16580 15391
imp 16581 89
all 16582
imp 16583 89
imp 16584 89
all 16585
imp 16586 89
imp 6260 16587
imp 16578 16588
all 16589
all 16590
spec 15424 8680 15425
spec 16591 16108 16592
spec 16569 3053 16593
spec 16545 16109 16594
= 16518 15464
imp 16596 89
all 16597
imp 16598 89
imp 16599 89
all 16600
imp 16601 89
imp 15619 16602
imp 15455 16603
spec 15496 132 15534
spec 16604 1842 16605
mp 15446 16606 15545
mp 15593 16607 15708
mp 16517 16595 16608
+ 570 2803
+ 570 2805
= 16610 16611
imp 16612 89
all 16613
imp 16614 89
imp 16615 89
all 16616
imp 16617 89
+ 667 1611
+ 667 1613
= 16619 16620
imp 16621 89
all 16622
imp 16623 89
imp 16624 89
all 16625
imp 16626 89
* 667 17
+ 16628 1613
= 16527 16629
imp 16630 89
all 16631
imp 16632 89
imp 16633 89
all 16634
imp 16635 89
imp 15462 16636
imp 16627 16637
+ 1263 1344
+ 1263 1346
= 16639 16640
imp 16641 89
all 16642
imp 16643 89
imp 16644 89
all 16645
imp 16646 89
* 1263 117
+ 16648 1344
+ 15463 1346
= 16649 16650
imp 16651 89
all 16652
imp 16653 89
imp 16654 89
all 16655
imp 16656 89
imp 13173 16657
imp 16647 16658
all 16659
+ 1329 5949
= 16661 10691
imp 16662 89
all 16663
imp 16664 89
imp 16665 89
all 16666
imp 16667 89
+ 15483 5949
= 16669 15507
imp 16670 89
all 16671
imp 16672 89
imp 16673 89
all 16674
imp 16675 89
imp 6260 16676
imp 16668 16677
all 16678
all 16679
spec 15531 395 15532
spec 16680 395 16681
spec 16660 230 16682
spec 16638 1830 16683
spec 15543 395 15544
mp 16618 16684 16685
mp 15437 16686 15582
mp 16507 16609 16687
subst 16495 16062 16062 16497 16688
subst 16039 16110 16105 16484 16689
mp 16083 16107 16690
+ 16066 2803
+ 1355 2805
= 16692 16693
imp 16694 89
all 16695
imp 16696 89
imp 16697 89
all 16698
imp 16699 89
= 15832 7538
imp 16701 89
all 16702
imp 16703 89
imp 16704 89
all 16705
imp 16706 89
+ 16084 1611
= 16708 1623
imp 16709 89
all 16710
imp 16711 89
imp 16712 89
all 16713
imp 16714 89
+ 353 17
+ 16716 1613
= 16094 16717
imp 16718 89
all 16719
imp 16720 89
imp 16721 89
all 16722
imp 16723 89
imp 16715 16724
imp 16707 16725
+ 15761 1344
= 16727 10842
imp 16728 89
all 16729
imp 16730 89
imp 16731 89
all 16732
imp 16733 89
+ 15761 117
+ 16735 1344
+ 398 17
+ 16737 1346
= 16736 16738
imp 16739 89
all 16740
imp 16741 89
imp 16742 89
all 16743
imp 16744 89
imp 13173 16745
imp 16734 16746
all 16747
+ 15787 5949
= 16749 10691
imp 16750 89
all 16751
imp 16752 89
imp 16753 89
all 16754
imp 16755 89
+ 15787 117
+ 16757 5949
= 16758 15391
imp 16759 89
all 16760
imp 16761 89
imp 16762 89
all 16763
imp 16764 89
imp 6260 16765
imp 16756 16766
all 16767
all 16768
spec 15424 13254 15425
spec 16769 117 16770
spec 16748 16104 16771
spec 16726 1565 16772
mp 2813 16773 15902
= 16708 15840
imp 16775 89
all 16776
imp 16777 89
imp 16778 89
all 16779
imp 16780 89
imp 15930 16781
imp 15831 16782
spec 15870 13257 15892
spec 16783 17 16784
mp 15822 16785 15895
mp 2825 16786 15993
mp 16700 16774 16787
mp 16075 16691 16788
mp 16013 16065 16789
mp 2872 3375 3375
intro 16791
intro 16792
mp 2874 3375 16793
intro 16794
dne 16795
mp 2872 16790 16796
mp 2898 16005 16797
intro 16798
intro 16799
intro 16800
intro 16801
gen 16802
gen 16803
gen 16804
gen 16805
gen 16806
gen 16807
gen 16808
gen 16809
gen 16810
gen 16811
gen 16812
mp 2915 13119 16813
intro 16814
* 348 2782
+ 9061 16816
+ 16817 786
= 16818 788
imp 16819 89
all 16820
imp 16821 89
imp 16822 89
all 16823
imp 16824 89
* 5 51
* 348 4290
+ 16826 16827
* 5 0
* 348 16829
+ 2783 16830
= 16831 1
+ 5 0
add0 5
law 16834
+ 5 16827
+ 17 16830
= 16837 25
= 16830 1
* 3974 4290
* 3974 16829
= 16841 13727
mul0 1
law 16843
refl 16840
law 16845
subst 16842 4290 0 16844 16846
* 1 16829
= 16830 16848
refl 16827
law 16850
subst 16849 348 3974 4058 16851
subst 16839 16840 4287 16847 16852
subst 16839 4287 0 4289 16853
refl 16836
law 16855
subst 16838 16827 0 16854 16856
+ 1 16830
= 16831 16858
spec 53 5 3375
refl 16828
law 16861
subst 16859 16826 5 16860 16862
subst 16832 16836 16833 16857 16863
subst 16832 16833 5 16835 16864
+ 17 786
+ 16817 746
= 16866 16867
imp 16868 89
all 16869
imp 16870 89
imp 16871 89
all 16872
imp 16873 89
= 16866 788
imp 16875 89
all 16876
imp 16877 89
imp 16878 89
all 16879
imp 16880 89
spec 1055 17 3375
spec 16881 16828 16882
subst 16874 16828 16828 16862 16883
subst 16825 16828 5 16865 16884
mp 2781 3375 16885
* 132 0
+ 16887 2770
+ 16888 786
= 16889 788
imp 16890 89
all 16891
imp 16892 89
imp 16893 89
all 16894
imp 16895 89
+ 16829 52
+ 2771 16826
= 16898 1
spec 3 1 3375
+ 0 52
+ 0 16826
= 16902 2
spec 53 1 3375
refl 16901
law 16905
subst 16903 52 1 16904 16906
+ 1 16826
= 16898 16908
mul0 5
law 16910
refl 16897
law 16912
subst 16909 16829 0 16911 16913
subst 16899 16901 2 16907 16914
subst 16899 2 1 16900 16915
+ 16888 746
= 16866 16917
imp 16918 89
all 16919
imp 16920 89
imp 16921 89
all 16922
imp 16923 89
spec 16881 16897 16882
subst 16924 16897 16897 16913 16925
subst 16896 16897 1 16916 16926
mp 2792 16886 16927
intro 16928
gen 16929
gen 16930
gen 16931
mp 2798 16815 16932
intro 16933
imp 1437 2764
all 16935
all 16936
imp 2767 16937
all 16938
+ 1100 776
+ 2740 771
= 16940 16941
imp 16942 89
all 16943
imp 16944 89
imp 16945 89
all 16946
imp 16947 89
imp 1694 16948
all 16949
all 16950
ind 2767
+ 1180 786
= 16953 2757
imp 16954 89
all 16955
imp 16956 89
imp 16957 89
all 16958
imp 16959 89
= 1 5
mp 196 3375 3375
intro 16962
intro 16963
mp 1696 3375 16964
intro 16965
dne 16966
refl 1
law 16968
subst 16961 1 0 16967 16969
+ 413 786
* 0 0
* 348 16972
+ 51 16973
+ 16974 746
= 16971 16975
imp 16976 89
all 16977
imp 16978 89
imp 16979 89
all 16980
imp 16981 89
mp 1695 3375 3375
intro 16983
intro 16984
mp 1696 3375 16985
intro 16986
dne 16987
subst 1020 5 51 16988 4267
+ 4075 786
= 16990 788
imp 16991 89
all 16992
imp 16993 89
imp 16994 89
all 16995
imp 16996 89
= 4075 1
= 1 16974
= 16974 1
= 16974 352
= 16973 1
* 3974 16972
= 17003 13727
mul0 0
law 17005
refl 17003
law 17007
subst 17004 16972 0 17006 17008
* 1 16972
= 16973 17010
refl 16973
law 17012
subst 17011 348 3974 4058 17013
subst 17002 17003 4287 17009 17014
subst 17002 4287 0 4289 17015
refl 16974
law 17017
subst 17001 16973 0 17016 17018
subst 17000 4040 51 4044 17019
subst 16999 16974 51 17020 17018
subst 16998 51 16974 17021 4080
+ 4075 746
= 16866 17023
imp 17024 89
all 17025
imp 17026 89
imp 17027 89
all 17028
imp 17029 89
refl 4075
law 17031
spec 16881 4075 16882
subst 17030 4075 4075 17032 17033
subst 16997 4075 16974 17022 17034
subst 16982 51 5 16989 17035
subst 16960 0 1 16970 17036
intro 17037
imp 1599 1375
all 17039
all 17040
all 17041
all 17042
all 17043
= 1899 1236
imp 17045 89
all 17046
imp 17047 89
+ 1241 398
= 132 17049
imp 17050 89
all 17051
imp 17052 89
imp 17053 89
imp 17048 17054
imp 17055 89
imp 17056 1671
imp 17057 89
imp 17058 89
imp 17044 17059
imp 17060 89
imp 17061 89
imp 1261 17062
imp 17063 89
imp 17064 89
imp 1249 17065
imp 17066 89
imp 17067 89
all 17068
imp 17069 89
imp 17070 89
all 17071
imp 17072 89
imp 17073 89
all 17074
imp 17075 89
imp 17076 89
all 17077
imp 17078 89
= 17 51
imp 17080 197
imp 17081 89
imp 17079 17082
imp 3895 89
imp 6668 17084
imp 17085 89
+ 1342 5949
= 17087 5960
imp 17088 89
all 17089
imp 17090 89
imp 17091 89
all 17092
imp 17093 89
+ 1356 5949
= 17095 6253
imp 17096 89
all 17097
imp 17098 89
imp 17099 89
all 17100
imp 17101 89
imp 17102 89
imp 17094 17103
imp 17104 89
imp 17105 89
imp 17086 17106
imp 17107 89
imp 1328 17108
imp 1313 17109
imp 1298 17110
imp 1283 17111
imp 1599 17112
all 17113
all 17114
all 17115
all 17116
all 17117
imp 17118 1674
imp 17119 89
imp 17120 89
imp 1261 17121
imp 17122 89
imp 17123 89
imp 1249 17124
imp 17125 89
imp 17126 89
all 17127
imp 17128 89
imp 17129 89
all 17130
imp 17131 89
imp 17132 89
all 17133
imp 17134 89
imp 17135 89
all 17136
imp 17137 89
imp 17138 1697
all 17139
spec 1700 17 3375
spec 17140 5 17141
spec 17083 1 17142
mp 1694 17143 3375
mp 1697 17038 17144
intro 17145
gen 17146
gen 17147
mp 16951 16952 17148
= 1262 6783
imp 17150 89
all 17151
imp 17152 89
imp 17153 17112
all 17154
all 17155
all 17156
all 17157
all 17158
* 3428 117
s 17160
= 1899 17161
imp 17162 89
all 17163
imp 17164 89
* 1 17161
+ 17166 398
= 132 17167
imp 17168 89
all 17169
imp 17170 89
imp 17171 89
imp 17165 17172
imp 17173 89
= 1262 3430
imp 17175 89
all 17176
imp 17177 89
+ 3435 230
= 17 17179
imp 17180 89
all 17181
imp 17182 89
imp 17183 89
imp 17178 17184
imp 17185 89
imp 17186 89
imp 17174 17187
imp 17188 89
imp 17189 89
imp 17159 17190
imp 17191 89
imp 17192 89
imp 1261 17193
imp 17194 89
imp 17195 89
imp 1249 17196
imp 17197 89
imp 17198 89
all 17199
imp 17200 89
imp 17201 89
all 17202
imp 17203 89
imp 17204 89
all 17205
imp 17206 89
imp 17207 89
all 17208
imp 17209 89
imp 6971 3601
all 17211
all 17212
all 17213
all 17214
all 17215
imp 17216 7050
imp 17217 89
imp 17218 89
imp 1261 17219
imp 17220 89
imp 17221 89
imp 1249 17222
imp 17223 89
imp 17224 89
all 17225
imp 17226 89
imp 17227 89
all 17228
imp 17229 89
imp 17230 89
all 17231
imp 17232 89
imp 17233 89
all 17234
imp 17235 89
= 1262 398
imp 17237 89
all 17238
imp 17239 89
imp 17240 1814
imp 17241 89
+ 1554 1831
+ 353 646
= 17243 17244
imp 17245 89
all 17246
imp 17247 89
imp 17248 89
all 17249
imp 17250 89
+ 1566 1831
= 17252 1844
imp 17253 89
all 17254
imp 17255 89
imp 17256 89
all 17257
imp 17258 89
imp 17259 89
imp 17251 17260
imp 17261 89
imp 17262 89
imp 17242 17263
imp 17264 89
imp 17265 89
imp 17236 17266
imp 17267 89
imp 17268 89
all 17269
imp 17270 89
imp 17271 89
all 17272
imp 17273 89
imp 17210 17274
= 229 395
imp 17276 89
all 17277
imp 17278 89
imp 645 89
imp 17279 17280
imp 17281 89
+ 1554 3341
+ 230 411
= 17283 17284
imp 17285 89
all 17286
imp 17287 89
imp 17288 89
all 17289
imp 17290 89
+ 1566 3341
= 17292 4268
imp 17293 89
all 17294
imp 17295 89
imp 17296 89
all 17297
imp 17298 89
imp 17299 89
imp 17291 17300
imp 17301 89
imp 17302 89
imp 17282 17303
imp 17304 89
imp 17305 89
imp 9602 17306
imp 17307 89
imp 17308 89
all 17309
imp 17310 89
imp 17311 89
all 17312
imp 17313 89
imp 2009 17314
all 17315
imp 1268 3601
all 17317
all 17318
all 17319
all 17320
all 17321
imp 17322 1417
imp 17323 89
imp 17324 89
imp 1261 17325
imp 17326 89
imp 17327 89
imp 1249 17328
imp 17329 89
imp 17330 89
all 17331
imp 17332 89
imp 17333 89
all 17334
imp 17335 89
imp 17336 89
all 17337
imp 17338 89
imp 17339 89
all 17340
imp 17341 89
imp 2964 1525
imp 17343 89
imp 17344 89
imp 1261 17345
imp 17346 89
imp 17347 89
imp 1249 17348
imp 17349 89
imp 17350 89
all 17351
imp 17352 89
imp 17353 89
all 17354
imp 17355 89
imp 17356 89
all 17357
imp 17358 89
imp 17359 89
all 17360
imp 17361 89
= 229 402
imp 17363 89
all 17364
imp 17365 89
imp 3501 89
imp 17366 17367
imp 17368 89
+ 1554 3057
+ 230 579
= 17370 17371
imp 17372 89
all 17373
imp 17374 89
imp 17375 89
all 17376
imp 17377 89
+ 1566 3057
= 17379 9417
imp 17380 89
all 17381
imp 17382 89
imp 17383 89
all 17384
imp 17385 89
imp 17386 89
imp 17378 17387
imp 17388 89
imp 17389 89
imp 17369 17390
imp 17391 89
imp 17392 89
imp 17362 17393
imp 17394 89
imp 17395 89
all 17396
imp 17397 89
imp 17398 89
all 17399
imp 17400 89
imp 17342 17401
all 17402
all 17403
spec 1594 117 3375
spec 17404 17 17405
spec 17316 5 17406
spec 17275 1 17407
mp 1437 17408 3375
+ 1180 868
+ 7560 363
= 17410 17411
imp 17412 89
all 17413
imp 17414 89
imp 17415 89
all 17416
imp 17417 89
+ 1178 1555
+ 1182 548
= 17419 17420
imp 17421 89
all 17422
imp 17423 89
imp 17424 89
all 17425
imp 17426 89
+ 1100 1555
+ 2740 548
= 17428 17429
imp 17430 89
all 17431
imp 17432 89
imp 17433 89
all 17434
imp 17435 89
+ 1180 1831
+ 7560 646
= 17437 17438
imp 17439 89
all 17440
imp 17441 89
imp 17442 89
all 17443
imp 17444 89
+ 11687 1831
= 17446 17244
imp 17447 89
all 17448
imp 17449 89
imp 17450 89
all 17451
imp 17452 89
+ 11696 1831
= 17454 1863
imp 17455 89
all 17456
imp 17457 89
imp 17458 89
all 17459
imp 17460 89
imp 17461 89
imp 17453 17462
imp 17463 89
+ 6524 1831
+ 2740 646
= 17465 17466
imp 17467 89
all 17468
imp 17469 89
imp 17470 89
all 17471
imp 17472 89
imp 17464 17473
imp 17445 17474
+ 1178 3341
+ 1182 411
= 17476 17477
imp 17478 89
all 17479
imp 17480 89
imp 17481 89
all 17482
imp 17483 89
+ 1342 3341
= 17485 9386
imp 17486 89
all 17487
imp 17488 89
imp 17489 89
all 17490
imp 17491 89
+ 1356 3341
= 17493 3671
imp 17494 89
all 17495
imp 17496 89
imp 17497 89
all 17498
imp 17499 89
imp 17500 89
imp 17492 17501
imp 17502 89
+ 1100 3341
+ 2740 411
= 17504 17505
imp 17506 89
all 17507
imp 17508 89
imp 17509 89
all 17510
imp 17511 89
imp 17503 17512
imp 17484 17513
all 17514
+ 6524 3057
+ 1182 579
= 17516 17517
imp 17518 89
all 17519
imp 17520 89
imp 17521 89
all 17522
imp 17523 89
+ 11861 3057
= 17525 3059
imp 17526 89
all 17527
imp 17528 89
imp 17529 89
all 17530
imp 17531 89
+ 11870 3057
= 17533 3071
imp 17534 89
all 17535
imp 17536 89
imp 17537 89
all 17538
imp 17539 89
imp 17540 89
imp 17532 17541
imp 17542 89
+ 1100 3057
+ 2740 579
= 17544 17545
imp 17546 89
all 17547
imp 17548 89
imp 17549 89
all 17550
imp 17551 89
imp 17543 17552
imp 17524 17553
all 17554
all 17555
+ 1178 2060
+ 1182 676
= 17557 17558
imp 17559 89
all 17560
imp 17561 89
imp 17562 89
all 17563
imp 17564 89
+ 1100 2060
+ 2740 676
= 17566 17567
imp 17568 89
all 17569
imp 17570 89
imp 17571 89
all 17572
imp 17573 89
imp 2081 17574
imp 17565 17575
all 17576
all 17577
all 17578
spec 2754 230 3375
spec 17579 5 17580
spec 17556 1 17581
spec 17515 117 17582
spec 17475 17 17583
= 1899 7021
imp 17585 89
all 17586
imp 17587 89
+ 7026 398
= 132 17589
imp 17590 89
all 17591
imp 17592 89
imp 17593 89
imp 17588 17594
imp 17595 89
imp 17596 7047
imp 17597 89
imp 17598 89
imp 17216 17599
imp 17600 89
imp 17601 89
imp 1261 17602
imp 17603 89
imp 17604 89
imp 1249 17605
imp 17606 89
imp 17607 89
all 17608
imp 17609 89
imp 17610 89
all 17611
imp 17612 89
imp 17613 89
all 17614
imp 17615 89
imp 17616 89
all 17617
imp 17618 89
= 17437 17466
imp 17620 89
all 17621
imp 17622 89
imp 17623 89
all 17624
imp 17625 89
imp 17619 17626
imp 9602 17512
all 17628
spec 17629 5 3375
spec 17627 1 17630
mp 1545 17631 3375
mp 17436 17584 17632
mp 1578 17633 3375
intro 17634
mp 1578 3375 3375
intro 17636
intro 17637
mp 1580 3375 17638
intro 17639
dne 17640
mp 1578 17635 17641
intro 17642
mp 1552 3375 3375
intro 17644
intro 17645
mp 1580 3375 17646
intro 17647
dne 17648
mp 1552 17643 17649
intro 17650
mp 1581 3375 3375
intro 17652
intro 17653
mp 1583 3375 17654
intro 17655
dne 17656
mp 1581 17651 17657
intro 17658
mp 1545 3375 3375
intro 17660
intro 17661
mp 1583 3375 17662
intro 17663
dne 17664
mp 1545 17659 17665
intro 17666
mp 1584 17667 3375
mp 17427 3375 17668
intro 17669
gen 17670
mp 1586 3375 17671
intro 17672
dne 17673
mp 17418 3375 17674
intro 17675
gen 17676
mp 1589 17409 17677
intro 17678
dne 17679
intro 17680
gen 17681
gen 17682
intro 17683
gen 17684
mp 16939 17149 17685
gen 17686
mp 2769 16934 17687
intro 17688
* 1342 1342
+ 17690 868
= 17691 2741
imp 17692 89
all 17693
imp 17694 89
imp 17695 89
all 17696
imp 17697 89
+ 17690 363
= 2738 17699
imp 17700 89
all 17701
imp 17702 89
imp 17703 89
all 17704
imp 17705 89
+ 1180 1555
* 11663 11663
+ 17708 548
= 17707 17709
imp 17710 89
all 17711
imp 17712 89
imp 17713 89
all 17714
imp 17715 89
+ 17708 1555
= 17717 2031
imp 17718 89
all 17719
imp 17720 89
imp 17721 89
all 17722
imp 17723 89
= 17707 2031
imp 17725 89
all 17726
imp 17727 89
imp 17728 89
all 17729
imp 17730 89
imp 17724 17731
imp 17716 17732
* 348 734
+ 51 17734
+ 1178 1831
= 17736 1855
imp 17737 89
all 17738
imp 17739 89
imp 17740 89
all 17741
imp 17742 89
+ 117 1831
= 17744 1863
imp 17745 89
all 17746
imp 17747 89
imp 17748 89
all 17749
imp 17750 89
= 17736 1863
imp 17752 89
all 17753
imp 17754 89
imp 17755 89
all 17756
imp 17757 89
imp 17751 17758
imp 17743 17759
all 17760
* 1554 1554
= 3342 9386
imp 17763 89
all 17764
imp 17765 89
imp 17766 89
all 17767
imp 17768 89
= 3342 3671
imp 17770 89
all 17771
imp 17772 89
imp 17773 89
all 17774
imp 17775 89
imp 3784 17776
imp 17769 17777
all 17778
all 17779
spec 822 132 3375
spec 17780 397 17781
spec 17761 17762 17782
spec 17733 17735 17783
+ 1342 363
= 878 17785
imp 17786 89
all 17787
imp 17788 89
imp 17789 89
all 17790
imp 17791 89
+ 11663 548
= 3746 17793
imp 17794 89
all 17795
imp 17796 89
imp 17797 89
all 17798
imp 17799 89
= 3746 2031
imp 17801 89
all 17802
imp 17803 89
imp 17804 89
all 17805
imp 17806 89
* 11663 17
+ 17808 548
= 17707 17809
imp 17810 89
all 17811
imp 17812 89
imp 17813 89
all 17814
imp 17815 89
imp 17807 17816
imp 17800 17817
+ 1830 646
= 3763 17819
imp 17820 89
all 17821
imp 17822 89
imp 17823 89
all 17824
imp 17825 89
+ 1148 1831
* 1830 17
+ 17828 646
= 17827 17829
imp 17830 89
all 17831
imp 17832 89
imp 17833 89
all 17834
imp 17835 89
imp 17751 17836
imp 17826 17837
all 17838
+ 353 3341
= 17840 4268
imp 17841 89
all 17842
imp 17843 89
imp 17844 89
all 17845
imp 17846 89
+ 6592 3341
+ 151 411
= 17848 17849
imp 17850 89
all 17851
imp 17852 89
imp 17853 89
all 17854
imp 17855 89
imp 3784 17856
imp 17847 17857
all 17858
all 17859
= 5210 9417
imp 17861 89
all 17862
imp 17863 89
imp 17864 89
all 17865
imp 17866 89
+ 1148 3057
+ 151 579
= 17868 17869
imp 17870 89
all 17871
imp 17872 89
imp 17873 89
all 17874
imp 17875 89
imp 3704 17876
imp 17867 17877
all 17878
all 17879
all 17880
spec 1163 132 3375
spec 17881 5 17882
spec 17860 1554 17883
spec 17839 5 17884
spec 17818 1554 17885
+ 11663 1555
= 17887 2031
imp 17888 89
all 17889
imp 17890 89
imp 17891 89
all 17892
imp 17893 89
+ 17 1555
= 17895 17793
imp 17896 89
all 17897
imp 17898 89
imp 17899 89
all 17900
imp 17901 89
imp 17894 17902
= 3814 1855
imp 17904 89
all 17905
imp 17906 89
imp 17907 89
all 17908
imp 17909 89
imp 17751 17910
all 17911
spec 1176 132 3375
spec 17912 1554 17913
spec 17903 5 17914
mp 2300 3375 3375
intro 17916
intro 17917
mp 2310 3375 17918
intro 17919
dne 17920
mp 2300 17915 17921
mp 17792 17886 17922
mp 17792 17923 17922
mp 17706 17784 17924
* 1356 1356
* 348 17926
+ 51 17927
+ 17928 868
= 17929 2741
imp 17930 89
all 17931
imp 17932 89
imp 17933 89
all 17934
imp 17935 89
+ 17928 363
= 17691 17937
imp 17938 89
all 17939
imp 17940 89
imp 17941 89
all 17942
imp 17943 89
* 11673 11673
* 348 17945
+ 51 17946
+ 17947 548
= 17717 17948
imp 17949 89
all 17950
imp 17951 89
imp 17952 89
all 17953
imp 17954 89
+ 17947 1555
= 17956 2031
imp 17957 89
all 17958
imp 17959 89
imp 17960 89
all 17961
imp 17962 89
imp 17963 17724
imp 17955 17964
* 1830 1830
+ 17966 1831
= 17967 1855
imp 17968 89
all 17969
imp 17970 89
imp 17971 89
all 17972
imp 17973 89
= 17967 1863
imp 17975 89
all 17976
imp 17977 89
imp 17978 89
all 17979
imp 17980 89
imp 17751 17981
imp 17974 17982
all 17983
* 1566 1566
* 348 17985
+ 51 17986
spec 17780 17762 17781
spec 17984 17987 17988
spec 17965 17735 17989
+ 1181 17690
+ 17991 868
+ 1181 17928
+ 17993 363
= 17992 17994
imp 17995 89
all 17996
imp 17997 89
imp 17998 89
all 17999
imp 18000 89
+ 17 17708
+ 18002 1555
+ 17 17947
+ 18004 548
= 18003 18005
imp 18006 89
all 18007
imp 18008 89
imp 18009 89
all 18010
imp 18011 89
imp 18012 17955
+ 17 17966
+ 18014 1831
+ 854 646
= 18015 18016
imp 18017 89
all 18018
imp 18019 89
imp 18020 89
all 18021
imp 18022 89
imp 18023 17974
all 18024
+ 852 3341
+ 854 411
= 18026 18027
imp 18028 89
all 18029
imp 18030 89
imp 18031 89
all 18032
imp 18033 89
imp 18034 17769
all 18035
all 18036
spec 1759 132 3375
spec 18037 17762 18038
spec 18025 17987 18039
spec 18013 2739 18040
* 348 1178
+ 18042 17708
+ 18043 1555
= 18044 2031
imp 18045 89
all 18046
imp 18047 89
imp 18048 89
all 18049
imp 18050 89
+ 17986 2740
+ 2739 17987
* 11696 11696
* 348 18054
+ 18055 7560
= 18056 1
+ 1100 1100
+ 1100 18058
+ 1134 18059
+ 1134 18060
+ 1134 18061
+ 1134 18062
+ 1134 18063
+ 1134 18064
+ 1134 18065
+ 1134 18066
+ 1134 18067
+ 1134 18068
+ 1134 18069
+ 1134 18070
+ 413 18071
+ 413 18072
+ 413 18073
+ 413 18074
+ 413 18075
+ 413 18076
+ 413 18077
+ 413 18078
+ 413 18079
+ 413 18080
+ 413 18081
+ 413 18082
+ 413 18083
+ 413 18084
+ 413 18085
+ 51 18086
+ 51 18055
+ 7559 18088
= 1 18089
= 18089 1
+ 413 413
+ 413 18092
+ 51 18083
+ 18093 18094
+ 1180 1180
+ 1180 18096
+ 7579 18097
+ 7579 18098
+ 7579 18099
+ 7579 18100
+ 7579 18101
+ 7579 18102
+ 7579 18103
+ 7579 18104
+ 7579 18105
+ 7579 18106
+ 7579 18107
+ 7579 18108
+ 1100 18109
+ 1100 18110
+ 1100 18111
+ 1100 18112
+ 1100 18113
+ 1100 18114
+ 1100 18115
+ 1100 18116
+ 1100 18117
+ 1100 18118
+ 1100 18119
+ 1100 18120
+ 51 18121
+ 18059 18122
= 18123 1
+ 51 18085
+ 413 18125
+ 1100 352
+ 1100 1
+ 51 18128
= 18127 18129
+ 1180 8
+ 1180 1
+ 5 18132
= 18131 18133
all 18134
spec 34 413 3375
spec 18135 51 18136
spec 18130 18085 18137
+ 18092 18094
+ 413 18139
+ 18058 18122
+ 1100 18141
= 18142 18128
= 18141 1
+ 51 18084
+ 413 18145
spec 18130 18084 18137
+ 413 18094
+ 413 18148
+ 1100 18122
+ 1100 18150
= 18151 18128
spec 18130 18083 18137
refl 18149
law 18154
subst 18152 18148 18145 18153 18155
+ 18058 1
+ 1100 18128
= 18157 18158
+ 1180 5
+ 18160 1
= 18161 18131
all 18162
spec 23 413 3375
spec 18163 413 18164
spec 18159 18094 18165
subst 18144 18149 18146 18156 18166
subst 18144 18146 18125 18147 18167
refl 18140
law 18169
subst 18143 18139 18125 18168 18170
+ 18059 1
+ 1100 18157
= 18172 18173
spec 18163 18092 18164
spec 18174 18094 18175
subst 18124 18140 18126 18171 18176
subst 18124 18126 18087 18138 18177
+ 18093 17987
+ 18059 18088
= 18180 18172
= 18088 352
= 18055 1
+ 1134 1100
+ 1134 18184
+ 1134 18185
+ 1134 18186
+ 413 18187
+ 413 18188
+ 413 18189
+ 413 18190
* 3974 18191
+ 7579 1180
+ 7579 18193
+ 7579 18194
+ 7579 18195
+ 1100 18196
+ 1100 18197
+ 1100 18198
+ 1100 18199
* 3974 18200
= 18201 1
+ 1134 18058
+ 1134 18203
+ 1134 18204
+ 1134 18205
+ 1134 18206
+ 1134 18207
+ 1134 18208
+ 1134 18209
+ 413 18210
+ 413 18211
+ 413 18212
+ 413 18213
+ 413 18214
+ 413 18215
+ 413 18216
+ 413 18217
+ 18191 18218
+ 7579 18096
+ 7579 18220
+ 7579 18221
+ 7579 18222
+ 7579 18223
+ 7579 18224
+ 7579 18225
+ 7579 18226
+ 1100 18227
+ 1100 18228
+ 1100 18229
+ 1100 18230
+ 1100 18231
+ 1100 18232
+ 1100 18233
+ 1100 18234
+ 18200 18235
= 18236 1
+ 18190 18218
+ 413 18238
+ 18199 18235
+ 1100 18240
= 18241 18128
= 18240 1
+ 18189 18218
+ 413 18244
+ 18198 18235
+ 1100 18246
= 18247 18128
= 18246 1
+ 18188 18218
+ 413 18250
+ 18197 18235
+ 1100 18252
= 18253 18128
= 18252 1
+ 18187 18218
+ 413 18256
+ 18196 18235
+ 1100 18258
= 18259 18128
= 18258 1
+ 413 18070
+ 413 18262
+ 413 18263
+ 413 18264
+ 413 18265
+ 413 18266
+ 413 18267
+ 413 18268
+ 1134 18269
+ 1100 18108
+ 1100 18271
+ 1100 18272
+ 1100 18273
+ 1100 18274
+ 1100 18275
+ 1100 18276
+ 1100 18277
+ 7579 18278
= 18279 1
+ 1134 18268
+ 413 18281
+ 7579 18277
+ 1100 18283
= 18284 18128
= 18283 1
+ 1134 18267
+ 413 18287
+ 7579 18276
+ 1100 18289
= 18290 18128
= 18289 1
+ 1134 18266
+ 413 18293
+ 7579 18275
+ 1100 18295
= 18296 18128
= 18295 1
+ 1134 18265
+ 413 18299
+ 7579 18274
+ 1100 18301
= 18302 18128
= 18301 1
+ 1134 18264
+ 413 18305
+ 7579 18273
+ 1100 18307
= 18308 18128
= 18307 1
+ 1134 18263
+ 413 18311
+ 7579 18272
+ 1100 18313
= 18314 18128
= 18313 1
+ 1134 18262
+ 413 18317
+ 7579 18271
+ 1100 18319
= 18320 18128
+ 7579 18128
+ 7579 1
+ 1100 18323
= 18322 18324
+ 1202 8
+ 1202 1
+ 5 18327
= 18326 18328
all 18329
spec 34 1134 3375
spec 18330 413 18331
spec 18325 18070 18332
refl 18318
law 18334
subst 18321 18317 18072 18333 18335
spec 18325 18262 18332
subst 18316 18318 18073 18336 18337
refl 18312
law 18339
subst 18315 18311 18073 18338 18340
spec 18325 18263 18332
subst 18310 18312 18074 18341 18342
refl 18306
law 18344
subst 18309 18305 18074 18343 18345
spec 18325 18264 18332
subst 18304 18306 18075 18346 18347
refl 18300
law 18349
subst 18303 18299 18075 18348 18350
spec 18325 18265 18332
subst 18298 18300 18076 18351 18352
refl 18294
law 18354
subst 18297 18293 18076 18353 18355
spec 18325 18266 18332
subst 18292 18294 18077 18356 18357
refl 18288
law 18359
subst 18291 18287 18077 18358 18360
spec 18325 18267 18332
subst 18286 18288 18078 18361 18362
refl 18282
law 18364
subst 18285 18281 18078 18363 18365
spec 18325 18268 18332
subst 18280 18282 18079 18366 18367
+ 18186 18218
+ 1134 18369
+ 18195 18235
+ 7579 18371
= 18372 18323
= 18371 1
+ 413 18069
+ 413 18375
+ 413 18376
+ 413 18377
+ 413 18378
+ 413 18379
+ 413 18380
+ 413 18381
+ 1134 18382
+ 1100 18107
+ 1100 18384
+ 1100 18385
+ 1100 18386
+ 1100 18387
+ 1100 18388
+ 1100 18389
+ 1100 18390
+ 7579 18391
= 18392 1
+ 1134 18381
+ 413 18394
+ 7579 18390
+ 1100 18396
= 18397 18128
= 18396 1
+ 1134 18380
+ 413 18400
+ 7579 18389
+ 1100 18402
= 18403 18128
= 18402 1
+ 1134 18379
+ 413 18406
+ 7579 18388
+ 1100 18408
= 18409 18128
= 18408 1
+ 1134 18378
+ 413 18412
+ 7579 18387
+ 1100 18414
= 18415 18128
= 18414 1
+ 1134 18377
+ 413 18418
+ 7579 18386
+ 1100 18420
= 18421 18128
= 18420 1
+ 1134 18376
+ 413 18424
+ 7579 18385
+ 1100 18426
= 18427 18128
= 18426 1
+ 1134 18375
+ 413 18430
+ 7579 18384
+ 1100 18432
= 18433 18128
spec 18325 18069 18332
refl 18431
law 18436
subst 18434 18430 18262 18435 18437
spec 18325 18375 18332
subst 18429 18431 18263 18438 18439
refl 18425
law 18441
subst 18428 18424 18263 18440 18442
spec 18325 18376 18332
subst 18423 18425 18264 18443 18444
refl 18419
law 18446
subst 18422 18418 18264 18445 18447
spec 18325 18377 18332
subst 18417 18419 18265 18448 18449
refl 18413
law 18451
subst 18416 18412 18265 18450 18452
spec 18325 18378 18332
subst 18411 18413 18266 18453 18454
refl 18407
law 18456
subst 18410 18406 18266 18455 18457
spec 18325 18379 18332
subst 18405 18407 18267 18458 18459
refl 18401
law 18461
subst 18404 18400 18267 18460 18462
spec 18325 18380 18332
subst 18399 18401 18268 18463 18464
refl 18395
law 18466
subst 18398 18394 18268 18465 18467
spec 18325 18381 18332
subst 18393 18395 18269 18468 18469
+ 18185 18218
+ 1134 18471
+ 18194 18235
+ 7579 18473
= 18474 18323
= 18473 1
+ 413 18068
+ 413 18477
+ 413 18478
+ 413 18479
+ 413 18480
+ 413 18481
+ 413 18482
+ 413 18483
+ 1134 18484
+ 1100 18106
+ 1100 18486
+ 1100 18487
+ 1100 18488
+ 1100 18489
+ 1100 18490
+ 1100 18491
+ 1100 18492
+ 7579 18493
= 18494 1
+ 1134 18483
+ 413 18496
+ 7579 18492
+ 1100 18498
= 18499 18128
= 18498 1
+ 1134 18482
+ 413 18502
+ 7579 18491
+ 1100 18504
= 18505 18128
= 18504 1
+ 1134 18481
+ 413 18508
+ 7579 18490
+ 1100 18510
= 18511 18128
= 18510 1
+ 1134 18480
+ 413 18514
+ 7579 18489
+ 1100 18516
= 18517 18128
= 18516 1
+ 1134 18479
+ 413 18520
+ 7579 18488
+ 1100 18522
= 18523 18128
= 18522 1
+ 1134 18478
+ 413 18526
+ 7579 18487
+ 1100 18528
= 18529 18128
= 18528 1
+ 1134 18477
+ 413 18532
+ 7579 18486
+ 1100 18534
= 18535 18128
spec 18325 18068 18332
refl 18533
law 18538
subst 18536 18532 18375 18537 18539
spec 18325 18477 18332
subst 18531 18533 18376 18540 18541
refl 18527
law 18543
subst 18530 18526 18376 18542 18544
spec 18325 18478 18332
subst 18525 18527 18377 18545 18546
refl 18521
law 18548
subst 18524 18520 18377 18547 18549
spec 18325 18479 18332
subst 18519 18521 18378 18550 18551
refl 18515
law 18553
subst 18518 18514 18378 18552 18554
spec 18325 18480 18332
subst 18513 18515 18379 18555 18556
refl 18509
law 18558
subst 18512 18508 18379 18557 18559
spec 18325 18481 18332
subst 18507 18509 18380 18560 18561
refl 18503
law 18563
subst 18506 18502 18380 18562 18564
spec 18325 18482 18332
subst 18501 18503 18381 18565 18566
refl 18497
law 18568
subst 18500 18496 18381 18567 18569
spec 18325 18483 18332
subst 18495 18497 18382 18570 18571
+ 18184 18218
+ 1134 18573
+ 18193 18235
+ 7579 18575
= 18576 18323
= 18575 1
+ 413 18067
+ 413 18579
+ 413 18580
+ 413 18581
+ 413 18582
+ 413 18583
+ 413 18584
+ 413 18585
+ 1134 18586
+ 1100 18105
+ 1100 18588
+ 1100 18589
+ 1100 18590
+ 1100 18591
+ 1100 18592
+ 1100 18593
+ 1100 18594
+ 7579 18595
= 18596 1
+ 1134 18585
+ 413 18598
+ 7579 18594
+ 1100 18600
= 18601 18128
= 18600 1
+ 1134 18584
+ 413 18604
+ 7579 18593
+ 1100 18606
= 18607 18128
= 18606 1
+ 1134 18583
+ 413 18610
+ 7579 18592
+ 1100 18612
= 18613 18128
= 18612 1
+ 1134 18582
+ 413 18616
+ 7579 18591
+ 1100 18618
= 18619 18128
= 18618 1
+ 1134 18581
+ 413 18622
+ 7579 18590
+ 1100 18624
= 18625 18128
= 18624 1
+ 1134 18580
+ 413 18628
+ 7579 18589
+ 1100 18630
= 18631 18128
= 18630 1
+ 1134 18579
+ 413 18634
+ 7579 18588
+ 1100 18636
= 18637 18128
spec 18325 18067 18332
refl 18635
law 18640
subst 18638 18634 18477 18639 18641
spec 18325 18579 18332
subst 18633 18635 18478 18642 18643
refl 18629
law 18645
subst 18632 18628 18478 18644 18646
spec 18325 18580 18332
subst 18627 18629 18479 18647 18648
refl 18623
law 18650
subst 18626 18622 18479 18649 18651
spec 18325 18581 18332
subst 18621 18623 18480 18652 18653
refl 18617
law 18655
subst 18620 18616 18480 18654 18656
spec 18325 18582 18332
subst 18615 18617 18481 18657 18658
refl 18611
law 18660
subst 18614 18610 18481 18659 18661
spec 18325 18583 18332
subst 18609 18611 18482 18662 18663
refl 18605
law 18665
subst 18608 18604 18482 18664 18666
spec 18325 18584 18332
subst 18603 18605 18483 18667 18668
refl 18599
law 18670
subst 18602 18598 18483 18669 18671
spec 18325 18585 18332
subst 18597 18599 18484 18672 18673
+ 1100 18218
+ 1134 18675
+ 1180 18235
+ 7579 18677
= 18678 18323
= 18677 1
+ 1100 18217
+ 413 18681
+ 1180 18234
+ 1100 18683
= 18684 18128
= 18683 1
+ 1100 18216
+ 413 18687
+ 1180 18233
+ 1100 18689
= 18690 18128
= 18689 1
+ 1100 18215
+ 413 18693
+ 1180 18232
+ 1100 18695
= 18696 18128
= 18695 1
+ 1100 18214
+ 413 18699
+ 1180 18231
+ 1100 18701
= 18702 18128
= 18701 1
+ 1100 18213
+ 413 18705
+ 1180 18230
+ 1100 18707
= 18708 18128
= 18707 1
+ 1100 18212
+ 413 18711
+ 1180 18229
+ 1100 18713
= 18714 18128
= 18713 1
+ 1100 18211
+ 413 18717
+ 1180 18228
+ 1100 18719
= 18720 18128
= 18719 1
+ 1100 18210
+ 413 18723
+ 1180 18227
+ 1100 18725
= 18726 18128
= 18725 1
+ 1100 18209
+ 1134 18729
+ 1180 18226
+ 7579 18731
= 18732 18323
= 18731 1
+ 1100 18208
+ 1134 18735
+ 1180 18225
+ 7579 18737
= 18738 18323
= 18737 1
+ 1100 18207
+ 1134 18741
+ 1180 18224
+ 7579 18743
= 18744 18323
= 18743 1
+ 1100 18206
+ 1134 18747
+ 1180 18223
+ 7579 18749
= 18750 18323
= 18749 1
+ 1100 18205
+ 1134 18753
+ 1180 18222
+ 7579 18755
= 18756 18323
= 18755 1
+ 1100 18204
+ 1134 18759
+ 1180 18221
+ 7579 18761
= 18762 18323
= 18761 1
+ 1100 18203
+ 1134 18765
+ 1180 18220
+ 7579 18767
= 18768 18323
+ 1180 18323
+ 7579 18132
= 18770 18771
+ 1178 8
+ 1178 1
+ 5 18774
= 18773 18775
all 18776
spec 34 1100 3375
spec 18777 1134 18778
spec 18772 18058 18779
refl 18766
law 18781
subst 18769 18765 18060 18780 18782
spec 18772 18203 18779
subst 18764 18766 18061 18783 18784
refl 18760
law 18786
subst 18763 18759 18061 18785 18787
spec 18772 18204 18779
subst 18758 18760 18062 18788 18789
refl 18754
law 18791
subst 18757 18753 18062 18790 18792
spec 18772 18205 18779
subst 18752 18754 18063 18793 18794
refl 18748
law 18796
subst 18751 18747 18063 18795 18797
spec 18772 18206 18779
subst 18746 18748 18064 18798 18799
refl 18742
law 18801
subst 18745 18741 18064 18800 18802
spec 18772 18207 18779
subst 18740 18742 18065 18803 18804
refl 18736
law 18806
subst 18739 18735 18065 18805 18807
spec 18772 18208 18779
subst 18734 18736 18066 18808 18809
refl 18730
law 18811
subst 18733 18729 18066 18810 18812
spec 18772 18209 18779
subst 18728 18730 18067 18813 18814
refl 18724
law 18816
subst 18727 18723 18067 18815 18817
+ 1180 18128
+ 1100 18132
= 18819 18820
spec 18777 413 18778
spec 18821 18210 18822
subst 18722 18724 18579 18818 18823
refl 18718
law 18825
subst 18721 18717 18579 18824 18826
spec 18821 18211 18822
subst 18716 18718 18580 18827 18828
refl 18712
law 18830
subst 18715 18711 18580 18829 18831
spec 18821 18212 18822
subst 18710 18712 18581 18832 18833
refl 18706
law 18835
subst 18709 18705 18581 18834 18836
spec 18821 18213 18822
subst 18704 18706 18582 18837 18838
refl 18700
law 18840
subst 18703 18699 18582 18839 18841
spec 18821 18214 18822
subst 18698 18700 18583 18842 18843
refl 18694
law 18845
subst 18697 18693 18583 18844 18846
spec 18821 18215 18822
subst 18692 18694 18584 18847 18848
refl 18688
law 18850
subst 18691 18687 18584 18849 18851
spec 18821 18216 18822
subst 18686 18688 18585 18852 18853
refl 18682
law 18855
subst 18685 18681 18585 18854 18856
spec 18821 18217 18822
subst 18680 18682 18586 18857 18858
refl 18676
law 18860
subst 18679 18675 18586 18859 18861
+ 18193 1
= 18863 18771
+ 1202 5
+ 18865 1
= 18866 18326
all 18867
spec 23 1134 3375
spec 18868 1100 18869
spec 18864 18218 18870
subst 18578 18676 18587 18862 18871
subst 18578 18587 18484 18674 18872
refl 18574
law 18874
subst 18577 18573 18484 18873 18875
+ 18194 1
+ 7579 18863
= 18877 18878
spec 18868 18184 18869
spec 18879 18218 18880
subst 18476 18574 18485 18876 18881
subst 18476 18485 18382 18572 18882
refl 18472
law 18884
subst 18475 18471 18382 18883 18885
+ 18195 1
+ 7579 18877
= 18887 18888
spec 18868 18185 18869
spec 18889 18218 18890
subst 18374 18472 18383 18886 18891
subst 18374 18383 18269 18470 18892
refl 18370
law 18894
subst 18373 18369 18269 18893 18895
+ 18196 1
+ 7579 18887
= 18897 18898
spec 18868 18186 18869
spec 18899 18218 18900
subst 18261 18370 18270 18896 18901
subst 18261 18270 18079 18368 18902
refl 18257
law 18904
subst 18260 18256 18079 18903 18905
+ 18197 1
+ 1100 18897
= 18907 18908
spec 18163 18187 18164
spec 18909 18218 18910
subst 18255 18257 18080 18906 18911
refl 18251
law 18913
subst 18254 18250 18080 18912 18914
+ 18198 1
+ 1100 18907
= 18916 18917
spec 18163 18188 18164
spec 18918 18218 18919
subst 18249 18251 18081 18915 18920
refl 18245
law 18922
subst 18248 18244 18081 18921 18923
+ 18199 1
+ 1100 18916
= 18925 18926
spec 18163 18189 18164
spec 18927 18218 18928
subst 18243 18245 18082 18924 18929
refl 18239
law 18931
subst 18242 18238 18082 18930 18932
+ 18200 1
+ 1100 18925
= 18934 18935
spec 18163 18190 18164
spec 18936 18218 18937
subst 18237 18239 18083 18933 18938
* 51 18191
* 3973 18191
+ 18940 18941
* 51 18200
* 3973 18200
+ 18943 18944
= 18945 1
+ 18191 18941
+ 18200 18944
= 18948 18934
= 18944 1
+ 18191 18191
+ 18200 18200
= 18952 1
+ 18190 18191
+ 413 18954
+ 18199 18200
+ 1100 18956
= 18957 18128
= 18956 1
+ 18189 18191
+ 413 18960
+ 18198 18200
+ 1100 18962
= 18963 18128
= 18962 1
+ 18188 18191
+ 413 18966
+ 18197 18200
+ 1100 18968
= 18969 18128
= 18968 1
+ 18187 18191
+ 413 18972
+ 18196 18200
+ 1100 18974
= 18975 18128
= 18974 1
+ 413 18209
+ 413 18978
+ 413 18979
+ 413 18980
+ 1134 18981
+ 1100 18226
+ 1100 18983
+ 1100 18984
+ 1100 18985
+ 7579 18986
= 18987 1
+ 1134 18980
+ 413 18989
+ 7579 18985
+ 1100 18991
= 18992 18128
= 18991 1
+ 1134 18979
+ 413 18995
+ 7579 18984
+ 1100 18997
= 18998 18128
= 18997 1
+ 1134 18978
+ 413 19001
+ 7579 18983
+ 1100 19003
= 19004 18128
spec 18325 18209 18332
refl 19002
law 19007
subst 19005 19001 18211 19006 19008
spec 18325 18978 18332
subst 19000 19002 18212 19009 19010
refl 18996
law 19012
subst 18999 18995 18212 19011 19013
spec 18325 18979 18332
subst 18994 18996 18213 19014 19015
refl 18990
law 19017
subst 18993 18989 18213 19016 19018
spec 18325 18980 18332
subst 18988 18990 18214 19019 19020
+ 18186 18191
+ 1134 19022
+ 18195 18200
+ 7579 19024
= 19025 18323
= 19024 1
+ 413 18208
+ 413 19028
+ 413 19029
+ 413 19030
+ 1134 19031
+ 1100 18225
+ 1100 19033
+ 1100 19034
+ 1100 19035
+ 7579 19036
= 19037 1
+ 1134 19030
+ 413 19039
+ 7579 19035
+ 1100 19041
= 19042 18128
= 19041 1
+ 1134 19029
+ 413 19045
+ 7579 19034
+ 1100 19047
= 19048 18128
= 19047 1
+ 1134 19028
+ 413 19051
+ 7579 19033
+ 1100 19053
= 19054 18128
spec 18325 18208 18332
refl 19052
law 19057
subst 19055 19051 18978 19056 19058
spec 18325 19028 18332
subst 19050 19052 18979 19059 19060
refl 19046
law 19062
subst 19049 19045 18979 19061 19063
spec 18325 19029 18332
subst 19044 19046 18980 19064 19065
refl 19040
law 19067
subst 19043 19039 18980 19066 19068
spec 18325 19030 18332
subst 19038 19040 18981 19069 19070
+ 18185 18191
+ 1134 19072
+ 18194 18200
+ 7579 19074
= 19075 18323
= 19074 1
+ 413 18207
+ 413 19078
+ 413 19079
+ 413 19080
+ 1134 19081
+ 1100 18224
+ 1100 19083
+ 1100 19084
+ 1100 19085
+ 7579 19086
= 19087 1
+ 1134 19080
+ 413 19089
+ 7579 19085
+ 1100 19091
= 19092 18128
= 19091 1
+ 1134 19079
+ 413 19095
+ 7579 19084
+ 1100 19097
= 19098 18128
= 19097 1
+ 1134 19078
+ 413 19101
+ 7579 19083
+ 1100 19103
= 19104 18128
spec 18325 18207 18332
refl 19102
law 19107
subst 19105 19101 19028 19106 19108
spec 18325 19078 18332
subst 19100 19102 19029 19109 19110
refl 19096
law 19112
subst 19099 19095 19029 19111 19113
spec 18325 19079 18332
subst 19094 19096 19030 19114 19115
refl 19090
law 19117
subst 19093 19089 19030 19116 19118
spec 18325 19080 18332
subst 19088 19090 19031 19119 19120
+ 18184 18191
+ 1134 19122
+ 18193 18200
+ 7579 19124
= 19125 18323
= 19124 1
+ 413 18206
+ 413 19128
+ 413 19129
+ 413 19130
+ 1134 19131
+ 1100 18223
+ 1100 19133
+ 1100 19134
+ 1100 19135
+ 7579 19136
= 19137 1
+ 1134 19130
+ 413 19139
+ 7579 19135
+ 1100 19141
= 19142 18128
= 19141 1
+ 1134 19129
+ 413 19145
+ 7579 19134
+ 1100 19147
= 19148 18128
= 19147 1
+ 1134 19128
+ 413 19151
+ 7579 19133
+ 1100 19153
= 19154 18128
spec 18325 18206 18332
refl 19152
law 19157
subst 19155 19151 19078 19156 19158
spec 18325 19128 18332
subst 19150 19152 19079 19159 19160
refl 19146
law 19162
subst 19149 19145 19079 19161 19163
spec 18325 19129 18332
subst 19144 19146 19080 19164 19165
refl 19140
law 19167
subst 19143 19139 19080 19166 19168
spec 18325 19130 18332
subst 19138 19140 19081 19169 19170
+ 1100 18191
+ 1134 19172
+ 1180 18200
+ 7579 19174
= 19175 18323
= 19174 1
+ 1100 18190
+ 413 19178
+ 1180 18199
+ 1100 19180
= 19181 18128
= 19180 1
+ 1100 18189
+ 413 19184
+ 1180 18198
+ 1100 19186
= 19187 18128
= 19186 1
+ 1100 18188
+ 413 19190
+ 1180 18197
+ 1100 19192
= 19193 18128
= 19192 1
+ 1100 18187
+ 413 19196
+ 1180 18196
+ 1100 19198
= 19199 18128
= 19198 1
+ 1100 18186
+ 1134 19202
+ 1180 18195
+ 7579 19204
= 19205 18323
= 19204 1
+ 1100 18185
+ 1134 19208
+ 1180 18194
+ 7579 19210
= 19211 18323
= 19210 1
+ 1100 18184
+ 1134 19214
+ 1180 18193
+ 7579 19216
= 19217 18323
spec 18772 1100 18779
refl 19215
law 19220
subst 19218 19214 18203 19219 19221
spec 18772 18184 18779
subst 19213 19215 18204 19222 19223
refl 19209
law 19225
subst 19212 19208 18204 19224 19226
spec 18772 18185 18779
subst 19207 19209 18205 19227 19228
refl 19203
law 19230
subst 19206 19202 18205 19229 19231
spec 18772 18186 18779
subst 19201 19203 18206 19232 19233
refl 19197
law 19235
subst 19200 19196 18206 19234 19236
spec 18821 18187 18822
subst 19195 19197 19128 19237 19238
refl 19191
law 19240
subst 19194 19190 19128 19239 19241
spec 18821 18188 18822
subst 19189 19191 19129 19242 19243
refl 19185
law 19245
subst 19188 19184 19129 19244 19246
spec 18821 18189 18822
subst 19183 19185 19130 19247 19248
refl 19179
law 19250
subst 19182 19178 19130 19249 19251
spec 18821 18190 18822
subst 19177 19179 19131 19252 19253
refl 19173
law 19255
subst 19176 19172 19131 19254 19256
spec 18864 18191 18870
subst 19127 19173 19132 19257 19258
subst 19127 19132 19081 19171 19259
refl 19123
law 19261
subst 19126 19122 19081 19260 19262
spec 18879 18191 18880
subst 19077 19123 19082 19263 19264
subst 19077 19082 19031 19121 19265
refl 19073
law 19267
subst 19076 19072 19031 19266 19268
spec 18889 18191 18890
subst 19027 19073 19032 19269 19270
subst 19027 19032 18981 19071 19271
refl 19023
law 19273
subst 19026 19022 18981 19272 19274
spec 18899 18191 18900
subst 18977 19023 18982 19275 19276
subst 18977 18982 18214 19021 19277
refl 18973
law 19279
subst 18976 18972 18214 19278 19280
spec 18909 18191 18910
subst 18971 18973 18215 19281 19282
refl 18967
law 19284
subst 18970 18966 18215 19283 19285
spec 18918 18191 18919
subst 18965 18967 18216 19286 19287
refl 18961
law 19289
subst 18964 18960 18216 19288 19290
spec 18927 18191 18928
subst 18959 18961 18217 19291 19292
refl 18955
law 19294
subst 18958 18954 18217 19293 19295
spec 18936 18191 18937
subst 18953 18955 18218 19296 19297
+ 18940 18940
+ 18943 18943
= 19300 1
+ 18191 18940
+ 18200 18943
= 19303 18934
= 18943 1
* 51 413
* 51 18190
+ 19306 19307
* 51 1100
* 51 18199
+ 19309 19310
= 19311 1
+ 413 19307
+ 1100 19310
= 19314 18128
= 19310 1
* 51 18189
+ 19306 19317
* 51 18198
+ 19309 19319
= 19320 1
+ 413 19317
+ 1100 19319
= 19323 18128
= 19319 1
* 51 18188
+ 19306 19326
* 51 18197
+ 19309 19328
= 19329 1
+ 413 19326
+ 1100 19328
= 19332 18128
= 19328 1
* 51 18187
+ 19306 19335
* 51 18196
+ 19309 19337
= 19338 1
+ 413 19335
+ 1100 19337
= 19341 18128
= 19337 1
* 51 1134
* 51 18186
+ 19344 19345
* 51 7579
* 51 18195
+ 19347 19348
= 19349 1
+ 1134 19345
+ 7579 19348
= 19352 18323
= 19348 1
* 51 18185
+ 19344 19355
* 51 18194
+ 19347 19357
= 19358 1
+ 1134 19355
+ 7579 19357
= 19361 18323
= 19357 1
* 51 18184
+ 19344 19364
* 51 18193
+ 19347 19366
= 19367 1
+ 1134 19364
+ 7579 19366
= 19370 18323
= 19366 1
+ 19344 19309
* 51 1180
+ 19347 19374
= 19375 1
+ 1134 19309
+ 7579 19374
= 19378 18323
spec 56 1100 3375
refl 19377
law 19381
subst 19379 19309 1100 19380 19382
+ 1 19374
= 19375 19384
spec 56 1134 3375
refl 19373
law 19387
subst 19385 19344 1134 19386 19388
subst 19376 19377 18184 19383 19389
* 51 18323
+ 19347 55
= 19391 19392
spec 4096 1134 4097
spec 19393 1100 19394
subst 19372 19373 18184 19390 19395
refl 19369
law 19397
subst 19371 19364 18184 19396 19398
+ 1 19366
= 19367 19400
refl 19365
law 19402
subst 19401 19344 1134 19386 19403
subst 19368 19369 18185 19399 19404
spec 19393 18184 19394
subst 19363 19365 18185 19405 19406
refl 19360
law 19408
subst 19362 19355 18185 19407 19409
+ 1 19357
= 19358 19411
refl 19356
law 19413
subst 19412 19344 1134 19386 19414
subst 19359 19360 18186 19410 19415
spec 19393 18185 19394
subst 19354 19356 18186 19416 19417
refl 19351
law 19419
subst 19353 19345 18186 19418 19420
+ 1 19348
= 19349 19422
refl 19346
law 19424
subst 19423 19344 1134 19386 19425
subst 19350 19351 18187 19421 19426
spec 19393 18186 19394
subst 19343 19346 18187 19427 19428
refl 19340
law 19430
subst 19342 19335 18187 19429 19431
+ 1 19337
= 19338 19433
spec 56 413 3375
refl 19336
law 19436
subst 19434 19306 413 19435 19437
subst 19339 19340 18188 19432 19438
* 51 18128
+ 19309 55
= 19440 19441
spec 4096 413 4097
spec 19442 18187 19443
subst 19334 19336 18188 19439 19444
refl 19331
law 19446
subst 19333 19326 18188 19445 19447
+ 1 19328
= 19329 19449
refl 19327
law 19451
subst 19450 19306 413 19435 19452
subst 19330 19331 18189 19448 19453
spec 19442 18188 19443
subst 19325 19327 18189 19454 19455
refl 19322
law 19457
subst 19324 19317 18189 19456 19458
+ 1 19319
= 19320 19460
refl 19318
law 19462
subst 19461 19306 413 19435 19463
subst 19321 19322 18190 19459 19464
spec 19442 18189 19443
subst 19316 19318 18190 19465 19466
refl 19313
law 19468
subst 19315 19307 18190 19467 19469
+ 1 19310
= 19311 19471
refl 19308
law 19473
subst 19472 19306 413 19435 19474
subst 19312 19313 18191 19470 19475
spec 19442 18190 19443
subst 19305 19308 18191 19476 19477
refl 19302
law 19479
subst 19304 18940 18191 19478 19480
+ 1 18943
= 19300 19482
refl 19299
law 19484
subst 19483 18940 18191 19478 19485
subst 19301 19302 18951 19481 19486
spec 4112 18191 4118
subst 18950 19299 18951 19487 19488
subst 18950 18951 18218 19298 19489
refl 18947
law 19491
subst 18949 18941 18218 19490 19492
+ 1 18944
= 18945 19494
refl 18942
law 19496
subst 19495 18940 18191 19478 19497
subst 18946 18947 18219 19493 19498
spec 13729 18191 13730
subst 18202 18942 18219 19499 19500
subst 18202 18219 18083 18939 19501
* 3974 17985
* 3974 18054
= 19504 13727
= 18054 1
+ 17 854
* 19507 19507
+ 117 132
+ 117 19509
* 19510 19510
= 19511 1
+ 413 1134
+ 413 19513
+ 413 18186
+ 413 19515
+ 19514 19516
+ 1100 7579
+ 1100 19518
+ 1100 18195
+ 1100 19520
+ 19519 19521
= 19522 1
+ 19513 19516
+ 413 19524
+ 19518 19521
+ 1100 19526
= 19527 18128
= 19526 1
+ 1134 19516
+ 413 19530
+ 7579 19521
+ 1100 19532
= 19533 18128
= 19532 1
+ 1134 19515
+ 413 19536
+ 7579 19520
+ 1100 19538
= 19539 18128
spec 18325 18186 18332
refl 19537
law 19542
subst 19540 19536 18188 19541 19543
spec 18325 19515 18332
subst 19535 19537 18189 19544 19545
refl 19531
law 19547
subst 19534 19530 18189 19546 19548
+ 19518 1
= 19550 18324
spec 18163 1134 18164
spec 19551 19516 19552
subst 19529 19531 18190 19549 19553
refl 19525
law 19555
subst 19528 19524 18190 19554 19556
+ 19519 1
+ 1100 19550
= 19558 19559
spec 18163 19513 18164
spec 19560 19516 19561
subst 19523 19525 18191 19557 19562
* 17 19507
* 854 19507
+ 19564 19565
* 117 19510
* 19509 19510
+ 19567 19568
= 19569 1
+ 19514 19565
+ 19519 19568
= 19572 19558
= 19568 1
+ 19514 18185
+ 19519 18194
= 19576 1
+ 19513 18185
+ 413 19578
+ 19518 18194
+ 1100 19580
= 19581 18128
spec 19551 18185 19552
refl 19579
law 19584
subst 19582 19578 19515 19583 19585
spec 19560 18185 19561
subst 19577 19579 19516 19586 19587
* 117 19507
+ 19564 19589
* 132 19510
+ 19567 19591
= 19592 1
+ 19514 19589
+ 19519 19591
= 19595 19558
= 19591 1
* 117 854
+ 930 19598
* 132 19509
+ 966 19600
= 19601 1
+ 1134 19598
+ 7579 19600
= 19604 18323
= 19600 1
+ 930 1100
+ 966 1180
+ 1 1180
= 19608 19609
* 1 132
= 771 19611
spec 66 117 3375
spec 19612 17 19613
refl 19607
law 19615
subst 19610 930 1134 19614 19616
* 132 118
+ 966 771
= 19618 19619
spec 9083 17 9084
spec 19620 117 19621
subst 19606 19607 18184 19617 19622
refl 19603
law 19624
subst 19605 19598 18184 19623 19625
+ 1 19600
= 19601 19627
refl 19599
law 19629
subst 19628 930 1134 19614 19630
subst 19602 19603 18185 19626 19631
spec 19620 854 19621
subst 19597 19599 18185 19632 19633
refl 19594
law 19635
subst 19596 19589 18185 19634 19636
+ 1 19591
= 19592 19638
= 19567 1
* 17 854
+ 413 19641
* 117 19509
+ 1100 19643
= 19644 18128
* 117 118
+ 1100 493
= 19646 19647
* 132 8
+ 776 771
= 19649 19650
all 19651
spec 74 17 3375
spec 19652 17 19653
spec 19648 117 19654
refl 19642
law 19656
subst 19645 19641 19513 19655 19657
spec 19648 854 19654
subst 19640 19642 19514 19658 19659
refl 19590
law 19661
subst 19639 19564 19514 19660 19662
subst 19593 19594 19575 19637 19663
* 19509 1
+ 493 771
= 19665 19666
+ 132 5
* 19668 1
+ 771 59
= 19669 19670
all 19671
spec 80 17 3375
spec 19672 117 19673
spec 19667 19507 19674
subst 19574 19590 19575 19664 19675
subst 19574 19575 19516 19588 19676
refl 19571
law 19678
subst 19573 19565 19516 19677 19679
+ 1 19568
= 19569 19681
refl 19566
law 19683
subst 19682 19564 19514 19660 19684
subst 19570 19571 19517 19680 19685
* 19510 1
+ 493 19665
= 19687 19688
spec 19672 854 19673
spec 19689 19507 19690
subst 19512 19566 19517 19686 19691
subst 19512 19517 18191 19563 19692
* 19507 1566
* 19510 11696
= 19695 19687
= 11696 1
+ 17 17
+ 117 19698
+ 132 9052
= 19700 1
+ 17 838
+ 132 117
+ 117 19703
= 19704 118
+ 1 132
= 133 19706
spec 15 117 3375
spec 19707 17 19708
refl 19702
law 19710
subst 19705 838 854 19709 19711
+ 132 118
+ 117 133
= 19713 19714
+ 230 8
+ 230 1
+ 5 19717
= 19716 19718
all 19719
spec 34 117 3375
spec 19720 17 19721
spec 19715 17 19722
subst 19701 19702 19507 19712 19723
= 11696 133
= 1215 1
* 3973 17
* 3973 117
= 19728 1
* 51 17
+ 19730 19730
+ 1235 1235
= 19732 1
+ 17 19730
+ 117 1235
= 19735 118
spec 56 17 3375
refl 19734
law 19738
subst 19736 19730 17 19737 19739
+ 1 1235
= 19732 19741
refl 19731
law 19743
subst 19742 19730 17 19737 19744
subst 19733 19734 19698 19740 19745
spec 4112 17 4118
subst 19729 19731 19698 19746 19747
= 1215 2268
refl 1565
law 19750
subst 19749 347 3973 4053 19751
subst 19726 19727 19698 19748 19752
refl 1566
law 19754
subst 19725 1565 19698 19753 19755
subst 19697 19699 19507 19724 19756
refl 19694
law 19758
subst 19696 1566 19507 19757 19759
* 1 11696
= 18054 19761
refl 17985
law 19763
subst 19762 1566 19507 19757 19764
subst 19506 19694 19508 19760 19765
subst 19506 19508 18191 19693 19766
refl 19503
law 19768
subst 19505 17985 18191 19767 19769
* 1 18054
= 18055 19771
refl 17986
law 19773
subst 19772 348 3974 4058 19774
subst 18183 19503 18192 19770 19775
subst 18183 18192 18083 19502 19776
refl 17987
law 19778
subst 18182 17986 18083 19777 19779
refl 18179
law 19781
subst 18181 17987 18094 19780 19782
+ 1 18088
= 18089 19784
= 7559 1
* 3974 413
* 3974 1100
= 19788 1
* 3973 413
+ 19306 19790
* 3973 1100
+ 19309 19792
= 19793 1
+ 413 19790
+ 1100 19792
= 19796 18128
= 19792 1
+ 19306 19306
+ 19309 19309
= 19800 1
+ 413 19306
+ 1100 19309
= 19803 18128
refl 19802
law 19805
subst 19804 19306 413 19435 19806
+ 1 19309
= 19800 19808
refl 19799
law 19810
subst 19809 19306 413 19435 19811
subst 19801 19802 18092 19807 19812
spec 4112 413 4118
subst 19798 19799 18092 19813 19814
refl 19795
law 19816
subst 19797 19790 18092 19815 19817
+ 1 19792
= 19793 19819
refl 19791
law 19821
subst 19820 19306 413 19435 19822
subst 19794 19795 18093 19818 19823
spec 13729 413 13730
subst 19789 19791 18093 19824 19825
* 1 1100
= 7559 19827
refl 2739
law 19829
subst 19828 348 3974 4058 19830
subst 19786 19787 18093 19826 19831
refl 18053
law 19833
subst 19785 2739 18093 19832 19834
subst 18091 18179 18095 19783 19835
subst 18091 18095 18087 18178 19836
subst 18090 18053 18087 19837 19834
+ 51 18093
+ 18083 19839
+ 51 18059
+ 18121 19841
= 19842 1
+ 18082 19839
+ 413 19844
+ 18120 19841
+ 1100 19846
= 19847 18128
= 19846 1
+ 18081 19839
+ 413 19850
+ 18119 19841
+ 1100 19852
= 19853 18128
= 19852 1
+ 18080 19839
+ 413 19856
+ 18118 19841
+ 1100 19858
= 19859 18128
= 19858 1
+ 51 18082
+ 413 19862
spec 18130 18082 18137
+ 18079 19839
+ 413 19865
+ 18117 19841
+ 1100 19867
= 19868 18128
= 19867 1
+ 51 18081
+ 413 19871
spec 18130 18081 18137
+ 18078 19839
+ 413 19874
+ 18116 19841
+ 1100 19876
= 19877 18128
= 19876 1
+ 51 18080
+ 413 19880
spec 18130 18080 18137
+ 18077 19839
+ 413 19883
+ 18115 19841
+ 1100 19885
= 19886 18128
= 19885 1
+ 51 18079
+ 413 19889
spec 18130 18079 18137
+ 18076 19839
+ 413 19892
+ 18114 19841
+ 1100 19894
= 19895 18128
= 19894 1
+ 51 18078
+ 413 19898
spec 18130 18078 18137
+ 18075 19839
+ 413 19901
+ 18113 19841
+ 1100 19903
= 19904 18128
= 19903 1
+ 51 18077
+ 413 19907
spec 18130 18077 18137
+ 18074 19839
+ 413 19910
+ 18112 19841
+ 1100 19912
= 19913 18128
= 19912 1
+ 51 18076
+ 413 19916
spec 18130 18076 18137
+ 18073 19839
+ 413 19919
+ 18111 19841
+ 1100 19921
= 19922 18128
= 19921 1
+ 51 18075
+ 413 19925
spec 18130 18075 18137
+ 18072 19839
+ 413 19928
+ 18110 19841
+ 1100 19930
= 19931 18128
= 19930 1
+ 51 18074
+ 413 19934
spec 18130 18074 18137
+ 18071 19839
+ 413 19937
+ 18109 19841
+ 1100 19939
= 19940 18128
= 19939 1
+ 51 18264
+ 1134 19943
+ 51 18273
+ 7579 19945
= 19946 1
+ 51 18305
+ 51 18307
= 19949 352
refl 19948
law 19951
subst 19950 18305 18074 18343 19952
+ 7579 352
+ 51 18323
= 19954 19955
spec 18330 51 18331
spec 19956 18264 19957
subst 19947 19948 19934 19953 19958
+ 18070 19839
+ 1134 19960
+ 18108 19841
+ 7579 19962
= 19963 18323
= 19962 1
+ 51 18377
+ 1134 19966
+ 51 18386
+ 7579 19968
= 19969 1
+ 51 18418
+ 51 18420
= 19972 352
refl 19971
law 19974
subst 19973 18418 18264 18445 19975
spec 19956 18377 19957
subst 19970 19971 19943 19976 19977
+ 18069 19839
+ 1134 19979
+ 18107 19841
+ 7579 19981
= 19982 18323
= 19981 1
+ 51 18479
+ 1134 19985
+ 51 18488
+ 7579 19987
= 19988 1
+ 51 18520
+ 51 18522
= 19991 352
refl 19990
law 19993
subst 19992 18520 18377 18547 19994
spec 19956 18479 19957
subst 19989 19990 19966 19995 19996
+ 18068 19839
+ 1134 19998
+ 18106 19841
+ 7579 20000
= 20001 18323
= 20000 1
+ 51 18581
+ 1134 20004
+ 51 18590
+ 7579 20006
= 20007 1
+ 51 18622
+ 51 18624
= 20010 352
refl 20009
law 20012
subst 20011 18622 18479 18649 20013
spec 19956 18581 19957
subst 20008 20009 19985 20014 20015
+ 18067 19839
+ 1134 20017
+ 18105 19841
+ 7579 20019
= 20020 18323
= 20019 1
+ 413 18066
+ 413 20023
+ 413 20024
+ 51 20025
+ 1134 20026
+ 1100 18104
+ 1100 20028
+ 1100 20029
+ 51 20030
+ 7579 20031
= 20032 1
+ 1134 20025
+ 51 20034
+ 7579 20030
+ 51 20036
= 20037 352
= 20036 1
+ 1134 20024
+ 413 20040
+ 7579 20029
+ 1100 20042
= 20043 18128
= 20042 1
+ 1134 20023
+ 413 20046
+ 7579 20028
+ 1100 20048
= 20049 18128
spec 18325 18066 18332
refl 20047
law 20052
subst 20050 20046 18579 20051 20053
spec 18325 20023 18332
subst 20045 20047 18580 20054 20055
refl 20041
law 20057
subst 20044 20040 18580 20056 20058
spec 18325 20024 18332
subst 20039 20041 18581 20059 20060
refl 20035
law 20062
subst 20038 20034 18581 20061 20063
spec 19956 20025 19957
subst 20033 20035 20004 20064 20065
+ 18066 19839
+ 1134 20067
+ 18104 19841
+ 7579 20069
= 20070 18323
= 20069 1
+ 413 18065
+ 413 20073
+ 413 20074
+ 51 20075
+ 1134 20076
+ 1100 18103
+ 1100 20078
+ 1100 20079
+ 51 20080
+ 7579 20081
= 20082 1
+ 1134 20075
+ 51 20084
+ 7579 20080
+ 51 20086
= 20087 352
= 20086 1
+ 1134 20074
+ 413 20090
+ 7579 20079
+ 1100 20092
= 20093 18128
= 20092 1
+ 1134 20073
+ 413 20096
+ 7579 20078
+ 1100 20098
= 20099 18128
spec 18325 18065 18332
refl 20097
law 20102
subst 20100 20096 20023 20101 20103
spec 18325 20073 18332
subst 20095 20097 20024 20104 20105
refl 20091
law 20107
subst 20094 20090 20024 20106 20108
spec 18325 20074 18332
subst 20089 20091 20025 20109 20110
refl 20085
law 20112
subst 20088 20084 20025 20111 20113
spec 19956 20075 19957
subst 20083 20085 20026 20114 20115
+ 18065 19839
+ 1134 20117
+ 18103 19841
+ 7579 20119
= 20120 18323
= 20119 1
+ 413 18064
+ 413 20123
+ 413 20124
+ 51 20125
+ 1134 20126
+ 1100 18102
+ 1100 20128
+ 1100 20129
+ 51 20130
+ 7579 20131
= 20132 1
+ 1134 20125
+ 51 20134
+ 7579 20130
+ 51 20136
= 20137 352
= 20136 1
+ 1134 20124
+ 413 20140
+ 7579 20129
+ 1100 20142
= 20143 18128
= 20142 1
+ 1134 20123
+ 413 20146
+ 7579 20128
+ 1100 20148
= 20149 18128
spec 18325 18064 18332
refl 20147
law 20152
subst 20150 20146 20073 20151 20153
spec 18325 20123 18332
subst 20145 20147 20074 20154 20155
refl 20141
law 20157
subst 20144 20140 20074 20156 20158
spec 18325 20124 18332
subst 20139 20141 20075 20159 20160
refl 20135
law 20162
subst 20138 20134 20075 20161 20163
spec 19956 20125 19957
subst 20133 20135 20076 20164 20165
+ 18064 19839
+ 1134 20167
+ 18102 19841
+ 7579 20169
= 20170 18323
= 20169 1
+ 413 18063
+ 413 20173
+ 413 20174
+ 51 20175
+ 1134 20176
+ 1100 18101
+ 1100 20178
+ 1100 20179
+ 51 20180
+ 7579 20181
= 20182 1
+ 1134 20175
+ 51 20184
+ 7579 20180
+ 51 20186
= 20187 352
= 20186 1
+ 1134 20174
+ 413 20190
+ 7579 20179
+ 1100 20192
= 20193 18128
= 20192 1
+ 1134 20173
+ 413 20196
+ 7579 20178
+ 1100 20198
= 20199 18128
spec 18325 18063 18332
refl 20197
law 20202
subst 20200 20196 20123 20201 20203
spec 18325 20173 18332
subst 20195 20197 20124 20204 20205
refl 20191
law 20207
subst 20194 20190 20124 20206 20208
spec 18325 20174 18332
subst 20189 20191 20125 20209 20210
refl 20185
law 20212
subst 20188 20184 20125 20211 20213
spec 19956 20175 19957
subst 20183 20185 20126 20214 20215
+ 18063 19839
+ 1134 20217
+ 18101 19841
+ 7579 20219
= 20220 18323
= 20219 1
+ 413 18062
+ 413 20223
+ 413 20224
+ 51 20225
+ 1134 20226
+ 1100 18100
+ 1100 20228
+ 1100 20229
+ 51 20230
+ 7579 20231
= 20232 1
+ 1134 20225
+ 51 20234
+ 7579 20230
+ 51 20236
= 20237 352
= 20236 1
+ 1134 20224
+ 413 20240
+ 7579 20229
+ 1100 20242
= 20243 18128
= 20242 1
+ 1134 20223
+ 413 20246
+ 7579 20228
+ 1100 20248
= 20249 18128
spec 18325 18062 18332
refl 20247
law 20252
subst 20250 20246 20173 20251 20253
spec 18325 20223 18332
subst 20245 20247 20174 20254 20255
refl 20241
law 20257
subst 20244 20240 20174 20256 20258
spec 18325 20224 18332
subst 20239 20241 20175 20259 20260
refl 20235
law 20262
subst 20238 20234 20175 20261 20263
spec 19956 20225 19957
subst 20233 20235 20176 20264 20265
+ 18062 19839
+ 1134 20267
+ 18100 19841
+ 7579 20269
= 20270 18323
= 20269 1
+ 413 18061
+ 413 20273
+ 413 20274
+ 51 20275
+ 1134 20276
+ 1100 18099
+ 1100 20278
+ 1100 20279
+ 51 20280
+ 7579 20281
= 20282 1
+ 1134 20275
+ 51 20284
+ 7579 20280
+ 51 20286
= 20287 352
= 20286 1
+ 1134 20274
+ 413 20290
+ 7579 20279
+ 1100 20292
= 20293 18128
= 20292 1
+ 1134 20273
+ 413 20296
+ 7579 20278
+ 1100 20298
= 20299 18128
spec 18325 18061 18332
refl 20297
law 20302
subst 20300 20296 20223 20301 20303
spec 18325 20273 18332
subst 20295 20297 20224 20304 20305
refl 20291
law 20307
subst 20294 20290 20224 20306 20308
spec 18325 20274 18332
subst 20289 20291 20225 20309 20310
refl 20285
law 20312
subst 20288 20284 20225 20311 20313
spec 19956 20275 19957
subst 20283 20285 20226 20314 20315
+ 18061 19839
+ 1134 20317
+ 18099 19841
+ 7579 20319
= 20320 18323
= 20319 1
+ 413 18060
+ 413 20323
+ 413 20324
+ 51 20325
+ 1134 20326
+ 1100 18098
+ 1100 20328
+ 1100 20329
+ 51 20330
+ 7579 20331
= 20332 1
+ 1134 20325
+ 51 20334
+ 7579 20330
+ 51 20336
= 20337 352
= 20336 1
+ 1134 20324
+ 413 20340
+ 7579 20329
+ 1100 20342
= 20343 18128
= 20342 1
+ 1134 20323
+ 413 20346
+ 7579 20328
+ 1100 20348
= 20349 18128
spec 18325 18060 18332
refl 20347
law 20352
subst 20350 20346 20273 20351 20353
spec 18325 20323 18332
subst 20345 20347 20274 20354 20355
refl 20341
law 20357
subst 20344 20340 20274 20356 20358
spec 18325 20324 18332
subst 20339 20341 20275 20359 20360
refl 20335
law 20362
subst 20338 20334 20275 20361 20363
spec 19956 20325 19957
subst 20333 20335 20276 20364 20365
+ 18060 19839
+ 1134 20367
+ 18098 19841
+ 7579 20369
= 20370 18323
= 20369 1
+ 413 18059
+ 413 20373
+ 413 20374
+ 51 20375
+ 1134 20376
+ 1100 18097
+ 1100 20378
+ 1100 20379
+ 51 20380
+ 7579 20381
= 20382 1
+ 1134 20375
+ 51 20384
+ 7579 20380
+ 51 20386
= 20387 352
= 20386 1
+ 1134 20374
+ 413 20390
+ 7579 20379
+ 1100 20392
= 20393 18128
= 20392 1
+ 1134 20373
+ 413 20396
+ 7579 20378
+ 1100 20398
= 20399 18128
spec 18325 18059 18332
refl 20397
law 20402
subst 20400 20396 20323 20401 20403
spec 18325 20373 18332
subst 20395 20397 20324 20404 20405
refl 20391
law 20407
subst 20394 20390 20324 20406 20408
spec 18325 20374 18332
subst 20389 20391 20325 20409 20410
refl 20385
law 20412
subst 20388 20384 20325 20411 20413
spec 19956 20375 19957
subst 20383 20385 20326 20414 20415
+ 18059 19839
+ 1134 20417
+ 18097 19841
+ 7579 20419
= 20420 18323
= 20419 1
+ 413 18058
+ 413 20423
+ 413 20424
+ 51 20425
+ 1100 20426
+ 1100 18096
+ 1100 20428
+ 1100 20429
+ 51 20430
+ 1180 20431
= 20432 1
+ 1100 20425
+ 51 20434
+ 1180 20430
+ 51 20436
= 20437 352
= 20436 1
+ 1100 20424
+ 413 20440
+ 1180 20429
+ 1100 20442
= 20443 18128
= 20442 1
+ 1100 20423
+ 413 20446
+ 1180 20428
+ 1100 20448
= 20449 18128
spec 18821 18058 18822
refl 20447
law 20452
subst 20450 20446 20373 20451 20453
spec 18821 20423 18822
subst 20445 20447 20374 20454 20455
refl 20441
law 20457
subst 20444 20440 20374 20456 20458
spec 18821 20424 18822
subst 20439 20441 20375 20459 20460
refl 20435
law 20462
subst 20438 20434 20375 20461 20463
+ 1180 352
+ 51 18132
= 20465 20466
spec 18777 51 18778
spec 20467 20425 20468
subst 20433 20435 20376 20464 20469
+ 18058 19839
+ 1100 20471
+ 18096 19841
+ 1180 20473
= 20474 18132
= 20473 1
+ 413 1100
+ 413 20477
+ 413 20478
+ 51 20479
+ 1100 20480
+ 1100 1180
+ 1100 20482
+ 1100 20483
+ 51 20484
+ 1180 20485
= 20486 1
+ 1100 20479
+ 51 20488
+ 1180 20484
+ 51 20490
= 20491 352
= 20490 1
+ 1100 20478
+ 413 20494
+ 1180 20483
+ 1100 20496
= 20497 18128
= 20496 1
+ 1100 20477
+ 413 20500
+ 1180 20482
+ 1100 20502
= 20503 18128
spec 18821 1100 18822
refl 20501
law 20506
subst 20504 20500 20423 20505 20507
spec 18821 20477 18822
subst 20499 20501 20424 20508 20509
refl 20495
law 20511
subst 20498 20494 20424 20510 20512
spec 18821 20478 18822
subst 20493 20495 20425 20513 20514
refl 20489
law 20516
subst 20492 20488 20425 20515 20517
spec 20467 20479 20468
subst 20487 20489 20426 20518 20519
+ 1100 19839
+ 1100 20521
+ 1180 19841
+ 1180 20523
= 20524 18132
= 20523 1
+ 1100 18093
+ 51 20527
+ 1180 18059
+ 51 20529
= 20530 352
= 20529 1
+ 1100 18092
+ 413 20533
+ 1180 18058
+ 1100 20535
= 20536 18128
= 20535 1
+ 1100 413
+ 413 20539
+ 1180 1100
+ 1100 20541
= 20542 18128
= 18132 19609
spec 15 1100 3375
spec 20544 413 20545
refl 20540
law 20547
subst 20543 20539 20477 20546 20548
spec 18821 413 18822
subst 20538 20540 20478 20549 20550
refl 20534
law 20552
subst 20537 20533 20478 20551 20553
spec 18821 18092 18822
subst 20532 20534 20479 20554 20555
refl 20528
law 20557
subst 20531 20527 20479 20556 20558
spec 20467 18093 20468
subst 20526 20528 20480 20559 20560
refl 20522
law 20562
subst 20525 20521 20480 20561 20563
+ 18096 1
+ 1180 18132
= 20565 20566
+ 1178 5
+ 20568 1
= 20569 18773
all 20570
spec 23 1100 3375
spec 20571 1100 20572
spec 20567 19839 20573
subst 20476 20522 20481 20564 20574
subst 20476 20481 20426 20520 20575
refl 20472
law 20577
subst 20475 20471 20426 20576 20578
+ 18097 1
+ 1180 20565
= 20580 20581
spec 20571 18058 20572
spec 20582 19839 20583
subst 20422 20472 20427 20579 20584
subst 20422 20427 20376 20470 20585
refl 20418
law 20587
subst 20421 20417 20376 20586 20588
+ 18098 1
+ 7579 20580
= 20590 20591
spec 18868 18059 18869
spec 20592 19839 20593
subst 20372 20418 20377 20589 20594
subst 20372 20377 20326 20416 20595
refl 20368
law 20597
subst 20371 20367 20326 20596 20598
+ 18099 1
+ 7579 20590
= 20600 20601
spec 18868 18060 18869
spec 20602 19839 20603
subst 20322 20368 20327 20599 20604
subst 20322 20327 20276 20366 20605
refl 20318
law 20607
subst 20321 20317 20276 20606 20608
+ 18100 1
+ 7579 20600
= 20610 20611
spec 18868 18061 18869
spec 20612 19839 20613
subst 20272 20318 20277 20609 20614
subst 20272 20277 20226 20316 20615
refl 20268
law 20617
subst 20271 20267 20226 20616 20618
+ 18101 1
+ 7579 20610
= 20620 20621
spec 18868 18062 18869
spec 20622 19839 20623
subst 20222 20268 20227 20619 20624
subst 20222 20227 20176 20266 20625
refl 20218
law 20627
subst 20221 20217 20176 20626 20628
+ 18102 1
+ 7579 20620
= 20630 20631
spec 18868 18063 18869
spec 20632 19839 20633
subst 20172 20218 20177 20629 20634
subst 20172 20177 20126 20216 20635
refl 20168
law 20637
subst 20171 20167 20126 20636 20638
+ 18103 1
+ 7579 20630
= 20640 20641
spec 18868 18064 18869
spec 20642 19839 20643
subst 20122 20168 20127 20639 20644
subst 20122 20127 20076 20166 20645
refl 20118
law 20647
subst 20121 20117 20076 20646 20648
+ 18104 1
+ 7579 20640
= 20650 20651
spec 18868 18065 18869
spec 20652 19839 20653
subst 20072 20118 20077 20649 20654
subst 20072 20077 20026 20116 20655
refl 20068
law 20657
subst 20071 20067 20026 20656 20658
+ 18105 1
+ 7579 20650
= 20660 20661
spec 18868 18066 18869
spec 20662 19839 20663
subst 20022 20068 20027 20659 20664
subst 20022 20027 20004 20066 20665
refl 20018
law 20667
subst 20021 20017 20004 20666 20668
+ 18106 1
+ 7579 20660
= 20670 20671
spec 18868 18067 18869
spec 20672 19839 20673
subst 20003 20018 20005 20669 20674
subst 20003 20005 19985 20016 20675
refl 19999
law 20677
subst 20002 19998 19985 20676 20678
+ 18107 1
+ 7579 20670
= 20680 20681
spec 18868 18068 18869
spec 20682 19839 20683
subst 19984 19999 19986 20679 20684
subst 19984 19986 19966 19997 20685
refl 19980
law 20687
subst 19983 19979 19966 20686 20688
+ 18108 1
+ 7579 20680
= 20690 20691
spec 18868 18069 18869
spec 20692 19839 20693
subst 19965 19980 19967 20689 20694
subst 19965 19967 19943 19978 20695
refl 19961
law 20697
subst 19964 19960 19943 20696 20698
+ 18109 1
+ 7579 20690
= 20700 20701
spec 18868 18070 18869
spec 20702 19839 20703
subst 19942 19961 19944 20699 20704
subst 19942 19944 19934 19959 20705
refl 19938
law 20707
subst 19941 19937 19934 20706 20708
+ 18110 1
+ 1100 20700
= 20710 20711
spec 18163 18071 18164
spec 20712 19839 20713
subst 19933 19938 19935 20709 20714
subst 19933 19935 19925 19936 20715
refl 19929
law 20717
subst 19932 19928 19925 20716 20718
+ 18111 1
+ 1100 20710
= 20720 20721
spec 18163 18072 18164
spec 20722 19839 20723
subst 19924 19929 19926 20719 20724
subst 19924 19926 19916 19927 20725
refl 19920
law 20727
subst 19923 19919 19916 20726 20728
+ 18112 1
+ 1100 20720
= 20730 20731
spec 18163 18073 18164
spec 20732 19839 20733
subst 19915 19920 19917 20729 20734
subst 19915 19917 19907 19918 20735
refl 19911
law 20737
subst 19914 19910 19907 20736 20738
+ 18113 1
+ 1100 20730
= 20740 20741
spec 18163 18074 18164
spec 20742 19839 20743
subst 19906 19911 19908 20739 20744
subst 19906 19908 19898 19909 20745
refl 19902
law 20747
subst 19905 19901 19898 20746 20748
+ 18114 1
+ 1100 20740
= 20750 20751
spec 18163 18075 18164
spec 20752 19839 20753
subst 19897 19902 19899 20749 20754
subst 19897 19899 19889 19900 20755
refl 19893
law 20757
subst 19896 19892 19889 20756 20758
+ 18115 1
+ 1100 20750
= 20760 20761
spec 18163 18076 18164
spec 20762 19839 20763
subst 19888 19893 19890 20759 20764
subst 19888 19890 19880 19891 20765
refl 19884
law 20767
subst 19887 19883 19880 20766 20768
+ 18116 1
+ 1100 20760
= 20770 20771
spec 18163 18077 18164
spec 20772 19839 20773
subst 19879 19884 19881 20769 20774
subst 19879 19881 19871 19882 20775
refl 19875
law 20777
subst 19878 19874 19871 20776 20778
+ 18117 1
+ 1100 20770
= 20780 20781
spec 18163 18078 18164
spec 20782 19839 20783
subst 19870 19875 19872 20779 20784
subst 19870 19872 19862 19873 20785
refl 19866
law 20787
subst 19869 19865 19862 20786 20788
+ 18118 1
+ 1100 20780
= 20790 20791
spec 18163 18079 18164
spec 20792 19839 20793
subst 19861 19866 19863 20789 20794
subst 19861 19863 18094 19864 20795
refl 19857
law 20797
subst 19860 19856 18094 20796 20798
+ 18119 1
+ 1100 20790
= 20800 20801
spec 18163 18080 18164
spec 20802 19839 20803
subst 19855 19857 18148 20799 20804
subst 19855 18148 18145 18153 20805
refl 19851
law 20807
subst 19854 19850 18145 20806 20808
+ 18120 1
+ 1100 20800
= 20810 20811
spec 18163 18081 18164
spec 20812 19839 20813
subst 19849 19851 18146 20809 20814
subst 19849 18146 18125 18147 20815
refl 19845
law 20817
subst 19848 19844 18125 20816 20818
+ 18121 1
+ 1100 20810
= 20820 20821
spec 18163 18082 18164
spec 20822 19839 20823
subst 19843 19845 18126 20819 20824
subst 19843 18126 18087 18138 20825
+ 18083 2740
+ 18121 7560
= 20828 20820
= 7560 352
refl 2740
law 20831
subst 20830 2739 18093 19832 20832
refl 20827
law 20834
subst 20829 2740 19839 20833 20835
+ 1 7560
= 18056 20837
refl 18052
law 20839
subst 20838 17986 18083 19777 20840
subst 18057 20827 19840 20836 20841
subst 18057 19840 18087 20826 20842
subst 18057 18087 18053 19838 20843
+ 51 18042
+ 17946 20845
+ 20846 548
= 17895 20847
imp 20848 89
all 20849
imp 20850 89
imp 20851 89
all 20852
imp 20853 89
+ 17986 1100
+ 2739 17762
+ 18055 1180
= 20857 1
+ 1100 18059
+ 1134 20859
+ 1134 20860
+ 1134 20861
+ 1134 20862
+ 1134 20863
+ 1134 20864
+ 1134 20865
+ 1134 20866
+ 1134 20867
+ 1134 20868
+ 1134 20869
+ 1134 20870
+ 413 20871
+ 413 20872
+ 413 20873
+ 413 20874
+ 413 20875
+ 413 20876
+ 413 20877
+ 413 20878
+ 413 20879
+ 413 20880
+ 413 20881
+ 413 20882
* 11687 11687
+ 7559 20884
= 1 20885
= 20885 1
+ 18093 20880
+ 1180 18097
+ 7579 20889
+ 7579 20890
+ 7579 20891
+ 7579 20892
+ 7579 20893
+ 7579 20894
+ 7579 20895
+ 7579 20896
+ 7579 20897
+ 7579 20898
+ 7579 20899
+ 7579 20900
+ 1100 20901
+ 1100 20902
+ 1100 20903
+ 1100 20904
+ 1100 20905
+ 1100 20906
+ 1100 20907
+ 1100 20908
+ 1100 20909
+ 18059 20910
= 20911 1
+ 18092 20880
+ 413 20913
+ 18058 20910
+ 1100 20915
= 20916 18128
spec 18159 20880 18165
refl 20914
law 20919
subst 20917 20913 20882 20918 20920
spec 18174 20880 18175
subst 20912 20914 20883 20921 20922
+ 18093 17762
+ 18059 20884
= 20925 18172
= 20884 1
+ 17 9052
+ 17 20928
+ 17 20929
* 20930 20930
+ 132 132
+ 117 20932
+ 117 20933
+ 117 20934
* 20935 20935
= 20936 1
+ 1134 1134
+ 413 20938
+ 413 20939
+ 413 20940
+ 413 20869
+ 413 20942
+ 413 20943
+ 413 20944
+ 413 20945
+ 413 20946
+ 20941 20947
+ 7579 7579
+ 1100 20949
+ 1100 20950
+ 1100 20951
+ 1100 20899
+ 1100 20953
+ 1100 20954
+ 1100 20955
+ 1100 20956
+ 1100 20957
+ 20952 20958
= 20959 1
+ 20940 20947
+ 413 20961
+ 20951 20958
+ 1100 20963
= 20964 18128
= 20963 1
+ 20939 20947
+ 413 20967
+ 20950 20958
+ 1100 20969
= 20970 18128
= 20969 1
+ 20938 20947
+ 413 20973
+ 20949 20958
+ 1100 20975
= 20976 18128
= 20975 1
+ 413 20870
+ 413 20979
+ 413 20980
+ 413 20981
+ 413 20982
+ 413 20983
+ 1134 20984
+ 1100 20900
+ 1100 20986
+ 1100 20987
+ 1100 20988
+ 1100 20989
+ 1100 20990
+ 7579 20991
= 20992 1
+ 1134 20983
+ 413 20994
+ 7579 20990
+ 1100 20996
= 20997 18128
= 20996 1
+ 1134 20982
+ 413 21000
+ 7579 20989
+ 1100 21002
= 21003 18128
= 21002 1
+ 1134 20981
+ 413 21006
+ 7579 20988
+ 1100 21008
= 21009 18128
= 21008 1
+ 1134 20980
+ 413 21012
+ 7579 20987
+ 1100 21014
= 21015 18128
= 21014 1
+ 1134 20979
+ 413 21018
+ 7579 20986
+ 1100 21020
= 21021 18128
spec 18325 20870 18332
refl 21019
law 21024
subst 21022 21018 20872 21023 21025
spec 18325 20979 18332
subst 21017 21019 20873 21026 21027
refl 21013
law 21029
subst 21016 21012 20873 21028 21030
spec 18325 20980 18332
subst 21011 21013 20874 21031 21032
refl 21007
law 21034
subst 21010 21006 20874 21033 21035
spec 18325 20981 18332
subst 21005 21007 20875 21036 21037
refl 21001
law 21039
subst 21004 21000 20875 21038 21040
spec 18325 20982 18332
subst 20999 21001 20876 21041 21042
refl 20995
law 21044
subst 20998 20994 20876 21043 21045
spec 18325 20983 18332
subst 20993 20995 20877 21046 21047
+ 1134 20947
+ 1134 21049
+ 7579 20958
+ 7579 21051
= 21052 18323
= 21051 1
+ 1134 20946
+ 413 21055
+ 7579 20957
+ 1100 21057
= 21058 18128
= 21057 1
+ 1134 20945
+ 413 21061
+ 7579 20956
+ 1100 21063
= 21064 18128
= 21063 1
+ 1134 20944
+ 413 21067
+ 7579 20955
+ 1100 21069
= 21070 18128
= 21069 1
+ 1134 20943
+ 413 21073
+ 7579 20954
+ 1100 21075
= 21076 18128
= 21075 1
+ 1134 20942
+ 413 21079
+ 7579 20953
+ 1100 21081
= 21082 18128
spec 18325 20869 18332
refl 21080
law 21085
subst 21083 21079 20979 21084 21086
spec 18325 20942 18332
subst 21078 21080 20980 21087 21088
refl 21074
law 21090
subst 21077 21073 20980 21089 21091
spec 18325 20943 18332
subst 21072 21074 20981 21092 21093
refl 21068
law 21095
subst 21071 21067 20981 21094 21096
spec 18325 20944 18332
subst 21066 21068 20982 21097 21098
refl 21062
law 21100
subst 21065 21061 20982 21099 21101
spec 18325 20945 18332
subst 21060 21062 20983 21102 21103
refl 21056
law 21105
subst 21059 21055 20983 21104 21106
spec 18325 20946 18332
subst 21054 21056 20984 21107 21108
refl 21050
law 21110
subst 21053 21049 20984 21109 21111
+ 20949 1
+ 7579 18323
= 21113 21114
spec 18868 1134 18869
spec 21115 20947 21116
subst 20978 21050 20985 21112 21117
subst 20978 20985 20877 21048 21118
refl 20974
law 21120
subst 20977 20973 20877 21119 21121
+ 20950 1
+ 1100 21113
= 21123 21124
spec 18163 20938 18164
spec 21125 20947 21126
subst 20972 20974 20878 21122 21127
refl 20968
law 21129
subst 20971 20967 20878 21128 21130
+ 20951 1
+ 1100 21123
= 21132 21133
spec 18163 20939 18164
spec 21134 20947 21135
subst 20966 20968 20879 21131 21136
refl 20962
law 21138
subst 20965 20961 20879 21137 21139
+ 20952 1
+ 1100 21132
= 21141 21142
spec 18163 20940 18164
spec 21143 20947 21144
subst 20960 20962 20880 21140 21145
* 17 20930
* 20929 20930
+ 21147 21148
* 117 20935
* 20934 20935
+ 21150 21151
= 21152 1
+ 20941 21148
+ 20952 21151
= 21155 21141
= 21151 1
+ 413 20867
+ 413 21158
+ 413 21159
+ 20941 21160
+ 1100 20897
+ 1100 21162
+ 1100 21163
+ 20952 21164
= 21165 1
+ 20940 21160
+ 413 21167
+ 20951 21164
+ 1100 21169
= 21170 18128
= 21169 1
+ 20939 21160
+ 413 21173
+ 20950 21164
+ 1100 21175
= 21176 18128
= 21175 1
+ 20938 21160
+ 413 21179
+ 20949 21164
+ 1100 21181
= 21182 18128
= 21181 1
+ 413 20868
+ 413 21185
+ 413 21186
+ 1134 21187
+ 1100 20898
+ 1100 21189
+ 1100 21190
+ 7579 21191
= 21192 1
+ 1134 21186
+ 413 21194
+ 7579 21190
+ 1100 21196
= 21197 18128
= 21196 1
+ 1134 21185
+ 413 21200
+ 7579 21189
+ 1100 21202
= 21203 18128
spec 18325 20868 18332
refl 21201
law 21206
subst 21204 21200 20942 21205 21207
spec 18325 21185 18332
subst 21199 21201 20943 21208 21209
refl 21195
law 21211
subst 21198 21194 20943 21210 21212
spec 18325 21186 18332
subst 21193 21195 20944 21213 21214
+ 1134 21160
+ 1134 21216
+ 7579 21164
+ 7579 21218
= 21219 18323
= 21218 1
+ 1134 21159
+ 413 21222
+ 7579 21163
+ 1100 21224
= 21225 18128
= 21224 1
+ 1134 21158
+ 413 21228
+ 7579 21162
+ 1100 21230
= 21231 18128
spec 18325 20867 18332
refl 21229
law 21234
subst 21232 21228 21185 21233 21235
spec 18325 21158 18332
subst 21227 21229 21186 21236 21237
refl 21223
law 21239
subst 21226 21222 21186 21238 21240
spec 18325 21159 18332
subst 21221 21223 21187 21241 21242
refl 21217
law 21244
subst 21220 21216 21187 21243 21245
spec 21115 21160 21116
subst 21184 21217 21188 21246 21247
subst 21184 21188 20944 21215 21248
refl 21180
law 21250
subst 21183 21179 20944 21249 21251
spec 21125 21160 21126
subst 21178 21180 20945 21252 21253
refl 21174
law 21255
subst 21177 21173 20945 21254 21256
spec 21134 21160 21135
subst 21172 21174 20946 21257 21258
refl 21168
law 21260
subst 21171 21167 20946 21259 21261
spec 21143 21160 21144
subst 21166 21168 20947 21262 21263
* 20928 20930
+ 21147 21265
* 20933 20935
+ 21150 21267
= 21268 1
+ 20941 21265
+ 20952 21267
= 21271 21141
= 21267 1
+ 20941 20865
+ 20952 20895
= 21275 1
+ 20940 20865
+ 413 21277
+ 20951 20895
+ 1100 21279
= 21280 18128
= 21279 1
+ 20939 20865
+ 413 21283
+ 20950 20895
+ 1100 21285
= 21286 18128
= 21285 1
+ 20938 20865
+ 413 21289
+ 20949 20895
+ 1100 21291
= 21292 18128
spec 21115 20865 21116
refl 21290
law 21295
subst 21293 21289 20867 21294 21296
spec 21125 20865 21126
subst 21288 21290 21158 21297 21298
refl 21284
law 21300
subst 21287 21283 21158 21299 21301
spec 21134 20865 21135
subst 21282 21284 21159 21302 21303
refl 21278
law 21305
subst 21281 21277 21159 21304 21306
spec 21143 20865 21144
subst 21276 21278 21160 21307 21308
* 9052 20930
+ 21147 21310
* 20932 20935
+ 21150 21312
= 21313 1
+ 20941 21310
+ 20952 21312
= 21316 21141
= 21312 1
+ 18205 18205
+ 18222 18222
= 21320 1
+ 18204 18205
+ 1134 21322
+ 18221 18222
+ 7579 21324
= 21325 18323
= 21324 1
+ 18203 18205
+ 1134 21328
+ 18220 18222
+ 7579 21330
= 21331 18323
= 21330 1
+ 18058 18205
+ 1134 21334
+ 18096 18222
+ 7579 21336
= 21337 18323
= 21336 1
+ 1100 18062
+ 1180 18100
= 21341 1
+ 1100 18061
+ 1134 21343
+ 1180 18099
+ 7579 21345
= 21346 18323
= 21345 1
+ 1100 18060
+ 1134 21349
+ 1180 18098
+ 7579 21351
= 21352 18323
spec 18772 18059 18779
refl 21350
law 21355
subst 21353 21349 20860 21354 21356
spec 18772 18060 18779
subst 21348 21350 20861 21357 21358
refl 21344
law 21360
subst 21347 21343 20861 21359 21361
spec 18772 18061 18779
subst 21342 21344 20862 21362 21363
+ 1100 18753
+ 1180 18755
= 21366 18132
refl 21365
law 21368
subst 21367 18753 18062 18790 21369
spec 20567 18205 20573
subst 21339 21365 21340 21370 21371
subst 21339 21340 20862 21364 21372
refl 21335
law 21374
subst 21338 21334 20862 21373 21375
+ 18220 1
+ 7579 20565
= 21377 21378
spec 18868 18058 18869
spec 21379 18205 21380
subst 21333 21335 20863 21376 21381
refl 21329
law 21383
subst 21332 21328 20863 21382 21384
+ 18221 1
+ 7579 21377
= 21386 21387
spec 18868 18203 18869
spec 21388 18205 21389
subst 21327 21329 20864 21385 21390
refl 21323
law 21392
subst 21326 21322 20864 21391 21393
+ 18222 1
+ 7579 21386
= 21395 21396
spec 18868 18204 18869
spec 21397 18205 21398
subst 21321 21323 20865 21394 21399
* 117 20930
+ 21401 21401
* 132 20935
+ 21403 21403
= 21404 1
+ 18205 21401
+ 18222 21403
= 21407 21395
= 21403 1
* 117 20929
+ 930 21410
* 132 20934
+ 966 21412
= 21413 1
+ 1134 21410
+ 7579 21412
= 21416 18323
= 21412 1
* 117 20928
+ 930 21419
* 132 20933
+ 966 21421
= 21422 1
+ 1134 21419
+ 7579 21421
= 21425 18323
= 21421 1
* 117 9052
+ 930 21428
* 132 20932
+ 966 21430
= 21431 1
+ 1134 21428
+ 7579 21430
= 21434 18323
* 132 133
+ 1180 771
= 21436 21437
spec 9083 117 9084
spec 21438 117 21439
refl 21433
law 21441
subst 21435 21428 18058 21440 21442
+ 1 21430
= 21431 21444
refl 21429
law 21446
subst 21445 930 1134 19614 21447
subst 21432 21433 18203 21443 21448
spec 19620 9052 19621
subst 21427 21429 18203 21449 21450
refl 21424
law 21452
subst 21426 21419 18203 21451 21453
+ 1 21421
= 21422 21455
refl 21420
law 21457
subst 21456 930 1134 19614 21458
subst 21423 21424 18204 21454 21459
spec 19620 20928 19621
subst 21418 21420 18204 21460 21461
refl 21415
law 21463
subst 21417 21410 18204 21462 21464
+ 1 21412
= 21413 21466
refl 21411
law 21468
subst 21467 930 1134 19614 21469
subst 21414 21415 18205 21465 21470
spec 19620 20929 19621
subst 21409 21411 18205 21471 21472
refl 21406
law 21474
subst 21408 21401 18205 21473 21475
+ 1 21403
= 21404 21477
refl 21402
law 21479
subst 21478 21401 18205 21473 21480
subst 21405 21406 21319 21476 21481
* 20932 1
+ 771 771
= 21483 21484
* 2468 1
+ 746 59
= 21486 21487
all 21488
spec 80 117 3375
spec 21489 117 21490
spec 21485 20930 21491
subst 21318 21402 21319 21482 21492
subst 21318 21319 20865 21400 21493
refl 21315
law 21495
subst 21317 21310 20865 21494 21496
+ 1 21312
= 21313 21498
= 21150 1
* 17 20929
+ 413 21501
* 117 20934
+ 1100 21503
= 21504 18128
= 21503 1
* 17 20928
+ 413 21507
* 117 20933
+ 1100 21509
= 21510 18128
= 21509 1
* 17 9052
+ 413 21513
* 117 20932
+ 1100 21515
= 21516 18128
* 117 133
+ 7579 493
= 21518 21519
spec 19652 117 19653
spec 21520 117 21521
refl 21514
law 21523
subst 21517 21513 20938 21522 21524
spec 19648 9052 19654
subst 21512 21514 20939 21525 21526
refl 21508
law 21528
subst 21511 21507 20939 21527 21529
spec 19648 20928 19654
subst 21506 21508 20940 21530 21531
refl 21502
law 21533
subst 21505 21501 20940 21532 21534
spec 19648 20929 19654
subst 21500 21502 20941 21535 21536
refl 21311
law 21538
subst 21499 21147 20941 21537 21539
subst 21314 21315 21274 21497 21540
* 20933 1
+ 493 21483
= 21542 21543
spec 19672 9052 19673
spec 21544 20930 21545
subst 21273 21311 21274 21541 21546
subst 21273 21274 21160 21309 21547
refl 21270
law 21549
subst 21272 21265 21160 21548 21550
+ 1 21267
= 21268 21552
refl 21266
law 21554
subst 21553 21147 20941 21537 21555
subst 21269 21270 21161 21551 21556
* 20934 1
+ 493 21542
= 21558 21559
spec 19672 20928 19673
spec 21560 20930 21561
subst 21157 21266 21161 21557 21562
subst 21157 21161 20947 21264 21563
refl 21154
law 21565
subst 21156 21148 20947 21564 21566
+ 1 21151
= 21152 21568
refl 21149
law 21570
subst 21569 21147 20941 21537 21571
subst 21153 21154 20948 21567 21572
* 20935 1
+ 493 21558
= 21574 21575
spec 19672 20929 19673
spec 21576 20930 21577
subst 20937 21149 20948 21573 21578
subst 20937 20948 20880 21146 21579
* 20930 1554
* 20935 11687
= 21582 21574
= 11687 1
+ 17 19698
+ 9052 21585
+ 117 9052
+ 20932 21587
= 21588 1
+ 17 19507
+ 117 21590
+ 117 19510
+ 132 21592
= 21593 1
+ 117 19507
+ 17 21595
+ 132 19510
+ 117 21597
= 21598 118
= 21597 1
+ 117 854
+ 17 21601
+ 132 19509
+ 117 21603
= 21604 118
spec 19715 117 19722
refl 21602
law 21607
subst 21605 21601 20928 21606 21608
spec 19715 854 19722
subst 21600 21602 20929 21609 21610
refl 21596
law 21612
subst 21599 21595 20929 21611 21613
spec 19715 19507 19722
subst 21594 21596 20930 21614 21615
+ 117 21585
+ 117 21617
+ 132 21587
+ 132 21619
= 21620 133
= 21619 1
+ 17 19699
+ 117 19700
= 21624 118
refl 21623
law 21626
subst 21625 19699 19507 19724 21627
spec 19715 19698 19722
subst 21622 21623 21590 21628 21629
refl 21618
law 21631
subst 21621 21617 21590 21630 21632
+ 20932 1
+ 132 133
= 21634 21635
+ 2468 1
= 21637 19716
all 21638
spec 23 117 3375
spec 21639 117 21640
spec 21636 21585 21641
subst 21589 21618 21591 21633 21642
subst 21589 21591 20930 21616 21643
+ 9052 1553
+ 20932 11686
= 21646 21634
= 11686 1
* 3974 17
* 3974 117
= 21650 1
+ 19730 19727
+ 1235 19728
= 21653 1
+ 17 19727
+ 117 19728
= 21656 118
refl 21655
law 21658
subst 21657 19727 19698 19748 21659
+ 1 19728
= 21653 21661
refl 21652
law 21663
subst 21662 19730 17 19737 21664
subst 21654 21655 21585 21660 21665
spec 13729 17 13730
subst 21651 21652 21585 21666 21667
= 11686 2268
refl 1553
law 21670
subst 21669 348 3974 4058 21671
subst 21648 21649 21585 21668 21672
refl 21645
law 21674
subst 21647 1553 21585 21673 21675
+ 1 11686
= 11687 21677
= 1355 1
* 3973 132
= 21680 1
* 51 132
+ 21682 21682
= 21683 1
+ 132 21682
= 21685 133
spec 56 117 3375
refl 19735
law 21688
subst 21686 1235 117 21687 21689
+ 1 21682
= 21683 21691
refl 19732
law 21693
subst 21692 1235 117 21687 21694
subst 21684 19735 9052 21690 21695
spec 4112 117 4118
subst 21681 19732 9052 21696 21697
= 1355 19611
refl 1215
law 21700
subst 21699 347 3973 4053 21701
subst 21679 19728 9052 21698 21702
refl 1554
law 21704
subst 21678 1215 9052 21703 21705
subst 21584 21645 21586 21676 21706
subst 21584 21586 20930 21644 21707
refl 21581
law 21709
subst 21583 1554 20930 21708 21710
* 1 11687
= 20884 21712
refl 17762
law 21714
subst 21713 1554 20930 21708 21715
subst 20927 21581 20931 21711 21716
subst 20927 20931 20880 21580 21717
refl 20924
law 21719
subst 20926 17762 20880 21718 21720
+ 1 20884
= 20885 21722
refl 20856
law 21724
subst 21723 2739 18093 19832 21725
subst 20887 20924 20888 21721 21726
subst 20887 20888 20883 20923 21727
subst 20886 20856 20883 21728 21725
+ 18083 1100
+ 18121 1180
= 21731 1
+ 18082 1100
+ 413 21733
+ 18120 1180
+ 1100 21735
= 21736 18128
= 21735 1
+ 18081 1100
+ 413 21739
+ 18119 1180
+ 1100 21741
= 21742 18128
= 21741 1
+ 18080 1100
+ 413 21745
+ 18118 1180
+ 1100 21747
= 21748 18128
= 21747 1
+ 18079 1100
+ 413 21751
+ 18117 1180
+ 1100 21753
= 21754 18128
= 21753 1
+ 18078 1100
+ 413 21757
+ 18116 1180
+ 1100 21759
= 21760 18128
= 21759 1
+ 18077 1100
+ 413 21763
+ 18115 1180
+ 1100 21765
= 21766 18128
= 21765 1
+ 18076 1100
+ 413 21769
+ 18114 1180
+ 1100 21771
= 21772 18128
= 21771 1
+ 18075 1100
+ 413 21775
+ 18113 1180
+ 1100 21777
= 21778 18128
= 21777 1
+ 18074 1100
+ 413 21781
+ 18112 1180
+ 1100 21783
= 21784 18128
= 21783 1
+ 18073 1100
+ 413 21787
+ 18111 1180
+ 1100 21789
= 21790 18128
= 21789 1
+ 18072 1100
+ 413 21793
+ 18110 1180
+ 1100 21795
= 21796 18128
= 21795 1
+ 18071 1100
+ 413 21799
+ 18109 1180
+ 1100 21801
= 21802 18128
= 21801 1
+ 18070 1100
+ 1134 21805
+ 18108 1180
+ 7579 21807
= 21808 18323
= 21807 1
+ 18069 1100
+ 1134 21811
+ 18107 1180
+ 7579 21813
= 21814 18323
= 21813 1
+ 18068 1100
+ 1134 21817
+ 18106 1180
+ 7579 21819
= 21820 18323
= 21819 1
+ 18067 1100
+ 1134 21823
+ 18105 1180
+ 7579 21825
= 21826 18323
= 21825 1
+ 18066 1100
+ 1134 21829
+ 18104 1180
+ 7579 21831
= 21832 18323
= 21831 1
+ 18065 1100
+ 1134 21835
+ 18103 1180
+ 7579 21837
= 21838 18323
= 21837 1
+ 18064 1100
+ 1134 21841
+ 18102 1180
+ 7579 21843
= 21844 18323
= 21843 1
+ 18063 1100
+ 1134 21847
+ 18101 1180
+ 7579 21849
= 21850 18323
= 21849 1
+ 18062 1100
+ 1134 21853
+ 18100 1180
+ 7579 21855
= 21856 18323
= 21855 1
+ 18061 1100
+ 1134 21859
+ 18099 1180
+ 7579 21861
= 21862 18323
= 21861 1
+ 18060 1100
+ 1134 21865
+ 18098 1180
+ 7579 21867
= 21868 18323
= 21867 1
+ 18059 1100
+ 1134 21871
+ 18097 1180
+ 7579 21873
= 21874 18323
= 21873 1
+ 18058 1100
+ 1100 21877
+ 18096 1180
+ 1180 21879
= 21880 18132
spec 20567 1100 20573
refl 21878
law 21883
subst 21881 21877 18059 21882 21884
spec 20582 1100 20583
subst 21876 21878 20859 21885 21886
refl 21872
law 21888
subst 21875 21871 20859 21887 21889
spec 20592 1100 20593
subst 21870 21872 20860 21890 21891
refl 21866
law 21893
subst 21869 21865 20860 21892 21894
spec 20602 1100 20603
subst 21864 21866 20861 21895 21896
refl 21860
law 21898
subst 21863 21859 20861 21897 21899
spec 20612 1100 20613
subst 21858 21860 20862 21900 21901
refl 21854
law 21903
subst 21857 21853 20862 21902 21904
spec 20622 1100 20623
subst 21852 21854 20863 21905 21906
refl 21848
law 21908
subst 21851 21847 20863 21907 21909
spec 20632 1100 20633
subst 21846 21848 20864 21910 21911
refl 21842
law 21913
subst 21845 21841 20864 21912 21914
spec 20642 1100 20643
subst 21840 21842 20865 21915 21916
refl 21836
law 21918
subst 21839 21835 20865 21917 21919
spec 20652 1100 20653
subst 21834 21836 20866 21920 21921
refl 21830
law 21923
subst 21833 21829 20866 21922 21924
spec 20662 1100 20663
subst 21828 21830 20867 21925 21926
refl 21824
law 21928
subst 21827 21823 20867 21927 21929
spec 20672 1100 20673
subst 21822 21824 20868 21930 21931
refl 21818
law 21933
subst 21821 21817 20868 21932 21934
spec 20682 1100 20683
subst 21816 21818 20869 21935 21936
refl 21812
law 21938
subst 21815 21811 20869 21937 21939
spec 20692 1100 20693
subst 21810 21812 20870 21940 21941
refl 21806
law 21943
subst 21809 21805 20870 21942 21944
spec 20702 1100 20703
subst 21804 21806 20871 21945 21946
refl 21800
law 21948
subst 21803 21799 20871 21947 21949
spec 20712 1100 20713
subst 21798 21800 20872 21950 21951
refl 21794
law 21953
subst 21797 21793 20872 21952 21954
spec 20722 1100 20723
subst 21792 21794 20873 21955 21956
refl 21788
law 21958
subst 21791 21787 20873 21957 21959
spec 20732 1100 20733
subst 21786 21788 20874 21960 21961
refl 21782
law 21963
subst 21785 21781 20874 21962 21964
spec 20742 1100 20743
subst 21780 21782 20875 21965 21966
refl 21776
law 21968
subst 21779 21775 20875 21967 21969
spec 20752 1100 20753
subst 21774 21776 20876 21970 21971
refl 21770
law 21973
subst 21773 21769 20876 21972 21974
spec 20762 1100 20763
subst 21768 21770 20877 21975 21976
refl 21764
law 21978
subst 21767 21763 20877 21977 21979
spec 20772 1100 20773
subst 21762 21764 20878 21980 21981
refl 21758
law 21983
subst 21761 21757 20878 21982 21984
spec 20782 1100 20783
subst 21756 21758 20879 21985 21986
refl 21752
law 21988
subst 21755 21751 20879 21987 21989
spec 20792 1100 20793
subst 21750 21752 20880 21990 21991
refl 21746
law 21993
subst 21749 21745 20880 21992 21994
spec 20802 1100 20803
subst 21744 21746 20881 21995 21996
refl 21740
law 21998
subst 21743 21739 20881 21997 21999
spec 20812 1100 20813
subst 21738 21740 20882 22000 22001
refl 21734
law 22003
subst 21737 21733 20882 22002 22004
spec 20822 1100 20823
subst 21732 21734 20883 22005 22006
= 20857 19609
refl 20855
law 22009
subst 22008 17986 18083 19777 22010
subst 20858 21730 20883 22007 22011
subst 20858 20883 20856 21729 22012
+ 17927 868
+ 17927 363
= 22014 22015
imp 22016 89
all 22017
imp 22018 89
imp 22019 89
all 22020
imp 22021 89
+ 17946 1555
+ 17946 548
= 22023 22024
imp 22025 89
all 22026
imp 22027 89
imp 22028 89
all 22029
imp 22030 89
+ 6524 1555
= 22032 2031
imp 22033 89
all 22034
imp 22035 89
imp 22036 89
all 22037
imp 22038 89
+ 17946 6524
+ 22040 1555
+ 17946 17
+ 22042 548
= 22041 22043
imp 22044 89
all 22045
imp 22046 89
imp 22047 89
all 22048
imp 22049 89
imp 22039 22050
imp 22031 22051
* 1842 1842
* 348 22053
+ 22054 1831
+ 22054 646
= 22055 22056
imp 22057 89
all 22058
imp 22059 89
imp 22060 89
all 22061
imp 22062 89
+ 22054 117
+ 22064 1831
+ 22054 17
+ 22066 646
= 22065 22067
imp 22068 89
all 22069
imp 22070 89
imp 22071 89
all 22072
imp 22073 89
imp 17751 22074
imp 22063 22075
all 22076
* 11848 11848
* 348 22078
+ 22079 3341
= 22080 4268
imp 22081 89
all 22082
imp 22083 89
imp 22084 89
all 22085
imp 22086 89
+ 22079 117
+ 22088 3341
+ 138 411
= 22089 22090
imp 22091 89
all 22092
imp 22093 89
imp 22094 89
all 22095
imp 22096 89
imp 3784 22097
imp 22087 22098
all 22099
all 22100
+ 887 3057
+ 138 579
= 22102 22103
imp 22104 89
all 22105
imp 22106 89
imp 22107 89
all 22108
imp 22109 89
imp 3704 22110
imp 17867 22111
all 22112
all 22113
all 22114
spec 902 132 3375
spec 22115 17986 22116
spec 22101 17986 22117
spec 22077 1100 22118
spec 22052 2740 22119
= 17895 2031
imp 22121 89
all 22122
imp 22123 89
imp 22124 89
all 22125
imp 22126 89
spec 1055 132 3375
spec 22127 17986 22128
mp 22022 22120 22129
mp 1190 22130 3375
subst 20854 20855 20856 22013 22131
subst 18051 18052 18053 20844 22132
mp 18001 18041 22133
mp 17944 17990 22134
+ 2739 363
= 22014 22136
imp 22137 89
all 22138
imp 22139 89
imp 22140 89
all 22141
imp 22142 89
+ 51 868
+ 51 363
= 22144 22145
imp 22146 89
all 22147
imp 22148 89
imp 22149 89
all 22150
imp 22151 89
+ 51 1555
+ 51 548
= 22153 22154
imp 22155 89
all 22156
imp 22157 89
imp 22158 89
all 22159
imp 22160 89
= 22023 2031
imp 22162 89
all 22163
imp 22164 89
imp 22165 89
all 22166
imp 22167 89
+ 51 17
+ 22169 548
= 17956 22170
imp 22171 89
all 22172
imp 22173 89
imp 22174 89
all 22175
imp 22176 89
imp 22168 22177
imp 22161 22178
+ 51 1831
+ 51 646
= 22180 22181
imp 22182 89
all 22183
imp 22184 89
imp 22185 89
all 22186
imp 22187 89
+ 51 117
+ 22189 1831
+ 22169 646
= 22190 22191
imp 22192 89
all 22193
imp 22194 89
imp 22195 89
all 22196
imp 22197 89
imp 17751 22198
imp 22188 22199
all 22200
+ 51 3341
= 22202 4268
imp 22203 89
all 22204
imp 22205 89
imp 22206 89
all 22207
imp 22208 89
+ 22189 3341
= 22210 22090
imp 22211 89
all 22212
imp 22213 89
imp 22214 89
all 22215
imp 22216 89
imp 3784 22217
imp 22209 22218
all 22219
all 22220
spec 22115 51 22116
spec 22221 51 22222
spec 22201 17986 22223
spec 22179 17734 22224
spec 22127 51 22128
mp 22152 22225 22226
+ 17926 868
+ 413 363
= 22228 22229
imp 22230 89
all 22231
imp 22232 89
imp 22233 89
all 22234
imp 22235 89
+ 348 868
+ 348 363
= 22237 22238
imp 22239 89
all 22240
imp 22241 89
imp 22242 89
all 22243
imp 22244 89
+ 348 1555
+ 348 548
= 22246 22247
imp 22248 89
all 22249
imp 22250 89
imp 22251 89
all 22252
imp 22253 89
+ 17945 1555
= 22255 2031
imp 22256 89
all 22257
imp 22258 89
imp 22259 89
all 22260
imp 22261 89
+ 1553 548
= 22023 22263
imp 22264 89
all 22265
imp 22266 89
imp 22267 89
all 22268
imp 22269 89
imp 22262 22270
imp 22254 22271
+ 348 1831
+ 348 646
= 22273 22274
imp 22275 89
all 22276
imp 22277 89
imp 22278 89
all 22279
imp 22280 89
+ 11686 1831
+ 1553 646
= 22282 22283
imp 22284 89
all 22285
imp 22286 89
imp 22287 89
all 22288
imp 22289 89
imp 17751 22290
imp 22281 22291
all 22292
+ 348 3341
= 22294 4268
imp 22295 89
all 22296
imp 22297 89
imp 22298 89
all 22299
imp 22300 89
+ 11686 3341
= 22302 17849
imp 22303 89
all 22304
imp 22305 89
imp 22306 89
all 22307
imp 22308 89
imp 3784 22309
imp 22301 22310
all 22311
all 22312
spec 17881 348 17882
spec 22313 348 22314
spec 22293 17985 22315
spec 22272 734 22316
spec 22127 348 22128
mp 22245 22317 22318
+ 11673 1555
= 22320 2022
imp 22321 89
all 22322
imp 22323 89
imp 22324 89
all 22325
imp 22326 89
= 22320 2031
imp 22328 89
all 22329
imp 22330 89
imp 22331 89
all 22332
imp 22333 89
+ 930 548
= 22255 22335
imp 22336 89
all 22337
imp 22338 89
imp 22339 89
all 22340
imp 22341 89
imp 22334 22342
imp 22327 22343
* 1842 117
+ 22345 1831
+ 151 646
= 22346 22347
imp 22348 89
all 22349
imp 22350 89
imp 22351 89
all 22352
imp 22353 89
imp 17751 22354
imp 1851 22355
all 22356
+ 11848 3341
= 22358 4268
imp 22359 89
all 22360
imp 22361 89
imp 22362 89
all 22363
imp 22364 89
* 11848 117
+ 22366 3341
= 22367 17849
imp 22368 89
all 22369
imp 22370 89
imp 22371 89
all 22372
imp 22373 89
imp 3784 22374
imp 22365 22375
all 22376
all 22377
spec 17881 1566 17882
spec 22378 1 22379
spec 22357 1566 22380
spec 22344 1 22381
mp 2308 3375 3375
intro 22383
intro 22384
mp 2310 3375 22385
intro 22386
dne 22387
mp 2308 22382 22388
mp 2308 22389 22388
mp 22236 22319 22390
mp 22143 22227 22391
mp 17936 22135 22392
mp 17698 17925 22393
intro 22394
intro 22395
gen 22396
gen 22397
gen 22398
gen 22399
gen 22400
mp 2755 17689 22401
intro 22402
imp 1437 89
all 22404
imp 22405 89
imp 22406 89
all 22407
imp 22408 89
imp 2734 22409
all 22410
imp 1694 89
all 22412
imp 22413 89
imp 22414 89
all 22415
imp 22416 89
ind 2734
imp 1328 4858
imp 1313 22419
imp 1298 22420
imp 1283 22421
imp 1599 22422
all 22423
all 22424
all 22425
all 22426
all 22427
imp 1249 1671
imp 22429 89
imp 22430 89
imp 22428 22431
imp 22432 89
imp 22433 89
imp 1261 22434
imp 22435 89
imp 22436 89
imp 1249 22437
imp 22438 89
imp 22439 89
all 22440
imp 22441 89
imp 22442 89
all 22443
imp 22444 89
imp 22445 89
all 22446
imp 22447 89
imp 22448 89
all 22449
imp 22450 89
imp 22451 89
all 22452
imp 22453 89
spec 22415 51 3375
spec 22452 0 3375
spec 2118 1 3375
mp 2118 22456 22457
intro 22458
mp 22454 22455 22459
intro 22460
mp 22417 22418 22461
= 1382 17161
imp 22463 89
all 22464
imp 22465 89
+ 17166 353
= 132 22467
imp 22468 89
all 22469
imp 22470 89
imp 22471 89
imp 22466 22472
imp 22473 89
imp 22474 17187
imp 22475 89
imp 22476 89
imp 17159 22477
imp 22478 89
imp 22479 89
imp 1261 22480
imp 22481 89
imp 22482 89
imp 1249 22483
imp 22484 89
imp 22485 89
all 22486
imp 22487 89
imp 22488 89
all 22489
imp 22490 89
imp 22491 89
all 22492
imp 22493 89
imp 22494 89
all 22495
imp 22496 89
imp 22497 89
all 22498
imp 22499 89
imp 22500 89
all 22501
imp 22502 89
imp 2009 89
all 22504
imp 22505 89
imp 22506 89
all 22507
imp 22508 89
imp 2044 89
all 22510
imp 22511 89
imp 22512 89
all 22513
+ 11861 1831
= 22515 1855
imp 22516 89
all 22517
imp 22518 89
imp 22519 89
all 22520
imp 22521 89
+ 11870 1831
= 22523 1863
imp 22524 89
all 22525
imp 22526 89
imp 22527 89
all 22528
imp 22529 89
imp 22530 89
imp 22522 22531
imp 22532 89
imp 22533 89
imp 1827 22534
imp 22535 89
imp 22536 89
all 22537
imp 22538 89
imp 22539 89
all 22540
imp 22541 89
imp 741 22542
imp 662 4495
imp 22544 89
imp 17503 89
imp 22545 22546
imp 22547 89
imp 22548 89
all 22549
imp 22550 89
imp 22551 89
all 22552
imp 22553 89
imp 357 22554
all 22555
spec 2323 117 3375
spec 22556 5 22557
spec 22543 1 22558
mp 1084 22559 3375
imp 10349 3601
all 22561
all 22562
all 22563
all 22564
all 22565
= 1382 10357
imp 22567 89
all 22568
imp 22569 89
+ 10362 353
= 132 22571
imp 22572 89
all 22573
imp 22574 89
imp 22575 89
imp 22570 22576
imp 22577 89
imp 22578 10383
imp 22579 89
imp 22580 89
imp 22566 22581
imp 22582 89
imp 22583 89
imp 1261 22584
imp 22585 89
imp 22586 89
imp 1249 22587
imp 22588 89
imp 22589 89
all 22590
imp 22591 89
imp 22592 89
all 22593
imp 22594 89
imp 22595 89
all 22596
imp 22597 89
imp 22598 89
all 22599
imp 22600 89
imp 22601 89
all 22602
imp 22603 89
imp 22604 89
all 22605
imp 22606 89
imp 10492 3283
all 22608
all 22609
all 22610
all 22611
all 22612
imp 22613 10533
imp 22614 89
imp 22615 89
imp 1261 22616
imp 22617 89
imp 22618 89
imp 1249 22619
imp 22620 89
imp 22621 89
all 22622
imp 22623 89
imp 22624 89
all 22625
imp 22626 89
imp 22627 89
all 22628
imp 22629 89
imp 22630 89
all 22631
imp 22632 89
imp 22633 89
all 22634
imp 22635 89
imp 22636 89
all 22637
imp 22638 89
= 1899 10357
imp 22640 89
all 22641
imp 22642 89
+ 10362 398
= 132 22644
imp 22645 89
all 22646
imp 22647 89
imp 22648 89
imp 22643 22649
imp 22650 89
imp 22651 10383
imp 22652 89
imp 22653 89
imp 22566 22654
imp 22655 89
imp 22656 89
imp 1261 22657
imp 22658 89
imp 22659 89
imp 1249 22660
imp 22661 89
imp 22662 89
all 22663
imp 22664 89
imp 22665 89
all 22666
imp 22667 89
imp 22668 89
all 22669
imp 22670 89
imp 22671 89
all 22672
imp 22673 89
imp 22674 89
all 22675
imp 22676 89
spec 22637 5 3375
spec 22675 1 3375
= 7086 7021
imp 22680 89
all 22681
imp 22682 89
+ 7026 402
= 132 22684
imp 22685 89
all 22686
imp 22687 89
imp 22688 89
imp 22683 22689
imp 22690 89
= 1886 5268
imp 22692 89
all 22693
imp 22694 89
+ 5273 395
= 17 22696
imp 22697 89
all 22698
imp 22699 89
imp 22700 89
imp 22695 22701
imp 22702 89
imp 22703 89
imp 22691 22704
imp 22705 89
imp 22706 89
imp 17216 22707
imp 22708 89
imp 22709 89
imp 1261 22710
imp 22711 89
imp 22712 89
imp 1249 22713
imp 22714 89
imp 22715 89
all 22716
imp 22717 89
imp 22718 89
all 22719
imp 22720 89
imp 22721 89
all 22722
imp 22723 89
imp 22724 89
all 22725
imp 22726 89
imp 547 1825
imp 22728 89
+ 11663 1831
= 22730 1844
imp 22731 89
all 22732
imp 22733 89
imp 22734 89
all 22735
imp 22736 89
+ 11673 1831
= 22738 1863
imp 22739 89
all 22740
imp 22741 89
imp 22742 89
all 22743
imp 22744 89
imp 22745 89
imp 22737 22746
imp 22747 89
imp 22748 22674
imp 22729 22749
imp 22727 22750
+ 1830 3341
= 22752 9386
imp 22753 89
all 22754
imp 22755 89
imp 22756 89
all 22757
imp 22758 89
+ 1842 3341
= 22760 3671
imp 22761 89
all 22762
imp 22763 89
imp 22764 89
all 22765
imp 22766 89
imp 22767 89
imp 22759 22768
imp 22769 89
imp 22770 22633
imp 22545 22771
imp 9650 22772
all 22773
imp 9668 6747
imp 22775 89
imp 22776 89
imp 9656 22777
imp 22778 89
imp 22779 89
imp 1261 22780
imp 22781 89
imp 22782 89
imp 1249 22783
imp 22784 89
imp 22785 89
all 22786
imp 22787 89
imp 22788 89
all 22789
imp 22790 89
imp 22791 89
all 22792
imp 22793 89
imp 22794 89
all 22795
imp 22796 89
+ 2841 1341
+ 22798 3057
= 22799 3059
imp 22800 89
all 22801
imp 22802 89
imp 22803 89
all 22804
imp 22805 89
+ 395 1355
+ 22807 3057
= 22808 3071
imp 22809 89
all 22810
imp 22811 89
imp 22812 89
all 22813
imp 22814 89
imp 22815 89
imp 22806 22816
imp 22817 89
= 1262 12853
imp 22819 89
all 22820
imp 22821 89
imp 22822 2958
all 22823
all 22824
all 22825
all 22826
all 22827
s 1264
* 22829 117
s 22830
= 1382 22831
imp 22832 89
all 22833
imp 22834 89
* 1 22831
+ 22836 353
= 132 22837
imp 22838 89
all 22839
imp 22840 89
imp 22841 89
imp 22835 22842
imp 22843 89
* 22829 5
s 22845
= 1262 22846
imp 22847 89
all 22848
imp 22849 89
* 1 22846
+ 22851 230
= 17 22852
imp 22853 89
all 22854
imp 22855 89
imp 22856 89
imp 22850 22857
imp 22858 89
imp 22859 89
imp 22844 22860
imp 22861 89
imp 22862 89
imp 22828 22863
imp 22864 89
imp 22865 89
imp 1261 22866
imp 22867 89
imp 22868 89
imp 1249 22869
imp 22870 89
imp 22871 89
all 22872
imp 22873 89
imp 22874 89
all 22875
imp 22876 89
imp 22877 89
all 22878
imp 22879 89
imp 22880 89
all 22881
imp 22882 89
imp 22818 22883
imp 4576 22884
imp 22797 22885
all 22886
all 22887
imp 9769 12506
imp 22889 89
imp 22890 89
imp 1261 22891
imp 22892 89
imp 22893 89
imp 1249 22894
imp 22895 89
imp 22896 89
all 22897
imp 22898 89
imp 22899 89
all 22900
imp 22901 89
imp 22902 89
all 22903
imp 22904 89
imp 22905 89
all 22906
imp 22907 89
s 2916
= 1262 22909
imp 22910 89
all 22911
imp 22912 89
imp 22913 4643
all 22914
all 22915
all 22916
all 22917
all 22918
s 6783
* 22920 117
s 22921
= 1382 22922
imp 22923 89
all 22924
imp 22925 89
* 1 22922
+ 22927 353
= 132 22928
imp 22929 89
all 22930
imp 22931 89
imp 22932 89
imp 22926 22933
imp 22934 89
* 22920 5
s 22936
= 1262 22937
imp 22938 89
all 22939
imp 22940 89
* 1 22937
+ 22942 230
= 17 22943
imp 22944 89
all 22945
imp 22946 89
imp 22947 89
imp 22941 22948
imp 22949 89
imp 22950 89
imp 22935 22951
imp 22952 89
imp 22953 89
imp 22919 22954
imp 22955 89
imp 22956 89
imp 1261 22957
imp 22958 89
imp 22959 89
imp 1249 22960
imp 22961 89
imp 22962 89
all 22963
imp 22964 89
imp 22965 89
all 22966
imp 22967 89
imp 22968 89
all 22969
imp 22970 89
imp 22971 89
all 22972
imp 22973 89
imp 2081 22974
imp 2059 22975
imp 22908 22976
all 22977
all 22978
all 22979
imp 1441 4781
all 22981
all 22982
all 22983
all 22984
all 22985
imp 22986 1915
imp 22987 89
imp 22988 89
imp 1261 22989
imp 22990 89
imp 22991 89
imp 1249 22992
imp 22993 89
imp 22994 89
all 22995
imp 22996 89
imp 22997 89
all 22998
imp 22999 89
imp 23000 89
all 23001
imp 23002 89
imp 23003 89
all 23004
imp 23005 89
imp 1948 4781
all 23007
all 23008
all 23009
all 23010
all 23011
imp 23012 1989
imp 23013 89
imp 23014 89
imp 1261 23015
imp 23016 89
imp 23017 89
imp 1249 23018
imp 23019 89
imp 23020 89
all 23021
imp 23022 89
imp 23023 89
all 23024
imp 23025 89
imp 23026 89
all 23027
imp 23028 89
imp 23029 89
all 23030
imp 23031 89
imp 2875 23032
imp 4855 23033
imp 23006 23034
all 23035
all 23036
all 23037
all 23038
spec 2663 230 3375
spec 23039 132 23040
spec 22980 117 23041
spec 22888 17 23042
spec 22774 5 23043
spec 22751 1 23044
mp 1935 23045 3375
mp 2020 23046 3375
mp 2041 23047 3375
mp 2009 22679 23048
intro 23049
mp 22677 22678 23050
intro 23051
intro 23052
mp 2041 3375 3375
intro 23054
intro 23055
mp 2043 3375 23056
intro 23057
dne 23058
mp 2041 23053 23059
intro 23060
mp 2020 3375 3375
intro 23062
intro 23063
mp 2043 3375 23064
intro 23065
dne 23066
mp 2020 23061 23067
intro 23068
mp 2044 23069 3375
mp 22639 3375 23070
intro 23071
gen 23072
mp 22511 3375 23073
intro 23074
dne 23075
mp 22607 3375 23076
intro 23077
gen 23078
mp 22514 22560 23079
intro 23080
dne 23081
mp 22509 3375 23082
intro 23083
gen 23084
mp 2730 3375 23085
intro 23086
dne 23087
mp 22503 3375 23088
intro 23089
gen 23090
mp 2733 3375 23091
intro 23092
dne 23093
intro 23094
gen 23095
mp 22411 22462 23096
intro 23097
gen 23098
mp 2737 22403 23099
intro 23100
= 1382 5392
imp 23102 89
all 23103
imp 23104 89
+ 5397 353
= 17 23106
imp 23107 89
all 23108
imp 23109 89
imp 23110 89
imp 23105 23111
imp 23112 89
imp 23113 89
imp 22651 23114
imp 23115 89
imp 23116 89
imp 22566 23117
imp 23118 89
imp 23119 89
imp 1261 23120
imp 23121 89
imp 23122 89
imp 1249 23123
imp 23124 89
imp 23125 89
all 23126
imp 23127 89
imp 23128 89
all 23129
imp 23130 89
imp 23131 89
all 23132
imp 23133 89
imp 23134 89
all 23135
imp 23136 89
= 1886 10501
imp 23138 89
all 23139
imp 23140 89
+ 10506 395
= 132 23142
imp 23143 89
all 23144
imp 23145 89
imp 23146 89
imp 23141 23147
imp 23148 89
= 1899 10516
imp 23150 89
all 23151
imp 23152 89
+ 10521 398
= 17 23154
imp 23155 89
all 23156
imp 23157 89
imp 23158 89
imp 23153 23159
imp 23160 89
imp 23161 89
imp 23149 23162
imp 23163 89
imp 23164 89
imp 22613 23165
imp 23166 89
imp 23167 89
imp 1261 23168
imp 23169 89
imp 23170 89
imp 1249 23171
imp 23172 89
imp 23173 89
all 23174
imp 23175 89
imp 23176 89
all 23177
imp 23178 89
imp 23179 89
all 23180
imp 23181 89
imp 23182 89
all 23183
imp 23184 89
= 7086 22831
imp 23186 89
all 23187
imp 23188 89
+ 22836 402
= 132 23190
imp 23191 89
all 23192
imp 23193 89
imp 23194 89
imp 23189 23195
imp 23196 89
= 1886 22846
imp 23198 89
all 23199
imp 23200 89
+ 22851 395
= 17 23202
imp 23203 89
all 23204
imp 23205 89
imp 23206 89
imp 23201 23207
imp 23208 89
imp 23209 89
imp 23197 23210
imp 23211 89
imp 23212 89
imp 22828 23213
imp 23214 89
imp 23215 89
imp 1261 23216
imp 23217 89
imp 23218 89
imp 1249 23219
imp 23220 89
imp 23221 89
all 23222
imp 23223 89
imp 23224 89
all 23225
imp 23226 89
imp 23227 89
all 23228
imp 23229 89
imp 23230 89
all 23231
imp 23232 89
= 7809 22922
imp 23234 89
all 23235
imp 23236 89
+ 22927 570
= 132 23238
imp 23239 89
all 23240
imp 23241 89
imp 23242 89
imp 23237 23243
imp 23244 89
= 7086 22937
imp 23246 89
all 23247
imp 23248 89
+ 22942 402
= 17 23250
imp 23251 89
all 23252
imp 23253 89
imp 23254 89
imp 23249 23255
imp 23256 89
imp 23257 89
imp 23245 23258
imp 23259 89
imp 23260 89
imp 22919 23261
imp 23262 89
imp 23263 89
imp 1261 23264
imp 23265 89
imp 23266 89
imp 1249 23267
imp 23268 89
imp 23269 89
all 23270
imp 23271 89
imp 23272 89
all 23273
imp 23274 89
imp 23275 89
all 23276
imp 23277 89
imp 23278 89
all 23279
imp 23280 89
= 1886 10516
imp 23282 89
all 23283
imp 23284 89
+ 10521 395
= 17 23286
imp 23287 89
all 23288
imp 23289 89
imp 23290 89
imp 23285 23291
imp 23292 89
= 174 6783
imp 23294 89
all 23295
imp 23296 89
imp 23297 2603
all 23298
all 23299
imp 23300 89
imp 23293 23301
imp 23302 89
imp 23303 89
all 23304
imp 23305 89
imp 23306 89
all 23307
= 358 22846
imp 23309 89
all 23310
imp 23311 89
+ 22851 117
= 17 23313
imp 23314 89
all 23315
imp 23316 89
imp 23317 89
imp 23312 23318
imp 23319 89
= 174 1944
imp 23321 89
all 23322
imp 23323 89
imp 2634 297
imp 23324 23325
all 23326
all 23327
imp 23328 89
imp 23320 23329
imp 23330 89
imp 23331 89
all 23332
imp 23333 89
imp 23334 89
all 23335
imp 23336 89
* 173 402
s 23338
= 7 23339
imp 23340 89
all 23341
imp 23342 89
* 1 23339
+ 23344 5
= 570 23345
imp 23346 89
all 23347
imp 23348 89
imp 23349 89
imp 23343 23350
imp 23351 89
imp 23352 297
imp 2013 23353
all 23354
all 23355
imp 23356 89
imp 2587 23357
imp 23358 89
imp 23359 89
all 23360
imp 23361 89
imp 23362 89
all 23363
imp 23364 89
all 23365
= 667 2595
imp 23367 89
all 23368
imp 23369 89
imp 23370 89
imp 2593 23371
imp 23372 89
imp 23373 297
imp 2013 23374
all 23375
all 23376
imp 23377 89
imp 2587 23378
imp 23379 89
imp 23380 89
all 23381
imp 23382 89
imp 23383 89
all 23384
imp 23385 89
all 23386
all 23387
spec 2618 117 3375
spec 23388 17 23389
spec 23366 1885 23390
spec 23337 230 23391
s 2928
= 1262 23393
imp 23394 89
all 23395
imp 23396 89
imp 23397 4781
all 23398
all 23399
all 23400
all 23401
all 23402
s 1944
* 23404 117
s 23405
= 7913 23406
imp 23407 89
all 23408
imp 23409 89
* 1 23406
+ 23411 667
= 132 23412
imp 23413 89
all 23414
imp 23415 89
imp 23416 89
imp 23410 23417
imp 23418 89
* 23404 5
s 23420
= 7809 23421
imp 23422 89
all 23423
imp 23424 89
* 1 23421
+ 23426 570
= 17 23427
imp 23428 89
all 23429
imp 23430 89
imp 23431 89
imp 23425 23432
imp 23433 89
imp 23434 89
imp 23419 23435
imp 23436 89
imp 23437 89
imp 23403 23438
imp 23439 89
imp 23440 89
imp 1261 23441
imp 23442 89
imp 23443 89
imp 1249 23444
imp 23445 89
imp 23446 89
all 23447
imp 23448 89
imp 23449 89
all 23450
imp 23451 89
imp 23452 89
all 23453
imp 23454 89
imp 23455 89
all 23456
imp 23457 89
s 4613
= 1262 23459
imp 23460 89
all 23461
imp 23462 89
imp 23463 4905
all 23464
all 23465
all 23466
all 23467
all 23468
s 7158
* 23470 117
s 23471
= 9770 23472
imp 23473 89
all 23474
imp 23475 89
* 1 23472
+ 23477 1263
= 132 23478
imp 23479 89
all 23480
imp 23481 89
imp 23482 89
imp 23476 23483
imp 23484 89
* 23470 5
s 23486
= 7913 23487
imp 23488 89
all 23489
imp 23490 89
* 1 23487
+ 23492 667
= 17 23493
imp 23494 89
all 23495
imp 23496 89
imp 23497 89
imp 23491 23498
imp 23499 89
imp 23500 89
imp 23485 23501
imp 23502 89
imp 23503 89
imp 23469 23504
imp 23505 89
imp 23506 89
imp 1261 23507
imp 23508 89
imp 23509 89
imp 1249 23510
imp 23511 89
imp 23512 89
all 23513
imp 23514 89
imp 23515 89
all 23516
imp 23517 89
imp 23518 89
all 23519
imp 23520 89
imp 23521 89
all 23522
imp 23523 89
= 174 7158
imp 23525 89
all 23526
imp 23527 89
imp 23528 2603
all 23529
all 23530
imp 23531 89
imp 23257 23532
imp 23533 89
imp 23534 89
all 23535
imp 23536 89
imp 23537 89
all 23538
= 358 23421
imp 23540 89
all 23541
imp 23542 89
+ 23426 117
= 17 23544
imp 23545 89
all 23546
imp 23547 89
imp 23548 89
imp 23543 23549
imp 23550 89
= 174 7369
imp 23552 89
all 23553
imp 23554 89
imp 23555 23325
all 23556
all 23557
imp 23558 89
imp 23551 23559
imp 23560 89
imp 23561 89
all 23562
imp 23563 89
imp 23564 89
all 23565
imp 23566 89
spec 23366 3420 23390
spec 23567 353 23568
s 4751
= 1262 23570
imp 23571 89
all 23572
imp 23573 89
imp 23574 5840
all 23575
all 23576
all 23577
all 23578
all 23579
s 7369
* 23581 117
s 23582
= 9888 23583
imp 23584 89
all 23585
imp 23586 89
* 1 23583
+ 23588 1329
= 132 23589
imp 23590 89
all 23591
imp 23592 89
imp 23593 89
imp 23587 23594
imp 23595 89
* 23581 5
s 23597
= 9770 23598
imp 23599 89
all 23600
imp 23601 89
* 1 23598
+ 23603 1263
= 17 23604
imp 23605 89
all 23606
imp 23607 89
imp 23608 89
imp 23602 23609
imp 23610 89
imp 23611 89
imp 23596 23612
imp 23613 89
imp 23614 89
imp 23580 23615
imp 23616 89
imp 23617 89
imp 1261 23618
imp 23619 89
imp 23620 89
imp 1249 23621
imp 23622 89
imp 23623 89
all 23624
imp 23625 89
imp 23626 89
all 23627
imp 23628 89
imp 23629 89
all 23630
imp 23631 89
imp 23632 89
all 23633
imp 23634 89
s 4875
= 1262 23636
imp 23637 89
all 23638
imp 23639 89
imp 23640 7013
all 23641
all 23642
all 23643
all 23644
all 23645
+ 1944 1
s 12853
* 23648 117
s 23649
= 23647 23650
imp 23651 89
all 23652
imp 23653 89
* 1 23650
+ 23655 1343
= 132 23656
imp 23657 89
all 23658
imp 23659 89
imp 23660 89
imp 23654 23661
imp 23662 89
* 23648 5
s 23664
= 9888 23665
imp 23666 89
all 23667
imp 23668 89
* 1 23665
+ 23670 1329
= 17 23671
imp 23672 89
all 23673
imp 23674 89
imp 23675 89
imp 23669 23676
imp 23677 89
imp 23678 89
imp 23663 23679
imp 23680 89
imp 23681 89
imp 23646 23682
imp 23683 89
imp 23684 89
imp 1261 23685
imp 23686 89
imp 23687 89
imp 1249 23688
imp 23689 89
imp 23690 89
all 23691
imp 23692 89
imp 23693 89
all 23694
imp 23695 89
imp 23696 89
all 23697
imp 23698 89
imp 23699 89
all 23700
imp 23701 89
= 398 1242
imp 23703 89
all 23704
imp 23705 89
imp 23706 89
imp 1240 23707
imp 23708 89
= 1263 1276
imp 23710 89
all 23711
imp 23712 89
imp 23713 89
imp 1274 23714
imp 23715 89
= 1263 1306
imp 23717 89
all 23718
imp 23719 89
imp 23720 89
imp 1304 23721
imp 23722 89
imp 23723 5837
imp 1298 23724
imp 23716 23725
imp 23574 23726
all 23727
all 23728
all 23729
all 23730
all 23731
= 398 23589
imp 23733 89
all 23734
imp 23735 89
imp 23736 89
imp 23587 23737
imp 23738 89
imp 23739 23612
imp 23740 89
imp 23741 89
imp 23732 23742
imp 23743 89
imp 23744 89
imp 1261 23745
imp 23746 89
imp 23747 89
imp 23709 23748
imp 23749 89
imp 23750 89
all 23751
imp 23752 89
imp 23753 89
all 23754
imp 23755 89
imp 23756 89
all 23757
imp 23758 89
spec 23700 117 3375
s 6022
= 1061 23761
imp 23762 89
all 23763
imp 23764 89
* 1 23761
+ 23766 51
= 353 23767
imp 23768 89
all 23769
imp 23770 89
imp 23771 89
imp 23765 23772
imp 23773 89
* 231 570
s 23775
= 229 23776
imp 23777 89
all 23778
imp 23779 89
* 1 23776
+ 23781 132
= 667 23782
imp 23783 89
all 23784
imp 23785 89
imp 23786 89
imp 23780 23787
imp 23788 89
* 602 570
s 23790
= 174 23791
imp 23792 89
all 23793
imp 23794 89
* 1 23791
+ 23796 17
= 667 23797
imp 23798 89
all 23799
imp 23800 89
imp 23801 89
imp 23795 23802
imp 23803 89
imp 23804 4902
imp 1298 23805
imp 23789 23806
imp 23463 23807
all 23808
all 23809
all 23810
all 23811
all 23812
* 23470 230
s 23814
= 9770 23815
imp 23816 89
all 23817
imp 23818 89
* 1 23815
+ 23820 1263
= 353 23821
imp 23822 89
all 23823
imp 23824 89
imp 23825 89
imp 23819 23826
imp 23827 89
imp 23828 23501
imp 23829 89
imp 23830 89
imp 23813 23831
imp 23832 89
imp 23833 89
imp 1261 23834
imp 23835 89
imp 23836 89
imp 23774 23837
imp 23838 89
imp 23839 89
all 23840
imp 23841 89
imp 23842 89
all 23843
imp 23844 89
spec 23757 17 3375
s 21682
= 1061 23847
imp 23848 89
all 23849
imp 23850 89
* 1 23847
+ 23852 51
= 230 23853
imp 23854 89
all 23855
imp 23856 89
imp 23857 89
imp 23851 23858
imp 23859 89
= 117 1254
imp 23861 89
all 23862
imp 23863 89
imp 23864 89
imp 1253 23865
imp 23866 89
* 231 402
s 23868
= 229 23869
imp 23870 89
all 23871
imp 23872 89
* 1 23869
+ 23874 132
= 570 23875
imp 23876 89
all 23877
imp 23878 89
imp 23879 89
imp 23873 23880
imp 23881 89
= 395 1291
imp 23883 89
all 23884
imp 23885 89
imp 23886 89
imp 1289 23887
imp 23888 89
* 602 402
s 23890
= 174 23891
imp 23892 89
all 23893
imp 23894 89
* 1 23891
+ 23896 17
= 570 23897
imp 23898 89
all 23899
imp 23900 89
imp 23901 89
imp 23895 23902
imp 23903 89
= 395 1321
imp 23905 89
all 23906
imp 23907 89
imp 23908 89
imp 1319 23909
imp 23910 89
imp 23911 4777
imp 23904 23912
imp 23889 23913
imp 23882 23914
imp 23397 23915
all 23916
all 23917
all 23918
all 23919
all 23920
* 23404 132
s 23922
= 7913 23923
imp 23924 89
all 23925
imp 23926 89
* 1 23923
+ 23928 667
= 230 23929
imp 23930 89
all 23931
imp 23932 89
imp 23933 89
imp 23927 23934
imp 23935 89
= 117 23427
imp 23937 89
all 23938
imp 23939 89
imp 23940 89
imp 23425 23941
imp 23942 89
imp 23943 89
imp 23936 23944
imp 23945 89
imp 23946 89
imp 23921 23947
imp 23948 89
imp 23949 89
imp 23867 23950
imp 23951 89
imp 23952 89
imp 23860 23953
imp 23954 89
imp 23955 89
all 23956
imp 23957 89
spec 23843 5 3375
spec 23956 1 3375
s 14773
= 1061 23961
imp 23962 89
all 23963
imp 23964 89
* 1 23961
+ 23966 51
= 395 23967
imp 23968 89
all 23969
imp 23970 89
imp 23971 89
imp 23965 23972
imp 23973 89
= 352 6783
imp 23975 89
all 23976
imp 23977 89
= 352 1944
imp 23979 89
all 23980
imp 23981 89
s 14809
= 7 23983
imp 23984 89
all 23985
imp 23986 89
* 1 23983
+ 23988 5
= 402 23989
imp 23990 89
all 23991
imp 23992 89
imp 23993 89
imp 23987 23994
imp 23995 89
= 7 23847
imp 23997 89
all 23998
imp 23999 89
+ 23852 5
= 230 24001
imp 24002 89
all 24003
imp 24004 89
imp 24005 89
imp 24000 24006
imp 24007 89
imp 23996 24008
imp 23982 24009
= 7 2393
imp 24011 89
all 24012
imp 24013 89
* 1 2393
+ 24015 5
= 353 24016
imp 24017 89
all 24018
imp 24019 89
imp 24020 89
imp 24014 24021
imp 24022 89
imp 23352 24023
imp 23528 24024
all 24025
spec 24026 0 3375
spec 24010 51 24027
spec 513 1263 3375
mp 23978 24028 24029
mp 23974 24030 3375
mp 1249 3375 24031
= 352 23761
imp 24033 89
all 24034
imp 24035 89
+ 23766 0
= 353 24037
imp 24038 89
all 24039
imp 24040 89
imp 24041 89
imp 24036 24042
imp 24043 89
s 6024
= 7 24045
imp 24046 89
all 24047
imp 24048 89
* 1 24045
+ 24050 5
= 398 24051
imp 24052 89
all 24053
imp 24054 89
imp 24055 89
imp 24049 24056
imp 24057 89
s 19730
= 7 24059
imp 24060 89
all 24061
imp 24062 89
* 1 24059
+ 24064 5
= 117 24065
imp 24066 89
all 24067
imp 24068 89
imp 24069 89
imp 24063 24070
imp 24071 89
imp 24058 24072
imp 23982 24073
spec 23530 0 3375
spec 24074 0 24075
mp 23978 24076 24029
mp 24044 24077 3375
mp 1261 3375 24078
= 132 2985
imp 24080 89
= 7 23791
imp 24082 89
all 24083
imp 24084 89
+ 23796 5
= 667 24086
imp 24087 89
all 24088
imp 24089 89
imp 24090 89
imp 24085 24091
imp 24092 89
* 602 1263
s 24094
= 174 24095
imp 24096 89
all 24097
imp 24098 89
* 1 24095
+ 24100 17
= 1329 24101
imp 24102 89
all 24103
imp 24104 89
imp 24105 89
imp 24099 24106
imp 24107 89
= 358 23776
imp 24109 89
all 24110
imp 24111 89
+ 23781 117
= 667 24113
imp 24114 89
all 24115
imp 24116 89
imp 24117 89
imp 24112 24118
imp 24119 89
* 231 1263
s 24121
= 229 24122
imp 24123 89
all 24124
imp 24125 89
* 1 24122
+ 24127 132
= 1329 24128
imp 24129 89
all 24130
imp 24131 89
imp 24132 89
imp 24126 24133
imp 24134 89
= 1382 2928
imp 24136 89
all 24137
imp 24138 89
* 699 1329
s 24140
= 1262 24141
imp 24142 89
all 24143
imp 24144 89
* 1 24141
+ 24146 230
= 1343 24147
imp 24148 89
all 24149
imp 24150 89
imp 24151 89
imp 24145 24152
imp 24153 89
* 699 667
s 24155
= 229 24156
imp 24157 89
all 24158
imp 24159 89
* 1 24156
+ 24161 132
= 1263 24162
imp 24163 89
all 24164
imp 24165 89
imp 24166 89
imp 24160 24167
imp 24168 89
s 699
* 24170 1329
s 24171
= 358 24172
imp 24173 89
all 24174
imp 24175 89
* 1 24172
+ 24177 117
= 1343 24178
imp 24179 89
all 24180
imp 24181 89
imp 24182 89
imp 24176 24183
imp 24184 89
* 24170 667
s 24186
= 7 24187
imp 24188 89
all 24189
imp 24190 89
* 1 24187
+ 24192 5
= 1263 24193
imp 24194 89
all 24195
imp 24196 89
imp 24197 89
imp 24191 24198
imp 24199 89
= 358 4613
imp 24201 89
all 24202
imp 24203 89
imp 24204 4748
imp 24205 89
+ 11663 4752
= 24207 12178
imp 24208 89
all 24209
imp 24210 89
imp 24211 89
all 24212
imp 24213 89
+ 11673 4752
= 24215 4764
imp 24216 89
all 24217
imp 24218 89
imp 24219 89
all 24220
imp 24221 89
imp 24222 89
imp 24214 24223
imp 24224 89
imp 24225 89
imp 24206 24226
imp 24227 89
imp 24200 24228
imp 24185 24229
imp 24169 24230
imp 24154 24231
imp 24139 24232
= 1899 4613
imp 24234 89
all 24235
imp 24236 89
* 561 1343
s 24238
= 1382 24239
imp 24240 89
all 24241
imp 24242 89
* 1 24239
+ 24244 353
= 1442 24245
imp 24246 89
all 24247
imp 24248 89
imp 24249 89
imp 24243 24250
imp 24251 89
* 561 1263
s 24253
= 1262 24254
imp 24255 89
all 24256
imp 24257 89
* 1 24254
+ 24259 230
= 1329 24260
imp 24261 89
all 24262
imp 24263 89
imp 24264 89
imp 24258 24265
imp 24266 89
* 1383 1343
s 24268
= 174 24269
imp 24270 89
all 24271
imp 24272 89
* 1 24269
+ 24274 17
= 1442 24275
imp 24276 89
all 24277
imp 24278 89
imp 24279 89
imp 24273 24280
imp 24281 89
* 1383 1263
s 24283
= 7 24284
imp 24285 89
all 24286
imp 24287 89
* 1 24284
+ 24289 5
= 1329 24290
imp 24291 89
all 24292
imp 24293 89
imp 24294 89
imp 24288 24295
imp 24296 89
+ 1830 4876
= 24298 4879
imp 24299 89
all 24300
imp 24301 89
imp 24302 89
all 24303
imp 24304 89
+ 1842 4876
= 24306 4888
imp 24307 89
all 24308
imp 24309 89
imp 24310 89
all 24311
imp 24312 89
imp 24313 89
imp 24305 24314
imp 24315 89
imp 24316 89
imp 4874 24317
imp 24318 89
imp 24297 24319
imp 24282 24320
imp 24267 24321
imp 24252 24322
imp 24237 24323
all 24324
= 1886 4751
imp 24326 89
all 24327
imp 24328 89
* 1885 1442
s 24330
= 1899 24331
imp 24332 89
all 24333
imp 24334 89
* 1 24331
+ 24336 398
= 1454 24337
imp 24338 89
all 24339
imp 24340 89
imp 24341 89
imp 24335 24342
imp 24343 89
* 1885 1329
s 24345
= 358 24346
imp 24347 89
all 24348
imp 24349 89
* 1 24346
+ 24351 117
= 1343 24352
imp 24353 89
all 24354
imp 24355 89
imp 24356 89
imp 24350 24357
imp 24358 89
* 3428 1442
s 24360
= 174 24361
imp 24362 89
all 24363
imp 24364 89
* 1 24361
+ 24366 17
= 1454 24367
imp 24368 89
all 24369
imp 24370 89
imp 24371 89
imp 24365 24372
imp 24373 89
* 3428 1329
s 24375
= 7 24376
imp 24377 89
all 24378
imp 24379 89
* 1 24376
+ 24381 5
= 1343 24382
imp 24383 89
all 24384
imp 24385 89
imp 24386 89
imp 24380 24387
imp 24388 89
+ 22798 5811
= 24390 5814
imp 24391 89
all 24392
imp 24393 89
imp 24394 89
all 24395
imp 24396 89
+ 22807 5811
= 24398 5823
imp 24399 89
all 24400
imp 24401 89
imp 24402 89
all 24403
imp 24404 89
imp 24405 89
imp 24397 24406
imp 24407 89
imp 24408 89
imp 5809 24409
imp 24410 89
imp 24389 24411
imp 24374 24412
imp 24359 24413
imp 24344 24414
imp 24329 24415
all 24416
all 24417
= 7086 4875
imp 24419 89
all 24420
imp 24421 89
* 1491 1454
s 24423
= 229 24424
imp 24425 89
all 24426
imp 24427 89
* 1 24424
+ 24429 132
= 2985 24430
imp 24431 89
all 24432
imp 24433 89
imp 24434 89
imp 24428 24435
imp 24436 89
* 1491 1343
s 24438
= 358 24439
imp 24440 89
all 24441
imp 24442 89
* 1 24439
+ 24444 117
= 1442 24445
imp 24446 89
all 24447
imp 24448 89
imp 24449 89
imp 24443 24450
imp 24451 89
* 1955 1454
s 24453
= 174 24454
imp 24455 89
all 24456
imp 24457 89
* 1 24454
+ 24459 17
= 2985 24460
imp 24461 89
all 24462
imp 24463 89
imp 24464 89
imp 24458 24465
imp 24466 89
* 1955 1343
s 24468
= 7 24469
imp 24470 89
all 24471
imp 24472 89
* 1 24469
+ 24474 5
= 1442 24475
imp 24476 89
all 24477
imp 24478 89
imp 24479 89
imp 24473 24480
imp 24481 89
imp 24482 7009
imp 24467 24483
imp 24452 24484
imp 24437 24485
imp 24422 24486
all 24487
all 24488
all 24489
= 1262 5810
imp 24491 89
all 24492
imp 24493 89
* 231 2985
s 24495
= 229 24496
imp 24497 89
all 24498
imp 24499 89
* 1 24496
+ 24501 132
= 2916 24502
imp 24503 89
all 24504
imp 24505 89
imp 24506 89
imp 24500 24507
imp 24508 89
* 231 1442
s 24510
= 358 24511
imp 24512 89
all 24513
imp 24514 89
* 1 24511
+ 24516 117
= 1454 24517
imp 24518 89
all 24519
imp 24520 89
imp 24521 89
imp 24515 24522
imp 24523 89
* 602 2985
s 24525
= 174 24526
imp 24527 89
all 24528
imp 24529 89
* 1 24526
+ 24531 17
= 2916 24532
imp 24533 89
all 24534
imp 24535 89
imp 24536 89
imp 24530 24537
imp 24538 89
* 602 1442
s 24540
= 7 24541
imp 24542 89
all 24543
imp 24544 89
* 1 24541
+ 24546 5
= 1454 24547
imp 24548 89
all 24549
imp 24550 89
imp 24551 89
imp 24545 24552
imp 24553 89
imp 24554 7233
imp 24539 24555
imp 24524 24556
imp 24509 24557
imp 24494 24558
all 24559
all 24560
all 24561
all 24562
spec 24563 132 3375
spec 24490 117 24564
spec 24418 17 24565
spec 24325 5 24566
spec 24233 1 24567
mp 9763 24568 3375
= 174 23459
imp 24570 89
all 24571
imp 24572 89
* 173 1343
s 24574
= 7 24575
imp 24576 89
all 24577
imp 24578 89
* 1 24575
+ 24580 5
= 1442 24581
imp 24582 89
all 24583
imp 24584 89
imp 24585 89
imp 24579 24586
imp 24587 89
* 173 570
s 24589
= 7 24590
imp 24591 89
all 24592
imp 24593 89
* 1 24590
+ 24595 5
= 667 24596
imp 24597 89
all 24598
imp 24599 89
imp 24600 89
imp 24594 24601
imp 24602 89
imp 24588 24603
imp 24573 24604
all 24605
all 24606
= 174 23570
imp 24608 89
all 24609
imp 24610 89
* 173 1442
s 24612
= 7 24613
imp 24614 89
all 24615
imp 24616 89
* 1 24613
+ 24618 5
= 1454 24619
imp 24620 89
all 24621
imp 24622 89
imp 24623 89
imp 24617 24624
imp 24625 89
* 173 667
s 24627
= 7 24628
imp 24629 89
all 24630
imp 24631 89
* 1 24628
+ 24633 5
= 1263 24634
imp 24635 89
all 24636
imp 24637 89
imp 24638 89
imp 24632 24639
imp 24640 89
imp 24626 24641
imp 24611 24642
all 24643
all 24644
= 1382 23393
imp 24646 89
all 24647
imp 24648 89
* 699 402
s 24650
= 7 24651
imp 24652 89
all 24653
imp 24654 89
* 1 24651
+ 24656 5
= 570 24657
imp 24658 89
all 24659
imp 24660 89
imp 24661 89
imp 24655 24662
imp 24663 89
= 7 24141
imp 24665 89
all 24666
imp 24667 89
+ 24146 5
= 1343 24669
imp 24670 89
all 24671
imp 24672 89
imp 24673 89
imp 24668 24674
imp 24675 89
imp 24664 24676
imp 24649 24677
imp 24645 24678
= 174 23636
imp 24680 89
all 24681
imp 24682 89
* 173 1454
s 24684
= 7 24685
imp 24686 89
all 24687
imp 24688 89
* 1 24685
+ 24690 5
= 2985 24691
imp 24692 89
all 24693
imp 24694 89
imp 24695 89
imp 24689 24696
imp 24697 89
* 173 1263
s 24699
= 7 24700
imp 24701 89
all 24702
imp 24703 89
* 1 24700
+ 24705 5
= 1329 24706
imp 24707 89
all 24708
imp 24709 89
imp 24710 89
imp 24704 24711
imp 24712 89
imp 24698 24713
imp 24683 24714
all 24715
all 24716
imp 24603 24588
imp 24573 24718
imp 24717 24719
all 24720
* 173 2985
s 24722
= 7 24723
imp 24724 89
all 24725
imp 24726 89
* 1 24723
+ 24728 5
= 2916 24729
imp 24730 89
all 24731
imp 24732 89
imp 24733 89
imp 24727 24734
imp 24735 89
* 173 1329
s 24737
= 7 24738
imp 24739 89
all 24740
imp 24741 89
* 1 24738
+ 24743 5
= 1343 24744
imp 24745 89
all 24746
imp 24747 89
imp 24748 89
imp 24742 24749
imp 24750 89
imp 24736 24751
imp 745 24752
all 24753
all 24754
imp 24641 24626
imp 1803 24756
imp 24755 24757
all 24758
all 24759
* 173 2916
s 24761
= 7 24762
imp 24763 89
all 24764
imp 24765 89
* 1 24762
+ 24767 5
= 2928 24768
imp 24769 89
all 24770
imp 24771 89
imp 24772 89
imp 24766 24773
imp 24774 89
= 1442 2504
imp 24776 89
all 24777
imp 24778 89
imp 24779 89
imp 2502 24780
imp 24781 89
imp 24775 24782
imp 745 24783
all 24784
all 24785
= 1329 2552
imp 24787 89
all 24788
imp 24789 89
imp 24790 89
imp 2550 24791
imp 24792 89
imp 24793 24698
imp 1803 24794
imp 24786 24795
all 24796
all 24797
all 24798
* 173 2928
s 24800
= 7 24801
imp 24802 89
all 24803
imp 24804 89
* 1 24801
+ 24806 5
= 4613 24807
imp 24808 89
all 24809
imp 24810 89
imp 24811 89
imp 24805 24812
imp 24813 89
imp 24814 2511
imp 745 24815
all 24816
all 24817
imp 2645 24736
imp 1803 24819
imp 24818 24820
all 24821
all 24822
all 24823
all 24824
= 4751 2627
imp 24826 89
all 24827
imp 24828 89
imp 24829 89
imp 2625 24830
imp 24831 89
imp 24832 2511
imp 745 24833
all 24834
all 24835
= 2928 2504
imp 24837 89
all 24838
imp 24839 89
imp 24840 89
imp 2502 24841
imp 24842 89
imp 2645 24843
imp 1803 24844
imp 24836 24845
all 24846
all 24847
all 24848
all 24849
all 24850
spec 2654 1263 3375
spec 24851 667 24852
spec 24825 395 24853
spec 24799 398 24854
spec 24760 12853 24855
spec 24721 132 24856
spec 24679 117 24857
mp 24607 24858 3375
+ 2916 1
= 24860 22909
imp 24861 89
all 24862
imp 24863 89
+ 2928 1
= 24865 5
imp 24866 89
all 24867
imp 24868 89
= 1382 5
imp 24870 89
all 24871
imp 24872 89
imp 24869 24873
imp 24139 24874
= 1899 17
imp 24876 89
all 24877
imp 24878 89
= 1899 5
imp 24880 89
all 24881
imp 24882 89
imp 113 24883
imp 24879 24884
all 24885
spec 130 228 3375
spec 24886 2985 24887
spec 24875 12853 24888
mp 9763 24889 3375
spec 107 2985 3375
mp 24864 24890 24891
mp 22913 24859 24892
mp 1283 24893 3375
mp 24135 24569 24894
imp 24713 2634
imp 24573 24896
all 24897
all 24898
imp 24751 23352
imp 24611 24900
all 24901
all 24902
* 699 398
s 24904
= 7 24905
imp 24906 89
all 24907
imp 24908 89
* 1 24905
+ 24910 5
= 395 24911
imp 24912 89
all 24913
imp 24914 89
imp 24915 89
imp 24909 24916
imp 24917 89
= 7 24156
imp 24919 89
all 24920
imp 24921 89
+ 24161 5
= 1263 24923
imp 24924 89
all 24925
imp 24926 89
imp 24927 89
imp 24922 24928
imp 24929 89
imp 24918 24930
imp 24649 24931
imp 24903 24932
imp 24683 24604
all 24934
all 24935
imp 2634 24713
imp 24573 24937
imp 24936 24938
all 24939
imp 745 24642
all 24941
all 24942
imp 23352 24751
imp 1803 24944
imp 24943 24945
all 24946
all 24947
= 1329 2504
imp 24949 89
all 24950
imp 24951 89
imp 24952 89
imp 2502 24953
imp 24954 89
imp 24698 24955
imp 745 24956
all 24957
all 24958
= 667 2552
imp 24960 89
all 24961
imp 24962 89
imp 24963 89
imp 2550 24964
imp 24965 89
imp 24966 24588
imp 1803 24967
imp 24959 24968
all 24969
all 24970
all 24971
imp 24736 2511
imp 745 24973
all 24974
all 24975
imp 2645 24626
imp 1803 24977
imp 24976 24978
all 24979
all 24980
all 24981
all 24982
= 2928 2627
imp 24984 89
all 24985
imp 24986 89
imp 24987 89
imp 2625 24988
imp 24989 89
imp 24990 2511
imp 745 24991
all 24992
all 24993
= 2985 2504
imp 24995 89
all 24996
imp 24997 89
imp 24998 89
imp 2502 24999
imp 25000 89
imp 2645 25001
imp 1803 25002
imp 24994 25003
all 25004
all 25005
all 25006
all 25007
all 25008
spec 2654 570 3375
spec 25009 402 25010
spec 24983 353 25011
spec 24972 230 25012
spec 24948 12853 25013
spec 24940 132 25014
spec 24933 17 25015
mp 24899 25016 3375
mp 22913 25017 24892
mp 1298 25018 3375
mp 24120 24895 25019
+ 602 1
= 25021 22909
imp 25022 89
all 25023
imp 25024 89
+ 24170 1
= 25026 23393
imp 25027 89
all 25028
imp 25029 89
* 24170 402
s 25031
= 7 25032
imp 25033 89
all 25034
imp 25035 89
* 1 25032
+ 25037 5
= 570 25038
imp 25039 89
all 25040
imp 25041 89
imp 25042 89
imp 25036 25043
imp 25044 89
= 7 24172
imp 25046 89
all 25047
imp 25048 89
+ 24177 5
= 1343 25050
imp 25051 89
all 25052
imp 25053 89
imp 25054 89
imp 25049 25055
imp 25056 89
imp 25045 25057
imp 25030 25058
imp 24645 25059
spec 24721 228 24856
spec 25060 5 25061
mp 24607 25062 3375
= 25026 6
imp 25064 89
all 25065
imp 25066 89
imp 24873 25067
spec 180 228 3375
spec 25068 2985 25069
mp 9763 25070 3375
mp 25025 25063 25071
mp 1313 25072 3375
mp 24108 25020 25073
* 24170 398
s 25075
= 7 25076
imp 25077 89
all 25078
imp 25079 89
* 1 25076
+ 25081 5
= 395 25082
imp 25083 89
all 25084
imp 25085 89
imp 25086 89
imp 25080 25087
imp 25088 89
imp 25089 24200
imp 25030 25090
imp 24903 25091
spec 24940 228 25014
spec 25092 1 25093
mp 24899 25094 3375
mp 25025 25095 25071
mp 1328 25096 3375
mp 24093 25074 25097
intro 25098
= 19717 2916
imp 25100 89
all 25101
imp 25102 89
= 6029 5
imp 25104 89
all 25105
imp 25106 89
imp 9755 24873
imp 25107 25108
spec 215 132 3375
spec 25109 2985 25110
= 1382 6
imp 25112 89
all 25113
imp 25114 89
imp 25115 25107
spec 2342 132 3375
spec 25116 2985 25117
mp 22913 25118 3375
mp 25103 25111 25119
mp 24081 25120 3375
mp 9763 25099 25121
mp 4639 3375 25122
intro 25123
= 23647 1315
imp 25125 89
all 25126
imp 25127 89
+ 1320 1343
= 398 25129
imp 25130 89
all 25131
imp 25132 89
imp 25133 89
imp 25128 25134
imp 25135 89
= 174 25076
imp 25137 89
all 25138
imp 25139 89
+ 25081 17
= 395 25141
imp 25142 89
all 25143
imp 25144 89
imp 25145 89
imp 25140 25146
imp 25147 89
imp 25089 109
imp 25148 25149
* 1383 395
s 25151
= 174 25152
imp 25153 89
all 25154
imp 25155 89
* 1 25152
+ 25157 17
= 402 25158
imp 25159 89
all 25160
imp 25161 89
imp 25162 89
imp 25156 25163
imp 25164 89
= 7 25152
imp 25166 89
all 25167
imp 25168 89
+ 25157 5
= 402 25170
imp 25171 89
all 25172
imp 25173 89
imp 25174 89
imp 25169 25175
imp 25176 89
imp 25177 109
imp 25165 25178
all 25179
* 251 402
s 25181
= 174 25182
imp 25183 89
all 25184
imp 25185 89
* 1 25182
+ 25187 17
= 570 25188
imp 25189 89
all 25190
imp 25191 89
imp 25192 89
imp 25186 25193
imp 25194 89
= 7 25182
imp 25196 89
all 25197
imp 25198 89
+ 25187 5
= 570 25200
imp 25201 89
all 25202
imp 25203 89
imp 25204 89
imp 25199 25205
imp 25206 89
imp 25207 109
imp 25195 25208
all 25209
all 25210
= 667 319
imp 25212 89
all 25213
imp 25214 89
imp 25215 89
imp 317 25216
imp 25217 89
= 667 331
imp 25219 89
all 25220
imp 25221 89
imp 25222 89
imp 330 25223
imp 25224 89
imp 25225 109
imp 25218 25226
all 25227
all 25228
all 25229
spec 344 353 3375
spec 25230 230 25231
spec 25211 228 25232
spec 25180 1 25233
spec 25150 1329 25234
mp 1328 25235 3375
+ 7158 1
s 6
* 25238 398
s 25239
= 25237 25240
imp 25241 89
all 25242
imp 25243 89
* 1 25240
+ 25245 1442
= 395 25246
imp 25247 89
all 25248
imp 25249 89
imp 25250 89
imp 25244 25251
imp 25252 89
= 1 230
refl 132
law 25255
subst 25254 132 2985 3375 25256
subst 25253 2985 132 25257 3375
mp 25136 25236 25258
subst 16961 1 1329 25259 16969
= 25237 4613
imp 25261 89
all 25262
imp 25263 89
imp 25264 89
imp 4747 25265
imp 25266 89
= 24207 4764
imp 25268 89
all 25269
imp 25270 89
imp 25271 89
all 25272
imp 25273 89
+ 1454 4754
= 24215 25275
imp 25276 89
all 25277
imp 25278 89
imp 25279 89
all 25280
imp 25281 89
imp 25282 89
imp 25274 25283
imp 25284 89
imp 25285 89
imp 25267 25286
imp 25287 89
= 25237 1300
imp 25289 89
all 25290
imp 25291 89
+ 1305 1442
= 402 25293
imp 25294 89
all 25295
imp 25296 89
imp 25297 89
imp 25292 25298
imp 25299 89
= 358 25032
imp 25301 89
all 25302
imp 25303 89
+ 25037 117
= 570 25305
imp 25306 89
all 25307
imp 25308 89
imp 25309 89
imp 25304 25310
imp 25311 89
imp 25045 982
imp 25312 25313
* 1383 570
s 25315
= 174 25316
imp 25317 89
all 25318
imp 25319 89
* 1 25316
+ 25321 17
= 667 25322
imp 25323 89
all 25324
imp 25325 89
imp 25326 89
imp 25320 25327
imp 25328 89
= 7 25316
imp 25330 89
all 25331
imp 25332 89
+ 25321 5
= 667 25334
imp 25335 89
all 25336
imp 25337 89
imp 25338 89
imp 25333 25339
imp 25340 89
imp 25341 109
imp 25329 25342
all 25343
* 251 667
s 25345
= 174 25346
imp 25347 89
all 25348
imp 25349 89
* 1 25346
+ 25351 17
= 1263 25352
imp 25353 89
all 25354
imp 25355 89
imp 25356 89
imp 25350 25357
imp 25358 89
= 7 25346
imp 25360 89
all 25361
imp 25362 89
+ 25351 5
= 1263 25364
imp 25365 89
all 25366
imp 25367 89
imp 25368 89
imp 25363 25369
imp 25370 89
imp 25371 109
imp 25359 25372
all 25373
all 25374
= 1329 319
imp 25376 89
all 25377
imp 25378 89
imp 25379 89
imp 317 25380
imp 25381 89
= 1329 331
imp 25383 89
all 25384
imp 25385 89
imp 25386 89
imp 330 25387
imp 25388 89
imp 25389 109
imp 25382 25390
all 25391
all 25392
all 25393
spec 344 395 3375
spec 25394 398 25395
spec 25375 228 25396
spec 25344 5 25397
spec 25314 1343 25398
mp 1313 25399 3375
+ 7369 1
* 25238 402
s 25402
= 25401 25403
imp 25404 89
all 25405
imp 25406 89
* 1 25403
+ 25408 1454
= 570 25409
imp 25410 89
all 25411
imp 25412 89
imp 25413 89
imp 25407 25414
imp 25415 89
subst 25416 2985 132 25257 3375
mp 25300 25400 25417
subst 1020 5 1343 25418 4267
= 25401 4613
imp 25420 89
all 25421
imp 25422 89
imp 25423 25265
imp 25424 89
+ 1841 1553
+ 25426 4752
+ 2985 4754
= 25427 25428
imp 25429 89
all 25430
imp 25431 89
imp 25432 89
all 25433
imp 25434 89
+ 353 1565
+ 25436 4752
= 25437 25275
imp 25438 89
all 25439
imp 25440 89
imp 25441 89
all 25442
imp 25443 89
imp 25444 89
imp 25435 25445
imp 25446 89
imp 25447 89
imp 25425 25448
imp 25449 89
= 25401 1285
imp 25451 89
all 25452
imp 25453 89
+ 1290 1454
= 398 25455
imp 25456 89
all 25457
imp 25458 89
imp 25459 89
imp 25454 25460
imp 25461 89
= 229 24905
imp 25463 89
all 25464
imp 25465 89
+ 24910 132
= 395 25467
imp 25468 89
all 25469
imp 25470 89
imp 25471 89
imp 25466 25472
imp 25473 89
= 117 1
imp 24918 25475
imp 25474 25476
* 561 395
s 25478
= 174 25479
imp 25480 89
all 25481
imp 25482 89
* 1 25479
+ 25484 17
= 402 25485
imp 25486 89
all 25487
imp 25488 89
imp 25489 89
imp 25483 25490
imp 25491 89
= 7 25479
imp 25493 89
all 25494
imp 25495 89
+ 25484 5
= 402 25497
imp 25498 89
all 25499
imp 25500 89
imp 25501 89
imp 25496 25502
imp 25503 89
imp 25504 109
imp 25492 25505
all 25506
spec 25211 132 25232
spec 25507 17 25508
spec 25477 1442 25509
mp 1298 25510 3375
+ 12853 1
* 6 398
s 25513
= 25512 25514
imp 25515 89
all 25516
imp 25517 89
* 1 25514
+ 25519 2985
= 395 25520
imp 25521 89
all 25522
imp 25523 89
imp 25524 89
imp 25518 25525
imp 25526 89
* 22909 570
s 25528
= 25401 25529
imp 25530 89
all 25531
imp 25532 89
* 1 25529
+ 25534 1454
= 667 25535
imp 25536 89
all 25537
imp 25538 89
imp 25539 89
imp 25533 25540
imp 25541 89
+ 22909 1
= 25543 22909
imp 25544 89
all 25545
imp 25546 89
+ 23393 1
= 25548 23393
imp 25549 89
all 25550
imp 25551 89
* 23393 667
s 25553
= 7 25554
imp 25555 89
all 25556
imp 25557 89
* 1 25554
+ 25559 5
= 1263 25560
imp 25561 89
all 25562
imp 25563 89
imp 25564 89
imp 25558 25565
imp 25566 89
* 23393 398
s 25568
= 7 25569
imp 25570 89
all 25571
imp 25572 89
* 1 25569
+ 25574 5
= 395 25575
imp 25576 89
all 25577
imp 25578 89
imp 25579 89
imp 25573 25580
imp 25581 89
imp 25567 25582
imp 25552 25583
spec 24898 2985 3375
spec 25584 1442 25585
spec 97 12853 3375
mp 25547 25586 25587
mp 25542 25588 3375
subst 25527 2985 132 25257 25589
mp 25462 25511 25590
subst 994 17 1442 25591 9514
* 348 2916
+ 1565 25593
+ 25594 4752
= 25595 25428
imp 25596 89
all 25597
imp 25598 89
imp 25599 89
all 25600
imp 25601 89
* 347 2916
+ 17 25603
+ 25604 4752
= 25605 25275
imp 25606 89
all 25607
imp 25608 89
imp 25609 89
all 25610
imp 25611 89
imp 25612 89
imp 25602 25613
imp 25614 89
imp 25615 89
imp 25425 25616
imp 25617 89
= 25512 1270
imp 25619 89
all 25620
imp 25621 89
+ 1275 2985
= 402 25623
imp 25624 89
all 25625
imp 25626 89
imp 25627 89
imp 25622 25628
imp 25629 89
= 1262 24651
imp 25631 89
all 25632
imp 25633 89
+ 24656 230
= 570 25635
imp 25636 89
all 25637
imp 25638 89
imp 25639 89
imp 25634 25640
imp 25641 89
imp 24664 9574
imp 25642 25643
* 561 570
s 25645
= 174 25646
imp 25647 89
all 25648
imp 25649 89
* 1 25646
+ 25651 17
= 667 25652
imp 25653 89
all 25654
imp 25655 89
imp 25656 89
imp 25650 25657
imp 25658 89
= 7 25646
imp 25660 89
all 25661
imp 25662 89
+ 25651 5
= 667 25664
imp 25665 89
all 25666
imp 25667 89
imp 25668 89
imp 25663 25669
imp 25670 89
imp 25671 109
imp 25659 25672
all 25673
spec 25375 132 25396
spec 25674 117 25675
spec 25644 1454 25676
mp 1283 25677 3375
* 6 402
s 25679
= 25543 25680
imp 25681 89
all 25682
imp 25683 89
* 1 25680
+ 25685 2916
= 570 25686
imp 25687 89
all 25688
imp 25689 89
imp 25690 89
imp 25684 25691
imp 25692 89
* 22909 1263
s 25694
= 25512 25695
imp 25696 89
all 25697
imp 25698 89
* 1 25695
+ 25700 2985
= 1329 25701
imp 25702 89
all 25703
imp 25704 89
imp 25705 89
imp 25699 25706
imp 25707 89
* 23393 1329
s 25709
= 7 25710
imp 25711 89
all 25712
imp 25713 89
* 1 25710
+ 25715 5
= 1343 25716
imp 25717 89
all 25718
imp 25719 89
imp 25720 89
imp 25714 25721
imp 25722 89
* 23393 402
s 25724
= 7 25725
imp 25726 89
all 25727
imp 25728 89
* 1 25725
+ 25730 5
= 570 25731
imp 25732 89
all 25733
imp 25734 89
imp 25735 89
imp 25729 25736
imp 25737 89
imp 25723 25738
imp 25552 25739
spec 24606 2985 3375
spec 25740 1454 25741
mp 25547 25742 25587
mp 25708 25743 3375
subst 25693 2985 132 25257 25744
mp 25630 25678 25745
subst 9540 117 1454 25746 9548
* 348 2985
+ 25603 25748
+ 25749 4614
+ 1454 4616
= 25750 25751
imp 25752 89
all 25753
imp 25754 89
imp 25755 89
all 25756
imp 25757 89
* 347 2985
+ 2916 25759
+ 25760 4614
+ 1442 4616
= 25761 25762
imp 25763 89
all 25764
imp 25765 89
imp 25766 89
all 25767
imp 25768 89
imp 25769 89
imp 25758 25770
imp 25771 89
= 25237 2928
imp 25773 89
all 25774
imp 25775 89
= 23647 2928
imp 25777 89
all 25778
imp 25779 89
imp 25780 89
imp 25776 25781
imp 25782 89
mp 25783 3375 3375
mp 25772 25784 3375
intro 25785
subst 25618 1454 117 25747 25786
subst 25450 1442 17 25592 25787
subst 25288 1343 5 25419 25788
subst 24228 1329 1 25260 25789
mp 4639 3375 25790
intro 25791
mp 24081 25124 25792
intro 25793
dne 25794
intro 25795
intro 25796
intro 25797
intro 25798
intro 25799
gen 25800
gen 25801
gen 25802
gen 25803
gen 25804
mp 22919 3375 25805
mp 23245 3375 3375
mp 23257 25807 3375
intro 25808
mp 23260 25806 25809
intro 25810
mp 23263 24079 25811
intro 25812
mp 23266 24032 25813
intro 25814
mp 23269 23960 25815
intro 25816
mp 23958 23959 25817
intro 25818
mp 23845 23846 25819
intro 25820
mp 23759 23760 25821
intro 25822
intro 25823
mp 23531 3375 3375
intro 25825
intro 25826
mp 23533 3375 25827
intro 25828
dne 25829
mp 23531 25824 25830
intro 25831
mp 23257 3375 3375
intro 25833
intro 25834
mp 23533 3375 25835
intro 25836
dne 25837
mp 23257 25832 25838
intro 25839
mp 23534 25840 3375
mp 23702 3375 25841
intro 25842
gen 25843
mp 23536 3375 25844
intro 25845
dne 25846
mp 23635 3375 25847
intro 25848
gen 25849
mp 23539 23569 25850
intro 25851
dne 25852
intro 25853
mp 23300 3375 3375
intro 25855
intro 25856
mp 23302 3375 25857
intro 25858
dne 25859
mp 23300 25854 25860
intro 25861
mp 23293 3375 3375
intro 25863
intro 25864
mp 23302 3375 25865
intro 25866
dne 25867
mp 23293 25862 25868
intro 25869
mp 23303 25870 3375
mp 23524 3375 25871
intro 25872
gen 25873
mp 23305 3375 25874
intro 25875
dne 25876
mp 23458 3375 25877
intro 25878
gen 25879
mp 23308 23392 25880
intro 25881
dne 25882
intro 25883
mp 1911 3375 3375
intro 25885
intro 25886
mp 1913 3375 25887
intro 25888
dne 25889
mp 1911 25884 25890
intro 25891
mp 1898 3375 3375
intro 25893
intro 25894
mp 1913 3375 25895
intro 25896
dne 25897
mp 1898 25892 25898
intro 25899
mp 1914 3375 3375
intro 25901
intro 25902
mp 1916 3375 25903
intro 25904
dne 25905
mp 1914 25900 25906
intro 25907
mp 1490 3375 3375
intro 25909
intro 25910
mp 1916 3375 25911
intro 25912
dne 25913
mp 1490 25908 25914
intro 25915
mp 1917 3375 3375
intro 25917
intro 25918
mp 1919 3375 25919
intro 25920
dne 25921
mp 1917 25916 25922
intro 25923
mp 1261 3375 3375
intro 25925
intro 25926
mp 1919 3375 25927
intro 25928
dne 25929
mp 1261 25924 25930
intro 25931
mp 1920 3375 3375
intro 25933
intro 25934
mp 1922 3375 25935
intro 25936
dne 25937
mp 1920 25932 25938
intro 25939
mp 1249 3375 3375
intro 25941
intro 25942
mp 1922 3375 25943
intro 25944
dne 25945
mp 1249 25940 25946
intro 25947
mp 1923 25948 3375
mp 23281 3375 25949
intro 25950
gen 25951
mp 1925 3375 25952
intro 25953
dne 25954
mp 23233 3375 25955
intro 25956
gen 25957
mp 1928 3375 25958
intro 25959
dne 25960
mp 23185 3375 25961
intro 25962
gen 25963
mp 1931 3375 25964
intro 25965
dne 25966
mp 23137 3375 25967
intro 25968
gen 25969
mp 1934 3375 25970
intro 25971
dne 25972
intro 25973
intro 25974
intro 25975
gen 25976
gen 25977
gen 25978
gen 25979
gen 25980
gen 25981
mp 2664 23101 25982
intro 25983
* 251 398
s 25985
= 7 25986
imp 25987 89
all 25988
imp 25989 89
* 1 25986
+ 25991 5
= 395 25992
imp 25993 89
all 25994
imp 25995 89
imp 25996 89
imp 25990 25997
imp 25998 89
imp 25999 89
all 26000
imp 2634 89
all 26002
imp 26003 89
= 570 290
imp 26005 89
all 26006
imp 26007 89
imp 26008 89
imp 288 26009
imp 26010 89
imp 26011 89
all 26012
imp 26013 89
all 26014
spec 536 353 3375
spec 26015 230 26016
spec 26004 5 26017
= 174 25986
imp 26019 89
all 26020
imp 26021 89
+ 25991 17
= 395 26023
imp 26024 89
all 26025
imp 26026 89
imp 26027 89
imp 26022 26028
imp 26029 89
* 228 395
s 26031
= 7 26032
imp 26033 89
all 26034
imp 26035 89
* 1 26032
+ 26037 5
= 402 26038
imp 26039 89
all 26040
imp 26041 89
imp 26042 89
imp 26036 26043
imp 26044 89
= 174 2396
imp 26046 89
all 26047
imp 26048 89
* 1 2396
+ 26050 17
= 353 26051
imp 26052 89
all 26053
imp 26054 89
imp 26055 89
imp 26049 26056
imp 26057 89
= 7 2396
imp 26059 89
all 26060
imp 26061 89
+ 26050 5
= 353 26063
imp 26064 89
all 26065
imp 26066 89
imp 26067 89
imp 26062 26068
imp 26069 89
* 228 353
s 26071
= 174 26072
imp 26073 89
all 26074
imp 26075 89
* 1 26072
+ 26077 17
= 398 26078
imp 26079 89
all 26080
imp 26081 89
imp 26082 89
imp 26076 26083
imp 26084 89
= 7 26072
imp 26086 89
all 26087
imp 26088 89
+ 26077 5
= 398 26090
imp 26091 89
all 26092
imp 26093 89
imp 26094 89
imp 26089 26095
imp 26096 89
imp 26097 109
imp 26085 26098
* 231 398
s 26100
= 174 26101
imp 26102 89
all 26103
imp 26104 89
* 1 26101
+ 26106 17
= 395 26107
imp 26108 89
all 26109
imp 26110 89
imp 26111 89
imp 26105 26112
imp 26113 89
= 7 26101
imp 26115 89
all 26116
imp 26117 89
+ 26106 5
= 395 26119
imp 26120 89
all 26121
imp 26122 89
imp 26123 89
imp 26118 26124
imp 26125 89
imp 26126 109
imp 26114 26127
all 26128
* 251 395
s 26130
= 174 26131
imp 26132 89
all 26133
imp 26134 89
* 1 26131
+ 26136 17
= 402 26137
imp 26138 89
all 26139
imp 26140 89
imp 26141 89
imp 26135 26142
imp 26143 89
= 7 26131
imp 26145 89
all 26146
imp 26147 89
+ 26136 5
= 402 26149
imp 26150 89
all 26151
imp 26152 89
imp 26153 89
imp 26148 26154
imp 26155 89
imp 26156 109
imp 26144 26157
all 26158
all 26159
= 570 319
imp 26161 89
all 26162
imp 26163 89
imp 26164 89
imp 317 26165
imp 26166 89
= 570 331
imp 26168 89
all 26169
imp 26170 89
imp 26171 89
imp 330 26172
imp 26173 89
imp 26174 109
imp 26167 26175
all 26176
all 26177
all 26178
spec 344 230 3375
spec 26179 132 26180
spec 26160 17 26181
spec 26129 1 26182
spec 26099 5 26183
= 358 132
imp 26185 89
all 26186
imp 26187 89
= 229 230
imp 26189 89
all 26190
imp 26191 89
imp 26045 26097
imp 26192 26193
imp 23352 2602
imp 2013 26195
all 26196
spec 26197 17 3375
spec 26194 1 26198
mp 26188 26199 3375
mp 25999 26200 3375
mp 26070 26184 26201
mp 26058 26202 3375
subst 26045 1 5 26203 3375
mp 26030 3375 26204
intro 26205
gen 26206
mp 26001 26018 26207
intro 26208
dne 26209
intro 26210
intro 26211
intro 26212
gen 26213
gen 26214
gen 26215
gen 26216
gen 26217
gen 26218
gen 26219
mp 2655 25984 26220
intro 26221
imp 2384 2351
imp 907 26223
all 26224
+ 230 17
+ 26226 1
= 26227 5
imp 26228 89
all 26229
imp 26230 89
imp 26231 89
imp 26225 26232
imp 26233 89
imp 26234 89
imp 907 26235
imp 26236 89
imp 26237 89
all 26238
+ 353 117
+ 26240 1
= 26241 5
imp 26242 89
all 26243
imp 26244 89
imp 26245 89
imp 2354 26246
imp 26247 89
imp 26248 89
imp 907 26249
imp 26250 89
imp 26251 89
all 26252
imp 26253 89
spec 2364 118 3375
spec 26254 5 26255
= 229 2242
imp 26257 89
all 26258
imp 26259 89
+ 2247 132
= 17 26261
imp 26262 89
all 26263
imp 26264 89
imp 26265 89
imp 26260 26266
imp 26267 89
imp 1820 23325
all 26269
all 26270
imp 26271 89
imp 26268 26272
imp 26273 89
imp 26274 89
all 26275
imp 26276 89
imp 26277 89
all 26278
imp 26279 89
imp 2602 2559
imp 2013 26281
all 26282
all 26283
imp 26284 89
all 26285
= 19717 5
imp 26287 89
all 26288
imp 26289 89
= 8 230
imp 26291 89
all 26292
imp 26293 89
imp 26294 2351
imp 907 26295
all 26296
imp 2634 2559
imp 1820 26298
all 26299
all 26300
imp 26301 89
all 26302
imp 26303 89
imp 25107 26304
imp 26297 26305
imp 907 26306
= 6080 5
imp 26308 89
all 26309
imp 26310 89
imp 23352 2559
imp 745 26312
all 26313
all 26314
imp 26315 89
all 26316
imp 26317 89
imp 26311 26318
imp 2354 26319
imp 907 26320
all 26321
= 6182 5
imp 26323 89
all 26324
imp 26325 89
= 667 2504
imp 26327 89
all 26328
imp 26329 89
imp 26330 89
imp 2502 26331
imp 26332 89
imp 26333 2559
imp 745 26334
all 26335
all 26336
imp 26337 89
all 26338
imp 26339 89
imp 26326 26340
imp 2354 26341
imp 907 26342
all 26343
all 26344
spec 2572 132 3375
spec 26345 117 26346
spec 26322 17 26347
spec 26307 1 26348
mp 907 26349 3375
mp 26225 26350 3375
= 19717 26226
imp 26352 89
all 26353
imp 26354 89
= 6029 26240
imp 26356 89
all 26357
imp 26358 89
imp 26245 25107
imp 26359 26360
= 6080 17
imp 26362 89
all 26363
imp 26364 89
imp 113 26311
imp 26365 26366
all 26367
spec 130 132 3375
spec 26368 19668 26369
spec 26361 1 26370
= 19668 19668
spec 26353 5 3375
refl 19668
law 26374
mp 26372 26373 26375
intro 26376
mp 26355 26371 26377
mp 26231 26378 3375
mp 26290 26351 26379
= 1262 701
imp 26381 89
all 26382
imp 26383 89
+ 706 230
= 17 26385
imp 26386 89
all 26387
imp 26388 89
imp 26389 89
imp 26384 26390
imp 26391 89
imp 662 23353
all 26393
all 26394
imp 26395 89
imp 26392 26396
imp 26397 89
imp 26398 89
all 26399
imp 26400 89
imp 26401 89
all 26402
imp 26403 89
= 229 4983
imp 26405 89
all 26406
imp 26407 89
+ 4988 132
= 5 26409
imp 26410 89
all 26411
imp 26412 89
imp 26413 89
imp 26408 26414
imp 26415 89
= 132 24016
imp 26417 89
all 26418
imp 26419 89
imp 26420 89
imp 24014 26421
imp 26422 89
= 117 24016
imp 26424 89
all 26425
imp 26426 89
imp 26427 89
imp 24014 26428
imp 26429 89
imp 26423 26430
imp 1820 26431
all 26432
all 26433
imp 26434 89
imp 26416 26435
imp 26436 89
imp 26437 89
all 26438
imp 26294 2428
imp 907 26440
all 26441
= 8 353
imp 26443 89
all 26444
imp 26445 89
imp 26446 2486
imp 907 26447
all 26448
* 699 132
s 26450
= 174 26451
imp 26452 89
all 26453
imp 26454 89
* 1 26451
+ 26456 17
= 5 26457
imp 26458 89
all 26459
imp 26460 89
imp 26461 89
imp 26455 26462
imp 26463 89
= 230 2504
imp 26465 89
all 26466
imp 26467 89
imp 26468 89
imp 2502 26469
imp 26470 89
imp 26471 2518
imp 662 26472
all 26473
all 26474
imp 26475 89
imp 26464 26476
imp 26477 89
imp 26478 89
all 26479
imp 26480 89
imp 2347 26481
imp 26449 26482
imp 488 26483
imp 2347 2388
imp 907 26485
all 26486
= 5 26051
imp 26488 89
all 26489
imp 26490 89
imp 26491 89
imp 26049 26492
imp 26493 89
= 353 2595
imp 26495 89
all 26496
imp 26497 89
imp 26498 89
imp 2593 26499
imp 26500 89
= 117 2595
imp 26502 89
all 26503
imp 26504 89
imp 26505 89
imp 2593 26506
imp 26507 89
imp 26501 26508
imp 745 26509
all 26510
all 26511
imp 26512 89
imp 26494 26513
imp 26514 89
imp 26515 89
all 26516
imp 26517 89
imp 2384 26518
imp 26487 26519
imp 1084 26520
all 26521
spec 2534 1 3375
spec 2533 5 26523
spec 26522 117 26524
spec 26484 17 26525
mp 952 26526 3375
mp 26442 26527 3375
= 26241 17
imp 26529 89
all 26530
imp 26531 89
= 118 26240
imp 26533 89
all 26534
imp 26535 89
+ 398 132
= 133 26537
imp 26538 89
all 26539
imp 26540 89
+ 26537 1
= 26542 5
imp 26543 89
all 26544
imp 26545 89
imp 26546 2544
imp 26541 26547
= 19717 17
imp 26549 89
all 26550
imp 26551 89
imp 113 26290
imp 26552 26553
all 26554
spec 130 17 3375
spec 26555 26226 26556
spec 26548 5 26557
+ 17 230
= 26559 26226
spec 26534 230 3375
+ 1 117
= 118 26562
spec 15 17 3375
spec 26563 230 26564
mp 26560 26561 26565
intro 26566
mp 26536 26558 26567
mp 26532 26568 3375
mp 122 26528 26569
imp 24603 297
imp 3115 26571
all 26572
all 26573
imp 26574 89
imp 3146 26575
imp 26576 89
imp 26577 89
all 26578
imp 26579 89
imp 26580 89
all 26581
imp 26582 89
spec 26581 1 3375
imp 2634 26430
imp 1820 26585
all 26586
all 26587
imp 26588 89
imp 26416 26589
imp 26590 89
spec 26399 17 3375
mp 26416 3375 3375
* 251 353
s 26594
= 7 26595
imp 26596 89
all 26597
imp 26598 89
* 1 26595
+ 26600 5
= 230 26601
imp 26602 89
all 26603
imp 26604 89
imp 26605 89
imp 26599 26606
imp 26607 89
= 132 26601
imp 26609 89
all 26610
imp 26611 89
imp 26612 89
imp 26599 26613
imp 26614 89
imp 26608 26615
imp 645 26616
= 230 2595
imp 26618 89
all 26619
imp 26620 89
imp 26621 89
imp 2593 26622
imp 26623 89
imp 26501 26624
imp 3115 26625
all 26626
spec 26627 5 3375
spec 26617 1 26628
mp 1820 26629 3375
imp 25207 26608
imp 645 26631
imp 24603 26501
imp 3115 26633
all 26634
spec 26635 5 3375
spec 26632 1 26636
mp 1820 26637 3375
mp 2634 26638 3375
mp 26423 26630 26639
intro 26640
intro 26641
gen 26642
gen 26643
mp 26588 26593 26644
intro 26645
mp 26591 26592 26646
intro 26647
mp 26401 26584 26648
intro 26649
intro 26650
mp 26434 3375 3375
intro 26652
intro 26653
mp 26436 3375 26654
intro 26655
dne 26656
mp 26434 26651 26657
intro 26658
intro 26593
intro 26660
mp 26436 3375 26661
intro 26662
dne 26663
mp 26416 26659 26664
intro 26665
mp 26437 26666 3375
mp 26583 3375 26667
intro 26668
gen 26669
mp 26439 26570 26670
intro 26671
dne 26672
mp 26404 3375 26673
intro 26674
gen 26675
mp 26286 26380 26676
intro 26677
dne 26678
intro 26679
mp 26231 3375 3375
intro 26681
intro 26682
mp 26233 3375 26683
intro 26684
dne 26685
mp 26231 26680 26686
intro 26687
mp 26225 3375 3375
intro 26689
intro 26690
mp 26233 3375 26691
intro 26692
dne 26693
mp 26225 26688 26694
intro 26695
mp 26234 3375 3375
intro 26697
intro 26698
mp 26236 3375 26699
intro 26700
dne 26701
mp 26234 26696 26702
intro 26703
mp 907 3375 3375
intro 26705
intro 26706
mp 26236 3375 26707
intro 26708
dne 26709
mp 907 26704 26710
intro 26711
mp 26237 26712 3375
mp 26280 3375 26713
intro 26714
gen 26715
mp 26239 26256 26716
intro 26717
dne 26718
gen 26719
gen 26720
gen 26721
gen 26722
mp 2619 26222 26723
intro 26724
= 174 132
imp 26726 89
all 26727
imp 26728 89
imp 2602 26430
imp 26729 26730
all 26731
all 26732
imp 26733 89
all 26734
imp 26735 89
imp 2347 26736
all 26737
= 25 17
imp 26739 89
all 26740
imp 26741 89
spec 26737 5 3375
spec 97 5 3375
mp 26742 26743 26744
intro 26745
= 174 228
imp 26747 89
all 26748
imp 26749 89
imp 26750 26730
all 26751
all 26752
imp 26753 89
all 26754
imp 26755 89
imp 492 26756
imp 26737 26757
all 26758
= 2 17
imp 26760 89
all 26761
imp 26762 89
imp 394 2560
all 26764
all 26765
imp 26766 89
all 26767
imp 26768 89
imp 26763 26769
ind 26737
= 0 290
imp 26772 89
all 26773
imp 26774 89
imp 26775 89
imp 288 26776
imp 26777 89
imp 24023 26778
imp 394 26779
all 26780
all 26781
spec 26767 0 3375
= 174 17
imp 26784 89
all 26785
imp 26786 89
spec 186 5 3375
= 358 0
imp 26789 89
all 26790
imp 26791 89
= 358 5
imp 26793 89
all 26794
imp 26795 89
imp 102 26796
imp 26792 26797
= 229 17
imp 26799 89
all 26800
imp 26801 89
= 229 5
imp 26803 89
all 26804
imp 26805 89
imp 113 26806
imp 26802 26807
all 26808
spec 130 6 3375
spec 26809 0 26810
spec 26798 5 26811
mp 394 26812 3375
spec 102 5 3375
mp 26763 26813 26814
mp 26787 26788 26815
intro 26816
dne 26817
intro 26818
intro 26819
gen 26820
gen 26821
mp 26782 26783 26822
intro 26823
intro 26824
mp 26770 26771 26825
mp 2347 3375 3375
= 174 231
imp 26828 89
all 26829
imp 26830 89
imp 2634 2518
imp 26831 26832
all 26833
all 26834
imp 26835 89
all 26836
imp 26837 89
= 398 26601
imp 26839 89
all 26840
imp 26841 89
imp 26842 89
imp 26599 26843
imp 26844 89
imp 26845 89
all 26846
imp 2602 89
all 26848
imp 26849 89
= 402 290
imp 26851 89
all 26852
imp 26853 89
imp 26854 89
imp 288 26855
imp 26856 89
imp 26857 89
all 26858
imp 26859 89
all 26860
spec 536 230 3375
spec 26861 132 26862
spec 26850 5 26863
imp 23352 26508
imp 2174 26865
all 26866
all 26867
imp 26868 89
all 26869
imp 26870 89
* 228 230
s 26872
= 174 26873
imp 26874 89
all 26875
imp 26876 89
* 1 26873
+ 26878 17
= 5 26879
imp 26880 89
all 26881
imp 26882 89
imp 26883 89
imp 26877 26884
imp 26885 89
imp 26624 26508
imp 2013 26887
all 26888
all 26889
imp 26890 89
imp 26886 26891
imp 26892 89
imp 26893 89
all 26894
= 59 353
imp 26896 89
all 26897
imp 26898 89
imp 26294 26899
imp 907 26900
all 26901
= 174 1285
imp 26903 89
all 26904
imp 26905 89
+ 1290 17
= 5 26907
imp 26908 89
all 26909
imp 26910 89
imp 26911 89
imp 26906 26912
imp 26913 89
= 353 2627
imp 26915 89
all 26916
imp 26917 89
imp 26918 89
imp 2625 26919
imp 26920 89
= 117 2627
imp 26922 89
all 26923
imp 26924 89
imp 26925 89
imp 2625 26926
imp 26927 89
imp 26921 26928
imp 1820 26929
all 26930
all 26931
imp 26932 89
imp 26914 26933
imp 26934 89
imp 26935 89
all 26936
imp 26937 89
imp 26294 26938
imp 26902 26939
imp 741 26940
= 59 398
imp 26942 89
all 26943
imp 26944 89
imp 2347 26945
imp 907 26946
all 26947
= 5 26023
imp 26949 89
all 26950
imp 26951 89
imp 26952 89
imp 26022 26953
imp 26954 89
= 398 23345
imp 26956 89
all 26957
imp 26958 89
imp 26959 89
imp 23343 26960
imp 26961 89
= 117 23345
imp 26963 89
all 26964
imp 26965 89
imp 26966 89
imp 23343 26967
imp 26968 89
imp 26962 26969
imp 745 26970
all 26971
all 26972
imp 26973 89
imp 26955 26974
imp 26975 89
imp 26976 89
all 26977
imp 26978 89
imp 26446 26979
imp 26948 26980
imp 357 26981
all 26982
= 395 2504
imp 26984 89
all 26985
imp 26986 89
imp 26987 89
imp 2502 26988
imp 26989 89
imp 26990 2518
imp 745 26991
all 26992
all 26993
imp 26994 89
imp 2496 26995
imp 26996 89
imp 26997 89
all 26998
imp 26999 89
imp 2347 27000
imp 2489 27001
imp 488 27002
all 27003
all 27004
spec 2534 5 3375
spec 27005 117 27006
spec 26983 17 27007
spec 26941 1 27008
mp 1084 27009 3375
= 8 398
imp 27011 89
all 27012
imp 27013 89
imp 27014 26899
imp 907 27015
spec 27016 1 3375
mp 907 27017 3375
= 133 353
imp 27019 89
all 27020
imp 27021 89
= 25 230
imp 27023 89
all 27024
imp 27025 89
imp 26290 113
imp 27026 27027
spec 130 1 3375
spec 129 117 27029
spec 27028 230 27030
mp 2384 27031 3375
mp 27022 27032 3375
mp 26446 27018 27033
intro 27034
intro 27035
gen 27036
mp 2391 27010 27037
= 6080 132
imp 27039 89
all 27040
imp 27041 89
= 25 395
imp 27043 89
all 27044
imp 27045 89
imp 26326 113
imp 27046 27047
spec 129 353 27029
spec 27048 117 27049
* 228 398
s 27051
= 7 27052
imp 27053 89
all 27054
imp 27055 89
* 1 27052
+ 27057 5
= 395 27058
imp 27059 89
all 27060
imp 27061 89
imp 27062 89
imp 27056 27063
imp 27064 89
= 8 395
imp 27066 89
all 27067
imp 27068 89
imp 27065 27069
= 8 402
imp 27071 89
all 27072
imp 27073 89
imp 2634 27074
all 27075
= 8 570
imp 27077 89
all 27078
imp 27079 89
imp 26011 27080
all 27081
all 27082
spec 2539 353 3375
spec 27083 230 27084
spec 27076 17 27085
spec 27070 1 27086
mp 26845 27087 3375
mp 27014 27050 27088
mp 27042 27089 3375
mp 2384 27038 27090
imp 24603 26928
imp 565 27092
all 27093
all 27094
imp 27095 89
all 27096
imp 27097 89
spec 27096 1 3375
= 5 230
imp 27100 89
= 353 26149
imp 27102 89
all 27103
imp 27104 89
imp 27105 89
imp 26148 27106
imp 27107 89
= 132 26149
imp 27109 89
all 27110
imp 27111 89
imp 27112 89
imp 26148 27113
imp 27114 89
imp 27108 27115
imp 547 27116
= 230 23345
imp 27118 89
all 27119
imp 27120 89
imp 27121 89
imp 23343 27122
imp 27123 89
imp 26962 27124
imp 662 27125
all 27126
spec 27127 5 3375
spec 27117 1 27128
mp 2013 27129 3375
* 251 570
s 27131
= 7 27132
imp 27133 89
all 27134
imp 27135 89
* 1 27132
+ 27137 5
= 667 27138
imp 27139 89
all 27140
imp 27141 89
imp 27142 89
imp 27136 27143
imp 27144 89
imp 27145 27108
imp 547 27146
imp 24641 26962
imp 662 27148
all 27149
spec 27150 5 3375
spec 27147 1 27151
mp 2013 27152 3375
mp 23352 27153 3375
mp 26624 27130 27154
intro 27155
= 25 353
imp 27157 89
all 27158
imp 27159 89
imp 983 26796
imp 126 27161
spec 215 5 3375
spec 27162 230 27163
= 358 6
imp 27165 89
all 27166
imp 27167 89
imp 27168 126
spec 2342 5 3375
spec 27169 230 27170
mp 2174 27171 3375
mp 27160 27164 27172
mp 27101 27173 3375
mp 2013 27156 27174
mp 26508 3375 27175
intro 27176
* 6 395
s 27178
= 174 27179
imp 27180 89
all 27181
imp 27182 89
* 1 27179
+ 27184 17
= 132 27185
imp 27186 89
all 27187
imp 27188 89
imp 27189 89
imp 27183 27190
imp 27191 89
subst 1020 5 230 3375 4267
= 132 25497
imp 27194 89
all 27195
imp 27196 89
imp 27197 89
imp 25496 27198
imp 27199 89
= 229 24651
imp 27201 89
all 27202
imp 27203 89
+ 24656 132
= 570 27205
imp 27206 89
all 27207
imp 27208 89
imp 27209 89
imp 27204 27210
imp 27211 89
= 1262 25646
imp 27213 89
all 27214
imp 27215 89
+ 25651 230
= 667 27217
imp 27218 89
all 27219
imp 27220 89
imp 27221 89
imp 27216 27222
imp 27223 89
imp 25671 9574
imp 27224 27225
* 1885 667
s 27227
= 174 27228
imp 27229 89
all 27230
imp 27231 89
* 1 27228
+ 27233 17
= 1263 27234
imp 27235 89
all 27236
imp 27237 89
imp 27238 89
imp 27232 27239
imp 27240 89
= 7 27228
imp 27242 89
all 27243
imp 27244 89
+ 27233 5
= 1263 27246
imp 27247 89
all 27248
imp 27249 89
imp 27250 89
imp 27245 27251
imp 27252 89
imp 27253 109
imp 27241 27254
all 27255
* 251 1263
s 27257
= 174 27258
imp 27259 89
all 27260
imp 27261 89
* 1 27258
+ 27263 17
= 1329 27264
imp 27265 89
all 27266
imp 27267 89
imp 27268 89
imp 27262 27269
imp 27270 89
= 7 27258
imp 27272 89
all 27273
imp 27274 89
+ 27263 5
= 1329 27276
imp 27277 89
all 27278
imp 27279 89
imp 27280 89
imp 27275 27281
imp 27282 89
imp 27283 109
imp 27271 27284
all 27285
all 27286
= 1343 319
imp 27288 89
all 27289
imp 27290 89
imp 27291 89
imp 317 27292
imp 27293 89
= 1343 331
imp 27295 89
all 27296
imp 27297 89
imp 27298 89
imp 330 27299
imp 27300 89
imp 27301 109
imp 27294 27302
all 27303
all 27304
all 27305
spec 344 402 3375
spec 27306 395 27307
spec 27287 230 27308
spec 27256 117 27309
spec 27226 1 27310
mp 27212 27311 3375
mp 24664 27312 3375
subst 27200 117 1 27313 3375
intro 27314
* 6 570
s 27316
= 174 27317
imp 27318 89
all 27319
imp 27320 89
* 1 27317
+ 27322 17
= 667 27323
imp 27324 89
all 27325
imp 27326 89
imp 27327 89
imp 27321 27328
imp 27329 89
= 1 353
refl 230
law 27332
subst 27331 230 5 27193 27333
subst 27330 5 230 27334 3375
mp 24664 27315 27335
subst 27192 230 5 27193 27336
mp 26508 3375 27337
intro 27338
mp 27101 27177 27339
intro 27340
dne 27341
intro 27342
intro 27343
gen 27344
gen 27345
mp 26868 27099 27346
intro 27347
intro 27348
mp 26890 3375 3375
intro 27350
intro 27351
mp 26892 3375 27352
intro 27353
dne 27354
mp 26890 27349 27355
intro 27356
mp 26886 3375 3375
intro 27358
intro 27359
mp 26892 3375 27360
intro 27361
dne 27362
mp 26886 27357 27363
intro 27364
mp 26893 27365 3375
mp 27098 3375 27366
intro 27367
gen 27368
mp 26895 27091 27369
intro 27370
dne 27371
mp 26871 3375 27372
intro 27373
gen 27374
mp 26847 26864 27375
intro 27376
dne 27377
mp 26838 3375 27378
intro 27379
gen 27380
mp 26735 26827 27381
intro 27382
dne 27383
intro 27384
= 25 173
imp 27386 89
all 27387
imp 27388 89
imp 191 113
imp 27389 27390
spec 129 198 27029
spec 27391 17 27392
spec 107 1 3375
mp 107 27393 27394
mp 492 27395 3375
mp 2347 27385 27396
intro 27397
intro 27398
gen 27399
mp 26759 26826 27400
mp 26738 26746 27401
intro 27402
intro 27403
intro 27404
gen 27405
gen 27406
gen 27407
gen 27408
mp 2573 26725 27409
intro 27410
mp 294 3375 3375
intro 27412
intro 27413
mp 296 3375 27414
intro 27415
dne 27416
+ 5 289
= 27418 132
spec 27024 289 3375
* 5 313
+ 17 27421
= 27422 1
subst 25254 132 290 3375 25256
= 25 42
spec 15 5 3375
spec 27425 289 27426
subst 27423 290 132 27424 27427
mp 27419 27420 27428
intro 27429
mp 27026 3375 27430
intro 27431
gen 27432
mp 293 27417 27433
intro 27434
dne 27435
intro 27436
gen 27437
gen 27438
gen 27439
gen 27440
mp 2540 27411 27441
intro 27442
* 6 230
s 27444
* 27445 1
* 26873 17
s 27447
= 27446 27448
imp 27449 89
all 27450
imp 27451 89
imp 929 27452
all 27453
imp 27454 89
all 27455
imp 209 2388
imp 907 27457
all 27458
* 6 353
s 27460
* 27461 1
* 26595 17
s 27463
= 27462 27464
imp 27465 89
all 27466
imp 27467 89
imp 492 27468
all 27469
imp 27470 89
all 27471
imp 27472 89
imp 27459 27473
imp 1084 27474
spec 2448 17 3375
spec 27475 5 27476
mp 488 27477 3375
mp 2489 27478 3375
= 358 26873
imp 27480 89
all 27481
imp 27482 89
+ 26878 117
= 5 27484
imp 27485 89
all 27486
imp 27487 89
imp 27488 89
imp 27483 27489
imp 27490 89
imp 2602 26508
imp 2013 27492
all 27493
all 27494
imp 27495 89
imp 27491 27496
imp 27497 89
imp 27498 89
all 27499
imp 27500 89
* 313 5
s 27502
* 312 230
+ 27504 17
* 27503 27505
+ 230 27506
= 27507 319
imp 27508 89
all 27509
imp 27510 89
imp 27511 89
imp 317 27512
imp 27513 89
* 1285 117
s 27515
* 1284 398
+ 27517 132
* 27516 27518
+ 398 27519
= 27520 2504
imp 27521 89
all 27522
imp 27523 89
imp 27524 89
imp 2502 27525
imp 27526 89
imp 2511 27527
imp 745 27528
all 27529
all 27530
imp 27531 89
imp 27514 27532
imp 27533 89
s 298
* 283 132
+ 27536 5
* 27535 27537
+ 132 27538
spec 27499 27539 3375
= 25 312
imp 27541 89
all 27542
imp 27543 89
imp 126 27168
spec 180 5 3375
spec 27545 283 27546
= 133 312
imp 27548 89
all 27549
imp 27550 89
= 25 132
imp 27552 89
all 27553
imp 27554 89
= 118 230
imp 27556 89
all 27557
imp 27558 89
imp 26290 126
imp 27559 27560
= 133 17
imp 27562 89
all 27563
imp 27564 89
imp 113 2544
imp 27565 27566
all 27567
spec 130 5 3375
spec 27568 117 27569
spec 27561 283 27570
mp 27555 27571 3375
+ 21682 1
= 27573 312
imp 27574 89
all 27575
imp 27576 89
= 133 21682
imp 27578 89
all 27579
imp 27580 89
= 19717 6022
imp 27582 89
all 27583
imp 27584 89
+ 6022 1
= 27586 5
imp 27587 89
all 27588
imp 27589 89
imp 27590 26290
imp 27585 27591
= 6029 17
imp 27593 89
all 27594
imp 27595 89
imp 113 25107
imp 27596 27597
all 27598
spec 130 117 3375
spec 27599 1235 27600
spec 27592 283 27601
= 117 1235
imp 9574 26290
spec 115 117 3375
spec 27604 1235 27605
= 1 21682
refl 1235
law 27608
subst 27607 1235 117 21687 27609
mp 27603 27606 27610
mp 27581 27602 27611
= 133 132
imp 27613 89
all 27614
imp 27615 89
= 352 251
imp 27617 89
all 27618
imp 27619 89
= 352 228
imp 27621 89
all 27622
imp 27623 89
= 27586 236
imp 27625 89
all 27626
imp 27627 89
imp 26290 27628
imp 27624 27629
= 352 231
imp 27631 89
all 27632
imp 27633 89
+ 19730 1
= 27635 2241
imp 27636 89
all 27637
imp 27638 89
imp 113 27639
imp 27634 27640
all 27641
= 27635 153
imp 27643 89
all 27644
imp 27645 89
imp 113 27646
imp 488 27647
all 27648
all 27649
spec 162 51 3375
spec 27650 173 27651
spec 27642 117 27652
spec 27630 117 27653
spec 513 17 3375
mp 27620 27654 27655
spec 97 117 3375
mp 27616 27656 27657
mp 27577 27612 27658
mp 27551 27572 27659
mp 27544 27547 27660
mp 317 3375 27661
* 1 27537
+ 27663 132
* 27664 284
+ 27665 5
= 27539 27666
spec 27509 27664 3375
s 2463
* 27669 27505
+ 230 27670
* 1 27505
+ 27672 230
* 27673 313
+ 27674 17
= 27671 27675
* 26873 1
s 27677
* 26872 353
+ 27679 5
* 27678 27680
+ 353 27681
* 1 27680
+ 27683 353
* 27684 26873
+ 27685 5
= 27682 27686
all 27687
* 1285 1
s 27689
* 1284 17
+ 27691 5
* 27690 27692
+ 17 27693
* 1 27692
+ 27695 17
* 27696 1285
+ 27697 5
= 27694 27698
all 27699
all 27700
spec 2461 283 3375
spec 27701 132 27702
spec 27688 5 27703
spec 27676 1 27704
mp 27667 27668 27705
intro 27706
mp 27511 27662 27707
intro 27708
mp 27514 3375 27709
* 2498 1
= 27711 27519
imp 27712 89
all 27713
imp 27714 89
* 25986 1
= 27716 5
imp 27717 89
all 27718
imp 27719 89
= 11465 26023
imp 27721 89
all 27722
imp 27723 89
imp 27724 89
imp 26022 27725
imp 27726 89
imp 27720 27727
imp 26030 27728
+ 27679 117
* 27448 27730
= 174 26032
imp 27732 89
all 27733
imp 27734 89
+ 26037 17
= 402 27736
imp 27737 89
all 27738
imp 27739 89
imp 27740 89
imp 27735 27741
imp 27742 89
* 26032 1
= 27744 5
imp 27745 89
all 27746
imp 27747 89
= 15018 27736
imp 27749 89
all 27750
imp 27751 89
imp 27752 89
imp 27735 27753
imp 27754 89
imp 27748 27755
imp 27743 27756
all 27757
* 25182 1
= 27759 5
imp 27760 89
all 27761
imp 27762 89
= 14711 25188
imp 27764 89
all 27765
imp 27766 89
imp 27767 89
imp 25186 27768
imp 27769 89
imp 27763 27770
imp 25195 27771
all 27772
all 27773
+ 667 5
= 27775 319
imp 27776 89
all 27777
imp 27778 89
imp 27779 89
imp 317 27780
imp 27781 89
imp 2467 27782
imp 25218 27783
all 27784
all 27785
all 27786
spec 2481 353 3375
spec 27787 230 27788
spec 27774 5 27789
spec 27758 1 27790
spec 27729 27731 27791
mp 2511 27792 3375
= 27711 27516
imp 27794 89
all 27795
imp 27796 89
* 24905 132
s 27798
= 27716 27799
imp 27800 89
all 27801
imp 27802 89
* 27799 5
= 27716 27804
imp 27805 89
all 27806
imp 27807 89
imp 27803 27808
= 27744 17
imp 27810 89
all 27811
imp 27812 89
= 27744 69
imp 27814 89
all 27815
imp 27816 89
imp 27813 27817
all 27818
spec 2339 27445 3375
spec 27819 27448 27820
spec 27809 27730 27821
* 25514 1
= 27823 27799
imp 27824 89
all 27825
imp 27826 89
imp 2017 27827
spec 27828 5 3375
mp 745 27829 3375
mp 27797 27822 27830
mp 27715 27793 27831
intro 27832
intro 27833
gen 27834
gen 27835
mp 27531 27710 27836
intro 27837
mp 27534 27540 27838
intro 27839
mp 27501 3375 27840
intro 27841
gen 27842
mp 27456 27479 27843
intro 27844
dne 27845
intro 27846
intro 27847
intro 27848
gen 27849
gen 27850
gen 27851
gen 27852
mp 2535 27443 27853
intro 27854
mp 317 3375 3375
intro 27856
intro 27857
mp 325 3375 27858
intro 27859
dne 27860
mp 317 3375 27861
mp 323 3375 3375
intro 27863
intro 27864
mp 325 3375 27865
intro 27866
dne 27867
= 16716 27484
imp 27869 89
all 27870
imp 27871 89
= 27677 17
imp 27873 89
all 27874
+ 398 117
+ 1290 132
= 27876 27877
imp 27878 89
all 27879
imp 27880 89
* 8 26873
+ 27882 117
= 16716 27883
spec 27879 8 3375
* 18 1285
+ 27886 132
= 26562 27887
* 5 26873
+ 27889 117
= 1 398
refl 353
law 27892
subst 27891 353 27890 3375 27893
* 17 1285
+ 27895 132
+ 27896 1
= 27897 27887
* 1285 5
= 1 27899
refl 27677
law 27901
subst 27900 27677 17 3375 27902
subst 994 17 27677 27903 9514
+ 27896 27899
= 27905 1
* 1 1202
* 5 1202
* 5 230
+ 27909 117
+ 27908 27910
+ 5 27911
+ 15288 27912
+ 27907 27913
+ 1 27914
= 1 27887
= 27887 1
+ 27908 27909
+ 5 27918
+ 15288 27919
+ 27907 27920
+ 1 27921
+ 27922 117
* 5 8215
* 17 8215
* 17 353
+ 27925 27926
+ 17 27927
+ 2132 27928
+ 27924 27929
+ 5 27930
+ 27931 132
= 27932 1
+ 27921 117
+ 1 27934
+ 27930 132
+ 5 27936
= 27937 8
= 27936 1
+ 27920 117
+ 27907 27940
+ 27929 132
+ 27924 27942
+ 27924 1
= 27943 27944
= 27942 1
+ 27919 117
+ 15288 27947
+ 27928 132
+ 2132 27949
+ 2132 1
= 27950 27951
= 27949 1
+ 27918 117
+ 5 27954
+ 27927 132
+ 17 27956
= 27957 25
+ 27927 1
+ 27926 1
+ 27925 27960
= 27959 27961
* 353 398
* 117 27963
+ 27964 5
+ 27965 1
+ 27964 8
= 27966 27967
all 27968
spec 23 27908 3375
spec 27969 27909 27970
spec 27962 117 27971
refl 27955
law 27973
subst 27958 27954 27911 27972 27974
+ 27928 1
+ 17 27959
= 27976 27977
+ 117 8
= 164 27979
all 27980
spec 23 5 3375
spec 27981 27918 27982
spec 27978 117 27983
subst 27953 27955 27912 27975 27984
refl 27948
law 27986
subst 27952 27947 27912 27985 27987
+ 27929 1
+ 2132 27976
= 27989 27990
* 17 398
+ 27992 5
+ 27993 1
+ 27992 8
= 27994 27995
all 27996
spec 23 15288 3375
spec 27997 27919 27998
spec 27991 117 27999
subst 27946 27948 27913 27988 28000
refl 27941
law 28002
subst 27945 27940 27913 28001 28003
+ 27930 1
+ 27924 27989
= 28005 28006
* 17 27963
+ 28008 5
+ 28009 1
+ 28008 8
= 28010 28011
all 28012
spec 23 27907 3375
spec 28013 27920 28014
spec 28007 117 28015
subst 27939 27941 27914 28004 28016
refl 27935
law 28018
subst 27938 27934 27914 28017 28019
+ 27931 1
+ 5 28005
= 28021 28022
spec 23 1 3375
spec 22 27921 28024
spec 28023 117 28025
subst 27933 27935 27915 28020 28026
= 27887 19706
= 27886 1
+ 1202 230
+ 51 28030
* 13 28031
+ 5 17
+ 8215 353
+ 51 28034
* 28033 28035
= 28036 1
+ 27907 15288
+ 1 28038
+ 28039 27919
+ 27924 2132
+ 5 28041
+ 28042 27928
= 28043 1
+ 28038 27919
+ 1 28045
+ 28041 27928
+ 5 28047
= 28048 8
+ 28041 1
+ 27924 27951
= 28050 28051
spec 28013 15288 28014
spec 28052 27919 28053
refl 28046
law 28055
subst 28049 28045 27921 28054 28056
+ 28042 1
+ 5 28050
= 28058 28059
spec 22 28038 28024
spec 28060 27919 28061
subst 28044 28046 27922 28057 28062
* 1 28031
* 5 28031
+ 28064 28065
* 5 28035
* 17 28035
+ 28067 28068
= 28069 1
+ 28039 28065
+ 28042 28068
= 28072 28058
= 28068 1
* 5 28030
+ 16826 28075
* 17 28034
+ 2783 28077
= 28078 1
+ 5 28075
+ 17 28077
= 28081 25
+ 8215 1
* 17 28083
+ 27925 70
= 28084 28085
* 117 8
+ 153 493
= 28087 28088
all 28089
spec 74 5 3375
spec 28090 1202 28091
spec 28086 230 28092
refl 28080
law 28094
subst 28082 28075 27918 28093 28095
+ 1 28077
= 28078 28097
refl 28076
law 28099
subst 28098 16826 5 16860 28100
subst 28079 28080 27919 28096 28101
* 17 352
+ 2783 70
= 28103 28104
spec 28090 51 28091
spec 28105 28030 28106
subst 28074 28076 27919 28102 28107
refl 28071
law 28109
subst 28073 28065 27919 28108 28110
+ 1 28068
= 28069 28112
= 28067 1
* 1 28030
+ 52 28115
* 5 28034
+ 16826 28117
= 28118 1
+ 1 28115
+ 5 28117
= 28121 8
* 5 28083
+ 27924 59
= 28123 28124
spec 74 1 3375
spec 73 1202 28126
spec 28125 230 28127
refl 28120
law 28129
subst 28122 28115 28038 28128 28130
+ 1 28117
= 28118 28132
refl 28116
law 28134
subst 28133 52 1 16904 28135
subst 28119 28120 28039 28131 28136
* 5 352
+ 16826 59
= 28138 28139
spec 73 51 28126
spec 28140 28030 28141
subst 28114 28116 28039 28137 28142
refl 28066
law 28144
subst 28113 28064 28039 28143 28145
subst 28070 28071 28040 28111 28146
* 28033 1
+ 59 70
= 28148 28149
spec 80 1 3375
spec 79 5 28151
spec 28150 28031 28152
subst 28037 28066 28040 28147 28153
subst 28037 28040 27922 28063 28154
* 13 26873
* 28033 1285
= 28157 28148
= 1285 1
+ 28030 51
+ 28034 51
= 28161 1
+ 1202 6064
+ 8215 352
+ 51 28083
= 28164 28165
+ 27963 8
+ 27963 1
+ 5 28168
= 28167 28169
all 28170
spec 34 1202 3375
spec 28171 51 28172
spec 28166 230 28173
+ 1202 6098
+ 8215 6100
= 28176 28083
refl 28175
law 28178
subst 28177 6098 6064 6106 28179
+ 28034 1
+ 8215 6029
= 28181 28182
+ 27963 5
+ 28184 1
= 28185 28167
all 28186
spec 23 1202 3375
spec 28187 230 28188
spec 28183 51 28189
subst 28162 28175 28163 28180 28190
subst 28162 28163 28031 28174 28191
s 28030
= 1 28161
+ 28030 0
s 28195
+ 28034 0
s 28197
= 28198 198
add0 28030
law 28200
refl 28196
law 28202
subst 28199 28195 28030 28201 28203
addS 28030 0
law 28205
subst 28162 28196 28193 28204 28206
refl 28160
law 28208
subst 28194 28160 28193 28207 28209
= 1285 198
= 1284 1
+ 51 132
* 28213 230
* 6064 353
= 28215 1
+ 230 1202
spec 6104 1202 6105
+ 6022 1202
+ 6024 8215
+ 1 8215
= 28220 28221
refl 28219
law 28223
subst 28222 6022 230 6031 28224
* 6064 1
+ 55 746
= 28226 28227
spec 4116 132 4117
spec 28228 230 28229
subst 28216 28219 28217 28225 28230
subst 28216 28217 28030 28218 28231
= 1284 6043
= 231 1
+ 132 51
+ 1 230
= 19717 28236
spec 15 132 3375
spec 28237 51 28238
= 1 6098
= 6098 1
+ 132 0
s 28242
+ 230 0
s 28244
= 28245 198
add0 132
law 28247
refl 28243
law 28249
subst 28246 28242 132 28248 28250
addS 132 0
law 28252
subst 28241 28243 228 28251 28253
refl 28235
law 28255
subst 28240 28235 228 28254 28256
subst 28234 28235 28213 28239 28257
refl 26872
law 28259
subst 28233 228 28213 28258 28260
subst 28212 28214 28030 28232 28261
refl 26873
law 28263
subst 28211 26872 28030 28262 28264
subst 28159 28193 28160 28210 28265
subst 28159 28160 28031 28192 28266
refl 28156
law 28268
subst 28158 26873 28031 28267 28269
= 27886 1290
spec 27425 1 27426
refl 27882
law 28273
subst 28271 8 13 28272 28274
subst 28029 28156 28032 28270 28275
subst 28029 28032 27922 28155 28276
refl 27883
law 28278
subst 28028 27882 27922 28277 28279
subst 27917 27923 27915 28027 28280
subst 27916 27883 27915 28281 28279
+ 27912 28039
+ 27926 132
+ 27925 28284
+ 17 28285
+ 28286 28042
= 28287 1
+ 15288 27911
+ 27907 28289
+ 1 28290
+ 5 28291
+ 2132 28285
+ 27924 28293
+ 5 28294
+ 17 28295
= 28296 1
+ 5 28290
+ 1 28298
+ 17 28294
+ 5 28300
= 28301 8
= 28300 1
+ 5 28289
+ 27907 28304
+ 17 28293
+ 27924 28306
= 28307 27944
+ 17 27951
+ 2132 25
= 28309 28310
+ 5 118
= 27979 28312
all 28313
spec 34 5 3375
spec 28314 15288 28315
spec 28311 27911 28316
refl 28305
law 28318
subst 28308 28304 27913 28317 28319
+ 17 27944
+ 27924 25
= 28321 28322
spec 28314 27907 28315
spec 28323 28289 28324
subst 28303 28305 27914 28320 28325
refl 28299
law 28327
subst 28302 28298 27914 28326 28328
spec 28314 1 28315
spec 32 28290 28330
subst 28297 28299 27915 28329 28331
+ 27911 28039
+ 5 28333
+ 28285 28042
+ 17 28335
= 28336 25
= 28335 1
+ 15288 27910
+ 27907 28339
+ 1 28340
+ 27908 28341
+ 2132 28284
+ 27924 28343
+ 5 28344
+ 27925 28345
= 28346 1
+ 27908 28340
+ 1 28348
+ 27925 28344
+ 5 28350
= 28351 8
= 28350 1
+ 27908 28339
+ 27907 28354
+ 27925 28343
+ 27924 28356
= 28357 27944
+ 27925 27951
+ 27925 1
+ 2132 28360
= 28359 28361
+ 27964 1
+ 5 28363
= 27967 28364
all 28365
spec 34 27908 3375
spec 28366 15288 28367
spec 28362 27910 28368
refl 28355
law 28370
subst 28358 28354 28289 28369 28371
+ 27925 27944
+ 27924 28360
= 28373 28374
spec 28366 27907 28367
spec 28375 28339 28376
subst 28353 28355 28290 28372 28377
refl 28349
law 28379
subst 28352 28348 28290 28378 28380
+ 27925 8
+ 5 28360
= 28382 28383
spec 28366 1 28367
spec 28384 28340 28385
subst 28347 28349 28291 28381 28386
+ 27910 28039
+ 27908 28388
+ 28284 28042
+ 27925 28390
= 28391 28360
= 28390 1
+ 15288 117
+ 27907 28394
+ 1 28395
+ 27909 28396
+ 2132 132
+ 27924 28398
+ 5 28399
+ 27926 28400
= 28401 1
+ 27909 28395
+ 1 28403
+ 27926 28399
+ 5 28405
= 28406 8
= 28405 1
+ 27909 28394
+ 27907 28409
+ 27926 28398
+ 27924 28411
= 28412 27944
+ 27926 27951
+ 2132 27960
= 28414 28415
* 117 398
+ 28417 8
+ 28417 1
+ 5 28419
= 28418 28420
all 28421
spec 34 27909 3375
spec 28422 15288 28423
spec 28416 117 28424
refl 28410
law 28426
subst 28413 28409 28339 28425 28427
+ 27926 27944
+ 27924 27960
= 28429 28430
spec 28422 27907 28423
spec 28431 28394 28432
subst 28408 28410 28340 28428 28433
refl 28404
law 28435
subst 28407 28403 28340 28434 28436
+ 27926 8
+ 5 27960
= 28438 28439
spec 28422 1 28423
spec 28440 28395 28441
subst 28402 28404 28341 28437 28442
+ 117 28039
+ 27909 28444
+ 132 28042
+ 27926 28446
= 28447 27960
= 28446 1
+ 117 28038
+ 1 28450
+ 132 28041
+ 5 28452
= 28453 8
= 28452 1
+ 117 15288
+ 27907 28456
+ 132 2132
+ 27924 28458
= 28459 27944
spec 19707 15288 19708
refl 28457
law 28462
subst 28460 28456 28394 28461 28463
+ 132 27944
+ 27924 133
= 28465 28466
spec 19720 27907 19721
spec 28467 15288 28468
subst 28455 28457 28395 28464 28469
refl 28451
law 28471
subst 28454 28450 28395 28470 28472
+ 132 8
+ 5 133
= 28474 28475
spec 19720 1 19721
spec 28476 28038 28477
subst 28449 28451 28396 28473 28478
refl 28445
law 28480
subst 28448 28444 28396 28479 28481
+ 28284 1
+ 27926 133
= 28483 28484
+ 28417 5
+ 28486 1
= 28487 28418
all 28488
spec 23 27909 3375
spec 28489 117 28490
spec 28485 28039 28491
subst 28393 28445 28397 28482 28492
subst 28393 28397 28341 28443 28493
refl 28389
law 28495
subst 28392 28388 28341 28494 28496
+ 28285 1
+ 27925 28483
= 28498 28499
spec 27969 27910 27970
spec 28500 28039 28501
subst 28338 28389 28342 28497 28502
subst 28338 28342 28291 28387 28503
refl 28334
law 28505
subst 28337 28333 28291 28504 28506
+ 28286 1
+ 17 28498
= 28508 28509
spec 27981 27911 27982
spec 28510 28039 28511
subst 28288 28334 28292 28507 28512
subst 28288 28292 27915 28332 28513
+ 27912 27677
+ 28286 27899
= 28516 28508
= 27899 1
* 28031 1
* 28035 5
= 28520 1
* 28030 1
+ 55 28522
* 28034 5
+ 376 28524
= 28525 1
+ 1 28522
+ 5 28524
= 28528 8
= 28524 1
* 1202 1
+ 28531 746
* 8215 5
+ 28533 868
= 28534 1
+ 27907 746
+ 27924 868
= 28537 27944
= 363 6043
spec 66 230 3375
spec 28539 1 28540
refl 28536
law 28542
subst 28538 746 15288 28541 28543
+ 1 868
= 28534 28545
= 28533 1
* 132 15288
* 230 2132
= 28549 1
* 19611 230
* 27909 1
* 5 746
= 28552 28553
spec 86 1 3375
spec 85 132 28555
spec 28554 230 28556
* 771 230
* 786 353
= 28559 6043
= 746 15288
spec 66 132 3375
spec 28561 1 28562
refl 28558
law 28564
subst 28560 771 19611 28563 28565
= 1 28559
* 786 1
* 230 59
= 28568 28569
* 868 1
* 353 59
= 28571 28572
all 28573
spec 86 132 3375
spec 28574 1 28575
spec 28570 230 28576
subst 28567 28558 28548 28577 28565
subst 28550 28558 28551 28566 28578
subst 28550 28551 27907 28557 28579
* 132 746
* 230 868
= 28582 746
refl 28581
law 28584
subst 28583 746 15288 28541 28585
* 8215 1
* 230 363
= 28587 28588
spec 28574 230 28575
spec 28589 1 28590
subst 28547 28581 28548 28586 28591
subst 28547 28548 27907 28580 28592
refl 28532
law 28594
subst 28546 28531 27907 28593 28595
subst 28535 28536 28038 28544 28596
* 28034 1
+ 28587 363
= 28598 28599
* 28184 1
* 27963 1
+ 28602 59
= 28601 28603
all 28604
spec 80 1202 3375
spec 28605 230 28606
spec 28600 1 28607
subst 28530 28532 28038 28597 28608
refl 28527
law 28610
subst 28529 28522 28038 28609 28611
+ 1 28524
= 28525 28613
spec 56 1 3375
refl 28523
law 28616
subst 28614 55 1 28615 28617
subst 28526 28527 28039 28612 28618
* 28035 1
+ 55 28598
= 28620 28621
spec 4116 28030 4117
spec 28622 1 28623
subst 28521 28523 28039 28619 28624
= 27899 64
subst 28626 26873 28031 28267 27902
subst 28518 28519 28039 28625 28627
refl 28515
law 28629
subst 28517 27677 28039 28628 28630
+ 1 27899
= 27905 28632
= 27896 1
= 27896 19706
= 27895 1
= 27895 70
refl 27889
law 28638
subst 28637 26873 28031 28267 28639
subst 28636 28065 27919 28108 28640
refl 27890
law 28642
subst 28635 27889 27919 28641 28643
subst 28634 27947 27912 27985 28644
+ 27890 27677
refl 28646
law 28647
subst 28633 27890 27912 28645 28648
subst 27906 28515 28283 28631 28649
subst 27906 28283 27915 28514 28650
subst 27906 27915 27883 28282 28651
subst 27898 27677 17 27904 28652
subst 27888 27890 353 27894 28653
mp 27884 27885 28654
intro 28655
mp 27881 3375 28656
intro 28657
gen 28658
mp 27875 3375 28659
intro 28660
dne 28661
mp 27872 3375 28662
intro 28663
gen 28664
mp 322 27868 28665
intro 28666
dne 28667
mp 2472 27862 28668
intro 28669
intro 28670
intro 28671
gen 28672
gen 28673
gen 28674
gen 28675
gen 28676
mp 2482 27855 28677
intro 28678
* 2574 967
+ 117 28680
= 28681 1
* 5 117
* 1 28683
* 1 1134
* 17 1100
* 1 28686
+ 17 1134
+ 5 28688
+ 28687 28689
+ 28685 28690
+ 28684 28691
+ 64 28692
* 5 967
+ 28694 117
* 28695 228
+ 28696 17
= 1 28697
= 28697 1
+ 28687 28688
+ 28685 28700
+ 28684 28701
+ 64 28702
+ 28703 5
* 5 17
* 5 1132
* 5 7579
* 117 1180
* 5 28708
+ 117 7579
+ 28709 28710
+ 28707 28711
+ 28706 28712
+ 28705 28713
+ 28714 17
= 28715 1
+ 28702 5
+ 64 28717
+ 28713 17
+ 28705 28719
+ 28705 1
= 28720 28721
= 28719 1
+ 28701 5
+ 28684 28724
+ 28712 17
+ 28706 28726
+ 28706 1
= 28727 28728
= 28726 1
+ 28700 5
+ 28685 28731
+ 28711 17
+ 28707 28733
+ 28707 1
= 28734 28735
= 28733 1
+ 28688 5
+ 28687 28738
+ 28710 17
+ 28709 28740
+ 28709 1
= 28741 28742
= 28740 1
+ 5 1134
+ 17 28745
+ 117 25
+ 17 118
= 28747 28748
all 28476
spec 34 17 3375
spec 28750 5 28751
spec 28749 1134 28752
+ 1134 5
+ 17 28754
+ 7579 17
+ 117 28756
= 28757 118
+ 1 7579
= 18323 28759
spec 15 1134 3375
spec 28760 5 28761
refl 28755
law 28763
subst 28758 28754 28745 28762 28764
+ 28710 1
+ 117 18323
= 28766 28767
+ 19668 1
= 28769 28474
all 28770
spec 23 17 3375
spec 28771 1134 28772
spec 28768 5 28773
subst 28744 28755 28746 28765 28774
subst 28744 28746 28689 28753 28775
refl 28739
law 28777
subst 28743 28738 28689 28776 28778
+ 28711 1
+ 28709 28766
= 28780 28781
* 132 1178
* 17 28783
+ 28784 5
+ 28785 1
+ 28784 8
= 28786 28787
all 28788
spec 23 28687 3375
spec 28789 28688 28790
spec 28782 5 28791
subst 28737 28739 28690 28779 28792
refl 28732
law 28794
subst 28736 28731 28690 28793 28795
+ 28712 1
+ 28707 28780
= 28797 28798
* 17 1202
+ 28800 5
+ 28801 1
+ 28800 8
= 28802 28803
all 28804
spec 23 28685 3375
spec 28805 28700 28806
spec 28799 5 28807
subst 28730 28732 28691 28796 28808
refl 28725
law 28810
subst 28729 28724 28691 28809 28811
+ 28713 1
+ 28706 28797
= 28813 28814
* 117 230
* 17 28816
+ 28817 5
+ 28818 1
+ 28817 8
= 28819 28820
all 28821
spec 23 28684 3375
spec 28822 28701 28823
spec 28815 5 28824
subst 28723 28725 28692 28812 28825
refl 28718
law 28827
subst 28722 28717 28692 28826 28828
+ 28714 1
+ 28705 28813
= 28830 28831
+ 28754 1
+ 1134 8
= 28833 28834
all 28835
spec 23 64 3375
spec 28836 28702 28837
spec 28832 5 28838
subst 28716 28718 28693 28829 28839
= 28697 42
= 28696 1
+ 28685 17
+ 64 28843
* 28844 22189
+ 28707 117
+ 28705 28846
* 28847 28213
= 28848 1
+ 64 28684
+ 28850 28701
+ 28705 28706
+ 28852 1
+ 28705 28728
= 28853 28854
spec 28836 28684 28837
spec 28855 28701 28856
* 64 22189
* 28843 22189
+ 28858 28859
* 28705 28213
* 28846 28213
+ 28861 28862
= 28863 1
+ 28850 28859
+ 28852 28862
= 28866 28853
= 28862 1
+ 28685 28687
+ 28869 28688
+ 28707 28709
+ 28871 1
+ 28707 28742
= 28872 28873
spec 28805 28687 28806
spec 28874 28688 28875
* 28685 22189
* 17 22189
+ 28877 28878
* 28707 28213
* 117 28213
+ 28880 28881
= 28882 1
+ 28869 28878
+ 28871 28881
= 28885 28872
= 28881 1
+ 2783 1134
+ 2770 7579
= 28889 28759
spec 53 17 3375
refl 28888
law 28892
subst 28890 2783 17 28891 28893
* 117 352
+ 2770 493
= 28895 28896
spec 19652 51 19653
spec 28897 117 28898
subst 28887 28888 28688 28894 28899
refl 28884
law 28901
subst 28886 28878 28688 28900 28902
+ 1 28881
= 28882 28904
= 28880 1
* 28685 51
* 28685 117
+ 28907 28908
* 28707 51
* 28707 132
+ 28910 28911
= 28912 1
+ 28685 28908
+ 28707 28911
= 28915 28735
= 28911 1
* 1134 117
* 1 28918
* 7579 132
* 5 28920
= 28921 59
* 7579 1
* 117 771
= 28923 28924
* 776 1
* 132 59
= 28926 28927
all 28928
spec 86 17 3375
spec 28929 117 28930
spec 28925 117 28931
refl 28919
law 28933
subst 28922 28918 28686 28932 28934
* 28707 1
* 5 28923
= 28936 28937
spec 85 1134 28555
spec 28938 117 28939
subst 28917 28919 28687 28935 28940
refl 28914
law 28942
subst 28916 28908 28687 28941 28943
+ 1 28911
= 28912 28945
spec 53 28685 3375
refl 28909
law 28948
subst 28946 28907 28685 28947 28949
subst 28913 28914 28869 28944 28950
* 28707 352
+ 28910 28936
= 28952 28953
* 28800 8
* 28800 5
* 28800 1
+ 28956 28957
= 28955 28958
all 28959
spec 74 28685 3375
spec 28960 51 28961
spec 28954 117 28962
subst 28906 28909 28869 28951 28963
refl 28879
law 28965
subst 28905 28877 28869 28964 28966
subst 28883 28884 28870 28903 28967
* 28846 1
+ 28936 493
= 28969 28970
* 28801 1
+ 28957 59
= 28972 28973
all 28974
spec 80 28685 3375
spec 28975 17 28976
spec 28971 22189 28977
subst 28868 28879 28870 28968 28978
subst 28868 28870 28701 28876 28979
refl 28865
law 28981
subst 28867 28859 28701 28980 28982
+ 1 28862
= 28863 28984
= 28861 1
* 64 51
* 64 117
+ 28987 28988
* 28705 51
* 28705 132
+ 28990 28991
= 28992 1
+ 64 28988
+ 28705 28991
= 28995 28721
* 28705 1
* 5 70
= 28997 28998
spec 85 5 28555
spec 28999 117 29000
refl 28994
law 29002
subst 28996 28988 28684 29001 29003
+ 1 28991
= 28992 29005
spec 53 64 3375
refl 28989
law 29008
subst 29006 28987 64 29007 29009
subst 28993 28994 28850 29004 29010
* 28705 352
+ 28990 28997
= 29012 29013
* 1134 8
* 1134 5
* 1134 1
+ 29016 29017
= 29015 29018
all 29019
spec 74 64 3375
spec 29020 51 29021
spec 29014 117 29022
subst 28986 28989 28850 29011 29023
refl 28860
law 29025
subst 28985 28858 28850 29024 29026
subst 28864 28865 28851 28983 29027
* 28847 1
+ 28997 28969
= 29029 29030
* 28754 1
+ 29017 59
= 29032 29033
all 29034
spec 80 64 3375
spec 29035 28843 29036
spec 29031 22189 29037
subst 28849 28860 28851 29028 29038
subst 28849 28851 28703 28857 29039
* 28844 251
* 28847 228
= 29042 29029
= 228 1
+ 117 51
spec 19707 51 19708
= 1 28235
= 28235 1
+ 117 0
s 29049
= 28243 198
add0 117
law 29052
refl 29050
law 29054
subst 29051 29049 117 29053 29055
addS 117 0
law 29057
subst 29048 29050 251 29056 29058
refl 29045
law 29060
subst 29047 29045 251 29059 29061
subst 29044 29045 22189 29046 29062
refl 29041
law 29064
subst 29043 251 22189 29063 29065
* 1 228
= 28696 29067
= 28695 1
+ 64 28685
+ 29070 17
+ 28705 28707
+ 29072 1
+ 28705 28735
= 29073 29074
spec 28836 28685 28837
spec 29075 17 29076
= 28695 26562
= 28694 1
* 1 28745
* 5 25
+ 28705 59
= 29081 29082
spec 73 5 28126
spec 29083 1134 29084
= 28694 59
= 967 1
= 967 42
refl 2451
law 29089
subst 29088 930 1134 19614 29090
subst 29087 28754 28745 28762 29091
refl 2454
law 29093
subst 29086 2451 28745 29092 29094
subst 29079 29080 29070 29085 29095
refl 2455
law 29097
subst 29078 2454 29070 29096 29098
subst 29069 29071 28844 29077 29099
refl 2456
law 29101
subst 29068 2455 28844 29100 29102
subst 28842 29041 28845 29066 29103
subst 28842 28845 28703 29040 29104
refl 2457
law 29106
subst 28841 2456 28703 29105 29107
subst 28699 28704 28693 28840 29108
subst 28698 2457 28693 29109 29107
+ 28687 28745
+ 28685 29111
+ 28684 29112
+ 64 29113
+ 17 29114
+ 17 7579
+ 28709 29116
+ 28707 29117
+ 28706 29118
+ 28705 29119
+ 117 29120
= 29121 1
+ 17 29113
+ 64 29123
+ 117 29119
+ 28705 29125
= 29126 28721
= 29125 1
+ 17 29112
+ 28684 29129
+ 117 29118
+ 28706 29131
= 29132 28728
= 29131 1
+ 17 29111
+ 28685 29135
+ 117 29117
+ 28707 29137
= 29138 28735
= 29137 1
+ 28687 28746
+ 117 29116
+ 28709 29142
= 29143 28742
refl 29141
law 29145
subst 29144 28746 28689 28753 29146
+ 117 28742
+ 28709 118
= 29148 29149
spec 28750 28687 28751
spec 29150 28745 29151
subst 29140 29141 28690 29147 29152
refl 29136
law 29154
subst 29139 29135 28690 29153 29155
+ 117 28735
+ 28707 118
= 29157 29158
spec 28750 28685 28751
spec 29159 29111 29160
subst 29134 29136 28691 29156 29161
refl 29130
law 29163
subst 29133 29129 28691 29162 29164
+ 117 28728
+ 28706 118
= 29166 29167
spec 28750 28684 28751
spec 29168 29112 29169
subst 29128 29130 28692 29165 29170
refl 29124
law 29172
subst 29127 29123 28692 29171 29173
+ 117 28721
+ 28705 118
= 29175 29176
spec 28750 64 28751
spec 29177 29113 29178
subst 29122 29124 28693 29174 29179
= 28681 118
= 28680 1
+ 1 2268
+ 51 29183
* 29184 28745
* 5 132
+ 5 29186
+ 51 29187
* 29188 29116
= 29189 1
+ 28684 28869
+ 64 29191
+ 28745 29192
+ 28706 28871
+ 28705 29194
+ 29116 29195
= 29196 1
+ 28687 1134
+ 28685 29198
+ 28684 29199
+ 64 29200
+ 5 29201
+ 28709 7579
+ 28707 29203
+ 28706 29204
+ 28705 29205
+ 17 29206
= 29207 1
+ 5 29200
+ 64 29209
+ 17 29205
+ 28705 29211
= 29212 28721
= 29211 1
+ 5 29199
+ 28684 29215
+ 17 29204
+ 28706 29217
= 29218 28728
= 29217 1
+ 5 29198
+ 28685 29221
+ 17 29203
+ 28707 29223
= 29224 28735
+ 17 28742
+ 28709 25
= 29226 29227
spec 28314 28687 28315
spec 29228 1134 29229
refl 29222
law 29231
subst 29225 29221 29111 29230 29232
+ 17 28735
+ 28707 25
= 29234 29235
spec 28314 28685 28315
spec 29236 29198 29237
subst 29220 29222 29112 29233 29238
refl 29216
law 29240
subst 29219 29215 29112 29239 29241
+ 17 28728
+ 28706 25
= 29243 29244
spec 28314 28684 28315
spec 29245 29199 29246
subst 29214 29216 29113 29242 29247
refl 29210
law 29249
subst 29213 29209 29113 29248 29250
+ 17 28721
+ 28705 25
= 29252 29253
spec 28314 64 28315
spec 29254 29200 29255
subst 29208 29210 29114 29251 29256
+ 1134 29192
+ 5 29258
+ 7579 29195
+ 17 29260
= 29261 25
= 29260 1
+ 1134 29191
+ 64 29264
+ 7579 29194
+ 28705 29266
= 29267 28721
= 29266 1
+ 1134 28869
+ 28684 29270
+ 7579 28871
+ 28706 29272
= 29273 28728
= 29272 1
+ 1134 28687
+ 28685 29276
+ 7579 28709
+ 28707 29278
= 29279 28735
spec 28760 28687 28761
refl 29277
law 29282
subst 29280 29276 29198 29281 29283
+ 7579 28735
+ 28707 18323
= 29285 29286
spec 18330 28685 18331
spec 29287 28687 29288
subst 29275 29277 29199 29284 29289
refl 29271
law 29291
subst 29274 29270 29199 29290 29292
+ 7579 28728
+ 28706 18323
= 29294 29295
spec 18330 28684 18331
spec 29296 28869 29297
subst 29269 29271 29200 29293 29298
refl 29265
law 29300
subst 29268 29264 29200 29299 29301
+ 7579 28721
+ 28705 18323
= 29303 29304
spec 18330 64 18331
spec 29305 29191 29306
subst 29263 29265 29201 29302 29307
refl 29259
law 29309
subst 29262 29258 29201 29308 29310
+ 29116 1
+ 17 18323
= 29312 29313
spec 27981 1134 27982
spec 29314 29192 29315
subst 29197 29259 29202 29311 29316
subst 29197 29202 29114 29257 29317
* 51 28745
* 29183 28745
+ 29319 29320
* 51 29116
* 29187 29116
+ 29322 29323
= 29324 1
+ 28745 29320
+ 29116 29323
= 29327 29312
= 29323 1
+ 28684 28687
+ 29070 29330
+ 28706 28709
+ 29072 29332
= 29333 1
+ 28685 29330
+ 64 29335
+ 28707 29332
+ 28705 29337
= 29338 28721
+ 28707 28728
+ 28706 28735
= 29340 29341
+ 28800 1
+ 5 29343
= 28803 29344
all 29345
spec 34 28685 3375
spec 29346 28684 29347
spec 29342 28687 29348
refl 29336
law 29350
subst 29339 29335 29191 29349 29351
spec 29075 29330 29076
subst 29334 29336 29192 29352 29353
* 2268 28745
+ 29080 29355
* 5 29116
* 29186 29116
+ 29357 29358
= 29359 1
+ 29070 29355
+ 29072 29358
= 29362 29073
= 29358 1
* 2268 5
* 2268 1134
+ 29365 29366
* 29186 17
* 29186 7579
+ 29368 29369
= 29370 1
+ 28684 29366
+ 28706 29369
= 29373 28728
= 29369 1
* 117 1134
* 1 29376
* 132 7579
* 5 29378
= 29379 59
= 29378 1
* 930 117
* 966 132
= 29383 19611
refl 29382
law 29385
subst 29384 930 1134 19614 29386
= 1 29383
* 966 1
* 132 493
= 29389 29390
all 28570
spec 86 117 3375
spec 29392 17 29393
spec 29391 117 29394
subst 29388 29382 29376 29395 29386
subst 29381 29382 28918 29387 29396
subst 29381 28918 28686 28932 29397
refl 29377
law 29399
subst 29380 29376 28686 29398 29400
* 29186 1
* 5 771
= 29402 29403
spec 85 117 28555
spec 29404 1134 29405
subst 29375 29377 28687 29401 29406
refl 29372
law 29408
subst 29374 29366 28687 29407 29409
+ 1 29369
= 29370 29411
= 29368 1
* 1 153
* 5 151
= 29415 59
spec 19612 5 19613
refl 29414
law 29418
subst 29416 153 28683 29417 29419
spec 29404 5 29405
subst 29413 29414 28684 29420 29421
refl 29367
law 29423
subst 29412 29365 28684 29422 29424
subst 29371 29372 29330 29410 29425
* 29186 25
+ 29368 29402
= 29427 29428
* 17 230
* 29430 8
* 29430 5
* 29430 1
+ 29432 29433
= 29431 29434
all 29435
spec 74 2268 3375
spec 29436 5 29437
spec 29429 1134 29438
subst 29364 29367 29330 29426 29439
refl 29361
law 29441
subst 29363 29355 29330 29440 29442
+ 1 29358
= 29359 29444
refl 29356
law 29446
subst 29445 29080 29070 29085 29447
subst 29360 29361 29331 29443 29448
* 29187 1
+ 59 29402
= 29450 29451
spec 79 2268 28151
spec 29452 28745 29453
subst 29329 29356 29331 29449 29454
subst 29329 29331 29192 29354 29455
refl 29326
law 29457
subst 29328 29320 29192 29456 29458
+ 1 29323
= 29324 29460
= 29322 1
+ 376 19344
+ 19730 19347
= 29464 1
+ 5 19344
+ 17 19347
= 29467 25
refl 29466
law 29469
subst 29468 19344 1134 19386 29470
+ 1 19347
= 29464 29472
spec 56 5 3375
refl 29463
law 29475
subst 29473 376 5 29474 29476
subst 29465 29466 28745 29471 29477
* 51 25
+ 19730 55
= 29479 29480
spec 4096 5 4097
spec 29481 1134 29482
subst 29462 29463 28745 29478 29483
refl 29321
law 29485
subst 29461 29319 28745 29484 29486
subst 29325 29326 29193 29459 29487
* 29188 1
+ 55 29450
= 29489 29490
spec 4116 29183 4117
spec 29491 28745 29492
subst 29190 29321 29193 29488 29493
subst 29190 29193 29114 29318 29494
* 29184 2451
* 29188 967
= 29497 29489
refl 29496
law 29499
subst 29498 2451 28745 29092 29500
* 1 967
= 28680 29502
= 2574 1
+ 29183 51
+ 29187 51
= 29506 1
+ 51 2268
+ 1 29508
+ 5 352
= 29510 3987
spec 34 1 3375
spec 33 51 29512
spec 29511 2268 29513
+ 2268 51
+ 1 29515
+ 29186 51
+ 5 29517
= 29518 8
+ 29186 1
+ 1 29186
= 29520 29521
spec 15 2268 3375
spec 29522 51 29523
refl 29516
law 29525
subst 29519 29515 29508 29524 29526
+ 29187 1
+ 5 29520
= 29528 29529
spec 22 2268 28024
spec 29530 51 29531
subst 29507 29516 29509 29527 29532
subst 29507 29509 29184 29514 29533
s 29183
= 1 29506
+ 29183 0
s 29537
+ 29187 0
s 29539
= 29540 198
add0 29183
law 29542
refl 29538
law 29544
subst 29541 29537 29183 29543 29545
addS 29183 0
law 29547
subst 29507 29538 29535 29546 29548
refl 29505
law 29550
subst 29536 29505 29535 29549 29551
= 2574 198
= 236 1
* 22189 1
* 28213 5
= 29556 1
+ 55 493
+ 376 776
= 29559 1
+ 1 493
+ 5 776
= 29562 8
spec 19612 1 19613
refl 29561
law 29565
subst 29563 493 2268 29564 29566
+ 1 776
= 29559 29568
refl 29558
law 29570
subst 29569 55 1 28615 29571
subst 29560 29561 29183 29567 29572
* 28213 1
+ 55 771
= 29574 29575
spec 4116 117 4117
spec 29576 1 29577
subst 29557 29558 29183 29573 29578
= 236 64
refl 256
law 29581
subst 29580 251 22189 29063 29582
subst 29554 29555 29183 29579 29583
refl 2450
law 29585
subst 29553 256 29183 29584 29586
subst 29504 29535 29505 29552 29587
subst 29504 29505 29184 29534 29588
refl 2452
law 29590
subst 29503 2450 29184 29589 29591
subst 29182 29496 29185 29501 29592
subst 29182 29185 29114 29495 29593
refl 2453
law 29595
subst 29181 2452 29114 29594 29596
subst 28682 29115 28693 29180 29597
subst 28682 28693 2457 29110 29598
gen 29599
gen 29600
gen 29601
gen 29602
mp 2462 28679 29603
intro 29604
imp 492 27452
all 29606
imp 29607 89
all 29608
imp 29609 89
imp 209 29610
all 29611
spec 29611 1 3375
spec 97 1 3375
mp 97 29613 29614
intro 29615
imp 268 27452
all 29617
imp 29618 89
all 29619
imp 29620 89
imp 224 29621
imp 29611 29622
all 29623
= 7 0
imp 29625 89
all 29626
imp 29627 89
imp 29628 2440
all 29629
imp 29630 89
all 29631
imp 29632 89
imp 102 29633
ind 29611
* 6 117
s 29636
* 29637 1
* 284 0
s 29639
= 29638 29640
imp 29641 89
all 29642
imp 29643 89
imp 29628 29644
all 29645
spec 29631 0 3375
spec 186 1 3375
imp 102 191
imp 394 29649
= 358 17
imp 29651 89
all 29652
imp 29653 89
imp 113 26796
imp 29654 29655
all 29656
spec 130 198 3375
spec 29657 0 29658
spec 29650 1 29659
mp 29628 29660 3375
spec 102 1 3375
mp 102 29661 29662
mp 185 29648 29663
intro 29664
dne 29665
intro 29666
gen 29667
mp 29646 29647 29668
intro 29669
intro 29670
mp 29634 29635 29671
spec 27391 5 27392
mp 107 29673 27394
mp 224 29674 3375
mp 209 3375 29675
= 7 228
imp 29677 89
all 29678
imp 29679 89
* 1285 17
s 29681
= 27462 29682
imp 29683 89
all 29684
imp 29685 89
imp 29680 29686
all 29687
imp 29688 89
all 29689
imp 29690 89
* 2396 5
= 29692 27678
imp 29693 89
all 29694
imp 29695 89
imp 29696 89
all 29697
= 118 117
imp 29699 89
all 29700
imp 29701 89
* 2498 5
= 29703 27690
imp 29704 89
all 29705
imp 29706 89
imp 29707 89
all 29708
imp 29709 89
imp 929 29710
imp 27616 29711
imp 26902 29712
imp 741 29713
imp 26446 26945
imp 907 29715
all 29716
* 2589 5
s 27716
= 29718 29719
imp 29720 89
all 29721
imp 29722 89
imp 29723 89
all 29724
imp 29725 89
imp 224 29726
imp 27026 29727
imp 29717 29728
imp 357 29729
all 29730
= 59 395
imp 29732 89
all 29733
imp 29734 89
imp 2384 29735
imp 907 29736
all 29737
* 2621 5
* 26131 1
s 29740
= 29739 29741
imp 29742 89
all 29743
imp 29744 89
imp 29745 89
all 29746
imp 29747 89
imp 224 29748
imp 827 29749
imp 29738 29750
imp 543 29751
all 29752
all 29753
spec 2412 117 3375
spec 29754 17 29755
spec 29731 17 29756
spec 29714 5 29757
mp 1084 29758 3375
mp 2391 29759 3375
spec 97 17 3375
mp 29702 29760 29761
mp 1803 29762 3375
= 7 231
imp 29764 89
all 29765
imp 29766 89
* 24905 17
s 29768
= 27823 29769
imp 29770 89
all 29771
imp 29772 89
imp 29767 29773
all 29774
imp 29775 89
all 29776
imp 29777 89
= 7 699
imp 29779 89
all 29780
imp 29781 89
* 27179 1
* 25479 17
s 29784
= 29783 29785
imp 29786 89
all 29787
imp 29788 89
imp 29782 29789
all 29790
imp 29791 89
all 29792
imp 29793 89
* 132 29769
+ 29795 17
* 24905 29796
s 29797
= 27823 29798
imp 29799 89
all 29800
imp 29801 89
imp 29767 29802
all 29803
* 17 27678
+ 29805 1
spec 29792 29806 3375
* 2621 1
= 29808 5
imp 29809 89
all 29810
imp 29811 89
s 27899
* 27516 29813
* 117 29813
+ 29815 5
* 1285 29816
s 29817
= 1 29798
* 24905 1
s 29820
* 132 29821
+ 29822 1
* 24905 29823
s 29824
* 27799 29821
= 29825 29826
* 25479 1
s 29828
* 5 29829
+ 29830 1
* 25479 29831
s 29832
* 25479 5
s 29834
* 29835 29829
= 29833 29836
all 29837
spec 2423 1285 3375
spec 29838 117 29839
spec 29827 5 29840
refl 29818
law 29842
subst 29819 29818 29814 29841 29843
imp 9540 89
* 27799 29769
= 27823 29846
imp 29847 89
all 29848
imp 29849 89
* 25479 230
s 29851
= 29808 29852
imp 29853 89
all 29854
imp 29855 89
* 29852 5
= 29808 29857
imp 29858 89
all 29859
imp 29860 89
imp 29856 29861
= 27759 17
imp 29863 89
all 29864
imp 29865 89
= 27759 69
imp 29867 89
all 29868
imp 29869 89
imp 29866 29870
all 29871
* 198 353
s 29873
spec 2339 29874 3375
spec 29872 27516 29875
spec 29862 29813 29876
= 29783 29852
imp 29878 89
all 29879
imp 29880 89
imp 2017 29881
spec 29882 1 3375
spec 215 1 3375
spec 214 132 29884
spec 2342 1 3375
spec 2341 132 29886
mp 29767 29887 3375
mp 26294 29885 29888
mp 29845 29889 3375
mp 975 29883 29890
mp 27827 29877 29891
mp 29850 3375 29892
intro 29893
* 25479 117
s 29895
* 29852 29896
= 29783 29897
imp 29898 89
all 29899
imp 29900 89
subst 16961 1 132 3375 16969
* 699 395
s 29903
* 29904 1
= 29905 5
imp 29906 89
all 29907
imp 29908 89
* 29813 27516
= 1 29846
* 27799 1
* 1 27799
= 29912 29913
spec 66 27516 3375
spec 29914 29813 29915
refl 29814
law 29917
subst 29911 29814 29910 29916 29918
* 26101 1
= 29920 29769
imp 29921 89
all 29922
imp 29923 89
= 29905 29896
imp 29925 89
all 29926
imp 29927 89
* 29896 5
= 29905 29929
imp 29930 89
all 29931
imp 29932 89
imp 29928 29933
* 561 402
s 29935
* 29936 1
= 29937 17
imp 29938 89
all 29939
imp 29940 89
= 29937 69
imp 29942 89
all 29943
imp 29944 89
imp 29941 29945
all 29946
spec 2339 26072 3375
spec 29947 29813 29948
spec 29934 27516 29949
* 26072 17
= 29951 29813
spec 29922 17 3375
mp 29952 29953 3375
intro 29954
mp 29924 29950 29955
subst 29909 29910 29814 29919 29956
subst 29901 132 1 29902 29957
mp 29850 3375 29958
intro 29959
mp 29845 29894 29960
intro 29961
dne 29962
subst 29812 29814 29818 29844 29963
intro 29964
gen 29965
mp 29804 29807 29966
intro 29967
mp 29794 3375 29968
intro 29969
gen 29970
mp 29695 3375 29971
intro 29972
dne 29973
mp 29778 3375 29974
intro 29975
gen 29976
mp 29698 29763 29977
intro 29978
dne 29979
mp 29691 3375 29980
intro 29981
gen 29982
mp 29609 29676 29983
intro 29984
dne 29985
intro 29986
intro 29987
gen 29988
mp 29624 29672 29989
mp 29612 29616 29990
intro 29991
intro 29992
gen 29993
gen 29994
mp 2449 29605 29995
intro 29996
s 153
* 17 29998
+ 29999 5
* 117 30000
s 30001
= 30002 1
* 5 413
* 1 30004
* 1 17
+ 30006 28705
+ 30005 30007
+ 51 30008
s 930
* 30010 29998
= 1 30011
= 30011 1
+ 51 28705
+ 51 30006
* 30014 30015
+ 51 1134
+ 51 28683
* 30017 30018
= 30019 1
+ 30005 28705
+ 30015 30021
* 5 28686
+ 30023 1134
+ 30018 30024
= 30025 1
+ 30006 30021
+ 51 30027
+ 28683 30024
+ 51 30029
= 30030 352
+ 30023 1
+ 28683 30032
+ 28683 1
+ 30023 30034
= 30033 30035
+ 1132 8
+ 1132 1
+ 5 30038
= 30037 30039
all 30040
spec 34 30006 3375
spec 30041 30005 30042
spec 30036 28705 30043
refl 30028
law 30045
subst 30031 30027 30008 30044 30046
+ 30018 1
+ 51 30034
= 30048 30049
spec 3989 30006 3990
spec 30050 30021 30051
subst 30026 30028 30009 30047 30052
* 51 30015
* 28705 30015
+ 30054 30055
* 51 30018
* 1134 30018
+ 30057 30058
= 30059 1
+ 30015 30055
+ 30018 30058
= 30062 30048
= 30058 1
+ 28705 30005
+ 1134 1
+ 1 1134
= 30066 30067
spec 15 28705 3375
spec 30068 30005 30069
* 28705 30006
+ 28990 30071
* 1134 51
* 1134 28683
+ 30073 30074
= 30075 1
+ 28705 30071
+ 1134 30074
= 30078 30066
= 30074 1
* 1 413
* 5 30081
* 5 1100
* 17 30083
= 30084 1
* 64 413
spec 28999 413 29000
* 59 413
* 69 1100
= 30089 19827
= 70 30006
spec 66 5 3375
spec 30091 1 30092
refl 30088
law 30094
subst 30090 59 64 30093 30095
= 1 30089
* 153 1
* 117 59
= 30098 30099
all 30100
spec 86 5 3375
spec 30101 1 30102
spec 84 413 30103
subst 30097 30088 30082 30104 30095
subst 30085 30088 30086 30096 30105
subst 30085 30086 30005 30087 30106
* 17 30006
* 5 30108
* 117 28683
* 17 30110
= 30111 70
= 30110 1
* 30006 17
* 28683 1
* 5 493
= 30115 30116
spec 85 17 28555
spec 30117 17 30118
* 70 17
* 153 117
= 30121 2268
= 493 2268
spec 66 17 3375
spec 30123 1 30124
refl 30120
law 30126
subst 30122 70 30006 30125 30127
= 1 30121
spec 28929 1 28930
spec 30100 17 30130
subst 30129 30120 30108 30131 30127
subst 30113 30120 30114 30128 30132
subst 30113 30114 30081 30119 30133
refl 30109
law 30135
subst 30112 30108 30081 30134 30136
* 17 493
= 29017 30138
spec 30101 17 30102
spec 30139 30006 30140
subst 30080 30109 30082 30137 30141
subst 30080 30082 30005 30107 30142
refl 30077
law 30144
subst 30079 30071 30005 30143 30145
+ 1 30074
= 30075 30147
spec 53 28705 3375
refl 30072
law 30150
subst 30148 28990 28705 30149 30151
subst 30076 30077 30065 30146 30152
* 1134 352
+ 30073 29017
= 30154 30155
* 7579 8
* 7579 5
+ 30158 28923
= 30157 30159
all 30160
spec 74 28705 3375
spec 30161 51 30162
spec 30156 30006 30163
subst 30064 30072 30065 30153 30164
subst 30064 30065 30021 30070 30165
refl 30061
law 30167
subst 30063 30055 30021 30166 30168
+ 1 30058
= 30059 30170
= 30057 1
* 51 30006
+ 4075 30173
* 51 28683
+ 4075 30175
= 30176 1
+ 51 30173
+ 51 30175
= 30179 352
spec 56 30006 3375
refl 30178
law 30182
subst 30180 30173 30006 30181 30183
+ 1 30175
= 30176 30185
refl 30174
law 30187
subst 30186 4075 51 4080 30188
subst 30177 30178 30015 30184 30189
spec 4092 30006 4098
subst 30172 30174 30015 30190 30191
refl 30056
law 30193
subst 30171 30054 30015 30192 30194
subst 30060 30061 30022 30169 30195
* 30017 1
+ 55 29017
= 30197 30198
spec 4116 28705 4117
spec 30199 30015 30200
subst 30020 30056 30022 30196 30201
subst 30020 30022 30009 30053 30202
* 30014 2414
* 30017 29998
= 30205 30197
= 29998 1
+ 30006 51
+ 1 28683
= 30034 30209
spec 15 30006 3375
spec 30210 51 30211
s 30006
+ 28683 51
= 1 30214
= 30214 1
+ 30006 0
s 30217
+ 28683 0
s 30219
= 30220 198
add0 30006
law 30222
refl 30218
law 30224
subst 30221 30217 30006 30223 30225
addS 30006 0
law 30227
subst 30216 30218 30213 30226 30228
refl 30208
law 30230
subst 30215 30208 30213 30229 30231
= 29998 198
refl 2414
law 30234
subst 30233 70 30006 30125 30235
subst 30207 30213 30208 30232 30236
subst 30207 30208 30015 30212 30237
refl 30204
law 30239
subst 30206 2414 30015 30238 30240
* 1 29998
= 30011 30242
= 30010 1
+ 28705 51
spec 30068 51 30069
s 28705
+ 1134 51
= 1 30248
= 30248 1
+ 28705 0
s 30251
+ 1134 0
s 30253
= 30254 198
add0 28705
law 30256
refl 30252
law 30258
subst 30255 30251 28705 30257 30259
addS 28705 0
law 30261
subst 30250 30252 30247 30260 30262
refl 30245
law 30264
subst 30249 30245 30247 30263 30265
= 30010 198
spec 30123 5 30124
refl 2419
law 30269
subst 30267 69 28705 30268 30270
subst 30244 30247 30245 30266 30271
subst 30244 30245 30014 30246 30272
refl 2420
law 30274
subst 30243 2419 30014 30273 30275
subst 30013 30204 30016 30241 30276
subst 30013 30016 30009 30203 30277
subst 30012 2420 30009 30278 30275
+ 30008 51
+ 28683 1134
+ 30023 30281
+ 30282 51
= 30283 1
+ 51 30007
+ 30005 30285
+ 30023 352
+ 51 30032
= 30287 30288
* 17 28708
+ 30290 8
+ 30290 1
+ 5 30292
= 30291 30293
all 30294
spec 34 30005 3375
spec 30295 51 30296
spec 30289 30007 30297
+ 30007 51
+ 30005 30299
+ 30281 51
+ 30023 30301
= 30302 30032
= 30301 1
+ 30006 30014
+ 28683 352
= 30306 30049
spec 30041 51 30042
spec 30307 28705 30308
+ 30006 30245
+ 28683 30248
= 30311 30034
refl 30310
law 30313
subst 30312 30245 30014 30246 30314
+ 30281 1
+ 28683 30066
= 30316 30317
+ 1132 5
+ 30319 1
= 30320 30037
all 30321
spec 23 30006 3375
spec 30322 28705 30323
spec 30318 51 30324
subst 30304 30310 30305 30315 30325
subst 30304 30305 30285 30309 30326
refl 30300
law 30328
subst 30303 30299 30285 30327 30329
+ 30282 1
+ 30023 30316
= 30331 30332
+ 30290 5
+ 30334 1
= 30335 30291
all 30336
spec 23 30005 3375
spec 30337 30007 30338
spec 30333 51 30339
subst 30284 30300 30286 30330 30340
subst 30284 30286 30009 30298 30341
s 30008
= 1 30283
+ 30008 0
s 30345
+ 30282 0
s 30347
= 30348 198
add0 30008
law 30350
refl 30346
law 30352
subst 30349 30345 30008 30351 30353
addS 30008 0
law 30355
subst 30284 30346 30343 30354 30356
refl 30280
law 30358
subst 30344 30280 30343 30357 30359
= 30002 198
= 30001 1
* 1 28705
+ 30363 5
+ 1 30364
* 17 30365
* 5 1134
+ 30367 17
+ 5 30368
* 117 30369
= 30370 1
* 17 30364
+ 70 30372
* 117 30368
+ 153 30374
= 30375 1
+ 30006 30372
+ 28683 30374
= 30378 30034
= 30374 1
* 17 30363
+ 30381 69
* 117 30367
+ 30383 930
= 30384 1
+ 30005 69
+ 30023 930
= 30387 30032
refl 30386
law 30389
subst 30388 69 28705 30268 30390
+ 1 930
= 30384 30392
= 30383 1
* 17 28705
* 1 30395
* 5 29376
= 30397 59
= 29376 1
* 28705 17
spec 30139 17 30140
* 69 17
= 29382 2268
refl 30402
law 30404
subst 30403 69 28705 30268 30405
= 1 29382
* 930 1
* 117 70
= 30408 30409
spec 28929 5 28930
spec 30410 17 30411
subst 30407 30402 30395 30412 30405
subst 30399 30402 30400 30406 30413
subst 30399 30400 30004 30401 30414
refl 30396
law 30416
subst 30398 30395 30004 30415 30417
* 30006 28705
spec 30117 28705 30118
* 70 28705
* 153 1134
= 30422 28685
refl 30421
law 30424
subst 30423 70 30006 30125 30425
= 1 30422
spec 30100 28705 30130
subst 30427 30421 30381 30428 30425
subst 30394 30421 30419 30426 30429
subst 30394 30419 30396 30420 30430
subst 30394 30396 30005 30418 30431
refl 30382
law 30433
subst 30393 30381 30005 30432 30434
subst 30385 30386 30021 30391 30435
+ 30367 1
* 117 30437
+ 30383 493
= 30438 30439
spec 19652 30363 19653
spec 30440 5 30441
subst 30380 30382 30021 30436 30442
refl 30377
law 30444
subst 30379 30372 30021 30443 30445
+ 1 30374
= 30375 30447
refl 30373
law 30449
subst 30448 70 30006 30125 30450
subst 30376 30377 30027 30446 30451
spec 19652 1 19653
spec 28089 30364 30453
subst 30371 30373 30027 30452 30454
subst 30371 30027 30008 30044 30455
= 30001 493
= 30000 1
+ 30364 1
+ 30368 5
= 30460 1
+ 30363 13
+ 30367 8
+ 5 30437
= 30463 30464
* 17 7579
+ 30466 8
+ 30466 1
+ 5 30468
= 30467 30469
all 30470
spec 34 30363 3375
spec 30471 1 30472
spec 30465 5 30473
+ 30363 8
+ 30367 18
= 30476 30437
refl 30475
law 30478
subst 30477 8 13 28272 30479
+ 30368 1
+ 30367 25
= 30481 30482
+ 30466 5
+ 30484 1
= 30485 30467
all 30486
spec 23 30363 3375
spec 30487 5 30488
spec 30483 1 30489
subst 30461 30475 30462 30480 30490
subst 30461 30462 30365 30474 30491
= 30000 13
= 29999 1
* 5 30015
* 17 30018
= 30496 1
+ 5 30363
spec 27425 30363 27426
* 5 30006
+ 16826 30500
* 17 28683
+ 2783 30502
= 30503 1
+ 5 30500
+ 17 30502
= 30506 25
= 30502 1
* 64 17
spec 28999 17 29000
* 59 17
* 69 117
= 30512 2268
refl 30511
law 30514
subst 30513 59 64 30093 30515
= 1 30512
spec 84 17 30103
subst 30517 30511 30500 30518 30515
subst 30508 30511 30509 30516 30519
subst 30508 30509 30363 30510 30520
refl 30505
law 30522
subst 30507 30500 30363 30521 30523
+ 1 30502
= 30503 30525
refl 30501
law 30527
subst 30526 16826 5 16860 30528
subst 30504 30505 30498 30524 30529
spec 28105 30006 28106
subst 30497 30501 30498 30530 30531
subst 30497 30498 30364 30499 30532
= 29999 70
refl 2415
law 30535
subst 30534 2414 30015 30238 30536
subst 30494 30495 30364 30533 30537
refl 2416
law 30539
subst 30493 2415 30364 30538 30540
subst 30458 30459 30365 30492 30541
refl 2417
law 30543
subst 30457 2416 30365 30542 30544
subst 30362 30366 30008 30456 30545
refl 2418
law 30547
subst 30361 2417 30008 30546 30548
subst 30003 30343 30280 30360 30549
subst 30003 30280 30009 30342 30550
subst 30003 30009 2420 30279 30551
gen 30552
gen 30553
gen 30554
mp 2424 29997 30555
intro 30556
* 26595 5
* 26072 1
s 30559
= 30558 30560
imp 30561 89
all 30562
imp 30563 89
imp 30564 89
all 30565
imp 30566 89
= 58 230
imp 30568 89
all 30569
spec 26901 198 3375
spec 513 1 3375
mp 513 30571 30572
= 118 132
imp 30574 89
all 30575
imp 30576 89
imp 2544 191
imp 26729 30578
spec 29657 17 29658
spec 30579 117 30580
+ 198 5
= 30582 17
spec 490 5 3375
+ 6 17
= 30585 1
+ 51 13
+ 173 5
= 1 30588
= 30588 1
+ 22169 5
= 30591 1
+ 51 18
= 30593 352
refl 3987
law 30595
subst 30594 8 13 28272 30596
+ 22169 1
+ 51 25
= 30598 30599
spec 3989 5 3990
spec 30600 1 30601
subst 30592 3987 30587 30597 30602
= 30588 13
= 173 1
+ 5 51
spec 27425 51 27426
+ 17 51
= 1 30608
= 30608 1
s 16833
+ 17 0
s 30612
= 30613 198
refl 30611
law 30615
subst 30614 16833 5 16835 30616
addS 5 0
law 30618
subst 30610 30611 6 30617 30619
refl 30606
law 30621
subst 30609 30606 6 30620 30622
subst 30605 30606 3985 30607 30623
refl 7
law 30625
subst 30604 6 3985 30624 30626
subst 30590 3986 30587 30603 30627
subst 30589 7 30587 30628 30626
+ 352 5
spec 3989 1 3990
spec 3988 5 30631
= 30585 42
= 6 1
+ 1 51
spec 15 1 3375
spec 14 51 30636
= 1 30606
= 30606 1
+ 1 0
s 30640
= 30611 198
add0 1
law 30643
refl 30641
law 30645
subst 30642 30640 1 30644 30646
addS 1 0
law 30648
subst 30639 30641 198 30647 30649
refl 30635
law 30651
subst 30638 30635 198 30650 30652
subst 30634 30635 352 30637 30653
refl 30582
law 30655
subst 30633 198 352 30654 30656
subst 30586 30630 30587 30632 30657
subst 30586 30587 7 30629 30658
subst 30586 7 17 3375 30659
mp 30583 30584 30660
intro 30661
mp 492 30581 30662
mp 30577 30663 3375
mp 929 30573 30664
* 27052 5
s 29920
= 30666 30667
imp 30668 89
all 30669
imp 30670 89
imp 30671 89
all 30672
imp 30673 89
* 26595 1
* 26594 26594
* 26594 30676
s 30677
= 30675 30678
imp 30679 89
all 30680
= 352 26594
imp 30682 89
all 30683
imp 30684 89
spec 2372 2392 3375
= 352 236
imp 30687 89
all 30688
imp 30689 89
imp 907 30690
imp 27624 30691
spec 2331 173 3375
spec 30692 230 30693
mp 27620 30694 27655
mp 357 30695 3375
mp 30685 30686 30696
* 1270 5
s 29905
= 30698 30699
imp 30700 89
all 30701
imp 30702 89
imp 30703 89
all 30704
imp 30705 89
* 228 17
* 228 27051
* 30707 30708
+ 30709 5
* 27052 30710
= 30711 30667
imp 30712 89
all 30713
imp 30714 89
* 251 5
* 251 26594
* 30716 30717
+ 30718 1
spec 30704 30719 3375
* 26595 30719
* 26072 30718
s 30722
= 30721 30723
spec 30713 30718 3375
= 30711 1
* 26595 30718
+ 30727 30675
* 27052 30709
+ 30729 30666
= 30730 1
+ 30727 30678
* 27051 27051
* 27051 30733
s 30734
+ 30729 30735
= 30736 1
* 2497 30718
s 30738
+ 30727 30739
* 25985 30709
s 30741
+ 30729 30742
= 30743 1
+ 26595 2497
* 30745 30718
s 30746
+ 27052 25985
* 30748 30709
s 30749
* 1 30709
s 30751
= 30750 30752
= 1 26101
= 26101 1
+ 251 173
* 30756 353
s 30757
+ 228 251
* 30759 398
s 30760
= 30761 1
+ 26594 2497
s 30763
= 1 30748
+ 27052 1
+ 27051 1
s 30767
= 30766 30768
spec 11 26594 3375
spec 30769 2497 30770
refl 30745
law 30772
subst 30765 30745 30764 30771 30773
= 30761 198
* 30759 1
+ 239 256
= 30776 30777
+ 231 5
* 30779 1
* 231 1
+ 30781 59
= 30780 30782
all 30783
spec 80 251 3375
spec 30784 173 30785
spec 30778 353 30786
refl 30758
law 30788
subst 30775 30757 30763 30787 30789
subst 30762 30764 30745 30774 30790
s 14790
= 26101 30792
+ 251 17
s 30794
= 1 30759
addS 251 17
law 30797
refl 30756
law 30799
subst 30796 30756 30795 30798 30800
= 231 198
+ 228 117
= 1 30803
refl 30794
law 30805
subst 30804 30794 132 3375 30806
refl 228
law 30808
subst 30802 132 30794 30807 30809
subst 28234 30795 30756 30801 30810
refl 26072
law 30812
subst 30793 228 30756 30811 30813
subst 30755 30758 30745 30791 30814
subst 30754 26072 30745 30815 30813
refl 30747
law 30817
subst 30753 30745 26072 30816 30818
+ 30727 30738
s 30820
+ 30729 30741
s 30822
= 30823 198
= 1 30749
* 30748 1
* 27052 1
* 25985 1
+ 30827 30828
= 30826 30829
+ 1270 5
* 30831 1
* 1270 1
+ 30833 59
= 30832 30834
all 30835
spec 80 26595 3375
spec 30836 2497 30837
spec 30830 30718 30838
refl 30746
law 30840
subst 30825 30746 30820 30839 30841
refl 30821
law 30843
subst 30824 30820 30746 30842 30844
addS 30727 30738
law 30846
subst 30744 30821 30747 30845 30847
subst 30744 30747 30723 30819 30848
+ 30729 198
= 30736 30850
= 1 30741
= 30741 1
* 173 30716
* 353 30717
* 30854 30855
* 398 30708
* 1 30857
= 30858 30734
* 251 30707
= 1 30860
= 30860 1
* 173 5
* 251 30863
* 251 17
* 228 30865
= 30866 239
refl 30864
law 30868
subst 30867 30863 353 3375 30869
+ 30367 28683
+ 28705 30871
+ 5 30872
= 1 30866
= 30866 1
+ 5 28705
* 22189 30876
* 28213 28688
= 30878 1
+ 30876 30871
+ 28688 1
+ 17 30066
= 30881 30882
spec 27981 28705 27982
spec 30883 30871 30884
* 51 30876
* 117 30876
+ 30886 30887
* 51 28688
* 132 28688
+ 30889 30890
= 30891 1
+ 30876 30887
+ 28688 30890
= 30894 30881
= 30890 1
+ 28683 30367
+ 1 1132
= 30038 30898
spec 15 28683 3375
spec 30899 30367 30900
* 117 28705
+ 153 30902
* 132 1134
+ 151 30904
= 30905 1
+ 28683 30902
+ 1132 30904
= 30908 30038
= 30904 1
* 5 930
* 17 966
= 30912 70
refl 30911
law 30914
subst 30913 930 1134 19614 30915
* 28683 17
* 1132 1
* 17 771
= 30918 30919
spec 30101 117 30102
spec 30920 17 30921
* 153 17
* 151 117
= 30924 2268
refl 30923
law 30926
subst 30925 153 28683 29417 30927
= 1 30924
* 151 1
* 132 70
= 30930 30931
spec 29392 5 29393
spec 30932 17 30933
subst 30929 30923 30902 30934 30927
subst 30910 30923 30917 30928 30935
subst 30910 30917 30911 30922 30936
subst 30910 30911 30367 30916 30937
refl 30907
law 30939
subst 30909 30902 30367 30938 30940
+ 1 30904
= 30905 30942
refl 30903
law 30944
subst 30943 153 28683 29417 30945
subst 30906 30907 30897 30941 30946
* 132 25
+ 151 771
= 30948 30949
spec 9083 5 9084
spec 30950 28705 30951
subst 30896 30903 30897 30947 30952
subst 30896 30897 30871 30901 30953
refl 30893
law 30955
subst 30895 30887 30871 30954 30956
+ 1 30890
= 30891 30958
= 30889 1
* 51 28705
+ 376 30961
+ 19730 19344
= 30963 1
+ 5 30961
+ 17 19344
= 30966 25
spec 56 28705 3375
refl 30965
law 30969
subst 30967 30961 28705 30968 30970
+ 1 19344
= 30963 30972
refl 30962
law 30974
subst 30973 376 5 29474 30975
subst 30964 30965 30876 30971 30976
spec 29481 28705 29482
subst 30960 30962 30876 30977 30978
refl 30888
law 30980
subst 30959 30886 30876 30979 30981
subst 30892 30893 30880 30957 30982
spec 29576 30876 29577
subst 30879 30888 30880 30983 30984
subst 30879 30880 30873 30885 30985
* 22189 30863
* 28213 30865
= 30988 29574
= 30865 1
* 22169 5
* 22189 17
= 30992 1
+ 376 69
+ 19730 930
= 30995 1
+ 5 69
+ 17 930
= 30998 25
refl 30997
law 31000
subst 30999 69 28705 30268 31001
= 30995 30392
refl 30994
law 31004
subst 31003 376 5 29474 31005
subst 30996 30997 30876 31002 31006
= 29555 29558
spec 4116 17 4117
spec 31008 5 31009
subst 30993 30994 30876 31007 31010
= 30865 30006
= 251 1
spec 26563 51 26564
= 1 29045
= 29045 1
= 29050 198
add0 17
law 31018
refl 30613
law 31020
subst 31017 30612 17 31019 31021
addS 17 0
law 31023
subst 31016 30613 173 31022 31024
refl 30608
law 31026
subst 31015 30608 173 31025 31027
subst 31013 30608 22169 31014 31028
refl 30863
law 31030
subst 31012 173 22169 31029 31031
subst 30990 30991 30876 31011 31032
refl 30987
law 31034
subst 30989 30863 30876 31033 31035
* 1 30865
= 30866 31037
subst 31038 251 22189 29063 30869
subst 30875 30987 30877 31036 31039
subst 30875 30877 30873 30986 31040
subst 30874 30864 30873 31041 30869
+ 5 28683
* 22169 31043
+ 17 1132
* 22189 31045
= 31046 1
+ 28705 30367
+ 31043 31048
+ 1134 30466
+ 31045 31050
= 31051 1
+ 28683 31048
+ 5 31053
+ 1132 31050
+ 17 31055
= 31056 25
= 31055 1
+ 28705 30897
+ 1132 30466
+ 1134 31060
= 31061 30066
refl 31059
law 31063
subst 31062 30897 30871 30901 31064
+ 1132 30066
+ 1134 30038
= 31066 31067
+ 28816 8
+ 28816 1
+ 5 31070
= 31069 31071
all 31072
spec 34 28683 3375
spec 31073 28705 31074
spec 31068 30367 31075
subst 31058 31059 30872 31065 31076
refl 31054
law 31078
subst 31057 31053 30872 31077 31079
+ 31045 1
+ 17 30038
= 31081 31082
spec 27981 28683 27982
spec 31083 31048 31084
subst 31052 31054 30873 31080 31085
* 51 31043
* 17 31043
+ 31087 31088
* 51 31045
* 117 31045
+ 31090 31091
= 31092 1
+ 31043 31088
+ 31045 31091
= 31095 31081
= 31091 1
+ 69 30502
* 117 1132
+ 930 31099
= 31100 1
+ 28705 30502
+ 1134 31099
= 31103 30066
= 31099 1
* 28705 117
spec 30139 117 30140
* 930 132
= 31108 19611
refl 30512
law 31110
subst 31109 69 28705 30268 31111
= 1 31108
spec 30410 117 30411
subst 31113 30512 30502 31114 31111
subst 31105 30512 31106 31112 31115
subst 31105 31106 30367 31107 31116
refl 31102
law 31118
subst 31104 30502 30367 31117 31119
+ 1 31099
= 31100 31121
refl 31098
law 31123
subst 31122 69 28705 30268 31124
subst 31101 31102 31048 31120 31125
* 117 25
+ 930 493
= 31127 31128
spec 19652 5 19653
spec 31129 28683 31130
subst 31097 31098 31048 31126 31131
refl 31094
law 31133
subst 31096 31088 31048 31132 31134
+ 1 31091
= 31092 31136
= 31090 1
+ 376 30175
* 51 1132
+ 19730 31140
= 31141 1
+ 5 30175
+ 17 31140
= 31144 25
spec 56 28683 3375
refl 31143
law 31147
subst 31145 30175 28683 31146 31148
+ 1 31140
= 31141 31150
refl 31139
law 31152
subst 31151 376 5 29474 31153
subst 31142 31143 31043 31149 31154
spec 29481 28683 29482
subst 31138 31139 31043 31155 31156
refl 31089
law 31158
subst 31137 31087 31043 31157 31159
subst 31093 31094 31049 31135 31160
spec 31008 31043 31009
subst 31047 31089 31049 31161 31162
subst 31047 31049 30873 31086 31163
* 22169 30716
* 22189 30707
= 31166 29555
= 30707 1
* 22189 5
* 28213 17
= 31170 1
+ 376 153
+ 19730 151
= 31173 1
+ 5 153
+ 17 151
= 31176 25
refl 31175
law 31178
subst 31177 153 28683 29417 31179
+ 1 151
= 31173 31181
refl 31172
law 31183
subst 31182 376 5 29474 31184
subst 31174 31175 31043 31180 31185
spec 29576 5 29577
subst 31171 31172 31043 31186 31187
= 30707 30006
refl 30716
law 31190
subst 31189 251 22189 29063 31191
subst 31168 31169 31043 31188 31192
refl 31165
law 31194
subst 31167 30716 31043 31193 31195
* 1 30707
= 30860 31197
refl 30854
law 31199
subst 31198 173 22169 31029 31200
subst 30862 31165 31044 31196 31201
subst 30862 31044 30873 31164 31202
subst 30862 30873 30864 31042 31203
subst 30862 30864 26594 30870 31204
subst 30861 30854 26594 31205 31200
* 27051 1
= 31207 30734
= 1 30857
= 30857 1
* 353 251
* 31211 26594
* 398 228
* 31213 27051
* 1 27051
= 31214 31215
= 548 14790
spec 66 353 3375
spec 31217 251 31218
refl 31212
law 31220
subst 31216 31211 26594 31219 31221
= 1 31214
* 31213 1
* 398 239
= 31224 31225
* 1831 1
* 395 59
= 31227 31228
all 31229
spec 86 353 3375
spec 31230 251 31231
spec 31226 26594 31232
subst 31223 31212 30855 31233 31221
subst 31210 31212 30676 31222 31234
refl 30855
law 31236
subst 31209 30855 30676 31235 31237
refl 30677
law 31239
subst 31208 30676 30855 31238 31240
subst 30859 26594 30854 31206 31241
* 30707 1
* 25985 31243
* 30860 548
= 31244 31245
* 26031 59
* 236 646
= 31247 31248
all 31249
* 231 17
* 31251 59
* 2241 70
= 31252 31253
all 31254
all 31255
spec 2379 173 3375
spec 31256 353 31257
spec 31250 30716 31258
spec 31246 30717 31259
subst 30853 30856 30677 31242 31260
refl 30738
law 31262
subst 30852 30738 30677 31261 31263
refl 30732
law 31265
subst 30851 30677 30738 31264 31266
subst 30737 30740 30723 30849 31267
+ 30729 1
= 30730 31269
refl 30728
law 31271
subst 31270 30675 30678 3375 31272
subst 30731 30732 30723 31268 31273
+ 30709 1
* 27052 31275
+ 30729 30827
= 31276 31277
* 1270 8
+ 30698 30833
= 31279 31280
all 31281
spec 74 26595 3375
spec 31282 30718 31283
spec 31278 1 31284
subst 30726 30728 30723 31274 31285
mp 30724 30725 31286
intro 31287
mp 30715 30720 31288
intro 31289
mp 30706 3375 31290
intro 31291
gen 31292
mp 30681 30697 31293
intro 31294
dne 31295
mp 30674 3375 31296
intro 31297
gen 31298
mp 30570 30665 31299
intro 31300
dne 31301
mp 30567 3375 31302
intro 31303
gen 31304
mp 223 3375 31305
intro 31306
dne 31307
intro 31308
intro 31309
intro 31310
intro 31311
gen 31312
gen 31313
gen 31314
gen 31315
mp 2413 30557 31316
intro 31317
* 966 69
= 31319 1
* 117 83
* 117 69
* 132 31322
= 31323 1
* 117 28998
* 151 153
= 1 31326
spec 30932 70 30933
refl 2375
law 31329
subst 31327 2375 31325 31328 31330
= 31323 771
= 31322 1
* 17 153
= 1 31334
= 31334 1
= 31334 70
refl 28998
law 31338
subst 31337 70 30006 30125 31339
subst 31336 30500 30363 30521 31340
subst 31335 28998 30363 31341 31339
* 17 64
= 30902 1
* 1 69
= 30911 59
refl 31345
law 31347
subst 31346 69 28705 30268 31348
* 30006 5
spec 30117 5 30118
* 70 5
= 30923 30006
refl 31352
law 31354
subst 31353 70 30006 30125 31355
= 1 30923
spec 30100 5 30130
subst 31357 31352 31343 31358 31355
subst 31344 31352 31350 31356 31359
subst 31344 31350 31345 31351 31360
subst 31344 31345 30363 31349 31361
= 31322 493
refl 83
law 31364
subst 31363 59 64 30093 31365
subst 31333 31343 30363 31362 31366
subst 31333 30363 28998 31342 31367
refl 31321
law 31369
subst 31332 83 28998 31368 31370
subst 31324 31325 2375 31331 31371
spec 29391 59 29394
subst 31320 31321 2375 31372 31373
gen 31374
gen 31375
gen 31376
gen 31377
mp 2380 31318 31378
intro 31379
spec 908 1 3375
mp 907 31381 3375
* 173 1
* 17 413
s 31384
= 31383 31385
imp 31386 89
all 31387
imp 31388 89
s 59
* 6 31390
= 31391 2367
spec 31387 31390 3375
s 64
* 198 31394
* 1 734
s 31396
= 31395 31397
subst 1020 5 198 3375 4267
* 6 5
s 31400
* 25238 31401
= 31402 1
+ 734 31396
+ 734 31404
+ 734 31405
+ 1 31406
+ 1 31407
+ 1 31408
+ 51 31409
+ 51 31410
* 198 198
* 198 31412
s 31413
* 6 6
* 6 31415
s 31416
= 1 31417
= 31417 1
+ 31410 51
+ 397 2366
+ 397 31421
+ 397 31422
+ 5 31423
+ 5 31424
+ 5 31425
+ 51 31426
+ 31427 51
= 31428 1
+ 31409 51
+ 51 31430
+ 31426 51
+ 51 31432
= 31433 352
= 31432 1
+ 51 31408
+ 1 31436
spec 29511 31408 29513
+ 31408 51
+ 1 31439
+ 31425 51
+ 5 31441
= 31442 8
= 31441 1
+ 51 31407
+ 1 31445
spec 29511 31407 29513
+ 31407 51
+ 1 31448
+ 31424 51
+ 5 31450
= 31451 8
= 31450 1
+ 51 31406
+ 1 31454
spec 29511 31406 29513
+ 31406 51
+ 1 31457
+ 31423 51
+ 5 31459
= 31460 8
= 31459 1
+ 51 31405
+ 734 31463
+ 397 352
+ 397 1
+ 51 31466
= 31465 31467
+ 413 8
+ 413 1
+ 5 31470
= 31469 31471
all 31472
spec 34 734 3375
spec 31473 51 31474
spec 31468 31405 31475
+ 31405 51
+ 734 31477
+ 31422 51
+ 397 31479
= 31480 31466
= 31479 1
+ 51 31404
+ 734 31483
spec 31468 31404 31475
+ 31404 51
+ 734 31486
+ 31421 51
+ 397 31488
= 31489 31466
= 31488 1
+ 51 31396
+ 734 31492
spec 31468 31396 31475
+ 31396 51
+ 734 31495
+ 2366 51
+ 397 31497
= 31498 31466
+ 2366 1
+ 1 2366
= 31500 31501
spec 15 31396 3375
spec 31502 51 31503
refl 31496
law 31505
subst 31499 31495 31492 31504 31506
+ 31421 1
+ 397 31500
= 31508 31509
+ 413 5
+ 31511 1
= 31512 31469
all 31513
spec 23 734 3375
spec 31514 31396 31515
spec 31510 51 31516
subst 31491 31496 31493 31507 31517
subst 31491 31493 31483 31494 31518
refl 31487
law 31520
subst 31490 31486 31483 31519 31521
+ 31422 1
+ 397 31508
= 31523 31524
spec 31514 31404 31515
spec 31525 51 31526
subst 31482 31487 31484 31522 31527
subst 31482 31484 31463 31485 31528
refl 31478
law 31530
subst 31481 31477 31463 31529 31531
+ 31423 1
+ 397 31523
= 31533 31534
spec 31514 31405 31515
spec 31535 51 31536
subst 31462 31478 31464 31532 31537
subst 31462 31464 31454 31476 31538
refl 31458
law 31540
subst 31461 31457 31454 31539 31541
+ 31424 1
+ 5 31533
= 31543 31544
spec 22 31406 28024
spec 31545 51 31546
subst 31453 31458 31455 31542 31547
subst 31453 31455 31445 31456 31548
refl 31449
law 31550
subst 31452 31448 31445 31549 31551
+ 31425 1
+ 5 31543
= 31553 31554
spec 22 31407 28024
spec 31555 51 31556
subst 31444 31449 31446 31552 31557
subst 31444 31446 31436 31447 31558
refl 31440
law 31560
subst 31443 31439 31436 31559 31561
+ 31426 1
+ 5 31553
= 31563 31564
spec 22 31408 28024
spec 31565 51 31566
subst 31435 31440 31437 31562 31567
subst 31435 31437 31410 31438 31568
refl 31431
law 31570
subst 31434 31430 31410 31569 31571
+ 31427 1
+ 51 31563
= 31573 31574
spec 3989 31409 3990
spec 31575 51 31576
subst 31429 31431 31411 31572 31577
s 31410
= 1 31428
+ 31410 0
s 31581
+ 31427 0
s 31583
= 31584 198
add0 31410
law 31586
refl 31582
law 31588
subst 31585 31581 31410 31587 31589
addS 31410 0
law 31591
subst 31429 31582 31579 31590 31592
refl 31420
law 31594
subst 31580 31420 31579 31593 31595
= 31417 198
= 31416 1
+ 1 734
+ 1 31599
+ 51 31600
* 352 31601
+ 5 397
+ 5 31603
+ 51 31604
* 3985 31605
= 31606 1
+ 1 31405
+ 31601 31608
+ 5 31422
+ 31605 31610
= 31611 1
+ 31600 31608
+ 51 31613
+ 31604 31610
+ 51 31615
= 31616 352
= 31615 1
+ 31599 31608
+ 1 31619
+ 31603 31610
+ 5 31621
= 31622 8
= 31621 1
+ 734 31608
+ 1 31625
+ 397 31610
+ 5 31627
= 31628 8
+ 397 8
+ 5 31466
= 31630 31631
spec 31473 1 31474
spec 31632 31405 31633
refl 31626
law 31635
subst 31629 31625 31407 31634 31636
+ 31603 1
= 31638 31631
spec 22 734 28024
spec 31639 31608 31640
subst 31624 31626 31408 31637 31641
refl 31620
law 31643
subst 31623 31619 31408 31642 31644
+ 31604 1
+ 5 31638
= 31646 31647
spec 22 31599 28024
spec 31648 31608 31649
subst 31618 31620 31409 31645 31650
refl 31614
law 31652
subst 31617 31613 31409 31651 31653
+ 31605 1
+ 51 31646
= 31655 31656
spec 3989 31600 3990
spec 31657 31608 31658
subst 31612 31614 31410 31654 31659
* 51 31601
* 1 31601
+ 31661 31662
* 51 31605
* 5 31605
+ 31664 31665
= 31666 1
+ 31601 31662
+ 31605 31665
= 31669 31655
= 31665 1
* 1 31600
+ 52 31672
* 5 31604
+ 16826 31674
= 31675 1
+ 1 31672
+ 5 31674
= 31678 8
= 31674 1
* 1 31599
+ 734 31681
* 5 31603
+ 397 31683
= 31684 31466
* 5 8
+ 397 59
= 31686 31687
spec 73 1 28126
spec 31688 734 31689
refl 31682
law 31691
subst 31685 31681 31404 31690 31692
spec 31688 31599 31689
subst 31680 31682 31405 31693 31694
refl 31677
law 31696
subst 31679 31672 31405 31695 31697
+ 1 31674
= 31675 31699
refl 31673
law 31701
subst 31700 52 1 16904 31702
subst 31676 31677 31608 31698 31703
spec 28140 31600 28141
subst 31671 31673 31608 31704 31705
refl 31668
law 31707
subst 31670 31662 31608 31706 31708
+ 1 31665
= 31666 31710
= 31664 1
* 51 31600
+ 4075 31713
* 51 31604
+ 4075 31715
= 31716 1
+ 51 31713
+ 51 31715
= 31719 352
= 31715 1
* 51 31599
+ 55 31722
* 51 31603
+ 376 31724
= 31725 1
+ 1 31722
+ 5 31724
= 31728 8
= 31724 1
* 51 734
+ 55 31731
* 51 397
+ 376 31733
= 31734 1
+ 1 31731
+ 5 31733
= 31737 8
spec 56 734 3375
refl 31736
law 31740
subst 31738 31731 734 31739 31741
+ 1 31733
= 31734 31743
refl 31732
law 31745
subst 31744 55 1 28615 31746
subst 31735 31736 31599 31742 31747
spec 4096 1 4097
spec 4095 734 31749
subst 31730 31732 31599 31748 31750
refl 31727
law 31752
subst 31729 31722 31599 31751 31753
+ 1 31724
= 31725 31755
refl 31723
law 31757
subst 31756 55 1 28615 31758
subst 31726 31727 31600 31754 31759
spec 4095 31599 31749
subst 31721 31723 31600 31760 31761
refl 31718
law 31763
subst 31720 31713 31600 31762 31764
+ 1 31715
= 31716 31766
refl 31714
law 31768
subst 31767 4075 51 4080 31769
subst 31717 31718 31601 31765 31770
spec 4092 31600 4098
subst 31712 31714 31601 31771 31772
refl 31663
law 31774
subst 31711 31661 31601 31773 31775
subst 31667 31668 31609 31709 31776
spec 4116 1 4117
spec 4115 31601 31778
subst 31607 31663 31609 31777 31779
subst 31607 31609 31410 31660 31780
* 352 31412
* 3985 31415
= 31783 4113
= 31415 1
* 352 352
* 3985 3985
= 31787 1
+ 352 31599
spec 3988 31599 30631
* 1 352
+ 4090 31791
* 51 3985
* 5 3985
+ 31793 31794
= 31795 1
+ 352 31791
+ 3985 31794
= 31798 3986
= 31794 1
+ 52 734
+ 16826 397
+ 1 397
= 31802 31803
refl 31801
law 31805
subst 31804 52 1 16904 31806
spec 28140 1 28141
subst 31800 31801 31599 31807 31808
refl 31797
law 31810
subst 31799 31791 31599 31809 31811
+ 1 31794
= 31795 31813
= 31793 1
+ 4075 376
= 31816 1
+ 51 55
+ 51 376
= 31819 352
refl 31818
law 31821
subst 31820 55 1 28615 31822
+ 1 376
= 31816 31824
refl 4091
law 31826
subst 31825 4075 51 4080 31827
subst 31817 31818 352 31823 31828
spec 4092 1 4098
subst 31815 4091 352 31829 31830
refl 31792
law 31832
subst 31814 4090 352 31831 31833
subst 31796 31797 31789 31812 31834
spec 4115 352 31778
subst 31788 31792 31789 31835 31836
subst 31788 31789 31601 31790 31837
* 352 198
* 3985 6
= 31840 4113
refl 31839
law 31842
subst 31841 198 352 30654 31843
* 1 6
= 31415 31845
refl 31412
law 31847
subst 31846 198 352 30654 31848
subst 31785 31839 31786 31844 31849
subst 31785 31786 31601 31838 31850
refl 31782
law 31852
subst 31784 31412 31601 31851 31853
* 1 31415
= 31416 31855
refl 31413
law 31857
subst 31856 198 352 30654 31858
subst 31598 31782 31602 31854 31859
subst 31598 31602 31410 31781 31860
refl 31414
law 31862
subst 31597 31413 31410 31861 31863
subst 31419 31579 31420 31596 31864
subst 31419 31420 31411 31578 31865
subst 31418 31414 31411 31866 31863
+ 51 31599
* 3983 31868
+ 51 3985
+ 51 31603
* 31870 31871
= 31872 1
+ 1 31608
+ 51 31874
+ 31868 31875
+ 5 31610
+ 51 31877
+ 31871 31878
= 31879 1
+ 31599 31875
+ 51 31881
+ 31603 31878
+ 51 31883
= 31884 352
= 31883 1
+ 734 31875
+ 1 31887
+ 397 31878
+ 5 31889
= 31890 8
= 31889 1
+ 734 31874
+ 51 31893
+ 397 31877
+ 51 31895
= 31896 352
= 31895 1
spec 31632 31608 31633
subst 31898 31626 31408 31637 31899
refl 31894
law 31901
subst 31897 31893 31408 31900 31902
spec 31468 31874 31475
subst 31892 31894 31436 31903 31904
refl 31888
law 31906
subst 31891 31887 31436 31905 31907
spec 31639 31875 31640
subst 31886 31888 31437 31908 31909
subst 31886 31437 31410 31438 31910
refl 31882
law 31912
subst 31885 31881 31410 31911 31913
+ 31871 1
+ 51 31638
= 31915 31916
spec 3989 31599 3990
spec 31917 31875 31918
subst 31880 31882 31411 31914 31919
* 51 31868
* 352 31868
+ 31921 31922
* 51 31871
* 3985 31871
+ 31924 31925
= 31926 1
+ 31868 31922
+ 31871 31925
= 31929 31915
= 31925 1
+ 1 31404
+ 31868 31932
+ 5 31421
+ 31871 31934
= 31935 1
+ 31599 31932
+ 51 31937
+ 31603 31934
+ 51 31939
= 31940 352
= 31939 1
+ 734 31932
+ 1 31943
+ 397 31934
+ 5 31945
= 31946 8
spec 31632 31404 31633
refl 31944
law 31949
subst 31947 31943 31608 31948 31950
spec 31639 31932 31640
subst 31942 31944 31874 31951 31952
refl 31938
law 31954
subst 31941 31937 31874 31953 31955
spec 31917 31932 31918
subst 31936 31938 31875 31956 31957
* 1 31868
+ 31921 31959
* 5 31871
+ 31924 31961
= 31962 1
+ 31868 31959
+ 31871 31961
= 31965 31915
= 31961 1
+ 52 31681
+ 16826 31683
= 31969 1
+ 1 31681
+ 5 31683
= 31972 8
refl 31971
law 31974
subst 31973 31681 31404 31690 31975
+ 1 31683
= 31969 31977
refl 31968
law 31979
subst 31978 52 1 16904 31980
subst 31970 31971 31932 31976 31981
spec 28140 31599 28141
subst 31967 31968 31932 31982 31983
refl 31964
law 31985
subst 31966 31959 31932 31984 31986
+ 1 31961
= 31962 31988
= 31924 1
+ 4075 31722
+ 4075 31724
= 31992 1
+ 51 31722
+ 51 31724
= 31995 352
refl 31994
law 31997
subst 31996 31722 31599 31751 31998
= 31992 31755
refl 31991
law 32001
subst 32000 4075 51 4080 32002
subst 31993 31994 31868 31999 32003
spec 4092 31599 4098
subst 31990 31991 31868 32004 32005
refl 31960
law 32007
subst 31989 31921 31868 32006 32008
subst 31963 31964 31933 31987 32009
spec 4115 31868 31778
subst 31931 31960 31933 32010 32011
subst 31931 31933 31875 31958 32012
refl 31928
law 32014
subst 31930 31922 31875 32013 32015
+ 1 31925
= 31926 32017
refl 31923
law 32019
subst 32018 31921 31868 32006 32020
subst 31927 31928 31876 32016 32021
* 31870 1
+ 55 4113
= 32023 32024
spec 4116 352 4117
spec 32025 31868 32026
subst 31873 31923 31876 32022 32027
subst 31873 31876 31411 31920 32028
* 198 1
s 32030
* 3983 32031
* 31870 31401
= 32033 32023
= 31401 1
+ 31599 51
+ 31603 51
= 32037 1
+ 51 734
+ 1 32039
spec 29511 734 29513
+ 734 51
+ 1 32042
+ 397 51
+ 5 32044
= 32045 8
= 31466 31803
spec 15 734 3375
spec 32047 51 32048
refl 32043
law 32050
subst 32046 32042 32039 32049 32051
spec 31639 51 31640
subst 32038 32043 32040 32052 32053
subst 32038 32040 31868 32041 32054
s 31599
= 1 32037
+ 31599 0
s 32058
+ 31603 0
s 32060
= 32061 198
add0 31599
law 32063
refl 32059
law 32065
subst 32062 32058 31599 32064 32066
addS 31599 0
law 32068
subst 32038 32059 32056 32067 32069
refl 32036
law 32071
subst 32057 32036 32056 32070 32072
= 31401 198
= 31400 1
* 352 1
* 3985 5
= 32077 1
+ 55 734
+ 376 397
= 32080 31803
refl 32079
law 32082
subst 32081 55 1 28615 32083
spec 4115 1 31778
subst 32078 32079 31599 32084 32085
= 31400 64
refl 32030
law 32088
subst 32087 198 352 30654 32089
subst 32075 32076 31599 32086 32090
refl 32031
law 32092
subst 32074 32030 31599 32091 32093
subst 32035 32056 32036 32073 32094
subst 32035 32036 31868 32055 32095
refl 32032
law 32097
subst 32034 32031 31868 32096 32098
* 1 31401
= 31402 32100
s 198
= 25238 1
+ 352 51
+ 3985 51
= 32105 1
+ 51 30635
+ 51 30606
= 32108 352
refl 32107
law 32110
subst 32109 30635 352 30637 32111
spec 3988 51 30631
subst 32106 32107 3983 32112 32113
s 352
= 1 32105
+ 352 0
s 32117
+ 3985 0
s 32119
= 32120 198
add0 352
law 32122
refl 32118
law 32124
subst 32121 32117 352 32123 32125
addS 352 0
law 32127
subst 32106 32118 32115 32126 32128
refl 32104
law 32130
subst 32116 32104 32115 32129 32131
= 25238 198
refl 32102
law 32134
subst 32133 198 352 30654 32135
subst 32103 32115 32104 32132 32136
subst 32103 32104 3983 32114 32137
* 32102 32031
refl 32139
law 32140
subst 32101 32102 3983 32138 32141
subst 31403 32032 31869 32099 32142
subst 31403 31869 31411 32029 32143
subst 31403 31411 31414 31867 32144
subst 31398 198 5 31399 32145
mp 31392 31393 32146
intro 32147
mp 31389 3375 32148
intro 32149
gen 32150
mp 201 31382 32151
intro 32152
dne 32153
intro 32154
gen 32155
mp 2373 31380 32156
intro 32157
= 8 251
imp 32159 89
all 32160
imp 32161 89
imp 32162 2351
imp 907 32163
all 32164
imp 32165 2355
imp 32166 89
imp 32167 89
imp 907 32168
imp 32169 89
imp 32170 89
all 32171
imp 32172 89
imp 2363 32173
all 32174
imp 1720 2351
imp 907 32176
all 32177
imp 32178 205
imp 32179 89
imp 32180 89
imp 907 32181
imp 32182 89
imp 32183 89
all 32184
imp 32185 89
ind 2363
= 59 173
imp 32188 89
all 32189
imp 32190 89
imp 1720 32191
imp 907 32192
all 32193
imp 107 89
imp 32194 32195
imp 32196 89
imp 32197 89
imp 513 32198
imp 32199 89
spec 32184 198 3375
mp 513 3375 30572
= 352 0
imp 32203 89
all 32204
imp 32205 89
spec 186 0 3375
spec 5889 1 5890
spec 5888 0 32208
mp 907 32209 3375
mp 1720 32210 3375
mp 32206 32207 32211
intro 32212
dne 32213
intro 32214
intro 32215
gen 32216
mp 32194 3375 32217
mp 107 32218 27394
intro 32219
mp 32197 32202 32220
intro 32221
mp 32200 32201 32222
intro 32223
mp 32186 32187 32224
= 8 228
imp 32226 89
all 32227
imp 32228 89
imp 32229 2351
imp 907 32230
all 32231
imp 2544 89
imp 32232 32233
imp 32234 89
imp 32235 89
imp 907 32236
imp 32237 89
imp 32238 89
all 32239
imp 32240 89
* 5 173
= 352 32242
imp 32243 89
all 32244
imp 32245 89
* 17 251
= 59 32247
imp 32248 89
all 32249
imp 32250 89
imp 32162 32251
imp 907 32252
all 32253
= 118 32242
imp 32255 89
all 32256
imp 32257 89
imp 32258 89
imp 32254 32259
imp 32260 89
imp 32261 89
imp 32246 32262
imp 32263 89
spec 32239 31845 3375
= 352 173
imp 32266 89
all 32267
imp 32268 89
spec 2331 1 3375
spec 2330 6 32270
mp 907 32271 3375
spec 513 5 3375
mp 32269 32272 32273
mp 32246 3375 32274
= 1 173
imp 32276 89
= 70 117
imp 32278 89
all 32279
imp 32280 89
= 70 153
imp 32282 89
all 32283
imp 32284 89
imp 32281 32285
spec 2339 1 3375
spec 2338 5 32287
spec 32286 173 32288
imp 2384 2428
imp 907 32290
spec 32291 1 3375
mp 907 32292 3375
spec 2341 17 29886
spec 214 173 29884
mp 32162 32295 3375
mp 32277 32296 3375
mp 268 32294 32297
mp 2347 32293 32298
mp 2351 32289 32299
mp 32251 3375 32300
intro 32301
= 64 32242
spec 32249 5 3375
= 30006 32247
subst 16961 1 173 3375 16969
* 1 251
= 256 32307
spec 66 173 3375
spec 32308 5 32309
subst 32305 173 1 32306 32310
mp 32303 32304 32311
intro 32312
mp 32251 3375 32313
intro 32314
mp 32277 32302 32315
intro 32316
dne 32317
intro 32318
intro 32319
gen 32320
mp 32254 3375 32321
= 8 32242
imp 32323 89
all 32324
imp 32325 89
spec 26555 1 26556
spec 27567 31845 32327
mp 126 32328 3375
spec 1707 1 3375
spec 1706 6 32330
mp 32269 32331 32273
mp 32326 32329 32332
mp 32258 32322 32333
intro 32334
mp 32261 32275 32335
intro 32336
mp 32264 32265 32337
intro 32338
intro 32339
mp 126 3375 3375
intro 32341
intro 32342
mp 2356 3375 32343
intro 32344
dne 32345
mp 126 32340 32346
intro 32347
mp 2354 3375 3375
intro 32349
intro 32350
mp 2356 3375 32351
intro 32352
dne 32353
mp 2354 32348 32354
intro 32355
mp 2357 3375 3375
intro 32357
intro 32358
mp 2359 3375 32359
intro 32360
dne 32361
mp 2357 32356 32362
intro 32363
mp 2359 3375 26707
intro 32365
dne 32366
mp 907 32364 32367
intro 32368
mp 2360 32369 3375
mp 32241 3375 32370
intro 32371
gen 32372
mp 2362 3375 32373
intro 32374
dne 32375
intro 32376
gen 32377
mp 32175 32225 32378
gen 32379
mp 2365 32158 32380
intro 32381
+ 30608 1
= 32383 30606
imp 32384 89
all 32385
imp 32386 89
= 28769 18
imp 32388 89
all 32389
imp 32390 89
imp 32391 27565
all 32392
spec 171 5 3375
spec 32393 1 32394
spec 169 51 32395
= 174 30606
imp 32397 89
all 32398
imp 32399 89
= 32383 173
imp 32401 89
all 32402
imp 32403 89
+ 29045 1
= 32405 251
imp 32406 89
all 32407
imp 32408 89
= 32405 5
imp 32410 89
all 32411
imp 32412 89
imp 26796 32413
imp 32409 32414
+ 28235 1
= 32416 17
imp 32417 89
all 32418
imp 32419 89
= 32416 5
imp 32421 89
all 32422
imp 32423 89
imp 113 32424
imp 32420 32425
all 32426
spec 130 30606 3375
spec 32427 6 32428
spec 32415 30635 32429
= 30606 6
imp 30610 32413
spec 115 30606 3375
spec 32432 6 32433
refl 6
law 32435
subst 32276 6 3985 30624 32436
subst 30610 3985 6 32437 30607
mp 32431 32434 32438
mp 32404 32430 32439
= 7 30606
imp 32441 89
all 32442
imp 32443 89
= 358 173
imp 32445 89
all 32446
imp 32447 89
imp 191 26796
imp 32448 32449
spec 26809 198 26810
spec 32450 30635 32451
mp 178 32452 3375
= 198 30635
imp 30634 191
spec 115 198 3375
spec 32455 30635 32456
subst 30638 30635 352 30637 30652
subst 30634 352 30635 32458 30654
mp 32454 32457 32459
mp 32444 32453 32460
mp 32400 32440 32461
mp 32387 32396 32462
intro 32463
gen 32464
gen 32465
mp 2343 32382 32466
intro 32467
= 771 930
imp 32469 89
all 32470
imp 32471 89
* 117 64
= 32473 69
spec 32470 64 3375
* 132 28705
= 32476 1
* 493 5
* 776 17
= 32479 30006
refl 32478
law 32481
subst 32480 493 17 3375 32482
= 1 32479
spec 29392 1 29393
spec 28928 5 32485
subst 32484 32478 32473 32486 32482
subst 32477 32478 69 32483 32487
mp 32474 32475 32488
intro 32489
mp 32472 3375 32490
intro 32491
gen 32492
mp 1725 3375 32493
intro 32494
dne 32495
intro 32496
gen 32497
gen 32498
gen 32499
mp 2340 32468 32500
intro 32501
+ 4075 1
= 32503 69
imp 32504 89
all 32505
imp 32506 89
= 352 4075
imp 32508 89
all 32509
imp 32510 89
= 32503 5
imp 32512 89
all 32513
imp 32514 89
imp 32515 907
imp 32511 32516
spec 5889 4075 5890
spec 32517 59 32518
= 51 4075
= 51 1
imp 32521 907
spec 115 51 3375
spec 32522 4075 32523
= 1 4075
subst 32525 4075 51 4080 17032
mp 32520 32524 32526
mp 32511 32519 32527
= 32503 153
imp 32529 89
all 32530
imp 32531 89
imp 907 32532
imp 488 32533
= 27635 776
imp 32535 89
all 32536
imp 32537 89
imp 113 32538
imp 1084 32539
all 32540
spec 27650 5 27651
spec 32541 51 32542
spec 32534 1 32543
mp 952 32544 3375
mp 907 32545 3375
mp 32507 32528 32546
intro 32547
intro 32548
gen 32549
gen 32550
mp 2332 32502 32551
intro 32552
* 348 5
+ 1565 32554
= 1 32555
imp 1077 32556
= 1085 1554
imp 32558 89
all 32559
imp 32560 89
imp 32561 89
imp 929 32562
imp 32563 89
imp 1084 32564
imp 32565 89
imp 32557 32566
imp 32567 89
imp 32568 89
all 32569
= 1 1554
imp 924 32571
= 1022 11687
imp 32573 89
all 32574
imp 32575 89
imp 32576 89
imp 224 32577
imp 32578 89
imp 952 32579
imp 32580 89
imp 32572 32581
imp 32582 89
imp 32583 89
all 32584
imp 32585 89
* 348 1
+ 3688 32587
spec 2288 32588 3375
spec 32586 17 32589
= 17887 2022
imp 32591 89
all 32592
imp 32593 89
imp 32594 89
all 32595
imp 32596 89
imp 22334 89
imp 32597 32598
imp 32599 89
imp 32600 89
imp 2020 32601
imp 32602 89
imp 32603 89
all 32604
imp 32605 89
imp 32606 89
all 32607
imp 32608 89
= 1 1566
imp 733 32610
+ 746 5
= 32612 11696
imp 32613 89
all 32614
imp 32615 89
imp 32616 89
imp 975 32617
imp 32618 89
imp 741 32619
imp 32620 89
imp 32611 32621
imp 32622 89
imp 32623 89
all 32624
= 1 11696
imp 924 32626
= 1022 1356
imp 32628 89
all 32629
imp 32630 89
imp 32631 89
imp 224 32632
imp 32633 89
imp 952 32634
imp 32635 89
imp 32627 32636
imp 32637 89
imp 32638 89
all 32639
imp 32640 89
+ 17 3688
spec 2288 32642 3375
spec 32641 117 32643
imp 1873 89
imp 1827 32645
imp 32646 89
imp 32647 89
all 32648
imp 32649 89
imp 32650 89
all 32651
imp 32652 89
imp 362 2018
imp 32654 89
= 17887 1568
imp 32656 89
all 32657
imp 32658 89
imp 32659 89
all 32660
imp 32661 89
imp 32662 32598
imp 32663 89
imp 32664 89
imp 32655 32665
imp 32666 89
imp 32667 89
all 32668
imp 32669 89
spec 32651 5 3375
spec 32668 1 3375
= 747 11687
imp 32673 89
all 32674
imp 32675 89
imp 32676 89
imp 745 32677
= 5 1554
imp 733 32679
imp 32678 89
imp 741 32681
imp 32682 89
imp 32680 32683
mp 32682 3375 3375
intro 32685
intro 32686
mp 32684 3375 32687
intro 32688
dne 32689
mp 741 32690 3375
mp 745 3375 3375
intro 32692
intro 32693
mp 32678 32691 32694
intro 32695
dne 32696
mp 745 3375 32697
mp 32620 3375 3375
intro 32699
intro 32700
mp 32622 3375 32701
intro 32702
dne 32703
mp 741 32704 3375
mp 975 3375 3375
intro 32706
intro 32707
mp 32618 32705 32708
intro 32709
dne 32710
mp 975 32698 32711
intro 32712
mp 2292 3375 32713
= 17895 1568
imp 32715 89
all 32716
imp 32717 89
imp 32718 89
all 32719
imp 32720 89
imp 17807 32721
spec 17912 5 17913
spec 32722 1554 32723
imp 32684 89
= 1 11687
imp 346 32726
+ 363 5
= 32728 1342
imp 32729 89
all 32730
imp 32731 89
imp 32732 89
imp 2017 32733
imp 32734 89
imp 357 32735
imp 32736 89
imp 32727 32737
imp 32738 89
imp 32739 17902
= 1 1342
imp 924 32741
= 1022 11663
imp 32743 89
all 32744
imp 32745 89
imp 32746 89
imp 224 32747
imp 32748 89
imp 952 32749
imp 32750 89
imp 32742 32751
imp 32752 89
+ 1830 493
= 1034 32754
imp 32755 89
all 32756
imp 32757 89
imp 32758 89
all 32759
imp 32760 89
imp 32753 32761
all 32762
spec 1045 1554 3375
spec 32763 132 32764
spec 32740 5 32765
mp 32725 32766 3375
mp 17792 32724 32767
mp 2300 3375 32768
+ 17 868
+ 1356 363
= 32770 32771
imp 32772 89
all 32773
imp 32774 89
imp 32775 89
all 32776
imp 32777 89
+ 117 1555
= 32779 2031
imp 32780 89
all 32781
imp 32782 89
imp 32783 89
all 32784
imp 32785 89
= 17895 2022
imp 32787 89
all 32788
imp 32789 89
imp 32790 89
all 32791
imp 32792 89
imp 32786 32793
spec 17912 1 17913
spec 32794 1566 32795
imp 346 32626
= 32728 1356
imp 32798 89
all 32799
imp 32800 89
imp 32801 89
imp 2017 32802
imp 32803 89
imp 357 32804
imp 32805 89
imp 32797 32806
imp 32807 89
+ 11673 548
= 17895 32809
imp 32810 89
all 32811
imp 32812 89
imp 32813 89
all 32814
imp 32815 89
imp 32808 32816
= 1 1356
imp 924 32818
= 1022 11673
imp 32820 89
all 32821
imp 32822 89
imp 32823 89
imp 224 32824
imp 32825 89
imp 952 32826
imp 32827 89
imp 32819 32828
imp 32829 89
+ 1842 493
= 1034 32831
imp 32832 89
all 32833
imp 32834 89
imp 32835 89
all 32836
imp 32837 89
imp 32830 32838
all 32839
spec 1045 1566 3375
spec 32840 132 32841
spec 32817 1 32842
mp 32623 32843 3375
mp 32778 32796 32844
mp 2308 32769 32845
intro 32846
mp 2311 32714 32847
intro 32848
mp 2314 32672 32849
intro 32850
mp 32670 32671 32851
intro 32852
mp 32653 3375 32853
intro 32854
gen 32855
mp 32625 32644 32856
intro 32857
dne 32858
mp 32609 3375 32859
intro 32860
gen 32861
mp 32570 32590 32862
intro 32863
dne 32864
intro 32865
gen 32866
gen 32867
gen 32868
mp 2324 32553 32869
intro 32870
= 910 132
imp 32872 89
imp 492 32873
imp 32874 89
imp 32875 89
all 32876
imp 32877 89
imp 32878 89
all 32879
imp 32880 89
imp 907 32881
spec 922 5 3375
spec 32882 1 32883
= 0 1
imp 32885 89
imp 32886 907
imp 102 32887
spec 215 0 3375
spec 32888 1 32889
mp 102 32890 29662
refl 0
law 32892
subst 196 0 1 3375 32893
mp 196 3375 32894
intro 32895
mp 32886 32891 32896
mp 907 32884 32897
imp 1006 89
all 32899
imp 32900 89
imp 1077 9540
= 1085 230
imp 32903 89
all 32904
imp 32905 89
imp 32906 89
imp 929 32907
imp 32908 89
imp 1084 32909
imp 32910 89
imp 32902 32911
imp 32912 89
imp 32913 89
all 32914
imp 32915 89
spec 32914 1 3375
imp 935 32913
imp 733 25254
= 32612 353
imp 32920 89
all 32921
imp 32922 89
imp 32923 89
imp 975 32924
imp 32925 89
imp 741 32926
imp 32927 89
imp 32919 32928
imp 32929 89
imp 980 32930
all 32931
= 910 353
imp 32933 89
imp 492 32934
imp 32935 89
imp 482 27331
= 494 398
imp 32938 89
all 32939
imp 32940 89
imp 32941 89
imp 492 32942
imp 32943 89
imp 488 32944
imp 32945 89
imp 32937 32946
imp 32947 89
imp 32936 32948
all 32949
all 32950
spec 2283 117 3375
spec 32951 17 32952
spec 32932 5 32953
spec 32918 1 32954
mp 914 32955 3375
mp 1006 32917 32956
intro 32957
mp 32916 3375 32958
intro 32959
gen 32960
mp 916 3375 32961
intro 32962
dne 32963
mp 32901 3375 32964
intro 32965
gen 32966
mp 919 32898 32967
intro 32968
dne 32969
mp 2287 3375 32970
intro 32971
= 5 5
imp 196 32973
+ 59 17
= 32975 17
imp 32976 89
all 32977
imp 32978 89
imp 32979 89
imp 191 32980
imp 32981 89
imp 907 32982
imp 32983 89
imp 32974 32984
imp 32985 89
spec 2285 5 3375
intro 4267
mp 32974 3375 32988
imp 907 32886
spec 194 0 3375
spec 32990 1 32991
mp 907 32992 3375
subst 16961 1 0 3375 16969
mp 32885 32993 32994
intro 32995
dne 32996
intro 32997
mp 32983 32989 32998
intro 32999
mp 32986 32987 33000
intro 33001
mp 2287 3375 33002
intro 33003
mp 197 32972 33004
intro 33005
dne 33006
gen 33007
gen 33008
mp 2289 32871 33009
intro 33010
= 0 17
spec 32990 17 32991
imp 191 907
imp 32269 33014
spec 5889 198 5890
spec 33015 17 33016
imp 102 513
spec 180 0 3375
spec 33018 1 33019
mp 102 33020 29662
mp 513 33017 33021
mp 492 3375 3375
intro 33023
intro 33024
mp 913 3375 33025
intro 33026
dne 33027
mp 492 33022 33028
mp 488 33013 33029
subst 994 17 0 3375 9514
mp 33012 33030 33031
intro 33032
dne 33033
intro 33034
mp 995 3375 33035
mp 492 3375 33028
spec 997 5 3375
mp 911 3375 3375
intro 33039
intro 33040
mp 913 3375 33041
intro 33042
dne 33043
mp 911 33038 33044
intro 33045
mp 999 33037 33046
intro 33047
intro 33048
mp 1003 33036 33049
intro 33050
intro 33051
gen 33052
gen 33053
gen 33054
gen 33055
mp 2284 33011 33056
intro 33057
* 5 402
s 33059
+ 33060 1
= 33061 2137
imp 33062 89
all 33063
imp 33064 89
+ 2142 33059
= 132 33066
imp 33067 89
all 33068
imp 33069 89
imp 33070 89
imp 33065 33071
imp 33072 89
imp 297 33073
imp 662 33074
all 33075
all 33076
= 358 701
imp 33078 89
all 33079
imp 33080 89
+ 706 117
= 17 33082
imp 33083 89
all 33084
imp 33085 89
imp 33086 89
imp 33081 33087
imp 33088 89
imp 33089 89
imp 33077 33090
imp 33091 89
imp 33092 89
imp 2131 33093
imp 33094 89
imp 33095 89
all 33096
imp 33097 89
imp 33098 89
all 33099
imp 33100 89
= 17 19611
imp 33102 89
imp 33101 33103
imp 33104 89
imp 33105 89
all 33106
imp 33107 89
* 5 570
s 33109
+ 33110 1
= 33111 2137
imp 33112 89
all 33113
imp 33114 89
+ 2142 33109
= 132 33116
imp 33117 89
all 33118
imp 33119 89
imp 33120 89
imp 33115 33121
imp 33122 89
imp 297 33123
imp 3115 33124
all 33125
all 33126
= 358 2691
imp 33128 89
all 33129
imp 33130 89
+ 2696 117
= 17 33132
imp 33133 89
all 33134
imp 33135 89
imp 33136 89
imp 33131 33137
imp 33138 89
imp 33139 89
imp 33127 33140
imp 33141 89
imp 33142 89
imp 2131 33143
imp 33144 89
imp 33145 89
all 33146
imp 33147 89
imp 33148 89
all 33149
imp 33150 89
= 117 15288
imp 33152 89
imp 33151 33153
imp 33154 89
imp 33155 89
all 33156
imp 33157 89
s 31251
= 7 33159
imp 33160 89
all 33161
imp 33162 89
* 1 33159
+ 33164 5
= 117 33165
imp 33166 89
all 33167
imp 33168 89
imp 33169 89
imp 33163 33170
imp 33171 89
imp 33172 89
all 33173
= 230 290
imp 33175 89
all 33176
imp 33177 89
imp 33178 89
imp 288 33179
imp 33180 89
imp 33181 89
all 33182
imp 33183 89
all 33184
spec 536 5 3375
spec 33185 1 33186
spec 534 117 33187
* 5 667
s 33189
+ 33190 1
= 33191 2137
imp 33192 89
all 33193
imp 33194 89
+ 2142 33189
= 132 33196
imp 33197 89
all 33198
imp 33199 89
imp 33200 89
imp 33195 33201
imp 33202 89
imp 297 33203
imp 2056 33204
all 33205
all 33206
imp 33207 5091
imp 33208 89
imp 33209 89
imp 2131 33210
imp 33211 89
imp 33212 89
all 33213
imp 33214 89
imp 33215 89
all 33216
imp 33217 89
= 132 6043
imp 33219 89
imp 33218 33220
imp 33221 89
imp 33222 89
all 33223
imp 33224 89
spec 33223 1 3375
= 132 2124
imp 33227 89
all 33228
imp 33229 89
imp 33230 89
imp 2123 33231
imp 33232 89
= 353 290
imp 33234 89
all 33235
imp 33236 89
imp 33237 89
imp 288 33238
imp 33239 89
= 353 33066
imp 33241 89
all 33242
imp 33243 89
imp 33244 89
imp 33065 33245
imp 33246 89
imp 33240 33247
imp 662 33248
all 33249
all 33250
= 174 701
imp 33252 89
all 33253
imp 33254 89
+ 706 17
= 132 33256
imp 33257 89
all 33258
imp 33259 89
imp 33260 89
imp 33255 33261
imp 33262 89
imp 33263 89
imp 33251 33264
imp 33265 89
imp 33266 89
imp 33233 33267
imp 33268 89
imp 33269 89
all 33270
imp 33271 89
spec 33149 17 3375
= 1061 24059
imp 33274 89
all 33275
imp 33276 89
+ 24064 51
= 117 33278
imp 33279 89
all 33280
imp 33281 89
imp 33282 89
imp 33277 33283
imp 33284 89
* 2135 132
s 33286
= 2224 33287
imp 33288 89
all 33289
imp 33290 89
* 1 33287
+ 33292 2222
= 230 33293
imp 33294 89
all 33295
imp 33296 89
imp 33297 89
imp 33291 33298
imp 33299 89
imp 2645 33300
imp 1820 33301
all 33302
all 33303
imp 33304 33173
imp 33305 89
imp 33306 89
imp 33285 33307
imp 33308 89
spec 33270 5 3375
mp 33285 3375 3375
= 358 1885
imp 33312 89
all 33313
imp 33314 89
* 426 230
s 33316
= 33061 33317
imp 33318 89
all 33319
imp 33320 89
* 1 33317
+ 33322 33059
= 353 33323
imp 33324 89
all 33325
imp 33326 89
imp 33327 89
imp 33321 33328
imp 33329 89
imp 26070 33330
imp 33315 33331
* 2135 353
s 33333
= 33111 33334
imp 33335 89
all 33336
imp 33337 89
* 1 33334
+ 33339 33109
= 398 33340
imp 33341 89
all 33342
imp 33343 89
imp 33344 89
imp 33338 33345
imp 33346 89
imp 2511 33347
imp 3392 33348
all 33349
spec 33350 5 3375
spec 33332 1 33351
= 6080 561
imp 33353 89
all 33354
imp 33355 89
imp 26326 26796
imp 645 33357
spec 26809 353 26810
spec 33358 699 33359
mp 1820 33360 3375
spec 107 353 3375
mp 33356 33361 33362
mp 565 33352 33363
mp 2645 33364 3375
intro 33365
intro 33366
gen 33367
gen 33368
mp 33304 3375 33369
mp 33172 33370 3375
intro 33371
mp 33306 33311 33372
intro 33373
mp 33309 33310 33374
intro 33375
mp 33272 33273 33376
intro 33377
mp 33151 3375 33378
* 602 17
s 33380
= 2134 33381
imp 33382 89
all 33383
imp 33384 89
* 1 33381
+ 33386 2132
= 117 33387
imp 33388 89
all 33389
imp 33390 89
imp 33391 89
imp 33385 33392
imp 33393 89
= 229 33381
imp 33395 89
all 33396
imp 33397 89
+ 33386 132
= 117 33399
imp 33400 89
all 33401
imp 33402 89
imp 33403 89
imp 33398 33404
imp 33405 89
* 24170 117
s 33407
= 1262 33408
imp 33409 89
all 33410
imp 33411 89
* 1 33408
+ 33413 230
= 132 33414
imp 33415 89
all 33416
imp 33417 89
imp 33418 89
imp 33412 33419
imp 33420 89
= 7 33408
imp 33422 89
all 33423
imp 33424 89
+ 33413 5
= 132 33426
imp 33427 89
all 33428
imp 33429 89
imp 33430 89
imp 33425 33431
imp 33432 89
imp 33433 9574
imp 33421 33434
* 1383 132
s 33436
= 174 33437
imp 33438 89
all 33439
imp 33440 89
* 1 33437
+ 33442 17
= 230 33443
imp 33444 89
all 33445
imp 33446 89
imp 33447 89
imp 33441 33448
imp 33449 89
= 7 33437
imp 33451 89
all 33452
imp 33453 89
+ 33442 5
= 230 33455
imp 33456 89
all 33457
imp 33458 89
imp 33459 89
imp 33454 33460
imp 33461 89
imp 33462 109
imp 33450 33463
all 33464
imp 26070 109
imp 26058 33466
all 33467
all 33468
= 398 319
imp 33470 89
all 33471
imp 33472 89
imp 33473 89
imp 317 33474
imp 33475 89
= 398 331
imp 33477 89
all 33478
imp 33479 89
imp 33480 89
imp 330 33481
imp 33482 89
imp 33483 109
imp 33476 33484
all 33485
all 33486
all 33487
spec 344 17 3375
spec 33488 5 33489
spec 33469 228 33490
spec 33465 117 33491
spec 33435 15288 33492
mp 33406 33493 3375
= 1262 231
imp 33495 89
all 33496
imp 33497 89
= 1382 699
imp 33499 89
all 33500
imp 33501 89
* 699 117
s 33503
= 7 33504
imp 33505 89
all 33506
imp 33507 89
* 1 33504
+ 33509 5
= 132 33510
imp 33511 89
all 33512
imp 33513 89
imp 33514 89
imp 33508 33515
imp 33516 89
= 2177 33408
imp 33518 89
all 33519
imp 33520 89
+ 33413 2175
= 132 33522
imp 33523 89
all 33524
imp 33525 89
imp 33526 89
imp 33521 33527
imp 33528 89
imp 33517 33529
imp 33502 33530
imp 565 33301
all 33532
spec 33533 132 3375
spec 33531 1 33534
spec 97 228 3375
mp 33498 33535 33536
mp 33172 33537 3375
mp 33394 33494 33538
mp 33152 33379 33539
intro 33540
mp 33155 33226 33541
intro 33542
mp 33225 3375 33543
intro 33544
gen 33545
mp 33174 33188 33546
intro 33547
dne 33548
intro 33549
mp 2209 3375 3375
intro 33551
intro 33552
mp 2211 3375 33553
intro 33554
dne 33555
mp 2209 33550 33556
intro 33557
mp 2193 3375 3375
intro 33559
intro 33560
mp 2211 3375 33561
intro 33562
dne 33563
mp 2193 33558 33564
intro 33565
mp 2212 3375 3375
intro 33567
intro 33568
mp 2214 3375 33569
intro 33570
dne 33571
mp 2212 33566 33572
intro 33573
mp 2131 3375 3375
intro 33575
intro 33576
mp 2214 3375 33577
intro 33578
dne 33579
mp 2131 33574 33580
intro 33581
mp 2215 33582 3375
mp 33158 3375 33583
intro 33584
gen 33585
mp 2217 3375 33586
intro 33587
dne 33588
mp 33108 3375 33589
intro 33590
gen 33591
mp 2220 3375 33592
intro 33593
dne 33594
intro 33595
gen 33596
gen 33597
gen 33598
mp 2279 33058 33599
intro 33600
= 229 24059
imp 33602 89
all 33603
imp 33604 89
+ 24064 132
= 117 33606
imp 33607 89
all 33608
imp 33609 89
imp 33610 89
imp 33605 33611
imp 33612 89
imp 24072 25475
imp 33613 33614
= 174 1236
imp 33616 89
all 33617
imp 33618 89
+ 1241 17
= 132 33620
imp 33621 89
all 33622
imp 33623 89
imp 33624 89
imp 33619 33625
imp 33626 89
= 7 1236
imp 33628 89
all 33629
imp 33630 89
+ 1241 5
= 132 33632
imp 33633 89
all 33634
imp 33635 89
imp 33636 89
imp 33631 33637
imp 33638 89
imp 33639 109
imp 33627 33640
all 33641
= 353 319
imp 33643 89
all 33644
imp 33645 89
imp 33646 89
imp 317 33647
imp 33648 89
= 353 331
imp 33650 89
all 33651
imp 33652 89
imp 33653 89
imp 330 33654
imp 33655 89
imp 33656 109
imp 33649 33657
all 33658
all 33659
all 33660
spec 344 5 3375
spec 33661 1 33662
spec 342 0 33663
spec 33642 17 33664
spec 33615 51 33665
mp 390 33666 3375
mp 2131 33667 3375
intro 33668
mp 390 3375 3375
intro 33670
intro 33671
mp 2156 3375 33672
intro 33673
dne 33674
mp 390 33669 33675
intro 33676
mp 2154 3375 3375
intro 33678
intro 33679
mp 2156 3375 33680
intro 33681
dne 33682
mp 2154 33677 33683
intro 33684
mp 2157 3375 3375
intro 33686
intro 33687
mp 2159 3375 33688
intro 33689
dne 33690
mp 2157 33685 33691
intro 33692
mp 2159 3375 33577
intro 33694
dne 33695
mp 2131 33693 33696
intro 33697
mp 2160 33698 3375
mp 17080 3375 33699
intro 33700
gen 33701
mp 2162 3375 33702
intro 33703
dne 33704
mp 1695 3375 33705
intro 33706
gen 33707
mp 2165 3375 33708
intro 33709
dne 33710
intro 33711
gen 33712
gen 33713
mp 2170 33601 33714
intro 33715
= 51 1242
imp 33717 89
all 33718
imp 33719 89
imp 33720 89
imp 1240 33721
imp 33722 89
= 51 1276
imp 33724 89
all 33725
imp 33726 89
imp 33727 89
imp 1274 33728
imp 33729 89
= 51 1306
imp 33731 89
all 33732
imp 33733 89
imp 33734 89
imp 1304 33735
imp 33736 89
+ 1342 3057
= 33738 3059
imp 33739 89
all 33740
imp 33741 89
imp 33742 89
all 33743
imp 33744 89
+ 1356 3057
= 33746 3071
imp 33747 89
all 33748
imp 33749 89
imp 33750 89
all 33751
imp 33752 89
imp 33753 89
imp 33745 33754
imp 33755 89
imp 33756 89
imp 4576 33757
imp 33758 89
imp 1328 33759
imp 33737 33760
imp 1298 33761
imp 33730 33762
imp 1599 33763
all 33764
all 33765
all 33766
all 33767
all 33768
imp 33723 2095
imp 33770 89
imp 33771 89
imp 33769 33772
imp 33773 89
imp 33774 89
imp 1261 33775
imp 33776 89
imp 33777 89
imp 33723 33778
imp 33779 89
imp 33780 89
all 33781
imp 33782 89
imp 33783 89
all 33784
imp 33785 89
imp 33786 89
all 33787
imp 33788 89
spec 2116 51 3375
s 4075
= 1061 33791
imp 33792 89
all 33793
imp 33794 89
* 1 33791
+ 33796 51
= 51 33797
imp 33798 89
all 33799
imp 33800 89
imp 33801 89
imp 33795 33802
imp 33803 89
* 231 51
s 33805
= 229 33806
imp 33807 89
all 33808
imp 33809 89
* 1 33806
+ 33811 132
= 51 33812
imp 33813 89
all 33814
imp 33815 89
imp 33816 89
imp 33810 33817
imp 33818 89
* 602 51
s 33820
= 174 33821
imp 33822 89
all 33823
imp 33824 89
* 1 33821
+ 33826 17
= 51 33827
imp 33828 89
all 33829
imp 33830 89
imp 33831 89
imp 33825 33832
imp 33833 89
imp 1328 22548
imp 33834 33835
imp 1298 33836
imp 33819 33837
imp 1599 33838
all 33839
all 33840
all 33841
all 33842
all 33843
imp 33804 2095
imp 33845 89
imp 33846 89
imp 33844 33847
imp 33848 89
imp 33849 89
imp 1261 33850
imp 33851 89
imp 33852 89
imp 33804 33853
imp 33854 89
imp 33855 89
all 33856
imp 33857 89
imp 33858 89
all 33859
imp 33860 89
spec 33787 51 3375
= 0 1254
imp 33863 89
all 33864
imp 33865 89
imp 33866 89
imp 1253 33867
imp 33868 89
= 0 1291
imp 33870 89
all 33871
imp 33872 89
imp 33873 89
imp 1289 33874
imp 33875 89
= 0 1321
imp 33877 89
all 33878
imp 33879 89
imp 33880 89
imp 1319 33881
imp 33882 89
+ 1342 1831
= 33884 1855
imp 33885 89
all 33886
imp 33887 89
imp 33888 89
all 33889
imp 33890 89
+ 1356 1831
= 33892 1863
imp 33893 89
all 33894
imp 33895 89
imp 33896 89
all 33897
imp 33898 89
imp 33899 89
imp 33891 33900
imp 33901 89
imp 33902 89
imp 1827 33903
imp 33904 89
imp 33883 33905
imp 33834 33906
imp 33876 33907
imp 33819 33908
imp 1599 33909
all 33910
all 33911
all 33912
all 33913
all 33914
imp 33869 89
imp 33804 33916
imp 33917 89
imp 33918 89
imp 33915 33919
imp 33920 89
imp 33921 89
imp 33869 33922
imp 33923 89
imp 33924 89
imp 33804 33925
imp 33926 89
imp 33927 89
all 33928
imp 33929 89
spec 33859 0 3375
= 352 33791
imp 33932 89
all 33933
imp 33934 89
+ 33796 0
= 0 33936
imp 33937 89
all 33938
imp 33939 89
imp 33940 89
imp 33935 33941
imp 33942 89
= 358 33806
imp 33944 89
all 33945
imp 33946 89
+ 33811 117
= 0 33948
imp 33949 89
all 33950
imp 33951 89
imp 33952 89
imp 33947 33953
imp 33954 89
= 7 33821
imp 33956 89
all 33957
imp 33958 89
+ 33826 5
= 0 33960
imp 33961 89
all 33962
imp 33963 89
imp 33964 89
imp 33959 33965
imp 33966 89
imp 33967 2044
imp 33834 33968
imp 33955 33969
imp 33819 33970
imp 1599 33971
all 33972
all 33973
all 33974
all 33975
all 33976
imp 33943 89
imp 33804 33978
imp 33979 89
imp 33980 89
imp 33977 33981
imp 33982 89
imp 33983 89
imp 33943 33984
imp 33985 89
imp 33986 89
imp 33804 33987
imp 33988 89
spec 33928 51 3375
+ 347 0
= 33991 33791
spec 33793 0 3375
= 33991 1
= 1 33791
= 33791 1
= 33791 198
refl 33791
law 33998
subst 33997 4075 51 4080 33999
subst 33996 347 3973 4053 34000
subst 33995 33791 3973 34001 33999
= 33991 30640
refl 33991
law 34004
subst 34003 347 3973 4053 34005
subst 33994 4023 3973 4027 34006
subst 33994 3973 33791 34002 34007
mp 33992 33993 34008
intro 34009
mp 33795 3375 34010
* 0 33791
+ 34012 51
= 51 34013
spec 33799 0 3375
= 1 34013
= 34013 1
+ 0 51
spec 3 51 3375
= 34013 30635
= 34012 1
* 0 3973
spec 49 3973 3375
= 34012 48
refl 34012
law 34025
subst 34024 33791 3973 34001 34026
subst 34021 34022 0 34023 34027
refl 34013
law 34029
subst 34020 34012 0 34028 34030
subst 34017 34018 51 34019 34031
subst 34016 34013 51 34032 34030
mp 34014 34015 34033
intro 34034
mp 33801 34011 34035
intro 34036
mp 33804 3375 34037
= 3973 33791
spec 33933 51 3375
mp 34039 34040 34002
intro 34041
mp 33935 3375 34042
+ 34012 0
= 0 34044
spec 33938 0 3375
= 1 34044
= 34044 1
+ 0 0
add0 0
law 34050
= 34044 30640
refl 34044
law 34053
subst 34052 34012 0 34028 34054
subst 34048 34049 0 34051 34055
subst 34047 34044 0 34056 34054
mp 34045 34046 34057
intro 34058
mp 33940 34043 34059
intro 34060
mp 33943 3375 34061
= 1262 230
imp 34063 89
all 34064
imp 34065 89
spec 186 132 3375
= 2 230
imp 34068 89
all 34069
imp 34070 89
= 1382 0
imp 34072 89
all 34073
imp 34074 89
imp 102 24873
imp 34075 34076
spec 24886 0 24887
spec 34077 132 34078
mp 1599 34079 3375
spec 102 132 3375
mp 34071 34080 34081
mp 34066 34067 34082
intro 34083
dne 34084
intro 34085
intro 34086
intro 34087
intro 34088
intro 34089
gen 34090
gen 34091
gen 34092
gen 34093
gen 34094
mp 33977 3375 34095
mp 33943 34038 34061
intro 34097
mp 33980 34096 34098
intro 34099
mp 33983 34062 34100
intro 34101
mp 33986 34038 34102
intro 34103
mp 33989 33990 34104
intro 34105
mp 33930 33931 34106
intro 34107
mp 33861 33862 34108
intro 34109
mp 33789 33790 34110
intro 34111
gen 34112
mp 2119 33716 34113
intro 34114
imp 9656 10427
imp 34116 89
imp 34117 89
imp 1261 34118
imp 34119 89
imp 34120 89
imp 1249 34121
imp 34122 89
imp 34123 89
all 34124
imp 34125 89
imp 34126 89
all 34127
imp 34128 89
imp 34129 89
all 34130
imp 34131 89
imp 34132 89
all 34133
imp 34134 89
imp 5306 17367
imp 34136 89
+ 353 579
= 17370 34138
imp 34139 89
all 34140
imp 34141 89
imp 34142 89
all 34143
imp 34144 89
imp 34145 17387
imp 34146 89
imp 34147 89
imp 34137 34148
imp 34149 89
imp 34150 89
imp 34135 34151
imp 34152 89
imp 34153 89
all 34154
imp 34155 89
imp 34156 89
all 34157
imp 34158 89
imp 22674 34159
= 229 570
imp 34161 89
all 34162
imp 34163 89
imp 3163 89
imp 34164 34165
imp 34166 89
+ 1554 2060
+ 230 676
= 34168 34169
imp 34170 89
all 34171
imp 34172 89
imp 34173 89
all 34174
imp 34175 89
+ 1566 2060
= 34177 4200
imp 34178 89
all 34179
imp 34180 89
imp 34181 89
all 34182
imp 34183 89
imp 34184 89
imp 34176 34185
imp 34186 89
imp 34187 89
imp 34167 34188
imp 34189 89
imp 34190 89
imp 9869 34191
imp 34192 89
imp 34193 89
all 34194
imp 34195 89
imp 34196 89
all 34197
imp 34198 89
imp 22633 34199
all 34200
imp 1268 2958
all 34202
all 34203
all 34204
all 34205
all 34206
imp 34207 1417
imp 34208 89
imp 34209 89
imp 1261 34210
imp 34211 89
imp 34212 89
imp 1249 34213
imp 34214 89
imp 34215 89
all 34216
imp 34217 89
imp 34218 89
all 34219
imp 34220 89
imp 34221 89
all 34222
imp 34223 89
imp 34224 89
all 34225
imp 34226 89
imp 22986 1525
imp 34228 89
imp 34229 89
imp 1261 34230
imp 34231 89
imp 34232 89
imp 1249 34233
imp 34234 89
imp 34235 89
all 34236
imp 34237 89
imp 34238 89
all 34239
imp 34240 89
imp 34241 89
all 34242
imp 34243 89
imp 34244 89
all 34245
imp 34246 89
= 229 667
imp 34248 89
all 34249
imp 34250 89
imp 3873 89
imp 34251 34252
imp 34253 89
= 10316 2806
imp 34255 89
all 34256
imp 34257 89
imp 34258 89
all 34259
imp 34260 89
= 10324 2818
imp 34262 89
all 34263
imp 34264 89
imp 34265 89
all 34266
imp 34267 89
imp 34268 89
imp 34261 34269
imp 34270 89
imp 34271 89
imp 34254 34272
imp 34273 89
imp 34274 89
imp 34247 34275
imp 34276 89
imp 34277 89
all 34278
imp 34279 89
imp 34280 89
all 34281
imp 34282 89
imp 34227 34283
all 34284
all 34285
spec 1594 230 3375
spec 34286 132 34287
spec 34201 5 34288
spec 34160 1 34289
mp 2009 34290 3375
imp 1820 89
imp 547 34292
imp 34293 89
= 22738 1855
imp 34295 89
all 34296
imp 34297 89
imp 34298 89
all 34299
imp 34300 89
imp 34301 89
imp 22737 34302
imp 34303 89
imp 34304 89
imp 34294 34305
imp 34306 89
= 22752 17284
imp 34308 89
all 34309
imp 34310 89
imp 34311 89
all 34312
imp 34313 89
= 22760 4268
imp 34315 89
all 34316
imp 34317 89
imp 34318 89
all 34319
imp 34320 89
imp 34321 89
imp 34314 34322
imp 34323 89
imp 34324 89
imp 17282 34325
imp 34326 89
mp 17282 3375 3375
+ 1565 11837
+ 34329 3057
= 34330 34138
imp 34331 89
all 34332
imp 34333 89
imp 34334 89
all 34335
imp 34336 89
+ 17 1828
+ 34338 3057
= 34339 17371
imp 34340 89
all 34341
imp 34342 89
imp 34343 89
all 34344
imp 34345 89
imp 34346 89
imp 34337 34347
imp 34348 89
mp 9602 10161 3375
mp 9576 34350 10219
intro 34351
dne 34352
subst 27331 230 5 34353 27333
+ 1355 1553
+ 34355 3057
= 34356 34138
imp 34357 89
all 34358
imp 34359 89
imp 34360 89
all 34361
imp 34362 89
+ 132 1565
+ 34364 3057
= 34365 17371
imp 34366 89
all 34367
imp 34368 89
imp 34369 89
all 34370
imp 34371 89
imp 34372 89
imp 34363 34373
imp 34374 89
mp 9576 34350 10195
intro 34376
dne 34377
subst 25254 132 1 34378 25256
subst 34375 1 132 34379 3375
subst 34349 5 230 34354 34380
mp 34324 34328 34381
intro 34382
intro 34383
mp 17302 3375 3375
intro 34385
intro 34386
mp 17304 3375 34387
intro 34388
dne 34389
mp 17302 34384 34390
intro 34391
intro 34328
intro 34393
mp 17304 3375 34394
intro 34395
dne 34396
mp 17282 34392 34397
intro 34398
mp 17305 3375 3375
intro 34400
intro 34401
mp 17307 3375 34402
intro 34403
dne 34404
mp 17305 34399 34405
intro 34406
mp 9602 3375 3375
intro 34408
intro 34409
mp 17307 3375 34410
intro 34411
dne 34412
mp 9602 34407 34413
intro 34414
mp 17308 34415 3375
mp 34327 3375 34416
intro 34417
gen 34418
mp 17310 3375 34419
intro 34420
dne 34421
mp 34307 3375 34422
intro 34423
gen 34424
mp 17313 34291 34425
intro 34426
dne 34427
intro 34428
intro 34429
gen 34430
gen 34431
gen 34432
gen 34433
gen 34434
gen 34435
mp 2052 34115 34436
intro 34437
imp 1954 9202
imp 34439 89
imp 34440 89
imp 1261 34441
imp 34442 89
imp 34443 89
imp 1249 34444
imp 34445 89
imp 34446 89
all 34447
imp 34448 89
imp 34449 89
all 34450
imp 34451 89
imp 34452 89
all 34453
imp 34454 89
imp 34455 89
all 34456
imp 34457 89
imp 2009 985
imp 34458 34459
all 34460
all 34461
all 34462
all 34463
imp 1941 34464
all 34465
imp 17118 4802
imp 34467 89
imp 34468 89
imp 1261 34469
imp 34470 89
imp 34471 89
imp 1249 34472
imp 34473 89
imp 34474 89
all 34475
imp 34476 89
imp 34477 89
all 34478
imp 34479 89
imp 34480 89
all 34481
imp 34482 89
imp 34483 89
all 34484
imp 34485 89
imp 17138 985
imp 34486 34487
all 34488
all 34489
all 34490
all 34491
ind 1941
imp 1599 1484
all 34494
all 34495
all 34496
all 34497
all 34498
imp 34499 17059
imp 34500 89
imp 34501 89
imp 1261 34502
imp 34503 89
imp 34504 89
imp 1249 34505
imp 34506 89
imp 34507 89
all 34508
imp 34509 89
imp 34510 89
all 34511
imp 34512 89
imp 34513 89
all 34514
imp 34515 89
imp 34516 89
all 34517
imp 34518 89
imp 34519 17082
imp 4407 1674
imp 34521 89
imp 34522 89
imp 1261 34523
imp 34524 89
imp 34525 89
imp 1249 34526
imp 34527 89
imp 34528 89
all 34529
imp 34530 89
imp 34531 89
all 34532
imp 34533 89
imp 34534 89
all 34535
imp 34536 89
imp 34537 89
all 34538
imp 34539 89
imp 34540 1697
all 34541
spec 1700 132 3375
spec 34542 5 34543
spec 34520 1 34544
mp 17138 34545 3375
mp 1696 34546 16985
intro 34547
dne 34548
subst 1020 5 51 34549 4267
imp 34499 9456
imp 34551 89
imp 34552 89
imp 1261 34553
imp 34554 89
imp 34555 89
imp 1249 34556
imp 34557 89
imp 34558 89
all 34559
imp 34560 89
imp 34561 89
all 34562
imp 34563 89
imp 34564 89
all 34565
imp 34566 89
imp 34567 89
all 34568
imp 34569 89
imp 34570 9479
spec 34542 117 34543
spec 34571 17 34572
mp 34486 34573 3375
mp 9441 34574 9543
intro 34575
dne 34576
subst 9574 51 5 34550 34577
mp 981 3375 34578
mp 1696 34546 16964
intro 34580
dne 34581
subst 16961 1 0 34582 16969
mp 9441 34574 9509
intro 34584
dne 34585
subst 25475 0 1 34583 34586
mp 982 34579 34587
intro 34588
intro 34589
intro 34590
gen 34591
gen 34592
gen 34593
gen 34594
mp 34492 34493 34595
= 1382 395
imp 34597 89
all 34598
imp 34599 89
= 1262 395
imp 34601 89
all 34602
imp 34603 89
imp 34604 89
imp 34600 34605
imp 34606 89
+ 398 411
= 17283 34608
imp 34609 89
all 34610
imp 34611 89
imp 34612 89
all 34613
imp 34614 89
+ 353 411
= 17292 34616
imp 34617 89
all 34618
imp 34619 89
imp 34620 89
all 34621
imp 34622 89
imp 34623 89
imp 34615 34624
imp 34625 89
imp 34626 89
imp 34607 34627
imp 34628 89
imp 34629 89
imp 9602 34630
imp 34631 89
imp 34632 89
all 34633
imp 34634 89
imp 34635 89
all 34636
imp 22566 10386
imp 34638 89
imp 34639 89
imp 1261 34640
imp 34641 89
imp 34642 89
imp 1249 34643
imp 34644 89
imp 34645 89
all 34646
imp 34647 89
imp 34648 89
all 34649
imp 34650 89
imp 34651 89
all 34652
imp 34653 89
imp 34654 89
all 34655
imp 34656 89
= 1899 402
imp 34658 89
all 34659
imp 34660 89
imp 34661 17367
imp 34662 89
= 17370 10225
imp 34664 89
all 34665
imp 34666 89
imp 34667 89
all 34668
imp 34669 89
imp 34670 17387
imp 34671 89
imp 34672 89
imp 34663 34673
imp 34674 89
imp 34675 89
imp 34135 34676
imp 34677 89
imp 34678 89
all 34679
imp 34680 89
imp 34681 89
all 34682
imp 34683 89
imp 34657 34684
spec 34201 117 34288
spec 34685 17 34686
mp 34458 34687 3375
= 132 17
imp 981 89
imp 34689 34690
imp 34691 89
= 230 117
imp 34689 89
imp 34693 34694
imp 34695 89
= 1382 570
imp 34697 89
all 34698
imp 34699 89
imp 4975 89
imp 34700 34701
imp 34702 89
+ 398 676
= 34168 34704
imp 34705 89
all 34706
imp 34707 89
imp 34708 89
all 34709
imp 34710 89
+ 353 676
= 34177 34712
imp 34713 89
all 34714
imp 34715 89
imp 34716 89
all 34717
imp 34718 89
imp 34719 89
imp 34711 34720
imp 34721 89
imp 34722 89
imp 34703 34723
imp 34724 89
imp 34725 89
imp 9869 34726
imp 34727 89
imp 34728 89
all 34729
imp 34730 89
imp 34731 89
all 34732
imp 23197 22860
imp 34734 89
imp 34735 89
imp 22828 34736
imp 34737 89
imp 34738 89
imp 1261 34739
imp 34740 89
imp 34741 89
imp 1249 34742
imp 34743 89
imp 34744 89
all 34745
imp 34746 89
imp 34747 89
all 34748
imp 34749 89
imp 34750 89
all 34751
imp 34752 89
imp 34753 89
all 34754
imp 34755 89
imp 6299 34252
imp 34757 89
+ 395 2805
= 10316 34759
imp 34760 89
all 34761
imp 34762 89
imp 34763 89
all 34764
imp 34765 89
imp 34766 34269
imp 34767 89
imp 34768 89
imp 34758 34769
imp 34770 89
imp 34771 89
imp 9987 34772
imp 34773 89
imp 34774 89
all 34775
imp 34776 89
imp 34777 89
all 34778
imp 34779 89
imp 34756 34780
= 229 1263
imp 34782 89
all 34783
imp 34784 89
imp 34785 10452
imp 34786 89
= 10455 11558
imp 34788 89
all 34789
imp 34790 89
imp 34791 89
all 34792
imp 34793 89
imp 34794 10473
imp 34795 89
imp 34796 89
imp 34787 34797
imp 34798 89
imp 34799 89
imp 10103 34800
imp 34801 89
imp 34802 89
all 34803
imp 34804 89
imp 34805 89
all 34806
imp 34807 89
imp 22974 34808
all 34809
imp 1268 4781
all 34811
all 34812
all 34813
all 34814
all 34815
imp 34816 1417
imp 34817 89
imp 34818 89
imp 1261 34819
imp 34820 89
imp 34821 89
imp 1249 34822
imp 34823 89
imp 34824 89
all 34825
imp 34826 89
imp 34827 89
all 34828
imp 34829 89
imp 34830 89
all 34831
imp 34832 89
imp 34833 89
all 34834
imp 34835 89
imp 10148 10611
imp 34837 89
imp 34838 89
all 34839
imp 34840 89
imp 34841 89
all 34842
imp 34843 89
imp 34836 34844
all 34845
all 34846
spec 1594 398 3375
spec 34847 353 34848
spec 34810 117 34849
spec 34781 17 34850
mp 23185 34851 3375
= 353 132
imp 34693 89
imp 34853 34854
imp 34855 89
= 398 230
imp 34853 89
imp 34857 34858
imp 34859 89
= 2061 34704
imp 34861 89
all 34862
imp 34863 89
imp 34864 89
all 34865
imp 34866 89
= 2070 34712
imp 34868 89
all 34869
imp 34870 89
imp 34871 89
all 34872
imp 34873 89
imp 34874 89
imp 34867 34875
imp 34876 89
+ 402 676
= 2061 34878
imp 34879 89
all 34880
imp 34881 89
imp 34882 89
all 34883
imp 34884 89
+ 395 676
= 2070 34886
imp 34887 89
all 34888
imp 34889 89
imp 34890 89
all 34891
imp 34892 89
imp 34893 89
imp 34885 34894
imp 34895 89
= 1886 570
imp 34897 89
all 34898
imp 34899 89
= 1899 570
imp 34901 89
all 34902
imp 34903 89
imp 34904 89
imp 34900 34905
imp 34906 89
= 7086 667
imp 34908 89
all 34909
imp 34910 89
= 1886 667
imp 34912 89
all 34913
imp 34914 89
imp 34915 89
imp 34911 34916
imp 34917 89
imp 6299 4853
imp 34919 89
+ 11663 2803
= 34921 16611
imp 34922 89
all 34923
imp 34924 89
imp 34925 89
all 34926
imp 34927 89
+ 11673 2803
+ 402 2805
= 34929 34930
imp 34931 89
all 34932
imp 34933 89
imp 34934 89
all 34935
imp 34936 89
imp 34937 89
imp 34928 34938
imp 34939 89
= 34921 34759
imp 34941 89
all 34942
imp 34943 89
imp 34944 89
all 34945
imp 34946 89
= 34929 2865
imp 34948 89
all 34949
imp 34950 89
imp 34951 89
all 34952
imp 34953 89
imp 34954 89
imp 34947 34955
imp 34956 89
= 395 353
= 398 1
imp 34959 89
imp 34958 34960
imp 34961 89
imp 34957 34962
imp 34940 34963
imp 34920 34964
imp 34918 34965
= 7809 1263
imp 34967 89
all 34968
imp 34969 89
= 7086 1263
imp 34971 89
all 34972
imp 34973 89
imp 34974 89
imp 34970 34975
imp 34976 89
+ 1830 1611
= 34978 16620
imp 34979 89
all 34980
imp 34981 89
imp 34982 89
all 34983
imp 34984 89
+ 1842 1611
+ 570 1613
= 34986 34987
imp 34988 89
all 34989
imp 34990 89
imp 34991 89
all 34992
imp 34993 89
imp 34994 89
imp 34985 34995
imp 34996 89
= 34978 1614
imp 34998 89
all 34999
imp 35000 89
imp 35001 89
all 35002
imp 35003 89
= 34986 1623
imp 35005 89
all 35006
imp 35007 89
imp 35008 89
all 35009
imp 35010 89
imp 35011 89
imp 35004 35012
imp 35013 89
= 402 5
imp 9053 89
imp 35015 35016
imp 35017 89
imp 35014 35018
imp 34997 35019
imp 1610 35020
imp 34977 35021
all 35022
= 7913 1329
imp 35024 89
all 35025
imp 35026 89
imp 35027 10584
imp 35028 89
+ 11838 1344
= 35030 16640
imp 35031 89
all 35032
imp 35033 89
imp 35034 89
all 35035
imp 35036 89
+ 11848 1344
= 35038 10597
imp 35039 89
all 35040
imp 35041 89
imp 35042 89
all 35043
imp 35044 89
imp 35045 89
imp 35037 35046
imp 35047 89
= 35030 1347
imp 35049 89
all 35050
imp 35051 89
imp 35052 89
all 35053
imp 35054 89
= 35038 1358
imp 35056 89
all 35057
imp 35058 89
imp 35059 89
all 35060
imp 35061 89
imp 35062 89
imp 35055 35063
imp 35064 89
= 570 5
imp 35066 983
imp 35067 89
imp 35065 35068
imp 35048 35069
imp 1340 35070
imp 35029 35071
all 35072
all 35073
+ 2831 5949
= 35075 10682
imp 35076 89
all 35077
imp 35078 89
imp 35079 89
all 35080
imp 35081 89
+ 2842 5949
= 35083 10691
imp 35084 89
all 35085
imp 35086 89
imp 35087 89
all 35088
imp 35089 89
imp 35090 89
imp 35082 35091
imp 35092 89
= 35075 5960
imp 35094 89
all 35095
imp 35096 89
imp 35097 89
all 35098
imp 35099 89
= 35083 6253
imp 35101 89
all 35102
imp 35103 89
imp 35104 89
all 35105
imp 35106 89
imp 35107 89
imp 35100 35108
imp 35109 89
imp 35110 985
imp 35093 35111
imp 17086 35112
imp 10680 35113
all 35114
all 35115
all 35116
+ 12018 1829
+ 35118 1455
= 35119 11246
imp 35120 89
all 35121
imp 35122 89
imp 35123 89
all 35124
imp 35125 89
+ 570 1841
+ 35127 1455
= 35128 6607
imp 35129 89
all 35130
imp 35131 89
imp 35132 89
all 35133
imp 35134 89
imp 35135 89
imp 35126 35136
imp 35137 89
= 35119 1458
imp 35139 89
all 35140
imp 35141 89
imp 35142 89
all 35143
imp 35144 89
= 35128 1467
imp 35146 89
all 35147
imp 35148 89
imp 35149 89
all 35150
imp 35151 89
imp 35152 89
imp 35145 35153
imp 35154 89
imp 35155 985
imp 35138 35156
imp 1453 35157
imp 11244 35158
all 35159
all 35160
all 35161
all 35162
+ 1830 3572
= 35164 11339
imp 35165 89
all 35166
imp 35167 89
imp 35168 89
all 35169
imp 35170 89
+ 1842 3572
= 35172 6630
imp 35173 89
all 35174
imp 35175 89
imp 35176 89
all 35177
imp 35178 89
imp 35179 89
imp 35171 35180
imp 35181 89
= 35164 3575
imp 35183 89
all 35184
imp 35185 89
imp 35186 89
all 35187
imp 35188 89
= 35172 3584
imp 35190 89
all 35191
imp 35192 89
imp 35193 89
all 35194
imp 35195 89
imp 35196 89
imp 35189 35197
imp 35198 89
imp 35199 985
imp 35182 35200
imp 3571 35201
imp 11337 35202
all 35203
all 35204
all 35205
all 35206
all 35207
spec 1883 402 3375
spec 35208 117 35209
spec 35163 17 35210
spec 35117 398 35211
spec 35074 353 35212
spec 35023 230 35213
spec 34966 132 35214
mp 34907 35215 3375
mp 34703 35216 3375
mp 34896 35217 3375
+ 1565 11662
+ 35219 2803
= 35220 34759
imp 35221 89
all 35222
imp 35223 89
imp 35224 89
all 35225
imp 35226 89
+ 17 1218
+ 35228 2803
= 35229 2833
imp 35230 89
all 35231
imp 35232 89
imp 35233 89
all 35234
imp 35235 89
imp 35236 89
imp 35227 35237
imp 35238 89
imp 9887 12547
imp 35240 89
imp 35241 89
imp 1261 35242
imp 35243 89
imp 35244 89
imp 1249 35245
imp 35246 89
imp 35247 89
all 35248
imp 35249 89
imp 35250 89
all 35251
imp 35252 89
imp 35253 89
all 35254
imp 35255 89
imp 35256 89
all 35257
imp 35258 89
= 1899 9890
imp 35260 89
all 35261
imp 35262 89
+ 9895 398
= 132 35264
imp 35265 89
all 35266
imp 35267 89
imp 35268 89
imp 35263 35269
imp 35270 89
imp 35271 9964
imp 35272 89
imp 35273 89
imp 9887 35274
imp 35275 89
imp 35276 89
imp 1261 35277
imp 35278 89
imp 35279 89
imp 1249 35280
imp 35281 89
imp 35282 89
all 35283
imp 35284 89
imp 35285 89
all 35286
imp 35287 89
imp 35288 89
all 35289
imp 35290 89
imp 35291 89
all 35292
imp 35293 89
imp 25475 89
imp 34689 35295
imp 35296 89
imp 35294 35297
imp 35259 35298
imp 10004 12648
imp 35300 89
imp 35301 89
imp 1261 35302
imp 35303 89
imp 35304 89
imp 1249 35305
imp 35306 89
imp 35307 89
all 35308
imp 35309 89
imp 35310 89
all 35311
imp 35312 89
imp 35313 89
all 35314
imp 35315 89
imp 35316 89
all 35317
imp 35318 89
imp 9576 89
imp 10103 35320
imp 35319 35321
all 35322
imp 12692 5840
all 35324
all 35325
all 35326
all 35327
all 35328
imp 35329 12729
imp 35330 89
imp 35331 89
imp 1261 35332
imp 35333 89
imp 35334 89
imp 1249 35335
imp 35336 89
imp 35337 89
all 35338
imp 35339 89
imp 35340 89
all 35341
imp 35342 89
imp 35343 89
all 35344
imp 35345 89
imp 35346 89
all 35347
imp 35348 89
= 1382 12700
imp 35350 89
all 35351
imp 35352 89
+ 12705 353
= 132 35354
imp 35355 89
all 35356
imp 35357 89
imp 35358 89
imp 35353 35359
imp 35360 89
= 1262 7371
imp 35362 89
all 35363
imp 35364 89
+ 7376 230
= 17 35366
imp 35367 89
all 35368
imp 35369 89
imp 35370 89
imp 35365 35371
imp 35372 89
imp 35373 89
imp 35361 35374
imp 35375 89
imp 35376 89
imp 35329 35377
imp 35378 89
imp 35379 89
imp 1261 35380
imp 35381 89
imp 35382 89
imp 1249 35383
imp 35384 89
imp 35385 89
all 35386
imp 35387 89
imp 35388 89
all 35389
imp 35390 89
imp 35391 89
all 35392
imp 35393 89
imp 35394 89
all 35395
imp 35396 89
= 353 5
imp 35398 983
imp 35399 89
imp 35397 35400
imp 35349 35401
all 35402
all 35403
imp 12846 7013
all 35405
all 35406
all 35407
all 35408
all 35409
imp 35410 12887
imp 35411 89
imp 35412 89
imp 1261 35413
imp 35414 89
imp 35415 89
imp 1249 35416
imp 35417 89
imp 35418 89
all 35419
imp 35420 89
imp 35421 89
all 35422
imp 35423 89
imp 35424 89
all 35425
imp 35426 89
imp 35427 89
all 35428
imp 35429 89
= 1382 12855
imp 35431 89
all 35432
imp 35433 89
+ 12860 353
= 132 35435
imp 35436 89
all 35437
imp 35438 89
imp 35439 89
imp 35434 35440
imp 35441 89
= 1262 12870
imp 35443 89
all 35444
imp 35445 89
+ 12875 230
= 17 35447
imp 35448 89
all 35449
imp 35450 89
imp 35451 89
imp 35446 35452
imp 35453 89
imp 35454 89
imp 35442 35455
imp 35456 89
imp 35457 89
imp 35410 35458
imp 35459 89
imp 35460 89
imp 1261 35461
imp 35462 89
imp 35463 89
imp 1249 35464
imp 35465 89
imp 35466 89
all 35467
imp 35468 89
imp 35469 89
all 35470
imp 35471 89
imp 35472 89
all 35473
imp 35474 89
imp 35475 89
all 35476
imp 35477 89
imp 35478 985
imp 35430 35479
all 35480
all 35481
all 35482
spec 35483 117 3375
spec 35404 17 35484
spec 35323 5 35485
spec 35299 1 35486
mp 22908 35487 3375
mp 9869 35488 3375
mp 981 3375 3375
intro 35490
intro 35491
mp 984 35489 35492
intro 35493
dne 35494
subst 9540 117 5 35495 9548
+ 34355 2803
= 35497 34759
imp 35498 89
all 35499
imp 35500 89
imp 35501 89
all 35502
imp 35503 89
+ 34364 2803
= 35505 2833
imp 35506 89
all 35507
imp 35508 89
imp 35509 89
all 35510
imp 35511 89
imp 35512 89
imp 35504 35513
imp 35514 89
mp 982 3375 3375
intro 35516
intro 35517
mp 984 35489 35518
intro 35519
dne 35520
subst 994 17 1 35521 9514
subst 35515 1 17 35522 3375
subst 35239 5 117 35496 35523
mp 34877 35218 35524
intro 35525
mp 34722 3375 3375
intro 35527
intro 35528
mp 34724 3375 35529
intro 35530
dne 35531
mp 34722 35526 35532
intro 35533
mp 34703 3375 3375
intro 35535
intro 35536
mp 34724 3375 35537
intro 35538
dne 35539
mp 34703 35534 35540
intro 35541
mp 34725 3375 3375
intro 35543
intro 35544
mp 34727 3375 35545
intro 35546
dne 35547
mp 34725 35542 35548
intro 35549
mp 9869 3375 3375
intro 35551
intro 35552
mp 34727 3375 35553
intro 35554
dne 35555
mp 9869 35550 35556
intro 35557
mp 34728 35558 3375
mp 34860 3375 35559
intro 35560
gen 35561
mp 34730 3375 35562
intro 35563
dne 35564
mp 34856 3375 35565
intro 35566
gen 35567
mp 34733 34852 35568
intro 35569
dne 35570
intro 35571
mp 34626 3375 3375
intro 35573
intro 35574
mp 34628 3375 35575
intro 35576
dne 35577
mp 34626 35572 35578
intro 35579
mp 34607 3375 3375
intro 35581
intro 35582
mp 34628 3375 35583
intro 35584
dne 35585
mp 34607 35580 35586
intro 35587
mp 34629 3375 3375
intro 35589
intro 35590
mp 34631 3375 35591
intro 35592
dne 35593
mp 34629 35588 35594
intro 35595
mp 34631 3375 34410
intro 35597
dne 35598
mp 9602 35596 35599
intro 35600
mp 34632 35601 3375
mp 34696 3375 35602
intro 35603
gen 35604
mp 34634 3375 35605
intro 35606
dne 35607
mp 34692 3375 35608
intro 35609
gen 35610
mp 34637 34688 35611
intro 35612
dne 35613
intro 35614
intro 35615
gen 35616
gen 35617
gen 35618
gen 35619
intro 35620
gen 35621
mp 34466 34596 35622
gen 35623
mp 1943 34438 35624
intro 35625
= 3763 1855
imp 35627 89
all 35628
imp 35629 89
imp 35630 89
all 35631
imp 35632 89
= 17840 3671
imp 35634 89
all 35635
imp 35636 89
imp 35637 89
all 35638
imp 35639 89
imp 3938 9574
imp 34604 35641
imp 35640 35642
imp 410 109
imp 3115 35644
imp 3704 35645
all 35646
spec 1808 353 3375
spec 35647 117 35648
spec 35643 5 35649
+ 11838 411
= 17840 35651
imp 35652 89
all 35653
imp 35654 89
imp 35655 89
all 35656
imp 35657 89
+ 11838 3341
= 35659 3671
imp 35660 89
all 35661
imp 35662 89
imp 35663 89
all 35664
imp 35665 89
imp 35666 35640
imp 35658 35667
+ 398 3057
= 35669 3059
imp 35670 89
all 35671
imp 35672 89
imp 35673 89
all 35674
imp 35675 89
= 35669 3071
imp 35677 89
all 35678
imp 35679 89
imp 35680 89
all 35681
imp 35682 89
imp 3704 35683
imp 35676 35684
all 35685
spec 3741 117 3742
spec 35686 1342 35687
spec 35668 5 35688
= 3962 35651
imp 35690 89
all 35691
imp 35692 89
imp 35693 89
all 35694
imp 35695 89
imp 35666 35696
+ 17 3057
= 35698 3059
imp 35699 89
all 35700
imp 35701 89
imp 35702 89
all 35703
imp 35704 89
imp 3704 35705
all 35706
spec 1176 353 3375
spec 35707 1342 35708
spec 35697 117 35709
mp 1840 3375 3375
intro 35711
intro 35712
mp 1853 3375 35713
intro 35714
dne 35715
mp 1840 35710 35716
mp 17826 35689 35717
mp 1862 3375 3375
intro 35719
intro 35720
mp 1872 3375 35721
intro 35722
dne 35723
mp 1862 35718 35724
mp 35633 35650 35725
mp 1813 3375 3375
intro 35727
intro 35728
mp 1815 3375 35729
intro 35730
dne 35731
mp 1813 35726 35732
mp 1820 3375 3375
intro 35734
intro 35735
mp 1826 3375 35736
intro 35737
dne 35738
mp 1820 35733 35739
mp 981 3375 35740
= 3628 1863
imp 35742 89
all 35743
imp 35744 89
imp 35745 89
all 35746
imp 35747 89
imp 3938 25475
imp 17279 35749
imp 3685 35750
spec 35647 17 35648
spec 35751 1 35752
+ 1842 646
= 3628 35754
imp 35755 89
all 35756
imp 35757 89
imp 35758 89
all 35759
imp 35760 89
+ 11848 411
= 3661 35762
imp 35763 89
all 35764
imp 35765 89
imp 35766 89
all 35767
imp 35768 89
= 22358 3671
imp 35770 89
all 35771
imp 35772 89
imp 35773 89
all 35774
imp 35775 89
imp 35776 3685
imp 35769 35777
spec 3714 1356 3743
spec 35778 1 35779
= 3962 35762
imp 35781 89
all 35782
imp 35783 89
imp 35784 89
all 35785
imp 35786 89
imp 35776 35787
spec 35707 1356 35708
spec 35788 17 35789
mp 1851 3375 3375
intro 35791
intro 35792
mp 1853 3375 35793
intro 35794
dne 35795
mp 1851 35790 35796
mp 35761 35780 35797
mp 1870 3375 3375
intro 35799
intro 35800
mp 1872 3375 35801
intro 35802
dne 35803
mp 1870 35798 35804
mp 35748 35753 35805
mp 547 3375 3375
intro 35807
intro 35808
mp 1815 3375 35809
intro 35810
dne 35811
mp 547 35806 35812
mp 1824 3375 3375
intro 35814
intro 35815
mp 1826 3375 35816
intro 35817
dne 35818
mp 1824 35813 35819
mp 982 35741 35820
intro 35821
intro 35822
intro 35823
intro 35824
intro 35825
gen 35826
gen 35827
gen 35828
gen 35829
gen 35830
gen 35831
gen 35832
mp 1884 35626 35833
intro 35834
imp 2347 982
imp 126 35836
spec 219 5 3375
spec 35837 1 35838
+ 5 132
= 358 35840
imp 35841 89
all 35842
imp 35843 89
imp 35844 126
imp 817 35845
+ 5 230
= 174 35847
imp 35848 89
all 35849
imp 35850 89
imp 35851 113
imp 886 35852
all 35853
spec 1798 17 3375
spec 35854 5 35855
spec 35846 1 35856
mp 785 35857 3375
= 118 1790
imp 35859 89
all 35860
imp 35861 89
imp 2544 26796
imp 26188 35863
spec 26809 17 26810
spec 35864 42 35865
mp 1803 35866 3375
spec 35860 1 3375
spec 26563 1 26564
mp 27425 35868 35869
intro 35870
mp 35862 35867 35871
mp 1794 35858 35872
mp 113 35839 35873
= 7 854
imp 35875 89
all 35876
imp 35877 89
= 174 35840
imp 35879 89
all 35880
imp 35881 89
imp 35882 113
imp 795 35883
spec 35854 1 35855
spec 35884 5 35885
+ 132 746
= 16866 35887
imp 35888 89
all 35889
imp 35890 89
imp 35891 89
all 35892
imp 35893 89
imp 817 35894
= 32770 1193
imp 35896 89
all 35897
imp 35898 89
imp 35899 89
all 35900
imp 35901 89
imp 886 35902
all 35903
spec 1176 17 3375
spec 35904 5 35905
spec 35895 1 35906
mp 785 35907 3375
mp 1173 35886 35908
= 118 854
imp 35910 89
all 35911
imp 35912 89
spec 30579 28033 30580
mp 492 35914 3375
= 18 28033
spec 35911 5 3375
spec 26563 5 26564
mp 35916 35917 35918
intro 35919
mp 35913 35915 35920
mp 35878 35909 35921
mp 209 35874 35922
intro 35923
intro 35924
intro 35925
gen 35926
gen 35927
gen 35928
mp 1809 35835 35929
intro 35930
+ 1790 1
= 35932 17
imp 35933 89
all 35934
imp 35935 89
= 358 852
imp 35937 89
all 35938
imp 35939 89
+ 852 1
= 35941 5
imp 35942 89
all 35943
imp 35944 89
imp 35945 26796
imp 35940 35946
spec 26809 42 26810
spec 35947 5 35948
mp 1794 35949 3375
imp 191 35945
imp 795 35951
+ 26559 1
= 35953 5
imp 35954 89
all 35955
imp 35956 89
imp 191 35957
imp 886 35958
all 35959
spec 1788 17 3375
spec 35960 1 35961
spec 35952 5 35962
mp 1173 35963 35908
imp 2355 492
spec 226 5 3375
spec 35965 1 35966
mp 205 35967 3375
mp 224 35964 35968
mp 35936 35950 35969
mp 26787 26788 35970
intro 35971
dne 35972
intro 35973
intro 35974
gen 35975
gen 35976
gen 35977
mp 1799 35931 35978
intro 35979
= 118 251
imp 35981 89
all 35982
imp 35983 89
imp 26796 126
imp 35984 35985
spec 27568 6 27569
spec 35986 1 35987
spec 107 5 3375
mp 27389 35988 35989
mp 191 35990 3375
+ 19509 1
= 35992 17
imp 35993 89
all 35994
imp 35995 89
= 164 17
imp 35997 89
all 35998
imp 35999 89
= 35992 140
imp 36001 89
all 36002
imp 36003 89
+ 132 230
+ 36005 1
= 36006 138
imp 36007 89
all 36008
imp 36009 89
= 139 5
imp 36011 89
all 36012
imp 36013 89
= 36006 5
imp 36015 89
all 36016
imp 36017 89
imp 36014 36018
imp 36010 36019
+ 230 353
+ 36021 1
= 36022 17
imp 36023 89
all 36024
imp 36025 89
= 36022 5
imp 36027 89
all 36028
imp 36029 89
imp 113 36030
imp 36026 36031
all 36032
spec 130 854 3375
spec 36033 25 36034
spec 36020 5 36035
= 36006 19668
imp 36037 89
all 36038
imp 36039 89
imp 26290 36040
imp 27616 36041
= 19717 230
imp 36043 89
all 36044
imp 36045 89
= 26227 2468
imp 36047 89
all 36048
imp 36049 89
imp 113 36050
imp 36046 36051
all 36052
= 6029 117
imp 36054 89
all 36055
imp 36056 89
+ 16716 1
= 36058 140
imp 36059 89
all 36060
imp 36061 89
imp 113 36062
imp 36057 36063
all 36064
all 36065
spec 149 17 3375
spec 36066 17 36067
spec 36053 117 36068
spec 36042 1 36069
mp 29702 36070 29761
= 771 5
imp 36072 89
all 36073
imp 36074 89
= 746 5
imp 36076 89
all 36077
imp 36078 89
imp 197 26290
imp 36079 36080
spec 1715 117 3375
spec 36081 1 36082
+ 138 746
= 802 36084
imp 36085 89
all 36086
imp 36087 89
imp 36088 89
all 36089
imp 36090 89
imp 36091 36075
imp 36075 36091
imp 36093 89
imp 36092 36094
+ 26226 363
= 869 36096
imp 36097 89
all 36098
imp 36099 89
imp 36100 89
all 36101
imp 36102 89
imp 36103 36079
imp 36079 36103
imp 36105 89
imp 36104 36106
imp 36107 89
+ 838 548
= 32779 36109
imp 36110 89
all 36111
imp 36112 89
imp 36113 89
all 36114
imp 36115 89
= 363 5
imp 36117 89
all 36118
imp 36119 89
imp 36116 36120
imp 36120 36116
imp 36122 89
imp 36121 36123
imp 36124 89
all 36125
spec 1778 117 3375
spec 36126 17 36127
spec 36108 1 36128
mp 36092 3375 3375
intro 36130
intro 36131
mp 36095 36129 36132
intro 36133
dne 36134
= 869 879
imp 36136 89
all 36137
imp 36138 89
imp 36139 89
all 36140
imp 36141 89
= 1 140
refl 25
law 36144
subst 36143 25 5 3375 36145
subst 36142 5 25 36146 3375
mp 36091 36135 36147
mp 36075 36083 36148
mp 197 36149 3375
mp 2544 36071 36150
mp 36004 36036 36151
= 140 1
imp 36153 36014
spec 115 25 3375
spec 36154 5 36155
mp 110 36156 3375
mp 36000 36152 36157
intro 36158
imp 26806 35295
spec 194 17 3375
spec 36160 5 36161
mp 29654 36162 3375
= 29049 1
= 29049 118
refl 30612
law 36166
subst 36165 0 1 32994 36167
subst 36164 25 5 3375 36168
= 1 29049
subst 36170 30612 17 31019 36167
subst 25475 30612 5 36169 36171
mp 37 36163 36172
intro 36173
mp 197 36159 36174
mp 35996 3375 36175
intro 36176
gen 36177
mp 112 35991 36178
intro 36179
dne 36180
intro 36181
intro 36182
gen 36183
gen 36184
gen 36185
mp 1789 35980 36186
intro 36187
+ 0 771
= 1165 36189
imp 36190 89
all 36191
imp 36192 89
imp 36193 89
all 36194
imp 36195 89
+ 0 746
= 16866 36197
imp 36198 89
all 36199
imp 36200 89
imp 36201 89
all 36202
imp 36203 89
imp 36204 36075
spec 1754 17 3375
spec 36205 1 36206
+ 838 776
+ 29049 771
= 36208 36209
imp 36210 89
all 36211
imp 36212 89
imp 36213 89
all 36214
imp 36215 89
+ 854 786
+ 30612 746
= 36217 36218
imp 36219 89
all 36220
imp 36221 89
imp 36222 89
all 36223
imp 36224 89
= 787 36197
imp 36226 89
all 36227
imp 36228 89
imp 36229 89
all 36230
imp 36231 89
imp 36225 36232
+ 852 868
+ 854 363
= 36234 36235
imp 36236 89
all 36237
imp 36238 89
imp 36239 89
all 36240
imp 36241 89
+ 132 868
= 36243 1193
imp 36244 89
all 36245
imp 36246 89
imp 36247 89
all 36248
imp 36249 89
imp 36242 36250
all 36251
+ 852 1555
+ 854 548
= 36253 36254
imp 36255 89
all 36256
imp 36257 89
imp 36258 89
all 36259
imp 36260 89
= 3746 2022
imp 36262 89
all 36263
imp 36264 89
imp 36265 89
all 36266
imp 36267 89
imp 36261 36268
all 36269
all 36270
spec 1759 17 3375
spec 36271 1 36272
spec 36252 0 36273
spec 36233 5 36274
+ 19703 786
= 36276 788
imp 36277 89
all 36278
imp 36279 89
imp 36280 89
all 36281
imp 36282 89
= 1 30612
refl 16833
law 36285
subst 36284 16833 5 16835 36286
refl 8
law 36288
spec 35895 8 35906
mp 1771 36290 3375
subst 35894 8 8 36289 36291
subst 36283 5 16833 36287 36292
mp 36216 36275 36293
mp 36196 36207 36294
intro 36295
mp 1772 3375 36296
= 36208 1166
imp 36298 89
all 36299
imp 36300 89
imp 36301 89
all 36302
imp 36303 89
+ 19703 746
= 16866 36305
imp 36306 89
all 36307
imp 36308 89
imp 36309 89
all 36310
imp 36311 89
imp 36283 36312
spec 35904 8 35905
spec 36313 5 36314
+ 28242 746
= 16866 36316
imp 36317 89
all 36318
imp 36319 89
imp 36320 89
all 36321
imp 36322 89
imp 36232 36225
imp 36250 36242
all 36325
imp 36268 36261
all 36327
all 36328
spec 866 17 3375
spec 36329 1 36330
spec 36326 0 36331
spec 36324 5 36332
imp 36075 36204
spec 1762 17 3375
spec 36334 1 36335
mp 1734 36336 3375
mp 36196 36333 36337
subst 36323 8 8 36289 36338
subst 36283 16833 5 16835 36339
mp 36304 36315 36340
intro 36341
mp 1773 36297 36342
intro 36343
gen 36344
gen 36345
gen 36346
mp 1779 36188 36347
intro 36348
= 777 36189
imp 36350 89
all 36351
imp 36352 89
imp 36353 89
all 36354
imp 36355 89
+ 17 2782
= 36357 1745
imp 36358 89
all 36359
imp 36360 89
spec 36354 0 3375
+ 5 2771
+ 0 70
= 36363 36364
spec 36359 1 3375
= 36357 1
= 153 1
+ 0 153
= 1 36369
= 36369 1
+ 0 30006
spec 3 30006 3375
= 36369 2
refl 36364
law 36375
subst 36374 70 30006 30125 36376
subst 36371 36372 30006 36373 36377
subst 36370 36364 30006 36378 36376
subst 36368 30006 36364 36379 30125
= 1 153
refl 70
law 36382
subst 36381 70 5 3375 36383
subst 982 70 36364 36380 36384
= 36357 25
mul0 17
law 36387
refl 36363
law 36389
subst 36386 2771 0 36388 36390
subst 36367 16833 5 16835 36391
subst 36367 5 36364 36385 36392
mp 36365 36366 36393
intro 36394
mp 36361 36362 36395
intro 36396
mp 36356 3375 36397
intro 36398
gen 36399
mp 1711 3375 36400
intro 36401
dne 36402
intro 36403
gen 36404
gen 36405
mp 1763 36349 36406
intro 36407
+ 353 1555
= 36409 1557
imp 36410 89
all 36411
imp 36412 89
imp 36413 89
all 36414
imp 36415 89
* 353 17
+ 230 36417
= 36418 870
imp 36419 89
all 36420
imp 36421 89
spec 36414 5 3375
spec 36420 1 3375
+ 17 802
+ 17 803
= 36425 36426
+ 1 36418
+ 1 36243
= 36428 36429
= 36418 36243
imp 36430 36431
+ 353 6615
+ 1 36433
= 36434 13
= 36433 5
imp 36435 36436
all 36437
spec 46 802 3375
spec 36438 803 36439
spec 36432 17 36440
+ 117 36418
= 36442 1
+ 117 230
+ 36444 36417
= 36445 1
+ 19509 868
= 36447 1
+ 15288 854
+ 117 36243
= 1 36450
= 36450 1
+ 17 28394
+ 117 27951
+ 2132 118
= 36454 36455
spec 28750 15288 28751
spec 36456 117 36457
= 36450 118
= 36243 1
= 36243 133
refl 803
law 36462
subst 36461 746 15288 28541 36463
subst 36460 28456 28394 28461 36464
refl 36426
law 36466
subst 36459 803 28394 36465 36467
subst 36452 36453 36449 36458 36468
subst 36451 36426 36449 36469 36467
+ 854 15288
+ 19509 2132
= 36472 1
+ 17 28456
+ 117 28458
= 36475 118
refl 36474
law 36477
subst 36476 28456 28394 28461 36478
= 35992 19714
spec 28771 117 28772
spec 36480 15288 36481
subst 36473 36474 36453 36479 36482
subst 36473 36453 36449 36458 36483
= 36447 35992
refl 855
law 36486
subst 36485 746 15288 28541 36487
subst 36448 36471 36449 36484 36488
subst 36448 36449 36426 36470 36489
subst 36446 855 36426 36490 3375
+ 27909 852
= 1 36445
+ 852 27909
+ 36444 27926
= 36495 1
+ 27909 132
+ 17 36497
+ 117 27960
+ 27926 118
= 36499 36500
spec 28750 27909 28751
spec 36501 132 36502
+ 132 27909
+ 17 36504
+ 230 27926
+ 117 36506
= 36507 118
spec 28237 27909 28238
refl 36505
law 36510
subst 36508 36504 36497 36509 36511
+ 36444 1
+ 117 19717
= 36513 36514
spec 28771 132 28772
spec 36515 27909 36516
subst 36496 36505 36498 36512 36517
subst 36496 36498 36492 36503 36518
= 36445 36513
spec 28539 5 28540
refl 853
law 36522
subst 36520 786 27909 36521 36523
subst 36446 36494 36492 36519 36524
subst 36493 853 36492 36525 36523
= 36442 118
= 36418 1
= 36418 19717
refl 802
law 36530
subst 36529 786 27909 36521 36531
subst 36528 36504 36497 36509 36532
refl 36425
law 36534
subst 36527 802 36497 36533 36535
subst 36443 36498 36492 36503 36536
subst 36443 36492 853 36526 36537
subst 36443 853 36426 36491 36538
mp 36427 36441 36539
mp 804 36424 36540
intro 36541
mp 36422 36423 36542
intro 36543
mp 36416 3375 36544
intro 36545
gen 36546
mp 858 3375 36547
intro 36548
dne 36549
mp 877 3375 36550
intro 36551
gen 36552
mp 861 3375 36553
intro 36554
dne 36555
intro 36556
gen 36557
gen 36558
gen 36559
gen 36560
mp 1760 36408 36561
intro 36562
+ 117 151
= 771 36564
imp 36565 89
all 36566
imp 36567 89
= 771 151
imp 36569 89
all 36570
imp 36571 89
= 746 19668
imp 36573 89
all 36574
imp 36575 89
imp 36576 1060
imp 36079 36577
= 363 18
imp 36579 89
all 36580
imp 36581 89
= 363 17
imp 36583 89
all 36584
imp 36585 89
imp 36582 36586
imp 36120 36587
all 36588
spec 1743 117 3375
spec 36589 17 36590
spec 36578 153 36591
= 153 153
spec 36570 5 3375
refl 153
law 36595
mp 36593 36594 36596
intro 36597
mp 36572 36592 36598
= 493 1034
spec 36566 1 3375
= 776 1
= 1 36564
refl 1034
law 36604
subst 36603 1034 1745 3375 36605
+ 0 776
= 1 36607
= 36607 1
+ 0 2268
spec 3 2268 3375
= 36607 2
refl 1745
law 36613
subst 36612 493 2268 29564 36614
subst 36609 36610 2268 36611 36615
subst 36608 1745 2268 36616 36614
subst 36602 2268 1745 36617 29564
subst 36602 1745 1034 36606 36618
mp 36600 36601 36619
intro 36620
mp 36568 36599 36621
mp 775 3375 36622
intro 36623
gen 36624
mp 1748 3375 36625
intro 36626
dne 36627
mp 1726 3375 36628
intro 36629
gen 36630
mp 1751 3375 36631
intro 36632
dne 36633
intro 36634
gen 36635
gen 36636
mp 1755 36563 36637
intro 36638
= 493 28033
imp 36640 89
all 36641
imp 36642 89
= 771 17
imp 36644 89
all 36645
imp 36646 89
= 771 18
imp 36648 89
all 36649
imp 36650 89
imp 36651 36075
imp 36647 36652
= 746 17
imp 36654 89
all 36655
imp 36656 89
= 746 18
imp 36658 89
all 36659
imp 36660 89
imp 36661 36079
imp 36657 36662
all 36663
spec 1738 17 3375
spec 36664 1 36665
spec 36653 5 36666
mp 1734 36667 3375
subst 36075 8 13 28272 3375
mp 36643 36668 36669
intro 36670
intro 36671
gen 36672
gen 36673
gen 36674
mp 1744 36639 36675
intro 36676
= 771 838
imp 36678 89
all 36679
= 746 117
imp 36681 89
all 36682
imp 36683 89
+ 19703 1
= 36685 132
imp 36686 89
all 36687
imp 36688 89
spec 92 132 3375
subst 36120 0 17 33031 36690
intro 36691
= 118 0
imp 36693 89
all 36694
imp 36695 89
spec 1721 17 3375
+ 0 132
= 35992 36698
imp 36699 89
all 36700
imp 36701 89
+ 0 5
= 28769 36703
imp 36704 89
all 36705
imp 36706 89
= 133 0
imp 36708 89
all 36709
imp 36710 89
imp 36707 36711
= 21637 18
imp 36713 89
all 36714
imp 36715 89
imp 36716 26552
all 36717
spec 171 17 3375
spec 36718 0 36719
spec 36712 117 36720
= 36685 36698
imp 36722 89
all 36723
imp 36724 89
= 35992 19703
imp 36726 89
all 36727
imp 36728 89
+ 230 132
= 36006 36730
imp 36731 89
all 36732
imp 36733 89
+ 36730 1
= 36735 5
imp 36736 89
all 36737
imp 36738 89
imp 36739 36018
imp 36734 36740
+ 0 117
spec 36033 838 36034
spec 36741 36742 36743
= 854 838
= 19509 1
imp 36746 36018
spec 115 854 3375
spec 36747 838 36748
= 1 19703
refl 838
law 36751
subst 36750 838 854 19709 36752
mp 36745 36749 36753
mp 36729 36744 36754
= 133 36698
imp 36756 89
all 36757
imp 36758 89
= 36735 230
imp 36760 89
all 36761
imp 36762 89
imp 26290 36739
imp 36763 36764
+ 353 230
+ 36766 1
= 36767 17
imp 36768 89
all 36769
imp 36770 89
= 36767 5
imp 36772 89
all 36773
imp 36774 89
imp 113 36775
imp 36771 36776
all 36777
spec 130 838 3375
spec 36778 117 36779
spec 36765 36742 36780
mp 36689 36781 3375
= 117 36742
spec 27604 36742 27605
= 1 36698
spec 3 117 3375
refl 36742
law 36787
subst 36785 36742 117 36786 36788
mp 36783 36784 36789
mp 36759 36782 36790
mp 36725 36755 36791
mp 36702 36721 36792
mp 36696 36697 36793
mp 482 36692 36794
intro 36795
+ 786 1
= 36797 132
imp 36798 89
all 36799
imp 36800 89
= 36685 786
imp 36802 89
all 36803
imp 36804 89
= 36735 36417
imp 36806 89
all 36807
imp 36808 89
+ 36417 1
= 36810 5
imp 36811 89
all 36812
imp 36813 89
imp 36814 36739
imp 36809 36815
spec 36778 771 36779
spec 36816 117 36817
= 838 771
= 19703 1
imp 36820 36739
spec 115 838 3375
spec 36821 771 36822
= 1 786
refl 771
law 36825
subst 36824 771 838 3375 36826
mp 36819 36823 36827
mp 36805 36818 36828
* 230 17
+ 36830 1
= 36831 132
imp 36832 89
all 36833
imp 36834 89
= 36797 36830
imp 36836 89
all 36837
imp 36838 89
= 36810 6592
imp 36840 89
all 36841
imp 36842 89
+ 6592 1
= 36844 5
imp 36845 89
all 36846
imp 36847 89
imp 36848 36814
imp 36843 36849
+ 6615 1
= 36851 17
imp 36852 89
all 36853
imp 36854 89
= 36851 5
imp 36856 89
all 36857
imp 36858 89
imp 113 36859
imp 36855 36860
all 36861
spec 130 771 3375
spec 36862 776 36863
spec 36850 117 36864
= 6029 353
imp 36866 89
all 36867
imp 36868 89
= 36810 868
imp 36870 89
all 36871
imp 36872 89
imp 113 36873
imp 36869 36874
= 6080 398
imp 36876 89
all 36877
imp 36878 89
+ 9413 1
= 36880 1555
imp 36881 89
all 36882
imp 36883 89
imp 113 36884
imp 36879 36885
all 36886
= 6182 117
imp 36888 89
all 36889
imp 36890 89
+ 9425 1
= 36892 153
imp 36893 89
all 36894
imp 36895 89
imp 113 36896
imp 36891 36897
all 36898
all 36899
spec 162 132 3375
spec 36900 132 36901
spec 36887 1 36902
spec 36875 5 36903
spec 97 132 3375
mp 36046 36904 36905
imp 2355 2347
spec 211 5 3375
spec 36907 1 36908
mp 205 36909 3375
mp 209 36906 36910
mp 36839 36865 36911
= 776 117
= 36830 1
imp 36914 36848
spec 115 776 3375
spec 36915 117 36916
mp 36913 36917 3375
mp 36835 36912 36918
mp 36801 36829 36919
mp 36689 36796 36920
mp 36684 3375 36921
intro 36922
= 363 132
imp 36924 89
all 36925
imp 36926 89
spec 36925 1 3375
= 35887 19703
= 28545 19706
= 868 132
imp 36930 36931
+ 1 9413
= 36933 13
= 9413 5
imp 36934 36935
all 36936
spec 46 746 3375
spec 36937 117 36938
spec 36932 132 36939
= 869 1
+ 36830 746
+ 6592 868
= 36943 1
* 230 25
* 353 140
= 36946 1
= 36946 363
refl 36945
law 36949
subst 36948 25 5 3375 36950
subst 36947 786 19703 3375 36951
= 1 36946
* 353 118
+ 6592 363
= 36954 36955
* 398 8
+ 1555 548
= 36957 36958
all 36959
spec 74 230 3375
spec 36960 17 36961
spec 36956 1 36962
subst 36953 36945 36942 36963 36950
subst 36944 36945 19703 36952 36964
= 869 28545
= 1 6592
refl 36830
law 36968
subst 36967 36830 132 3375 36969
refl 35887
law 36971
subst 36966 132 36830 36970 36972
subst 36941 36942 19703 36965 36973
mp 36929 36940 36974
mp 36681 36928 36975
intro 36976
mp 36927 3375 36977
intro 36978
gen 36979
mp 112 3375 36980
intro 36981
dne 36982
mp 36684 3375 36983
intro 36984
mp 205 36923 36985
intro 36986
dne 36987
mp 36684 3375 36988
intro 36989
gen 36990
mp 36680 3375 36991
intro 36992
dne 36993
mp 36647 3375 36994
intro 36995
gen 36996
mp 1725 3375 36997
intro 36998
dne 36999
intro 37000
intro 37001
gen 37002
gen 37003
gen 37004
mp 1739 36677 37005
intro 37006
spec 219 1 3375
spec 218 0 37008
mp 1720 37009 3375
mp 102 37010 29662
intro 37011
gen 37012
mp 1722 37007 37013
intro 37014
+ 153 1
= 37016 17
imp 37017 89
all 37018
imp 37019 89
= 118 153
imp 37021 89
all 37022
imp 37023 89
= 133 151
imp 37025 89
all 37026
imp 37027 89
= 152 5
imp 37029 89
all 37030
imp 37031 89
imp 37032 2544
imp 37028 37033
spec 26555 70 26556
spec 37034 5 37035
= 133 776
imp 37037 89
all 37038
imp 37039 89
imp 907 37040
spec 1707 17 3375
spec 37041 1 37042
mp 907 37043 32897
mp 37024 37036 37044
imp 36368 37032
spec 115 70 3375
spec 37046 5 37047
mp 1709 37048 3375
mp 37020 37045 37049
intro 37050
= 153 493
subst 37052 1 0 3375 36383
subst 36368 2771 0 36388 37053
subst 982 70 0 37054 36384
mp 924 3375 37055
intro 37056
mp 197 37051 37057
mp 122 3375 37058
intro 37059
gen 37060
mp 1711 3375 37061
intro 37062
dne 37063
intro 37064
intro 37065
gen 37066
gen 37067
mp 1716 37015 37068
intro 37069
+ 2783 1
= 37071 69
imp 37072 89
all 37073
imp 37074 89
= 25 2783
imp 37076 89
all 37077
imp 37078 89
= 118 2770
imp 37080 89
all 37081
imp 37082 89
+ 2770 1
= 37084 5
imp 37085 89
all 37086
imp 37087 89
imp 37088 126
imp 37083 37089
spec 27568 16826 27569
spec 37090 59 37091
= 5 16826
imp 982 126
spec 115 5 3375
spec 37094 16826 37095
= 1 2783
refl 16826
law 37098
subst 37097 16826 5 16860 37099
mp 37093 37096 37100
mp 37079 37092 37101
= 37084 153
imp 37103 89
all 37104
imp 37105 89
imp 907 37106
imp 29702 37107
= 152 776
imp 37109 89
all 37110
imp 37111 89
imp 113 37112
imp 27616 37113
all 37114
= 19717 117
imp 37116 89
all 37117
imp 37118 89
= 36831 153
imp 37120 89
all 37121
imp 37122 89
imp 113 37123
imp 37119 37124
all 37125
all 37126
spec 162 5 3375
spec 37127 5 37128
spec 37115 51 37129
spec 37108 1 37130
mp 26742 37131 26744
mp 907 37132 3375
mp 37075 37102 37133
intro 37134
gen 37135
gen 37136
mp 1708 37070 37137
intro 37138
imp 924 89
imp 17080 37140
imp 37141 89
imp 9441 89
imp 1077 89
imp 9477 37144
imp 37145 89
= 230 51
imp 733 89
imp 37147 37148
imp 37149 89
= 1899 23847
imp 37151 89
all 37152
imp 37153 89
+ 23852 398
= 230 37155
imp 37156 89
all 37157
imp 37158 89
imp 37159 89
imp 37154 37160
imp 37161 89
imp 24008 9871
imp 37162 37163
= 174 23761
imp 37165 89
all 37166
imp 37167 89
+ 23766 17
= 353 37169
imp 37170 89
all 37171
imp 37172 89
imp 37173 89
imp 37168 37174
imp 37175 89
= 7 23761
imp 37177 89
all 37178
imp 37179 89
+ 23766 5
= 353 37181
imp 37182 89
all 37183
imp 37184 89
imp 37185 89
imp 37180 37186
imp 37187 89
imp 37188 109
imp 37176 37189
all 37190
= 174 26595
imp 37192 89
all 37193
imp 37194 89
+ 26600 17
= 398 37196
imp 37197 89
all 37198
imp 37199 89
imp 37200 89
imp 37195 37201
imp 37202 89
imp 26845 109
imp 37203 37204
all 37205
all 37206
= 395 319
imp 37208 89
all 37209
imp 37210 89
imp 37211 89
imp 317 37212
imp 37213 89
= 395 331
imp 37215 89
all 37216
imp 37217 89
imp 37218 89
imp 330 37219
imp 37220 89
imp 37221 109
imp 37214 37222
all 37223
all 37224
all 37225
spec 344 117 3375
spec 37226 17 37227
spec 37207 0 37228
spec 37191 230 37229
spec 37164 51 37230
mp 1658 37231 3375
mp 1249 37232 3375
mp 37147 3375 37233
= 1382 24059
imp 37235 89
all 37236
imp 37237 89
+ 24064 353
= 117 37239
imp 37240 89
all 37241
imp 37242 89
imp 37243 89
imp 37238 37244
imp 37245 89
imp 24072 9754
imp 37246 37247
spec 33642 132 33664
spec 37248 0 37249
mp 1670 37250 3375
mp 1261 37251 3375
mp 733 37234 37252
intro 37253
intro 37254
mp 1670 3375 3375
intro 37256
intro 37257
mp 1672 3375 37258
intro 37259
dne 37260
mp 1670 37255 37261
intro 37262
mp 1658 3375 3375
intro 37264
intro 37265
mp 1672 3375 37266
intro 37267
dne 37268
mp 1658 37263 37269
intro 37270
mp 1673 3375 3375
intro 37272
intro 37273
mp 1675 3375 37274
intro 37275
dne 37276
mp 1673 37271 37277
intro 37278
mp 1646 3375 3375
intro 37280
intro 37281
mp 1675 3375 37282
intro 37283
dne 37284
mp 1646 37279 37285
intro 37286
mp 1676 3375 3375
intro 37288
intro 37289
mp 1678 3375 37290
intro 37291
dne 37292
mp 1676 37287 37293
intro 37294
mp 1678 3375 25927
intro 37296
dne 37297
mp 1261 37295 37298
intro 37299
mp 1679 3375 3375
intro 37301
intro 37302
mp 1681 3375 37303
intro 37304
dne 37305
mp 1679 37300 37306
intro 37307
mp 1681 3375 25943
intro 37309
dne 37310
mp 1249 37308 37311
intro 37312
mp 1682 37313 3375
mp 37150 3375 37314
intro 37315
gen 37316
mp 1684 3375 37317
intro 37318
dne 37319
mp 37146 3375 37320
intro 37321
gen 37322
mp 1687 3375 37323
intro 37324
dne 37325
mp 37143 3375 37326
intro 37327
gen 37328
mp 1690 3375 37329
intro 37330
dne 37331
mp 37142 3375 37332
intro 37333
gen 37334
mp 1693 3375 37335
intro 37336
dne 37337
intro 37338
gen 37339
gen 37340
gen 37341
mp 1701 37139 37342
intro 37343
imp 1813 89
imp 17240 37345
imp 37346 89
= 17252 1833
imp 37348 89
all 37349
imp 37350 89
imp 37351 89
all 37352
imp 37353 89
imp 37354 89
imp 17251 37355
imp 37356 89
imp 37357 89
imp 37347 37358
imp 37359 89
imp 37360 89
imp 17236 37361
imp 37362 89
imp 37363 89
all 37364
imp 37365 89
imp 37366 89
all 37367
imp 37368 89
imp 34637 89
= 1382 402
imp 37371 89
all 37372
imp 37373 89
imp 37374 89
imp 34661 37375
imp 37376 89
= 17379 10206
imp 37378 89
all 37379
imp 37380 89
imp 37381 89
all 37382
imp 37383 89
imp 37384 89
imp 34670 37385
imp 37386 89
imp 37387 89
imp 37377 37388
imp 37389 89
imp 37390 89
imp 34135 37391
imp 37392 89
imp 37393 89
all 37394
imp 37395 89
imp 37396 89
all 37397
imp 37398 89
= 34168 34878
imp 37400 89
all 37401
imp 37402 89
imp 37403 89
all 37404
imp 37405 89
= 34177 34886
imp 37407 89
all 37408
imp 37409 89
imp 37410 89
all 37411
imp 37412 89
imp 37413 89
imp 37406 37414
imp 37415 89
imp 37416 89
imp 34907 37417
imp 37418 89
imp 37419 89
imp 9869 37420
imp 37421 89
imp 37422 89
all 37423
imp 37424 89
imp 37425 89
all 37426
imp 37427 89
* 1885 132
s 37429
= 7 37430
imp 37431 89
all 37432
imp 37433 89
* 1 37430
+ 37435 5
= 230 37436
imp 37437 89
all 37438
imp 37439 89
imp 37440 89
imp 37434 37441
imp 37442 89
imp 37443 89
all 37444
imp 24023 89
all 37446
imp 37447 89
= 398 290
imp 37449 89
all 37450
imp 37451 89
imp 37452 89
imp 288 37453
imp 37454 89
imp 37455 89
all 37456
imp 37457 89
all 37458
spec 536 117 3375
spec 37459 17 37460
spec 37448 353 37461
= 10316 16611
imp 37463 89
all 37464
imp 37465 89
imp 37466 89
all 37467
imp 37468 89
= 10324 34930
imp 37470 89
all 37471
imp 37472 89
imp 37473 89
all 37474
imp 37475 89
imp 37476 89
imp 37469 37477
imp 37478 89
imp 37479 89
imp 34918 37480
imp 37481 89
imp 37482 89
imp 9987 37483
imp 37484 89
imp 37485 89
all 37486
imp 37487 89
imp 37488 89
all 37489
imp 37490 89
= 7 1493
imp 37492 89
all 37493
imp 37494 89
+ 1498 5
= 132 37496
imp 37497 89
all 37498
imp 37499 89
imp 37500 89
imp 37495 37501
imp 37502 89
imp 37503 89
all 37504
imp 2645 89
all 37506
imp 37507 89
imp 33240 89
all 37509
imp 37510 89
all 37511
spec 536 17 3375
spec 37512 5 37513
spec 37508 398 37514
= 10455 16620
imp 37516 89
all 37517
imp 37518 89
imp 37519 89
all 37520
imp 37521 89
= 10464 34987
imp 37523 89
all 37524
imp 37525 89
imp 37526 89
all 37527
imp 37528 89
imp 37529 89
imp 37522 37530
imp 37531 89
imp 37532 89
imp 34977 37533
imp 37534 89
imp 37535 89
imp 10103 37536
imp 37537 89
imp 37538 89
all 37539
imp 37540 89
imp 37541 89
all 37542
imp 37543 89
= 35497 16611
imp 37545 89
all 37546
imp 37547 89
imp 37548 89
all 37549
imp 37550 89
= 35505 34930
imp 37552 89
all 37553
imp 37554 89
imp 37555 89
all 37556
imp 37557 89
imp 37558 89
imp 37551 37559
imp 37560 89
imp 37561 89
imp 34918 37562
imp 37563 89
imp 37564 89
imp 35294 37565
imp 37566 89
imp 37567 89
all 37568
imp 37569 89
spec 37542 5 3375
spec 37568 1 3375
= 402 1242
imp 37573 89
all 37574
imp 37575 89
imp 37576 89
imp 1240 37577
imp 37578 89
= 1343 1276
imp 37580 89
all 37581
imp 37582 89
imp 37583 89
imp 1274 37584
imp 37585 89
= 1343 1306
imp 37587 89
all 37588
imp 37589 89
imp 37590 89
imp 1304 37591
imp 37592 89
imp 37593 2955
imp 1298 37594
imp 37586 37595
imp 8235 37596
all 37597
all 37598
all 37599
all 37600
all 37601
= 1262 8243
imp 37603 89
all 37604
imp 37605 89
+ 8248 230
= 402 37607
imp 37608 89
all 37609
imp 37610 89
imp 37611 89
imp 37606 37612
imp 37613 89
= 229 6673
imp 37615 89
all 37616
imp 37617 89
+ 6678 132
= 17 37619
imp 37620 89
all 37621
imp 37622 89
imp 37623 89
imp 37618 37624
imp 37625 89
imp 37626 89
imp 37614 37627
imp 37628 89
imp 37629 89
imp 37602 37630
imp 37631 89
imp 37632 89
imp 1261 37633
imp 37634 89
imp 37635 89
imp 37579 37636
imp 37637 89
imp 37638 89
all 37639
imp 37640 89
imp 37641 89
all 37642
imp 37643 89
imp 37644 89
all 37645
imp 37646 89
spec 9867 230 3375
imp 24108 3280
imp 1298 37649
imp 24135 37650
imp 7195 37651
all 37652
all 37653
all 37654
all 37655
all 37656
* 5324 398
s 37658
= 229 37659
imp 37660 89
all 37661
imp 37662 89
* 1 37659
+ 37664 132
= 395 37665
imp 37666 89
all 37667
imp 37668 89
imp 37669 89
imp 37663 37670
imp 37671 89
= 358 5472
imp 37673 89
all 37674
imp 37675 89
+ 5477 117
= 17 37677
imp 37678 89
all 37679
imp 37680 89
imp 37681 89
imp 37676 37682
imp 37683 89
imp 37684 89
imp 37672 37685
imp 37686 89
imp 37687 89
imp 37657 37688
imp 37689 89
imp 37690 89
imp 1261 37691
imp 37692 89
imp 37693 89
imp 23974 37694
imp 37695 89
imp 37696 89
all 37697
imp 37698 89
imp 37699 89
all 37700
imp 37701 89
spec 37645 132 3375
= 1061 24045
imp 37704 89
all 37705
imp 37706 89
+ 24050 51
= 398 37708
imp 37709 89
all 37710
imp 37711 89
imp 37712 89
imp 37707 37713
imp 37714 89
= 230 1254
imp 37716 89
all 37717
imp 37718 89
imp 37719 89
imp 1253 37720
imp 37721 89
* 231 667
s 37723
= 229 37724
imp 37725 89
all 37726
imp 37727 89
* 1 37724
+ 37729 132
= 1263 37730
imp 37731 89
all 37732
imp 37733 89
imp 37734 89
imp 37728 37735
imp 37736 89
= 570 1291
imp 37738 89
all 37739
imp 37740 89
imp 37741 89
imp 1289 37742
imp 37743 89
* 602 667
s 37745
= 174 37746
imp 37747 89
all 37748
imp 37749 89
* 1 37746
+ 37751 17
= 1263 37752
imp 37753 89
all 37754
imp 37755 89
imp 37756 89
imp 37750 37757
imp 37758 89
= 570 1321
imp 37760 89
all 37761
imp 37762 89
imp 37763 89
imp 1319 37764
imp 37765 89
imp 37766 3597
imp 37759 37767
imp 37744 37768
imp 37737 37769
imp 6971 37770
all 37771
all 37772
all 37773
all 37774
all 37775
* 3420 353
s 37777
= 358 37778
imp 37779 89
all 37780
imp 37781 89
* 1 37778
+ 37783 117
= 398 37784
imp 37785 89
all 37786
imp 37787 89
imp 37788 89
imp 37782 37789
imp 37790 89
= 174 5268
imp 37792 89
all 37793
imp 37794 89
+ 5273 17
= 230 37796
imp 37797 89
all 37798
imp 37799 89
imp 37800 89
imp 37795 37801
imp 37802 89
imp 37803 89
imp 37791 37804
imp 37805 89
imp 37806 89
imp 37776 37807
imp 37808 89
imp 37809 89
imp 37722 37810
imp 37811 89
imp 37812 89
imp 37715 37813
imp 37814 89
imp 37815 89
all 37816
imp 37817 89
spec 37700 117 3375
= 352 1236
imp 37820 89
all 37821
imp 37822 89
+ 1241 0
= 132 37824
imp 37825 89
all 37826
imp 37827 89
imp 37828 89
imp 37823 37829
imp 37830 89
= 358 1270
imp 37832 89
all 37833
imp 37834 89
+ 1275 117
= 402 37836
imp 37837 89
all 37838
imp 37839 89
imp 37840 89
imp 37835 37841
imp 37842 89
= 7 1300
imp 37844 89
all 37845
imp 37846 89
+ 1305 5
= 402 37848
imp 37849 89
all 37850
imp 37851 89
imp 37852 89
imp 37847 37853
imp 37854 89
imp 37855 1480
imp 23804 37856
imp 37843 37857
imp 23789 37858
imp 1441 37859
all 37860
all 37861
all 37862
all 37863
all 37864
* 1491 230
s 37866
= 174 37867
imp 37868 89
all 37869
imp 37870 89
* 1 37867
+ 37872 17
= 353 37873
imp 37874 89
all 37875
imp 37876 89
imp 37877 89
imp 37871 37878
imp 37879 89
imp 37880 37504
imp 37881 89
imp 37882 89
imp 37865 37883
imp 37884 89
imp 37885 89
imp 37831 37886
imp 37887 89
imp 37888 89
imp 23774 37889
imp 37890 89
spec 37816 17 3375
mp 23774 3375 3375
mp 37831 3375 3375
= 1382 7158
imp 37895 89
all 37896
imp 37897 89
= 1262 24156
imp 37899 89
all 37900
imp 37901 89
+ 24161 230
= 1263 37903
imp 37904 89
all 37905
imp 37906 89
imp 37907 89
imp 37902 37908
imp 37909 89
= 358 24187
imp 37911 89
all 37912
imp 37913 89
+ 24192 117
= 1263 37915
imp 37916 89
all 37917
imp 37918 89
imp 37919 89
imp 37914 37920
imp 37921 89
imp 6892 3569
imp 37923 89
+ 11663 3572
= 37925 6630
imp 37926 89
all 37927
imp 37928 89
imp 37929 89
all 37930
imp 37931 89
+ 11673 3572
= 37933 3584
imp 37934 89
all 37935
imp 37936 89
imp 37937 89
all 37938
imp 37939 89
imp 37940 89
imp 37932 37941
imp 37942 89
imp 37943 89
imp 37924 37944
imp 37945 89
imp 25045 37946
imp 37922 37947
imp 27212 37948
imp 37910 37949
imp 37898 37950
= 1899 7369
imp 37952 89
all 37953
imp 37954 89
= 1382 24254
imp 37956 89
all 37957
imp 37958 89
+ 24259 353
= 1329 37960
imp 37961 89
all 37962
imp 37963 89
imp 37964 89
imp 37959 37965
imp 37966 89
= 174 24284
imp 37968 89
all 37969
imp 37970 89
+ 24289 17
= 1329 37972
imp 37973 89
all 37974
imp 37975 89
imp 37976 89
imp 37971 37977
imp 37978 89
+ 1830 3254
= 37980 3257
imp 37981 89
all 37982
imp 37983 89
imp 37984 89
all 37985
imp 37986 89
+ 1842 3254
= 37988 3266
imp 37989 89
all 37990
imp 37991 89
imp 37992 89
all 37993
imp 37994 89
imp 37995 89
imp 37987 37996
imp 37997 89
imp 37998 89
imp 3253 37999
imp 38000 89
imp 25341 38001
imp 37979 38002
imp 27224 38003
imp 37967 38004
imp 37955 38005
all 38006
= 1886 12853
imp 38008 89
all 38009
imp 38010 89
= 1899 24346
imp 38012 89
all 38013
imp 38014 89
+ 24351 398
= 1343 38016
imp 38017 89
all 38018
imp 38019 89
imp 38020 89
imp 38015 38021
imp 38022 89
= 358 27228
imp 38024 89
all 38025
imp 38026 89
+ 27233 117
= 1263 38028
imp 38029 89
all 38030
imp 38031 89
imp 38032 89
imp 38027 38033
imp 38034 89
= 174 24376
imp 38036 89
all 38037
imp 38038 89
+ 24381 17
= 1343 38040
imp 38041 89
all 38042
imp 38043 89
imp 38044 89
imp 38039 38045
imp 38046 89
* 3428 667
s 38048
= 7 38049
imp 38050 89
all 38051
imp 38052 89
* 1 38049
+ 38054 5
= 1263 38055
imp 38056 89
all 38057
imp 38058 89
imp 38059 89
imp 38053 38060
imp 38061 89
+ 22798 2929
= 38063 2932
imp 38064 89
all 38065
imp 38066 89
imp 38067 89
all 38068
imp 38069 89
+ 22807 2929
= 38071 2941
imp 38072 89
all 38073
imp 38074 89
imp 38075 89
all 38076
imp 38077 89
imp 38078 89
imp 38070 38079
imp 38080 89
imp 38081 89
imp 2927 38082
imp 38083 89
imp 38062 38084
imp 38047 38085
imp 38035 38086
imp 38023 38087
imp 38011 38088
all 38089
all 38090
= 7086 22909
imp 38092 89
all 38093
imp 38094 89
= 229 24439
imp 38096 89
all 38097
imp 38098 89
+ 24444 132
= 1442 38100
imp 38101 89
all 38102
imp 38103 89
imp 38104 89
imp 38099 38105
imp 38106 89
* 1491 1263
s 38108
= 358 38109
imp 38110 89
all 38111
imp 38112 89
* 1 38109
+ 38114 117
= 1329 38115
imp 38116 89
all 38117
imp 38118 89
imp 38119 89
imp 38113 38120
imp 38121 89
= 174 24469
imp 38123 89
all 38124
imp 38125 89
+ 24474 17
= 1442 38127
imp 38128 89
all 38129
imp 38130 89
imp 38131 89
imp 38126 38132
imp 38133 89
* 1955 1263
s 38135
= 7 38136
imp 38137 89
all 38138
imp 38139 89
* 1 38136
+ 38141 5
= 1329 38142
imp 38143 89
all 38144
imp 38145 89
imp 38146 89
imp 38140 38147
imp 38148 89
imp 38149 4639
imp 38134 38150
imp 38122 38151
imp 38107 38152
imp 38095 38153
all 38154
all 38155
all 38156
= 229 24511
imp 38158 89
all 38159
imp 38160 89
+ 24516 132
= 1454 38162
imp 38163 89
all 38164
imp 38165 89
imp 38166 89
imp 38161 38167
imp 38168 89
* 231 1329
s 38170
= 358 38171
imp 38172 89
all 38173
imp 38174 89
* 1 38171
+ 38176 117
= 1343 38177
imp 38178 89
all 38179
imp 38180 89
imp 38181 89
imp 38175 38182
imp 38183 89
= 174 24541
imp 38185 89
all 38186
imp 38187 89
+ 24546 17
= 1454 38189
imp 38190 89
all 38191
imp 38192 89
imp 38193 89
imp 38188 38194
imp 38195 89
* 602 1329
s 38197
= 7 38198
imp 38199 89
all 38200
imp 38201 89
* 1 38198
+ 38203 5
= 1343 38204
imp 38205 89
all 38206
imp 38207 89
imp 38208 89
imp 38202 38209
imp 38210 89
imp 38211 4777
imp 38196 38212
imp 38184 38213
imp 38169 38214
imp 23397 38215
all 38216
all 38217
all 38218
all 38219
spec 38220 132 3375
spec 38157 117 38221
spec 38091 17 38222
spec 38007 5 38223
spec 37951 1 38224
= 6422 1944
imp 38226 89
all 38227
imp 38228 89
= 1382 1442
imp 38230 89
all 38231
imp 38232 89
+ 1442 1
= 38234 5
imp 38235 89
all 38236
imp 38237 89
imp 38238 24873
imp 38233 38239
spec 24886 1329 24887
spec 38240 6783 38241
mp 1441 38242 3375
spec 107 1329 3375
mp 38229 38243 38244
mp 1948 38225 38245
mp 23789 38246 3375
mp 37843 38247 3375
mp 23804 38248 3375
mp 37855 38249 3375
intro 38250
intro 38251
intro 38252
intro 38253
intro 38254
gen 38255
gen 38256
gen 38257
gen 38258
gen 38259
mp 37865 3375 38260
mp 37880 3375 3375
mp 37503 38262 3375
intro 38263
mp 37882 38261 38264
intro 38265
mp 37885 37894 38266
intro 38267
mp 37888 37893 38268
intro 38269
mp 37891 37892 38270
intro 38271
mp 37818 37819 38272
intro 38273
mp 37702 37703 38274
intro 38275
mp 37647 37648 38276
intro 38277
mp 9869 3375 38278
= 1899 1957
imp 38280 89
all 38281
imp 38282 89
+ 1962 398
= 132 38284
imp 38285 89
all 38286
imp 38287 89
imp 38288 89
imp 38283 38289
imp 38290 89
* 1955 230
s 38292
= 1886 38293
imp 38294 89
all 38295
imp 38296 89
* 1 38293
+ 38298 395
= 353 38299
imp 38300 89
all 38301
imp 38302 89
imp 38303 89
imp 38297 38304
imp 38305 89
= 7086 1491
imp 38307 89
all 38308
imp 38309 89
= 7809 3420
imp 38311 89
all 38312
imp 38313 89
* 3420 132
s 38315
= 174 38316
imp 38317 89
all 38318
imp 38319 89
* 1 38316
+ 38321 17
= 230 38322
imp 38323 89
all 38324
imp 38325 89
imp 38326 89
imp 38320 38327
imp 38328 89
* 5390 353
s 38330
= 7086 38331
imp 38332 89
all 38333
imp 38334 89
* 1 38331
+ 38336 402
= 398 38337
imp 38338 89
all 38339
imp 38340 89
imp 38341 89
imp 38335 38342
imp 38343 89
* 5390 132
s 38345
= 7 38346
imp 38347 89
all 38348
imp 38349 89
* 1 38346
+ 38351 5
= 230 38352
imp 38353 89
all 38354
imp 38355 89
imp 38356 89
imp 38350 38357
imp 38358 89
imp 34911 4853
imp 38360 89
+ 11687 2803
= 38362 16611
imp 38363 89
all 38364
imp 38365 89
imp 38366 89
all 38367
imp 38368 89
+ 11696 2803
= 38370 2865
imp 38371 89
all 38372
imp 38373 89
imp 38374 89
all 38375
imp 38376 89
imp 38377 89
imp 38369 38378
imp 38379 89
imp 38380 89
imp 38361 38381
imp 38382 89
imp 38359 38383
imp 38344 38384
imp 38329 38385
imp 37791 38386
imp 38314 38387
= 7913 5324
imp 38389 89
all 38390
imp 38391 89
* 5324 230
s 38393
= 358 38394
imp 38395 89
all 38396
imp 38397 89
* 1 38394
+ 38399 117
= 353 38400
imp 38401 89
all 38402
imp 38403 89
imp 38404 89
imp 38398 38405
imp 38406 89
* 10499 398
s 38408
= 174 38409
imp 38410 89
all 38411
imp 38412 89
* 1 38409
+ 38414 17
= 395 38415
imp 38416 89
all 38417
imp 38418 89
imp 38419 89
imp 38413 38420
imp 38421 89
* 10499 230
s 38423
= 7 38424
imp 38425 89
all 38426
imp 38427 89
* 1 38424
+ 38429 5
= 353 38430
imp 38431 89
all 38432
imp 38433 89
imp 38434 89
imp 38428 38435
imp 38436 89
imp 38437 1636
imp 38422 38438
imp 38407 38439
imp 37672 38440
imp 38392 38441
all 38442
= 9770 1264
imp 38444 89
all 38445
imp 38446 89
* 1264 395
s 38448
= 1262 38449
imp 38450 89
all 38451
imp 38452 89
* 1 38449
+ 38454 230
= 402 38455
imp 38456 89
all 38457
imp 38458 89
imp 38459 89
imp 38453 38460
imp 38461 89
* 1264 353
s 38463
= 358 38464
imp 38465 89
all 38466
imp 38467 89
* 1 38464
+ 38469 117
= 398 38470
imp 38471 89
all 38472
imp 38473 89
imp 38474 89
imp 38468 38475
imp 38476 89
* 22829 395
s 38478
= 174 38479
imp 38480 89
all 38481
imp 38482 89
* 1 38479
+ 38484 17
= 402 38485
imp 38486 89
all 38487
imp 38488 89
imp 38489 89
imp 38483 38490
imp 38491 89
* 22829 353
s 38493
= 7 38494
imp 38495 89
all 38496
imp 38497 89
* 1 38494
+ 38499 5
= 398 38500
imp 38501 89
all 38502
imp 38503 89
imp 38504 89
imp 38498 38505
imp 38506 89
+ 11861 1344
= 38508 1347
imp 38509 89
all 38510
imp 38511 89
imp 38512 89
all 38513
imp 38514 89
+ 11870 1344
= 38516 1358
imp 38517 89
all 38518
imp 38519 89
imp 38520 89
all 38521
imp 38522 89
imp 38523 89
imp 38515 38524
imp 38525 89
imp 38526 89
imp 1340 38527
imp 38528 89
imp 38507 38529
imp 38492 38530
imp 38477 38531
imp 38462 38532
imp 38447 38533
all 38534
all 38535
= 9888 6783
imp 38537 89
all 38538
imp 38539 89
* 6783 402
s 38541
= 229 38542
imp 38543 89
all 38544
imp 38545 89
* 1 38542
+ 38547 132
= 570 38548
imp 38549 89
all 38550
imp 38551 89
imp 38552 89
imp 38546 38553
imp 38554 89
* 6783 398
s 38556
= 358 38557
imp 38558 89
all 38559
imp 38560 89
* 1 38557
+ 38562 117
= 395 38563
imp 38564 89
all 38565
imp 38566 89
imp 38567 89
imp 38561 38568
imp 38569 89
* 22920 402
s 38571
= 174 38572
imp 38573 89
all 38574
imp 38575 89
* 1 38572
+ 38577 17
= 570 38578
imp 38579 89
all 38580
imp 38581 89
imp 38582 89
imp 38576 38583
imp 38584 89
* 22920 398
s 38586
= 7 38587
imp 38588 89
all 38589
imp 38590 89
* 1 38587
+ 38592 5
= 395 38593
imp 38594 89
all 38595
imp 38596 89
imp 38597 89
imp 38591 38598
imp 38599 89
imp 38600 17108
imp 38585 38601
imp 38570 38602
imp 38555 38603
imp 38540 38604
all 38605
all 38606
all 38607
imp 1948 37859
all 38609
all 38610
all 38611
all 38612
spec 38613 395 3375
spec 38608 5 38614
spec 38536 1 38615
spec 38443 398 38616
spec 38388 353 38617
spec 97 1885 3375
mp 38310 38618 38619
mp 37880 38620 3375
mp 37503 38621 3375
mp 38306 38622 3375
mp 38291 38623 3375
mp 37419 38279 38624
intro 38625
mp 37422 37572 38626
intro 38627
mp 37570 37571 38628
intro 38629
mp 37544 3375 38630
intro 38631
gen 38632
mp 37505 37515 38633
intro 38634
dne 38635
mp 37491 3375 38636
intro 38637
gen 38638
mp 37445 37462 38639
intro 38640
dne 38641
intro 38642
mp 1413 3375 3375
intro 38644
intro 38645
mp 1415 3375 38646
intro 38647
dne 38648
mp 1413 38643 38649
intro 38650
mp 1398 3375 3375
intro 38652
intro 38653
mp 1415 3375 38654
intro 38655
dne 38656
mp 1398 38651 38657
intro 38658
mp 1416 3375 3375
intro 38660
intro 38661
mp 1418 3375 38662
intro 38663
dne 38664
mp 1416 38659 38665
intro 38666
mp 1381 3375 3375
intro 38668
intro 38669
mp 1418 3375 38670
intro 38671
dne 38672
mp 1381 38667 38673
intro 38674
mp 1419 3375 3375
intro 38676
intro 38677
mp 1421 3375 38678
intro 38679
dne 38680
mp 1419 38675 38681
intro 38682
mp 1421 3375 25927
intro 38684
dne 38685
mp 1261 38683 38686
intro 38687
mp 1422 3375 3375
intro 38689
intro 38690
mp 1424 3375 38691
intro 38692
dne 38693
mp 1422 38688 38694
intro 38695
mp 1424 3375 25943
intro 38697
dne 38698
mp 1249 38696 38699
intro 38700
mp 1425 38701 3375
mp 37428 3375 38702
intro 38703
gen 38704
mp 1427 3375 38705
intro 38706
dne 38707
mp 37399 3375 38708
intro 38709
gen 38710
mp 1430 3375 38711
intro 38712
dne 38713
mp 37370 3375 38714
intro 38715
gen 38716
mp 1433 3375 38717
intro 38718
dne 38719
mp 37369 3375 38720
intro 38721
gen 38722
mp 1436 3375 38723
intro 38724
dne 38725
intro 38726
gen 38727
gen 38728
gen 38729
gen 38730
mp 1595 37344 38731
intro 38732
* 347 1191
+ 38734 347
+ 38735 868
= 38736 1220
imp 38737 89
all 38738
imp 38739 89
imp 38740 89
all 38741
imp 38742 89
+ 38735 363
= 1217 38744
imp 38745 89
all 38746
imp 38747 89
imp 38748 89
all 38749
imp 38750 89
+ 1355 347
+ 38752 1555
+ 6524 18042
* 347 38754
+ 38755 347
+ 38756 548
= 38753 38757
imp 38758 89
all 38759
imp 38760 89
imp 38761 89
all 38762
imp 38763 89
+ 38756 1555
= 38765 2031
imp 38766 89
all 38767
imp 38768 89
imp 38769 89
all 38770
imp 38771 89
= 38753 2031
imp 38773 89
all 38774
imp 38775 89
imp 38776 89
all 38777
imp 38778 89
imp 38772 38779
imp 38764 38780
+ 6003 1831
= 38782 1855
imp 38783 89
all 38784
imp 38785 89
imp 38786 89
all 38787
imp 38788 89
= 38782 1863
imp 38790 89
all 38791
imp 38792 89
imp 38793 89
all 38794
imp 38795 89
imp 17751 38796
imp 38789 38797
all 38798
* 347 7526
+ 38800 347
+ 3688 347
spec 17780 38802 17781
spec 38799 38801 38803
spec 38781 6488 38804
+ 347 868
+ 347 363
= 38806 38807
imp 38808 89
all 38809
imp 38810 89
imp 38811 89
all 38812
imp 38813 89
+ 1215 868
+ 38734 363
= 38815 38816
imp 38817 89
all 38818
imp 38819 89
imp 38820 89
all 38821
imp 38822 89
+ 1355 1555
+ 38755 548
= 38824 38825
imp 38826 89
all 38827
imp 38828 89
imp 38829 89
all 38830
imp 38831 89
+ 347 1555
= 38833 2031
imp 38834 89
all 38835
imp 38836 89
imp 38837 89
all 38838
imp 38839 89
+ 38755 17
+ 38841 548
= 38753 38842
imp 38843 89
all 38844
imp 38845 89
imp 38846 89
all 38847
imp 38848 89
imp 38840 38849
imp 38832 38850
+ 1218 1831
* 398 398
* 348 6524
+ 38853 38854
* 347 38855
+ 38856 646
= 38852 38857
imp 38858 89
all 38859
imp 38860 89
imp 38861 89
all 38862
imp 38863 89
+ 1218 117
+ 38865 1831
+ 38856 17
+ 38867 646
= 38866 38868
imp 38869 89
all 38870
imp 38871 89
imp 38872 89
all 38873
imp 38874 89
imp 17751 38875
imp 38864 38876
all 38877
+ 1841 3341
= 38879 4268
imp 38880 89
all 38881
imp 38882 89
imp 38883 89
all 38884
imp 38885 89
+ 1841 117
+ 38887 3341
= 38888 22090
imp 38889 89
all 38890
imp 38891 89
imp 38892 89
all 38893
imp 38894 89
imp 3784 38895
imp 38886 38896
all 38897
all 38898
spec 22115 3688 22116
spec 38899 38800 38900
spec 38878 347 38901
spec 38851 347 38902
+ 1191 363
= 878 38904
imp 38905 89
all 38906
imp 38907 89
imp 38908 89
all 38909
imp 38910 89
+ 347 548
= 38833 38912
imp 38913 89
all 38914
imp 38915 89
imp 38916 89
all 38917
imp 38918 89
+ 1565 548
= 38824 38920
imp 38921 89
all 38922
imp 38923 89
imp 38924 89
all 38925
imp 38926 89
imp 17807 38927
imp 38919 38928
+ 1215 1831
+ 1565 646
= 38930 38931
imp 38932 89
all 38933
imp 38934 89
imp 38935 89
all 38936
imp 38937 89
imp 17751 38938
imp 4150 38939
all 38940
= 4151 4268
imp 38942 89
all 38943
imp 38944 89
imp 38945 89
all 38946
imp 38947 89
+ 1215 3341
= 38949 17849
imp 38950 89
all 38951
imp 38952 89
imp 38953 89
all 38954
imp 38955 89
imp 3784 38956
imp 38948 38957
all 38958
all 38959
spec 17881 347 17882
spec 38960 347 38961
spec 38941 5 38962
spec 38929 7526 38963
spec 22127 347 22128
mp 38814 38964 38965
+ 38754 1555
= 38967 2031
imp 38968 89
all 38969
imp 38970 89
imp 38971 89
all 38972
imp 38973 89
+ 38754 548
= 17895 38975
imp 38976 89
all 38977
imp 38978 89
imp 38979 89
all 38980
imp 38981 89
imp 38974 38982
spec 17912 7526 17913
spec 38983 5 38984
mp 1200 3375 3375
intro 38986
intro 38987
mp 1213 3375 38988
intro 38989
dne 38990
mp 1200 38985 38991
mp 38911 38966 38992
mp 38823 38903 38993
mp 38814 38994 38965
mp 38751 38805 38995
* 347 1100
+ 38997 38997
* 347 1180
+ 38999 38999
= 39000 1
= 1 6505
= 6505 1
* 9052 9052
* 20932 20932
= 39005 1
+ 18058 18058
spec 20567 18058 20573
+ 21428 21428
+ 21430 21430
= 39010 1
+ 18058 21428
+ 18096 21430
= 39013 20565
refl 39012
law 39015
subst 39014 21428 18058 21440 39016
= 39010 21444
refl 39009
law 39019
subst 39018 21428 18058 21440 39020
subst 39011 39012 39007 39017 39021
spec 21485 9052 21491
subst 39006 39009 39007 39022 39023
subst 39006 39007 20859 39008 39024
* 9052 1215
* 20932 1355
= 39027 21483
refl 39026
law 39029
subst 39028 1215 9052 21703 39030
* 1 1355
= 6505 39032
refl 6488
law 39034
subst 39033 1215 9052 21703 39035
subst 39003 39026 39004 39031 39036
subst 39003 39004 20859 39025 39037
subst 39002 6488 20859 39038 39035
+ 18058 38997
+ 18096 38999
= 39041 20565
= 38999 1
* 3973 1180
= 39044 1
+ 19374 19374
= 39046 1
+ 1180 19374
= 39048 18132
refl 19803
law 39050
subst 39049 19309 1100 19380 39051
= 39046 19384
refl 19800
law 39054
subst 39053 19309 1100 19380 39055
subst 39047 19803 18058 39052 39056
spec 4112 1100 4118
subst 39045 19800 18058 39057 39058
* 1 1180
= 38999 39060
refl 38997
law 39062
subst 39061 347 3973 4053 39063
subst 39043 19792 18058 39059 39064
refl 39040
law 39066
subst 39042 38997 18058 39065 39067
+ 1 38999
= 39000 39069
refl 38998
law 39071
subst 39070 38997 18058 39065 39072
subst 39001 39040 39007 39068 39073
subst 39001 39007 20859 39008 39074
subst 39001 20859 6488 39039 39075
* 347 6524
+ 39077 39077
+ 39078 548
= 17895 39079
imp 39080 89
all 39081
imp 39082 89
imp 39083 89
all 39084
imp 39085 89
* 347 2740
+ 38997 39087
* 347 7560
+ 38999 39089
= 39090 1
+ 413 20425
+ 413 39092
+ 413 39093
+ 51 39094
+ 51 39095
* 347 7569
+ 39097 347
= 1 39098
= 39098 1
+ 39094 3973
+ 1100 20430
+ 1100 39102
+ 1100 39103
+ 39104 3973
= 39105 1
+ 51 39093
+ 51 39107
+ 413 39108
+ 51 39103
+ 51 39110
+ 1100 39111
= 39112 1
+ 413 39107
+ 51 39114
+ 1100 39110
+ 51 39116
= 39117 352
spec 18130 39093 18137
refl 39115
law 39120
subst 39118 39114 39095 39119 39121
spec 18130 39107 18137
subst 39113 39115 39096 39122 39123
+ 39093 3973
+ 413 39125
+ 39103 3973
+ 1100 39127
= 39128 18128
= 39127 1
+ 51 39092
+ 51 39131
+ 413 39132
+ 51 39102
+ 51 39134
+ 1100 39135
= 39136 1
+ 413 39131
+ 51 39138
+ 1100 39134
+ 51 39140
= 39141 352
spec 18130 39092 18137
refl 39139
law 39144
subst 39142 39138 39107 39143 39145
spec 18130 39131 18137
subst 39137 39139 39108 39146 39147
+ 39092 3973
+ 413 39149
+ 39102 3973
+ 1100 39151
= 39152 18128
= 39151 1
+ 51 20426
+ 413 39155
+ 51 20431
+ 1100 39157
= 39158 1
+ 413 20426
+ 51 39160
+ 1100 20431
+ 51 39162
= 39163 352
spec 18130 20425 18137
refl 39161
law 39166
subst 39164 39160 39131 39165 39167
spec 18130 20426 18137
subst 39159 39161 39132 39168 39169
+ 20425 3973
+ 413 39171
+ 20430 3973
+ 1100 39173
= 39174 18128
= 39173 1
+ 51 20424
+ 51 39177
+ 413 39178
+ 51 20429
+ 51 39180
+ 1100 39181
= 39182 1
+ 413 39177
+ 51 39184
+ 1100 39180
+ 51 39186
= 39187 352
spec 18130 20424 18137
refl 39185
law 39190
subst 39188 39184 20426 39189 39191
spec 18130 39177 18137
subst 39183 39185 39155 39192 39193
+ 20424 3973
+ 413 39195
+ 20429 3973
+ 1100 39197
= 39198 18128
= 39197 1
+ 51 20423
+ 51 39201
+ 413 39202
+ 51 20428
+ 51 39204
+ 1100 39205
= 39206 1
+ 413 39201
+ 51 39208
+ 1100 39204
+ 51 39210
= 39211 352
spec 18130 20423 18137
refl 39209
law 39214
subst 39212 39208 39177 39213 39215
spec 18130 39201 18137
subst 39207 39209 39178 39216 39217
+ 20423 3973
+ 413 39219
+ 20428 3973
+ 1100 39221
= 39222 18128
= 39221 1
+ 51 18058
+ 51 39225
+ 413 39226
+ 51 18096
+ 51 39228
+ 1100 39229
= 39230 1
+ 413 39225
+ 51 39232
+ 1100 39228
+ 51 39234
= 39235 352
spec 18130 18058 18137
refl 39233
law 39238
subst 39236 39232 39201 39237 39239
spec 18130 39225 18137
subst 39231 39233 39202 39240 39241
+ 18058 3973
+ 413 39243
+ 18096 3973
+ 1100 39245
= 39246 18128
= 39245 1
+ 51 1100
+ 51 39249
+ 1100 39250
+ 51 1180
+ 51 39252
+ 1180 39253
= 39254 1
+ 1100 39249
+ 51 39256
+ 1180 39252
+ 51 39258
= 39259 352
spec 20467 1100 20468
refl 39257
law 39262
subst 39260 39256 39225 39261 39263
spec 20467 39249 20468
subst 39255 39257 39226 39264 39265
+ 1100 3973
+ 1100 39267
+ 1180 3973
+ 1180 39269
= 39270 18132
= 39269 1
+ 1100 51
+ 51 39273
+ 1180 51
+ 51 39275
= 39276 352
spec 20544 51 20545
refl 39274
law 39279
subst 39277 39273 39249 39278 39280
spec 20467 51 20468
subst 39272 39274 39250 39281 39282
refl 39268
law 39284
subst 39271 39267 39250 39283 39285
spec 20567 3973 20573
subst 39248 39268 39251 39286 39287
subst 39248 39251 39226 39266 39288
refl 39244
law 39290
subst 39247 39243 39226 39289 39291
+ 20428 1
+ 1100 20565
= 39293 39294
spec 18163 18058 18164
spec 39295 3973 39296
subst 39224 39244 39227 39292 39297
subst 39224 39227 39202 39242 39298
refl 39220
law 39300
subst 39223 39219 39202 39299 39301
+ 20429 1
+ 1100 39293
= 39303 39304
spec 18163 20423 18164
spec 39305 3973 39306
subst 39200 39220 39203 39302 39307
subst 39200 39203 39178 39218 39308
refl 39196
law 39310
subst 39199 39195 39178 39309 39311
+ 20430 1
+ 1100 39303
= 39313 39314
spec 18163 20424 18164
spec 39315 3973 39316
subst 39176 39196 39179 39312 39317
subst 39176 39179 39155 39194 39318
refl 39172
law 39320
subst 39175 39171 39155 39319 39321
+ 39102 1
+ 1100 39313
= 39323 39324
spec 18163 20425 18164
spec 39325 3973 39326
subst 39154 39172 39156 39322 39327
subst 39154 39156 39132 39170 39328
refl 39150
law 39330
subst 39153 39149 39132 39329 39331
+ 39103 1
+ 1100 39323
= 39333 39334
spec 18163 39092 18164
spec 39335 3973 39336
subst 39130 39150 39133 39332 39337
subst 39130 39133 39108 39148 39338
refl 39126
law 39340
subst 39129 39125 39108 39339 39341
+ 39104 1
+ 1100 39333
= 39343 39344
spec 18163 39093 18164
spec 39345 3973 39346
subst 39106 39126 39109 39342 39347
subst 39106 39109 39096 39124 39348
+ 39094 347
+ 39104 347
= 39351 39343
refl 39350
law 39353
subst 39352 347 3973 4053 39354
= 39098 6133
= 39097 1
* 3973 20479
* 3973 20484
= 39359 1
+ 20479 20479
+ 20484 20484
= 39362 1
+ 20478 20479
+ 413 39364
+ 20483 20484
+ 1100 39366
= 39367 18128
= 39366 1
+ 20477 20479
+ 413 39370
+ 20482 20484
+ 1100 39372
= 39373 18128
= 39372 1
+ 413 20488
+ 1100 20490
= 39377 18128
refl 39376
law 39379
subst 39378 20488 20425 20515 39380
+ 20482 1
= 39382 18820
spec 18163 1100 18164
spec 39383 20479 39384
subst 39375 39376 39092 39381 39385
refl 39371
law 39387
subst 39374 39370 39092 39386 39388
+ 20483 1
+ 1100 39382
= 39390 39391
spec 18163 20477 18164
spec 39392 20479 39393
subst 39369 39371 39093 39389 39394
refl 39365
law 39396
subst 39368 39364 39093 39395 39397
+ 20484 1
+ 1100 39390
= 39399 39400
spec 18163 20478 18164
spec 39401 20479 39402
subst 39363 39365 39094 39398 39403
* 51 20479
+ 39405 39405
* 51 20484
+ 39407 39407
= 39408 1
+ 20479 39405
+ 20484 39407
= 39411 39399
= 39407 1
* 51 20478
+ 19306 39414
* 51 20483
+ 19309 39416
= 39417 1
+ 413 39414
+ 1100 39416
= 39420 18128
= 39416 1
* 51 20477
+ 19306 39423
* 51 20482
+ 19309 39425
= 39426 1
+ 413 39423
+ 1100 39425
= 39429 18128
= 39425 1
+ 19306 19309
+ 19309 19374
= 39433 1
+ 413 19309
+ 1100 19374
= 39436 18128
refl 39435
law 39438
subst 39437 19309 1100 19380 39439
= 39433 19384
refl 39432
law 39442
subst 39441 19306 413 19435 39443
subst 39434 39435 20477 39440 39444
spec 19442 1100 19443
subst 39431 39432 20477 39445 39446
refl 39428
law 39448
subst 39430 39423 20477 39447 39449
+ 1 39425
= 39426 39451
refl 39424
law 39453
subst 39452 19306 413 19435 39454
subst 39427 39428 20478 39450 39455
spec 19442 20477 19443
subst 39422 39424 20478 39456 39457
refl 39419
law 39459
subst 39421 39414 20478 39458 39460
+ 1 39416
= 39417 39462
refl 39415
law 39464
subst 39463 19306 413 19435 39465
subst 39418 39419 20479 39461 39466
spec 19442 20478 19443
subst 39413 39415 20479 39467 39468
refl 39410
law 39470
subst 39412 39405 20479 39469 39471
+ 1 39407
= 39408 39473
refl 39406
law 39475
subst 39474 39405 20479 39469 39476
subst 39409 39410 39361 39472 39477
spec 4112 20479 4118
subst 39360 39406 39361 39478 39479
subst 39360 39361 39094 39404 39480
* 3973 7526
* 3973 7569
= 39483 4110
= 7569 1
= 7569 18132
refl 7526
law 39487
subst 39486 2739 18093 19832 39488
subst 39485 20527 20479 20556 39489
refl 39482
law 39491
subst 39484 7526 20479 39490 39492
* 1 7569
= 39097 39494
refl 38800
law 39496
subst 39495 347 3973 4053 39497
subst 39357 39482 39358 39493 39498
subst 39357 39358 39094 39481 39499
refl 38801
law 39501
subst 39356 38800 39094 39500 39502
subst 39100 39350 39101 39355 39503
subst 39100 39101 39096 39349 39504
subst 39099 38801 39096 39505 39502
+ 413 18093
+ 413 39507
+ 413 39508
+ 51 39509
+ 51 39510
+ 18058 39511
+ 1100 20859
+ 1100 39513
+ 51 39514
+ 51 39515
+ 18096 39516
= 39517 1
+ 413 20479
+ 413 39519
+ 413 39520
+ 51 39521
+ 51 39522
+ 1100 39523
+ 1100 20484
+ 1100 39525
+ 1100 39526
+ 51 39527
+ 51 39528
+ 1180 39529
= 39530 1
+ 1100 39522
+ 51 39532
+ 1180 39528
+ 51 39534
= 39535 352
= 39534 1
+ 1100 39521
+ 51 39538
+ 1180 39527
+ 51 39540
= 39541 352
= 39540 1
+ 1100 39520
+ 413 39544
+ 1180 39526
+ 1100 39546
= 39547 18128
= 39546 1
+ 1100 39519
+ 413 39550
+ 1180 39525
+ 1100 39552
= 39553 18128
= 39552 1
spec 18821 20479 18822
subst 39555 39376 39092 39381 39556
refl 39551
law 39558
subst 39554 39550 39092 39557 39559
spec 18821 39519 18822
subst 39549 39551 39093 39560 39561
refl 39545
law 39563
subst 39548 39544 39093 39562 39564
spec 18821 39520 18822
subst 39543 39545 39094 39565 39566
refl 39539
law 39568
subst 39542 39538 39094 39567 39569
spec 20467 39521 20468
subst 39537 39539 39095 39570 39571
refl 39533
law 39573
subst 39536 39532 39095 39572 39574
spec 20467 39522 20468
subst 39531 39533 39096 39575 39576
+ 1100 39511
+ 1100 39578
+ 1180 39516
+ 1180 39580
= 39581 18132
= 39580 1
+ 1100 39510
+ 51 39584
+ 1180 39515
+ 51 39586
= 39587 352
= 39586 1
+ 1100 39509
+ 51 39590
+ 1180 39514
+ 51 39592
= 39593 352
= 39592 1
+ 1100 39508
+ 413 39596
+ 1180 39513
+ 1100 39598
= 39599 18128
= 39598 1
+ 1100 39507
+ 413 39602
+ 1180 20859
+ 1100 39604
= 39605 18128
= 39604 1
+ 413 20527
+ 1100 20529
= 39609 18128
refl 39608
law 39611
subst 39610 20527 20479 20556 39612
spec 18821 18093 18822
subst 39607 39608 39519 39613 39614
refl 39603
law 39616
subst 39606 39602 39519 39615 39617
spec 18821 39507 18822
subst 39601 39603 39520 39618 39619
refl 39597
law 39621
subst 39600 39596 39520 39620 39622
spec 18821 39508 18822
subst 39595 39597 39521 39623 39624
refl 39591
law 39626
subst 39594 39590 39521 39625 39627
spec 20467 39509 20468
subst 39589 39591 39522 39628 39629
refl 39585
law 39631
subst 39588 39584 39522 39630 39632
spec 20467 39510 20468
subst 39583 39585 39523 39633 39634
refl 39579
law 39636
subst 39582 39578 39523 39635 39637
spec 20567 39511 20573
subst 39518 39579 39524 39638 39639
subst 39518 39524 39096 39577 39640
+ 18058 39087
+ 18096 39089
= 39643 20565
= 39089 1
* 3973 19839
* 3973 19841
= 39647 1
+ 19839 19839
+ 19841 19841
= 39650 1
+ 18093 19839
+ 51 39652
+ 18059 19841
+ 51 39654
= 39655 352
= 39654 1
+ 51 39508
+ 413 39658
spec 18130 39508 18137
+ 18092 19839
+ 413 39661
+ 18058 19841
+ 1100 39663
= 39664 18128
= 39663 1
+ 51 39507
+ 413 39667
spec 18130 39507 18137
+ 413 19839
+ 413 39670
+ 1100 19841
+ 1100 39672
= 39673 18128
spec 18130 18093 18137
refl 39671
law 39676
subst 39674 39670 39667 39675 39677
spec 18159 19839 18165
subst 39666 39671 39668 39678 39679
subst 39666 39668 39658 39669 39680
refl 39662
law 39682
subst 39665 39661 39658 39681 39683
spec 18174 19839 18175
subst 39657 39662 39659 39684 39685
subst 39657 39659 39510 39660 39686
refl 39653
law 39688
subst 39656 39652 39510 39687 39689
+ 19841 1
+ 51 18172
= 39691 39692
spec 3989 18093 3990
spec 39693 19839 39694
subst 39651 39653 39511 39690 39695
* 51 19839
+ 39697 39697
* 51 19841
+ 39699 39699
= 39700 1
+ 19839 39697
+ 19841 39699
= 39703 39691
= 39699 1
* 51 18093
+ 4075 39706
* 51 18059
+ 4075 39708
= 39709 1
+ 51 39706
+ 51 39708
= 39712 352
= 39708 1
* 51 18092
+ 19306 39715
* 51 18058
+ 19309 39717
= 39718 1
+ 413 39715
+ 1100 39717
= 39721 18128
= 39717 1
spec 19442 413 19443
subst 39723 19799 18092 19813 39724
refl 39720
law 39726
subst 39722 39715 18092 39725 39727
+ 1 39717
= 39718 39729
refl 39716
law 39731
subst 39730 19306 413 19435 39732
subst 39719 39720 18093 39728 39733
spec 19442 18092 19443
subst 39714 39716 18093 39734 39735
refl 39711
law 39737
subst 39713 39706 18093 39736 39738
+ 1 39708
= 39709 39740
refl 39707
law 39742
subst 39741 4075 51 4080 39743
subst 39710 39711 19839 39739 39744
spec 4092 18093 4098
subst 39705 39707 19839 39745 39746
refl 39702
law 39748
subst 39704 39697 19839 39747 39749
+ 1 39699
= 39700 39751
refl 39698
law 39753
subst 39752 39697 19839 39747 39754
subst 39701 39702 39649 39750 39755
spec 4112 19839 4118
subst 39648 39698 39649 39756 39757
subst 39648 39649 39511 39696 39758
* 3973 2740
* 3973 7560
= 39761 4110
refl 39760
law 39763
subst 39762 2740 19839 20833 39764
* 1 7560
= 39089 39766
refl 39087
law 39768
subst 39767 347 3973 4053 39769
subst 39645 39760 39646 39765 39770
subst 39645 39646 39511 39759 39771
refl 39642
law 39773
subst 39644 39087 39511 39772 39774
+ 1 39089
= 39090 39776
refl 39088
law 39778
subst 39777 38997 18058 39065 39779
subst 39091 39642 39512 39775 39780
subst 39091 39512 39096 39641 39781
subst 39091 39096 38801 39506 39782
* 347 1182
+ 39784 868
* 347 1178
+ 39786 363
= 39785 39787
imp 39788 89
all 39789
imp 39790 89
imp 39791 89
all 39792
imp 39793 89
+ 39786 868
= 39795 39787
imp 39796 89
all 39797
imp 39798 89
imp 39799 89
all 39800
imp 39801 89
+ 39077 1555
+ 39077 548
= 39803 39804
imp 39805 89
all 39806
imp 39807 89
imp 39808 89
all 39809
imp 39810 89
* 347 20845
+ 39812 1555
= 39813 2031
imp 39814 89
all 39815
imp 39816 89
imp 39817 89
all 39818
imp 39819 89
+ 39077 39812
+ 39821 1555
+ 39077 17
+ 39823 548
= 39822 39824
imp 39825 89
all 39826
imp 39827 89
imp 39828 89
all 39829
imp 39830 89
imp 39820 39831
imp 39811 39832
* 347 38853
+ 39834 1831
+ 39834 646
= 39835 39836
imp 39837 89
all 39838
imp 39839 89
imp 39840 89
all 39841
imp 39842 89
+ 39834 117
+ 39844 1831
+ 39834 17
+ 39846 646
= 39845 39847
imp 39848 89
all 39849
imp 39850 89
imp 39851 89
all 39852
imp 39853 89
imp 17751 39854
imp 39843 39855
all 39856
* 395 395
* 347 39858
+ 39859 3341
= 39860 4268
imp 39861 89
all 39862
imp 39863 89
imp 39864 89
all 39865
imp 39866 89
+ 39859 117
+ 39868 3341
= 39869 22090
imp 39870 89
all 39871
imp 39872 89
imp 39873 89
all 39874
imp 39875 89
imp 3784 39876
imp 39867 39877
all 39878
all 39879
spec 22115 38997 22116
spec 39880 38997 39881
spec 39857 39087 39882
spec 39833 38997 39883
spec 22127 38997 22128
mp 39802 39884 39885
+ 1182 868
+ 1178 363
= 39887 39888
imp 39889 89
all 39890
imp 39891 89
imp 39892 89
all 39893
imp 39894 89
+ 20845 1555
= 39896 2031
imp 39897 89
all 39898
imp 39899 89
imp 39900 89
all 39901
imp 39902 89
= 39813 38920
imp 39904 89
all 39905
imp 39906 89
imp 39907 89
all 39908
imp 39909 89
imp 39903 39910
imp 38919 39911
spec 38941 2740 38962
spec 39912 1100 39913
mp 38814 39914 38965
+ 6524 548
= 17895 39916
imp 39917 89
all 39918
imp 39919 89
imp 39920 89
all 39921
imp 39922 89
imp 22039 39923
spec 17912 1100 17913
spec 39924 2740 39925
mp 1190 39926 3375
mp 39895 39915 39927
mp 39794 39886 39928
subst 39086 39088 38801 39783 39929
subst 38772 38998 6488 39076 39930
mp 38743 38996 39931
intro 39932
intro 39933
gen 39934
gen 39935
gen 39936
gen 39937
gen 39938
mp 1234 38733 39939
intro 39940
= 787 35887
imp 39942 89
all 39943
imp 39944 89
imp 39945 89
all 39946
imp 39947 89
+ 230 363
= 36243 39949
imp 39950 89
all 39951
imp 39952 89
imp 39953 89
all 39954
imp 39955 89
spec 39954 1 3375
= 778 777
spec 39943 5 3375
+ 132 36830
= 1 39960
refl 777
law 39962
subst 39961 777 778 3375 39963
mp 39958 39959 39964
intro 39965
mp 39945 39957 39966
intro 39967
mp 39956 3375 39968
intro 39969
gen 39970
mp 781 3375 39971
intro 39972
dne 39973
mp 39948 3375 39974
intro 39975
gen 39976
mp 784 3375 39977
intro 39978
dne 39979
intro 39980
gen 39981
gen 39982
gen 39983
mp 1177 39941 39984
intro 39985
+ 966 868
= 39987 1150
imp 39988 89
all 39989
imp 39990 89
imp 39991 89
all 39992
imp 39993 89
+ 966 363
= 1149 39995
imp 39996 89
all 39997
imp 39998 89
imp 39999 89
all 40000
imp 40001 89
+ 7659 1555
+ 1201 548
= 40003 40004
imp 40005 89
all 40006
imp 40007 89
imp 40008 89
all 40009
imp 40010 89
+ 1201 1555
= 40012 2031
imp 40013 89
all 40014
imp 40015 89
imp 40016 89
all 40017
imp 40018 89
= 40003 2031
imp 40020 89
all 40021
imp 40022 89
imp 40023 89
all 40024
imp 40025 89
imp 40019 40026
imp 40011 40027
+ 3068 1831
= 40029 1855
imp 40030 89
all 40031
imp 40032 89
imp 40033 89
all 40034
imp 40035 89
= 40029 1863
imp 40037 89
all 40038
imp 40039 89
imp 40040 89
all 40041
imp 40042 89
imp 17751 40043
imp 40036 40044
all 40045
spec 17780 153 17781
spec 40046 69 40047
spec 40028 70 40048
+ 36417 1555
+ 36830 548
= 40050 40051
imp 40052 89
all 40053
imp 40054 89
imp 40055 89
all 40056
imp 40057 89
imp 36416 40058
+ 398 1831
= 40060 1855
imp 40061 89
all 40062
imp 40063 89
imp 40064 89
all 40065
imp 40066 89
+ 9413 1831
+ 930 646
= 40068 40069
imp 40070 89
all 40071
imp 40072 89
imp 40073 89
all 40074
imp 40075 89
imp 40067 40076
all 40077
+ 151 3341
+ 930 411
= 40079 40080
imp 40081 89
all 40082
imp 40083 89
imp 40084 89
all 40085
imp 40086 89
imp 17769 40087
all 40088
all 40089
spec 1130 132 3375
spec 40090 117 40091
spec 40078 17 40092
spec 40059 5 40093
mp 877 40094 3375
mp 40002 40049 40095
+ 1132 1555
+ 1134 548
= 40097 40098
imp 40099 89
all 40100
imp 40101 89
imp 40102 89
all 40103
imp 40104 89
imp 36268 40105
+ 29430 1831
+ 1134 646
= 40107 40108
imp 40109 89
all 40110
imp 40111 89
imp 40112 89
all 40113
imp 40114 89
imp 35633 40115
all 40116
+ 1132 3341
+ 1134 411
= 40118 40119
imp 40120 89
all 40121
imp 40122 89
imp 40123 89
all 40124
imp 40125 89
imp 17769 40126
all 40127
all 40128
spec 1146 132 3375
spec 40129 5 40130
spec 40117 1 40131
spec 40106 17 40132
mp 886 40133 3375
mp 39994 40096 40134
intro 40135
intro 40136
gen 40137
gen 40138
gen 40139
gen 40140
gen 40141
mp 1164 39986 40142
intro 40143
+ 28816 868
+ 7579 363
= 40145 40146
imp 40147 89
all 40148
imp 40149 89
imp 40150 89
all 40151
imp 40152 89
+ 7660 1555
+ 1202 548
= 40154 40155
imp 40156 89
all 40157
imp 40158 89
imp 40159 89
all 40160
imp 40161 89
* 353 930
+ 28816 40163
= 40164 40146
imp 40165 89
all 40166
imp 40167 89
spec 40160 69 3375
* 230 69
+ 1132 40170
* 230 70
+ 1134 40172
= 40171 40173
spec 40166 70 3375
= 40164 1
* 17 802
* 117 36418
= 40178 1
* 17 803
* 117 36243
= 40181 1
* 1 29430
+ 40183 1134
* 353 153
+ 7579 40185
= 1 40186
= 40186 1
+ 1134 40183
spec 28760 40183 28761
= 40186 18323
= 40185 1
* 230 30006
* 353 28683
= 40194 1
* 1 36830
* 5 6592
= 40197 59
spec 28539 17 28540
refl 40196
law 40200
subst 40198 36830 29430 40199 40201
* 15288 17
* 2132 1
* 5 363
= 40204 40205
spec 85 230 28555
spec 40206 17 40207
* 746 17
* 868 117
= 40210 2268
refl 40209
law 40212
subst 40211 746 15288 28541 40213
= 1 40210
* 1555 1
* 398 59
= 40216 40217
all 40218
spec 86 230 3375
spec 40219 1 40220
spec 28573 17 40221
subst 40215 40209 40193 40222 40213
subst 40195 40209 40203 40214 40223
subst 40195 40203 40196 40208 40224
subst 40195 40196 40183 40202 40225
= 40185 363
refl 40172
law 40228
subst 40227 70 30006 30125 40229
subst 40192 40193 40183 40226 40230
refl 40173
law 40232
subst 40191 40172 40183 40231 40233
subst 40188 40189 40184 40190 40234
subst 40187 40173 40184 40235 40233
* 17 28394
* 117 28398
= 40238 1
* 17 15288
+ 40240 1134
* 117 2132
+ 40242 7579
= 40243 28759
= 40242 1
* 30006 230
spec 30117 230 30118
* 70 230
* 153 353
= 40249 6043
refl 40248
law 40251
subst 40250 70 30006 30125 40252
= 1 40249
spec 30100 230 30130
subst 40254 40248 40240 40255 40252
subst 40245 40248 40246 40253 40256
subst 40245 40246 40183 40247 40257
refl 40241
law 40259
subst 40244 40240 40183 40258 40260
* 117 27951
+ 40242 493
= 40262 40263
spec 19652 15288 19653
spec 40264 117 40265
subst 40239 40241 40184 40261 40266
= 40181 493
refl 40180
law 40269
subst 40268 803 28394 36465 40270
subst 40182 40237 40184 40267 40271
subst 40182 40184 40173 40236 40272
= 40178 493
refl 40177
law 40275
subst 40274 802 803 3375 40276
subst 40179 40180 40173 40273 40277
* 5 29430
+ 40279 1132
= 1 40178
* 17 36497
+ 27926 230
* 117 40283
= 40284 1
* 17 27909
+ 40286 1132
* 117 27926
+ 40288 28816
+ 1 28816
= 40289 40290
= 40288 1
* 28705 230
spec 30139 230 30140
* 69 230
* 930 353
= 40296 6043
refl 40295
law 40298
subst 40297 69 28705 30268 40299
= 1 40296
spec 30410 230 30411
subst 40301 40295 40286 40302 40299
subst 40292 40295 40293 40300 40303
subst 40292 40293 40279 40294 40304
refl 40287
law 40306
subst 40291 40286 40279 40305 40307
* 117 27960
+ 40288 493
= 40309 40310
spec 19652 27909 19653
spec 40311 132 40312
subst 40285 40287 40280 40308 40313
subst 40274 802 36497 36533 40276
subst 40179 40282 40280 40314 40315
subst 40281 40177 40280 40316 40276
+ 1132 40279
= 31070 40290
spec 15 1132 3375
spec 40319 40279 40320
= 40164 31070
= 40163 1
* 230 28705
* 353 1134
= 40325 1
* 5 36830
* 17 6592
= 40328 70
refl 40327
law 40330
subst 40329 36830 29430 40199 40331
* 27909 17
* 27926 1
* 17 363
= 40334 40335
spec 30101 230 30102
spec 40336 17 40337
* 786 17
* 36417 117
= 40340 2268
refl 40339
law 40342
subst 40341 786 27909 36521 40343
= 1 40340
* 36417 1
* 353 70
= 40346 40347
spec 40219 5 40220
spec 40348 17 40349
subst 40345 40339 40324 40350 40343
subst 40326 40339 40333 40344 40351
subst 40326 40333 40327 40338 40352
subst 40326 40327 40279 40332 40353
= 40163 363
refl 40170
law 40356
subst 40355 69 28705 30268 40357
subst 40323 40324 40279 40354 40358
refl 40171
law 40360
subst 40322 40170 40279 40359 40361
subst 40176 40318 40280 40321 40362
subst 40176 40280 40177 40317 40363
subst 40176 40177 40173 40278 40364
mp 40174 40175 40365
intro 40366
mp 40168 40169 40367
intro 40368
mp 40162 3375 40369
intro 40370
gen 40371
mp 806 3375 40372
intro 40373
dne 40374
mp 40153 3375 40375
intro 40376
gen 40377
mp 809 3375 40378
intro 40379
dne 40380
intro 40381
gen 40382
gen 40383
gen 40384
gen 40385
mp 1147 40144 40386
intro 40387
+ 1148 40163
= 40389 39995
imp 40390 89
all 40391
imp 40392 89
spec 40009 69 3375
+ 151 40170
+ 930 40172
= 40395 40396
spec 40391 70 3375
= 40389 1
* 802 17
* 36418 117
= 40401 1
* 803 17
* 36243 117
= 40404 1
+ 966 40185
= 1 40406
= 40406 1
+ 1 40185
= 40406 40409
refl 40396
law 40411
subst 40410 930 1134 19614 40412
subst 40408 40173 40189 40234 40413
subst 40408 40189 40184 40190 40414
subst 40407 40396 40184 40415 40412
* 28394 17
* 28398 117
= 40418 1
+ 40203 930
* 2132 117
+ 40421 966
= 40422 1
+ 40183 930
* 117 353
* 5 40425
+ 40426 966
+ 40426 1
= 40427 40428
refl 40424
law 40430
subst 40429 930 1134 19614 40431
+ 1 966
= 40422 40433
= 40421 1
subst 40435 40196 40183 40202 40208
refl 40420
law 40437
subst 40434 40203 40183 40436 40438
subst 40423 40424 40184 40432 40439
* 28398 1
+ 40204 771
= 40441 40442
* 27993 1
* 27992 1
+ 40445 59
= 40444 40446
all 40447
spec 80 15288 3375
spec 40448 117 40449
spec 40443 17 40450
subst 40419 40420 40184 40440 40451
= 40404 2268
refl 40403
law 40454
subst 40453 803 28394 36465 40455
subst 40405 40417 40184 40452 40456
subst 40405 40184 40396 40416 40457
= 40401 2268
refl 40400
law 40460
subst 40459 802 803 3375 40461
subst 40402 40403 40396 40458 40462
= 1 40401
* 36497 17
* 40283 117
= 40466 1
+ 40333 151
* 27926 117
+ 40469 1148
= 40470 1
+ 40279 151
* 17 40425
+ 40473 1148
+ 40473 1
= 40474 40475
spec 28561 17 28562
refl 40472
law 40478
subst 40476 151 1132 40477 40479
+ 1 1148
= 40470 40481
= 40469 1
subst 40483 40327 40279 40332 40338
refl 40468
law 40485
subst 40482 40333 40279 40484 40486
subst 40471 40472 40280 40480 40487
* 40283 1
+ 40334 746
= 40489 40490
* 28486 1
* 28417 1
+ 40493 59
= 40492 40494
all 40495
spec 80 27909 3375
spec 40496 132 40497
spec 40491 17 40498
subst 40467 40468 40280 40488 40499
subst 40459 802 36497 36533 40461
subst 40402 40465 40280 40500 40501
subst 40464 40400 40280 40502 40461
+ 1 40163
= 40389 40504
refl 40395
law 40506
subst 40505 151 1132 40477 40507
subst 40399 40171 40318 40362 40508
subst 40399 40318 40280 40321 40509
subst 40399 40280 40400 40503 40510
subst 40399 40400 40396 40463 40511
mp 40397 40398 40512
intro 40513
mp 40393 40394 40514
intro 40515
mp 40011 3375 40516
intro 40517
gen 40518
mp 806 3375 40519
intro 40520
dne 40521
mp 40002 3375 40522
intro 40523
gen 40524
mp 809 3375 40525
intro 40526
dne 40527
intro 40528
gen 40529
gen 40530
gen 40531
gen 40532
mp 1131 40388 40533
intro 40534
+ 1098 786
+ 1100 746
= 40536 40537
imp 40538 89
all 40539
imp 40540 89
imp 40541 89
all 40542
imp 40543 89
= 363 230
imp 40545 89
all 40546
imp 40547 89
+ 117 347
+ 40549 868
= 40550 879
imp 40551 89
all 40552
imp 40553 89
imp 40554 89
all 40555
imp 40556 89
+ 40549 1555
= 40558 2031
imp 40559 89
all 40560
imp 40561 89
imp 40562 89
all 40563
imp 40564 89
imp 40557 40565
imp 40548 40566
imp 32786 17751
imp 3758 40568
all 40569
= 646 117
imp 40571 89
all 40572
imp 40573 89
imp 785 3784
imp 40574 40575
all 40576
all 40577
spec 800 132 3375
spec 40578 117 40579
spec 40570 6133 40580
spec 40567 397 40581
mp 1060 40582 3375
+ 1100 230
+ 40584 786
= 40585 40537
imp 40586 89
all 40587
imp 40588 89
imp 40589 89
all 40590
imp 40591 89
+ 40584 746
= 40536 40593
imp 40594 89
all 40595
imp 40596 89
imp 40597 89
all 40598
imp 40599 89
+ 1180 353
+ 40601 363
= 40550 40602
imp 40603 89
all 40604
imp 40605 89
imp 40606 89
all 40607
imp 40608 89
+ 40601 868
= 40610 879
imp 40611 89
all 40612
imp 40613 89
imp 40614 89
all 40615
imp 40616 89
imp 40617 40557
imp 40609 40618
+ 132 347
+ 40620 1555
= 40621 2022
imp 40622 89
all 40623
imp 40624 89
imp 40625 89
all 40626
imp 40627 89
= 40621 2031
imp 40629 89
all 40630
imp 40631 89
imp 40632 89
all 40633
imp 40634 89
imp 32786 40635
imp 40628 40636
all 40637
+ 397 117
= 3628 1855
imp 40640 89
all 40641
imp 40642 89
imp 40643 89
all 40644
imp 40645 89
imp 17751 35748
imp 40646 40647
all 40648
all 40649
spec 822 117 3375
spec 40650 6133 40651
spec 40638 40639 40652
spec 40619 397 40653
+ 1078 347
+ 1086 347
= 40656 1
+ 397 1066
+ 347 117
+ 413 40659
= 40660 1
refl 40639
law 40662
= 40660 31470
= 1061 230
imp 40665 89
all 40666
imp 40667 89
imp 40668 1062
= 19717 347
imp 40670 89
all 40671
imp 40672 89
imp 40673 196
imp 40674 89
imp 40669 40675
imp 40676 89
imp 40677 40669
imp 27160 26291
imp 27596 196
imp 40680 89
imp 40679 40681
imp 40682 89
imp 40683 40679
all 40684
spec 835 117 3375
spec 40685 347 40686
spec 40678 17 40687
mp 1076 40688 3375
mp 1065 40689 3375
refl 40658
law 40691
subst 40664 1066 117 40690 40692
subst 40661 40639 40639 40663 40693
+ 51 1078
+ 51 40695
= 1 40660
+ 51 22169
+ 397 40698
+ 51 22189
+ 413 40700
= 40701 1
+ 397 22169
+ 51 40703
+ 413 22189
+ 51 40705
= 40706 352
+ 413 352
+ 51 31470
= 40708 40709
+ 1100 8
+ 5 18128
= 40711 40712
all 40713
spec 34 397 3375
spec 40714 51 40715
spec 40710 17 40716
refl 40704
law 40718
subst 40707 40703 40695 40717 40719
spec 40710 22169 40716
subst 40702 40704 40696 40720 40721
= 40659 1
+ 3973 17
spec 3984 17 3991
= 40659 26562
refl 1066
law 40727
subst 40726 347 3973 4053 40728
subst 40723 40724 40698 40725 40729
subst 40664 1066 40698 40730 40692
subst 40661 40699 40696 40722 40731
subst 40697 40658 40696 40732 40692
+ 1078 3973
+ 1086 3973
= 40735 1
+ 17 3973
+ 397 40737
+ 117 3973
+ 413 40739
= 40740 31470
= 40739 1
+ 51 30608
+ 51 29045
= 40744 352
refl 40743
law 40746
subst 40745 30608 22169 31014 40747
+ 117 352
+ 51 118
= 40749 40750
spec 28750 51 28751
spec 40751 51 40752
subst 40742 40743 40698 40748 40753
refl 40738
law 40755
subst 40741 40737 40698 40754 40756
+ 1086 1
+ 413 118
= 40758 40759
+ 1100 5
+ 40761 1
= 40762 40711
all 40763
spec 23 397 3375
spec 40764 17 40765
spec 40760 3973 40766
subst 40736 40738 40699 40757 40767
subst 40736 40699 40696 40722 40768
= 40656 40758
refl 40655
law 40771
subst 40770 347 3973 4053 40772
subst 40657 40734 40696 40769 40773
subst 40657 40696 40658 40733 40774
subst 40657 40658 40639 40694 40775
+ 1180 230
+ 40777 347
+ 40778 363
= 32770 40779
imp 40780 89
all 40781
imp 40782 89
imp 40783 89
all 40784
imp 40785 89
refl 6133
law 40787
+ 347 786
+ 347 746
= 40789 40790
imp 40791 89
all 40792
imp 40793 89
imp 40794 89
all 40795
imp 40796 89
+ 1100 132
+ 40798 746
= 16866 40799
imp 40800 89
all 40801
imp 40802 89
imp 40803 89
all 40804
imp 40805 89
+ 40777 363
= 878 40807
imp 40808 89
all 40809
imp 40810 89
imp 40811 89
all 40812
imp 40813 89
= 38806 879
imp 40815 89
all 40816
imp 40817 89
imp 40818 89
all 40819
imp 40820 89
+ 40777 17
+ 40822 363
= 40550 40823
imp 40824 89
all 40825
imp 40826 89
imp 40827 89
all 40828
imp 40829 89
imp 40821 40830
imp 40814 40831
+ 1178 353
+ 40833 548
= 3746 40834
imp 40835 89
all 40836
imp 40837 89
imp 40838 89
all 40839
imp 40840 89
+ 19703 1555
+ 40833 17
+ 40843 548
= 40842 40844
imp 40845 89
all 40846
imp 40847 89
imp 40848 89
all 40849
imp 40850 89
imp 32786 40851
imp 40841 40852
all 40853
= 3763 1844
imp 40855 89
all 40856
imp 40857 89
imp 40858 89
all 40859
imp 40860 89
+ 887 1831
+ 138 646
= 40862 40863
imp 40864 89
all 40865
imp 40866 89
imp 40867 89
all 40868
imp 40869 89
imp 17751 40870
imp 40861 40871
all 40872
all 40873
= 3661 4268
imp 40875 89
all 40876
imp 40877 89
imp 40878 89
all 40879
imp 40880 89
+ 887 3341
= 40882 22090
imp 40883 89
all 40884
imp 40885 89
imp 40886 89
all 40887
imp 40888 89
imp 3784 40889
imp 40881 40890
all 40891
all 40892
all 40893
spec 902 117 3375
spec 40894 1 40895
spec 40874 1078 40896
spec 40854 347 40897
spec 40832 347 40898
= 1 1086
imp 733 40900
= 32612 40798
imp 40902 89
all 40903
imp 40904 89
imp 40905 89
imp 975 40906
imp 40907 89
imp 741 40908
imp 40909 89
imp 40901 40910
imp 40911 89
= 32770 40807
imp 40913 89
all 40914
imp 40915 89
imp 40916 89
all 40917
imp 40918 89
imp 40912 40919
= 1 40798
imp 924 40921
= 1022 40777
imp 40923 89
all 40924
imp 40925 89
imp 40926 89
imp 224 40927
imp 40928 89
imp 952 40929
imp 40930 89
imp 40922 40931
imp 40932 89
+ 40833 493
= 1034 40934
imp 40935 89
all 40936
imp 40937 89
imp 40938 89
all 40939
imp 40940 89
imp 40933 40941
all 40942
spec 1045 1078 3375
spec 40943 117 40944
spec 40920 1 40945
mp 1097 40946 3375
mp 40806 40899 40947
= 32770 879
imp 40949 89
all 40950
imp 40951 89
imp 40952 89
all 40953
imp 40954 89
spec 1055 117 3375
spec 40955 347 40956
mp 40797 40948 40957
subst 40786 6133 6133 40788 40958
subst 40557 40655 40639 40776 40959
mp 40600 40654 40960
+ 413 132
+ 40962 16887
+ 413 771
= 40963 40964
imp 40965 89
all 40966
imp 40967 89
spec 40590 0 3375
+ 40639 2782
+ 397 2770
= 40970 40971
spec 40966 51 3375
= 40963 1
+ 413 9061
= 1 40975
= 40975 31470
refl 40971
law 40978
subst 40977 2770 117 9067 40979
subst 40976 40971 40639 40980 40979
+ 40639 0
add0 40639
law 40983
+ 40962 1
= 40963 40985
mul0 117
law 40987
refl 40970
law 40989
subst 40986 2782 0 40988 40990
subst 40974 40982 40639 40984 40991
subst 40974 40639 40971 40981 40992
mp 40972 40973 40993
intro 40994
mp 40968 40969 40995
intro 40996
mp 40592 40961 40997
mp 40544 40583 40998
intro 40999
intro 41000
intro 41001
intro 41002
gen 41003
gen 41004
gen 41005
gen 41006
gen 41007
mp 1117 40535 41008
intro 41009
+ 5 70
= 36363 41011
imp 41012 89
all 41013
imp 41014 89
spec 1052 0 3375
+ 1 16829
= 41017 41017
spec 41013 0 3375
refl 41017
law 41020
mp 41018 41019 41021
intro 41022
mp 41015 41016 41023
intro 41024
gen 41025
gen 41026
mp 1056 41010 41027
intro 41028
imp 482 196
= 37016 132
imp 41031 89
imp 929 41032
imp 41033 89
imp 41034 89
all 41035
imp 41036 89
imp 488 41037
imp 41038 89
imp 41030 41039
imp 41040 89
imp 41041 89
all 41042
= 910 230
imp 41044 89
imp 492 41045
imp 41046 89
imp 41047 89
all 41048
imp 41049 89
imp 952 41050
imp 41051 89
imp 948 41052
imp 41053 89
imp 41054 89
all 41055
imp 41056 89
spec 960 17 3375
spec 41057 5 41058
+ 230 771
= 777 41060
imp 41061 89
all 41062
imp 41063 89
imp 41064 89
all 41065
imp 41066 89
spec 41065 1 3375
+ 117 2771
= 41011 41069
spec 1037 0 3375
= 1034 1
+ 153 17
= 41073 1
+ 132 2782
= 1 41075
= 41075 1
= 41075 133
refl 41069
law 41079
subst 41078 2771 0 36388 41080
subst 41077 29049 117 29053 41081
subst 41076 41069 117 41082 41080
= 5 117
imp 482 41084
+ 493 17
= 41086 132
imp 41087 89
all 41088
imp 41089 89
imp 41090 89
imp 1803 41091
imp 41092 89
imp 488 41093
imp 41094 89
imp 41085 41095
imp 41096 89
imp 1077 924
= 152 230
imp 41099 89
imp 975 41100
imp 41101 89
imp 41102 89
all 41103
imp 41104 89
imp 1084 41105
imp 41106 89
imp 41098 41107
imp 41108 89
imp 32913 41031
imp 41109 41110
imp 733 924
= 36831 353
imp 41113 89
imp 2017 41114
imp 41115 89
imp 41116 89
all 41117
imp 41118 89
imp 741 41119
imp 41120 89
imp 41112 41121
imp 41122 89
imp 32930 977
imp 41123 41124
all 41125
= 931 398
imp 41127 89
imp 929 41128
imp 41129 89
imp 41130 89
all 41131
imp 41132 89
imp 488 41133
imp 41134 89
imp 925 41135
imp 41136 89
imp 32948 32933
imp 41137 41138
all 41139
all 41140
spec 1018 117 3375
spec 41141 17 41142
spec 41126 1 41143
spec 41111 5 41144
mp 41041 41145 3375
mp 41097 41146 3375
subst 41074 117 41069 41083 41147
+ 30006 5
= 1 41073
= 41073 42
refl 1022
law 41152
subst 41151 70 30006 30125 41153
subst 41150 1022 41149 41154 41153
+ 5 30006
spec 27425 30006 27426
= 1034 25
refl 41011
law 41159
subst 41158 70 30006 30125 41160
subst 41072 41156 41149 41157 41161
subst 41072 41149 1022 41155 41162
subst 41072 1022 41069 41148 41163
mp 41070 41071 41164
intro 41165
mp 1039 41068 41166
intro 41167
mp 41067 3375 41168
intro 41169
gen 41170
mp 41043 41059 41171
intro 41172
dne 41173
intro 41174
gen 41175
gen 41176
gen 41177
mp 1046 41029 41178
intro 41179
imp 1077 482
+ 966 1
= 41182 230
imp 41183 89
imp 975 41184
imp 41185 89
imp 41186 89
all 41187
imp 41188 89
imp 1084 41189
imp 41190 89
imp 41181 41191
imp 41192 89
imp 32913 935
imp 41193 41194
imp 1084 41195
imp 32930 980
imp 41123 41197
imp 741 41198
all 41199
imp 32948 32936
imp 41137 41201
imp 488 41202
all 41203
all 41204
spec 1012 117 3375
spec 41205 17 41206
spec 41200 5 41207
spec 41196 1 41208
imp 33012 89
= 2 117
imp 41211 89
all 41212
imp 41213 89
spec 32888 17 32889
spec 102 17 3375
mp 41214 41215 41216
subst 196 0 17 3375 32893
mp 482 3375 41218
intro 41219
mp 41210 41217 41220
mp 488 41209 41221
mp 942 41222 3375
mp 1006 41223 3375
mp 913 41224 33041
intro 41225
dne 41226
mp 911 3375 41227
intro 41228
= 2451 1
mp 995 3375 3375
intro 41231
intro 41232
mp 1005 3375 41233
intro 41234
dne 41235
mp 482 41236 3375
= 2451 13
= 930 1
* 0 5
spec 49 5 3375
= 930 30006
refl 69
law 41243
subst 41242 17 0 3375 41244
subst 41239 41240 0 41241 41245
refl 910
law 41247
subst 41238 69 0 41246 41248
subst 41230 2 1 16900 41249
subst 41230 1 117 41237 41250
mp 911 3375 41251
intro 41252
mp 9440 41229 41253
intro 41254
dne 41255
intro 41256
intro 41257
gen 41258
gen 41259
gen 41260
gen 41261
mp 1019 41180 41262
intro 41263
mp 939 3375 3375
intro 41265
intro 41266
mp 941 3375 41267
intro 41268
dne 41269
mp 488 41270 3375
= 2451 132
imp 41272 89
imp 26729 41273
imp 41274 89
+ 771 17
= 41276 230
imp 41277 89
all 41278
imp 41279 89
imp 41280 89
imp 26729 41281
imp 41282 89
imp 965 41278
imp 41284 89
+ 1201 1
= 41286 353
imp 41287 89
imp 2017 41288
imp 41289 89
= 5 17
imp 41291 89
imp 25475 41292
+ 966 5
= 41294 230
imp 41295 89
imp 745 41296
imp 41297 89
+ 1201 17
= 41299 353
imp 41300 89
imp 362 41301
imp 41302 89
= 36797 353
imp 41304 89
imp 2017 41305
imp 41306 89
= 132 5
imp 41308 983
imp 41309 89
imp 41307 41310
imp 41303 41311
+ 8357 117
= 41313 398
imp 41314 89
imp 1813 41315
imp 41316 89
+ 868 1
= 41318 398
imp 41319 89
imp 1824 41320
imp 41321 89
imp 9573 35295
imp 41323 89
imp 41322 41324
imp 41317 41325
all 41326
+ 9426 17
= 41328 395
imp 41329 89
imp 645 41330
imp 41331 89
+ 1555 1
= 41333 395
imp 41334 89
imp 3938 41335
imp 41336 89
imp 41337 35400
imp 41332 41338
all 41339
all 41340
* 395 117
+ 41342 17
= 41343 402
imp 41344 89
imp 3501 41345
imp 41346 89
+ 1831 1
= 41348 402
imp 41349 89
imp 410 41350
imp 41351 89
imp 41352 985
imp 41347 41353
all 41354
all 41355
all 41356
= 967 570
imp 41358 89
imp 965 41359
imp 41360 89
= 976 570
imp 41362 89
imp 975 41363
imp 41364 89
imp 41365 985
imp 41361 41366
all 41367
all 41368
all 41369
all 41370
spec 992 230 3375
spec 41371 132 41372
spec 41357 117 41373
spec 41341 5 41374
spec 41327 1 41375
spec 41312 17 41376
mp 41298 41377 3375
mp 41285 41378 3375
mp 41291 3375 3375
intro 41380
intro 41381
mp 41293 41379 41382
intro 41383
dne 41384
subst 41290 5 17 41385 3375
intro 41386
mp 965 3375 3375
mp 41277 41388 3375
intro 41389
mp 41285 41387 41390
mp 971 3375 41391
intro 41392
gen 41393
mp 41279 3375 41394
intro 41395
dne 41396
intro 41397
mp 41280 3375 3375
intro 41399
intro 41400
mp 41282 3375 41401
intro 41402
dne 41403
mp 41280 41398 41404
intro 41405
mp 26729 3375 3375
intro 41407
intro 41408
mp 41282 3375 41409
intro 41410
dne 41411
mp 26729 41406 41412
intro 41413
= 5 132
imp 1077 41415
imp 1084 41283
imp 41417 89
imp 41416 41418
mp 41417 3375 3375
intro 41420
intro 41421
mp 41419 3375 41422
intro 41423
dne 41424
mp 1084 41425 3375
mp 41283 41414 41426
intro 41427
mp 932 3375 3375
intro 41429
intro 41430
mp 934 3375 41431
intro 41432
dne 41433
mp 932 41428 41434
intro 41435
mp 929 3375 3375
intro 41437
intro 41438
mp 934 3375 41439
intro 41440
dne 41441
mp 929 41436 41442
intro 41443
mp 935 41444 3375
mp 41275 3375 41445
intro 41446
gen 41447
mp 937 41271 41448
intro 41449
dne 41450
intro 41451
intro 41452
intro 41453
gen 41454
gen 41455
gen 41456
gen 41457
mp 1013 41264 41458
intro 41459
= 230 198
imp 41461 89
all 41462
spec 908 132 3375
imp 26806 907
imp 27624 41465
spec 5889 173 5890
spec 41466 132 41467
spec 33018 17 33019
mp 41214 41469 41216
mp 27620 41468 41470
intro 41388
intro 41472
mp 970 3375 41473
intro 41474
dne 41475
mp 965 41471 41476
mp 741 41464 41477
= 229 6
imp 41479 89
all 41480
imp 41481 89
* 198 132
+ 41483 117
= 41484 353
imp 41485 89
imp 41482 41486
imp 41487 89
* 198 17
+ 41489 5
= 41490 353
imp 41491 89
imp 178 41492
imp 41493 89
imp 26446 9754
imp 25107 41495
spec 219 132 3375
spec 41496 17 41497
+ 29636 17
= 41499 398
+ 58 132
= 41501 398
imp 41502 2384
imp 41500 41503
imp 32448 41504
= 229 251
imp 41506 89
all 41507
imp 41508 89
+ 30863 117
= 41510 395
+ 31383 230
= 41512 395
imp 41513 209
imp 41511 41514
imp 41509 41515
all 41516
= 1262 228
imp 41518 89
all 41519
imp 41520 89
+ 30716 132
= 41522 402
= 257 402
imp 41524 209
imp 41523 41525
imp 41521 41526
all 41527
all 41528
= 237 570
= 240 570
imp 41531 209
imp 41530 41532
imp 235 41533
all 41534
all 41535
all 41536
= 237 667
= 240 667
imp 41539 209
imp 41538 41540
imp 235 41541
all 41542
all 41543
all 41544
all 41545
spec 249 353 3375
spec 41546 1 41547
spec 41537 5 41548
spec 41529 117 41549
spec 41517 17 41550
spec 41505 132 41551
mp 178 41552 3375
mp 41491 41553 3375
mp 41485 41554 3375
mp 37119 41498 41555
= 1262 173
imp 41557 89
all 41558
imp 41559 89
+ 27444 132
= 41561 398
+ 58 17
= 41563 398
imp 41564 26446
imp 41562 41565
imp 41560 41566
= 1382 251
imp 41568 89
all 41569
imp 41570 89
+ 30863 230
= 41572 395
+ 31383 117
= 41574 395
imp 41575 209
imp 41573 41576
imp 41571 41577
all 41578
= 1899 228
imp 41580 89
all 41581
imp 41582 89
+ 30716 353
= 41584 402
imp 41585 41525
imp 41583 41586
all 41587
all 41588
spec 41537 117 41548
spec 41589 5 41590
spec 41579 132 41591
spec 41567 17 41592
mp 41482 41593 3375
mp 41485 41594 3375
mp 41491 41595 3375
mp 27559 41556 41596
mp 34689 3375 41597
+ 41483 5
= 41484 41599
= 19706 42
imp 41601 34689
= 28236 13
imp 41603 9573
all 41604
spec 46 117 3375
spec 41605 5 41606
spec 41602 41483 41607
= 41561 1
= 41499 41563
subst 25254 132 17 41597 25256
refl 41490
law 41612
subst 41610 17 132 41611 41613
= 1 41499
subst 41615 41490 353 3375 41613
subst 34959 41490 41599 41614 41616
subst 41609 353 41599 41617 3375
mp 41600 41608 41618
mp 981 41598 41619
intro 41620
intro 41621
mp 41491 3375 3375
intro 41623
intro 41624
mp 41493 3375 41625
intro 41626
dne 41627
mp 41491 41622 41628
intro 41629
mp 178 3375 3375
intro 41631
intro 41632
mp 41493 3375 41633
intro 41634
dne 41635
mp 178 41630 41636
intro 41637
+ 2268 17
= 41639 398
imp 41640 89
imp 26796 41641
imp 41642 89
subst 41643 230 198 3375 3375
mp 41494 41638 41644
intro 41645
mp 41485 3375 3375
intro 41647
intro 41648
mp 41487 3375 41649
intro 41650
dne 41651
mp 41485 41646 41652
intro 41653
mp 41482 3375 3375
intro 41655
intro 41656
mp 41487 3375 41657
intro 41658
dne 41659
mp 41482 41654 41660
intro 41661
= 1262 5
imp 41663 89
all 41664
imp 41665 89
+ 15288 132
= 41667 398
imp 41668 89
imp 41666 41669
imp 41670 89
subst 41671 230 198 3375 3375
mp 41488 41662 41672
mp 34692 3375 41673
intro 41674
gen 41675
mp 41463 41478 41676
intro 41677
dne 41678
intro 41679
intro 41680
gen 41681
gen 41682
gen 41683
gen 41684
gen 41685
gen 41686
mp 993 41460 41687
intro 41688
imp 41043 89
imp 1077 196
imp 980 89
all 41692
imp 41693 89
imp 1084 41694
imp 41695 89
imp 41691 41696
imp 41697 89
imp 41698 89
all 41699
imp 41700 89
spec 41699 5 3375
imp 935 41193
imp 980 41123
all 41704
imp 32936 41137
all 41706
all 41707
spec 946 117 3375
spec 41708 17 41709
spec 41705 5 41710
spec 41703 1 41711
mp 914 41712 3375
mp 942 41702 41713
intro 41714
mp 41701 3375 41715
intro 41716
gen 41717
mp 916 3375 41718
intro 41719
dne 41720
mp 41690 3375 41721
intro 41722
gen 41723
mp 919 32898 41724
intro 41725
dne 41726
mp 959 3375 41727
intro 41728
= 0 0
imp 196 41730
+ 16829 1
= 41732 17
imp 41733 89
imp 224 41734
imp 41735 89
imp 41736 89
all 41737
imp 41738 89
imp 907 41739
imp 41740 89
imp 41731 41741
imp 41742 89
spec 957 0 3375
intro 32893
mp 41731 3375 41745
mp 41740 41746 32998
intro 41747
mp 41743 41744 41748
intro 41749
mp 959 3375 41750
intro 41751
mp 197 41729 41752
intro 41753
dne 41754
gen 41755
gen 41756
mp 961 41689 41757
intro 41758
mp 925 3375 33035
spec 936 1 3375
mp 914 41761 3375
intro 41762
intro 41763
mp 939 41760 41764
intro 41765
intro 41766
gen 41767
gen 41768
gen 41769
gen 41770
mp 947 41759 41771
intro 41772
imp 41037 89
all 41774
imp 41775 89
imp 41050 89
all 41777
imp 41778 89
= 7 173
imp 41780 89
all 41781
imp 41782 89
+ 31383 5
= 41784 132
imp 41785 89
all 41786
imp 41787 89
imp 41788 89
imp 41783 41789
imp 41790 89
imp 41791 89
all 41792
spec 525 1 3375
spec 524 17 41794
+ 30716 1
= 41796 230
imp 41797 89
imp 29680 41798
imp 41799 89
imp 41800 89
all 41801
imp 41802 89
imp 41803 89
all 41804
imp 41805 89
+ 236 1
= 41807 353
imp 41808 89
imp 29767 41809
imp 41810 89
imp 41811 89
all 41812
imp 41813 89
imp 41814 89
all 41815
imp 41816 89
spec 41815 1 3375
imp 255 41786
imp 41819 89
spec 41801 5 3375
mp 255 3375 3375
mp 41785 41822 3375
intro 41823
mp 41820 41821 41824
intro 41825
mp 41803 41818 41826
intro 41827
mp 41817 3375 41828
intro 41829
gen 41830
mp 41787 3375 41831
intro 41832
dne 41833
intro 41834
mp 41788 3375 3375
intro 41836
intro 41837
mp 41790 3375 41838
intro 41839
dne 41840
mp 41788 41835 41841
intro 41842
mp 41783 3375 3375
intro 41844
intro 41845
mp 41790 3375 41846
intro 41847
dne 41848
mp 41783 41843 41849
intro 41850
mp 41791 41851 3375
mp 41806 3375 41852
intro 41853
gen 41854
mp 41793 41795 41855
intro 41856
dne 41857
subst 41779 198 5 31399 41858
mp 41776 3375 41859
intro 41860
gen 41861
mp 201 31382 41862
intro 41863
dne 41864
intro 41865
gen 41866
gen 41867
mp 923 41773 41868
intro 41869
spec 203 1 3375
mp 197 41871 32996
intro 41872
gen 41873
mp 909 41870 41874
intro 41875
+ 19703 868
= 41877 889
imp 41878 89
all 41879
imp 41880 89
imp 41881 89
all 41882
imp 41883 89
+ 19703 363
= 888 41885
imp 41886 89
all 41887
imp 41888 89
imp 41889 89
all 41890
imp 41891 89
+ 353 132
+ 41893 1555
+ 36730 548
= 41894 41895
imp 41896 89
all 41897
imp 41898 89
imp 41899 89
all 41900
imp 41901 89
+ 36730 1555
= 41903 2031
imp 41904 89
all 41905
imp 41906 89
imp 41907 89
all 41908
imp 41909 89
= 41894 2031
imp 41911 89
all 41912
imp 41913 89
imp 41914 89
all 41915
imp 41916 89
imp 41910 41917
imp 41902 41918
+ 398 230
+ 41920 1831
= 41921 1855
imp 41922 89
all 41923
imp 41924 89
imp 41925 89
all 41926
imp 41927 89
= 41921 1863
imp 41929 89
all 41930
imp 41931 89
imp 41932 89
all 41933
imp 41934 89
imp 17751 41935
imp 41928 41936
all 41937
spec 17780 140 17781
spec 41938 18 41939
spec 41919 25 41940
+ 16716 1555
+ 26226 548
= 41942 41943
imp 41944 89
all 41945
imp 41946 89
imp 41947 89
all 41948
imp 41949 89
imp 36416 41950
+ 16737 1831
+ 838 646
= 41952 41953
imp 41954 89
all 41955
imp 41956 89
imp 41957 89
all 41958
imp 41959 89
imp 40067 41960
all 41961
+ 138 3341
+ 838 411
= 41963 41964
imp 41965 89
all 41966
imp 41967 89
imp 41968 89
all 41969
imp 41970 89
imp 17769 41971
all 41972
all 41973
spec 850 132 3375
spec 41974 117 41975
spec 41962 17 41976
spec 41951 5 41977
mp 877 41978 3375
mp 41892 41941 41979
+ 26559 1831
= 41981 18016
imp 41982 89
all 41983
imp 41984 89
imp 41985 89
all 41986
imp 41987 89
imp 35633 41988
all 41989
imp 17769 18034
all 41991
all 41992
spec 866 132 3375
spec 41993 5 41994
spec 41990 1 41995
spec 36327 17 41996
mp 886 41997 3375
mp 41884 41980 41998
intro 41999
intro 42000
gen 42001
gen 42002
gen 42003
gen 42004
gen 42005
mp 903 41876 42006
intro 42007
+ 36444 868
+ 19509 363
= 42009 42010
imp 42011 89
all 42012
imp 42013 89
imp 42014 89
all 42015
imp 42016 89
+ 132 353
+ 42018 1555
+ 36005 548
= 42019 42020
imp 42021 89
all 42022
imp 42023 89
imp 42024 89
all 42025
imp 42026 89
= 36445 42010
imp 42028 89
all 42029
imp 42030 89
spec 42025 5 3375
spec 42029 1 3375
= 1 36447
subst 42034 855 36449 36489 36487
subst 36452 36449 855 42035 36469
subst 36527 802 803 3375 36535
subst 36443 36426 855 42036 42037
= 1 36442
subst 42039 36425 36492 36537 36535
subst 36446 36492 36425 42040 36525
subst 36446 36425 855 42038 42041
mp 856 42033 42042
intro 42043
mp 42031 42032 42044
intro 42045
mp 42027 3375 42046
intro 42047
gen 42048
mp 806 3375 42049
intro 42050
dne 42051
mp 42017 3375 42052
intro 42053
gen 42054
mp 809 3375 42055
intro 42056
dne 42057
intro 42058
gen 42059
gen 42060
gen 42061
gen 42062
mp 867 42008 42063
intro 42064
+ 887 36417
= 42066 41885
imp 42067 89
all 42068
imp 42069 89
spec 41900 5 3375
spec 42068 1 3375
= 42066 1
+ 802 17
+ 36418 117
= 42075 1
+ 803 17
+ 36243 117
= 42078 1
= 1 41877
= 41877 1
= 41877 28545
refl 839
law 42083
subst 42082 838 854 19709 42084
subst 42081 855 36471 36488 42085
subst 42081 36471 36449 36484 42086
subst 42080 839 36449 42087 42084
+ 28394 17
+ 28398 117
= 42090 1
+ 15288 838
+ 2132 19703
= 42093 27951
refl 42092
law 42095
subst 42094 838 854 19709 42096
+ 28398 1
+ 2132 133
= 42098 42099
spec 27997 117 27998
spec 42100 17 42101
subst 42091 42092 36449 42097 42102
= 42078 26562
refl 42077
law 42105
subst 42104 803 28394 36465 42106
subst 42079 42089 36449 42103 42107
subst 42079 36449 839 42088 42108
= 42075 26562
refl 42074
law 42111
subst 42110 802 803 3375 42112
subst 42076 42077 839 42109 42113
= 1 42075
+ 36497 17
+ 40283 117
= 42117 1
+ 27909 138
+ 27926 887
= 42120 27960
spec 28237 17 28238
refl 42119
law 42123
subst 42121 138 852 42122 42124
+ 40283 1
+ 27926 19717
= 42126 42127
spec 28489 132 28490
spec 42128 17 42129
subst 42118 42119 36492 42125 42130
subst 42110 802 36497 36533 42112
subst 42076 42116 36492 42131 42132
subst 42115 42074 36492 42133 42112
+ 1 36417
= 42066 42135
refl 837
law 42137
subst 42136 138 852 42122 42138
subst 42073 853 36494 36524 42139
subst 42073 36494 36492 36519 42140
subst 42073 36492 42074 42134 42141
subst 42073 42074 839 42114 42142
mp 840 42072 42143
intro 42144
mp 42070 42071 42145
intro 42146
mp 41902 3375 42147
intro 42148
gen 42149
mp 806 3375 42150
intro 42151
dne 42152
mp 41892 3375 42153
intro 42154
gen 42155
mp 809 3375 42156
intro 42157
dne 42158
intro 42159
gen 42160
gen 42161
gen 42162
gen 42163
mp 851 42065 42164
intro 42165
mp 828 3375 3375
intro 42167
intro 42168
mp 831 3375 42169
intro 42170
dne 42171
mp 827 42172 3375
intro 42173
intro 42174
gen 42175
gen 42176
gen 42177
mp 836 42166 42178
intro 42179
= 869 1193
imp 42181 89
all 42182
imp 42183 89
imp 42184 89
all 42185
imp 42186 89
= 36409 1568
imp 42188 89
all 42189
imp 42190 89
imp 42191 89
all 42192
imp 42193 89
+ 230 1555
= 42195 1568
imp 42196 89
all 42197
imp 42198 89
imp 42199 89
all 42200
= 40060 1833
imp 42202 89
all 42203
imp 42204 89
imp 42205 89
all 42206
imp 42207 89
+ 395 3341
= 42209 34616
imp 42210 89
all 42211
imp 42212 89
imp 42213 89
all 42214
imp 42215 89
* 395 138
+ 398 42217
= 42218 1833
imp 42219 89
all 42220
imp 42221 89
spec 42214 140 3375
* 398 140
+ 353 42224
* 398 25
+ 132 42226
= 42225 42227
spec 42220 25 3375
= 42218 1
+ 36433 1555
+ 398 3067
+ 42232 9425
= 42233 1
+ 230 9413
+ 42235 1555
+ 353 41342
+ 42237 9425
= 42238 1
+ 42195 9413
+ 353 9425
+ 42241 41342
= 42242 1
+ 1568 9413
+ 3763 41342
= 42245 1
+ 27992 132
+ 14790 42247
* 395 140
+ 230 42249
= 1 42250
= 42250 1
+ 14790 27992
+ 132 42253
* 117 395
+ 2222 42255
+ 230 42256
= 42257 1
+ 132 27992
+ 14790 42259
+ 230 42255
+ 2222 42261
+ 2222 1
= 42262 42263
spec 28237 27992 28238
refl 42260
law 42266
subst 42264 42259 42247 42265 42267
+ 230 42263
+ 2222 19717
= 42269 42270
+ 353 8
+ 5 6029
= 42272 42273
all 42274
spec 34 132 3375
spec 42275 14790 42276
spec 42271 27992 42277
subst 42258 42260 42248 42268 42278
= 42250 19717
= 42249 1
* 398 42
* 395 1790
= 42283 1
+ 548 9413
+ 1831 41342
= 42286 1
+ 14790 9413
+ 2222 41342
= 42289 42263
= 646 15077
spec 66 398 3375
spec 42291 17 42292
refl 42288
law 42294
subst 42290 9413 27992 42293 42295
+ 1 41342
= 42286 42297
spec 42291 1 42292
refl 42285
law 42300
subst 42298 548 14790 42299 42301
subst 42287 42288 42253 42296 42302
* 395 8
+ 1831 646
= 42304 42305
* 402 8
+ 3341 411
= 42307 42308
all 42309
spec 74 398 3375
spec 42310 1 42311
spec 42306 17 42312
subst 42284 42285 42253 42303 42313
= 42249 646
refl 42226
law 42316
subst 42315 25 42 35869 42317
subst 42281 42282 42253 42314 42318
refl 42227
law 42320
subst 42280 42226 42253 42319 42321
subst 42252 42254 42248 42279 42322
subst 42251 42227 42248 42323 42321
+ 14790 132
+ 42325 27992
+ 2222 230
+ 42327 42255
= 42328 1
+ 42327 1
= 42330 42270
* 17 402
+ 42332 5
+ 42333 1
+ 42332 8
= 42334 42335
all 42336
spec 23 14790 3375
spec 42337 132 42338
spec 42331 27992 42339
subst 42329 42260 42248 42268 42340
+ 42325 9413
+ 42327 41342
= 42343 42330
refl 42342
law 42345
subst 42344 9413 27992 42293 42346
= 42245 42297
= 3763 1
+ 132 14790
spec 28237 14790 28238
= 3763 19717
refl 1568
law 42353
subst 42352 548 14790 42299 42354
subst 42349 42350 42325 42351 42355
refl 42244
law 42357
subst 42348 1568 42325 42356 42358
subst 42246 42342 42326 42347 42359
subst 42246 42326 42248 42341 42360
subst 42246 42248 42227 42324 42361
= 42242 42297
refl 42240
law 42364
subst 42363 42195 1568 3375 42365
subst 42243 42244 42227 42362 42366
+ 27992 230
+ 2175 42368
= 1 42242
+ 2175 230
+ 42371 27992
* 17 395
+ 42373 353
+ 42374 42255
= 42375 1
+ 230 27992
+ 2175 42377
+ 353 42255
+ 42373 42379
+ 42373 1
= 42380 42381
spec 6104 27992 6105
refl 42378
law 42384
subst 42382 42377 42368 42383 42385
+ 42374 1
+ 42373 6029
= 42387 42388
* 117 402
+ 42390 5
+ 42391 1
+ 42390 8
= 42392 42393
all 42394
spec 23 2175 3375
spec 42395 230 42396
spec 42389 27992 42397
subst 42376 42378 42369 42386 42398
+ 42371 9413
+ 42374 41342
= 42401 42387
refl 42400
law 42403
subst 42402 9413 27992 42293 42404
= 42241 1
+ 230 2175
spec 6104 2175 6105
= 42241 6029
spec 42291 5 42292
refl 42195
law 42411
subst 42409 1555 2175 42410 42412
subst 42406 42407 42371 42408 42413
subst 42363 42195 42371 42414 42365
subst 42243 42400 42372 42405 42415
subst 42243 42372 42369 42399 42416
subst 42370 42240 42369 42417 42365
+ 42368 2175
+ 42255 353
+ 42420 42373
= 42421 1
+ 27992 42371
+ 42255 42381
+ 42255 1
+ 42373 42425
= 42424 42426
* 132 402
+ 42428 8
+ 42428 1
+ 5 42430
= 42429 42431
all 42432
spec 34 27992 3375
spec 42433 2175 42434
spec 42427 230 42435
+ 27992 42407
+ 353 42373
+ 42255 42438
= 42439 42425
refl 42437
law 42441
subst 42440 42407 42371 42408 42442
+ 42420 1
+ 42255 6029
= 42444 42445
+ 42428 5
+ 42447 1
= 42448 42429
all 42449
spec 23 27992 3375
spec 42450 230 42451
spec 42446 2175 42452
subst 42422 42437 42423 42443 42453
subst 42422 42423 42369 42436 42454
+ 42368 1555
+ 42420 9425
= 42457 42444
refl 42456
law 42459
subst 42458 1555 2175 42410 42460
+ 1 9425
= 42238 42462
= 42237 1
= 42237 6029
refl 42235
law 42466
subst 42465 9413 27992 42293 42467
subst 42464 42377 42368 42383 42468
refl 42236
law 42470
subst 42463 42235 42368 42469 42471
subst 42239 42456 42419 42461 42472
subst 42239 42419 42369 42455 42473
subst 42239 42369 42240 42418 42474
subst 42239 42240 42227 42367 42475
= 42233 42462
refl 42231
law 42478
subst 42477 36433 42235 3375 42479
subst 42234 42236 42227 42476 42480
+ 28417 353
+ 2175 42482
= 1 42233
+ 42482 2175
+ 15116 398
+ 42486 42373
= 42487 1
+ 2175 353
+ 28417 42489
+ 15116 42381
+ 15116 1
+ 42373 42492
= 42491 42493
+ 15117 8
+ 5 15137
= 42495 42496
all 42497
spec 34 28417 3375
spec 42498 2175 42499
spec 42494 353 42500
+ 353 2175
+ 28417 42502
+ 398 42373
+ 15116 42504
= 42505 42492
spec 6172 2175 6173
refl 42503
law 42508
subst 42506 42502 42489 42507 42509
+ 42486 1
+ 15116 6080
= 42511 42512
+ 15117 5
+ 42514 1
= 42515 42495
all 42516
spec 23 28417 3375
spec 42517 353 42518
spec 42513 2175 42519
subst 42488 42503 42490 42510 42520
subst 42488 42490 42483 42501 42521
+ 42482 1555
+ 42486 9425
= 42524 42511
refl 42523
law 42526
subst 42525 1555 2175 42410 42527
= 42232 1
+ 353 28417
spec 6172 28417 6173
= 42232 6080
spec 42291 117 42292
refl 36433
law 42534
subst 42532 6615 28417 42533 42535
subst 42529 42530 42482 42531 42536
subst 42477 36433 42482 42537 42479
subst 42234 42523 42485 42528 42538
subst 42234 42485 42483 42522 42539
subst 42484 42231 42483 42540 42479
+ 2175 28417
+ 353 42542
+ 42373 15116
+ 398 42544
= 42545 1
+ 2175 42530
+ 398 15116
+ 42373 42548
= 42549 42381
refl 42547
law 42551
subst 42550 42530 42482 42531 42552
+ 398 42381
+ 42373 6080
= 42554 42555
spec 6185 2175 6186
spec 42556 28417 42557
subst 42546 42547 42483 42553 42558
= 42218 6080
= 42217 1
* 398 1790
* 395 852
= 42563 1
+ 1555 6615
+ 9425 3067
= 42566 1
+ 2175 6615
+ 42373 3067
= 42569 42381
refl 42568
law 42571
subst 42570 6615 28417 42533 42572
+ 1 3067
= 42566 42574
refl 42565
law 42576
subst 42575 1555 2175 42410 42577
subst 42567 42568 42542 42573 42578
* 395 25
+ 9425 646
= 42580 42581
spec 42310 5 42311
spec 42582 117 42583
subst 42564 42565 42542 42579 42584
= 42217 646
spec 19707 5 19708
refl 42224
law 42588
subst 42586 140 1790 42587 42589
subst 42561 42562 42542 42585 42590
refl 42225
law 42592
subst 42560 42224 42542 42591 42593
subst 42230 42543 42483 42559 42594
subst 42230 42483 42231 42541 42595
subst 42230 42231 42227 42481 42596
mp 42228 42229 42597
intro 42598
mp 42222 42223 42599
intro 42600
mp 42216 3375 42601
intro 42602
gen 42603
mp 42198 3375 42604
intro 42605
dne 42606
mp 42208 3375 42607
intro 42608
gen 42609
mp 42201 3375 42610
intro 42611
dne 42612
mp 42194 3375 42613
intro 42614
gen 42615
mp 806 3375 42616
intro 42617
dne 42618
mp 42187 3375 42619
intro 42620
gen 42621
mp 809 3375 42622
intro 42623
dne 42624
intro 42625
intro 42626
gen 42627
gen 42628
gen 42629
gen 42630
mp 823 42180 42631
intro 42632
imp 42201 89
+ 353 1831
= 42635 1833
imp 42636 89
all 42637
imp 42638 89
imp 42639 89
all 42640
imp 42641 89
* 398 930
+ 230 42643
= 42644 1568
imp 42645 89
all 42646
imp 42647 89
spec 42640 69 3375
* 353 69
+ 132 42650
+ 117 40347
= 42651 42652
spec 42646 70 3375
= 42644 1
* 36417 5
+ 132 42656
* 6615 17
+ 230 42658
= 42659 1
+ 117 40346
* 6615 5
+ 132 42662
= 42663 1
* 1 27926
+ 42665 117
* 398 153
+ 132 42667
= 1 42668
= 42668 1
+ 117 42665
spec 19707 42665 19708
= 42668 133
= 42667 1
* 353 30006
* 398 28683
= 42676 1
* 1 36417
* 5 6615
= 42679 59
spec 31217 17 31218
refl 42678
law 42682
subst 42680 36417 27926 42681 42683
* 6043 17
* 2175 1
* 5 548
= 42686 42687
spec 85 353 28555
spec 42688 17 42689
* 363 17
* 1555 117
= 42692 2268
spec 31217 1 31218
refl 42691
law 42695
subst 42693 363 6043 42694 42696
= 1 42692
spec 31230 1 31231
spec 40218 17 42699
subst 42698 42691 42675 42700 42696
subst 42677 42691 42685 42697 42701
subst 42677 42685 42678 42690 42702
subst 42677 42678 42665 42684 42703
= 42667 548
refl 40347
law 42706
subst 42705 70 30006 30125 42707
subst 42674 42675 42665 42704 42708
refl 42652
law 42710
subst 42673 40347 42665 42709 42711
subst 42670 42671 42666 42672 42712
subst 42669 42652 42666 42713 42711
= 42663 133
= 42662 1
* 28417 5
= 42717 1
* 17 6043
* 117 2175
= 42720 1
* 30006 353
spec 30117 353 30118
* 70 353
* 153 398
= 42725 14790
refl 42724
law 42727
subst 42726 70 30006 30125 42728
= 1 42725
spec 30100 353 30130
subst 42730 42724 42719 42731 42728
subst 42721 42724 42722 42729 42732
subst 42721 42722 42665 42723 42733
* 117 1555
= 42735 493
refl 40335
law 42737
subst 42736 363 6043 42694 42738
* 117 548
= 40493 42740
spec 28929 353 28930
spec 42741 1 42742
subst 42718 40335 42719 42739 42743
subst 42718 42719 42665 42734 42744
= 42662 64
refl 40346
law 42747
subst 42746 36417 27926 42681 42748
subst 42716 40334 42665 42745 42749
refl 42661
law 42751
subst 42715 40346 42665 42750 42752
subst 42664 42671 42666 42672 42753
subst 42664 42666 42652 42714 42754
+ 132 64
= 36243 42756
= 1 6615
refl 36417
law 42759
subst 42758 36417 230 3375 42760
subst 42757 230 36417 42761 36463
subst 36460 42661 42652 42755 42762
subst 36528 803 42652 42763 3375
+ 230 30006
= 42659 42765
refl 42657
law 42767
subst 42766 36417 230 3375 42768
subst 42660 802 42652 42764 42769
* 5 27926
+ 42771 132
= 1 42659
+ 132 42771
spec 28237 42771 28238
= 42659 19717
= 42658 1
* 27926 5
* 28417 17
= 42779 1
* 17 2132
* 117 27992
= 42782 1
* 28705 353
spec 30139 353 30140
* 69 353
* 930 398
= 42787 14790
refl 42786
law 42789
subst 42788 69 28705 30268 42790
= 1 42787
spec 30410 353 30411
subst 42792 42786 42781 42793 42790
subst 42783 42786 42784 42791 42794
subst 42783 42784 42771 42785 42795
* 17 868
* 117 9413
= 42798 493
spec 31217 5 31218
refl 42797
law 42801
subst 42799 868 2132 42800 42802
spec 42741 5 42742
subst 42780 42797 42781 42803 42804
subst 42780 42781 42771 42796 42805
= 42658 30006
refl 42656
law 42808
subst 42807 36417 27926 42681 42809
subst 42777 42778 42771 42806 42810
subst 42776 42656 42771 42811 42768
subst 42660 42774 42772 42775 42812
subst 42773 42657 42772 42813 42768
= 42644 19717
= 42643 1
* 353 28705
* 398 1134
= 42818 1
* 5 36417
* 17 6615
= 42821 70
refl 42820
law 42823
subst 42822 36417 27926 42681 42824
* 2132 17
* 17 548
= 40445 42827
spec 30101 353 30102
spec 42828 17 42829
* 868 17
* 9413 117
= 42832 2268
refl 42831
law 42834
subst 42833 868 2132 42800 42835
= 1 42832
* 9413 1
* 398 70
= 42838 42839
spec 31230 5 31231
spec 42840 17 42841
subst 42837 42831 42817 42842 42835
subst 42819 42831 42826 42836 42843
subst 42819 42826 42820 42830 42844
subst 42819 42820 42771 42825 42845
= 42643 548
refl 42650
law 42848
subst 42847 69 28705 30268 42849
subst 42816 42817 42771 42846 42850
refl 42651
law 42852
subst 42815 42650 42771 42851 42853
subst 42655 42774 42772 42775 42854
subst 42655 42772 42657 42814 42855
subst 42655 42657 42652 42770 42856
mp 42653 42654 42857
intro 42858
mp 42648 42649 42859
intro 42860
mp 42642 3375 42861
intro 42862
gen 42863
mp 806 3375 42864
intro 42865
dne 42866
mp 42634 3375 42867
intro 42868
gen 42869
mp 809 3375 42870
intro 42871
dne 42872
mp 36250 3375 42873
intro 42874
gen 42875
mp 774 3375 42876
intro 42877
dne 42878
intro 42879
intro 42880
gen 42881
gen 42882
gen 42883
gen 42884
mp 801 42633 42885
intro 42886
imp 3115 3540
all 42888
all 42889
= 229 2691
imp 42891 89
all 42892
imp 42893 89
+ 2696 132
= 17 42895
imp 42896 89
all 42897
imp 42898 89
imp 42899 89
imp 42894 42900
imp 42901 89
imp 42902 89
imp 42890 42903
imp 42904 89
imp 42905 89
imp 390 42906
imp 42907 89
imp 42908 89
imp 3513 42909
imp 42910 89
imp 42911 89
all 42912
imp 42913 89
imp 42914 89
all 42915
imp 42916 89
imp 42917 89
all 42918
imp 42919 89
+ 734 132
= 17 42921
imp 346 42922
+ 397 230
= 364 42924
imp 42925 89
all 42926
imp 42927 89
imp 42928 89
imp 362 42929
imp 42930 89
imp 357 42931
imp 42932 89
imp 42923 42933
imp 42934 89
imp 42935 89
imp 42920 42936
imp 42937 89
imp 42938 89
all 42939
imp 42940 89
= 229 3207
imp 42942 89
all 42943
imp 42944 89
+ 3212 132
= 17 42946
imp 42947 89
all 42948
imp 42949 89
imp 42950 89
imp 42945 42951
imp 42952 89
imp 42953 89
imp 3205 42954
imp 42955 89
imp 42956 89
imp 390 42957
imp 42958 89
imp 42959 89
imp 3175 42960
imp 42961 89
imp 42962 89
all 42963
imp 42964 89
imp 42965 89
all 42966
imp 42967 89
imp 42968 89
all 42969
imp 42970 89
+ 734 230
= 117 42972
imp 538 42973
+ 548 132
+ 397 353
= 42975 42976
imp 42977 89
all 42978
imp 42979 89
imp 42980 89
imp 1813 42981
imp 42982 89
imp 543 42983
imp 42984 89
imp 42974 42985
imp 42986 89
imp 42987 89
imp 42971 42988
imp 42989 89
imp 42990 89
all 42991
imp 42992 89
imp 4852 5349
all 42994
all 42995
= 229 1508
imp 42997 89
all 42998
imp 42999 89
+ 1513 132
= 17 43001
imp 43002 89
all 43003
imp 43004 89
imp 43005 89
imp 43000 43006
imp 43007 89
imp 43008 89
imp 42996 43009
imp 43010 89
imp 43011 89
imp 390 43012
imp 43013 89
imp 43014 89
imp 3885 43015
imp 43016 89
imp 43017 89
all 43018
imp 43019 89
imp 43020 89
all 43021
imp 43022 89
imp 43023 89
all 43024
imp 43025 89
+ 734 353
= 132 43027
imp 636 43028
+ 646 230
= 43030 399
imp 43031 89
all 43032
imp 43033 89
imp 43034 89
imp 34604 43035
imp 43036 89
imp 641 43037
imp 43038 89
imp 43029 43039
imp 43040 89
imp 43041 89
imp 43026 43042
imp 43043 89
imp 43044 89
all 43045
imp 43046 89
* 699 17
s 43048
= 7 43049
imp 43050 89
all 43051
imp 43052 89
* 1 43049
+ 43054 5
= 117 43055
imp 43056 89
all 43057
imp 43058 89
imp 43059 89
imp 43053 43060
imp 43061 89
imp 43062 89
all 43063
spec 534 132 33187
= 230 5300
imp 396 43066
+ 411 353
= 43068 567
imp 43069 89
all 43070
imp 43071 89
imp 43072 89
imp 37374 43073
imp 43074 89
imp 406 43075
imp 43076 89
imp 43067 43077
imp 43078 89
imp 43079 89
imp 5299 43080
imp 43081 89
imp 43082 89
all 43083
imp 43084 89
= 7 1385
imp 43086 89
all 43087
imp 43088 89
+ 1390 5
= 132 43090
imp 43091 89
all 43092
imp 43093 89
imp 43094 89
imp 43089 43095
imp 43096 89
imp 43097 89
imp 425 43098
imp 43099 89
imp 43100 89
all 43101
= 1899 561
imp 43103 89
all 43104
imp 43105 89
= 7 2676
imp 43107 89
all 43108
imp 43109 89
+ 2681 5
= 132 43111
imp 43112 89
all 43113
imp 43114 89
imp 43115 89
imp 43110 43116
imp 43117 89
* 3428 132
s 43119
= 7 43120
imp 43121 89
all 43122
imp 43123 89
* 1 43120
+ 43125 5
= 230 43126
imp 43127 89
all 43128
imp 43129 89
imp 43130 89
imp 43124 43131
imp 43132 89
imp 43133 89
imp 592 43134
imp 43135 89
imp 43136 89
all 43137
imp 43138 89
imp 43118 43139
imp 43106 43140
= 174 1885
imp 43142 89
all 43143
imp 43144 89
= 7 33317
imp 43146 89
all 43147
imp 43148 89
+ 33322 5
= 353 43150
imp 43151 89
all 43152
imp 43153 89
imp 43154 89
imp 43149 43155
imp 43156 89
imp 43157 89
imp 689 43158
imp 43159 89
imp 43160 89
all 43161
imp 43162 89
imp 2645 43163
imp 43145 43164
all 43165
spec 43166 230 3375
spec 43141 1 43167
spec 97 231 3375
mp 33502 43168 43169
mp 43062 43170 3375
= 353 5504
imp 566 43172
+ 579 398
= 43174 664
imp 43175 89
all 43176
imp 43177 89
imp 43178 89
imp 34904 43179
imp 43180 89
imp 574 43181
imp 43182 89
imp 43173 43183
imp 43184 89
imp 43185 89
imp 5503 43186
imp 43187 89
imp 43188 89
all 43189
imp 43190 89
imp 5266 7047
imp 43192 89
imp 43193 89
imp 390 43194
imp 43195 89
imp 43196 89
imp 5235 43197
imp 43198 89
imp 43199 89
all 43200
imp 43201 89
imp 43202 89
all 43203
imp 43204 89
imp 43205 89
all 43206
imp 43207 89
= 230 399
imp 396 43209
= 43068 414
imp 43211 89
all 43212
imp 43213 89
imp 43214 89
imp 37374 43215
imp 43216 89
imp 406 43217
imp 43218 89
imp 43210 43219
imp 43220 89
imp 43221 89
imp 43208 43222
imp 43223 89
spec 43189 5 3375
= 353 349
imp 663 43226
= 6300 349
imp 43228 89
all 43229
imp 43230 89
imp 43231 89
imp 6299 43232
imp 43233 89
imp 671 43234
imp 43235 89
imp 43227 43236
imp 43237 89
imp 4661 43012
imp 43239 89
imp 43240 89
imp 43238 43241
imp 43242 89
imp 43243 89
all 43244
imp 43245 89
imp 43246 89
all 43247
imp 43248 89
spec 43206 132 3375
= 230 349
imp 566 43251
+ 579 353
= 43253 349
imp 43254 89
all 43255
imp 43256 89
imp 43257 89
imp 34700 43258
imp 43259 89
imp 574 43260
imp 43261 89
imp 43252 43262
imp 43263 89
= 230 3477
imp 43265 89
all 43266
imp 43267 89
imp 43268 89
imp 3476 43269
imp 43270 89
= 395 434
imp 43272 89
all 43273
imp 43274 89
imp 43275 89
imp 432 43276
imp 43277 89
imp 43278 89
imp 3196 43279
imp 43280 89
imp 43281 89
all 43282
imp 43283 89
imp 37455 43284
imp 2056 43285
all 43286
all 43287
= 230 5083
imp 43289 89
all 43290
imp 43291 89
imp 43292 89
imp 5082 43293
imp 43294 89
imp 43295 89
imp 43288 43296
imp 43297 89
imp 43298 89
imp 43271 43299
imp 43300 89
imp 43301 89
imp 43264 43302
imp 43303 89
imp 43304 89
all 43305
imp 43306 89
spec 43247 117 3375
= 132 349
imp 396 43309
= 5307 349
imp 43311 89
all 43312
imp 43313 89
imp 43314 89
imp 5306 43315
imp 43316 89
imp 406 43317
imp 43318 89
imp 43310 43319
imp 43320 89
= 1262 1236
imp 43322 89
all 43323
imp 43324 89
+ 1241 230
= 132 43326
imp 43327 89
all 43328
imp 43329 89
imp 43330 89
imp 43325 43331
imp 43332 89
* 426 353
s 43334
= 7 43335
imp 43336 89
all 43337
imp 43338 89
* 1 43335
+ 43340 5
= 398 43341
imp 43342 89
all 43343
imp 43344 89
imp 43345 89
imp 43339 43346
imp 43347 89
imp 43348 89
imp 3534 43349
imp 43350 89
imp 43351 89
all 43352
imp 43353 89
imp 24023 43354
imp 3115 43355
all 43356
all 43357
= 174 2676
imp 43359 89
all 43360
imp 43361 89
+ 2681 17
= 132 43363
imp 43364 89
all 43365
imp 43366 89
imp 43367 89
imp 43362 43368
imp 43369 89
imp 43370 89
imp 43358 43371
imp 43372 89
imp 43373 89
imp 43333 43374
imp 43375 89
imp 43376 89
imp 43321 43377
imp 43378 89
spec 43305 17 3375
mp 43321 3375 3375
mp 43333 3375 3375
= 358 3420
imp 43383 89
all 43384
imp 43385 89
* 2194 398
s 43387
= 7 43388
imp 43389 89
all 43390
imp 43391 89
* 1 43388
+ 43393 5
= 395 43394
imp 43395 89
all 43396
imp 43397 89
imp 43398 89
imp 43392 43399
imp 43400 89
imp 43401 89
imp 3196 43402
imp 43403 89
imp 43404 89
all 43405
imp 43406 89
imp 26845 43407
imp 43386 43408
* 426 395
s 43410
= 7 43411
imp 43412 89
all 43413
imp 43414 89
* 1 43411
+ 43416 5
= 402 43417
imp 43418 89
all 43419
imp 43420 89
imp 43421 89
imp 43415 43422
imp 43423 89
imp 43424 89
imp 5343 43425
imp 43426 89
imp 43427 89
all 43428
imp 43429 89
imp 2602 43430
imp 5328 43431
all 43432
spec 43433 5 3375
spec 43409 1 43434
= 14761 1491
imp 43436 89
all 43437
imp 43438 89
= 11454 5
imp 43440 89
all 43441
imp 43442 89
imp 43443 26796
imp 3163 43444
spec 26809 395 26810
spec 43445 1885 43446
mp 3115 43447 3375
spec 107 395 3375
mp 43439 43448 43449
mp 3392 43435 43450
mp 24023 43451 3375
intro 43452
intro 43453
gen 43454
gen 43455
mp 43358 3375 43456
mp 43370 43457 3375
intro 43458
mp 43373 43382 43459
intro 43460
mp 43376 43381 43461
intro 43462
mp 43379 43380 43463
intro 43464
mp 43307 43308 43465
intro 43466
mp 43249 43250 43467
intro 43468
mp 43208 3375 43469
= 1 414
imp 566 43471
+ 1100 402
= 580 43473
imp 43474 89
all 43475
imp 43476 89
imp 43477 89
imp 578 43478
imp 43479 89
imp 574 43480
imp 43481 89
imp 43472 43482
imp 43483 89
= 174 43120
imp 43485 89
all 43486
imp 43487 89
+ 43125 17
= 230 43489
imp 43490 89
all 43491
imp 43492 89
imp 43493 89
imp 43488 43494
imp 43495 89
imp 43133 109
imp 43496 43497
= 174 38293
imp 43499 89
all 43500
imp 43501 89
+ 38298 17
= 353 43503
imp 43504 89
all 43505
imp 43506 89
imp 43507 89
imp 43502 43508
imp 43509 89
= 7 38293
imp 43511 89
all 43512
imp 43513 89
+ 38298 5
= 353 43515
imp 43516 89
all 43517
imp 43518 89
imp 43519 89
imp 43514 43520
imp 43521 89
imp 43522 109
imp 43510 43523
all 43524
spec 37207 699 37228
spec 43525 1 43526
spec 43498 230 43527
mp 43097 43528 3375
mp 1398 43529 3375
subst 43484 1 230 43530 3375
mp 43221 43470 43531
intro 43532
mp 43224 43225 43533
intro 43534
intro 43535
mp 43097 3375 3375
intro 43537
intro 43538
mp 43099 3375 43539
intro 43540
dne 43541
mp 43097 43536 43542
intro 43543
mp 425 3375 3375
intro 43545
intro 43546
mp 43099 3375 43547
intro 43548
dne 43549
mp 425 43544 43550
intro 43551
mp 43100 43552 3375
mp 43191 3375 43553
intro 43554
gen 43555
mp 43102 43171 43556
intro 43557
dne 43558
mp 43085 3375 43559
intro 43560
gen 43561
mp 43064 43065 43562
intro 43563
dne 43564
intro 43565
mp 617 3375 3375
intro 43567
intro 43568
mp 619 3375 43569
intro 43570
dne 43571
mp 617 43566 43572
intro 43573
mp 601 3375 3375
intro 43575
intro 43576
mp 619 3375 43577
intro 43578
dne 43579
mp 601 43574 43580
intro 43581
mp 620 3375 3375
intro 43583
intro 43584
mp 622 3375 43585
intro 43586
dne 43587
mp 620 43582 43588
intro 43589
mp 622 3375 33672
intro 43591
dne 43592
mp 390 43590 43593
intro 43594
mp 623 3375 3375
intro 43596
intro 43597
mp 625 3375 43598
intro 43599
dne 43600
mp 623 43595 43601
intro 43602
mp 560 3375 3375
intro 43604
intro 43605
mp 625 3375 43606
intro 43607
dne 43608
mp 560 43603 43609
intro 43610
mp 626 43611 3375
mp 43047 3375 43612
intro 43613
gen 43614
mp 628 3375 43615
intro 43616
dne 43617
mp 42993 3375 43618
intro 43619
gen 43620
mp 631 3375 43621
intro 43622
dne 43623
mp 42941 3375 43624
intro 43625
gen 43626
mp 634 3375 43627
intro 43628
dne 43629
intro 43630
gen 43631
gen 43632
gen 43633
gen 43634
mp 770 42887 43635
intro 43636
imp 306 89
all 43638
+ 2463 5
= 43640 17
imp 43641 89
all 43642
imp 43643 89
imp 43644 89
imp 330 43645
imp 43646 89
imp 43647 89
all 43648
imp 43649 89
* 198 5
spec 525 43651 3375
spec 43650 17 43652
imp 338 89
all 43654
imp 43655 89
spec 43654 1 3375
= 43640 230
imp 43658 89
all 43659
imp 43660 89
imp 43661 89
imp 330 43662
imp 43663 89
imp 43664 338
* 2393 1
+ 43666 5
= 43667 353
imp 43668 89
all 43669
imp 43670 89
imp 43671 89
imp 24014 43672
imp 43673 89
imp 43674 24023
all 43675
= 299 398
imp 43677 89
all 43678
imp 43679 89
imp 43680 89
imp 288 43681
imp 43682 89
imp 43683 37455
all 43684
all 43685
spec 530 117 3375
spec 43686 17 43687
spec 43676 5 43688
spec 43665 1 43689
mp 306 43690 3375
mp 297 43657 43691
intro 43692
mp 43656 3375 43693
intro 43694
gen 43695
mp 43639 43653 43696
intro 43697
dne 43698
gen 43699
gen 43700
gen 43701
mp 537 43637 43702
intro 43703
mp 288 3375 3375
intro 43705
intro 43706
mp 305 3375 43707
intro 43708
dne 43709
mp 288 3375 43710
mp 303 3375 3375
intro 43712
intro 43713
mp 305 3375 43714
intro 43715
dne 43716
spec 321 1 3375
+ 27502 17
= 43719 42
= 2463 318
spec 66 284 3375
spec 43721 1 43722
refl 299
law 43724
subst 43720 298 289 43723 43725
= 1 43719
subst 43727 299 132 3375 43725
subst 9754 299 290 43726 43728
mp 291 43718 43729
intro 43730
mp 323 3375 43731
intro 43732
gen 43733
mp 302 43717 43734
intro 43735
dne 43736
mp 294 43711 43737
intro 43738
intro 43739
gen 43740
gen 43741
gen 43742
gen 43743
mp 531 43704 43744
intro 43745
= 269 173
imp 43747 89
all 43748
imp 43749 89
imp 43750 89
imp 268 43751
imp 43752 89
imp 43753 89
all 43754
imp 43755 89
imp 524 43756
all 43757
= 41784 0
imp 43759 89
all 43760
imp 43761 89
imp 43762 89
imp 41783 43763
imp 43764 89
imp 43765 89
all 43766
imp 43767 89
ind 524
+ 58 0
= 43770 0
imp 43771 89
all 43772
imp 43773 89
imp 43774 89
imp 513 43775
imp 43776 89
spec 43766 0 3375
* 198 0
+ 43779 0
= 43780 0
spec 43772 0 3375
* 6 0
+ 43783 0
= 43784 1
mul0 198
law 43786
add0 43779
law 43788
subst 43785 43779 0 43787 43789
mp 43781 43782 43790
intro 43791
mp 43774 32202 43792
intro 43793
mp 43777 43778 43794
intro 43795
mp 43768 43769 43796
+ 239 5
= 43798 251
imp 43799 89
all 43800
imp 43801 89
imp 43802 89
imp 29680 43803
imp 43804 89
imp 43805 89
all 43806
imp 43807 89
mp 518 3375 3375
intro 43809
intro 43810
mp 520 3375 43811
intro 43812
dne 43813
+ 30781 5
= 43815 228
imp 43816 89
all 43817
imp 43818 89
imp 43819 89
imp 29767 43820
imp 43821 89
imp 43822 89
all 43823
imp 43824 89
= 6 251
imp 43826 89
+ 2135 1
= 43828 228
imp 43829 89
all 43830
imp 43831 89
+ 239 173
= 43833 251
imp 43834 89
all 43835
imp 43836 89
imp 43837 89
imp 43832 43838
imp 43839 89
spec 43823 6 3375
imp 30605 89
+ 426 1
= 43843 5
imp 43844 89
all 43845
imp 43846 89
imp 43842 43847
imp 26796 43848
spec 215 6 3375
spec 43849 251 43850
mp 26750 43851 3375
mp 43827 43852 3375
mp 43832 3375 43853
+ 256 6
= 43855 173
spec 43835 1 3375
+ 236 173
= 43858 1
s 269
+ 236 17
s 43861
= 43862 198
refl 43860
law 43864
subst 43863 269 17 3375 43865
addS 256 5
law 43867
subst 43859 43860 173 43866 43868
mp 43856 43857 43869
intro 43870
mp 43837 43854 43871
intro 43872
mp 43840 43841 43873
intro 43874
mp 43825 3375 43875
intro 43876
+ 239 0
= 43878 251
imp 43879 89
all 43880
imp 43881 89
imp 43882 89
imp 27624 43883
imp 43884 89
spec 43823 0 3375
spec 513 117 3375
mp 27624 3375 43887
* 251 198
+ 43889 0
= 43890 173
spec 43880 198 3375
* 228 6
+ 43893 0
= 43894 1
+ 256 251
+ 236 228
= 43897 1
+ 64 1
+ 64 173
= 43899 43900
= 1 228
subst 32276 6 251 3375 32436
refl 251
law 43904
subst 43902 251 6 43903 43905
+ 58 6
refl 43907
law 43908
subst 43901 6 251 43906 43909
subst 43898 43855 173 43869 43910
mulS 251 1
law 43912
add0 43889
law 43914
subst 43895 43889 43896 43913 43915
subst 43895 43896 173 43911 43916
mp 43891 43892 43917
intro 43918
mp 43882 43888 43919
intro 43920
mp 43885 43886 43921
intro 43922
mp 43825 3375 43923
intro 43924
mp 43827 43877 43925
intro 43926
dne 43927
mp 43825 3375 43928
intro 43929
gen 43930
mp 517 43814 43931
intro 43932
dne 43933
intro 43934
mp 268 3375 3375
intro 43936
intro 43937
mp 520 3375 43938
intro 43939
dne 43940
mp 268 43935 43941
mp 43808 3375 43942
intro 43943
gen 43944
mp 523 3375 43945
intro 43946
dne 43947
intro 43948
gen 43949
mp 43758 43797 43950
gen 43951
mp 526 43746 43952
intro 43953
gen 33021
mp 514 43954 43955
intro 43956
= 5 349
imp 1077 43958
= 41276 349
imp 43960 89
all 43961
imp 43962 89
imp 43963 89
imp 26729 43964
imp 43965 89
imp 1084 43966
imp 43967 89
imp 43959 43968
imp 43969 89
imp 733 350
+ 746 117
= 43972 349
imp 43973 89
all 43974
imp 43975 89
imp 43976 89
imp 965 43977
imp 43978 89
imp 741 43979
imp 43980 89
imp 43971 43981
imp 43982 89
= 117 349
imp 346 43984
+ 363 132
= 43986 349
imp 43987 89
all 43988
imp 43989 89
imp 43990 89
imp 1549 43991
imp 43992 89
imp 357 43993
imp 43994 89
imp 43985 43995
imp 43996 89
spec 33615 117 33665
mp 390 43998 3375
mp 463 43999 3375
subst 3813 17 117 44000 3375
intro 44001
mp 463 3375 3375
intro 44003
intro 44004
mp 465 3375 44005
intro 44006
dne 44007
mp 463 44002 44008
intro 44009
mp 451 3375 3375
intro 44011
intro 44012
mp 465 3375 44013
intro 44014
dne 44015
mp 451 44010 44016
intro 44017
mp 466 3375 3375
intro 44019
intro 44020
mp 468 3375 44021
intro 44022
dne 44023
mp 466 44018 44024
intro 44025
mp 468 3375 33672
intro 44027
dne 44028
mp 390 44026 44029
intro 44030
mp 469 3375 3375
intro 44032
intro 44033
mp 471 3375 44034
intro 44035
dne 44036
mp 469 44031 44037
intro 44038
mp 375 3375 3375
intro 44040
intro 44041
mp 471 3375 44042
intro 44043
dne 44044
mp 375 44039 44045
intro 44046
mp 472 44047 3375
mp 43997 3375 44048
intro 44049
gen 44050
mp 474 3375 44051
intro 44052
dne 44053
mp 43983 3375 44054
intro 44055
gen 44056
mp 477 3375 44057
intro 44058
dne 44059
mp 43970 3375 44060
intro 44061
gen 44062
mp 480 3375 44063
intro 44064
dne 44065
intro 44066
gen 44067
gen 44068
gen 44069
mp 509 43957 44070
intro 44071
+ 2463 17
= 44073 230
imp 44074 89
all 44075
imp 44076 89
imp 44077 89
imp 317 44078
imp 44079 89
+ 27677 117
= 44081 353
imp 44082 89
all 44083
imp 44084 89
imp 44085 89
imp 27483 44086
imp 44087 89
= 7 26873
imp 44089 89
all 44090
imp 44091 89
+ 27677 5
= 44093 353
imp 44094 89
all 44095
imp 44096 89
imp 44097 89
imp 44092 44098
imp 44099 89
imp 44100 982
imp 44088 44101
+ 27689 17
= 44103 398
imp 44104 89
all 44105
imp 44106 89
imp 44107 89
imp 26906 44108
imp 44109 89
= 7 1285
imp 44111 89
all 44112
imp 44113 89
+ 27689 5
= 44115 398
imp 44116 89
all 44117
imp 44118 89
imp 44119 89
imp 44114 44120
imp 44121 89
imp 44122 109
imp 44110 44123
all 44124
= 257 395
imp 44126 89
all 44127
imp 44128 89
imp 44129 89
imp 255 44130
imp 44131 89
= 269 395
imp 44133 89
all 44134
imp 44135 89
imp 44136 89
imp 268 44137
imp 44138 89
imp 44139 109
imp 44132 44140
all 44141
all 44142
spec 281 132 3375
spec 44143 283 44144
spec 44125 5 44145
spec 44102 1 44146
+ 26878 5
= 353 44148
imp 44149 89
all 44150
imp 44151 89
imp 44152 89
imp 44092 44153
imp 44154 89
imp 44155 44100
+ 27711 5
= 44157 398
imp 44158 89
all 44159
imp 44160 89
imp 44161 89
imp 2502 44162
imp 44163 89
imp 2511 44164
all 44165
= 395 290
imp 44167 89
all 44168
imp 44169 89
imp 44170 89
imp 288 44171
imp 44172 89
= 299 395
imp 44174 89
all 44175
imp 44176 89
imp 44177 89
imp 288 44178
imp 44179 89
imp 44173 44180
all 44181
all 44182
spec 310 132 3375
spec 44183 117 44184
spec 44166 17 44185
spec 44156 5 44186
mp 326 44187 3375
mp 44080 44147 44188
spec 44156 1 44186
mp 338 44190 3375
mp 43664 44189 44191
intro 44192
intro 44193
gen 44194
gen 44195
gen 44196
gen 44197
gen 44198
mp 345 44072 44199
intro 44200
mp 296 3375 43707
intro 44202
dne 44203
mp 288 3375 44204
spec 44075 1 3375
= 43719 1
subst 44207 290 132 27424 43726
mp 300 44206 44208
intro 44209
mp 44077 3375 44210
intro 44211
gen 44212
mp 293 27417 44213
intro 44214
dne 44215
mp 303 44205 44216
intro 44217
intro 44218
gen 44219
gen 44220
gen 44221
gen 44222
mp 311 44201 44223
intro 44224
imp 241 89
all 44226
= 117 17
= 237 43861
= 19706 26562
= 132 117
imp 44230 44231
spec 41605 17 41606
spec 44232 236 44233
+ 31251 132
= 44235 1
+ 30781 117
+ 31251 117
= 44237 44238
= 358 231
imp 44240 89
all 44241
imp 44242 89
= 229 699
imp 44244 89
all 44245
imp 44246 89
+ 2241 117
= 44248 353
+ 30781 132
= 44250 353
imp 44251 209
imp 44249 44252
imp 44247 44253
= 1262 561
imp 44255 89
all 44256
imp 44257 89
+ 700 132
= 44259 398
* 699 1
+ 44261 230
= 44262 398
imp 44263 209
imp 44260 44264
imp 44258 44265
all 44266
= 1382 1885
imp 44268 89
all 44269
imp 44270 89
+ 2690 230
= 44272 395
* 561 1
+ 44274 17
= 44275 395
imp 44276 209
imp 44273 44277
imp 44271 44278
all 44279
all 44280
= 229 1491
imp 44282 89
all 44283
imp 44284 89
+ 3206 117
= 44286 402
* 1885 1
+ 44288 17
= 44289 402
imp 44290 209
imp 44287 44291
imp 44285 44292
all 44293
all 44294
all 44295
all 41537
spec 249 230 3375
spec 44297 132 44298
spec 44296 17 44299
spec 44281 117 44300
spec 44267 1 44301
spec 44254 5 44302
mp 44243 44303 3375
mp 241 44304 3375
mp 238 44305 3375
mp 113 35839 44306
= 1262 699
imp 44308 89
all 44309
imp 44310 89
= 44235 353
= 44237 353
imp 44313 2347
imp 44312 44314
imp 44311 44315
= 1382 561
imp 44317 89
all 44318
imp 44319 89
+ 700 230
= 44321 398
+ 44261 132
= 44323 398
imp 44324 209
imp 44322 44325
imp 44320 44326
all 44327
= 1899 1885
imp 44329 89
all 44330
imp 44331 89
+ 2690 353
= 44333 395
imp 44334 44277
imp 44332 44335
all 44336
all 44337
spec 44296 117 44299
spec 44338 17 44339
spec 44328 5 44340
spec 44316 1 44341
mp 235 44342 3375
mp 238 44343 3375
mp 241 44344 3375
mp 209 44307 44345
subst 1020 5 1 44346 4267
subst 16961 1 5 44347 16969
refl 43861
law 44349
subst 44239 5 1 44348 44350
= 1 44248
refl 240
law 44353
subst 44352 240 230 3375 44354
subst 9871 240 43861 44351 44355
subst 44236 230 43861 44356 3375
mp 44229 44234 44357
mp 44228 3375 44358
intro 44359
gen 44360
mp 44227 3375 44361
intro 44362
dne 44363
mp 37 3375 44364
intro 44365
gen 44366
mp 260 3375 44367
intro 44368
dne 44369
intro 44370
mp 273 3375 3375
intro 44372
intro 44373
mp 275 3375 44374
intro 44375
dne 44376
mp 273 44371 44377
intro 44378
mp 275 3375 43938
intro 44380
dne 44381
mp 268 44379 44382
intro 44383
mp 276 44384 3375
intro 44385
mp 261 3375 3375
intro 44387
intro 44388
mp 263 3375 44389
intro 44390
dne 44391
mp 261 44386 44392
intro 44393
intro 41822
intro 44395
mp 263 3375 44396
intro 44397
dne 44398
mp 255 44394 44399
intro 44400
mp 264 44401 3375
intro 44402
intro 44403
gen 44404
gen 44405
gen 44406
gen 44407
mp 282 44225 44408
intro 44409
s 44235
+ 44411 1
= 44412 44235
imp 44413 89
all 44414
imp 44415 89
spec 186 237 3375
+ 44248 1
= 44418 44235
imp 44419 89
all 44420
imp 44421 89
= 44412 44248
imp 44423 89
all 44424
imp 44425 89
+ 33503 230
s 44427
+ 44428 1
+ 43048 132
= 44429 44430
imp 44431 89
all 44432
imp 44433 89
+ 44430 1
= 44435 5
imp 44436 89
all 44437
imp 44438 89
= 44429 5
imp 44440 89
all 44441
imp 44442 89
imp 44439 44443
imp 44434 44444
* 561 132
+ 44446 353
s 44447
+ 44448 1
= 44449 17
imp 44450 89
all 44451
imp 44452 89
= 44449 5
imp 44454 89
all 44455
imp 44456 89
imp 113 44457
imp 44453 44458
all 44459
s 237
spec 130 44461 3375
spec 44460 240 44462
spec 44445 237 44463
+ 31251 231
+ 44465 1
= 44466 44248
imp 44467 89
all 44468
imp 44469 89
= 44412 44465
imp 44471 89
all 44472
imp 44473 89
+ 33503 699
= 44429 44475
imp 44476 89
all 44477
imp 44478 89
+ 44475 1
= 44480 5
imp 44481 89
all 44482
imp 44483 89
imp 44484 44443
imp 44479 44485
spec 44460 43897 44462
spec 44486 240 44487
+ 31251 228
+ 44489 1
= 44490 44465
imp 44491 89
all 44492
imp 44493 89
= 44412 44489
imp 44495 89
all 44496
imp 44497 89
+ 33503 231
= 44429 44499
imp 44500 89
all 44501
imp 44502 89
+ 44499 1
= 44504 5
imp 44505 89
all 44506
imp 44507 89
imp 44508 44443
imp 44503 44509
+ 236 251
spec 44460 44511 44462
spec 44510 43897 44512
= 44461 44511
= 44411 1
imp 44515 44443
spec 115 44461 3375
spec 44516 44511 44517
= 1 44489
addS 236 117
law 44520
refl 44511
law 44522
subst 44519 44511 44461 44521 44523
mp 44514 44518 44524
mp 44498 44513 44525
+ 31251 1
= 44527 31251
imp 44528 89
all 44529
imp 44530 89
+ 33503 1
= 44532 33503
imp 44533 89
all 44534
imp 44535 89
+ 33503 5
= 44504 44537
imp 44538 89
all 44539
imp 44540 89
imp 41666 44541
imp 44536 44542
+ 44446 1
= 44544 44446
imp 44545 89
all 44546
imp 44547 89
+ 44446 17
+ 44549 1
+ 44446 5
= 44550 44551
imp 44552 89
all 44553
imp 44554 89
imp 113 44555
imp 44548 44556
all 44557
* 1885 230
+ 44559 1
= 44560 117
imp 44561 89
all 44562
imp 44563 89
+ 44559 17
+ 44565 1
= 44566 140
imp 44567 89
all 44568
imp 44569 89
imp 113 44570
imp 44564 44571
all 44572
all 44573
spec 149 236 3375
spec 44574 236 44575
spec 44558 251 44576
spec 44543 228 44577
spec 97 236 3375
mp 44531 44578 44579
mp 235 44580 3375
mp 44494 44526 44581
mp 44474 44488 44582
+ 2241 1
= 44584 44248
imp 44585 89
all 44586
imp 44587 89
= 44466 2241
imp 44589 89
all 44590
imp 44591 89
= 44480 43048
imp 44593 89
all 44594
imp 44595 89
+ 43048 1
= 44597 5
imp 44598 89
all 44599
imp 44600 89
imp 44601 44484
imp 44596 44602
+ 44446 561
+ 44604 1
= 44605 17
imp 44606 89
all 44607
imp 44608 89
= 44605 5
imp 44610 89
all 44611
imp 44612 89
imp 113 44613
imp 44609 44614
all 44615
spec 130 43897 3375
spec 44616 239 44617
spec 44603 240 44618
* 231 173
+ 44620 1
= 44621 2241
imp 44622 89
all 44623
imp 44624 89
= 44466 44620
imp 44626 89
all 44627
imp 44628 89
* 699 251
= 44480 44630
imp 44631 89
all 44632
imp 44633 89
+ 44630 1
= 44635 5
imp 44636 89
all 44637
imp 44638 89
imp 44639 44484
imp 44634 44640
spec 44616 43893 44617
spec 44641 239 44642
= 43897 43893
= 44465 1
imp 44645 44484
spec 115 43897 3375
spec 44646 43893 44647
= 1 44620
mulS 228 5
law 44650
refl 43893
law 44652
subst 44649 43893 43897 44651 44653
mp 44644 44648 44654
mp 44629 44643 44655
= 44635 700
imp 44657 89
all 44658
imp 44659 89
imp 26796 44660
imp 33502 44661
* 561 17
+ 44663 1
= 44664 2690
imp 44665 89
all 44666
imp 44667 89
imp 113 44668
imp 43106 44669
all 44670
= 1886 117
imp 44672 89
all 44673
imp 44674 89
* 1885 17
+ 44676 1
= 44677 153
imp 44678 89
all 44679
imp 44680 89
imp 113 44681
imp 44675 44682
all 44683
all 44684
spec 162 228 3375
spec 44685 228 44686
spec 44671 6 44687
spec 44662 1 44688
mp 33498 44689 33536
mp 191 44690 3375
mp 44625 44656 44691
mp 44592 44619 44692
= 240 240
spec 44586 17 3375
mp 44694 44695 44354
intro 44696
mp 44588 44693 44697
mp 44470 44583 44698
mp 44426 44464 44699
= 240 237
= 44248 1
imp 44702 44439
spec 115 240 3375
spec 44703 237 44704
= 1 44235
refl 237
law 44707
subst 44706 237 230 3375 44708
subst 44702 230 237 44709 3375
mp 44701 44705 44710
mp 44422 44700 44711
mp 44416 44417 44712
intro 44713
imp 209 89
spec 226 1 3375
spec 225 5 44716
mp 44715 44717 3375
mp 191 44714 44718
intro 44719
dne 44720
intro 44721
intro 44722
intro 44723
gen 44724
gen 44725
gen 44726
gen 44727
gen 44728
gen 44729
mp 250 44410 44730
intro 44731
imp 16961 89
spec 214 5 29884
mp 209 44734 36910
spec 37094 1 37095
subst 16961 1 5 3375 16969
mp 109 44736 44737
mp 113 3375 44738
intro 44739
mp 44733 44735 44740
intro 44741
gen 44742
gen 44743
mp 227 44732 44744
intro 44745
spec 26809 1 26810
spec 29656 5 44747
spec 27162 1 27163
mp 113 44749 3375
mp 192 44750 3375
mp 191 44748 44751
mp 209 44752 3375
mp 26787 26788 44753
intro 44754
dne 44755
intro 44756
intro 44757
gen 44758
gen 44759
mp 220 44746 44760
intro 44761
mp 197 41871 3375
= 229 117
imp 44764 89
all 44765
imp 44766 89
spec 44765 1 3375
+ 228 5
= 44769 1
= 1 138
refl 140
law 44772
subst 44771 140 17 3375 44773
subst 994 17 140 44774 9514
= 44769 133
+ 51 26562
+ 117 198
+ 132 6
= 1 44779
= 44779 1
+ 132 3985
= 44782 1
+ 51 19668
= 44784 352
spec 19707 1 19708
refl 40750
law 44787
subst 44785 118 26562 44786 44788
+ 132 352
+ 51 133
= 44790 44791
spec 19720 51 19721
spec 44792 1 44793
subst 44783 40750 44777 44789 44794
= 44779 133
refl 44778
law 44797
subst 44796 198 352 30654 44798
subst 44781 40749 44777 44795 44799
subst 44780 44778 44777 44800 44798
+ 22189 1
+ 28213 5
= 44803 1
+ 28213 1
= 44805 44791
spec 3989 117 3990
spec 44806 1 44807
subst 44804 40750 44777 44789 44808
= 44769 13
refl 358
law 44811
subst 44810 251 22189 29063 44812
subst 44770 44802 44777 44809 44813
subst 44770 44777 44778 44801 44814
subst 44776 198 5 31399 44815
subst 44770 140 17 44775 44816
mp 29651 44768 44817
intro 44818
mp 44767 3375 44819
intro 44820
gen 44821
mp 201 44763 44822
intro 44823
dne 44824
mp 29654 3375 44825
intro 44826
= 117 118
subst 44828 0 1 32994 36171
subst 25475 25 5 3375 44829
mp 37 3375 44830
intro 44831
dne 44832
mp 29654 3375 44833
intro 44834
mp 197 44827 44835
intro 44836
dne 44837
mp 29654 3375 44838
intro 44839
gen 44840
mp 112 3375 44841
intro 44842
dne 44843
intro 44844
intro 44845
gen 44846
gen 44847
mp 216 44762 44848
intro 44849
imp 191 89
= 8 173
imp 44852 89
all 44853
imp 44854 89
imp 44851 44855
all 44856
imp 211 44857
all 44858
imp 102 89
imp 44860 1720
all 44861
ind 211
mp 102 3375 29662
intro 44864
dne 44865
intro 44866
gen 44867
mp 44862 44863 44868
= 25 251
imp 44870 89
all 44871
imp 44872 89
spec 180 1 3375
spec 179 17 44874
imp 32233 2384
spec 44876 1 3375
imp 2544 41482
spec 180 17 3375
spec 44878 1 44879
mp 126 44880 3375
subst 26806 198 5 31399 44881
mp 29654 3375 44882
intro 44883
mp 2355 44877 44884
mp 2347 44875 44885
subst 32229 198 5 31399 44886
mp 44873 3375 44887
intro 44888
gen 44889
mp 201 44763 44890
intro 44891
dne 44892
mp 44855 3375 44893
intro 44894
spec 102 6 3375
subst 32162 0 1 32994 44896
mp 44855 3375 44897
intro 44898
mp 197 44895 44899
intro 44900
dne 44901
intro 44902
gen 44903
intro 44904
gen 44905
mp 44859 44869 44906
mp 212 44850 44907
intro 44908
= 198 0
imp 44910 89
= 6 198
imp 44912 89
all 44913
imp 44914 89
imp 44911 44915
imp 203 44916
all 44917
imp 41730 89
= 0 198
imp 44920 89
all 44921
imp 44922 89
imp 44919 44923
ind 203
mp 41730 3375 32893
intro 44926
dne 44927
intro 44928
mp 44924 44925 44929
= 198 198
spec 44913 1 3375
refl 198
law 44933
mp 44931 44932 44934
intro 44935
intro 44936
intro 44937
gen 44938
mp 44918 44930 44939
mp 204 44909 44940
intro 44941
mp 191 44748 3375
spec 115 1 3375
spec 114 5 44944
subst 1020 5 1 3375 4267
mp 16961 44945 44946
mp 209 44943 44947
mp 26787 26788 44948
intro 44949
intro 44950
gen 44951
gen 44952
mp 195 44942 44953
intro 44954
nz 1
law 44956
+ 5 198
= 44958 16833
+ 1 6
= 44960 30640
= 6 0
imp 44961 44962
+ 1 173
= 44964 13
= 173 5
imp 44965 44966
all 44967
spec 46 198 3375
spec 44968 0 44969
spec 44963 5 44970
+ 17 6
= 44972 1
subst 30590 5 16833 36287 3375
+ 17 3985
= 44975 1
+ 17 352
= 44977 30599
spec 28314 51 28315
spec 44978 1 44979
subst 44976 3987 30587 30597 44980
= 44972 25
refl 44958
law 44983
subst 44982 198 352 30654 44984
subst 44973 29510 30587 44981 44985
subst 44973 30587 7 30629 44986
subst 44973 7 16833 44974 44987
mp 44959 44971 44988
mp 44910 44957 44989
mp 89 3375 44990
intro 44991
gen 44992
mp 184 3375 44993
intro 44994
dne 44995
intro 44996
gen 44997
mp 187 44955 44998
intro 44999
spec 32446 1 3375
+ 251 5
= 45002 198
subst 1020 5 25 36146 4267
= 45002 1
+ 51 42
s 25
s 140
= 1 45008
= 45008 1
+ 42 51
+ 1790 51
= 45012 1
+ 1 22169
spec 29511 17 29513
+ 1 30608
+ 5 29045
= 45017 8
refl 45016
law 45019
subst 45018 30608 22169 31014 45020
= 35932 28312
spec 22 17 28024
spec 45022 51 45023
subst 45013 45016 45014 45021 45024
subst 45013 45014 45006 45015 45025
s 42
= 1 45012
+ 42 0
s 45029
+ 1790 0
s 45031
= 45032 198
add0 42
law 45034
refl 45030
law 45036
subst 45033 45029 42 45035 45037
addS 42 0
law 45039
subst 45013 45030 45027 45038 45040
refl 45011
law 45042
subst 45028 45011 45027 45041 45043
= 45008 198
refl 45007
law 45046
subst 45045 25 42 35869 45047
subst 45010 45027 45011 45044 45048
subst 45010 45011 45006 45026 45049
subst 45009 45007 45006 45050 45047
+ 22189 5
= 45052 1
+ 51 140
= 45054 352
refl 30599
law 45056
subst 45055 25 42 35869 45057
= 44802 40750
spec 3989 17 3990
spec 45059 1 45060
subst 45053 30599 45006 45058 45061
= 45002 13
refl 174
law 45064
subst 45063 173 22169 31029 45065
subst 45005 30598 45006 45062 45066
subst 45005 45006 45007 45051 45067
subst 45003 25 5 45004 45068
mp 175 45001 45069
intro 45070
mp 32448 3375 45071
intro 45072
gen 45073
mp 112 3375 45074
intro 45075
dne 45076
intro 45077
gen 45078
gen 45079
mp 181 45000 45080
intro 45081
spec 135 1 3375
+ 118 5
= 45084 18
= 28769 118
= 19668 117
imp 45086 45087
= 26227 8
= 26226 5
imp 45089 45090
all 45091
spec 40 118 3375
spec 45092 17 45093
spec 45088 5 45094
+ 19668 17
= 45096 1
+ 1 1790
+ 138 5
= 1 45099
= 45099 1
+ 852 5
= 45102 1
+ 5 26562
spec 32 117 28330
+ 17 19668
= 45106 25
refl 28312
law 45108
subst 45107 118 26562 44786 45109
+ 17 133
= 35941 45111
spec 27981 117 27982
spec 45112 1 45113
subst 45103 28312 45104 45110 45114
subst 45103 45104 45098 45105 45115
= 45099 13
refl 164
law 45118
subst 45117 140 1790 42587 45119
subst 45101 35932 45098 45116 45120
subst 45100 164 45098 45121 45119
+ 26562 5
+ 35840 17
= 45124 1
+ 1 140
+ 5 138
= 45127 8
refl 45126
law 45129
subst 45128 140 1790 42587 45130
+ 35840 1
= 45132 28475
spec 22 117 28024
spec 45133 5 45134
subst 45125 45126 45098 45131 45135
= 45096 42
refl 45084
law 45138
subst 45137 118 26562 44786 45139
subst 45097 45123 45098 45136 45140
subst 45097 45098 164 45122 45141
subst 45097 164 18 3375 45142
mp 45085 45095 45143
mp 119 45083 45144
intro 45145
mp 137 3375 45146
intro 45147
gen 45148
mp 167 3375 45149
intro 45150
dne 45151
intro 45152
gen 45153
gen 45154
gen 45155
mp 172 45082 45156
intro 45157
+ 1148 1
= 45159 151
imp 45160 89
all 45161
imp 45162 89
+ 7659 1
= 45164 1148
imp 45165 89
all 45166
imp 45167 89
+ 28683 771
+ 1148 45169
= 45170 151
spec 45166 45169 3375
+ 1132 64
+ 7659 45173
= 45174 2268
= 1 16716
refl 2468
law 45177
subst 45176 2468 132 3375 45178
subst 25254 132 2468 45179 25256
* 16716 5
+ 1132 45181
+ 7659 45182
* 16716 1
= 45183 45184
= 1 19668
refl 118
law 45187
subst 45186 118 17 3375 45188
subst 994 17 118 45189 9514
= 45183 1
+ 28683 28816
+ 15288 45192
+ 64 45193
* 2468 118
* 16716 19668
= 1 45196
= 45196 1
* 35847 26562
+ 17 353
* 45200 35840
= 45201 1
+ 64 28683
+ 15288 28816
+ 45203 45204
+ 28705 1132
+ 2132 7660
+ 45206 45207
= 45208 1
+ 28683 45204
+ 64 45210
+ 1132 45207
+ 28705 45212
= 45213 28721
+ 1132 27951
+ 2132 30038
= 45215 45216
spec 31073 15288 31074
spec 45217 28816 45218
refl 45211
law 45220
subst 45214 45210 45193 45219 45221
+ 45206 1
+ 28705 30038
= 45223 45224
spec 28836 28683 28837
spec 45225 45204 45226
subst 45209 45211 45194 45222 45227
* 5 26562
* 230 26562
+ 45229 45230
* 17 35840
* 353 35840
+ 45232 45233
= 45234 1
+ 45203 45230
+ 45206 45233
= 45237 45223
= 45233 1
+ 746 1148
+ 868 7659
= 45241 1
+ 15288 1148
+ 2132 7659
= 45244 27951
spec 28539 117 28540
refl 45243
law 45247
subst 45245 1148 28816 45246 45248
+ 1 7659
= 45241 45250
refl 45240
law 45252
subst 45251 746 15288 28541 45253
subst 45242 45243 45204 45249 45254
* 353 8
+ 868 363
= 45256 45257
spec 36960 1 36961
spec 45258 117 45259
subst 45239 45240 45204 45255 45260
refl 45236
law 45262
subst 45238 45230 45204 45261 45263
+ 1 45233
= 45234 45265
= 45232 1
+ 59 28683
+ 69 1132
= 45269 30898
refl 45268
law 45271
subst 45270 59 64 30093 45272
spec 28090 1 28091
spec 72 117 45274
subst 45267 45268 45203 45273 45275
refl 45231
law 45277
subst 45266 45229 45203 45276 45278
subst 45235 45236 45205 45264 45279
* 45200 1
+ 70 363
= 45281 45282
* 140 1
+ 493 59
= 45284 45285
all 45286
spec 80 5 3375
spec 45287 230 45288
spec 45283 26562 45289
subst 45202 45231 45205 45280 45290
subst 45202 45205 45194 45228 45291
* 35847 118
* 45200 19668
= 45294 45281
refl 45293
law 45296
subst 45295 118 26562 44786 45297
* 1 19668
= 45196 45299
spec 6104 5 6105
refl 45195
law 45302
subst 45300 2468 35847 45301 45303
subst 45198 45293 45199 45298 45304
subst 45198 45199 45194 45292 45305
subst 45197 45195 45194 45306 45303
+ 15288 28683
+ 64 45308
+ 28816 45309
+ 2132 1132
+ 28705 45311
+ 7660 45312
= 45313 1
+ 28816 45308
+ 64 45315
+ 7660 45311
+ 28705 45317
= 45318 28721
= 45317 1
+ 28816 28683
+ 15288 45321
+ 7660 1132
+ 2132 45323
= 45324 27951
+ 7660 1
+ 1 7660
= 45326 45327
spec 15 28816 3375
spec 45328 28683 45329
refl 45322
law 45331
subst 45325 45321 45192 45330 45332
+ 7660 27951
+ 2132 45326
= 45334 45335
* 230 398
+ 45337 8
+ 45337 1
+ 5 45339
= 45338 45340
all 45341
spec 34 28816 3375
spec 45342 15288 45343
spec 45336 28683 45344
subst 45320 45322 45193 45333 45345
refl 45316
law 45347
subst 45319 45315 45193 45346 45348
+ 7660 28721
+ 28705 45326
= 45350 45351
spec 45342 64 45343
spec 45352 45308 45353
subst 45314 45316 45194 45349 45354
+ 28683 21486
+ 28816 45356
+ 7660 45182
= 45358 45326
= 45182 1
+ 64 15288
+ 28683 45361
+ 28705 2132
+ 1132 45363
= 45364 1
+ 28683 15288
+ 64 45366
+ 1132 2132
+ 28705 45368
= 45369 28721
spec 30899 15288 30900
refl 45367
law 45372
subst 45370 45366 45308 45371 45373
+ 1132 28721
= 45375 45224
spec 31073 64 31074
spec 45376 15288 45377
subst 45365 45367 45309 45374 45378
= 45182 30038
= 45181 1
* 35847 1
* 45200 5
= 45383 1
+ 59 746
+ 69 868
= 45386 1
+ 64 746
+ 28705 868
= 45389 28721
refl 45388
law 45391
subst 45390 746 15288 28541 45392
= 45386 28545
refl 45385
law 45395
subst 45394 59 64 30093 45396
subst 45387 45388 45361 45393 45397
spec 45283 1 45289
subst 45384 45385 45361 45398 45399
= 45181 64
refl 21486
law 45402
subst 45401 2468 35847 45301 45403
subst 45381 45382 45361 45400 45404
refl 45356
law 45406
subst 45380 21486 45361 45405 45407
subst 45360 45362 45309 45379 45408
refl 45357
law 45410
subst 45359 45356 45309 45409 45411
+ 1 45182
= 45183 45413
+ 1148 45356
refl 45415
law 45416
subst 45414 1148 28816 45246 45417
subst 45191 45357 45310 45412 45418
subst 45191 45310 45194 45355 45419
subst 45191 45194 45195 45307 45420
subst 45185 118 17 45190 45421
subst 45175 2468 132 45180 45422
mp 45171 45172 45423
intro 45424
mp 45168 3375 45425
intro 45426
gen 45427
mp 121 3375 45428
intro 45429
dne 45430
mp 45163 3375 45431
intro 45432
gen 45433
mp 136 3375 45434
intro 45435
dne 45436
intro 45437
intro 45438
gen 45439
gen 45440
gen 45441
gen 45442
mp 163 45158 45443
intro 45444
+ 887 1
= 45446 138
imp 45447 89
all 45448
imp 45449 89
+ 41893 1
= 45451 887
imp 45452 89
all 45453
imp 45454 89
+ 887 8
= 45456 138
spec 45453 8 3375
+ 41893 18
= 45459 26562
= 45459 36058
= 45459 1
+ 5 36444
+ 1 45463
+ 2468 118
+ 16716 19668
= 1 45466
= 45466 1
+ 35847 26562
+ 45200 35840
= 45470 1
+ 1 36444
+ 5 45472
spec 32 36444 28330
+ 230 26562
+ 5 45475
+ 353 35840
+ 17 45477
= 45478 25
= 45477 1
+ 1 887
+ 5 41893
= 45482 8
spec 6104 117 6105
refl 45481
law 45485
subst 45483 887 36444 45484 45486
spec 6083 1 6084
spec 42274 117 45488
subst 45480 45481 45472 45487 45489
refl 45476
law 45491
subst 45479 45475 45472 45490 45492
+ 45200 1
+ 17 6029
= 45494 45495
spec 27981 230 27982
spec 45496 26562 45497
subst 45471 45476 45473 45493 45498
subst 45471 45473 45464 45474 45499
+ 35847 118
+ 45200 19668
= 45502 45494
refl 45501
law 45504
subst 45503 118 26562 44786 45505
+ 1 19668
= 45466 45507
refl 45465
law 45509
subst 45508 2468 35847 45301 45510
subst 45468 45501 45469 45506 45511
subst 45468 45469 45464 45500 45512
subst 45467 45465 45464 45513 45510
+ 36444 13
+ 42018 28033
= 45516 1
+ 1 35847
+ 117 45518
+ 5 45200
+ 132 45520
= 45521 1
+ 117 35847
+ 1 45523
+ 132 45200
+ 5 45525
= 45526 8
+ 132 25
= 45528 45111
spec 19720 5 19721
spec 45529 230 45530
refl 45524
law 45532
subst 45527 45523 45463 45531 45533
spec 28476 35847 28477
subst 45522 45524 45464 45534 45535
+ 230 13
+ 117 45537
+ 353 28033
+ 132 45539
= 45540 133
= 45539 1
+ 1 2468
+ 5 16716
= 45544 8
refl 45543
law 45546
subst 45545 2468 35847 45301 45547
spec 42274 5 45488
subst 45542 45543 45518 45548 45549
refl 45538
law 45551
subst 45541 45537 45518 45550 45552
+ 42018 1
+ 132 6029
= 45554 45555
spec 21639 230 21640
spec 45556 13 45557
subst 45517 45538 45519 45553 45558
subst 45517 45519 45464 45536 45559
+ 36444 8
+ 42018 18
= 45562 45554
refl 45561
law 45564
subst 45563 8 13 28272 45565
+ 1 18
= 45459 45567
refl 45456
law 45569
subst 45568 887 36444 45484 45570
subst 45462 45561 45515 45566 45571
subst 45462 45515 45464 45560 45572
subst 45462 45464 45465 45514 45573
subst 45461 118 17 45190 45574
subst 45460 2468 132 45180 45575
mp 45457 45458 45576
intro 45577
mp 45455 3375 45578
intro 45579
gen 45580
mp 121 3375 45581
intro 45582
dne 45583
mp 45450 3375 45584
intro 45585
gen 45586
mp 136 3375 45587
intro 45588
dne 45589
intro 45590
intro 45591
gen 45592
gen 45593
gen 45594
gen 45595
mp 150 45445 45596
intro 45597
= 28474 17
spec 37117 8 3375
+ 230 18
= 45601 1
= 45601 13
= 1 26226
subst 45604 19668 117 3375 26375
subst 9540 117 19668 45605 9548
+ 1 35840
+ 26226 5
= 1 45608
= 45608 1
+ 26559 5
= 45611 1
+ 5 19706
spec 32 132 28330
+ 17 2468
= 45615 25
spec 28237 1 28238
refl 28475
law 45618
subst 45616 133 19706 45617 45619
+ 17 19717
= 35953 45621
spec 27981 132 27982
spec 45622 1 45623
subst 45612 28475 45613 45620 45624
subst 45612 45613 45607 45614 45625
= 45608 13
spec 28237 5 28238
refl 28769
law 45629
subst 45627 19668 35840 45628 45630
subst 45610 45132 45607 45626 45631
subst 45609 28769 45607 45632 45630
+ 132 13
+ 230 28033
= 45635 1
+ 5 26226
= 45637 8
refl 45507
law 45639
subst 45638 19668 35840 45628 45640
spec 42275 1 42276
spec 19719 5 45642
subst 45636 45507 45607 45641 45643
= 45601 19717
refl 28474
law 45646
subst 45645 8 13 28272 45647
subst 45602 45634 45607 45644 45648
subst 45602 45607 28769 45633 45649
subst 45603 19668 117 45606 45650
subst 45602 118 17 45190 45651
mp 45599 45600 45652
intro 45653
mp 37119 3375 45654
intro 45655
gen 45656
mp 121 3375 45657
intro 45658
dne 45659
mp 27565 3375 45660
intro 45661
gen 45662
mp 121 3375 45663
intro 45664
dne 45665
intro 45666
intro 45667
gen 45668
gen 45669
gen 45670
mp 131 45598 45671
intro 45672
= 16833 1
spec 111 0 3375
= 30612 1
subst 45676 5 1 3375 16835
mp 45674 45675 45677
intro 45678
intro 45679
gen 45680
gen 45681
mp 116 45673 45682
intro 45683
= 30635 198
spec 105 51 3375
= 1 6
subst 45687 198 352 30654 44934
subst 30639 352 198 45688 30637
mp 45685 45686 45689
intro 45690
gen 45691
mp 108 45684 45692
intro 45693
spec 100 1 3375
mp 3 45695 16900
intro 45696
gen 45697
mp 103 45694 45698
intro 45699
= 30640 1
spec 95 0 3375
mp 45701 45702 30644
intro 45703
gen 45704
mp 98 45700 45705
intro 45706
= 4290 0
spec 90 0 3375
mp 45708 45709 16844
intro 45710
gen 45711
mp 93 45707 45712
intro 45713
* 69 198
* 5 198
* 17 45716
= 45715 45717
imp 84 45718
all 45719
* 59 0
* 5 4290
= 45721 45722
ind 84
* 69 0
= 45725 1
= 2771 70
= 1 16829
refl 4290
law 45729
subst 45728 4290 0 16844 45730
refl 16829
law 45732
subst 45727 0 4290 45731 45733
= 1 2771
subst 45735 16829 0 16911 45733
subst 32885 16829 45722 45734 45736
mul0 59
law 45738
subst 45726 0 45722 45737 45739
mp 45723 45724 45740
* 930 6
= 45742 1
+ 82 69
* 930 5
+ 45745 930
= 45746 1
+ 83 69
+ 31322 930
= 45749 1
+ 59 5
* 17 45751
+ 69 17
* 117 45753
= 45754 493
* 17 6
= 1 45756
mulS 5 1
law 45758
refl 45716
law 45760
subst 45757 45716 45751 45759 45761
refl 45752
law 45763
subst 45755 45751 45716 45762 45764
= 1 45754
* 117 910
+ 31322 493
= 45767 45768
spec 19652 59 19653
spec 45769 5 45770
subst 45766 45752 45748 45771 45764
subst 45750 45752 45717 45765 45772
= 45746 30392
refl 45744
law 45775
subst 45774 82 83 3375 45776
subst 45747 45748 45717 45773 45777
mulS 69 1
law 45779
subst 45743 45744 45717 45778 45780
intro 45781
gen 45782
mp 45720 45741 45783
gen 45784
gen 45785
mp 87 45714 45786
intro 45787
* 838 5
= 45789 1
* 1 18
* 5 838
= 45792 1
+ 30006 64
+ 28683 28705
= 45795 1
+ 70 64
+ 153 28705
= 45798 37016
spec 66 1 3375
spec 65 5 45800
refl 45797
law 45802
subst 45799 64 59 45801 45803
+ 1 28705
= 45795 45805
spec 65 17 45800
refl 45794
law 45808
subst 45806 30006 70 45807 45809
subst 45796 45797 77 45804 45810
* 5 118
+ 28683 59
= 45812 45813
spec 73 17 28126
spec 45814 5 45815
subst 45793 45794 77 45811 45816
* 838 1
* 1 838
= 45818 45819
spec 66 18 3375
spec 45820 1 45821
subst 45790 45791 77 45817 45822
gen 45823
gen 45824
gen 45825
mp 81 45788 45826
intro 45827
* 17 44958
* 17 198
+ 69 45830
= 45829 45831
imp 72 45832
all 45833
* 5 30640
+ 59 16829
= 45835 45836
ind 72
* 17 16833
= 45839 1
= 69 1
+ 59 0
+ 69 0
= 45843 910
refl 45842
law 45845
subst 45844 0 16829 45736 45846
= 1 45843
add0 59
law 45849
subst 45848 45842 59 45850 45846
subst 45841 45842 45836 45847 45851
= 45839 70
refl 45835
law 45854
subst 45853 30640 1 30644 45855
subst 45840 59 45836 45852 45856
mp 45837 45838 45857
* 117 44972
= 45859 1
* 17 9
s 18
* 117 45862
= 45863 1
+ 68 17
* 117 18
+ 45866 117
= 45867 1
+ 71 17
+ 930 153
+ 45870 117
= 45871 1
+ 70 17
+ 69 45873
+ 153 117
+ 930 45875
= 45876 931
* 117 6
= 1 45878
mulS 17 1
law 45880
refl 45830
law 45882
subst 45879 45830 45873 45881 45883
refl 45874
law 45885
subst 45877 45873 45830 45884 45886
+ 45870 1
+ 930 37016
= 45888 45889
+ 41294 1
+ 966 8
= 45891 45892
all 45893
spec 23 69 3375
spec 45894 70 45895
spec 45890 17 45896
subst 45872 45874 45831 45887 45897
= 45867 26562
refl 45865
law 45900
subst 45899 68 71 3375 45901
subst 45868 45869 45831 45898 45902
mulS 17 8
law 45904
subst 45864 45865 45831 45903 45905
= 45859 493
addS 5 1
law 45908
refl 45829
law 45910
subst 45907 44958 9 45909 45911
subst 45860 45861 45831 45906 45912
intro 45913
gen 45914
mp 45834 45858 45915
gen 45916
gen 45917
mp 75 45828 45918
intro 45919
= 45716 43651
imp 65 45921
all 45922
= 4290 48
ind 65
= 16829 1
= 1 41240
spec 49 1 3375
refl 48
law 45929
subst 45927 48 0 45928 45930
subst 45926 0 48 45931 16844
mp 45924 45925 45932
= 45756 1
= 45753 1
+ 64 5
* 6 17
= 1 45937
spec 62 1 3375
spec 61 5 45939
refl 43651
law 45941
subst 45938 43651 45936 45940 45942
= 45753 42
refl 45751
law 45945
subst 45944 59 64 3375 45946
subst 45935 45936 43651 45943 45947
subst 45934 45751 43651 45948 45759
intro 45949
gen 45950
mp 45923 45933 45951
gen 45952
mp 67 45920 45953
intro 45954
* 6 198
+ 45716 198
= 45956 45957
imp 61 45958
all 45959
+ 4290 0
= 43779 45961
ind 61
= 43783 1
+ 16829 0
= 1 45965
add0 4290
law 45967
refl 45961
law 45969
subst 45966 45961 4290 45968 45970
subst 32885 4290 45961 45971 45731
subst 45964 0 45961 45972 43787
mp 45962 45963 45973
* 173 6
= 45975 1
+ 30863 173
= 45977 1
+ 60 6
+ 69 5
+ 45980 173
= 45981 1
+ 60 5
s 45983
+ 45980 17
s 45985
= 45986 1
+ 45751 1
s 45988
+ 45753 5
s 45990
= 45991 1
+ 45751 198
+ 45753 6
= 45994 44960
refl 45993
law 45996
subst 45995 45751 45716 45762 45997
= 1 45994
addS 45751 1
law 46000
subst 45999 45993 45989 46001 45997
subst 45992 45993 45957 45998 46002
= 45986 198
+ 45980 1
+ 910 5
= 46005 46006
+ 2451 1
+ 931 5
= 46008 46009
all 46010
spec 29 59 3375
spec 46011 1 46012
spec 46007 5 46013
refl 45984
law 46015
subst 46004 45983 45988 46014 46016
subst 45987 45989 45957 46003 46017
addS 60 5
law 46019
subst 45982 45984 45957 46018 46020
= 45977 44964
subst 46022 58 60 3375 43909
subst 45978 45979 45957 46021 46023
mulS 6 1
law 46025
subst 45976 43907 45957 46024 46026
intro 46027
gen 46028
mp 45960 45974 46029
gen 46030
mp 63 45955 46031
intro 46032
* 51 198
= 46034 198
imp 56 46035
all 46036
* 51 0
= 46038 0
ind 56
mul0 51
law 46041
mp 46039 46040 46042
* 51 6
= 46044 1
+ 55 51
+ 376 51
= 46047 1
+ 55 0
s 46049
+ 376 0
s 46051
= 46052 1
s 55
= 377 198
refl 46054
law 46056
subst 46055 55 1 3375 46057
= 46052 198
add0 55
law 46060
refl 46050
law 46062
subst 46059 46049 55 46061 46063
subst 46053 46054 198 46058 46064
addS 55 0
law 46066
subst 46048 46050 198 46065 46067
mulS 51 1
law 46069
subst 46045 46046 198 46068 46070
intro 46071
gen 46072
mp 46037 46043 46073
mp 57 46033 46074
intro 46075
= 16826 1
+ 4290 1
+ 16829 5
= 46079 1
= 46079 13
refl 46078
law 46082
subst 46081 4290 0 16844 46083
subst 46080 2 1 16900 46084
mulS 1 0
law 46086
subst 46077 46078 1 46085 46087
gen 46088
mp 54 46076 46089
intro 46090
* 0 198
= 46092 0
imp 49 46093
all 46094
= 16972 0
ind 49
mp 46096 46097 17006
* 0 6
= 46099 1
+ 48 0
+ 41240 0
= 46102 1
add0 48
law 46104
subst 46103 48 0 3375 46105
mulS 0 1
law 46107
subst 46100 46101 0 46106 46108
intro 46109
gen 46110
mp 46095 46098 46111
mp 50 46091 46112
intro 46113
= 118 25
imp 46115 44228
= 133 8
imp 46117 41308
all 46118
spec 40 17 3375
spec 46119 5 46120
spec 46116 1 46121
= 1790 1
spec 14 5 30636
subst 46123 13 8 46124 3375
subst 36153 42 8 46125 35869
mp 36 46122 46126
intro 46127
gen 46128
gen 46129
gen 46130
mp 47 46114 46131
intro 46132
+ 17 198
= 46134 44958
imp 46135 37
imp 38 46136
all 46137
= 16833 30640
imp 46139 109
ind 38
subst 45676 30640 1 30644 3375
subst 982 16833 1 46142 36287
intro 46143
mp 46140 46141 46144
= 45007 9
inj 25 8
law 46147
+ 117 6
= 46149 1
subst 46150 44958 9 45909 3375
= 1 46149
addS 17 1
law 46153
refl 46134
law 46155
subst 46152 46134 45007 46154 46156
subst 45010 46134 9 46151 46157
mp 46146 46148 46158
mp 36 3375 46159
intro 46160
intro 46161
gen 46162
mp 46138 46145 46163
gen 46164
gen 46165
mp 41 46133 46166
intro 46167
+ 117 18
= 46169 1
+ 838 5
= 46171 1
+ 28033 1
= 1780 28748
spec 27981 17 27982
spec 46174 1 46175
= 46171 13
refl 19
law 46178
subst 46177 18 28033 35918 46179
subst 46172 46173 31 46176 46180
= 1 46171
+ 838 1
= 46183 28747
spec 28771 5 28772
spec 46184 1 46185
subst 46182 19 20 46186 46179
subst 46170 19 31 46181 46187
gen 46188
gen 46189
gen 46190
mp 35 46168 46191
intro 46192
+ 17 13
+ 140 17
= 1 46195
spec 28771 1 28772
spec 27980 5 46197
refl 26
law 46199
subst 46196 26 46194 46198 46200
= 46169 118
refl 20
law 46203
subst 46202 8 13 28272 46204
subst 46170 46194 26 46201 46205
subst 46172 20 26 46206 46186
gen 46207
gen 46208
gen 46209
mp 30 46193 46210
intro 46211
+ 18 198
+ 17 44958
= 46213 46214
imp 21 46215
all 46216
+ 8 0
+ 5 30640
= 46218 46219
ind 21
+ 18 0
= 46222 1
= 18 25
= 1 16833
refl 30640
law 46226
subst 46225 30640 1 30644 46227
subst 46224 1 30640 46228 36289
add0 8
law 46230
subst 46223 8 46219 46229 46231
mp 46220 46221 46232
+ 838 6
= 46234 1
s 19
s 46171
= 46237 1
s 20
s 46169
= 46240 1
+ 17 9
+ 117 45862
= 46243 118
= 1 44972
subst 46245 44958 9 45909 44984
refl 46242
law 46247
subst 46244 9 44958 46246 46248
= 1 46243
addS 17 8
law 46251
subst 46250 46242 46239 46252 46248
subst 46241 46242 46214 46249 46253
= 46237 198
refl 46236
law 46256
subst 46255 19 20 3375 46257
subst 46238 46239 46214 46254 46258
addS 18 1
law 46260
subst 46235 46236 46214 46259 46261
intro 46262
gen 46263
mp 46217 46233 46264
gen 46265
gen 46266
mp 24 46212 46267
intro 46268
= 44958 30582
imp 14 46270
all 46271
= 30640 2
ind 14
= 1 36703
refl 2
law 46276
subst 46275 2 1 16900 46277
subst 45674 1 2 46278 30644
mp 46273 46274 46279
= 45862 1
s 13
= 1 30585
spec 11 1 3375
spec 10 5 46284
subst 46283 30582 46282 46285 30656
= 45862 198
refl 9
law 46288
subst 46287 8 13 3375 46289
subst 46281 46282 30582 46286 46290
subst 44973 9 30582 46291 45909
intro 46292
gen 46293
mp 46272 46280 46294
gen 46295
mp 16 46269 46296
intro 46297
+ 6 198
s 44958
= 46299 46300
imp 10 46301
all 46302
+ 198 0
= 46304 30641
ind 10
+ 6 0
= 46307 1
subst 44912 1 30640 46228 44934
add0 198
law 46310
subst 46308 198 30641 46309 46311
mp 46305 46306 46312
+ 173 6
= 46314 1
s 7
s 30588
= 46317 1
s 9
s 45862
= 46320 198
refl 46319
law 46322
subst 46321 9 44958 46246 46323
= 46317 198
refl 46316
law 46326
subst 46325 7 9 3375 46327
subst 46318 46319 46300 46324 46328
addS 6 1
law 46330
subst 46315 46316 46300 46329 46331
intro 46332
gen 46333
mp 46303 46313 46334
gen 46335
mp 12 46298 46336
intro 46337
+ 0 198
= 46339 198
imp 3 46340
all 46341
= 34049 0
ind 3
mp 46343 46344 34051
+ 0 6
= 46346 1
s 2
s 36703
= 46349 198
refl 46348
law 46351
subst 46350 2 1 3375 46352
addS 0 1
law 46354
subst 46347 46348 198 46353 46355
intro 46356
gen 46357
mp 46342 46345 46358
mp 4 46338 46359"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((n0 = 0) → (n3 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n0) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((n0 * n6) + n3) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + n3)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = 0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((((((n0 = 0) → (n8 = ((n7 * n7) + n1))) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n0) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n0) → False)) → False) → (((∀ n9 : Nat, ((((n0 * n9) + n8) = ((n7 * n7) + n1)) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n0 = 0) → (n2 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((n0 * n3) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False)) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((n0 = 0) → (n4 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, ((((n0 * n7) + n4) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + n4)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ n2)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((((((n0 = 0) → (n9 = ((n8 * n8) + n1))) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n0) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n0) → False)) → False) → (((∀ n10 : Nat, ((((n0 * n10) + n9) = ((n8 * n8) + n1)) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((n0 = 0) → (n5 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n0) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n0) → False)) → False) → (((∀ n8 : Nat, ((((n0 * n8) + n5) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + n5)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((((((n0 = 0) → (n10 = ((n9 * n9) + n1))) → ((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n0) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n0) → False)) → False) → (((∀ n11 : Nat, ((((n0 * n11) + n10) = ((n9 * n9) + n1)) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n0 = 0) → (n3 = ((n4 * n4) + n1))) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((n0 * n5) + n3) = ((n4 * n4) + n1)) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((n0 * n5) = n1) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (n2 = 0)) → False)) → False) → (((((n1 = 0) → (n4 = ((n3 * n3) + n2))) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n1) → False)) → False) → (((∀ n5 : Nat, ((((n1 * n5) + n4) = ((n3 * n3) + n2)) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 + (Nat.succ (Nat.succ 0))) + (n0 * n5)) = ((n3 * n3) + (n0 * n6))) → False)) → False) → False)) → False)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n1 * n1) + (n0 * n5)) = (((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * (n2 * n2))) + (n0 * n6))) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((n1 * n1) + ((Nat.succ (Nat.succ (Nat.succ 0))) * (n2 * n2))) + (n0 * n5)) = (n3 + (n0 * n6))) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((n1 * n2) + (n2 * n1)) + (n0 * n5)) = (n4 + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ (Nat.succ 0))) + (n0 * n5)) = ((((Nat.succ (Nat.succ 0)) * n1) * ((Nat.succ (Nat.succ 0)) * n1)) + (n0 * n6))) → False)) → False) → False)) → False)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((((∀ n3 : Nat, (((n1 + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (n2 = 0)) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n3) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * (Nat.succ (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((n1 = 0) → (n8 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → ((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n1) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n1) → False)) → False) → (((∀ n11 : Nat, ((((n1 * n11) + n8) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + n8)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n3) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (((((((n1 = 0) → (n13 = ((n12 * n12) + n2))) → ((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n1) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n1) → False)) → False) → (((∀ n14 : Nat, ((((n1 * n14) + n13) = ((n12 * n12) + n2)) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n5) + n11) = (Nat.succ ((Nat.succ n3) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n3) * n10))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n12) + n17) = n4) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n12) * n9))) → False)) → False) → (((∀ n17 : Nat, ((n8 = ((n17 * (Nat.succ ((Nat.succ n12) * n9))) + n13)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n17 : Nat, ((n10 = ((n17 * (Nat.succ ((Nat.succ n12) * n11))) + n14)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) → False)) → False) → (((∀ n17 : Nat, ((n8 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n17 : Nat, ((n10 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n16)) → False)) → False) → False)) → False) → ((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n0) → False)) → False) → (((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n0) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, ((((((Nat.succ (Nat.succ 0)) * n13) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n14)) + (n0 * n17)) = (n15 + (n0 * n18))) → False)) → False) → False)) → False) → (((∀ n17 : Nat, (((∀ n18 : Nat, ((((n13 + ((Nat.succ (Nat.succ 0)) * n14)) + (n0 * n17)) = (n16 + (n0 * n18))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n12 : Nat, ((((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n4) * n9))) + n6)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n4) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n4) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n5 + (n0 * n8)) = (((Nat.succ (Nat.succ 0)) * n6) + (n0 * n9))) → False)) → False) → False)) → False)))))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, ((((n0 = 0) → (n3 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ n3) + n6) = n0)) ∧ (∃ n6 : Nat, (((n0 * n6) + n3) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) ∧ (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + n3)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = 0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (∃ n8 : Nat, ((((n0 = 0) → (n8 = ((n7 * n7) + n1))) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = n0)) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n0)) ∧ (∃ n9 : Nat, (((n0 * n9) + n8) = ((n7 * n7) + n1)))))) ∧ ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + n2)))))))))) → (((n0 = 0) → (n2 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∃ n3 : Nat, (((n0 * n3) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, ((((n0 = 0) → (n4 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n0)) ∧ (∃ n7 : Nat, (((n0 * n7) + n4) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + n4)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ n2))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (∃ n9 : Nat, ((((n0 = 0) → (n9 = ((n8 * n8) + n1))) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n0)) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n0)) ∧ (∃ n10 : Nat, (((n0 * n10) + n9) = ((n8 * n8) + n1)))))) ∧ ((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) + n3)))))))))) → (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((((n0 = 0) → (n5 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n0)) → ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n0)) ∧ (∃ n8 : Nat, (((n0 * n8) + n5) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) ∧ (((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + n5)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (∃ n10 : Nat, ((((n0 = 0) → (n10 = ((n9 * n9) + n1))) ∧ ((∃ n11 : Nat, (((Nat.succ 0) + n11) = n0)) → ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n0)) ∧ (∃ n11 : Nat, (((n0 * n11) + n10) = ((n9 * n9) + n1)))))) ∧ ((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)))))))))) ∧ (((n0 = 0) → (n3 = ((n4 * n4) + n1))) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = n0)) ∧ (∃ n5 : Nat, (((n0 * n5) + n3) = ((n4 * n4) + n1))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, ((n0 * n5) = n1)) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) → ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) → (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n5 : Nat, ((n1 + n5) = (Nat.succ (Nat.succ 0)))) → (n2 = 0))) → ((((n1 = 0) → (n4 = ((n3 * n3) + n2))) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n1)) ∧ (∃ n5 : Nat, (((n1 * n5) + n4) = ((n3 * n3) + n2)))))) → (∃ n5 : Nat, (∃ n6 : Nat, (((n4 + (Nat.succ (Nat.succ 0))) + (n0 * n5)) = ((n3 * n3) + (n0 * n6)))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((n1 * n1) + (n0 * n5)) = (((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * (n2 * n2))) + (n0 * n6))))) → (((∃ n5 : Nat, (∃ n6 : Nat, ((((n1 * n1) + ((Nat.succ (Nat.succ (Nat.succ 0))) * (n2 * n2))) + (n0 * n5)) = (n3 + (n0 * n6))))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, ((((n1 * n2) + (n2 * n1)) + (n0 * n5)) = (n4 + (n0 * n6)))))) → (∃ n5 : Nat, (∃ n6 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ (Nat.succ 0))) + (n0 * n5)) = ((((Nat.succ (Nat.succ 0)) * n1) * ((Nat.succ (Nat.succ 0)) * n1)) + (n0 * n6)))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((∃ n3 : Nat, ((n0 * n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) → ((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) → (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n3 : Nat, ((n1 + n3) = (Nat.succ (Nat.succ 0)))) → (n2 = 0))) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n3)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * (Nat.succ (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n4)))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, ((((n1 = 0) → (n8 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ ((∃ n11 : Nat, (((Nat.succ 0) + n11) = n1)) → ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n1)) ∧ (∃ n11 : Nat, (((n1 * n11) + n8) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) ∧ (((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + n8)))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n3)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → (∃ n13 : Nat, ((((n1 = 0) → (n13 = ((n12 * n12) + n2))) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = n1)) → ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n1)) ∧ (∃ n14 : Nat, (((n1 * n14) + n13) = ((n12 * n12) + n2)))))) ∧ ((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + n13)))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n5) + n11) = (Nat.succ ((Nat.succ n3) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n3) * n10))) + n5)))))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n12) + n17) = n4)) → (((∃ n17 : Nat, (((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n12) * n9)))) ∧ (∃ n17 : Nat, (n8 = ((n17 * (Nat.succ ((Nat.succ n12) * n9))) + n13)))) → (((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n17 : Nat, (n10 = ((n17 * (Nat.succ ((Nat.succ n12) * n11))) + n14)))) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n9)))) ∧ (∃ n17 : Nat, (n8 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n9))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n17 : Nat, (n10 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n16)))) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = n0)) ∧ (∃ n17 : Nat, (((Nat.succ n16) + n17) = n0))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((((Nat.succ (Nat.succ 0)) * n13) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n14)) + (n0 * n17)) = (n15 + (n0 * n18))))) ∧ (∃ n17 : Nat, (∃ n18 : Nat, (((n13 + ((Nat.succ (Nat.succ 0)) * n14)) + (n0 * n17)) = (n16 + (n0 * n18))))))))))))))))) ∧ (((∃ n12 : Nat, (((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n4) * n9))) + n6)))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n4) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n4) * n11))) + n7)))))))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n5 + (n0 * n8)) = (((Nat.succ (Nat.succ 0)) * n6) + (n0 * n9)))))))))))))))))))))))) :=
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
