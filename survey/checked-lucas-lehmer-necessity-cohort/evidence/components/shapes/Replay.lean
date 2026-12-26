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
v n0
+ 1 2
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 1
+ 10 2
v n1
* 1 12
s 13
= 11 14
imp 15 6
all 16
imp 17 6
v n2
* 2 14
+ 20 1
= 19 21
imp 22 6
all 23
imp 24 6
imp 25 6
imp 18 26
imp 27 6
s 19
+ 29 2
v n7
= 30 31
imp 32 6
all 33
imp 34 6
s 12
+ 36 2
* 29 4
s 38
= 37 39
imp 40 6
all 41
imp 42 6
v n4
* 2 39
+ 45 12
= 44 46
imp 47 6
all 48
imp 49 6
imp 50 6
imp 43 51
imp 52 6
* 12 10
s 54
+ 55 2
s 29
* 57 4
s 58
= 56 59
imp 60 6
all 61
imp 62 6
* 2 59
+ 64 54
= 44 65
imp 66 6
all 67
imp 68 6
imp 69 6
imp 63 70
imp 71 6
imp 53 72
imp 35 73
all 74
all 75
s 44
+ 77 2
v n5
s 79
* 80 12
s 81
= 78 82
imp 83 6
all 84
imp 85 6
* 2 82
+ 87 44
= 19 88
imp 89 6
all 90
imp 91 6
imp 92 6
imp 86 93
imp 94 6
imp 95 6
imp 76 96
imp 97 6
imp 98 6
imp 28 99
imp 100 6
imp 101 6
all 102
imp 103 6
imp 104 6
all 105
imp 106 6
+ 4 1
s 10
s 109
* 110 12
= 108 111
+ 2 1
* 10 12
= 113 114
+ 110 2
= 116 44
imp 117 6
all 118
imp 119 6
= 10 0
= 2 0
imp 121 122
= 3 10
imp 124 6
all 125
imp 126 6
= 37 10
imp 128 6
all 129
imp 130 6
+ 114 2
= 132 44
imp 133 6
imp 131 134
imp 135 6
imp 136 6
all 137
imp 138 6
imp 127 139
imp 140 6
imp 123 141
imp 142 6
* 10 2
+ 144 1
= 12 145
imp 146 6
all 147
imp 148 6
s 110
s 150
s 151
s 152
= 153 0
= 152 4
imp 154 155
= 3 153
imp 157 6
all 158
imp 159 6
+ 153 2
= 161 153
imp 162 6
all 163
imp 164 6
* 153 2
+ 166 152
= 167 44
imp 168 6
all 169
imp 170 6
imp 171 6
imp 165 172
imp 173 6
imp 160 174
imp 175 6
imp 156 176
imp 177 6
imp 178 6
imp 149 179
imp 180 6
imp 181 6
imp 143 182
imp 183 6
imp 184 6
imp 120 185
imp 186 6
imp 115 187
imp 112 188
imp 107 189
imp 9 190
all 191
all 192
all 193
all 194
= 11 4
imp 196 6
all 197
imp 198 6
* 12 2
= 200 44
imp 201 6
all 202
imp 203 6
= 2 1
imp 205 6
= 2 4
imp 206 207
imp 204 208
all 209
imp 210 6
imp 199 211
imp 212 6
= 116 4
imp 214 6
all 215
imp 216 6
v n6
s 218
s 219
= 30 220
imp 221 6
all 222
imp 223 6
imp 224 73
all 225
all 226
s 4
+ 228 2
s 77
s 230
* 231 12
s 232
= 229 233
imp 234 6
all 235
imp 236 6
* 2 233
+ 238 4
= 19 239
imp 240 6
all 241
imp 242 6
imp 243 6
imp 237 244
imp 245 6
imp 246 6
imp 227 247
imp 248 6
imp 249 6
imp 28 250
imp 251 6
imp 252 6
all 253
imp 254 6
imp 255 6
all 256
imp 257 6
+ 19 1
= 259 2
= 109 0
= 1 19
imp 261 262
= 3 109
imp 264 6
all 265
imp 266 6
= 11 109
imp 268 6
all 269
imp 270 6
* 109 2
+ 272 1
= 273 4
imp 274 6
all 275
imp 276 6
imp 277 6
imp 271 278
imp 279 6
imp 267 280
imp 281 6
imp 263 282
imp 283 6
imp 260 284
imp 258 285
imp 217 286
imp 213 287
all 288
all 289
all 290
imp 291 6
imp 195 292
imp 293 6"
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
= 246 6
imp 253 89
all 254
imp 255 89
all 256
s 127
= 7 258
imp 259 89
all 260
imp 261 89
* 258 1
+ 263 5
= 264 17
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 271 89
all 272
imp 273 89
all 274
all 275
* 183 127
s 277
= 7 278
imp 279 89
all 280
imp 281 89
* 278 1
+ 283 5
= 284 142
imp 285 89
all 286
imp 287 89
imp 288 89
imp 282 289
imp 290 89
* 1 278
+ 292 5
= 142 293
imp 294 89
all 295
imp 296 89
imp 297 89
imp 282 298
imp 299 89
imp 291 300
all 301
all 302
all 303
all 304
imp 300 89
all 306
imp 307 89
all 308
all 309
all 310
= 7 17
imp 312 89
all 313
imp 314 89
imp 215 315
all 316
all 317
s 142
+ 319 1
v n5
s 321
= 320 322
imp 323 89
all 324
imp 325 89
* 319 5
+ 327 127
= 328 321
* 319 1
+ 330 17
= 331 321
imp 332 219
imp 329 333
imp 326 334
all 335
all 336
all 337
all 338
all 339
all 340
= 184 258
imp 342 89
all 343
imp 344 89
+ 263 17
= 346 142
imp 347 89
all 348
imp 349 89
imp 350 89
imp 345 351
imp 352 89
= 264 142
imp 354 89
all 355
imp 356 89
imp 357 89
imp 262 358
imp 359 89
imp 360 119
imp 353 361
all 362
all 363
all 364
all 365
imp 300 291
all 367
all 368
all 369
all 370
* 258 142
s 372
= 184 373
imp 374 89
all 375
imp 376 89
* 1 373
+ 378 17
= 321 379
imp 380 89
all 381
imp 382 89
imp 383 89
imp 377 384
imp 385 89
= 7 373
imp 387 89
all 388
imp 389 89
+ 378 5
= 321 391
imp 392 89
all 393
imp 394 89
imp 395 89
imp 390 396
imp 397 89
imp 398 119
imp 386 399
all 400
all 401
all 402
all 403
all 404
s 51
+ 406 1
* 51 5
s 408
= 407 409
imp 410 89
all 411
imp 412 89
* 1 409
+ 414 51
= 17 415
imp 416 89
all 417
imp 418 89
imp 419 89
imp 413 420
imp 421 89
v n6
s 423
= 184 424
imp 425 89
all 426
imp 427 89
v n7
* 5 429
s 430
+ 431 1
s 183
* 433 127
s 434
= 432 435
imp 436 89
all 437
imp 438 89
* 1 435
+ 440 430
= 142 441
imp 442 89
all 443
imp 444 89
imp 445 89
imp 439 446
imp 447 89
imp 300 448
imp 428 449
all 450
all 451
+ 258 1
s 319
* 454 5
s 455
= 453 456
imp 457 89
all 458
imp 459 89
* 1 456
+ 461 127
= 17 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
imp 469 89
imp 452 470
imp 471 89
imp 472 89
imp 422 473
imp 474 89
imp 475 89
all 476
imp 477 89
imp 478 89
all 479
imp 480 89
= 184 429
imp 482 89
all 483
imp 484 89
v n8
* 5 486
s 487
+ 488 1
= 489 435
imp 490 89
all 491
imp 492 89
+ 440 487
= 142 494
imp 495 89
all 496
imp 497 89
imp 498 89
imp 493 499
imp 500 89
imp 300 501
imp 485 502
all 503
all 504
* 322 5
s 506
= 453 507
imp 508 89
all 509
imp 510 89
* 1 507
+ 512 127
= 17 513
imp 514 89
all 515
imp 516 89
imp 517 89
imp 511 518
imp 519 89
imp 520 89
imp 505 521
imp 522 89
imp 523 89
imp 422 524
imp 525 89
imp 526 89
all 527
imp 528 89
imp 529 89
all 530
imp 531 89
* 1 127
= 5 533
imp 534 89
imp 532 535
imp 536 89
imp 537 89
all 538
imp 539 89
imp 481 540
all 541
all 542
all 543
= 25 69
imp 545 89
all 546
imp 547 89
imp 250 548
all 549
all 550
= 70 5
imp 552 89
all 553
imp 554 89
imp 207 123
imp 555 556
all 557
all 558
= 184 0
imp 560 89
all 561
imp 562 89
* 5 321
s 564
+ 565 1
= 566 435
imp 567 89
all 568
imp 569 89
+ 440 564
= 142 571
imp 572 89
all 573
imp 574 89
imp 575 89
imp 570 576
imp 577 89
imp 300 578
imp 563 579
all 580
all 581
imp 422 89
imp 582 583
imp 584 89
imp 585 89
imp 422 586
imp 587 89
imp 588 89
all 589
imp 590 89
imp 591 89
all 592
imp 593 89
all 594
= 246 17
imp 596 89
all 597
imp 598 89
= 246 69
imp 600 89
all 601
imp 602 89
imp 250 603
imp 599 604
all 605
all 606
* 127 1
= 608 17
imp 609 89
all 610
imp 611 89
= 608 69
imp 613 89
all 614
imp 615 89
imp 612 616
all 617
all 618
all 619
imp 188 123
all 621
all 622
= 8 127
imp 624 89
all 625
imp 626 89
= 59 17
imp 628 89
all 629
imp 630 89
imp 627 631
imp 250 632
all 633
imp 136 89
imp 634 635
imp 636 89
imp 637 89
imp 250 638
imp 639 89
imp 640 89
all 641
imp 642 89
all 643
all 644
* 5 5
* 5 646
s 647
= 58 648
imp 649 89
all 650
imp 651 89
imp 250 652
all 653
* 127 17
* 655 59
* 163 70
= 656 657
all 658
all 659
all 660
all 661
= 246 142
imp 663 89
all 664
imp 665 89
= 8 142
imp 667 89
all 668
imp 669 89
= 59 321
imp 671 89
all 672
imp 673 89
imp 670 674
imp 250 675
all 676
= 25 127
imp 678 89
all 679
imp 680 89
* 183 321
s 682
* 683 5
* 258 321
s 685
* 686 1
s 687
= 684 688
imp 689 89
all 690
imp 691 89
imp 692 89
all 693
imp 694 89
imp 315 695
imp 681 696
imp 677 697
imp 666 698
all 699
all 700
all 701
all 702
s 70
* 5 704
+ 705 1
* 17 706
s 707
s 69
* 709 704
= 708 710
all 711
all 712
all 713
= 59 127
imp 715 89
all 716
imp 717 89
imp 219 718
imp 250 719
all 720
= 7 127
imp 722 89
all 723
imp 724 89
* 6 142
s 726
* 727 1
* 373 17
s 729
= 728 730
imp 731 89
all 732
imp 733 89
imp 725 734
all 735
imp 736 89
all 737
imp 738 89
imp 721 739
imp 599 740
all 741
all 742
s 263
+ 655 5
* 744 745
+ 17 746
* 1 745
+ 748 17
* 749 258
+ 750 5
= 747 751
all 752
all 753
all 754
all 755
* 373 1
= 757 5
imp 758 89
all 759
imp 760 89
+ 321 5
= 762 379
imp 763 89
all 764
imp 765 89
imp 766 89
imp 377 767
imp 768 89
imp 761 769
imp 386 770
all 771
all 772
all 773
all 774
all 775
= 246 127
imp 777 89
all 778
imp 779 89
= 59 142
imp 781 89
all 782
imp 783 89
imp 627 784
imp 250 785
all 786
= 5 379
imp 788 89
all 789
imp 790 89
imp 791 89
imp 377 792
imp 793 89
= 184 321
imp 795 89
all 796
imp 797 89
* 183 423
s 799
= 7 800
imp 801 89
all 802
imp 803 89
* 1 800
+ 805 5
= 429 806
imp 807 89
all 808
imp 809 89
imp 810 89
imp 804 811
imp 812 89
= 127 806
imp 814 89
all 815
imp 816 89
imp 817 89
imp 804 818
imp 819 89
imp 813 820
imp 798 821
all 822
all 823
imp 824 89
imp 794 825
imp 826 89
imp 827 89
all 828
imp 829 89
imp 627 830
imp 787 831
imp 780 832
all 833
all 834
all 835
all 836
imp 300 670
all 838
all 839
all 840
all 841
= 143 5
imp 843 89
all 844
imp 845 89
* 183 142
s 847
= 7 848
imp 849 89
all 850
imp 851 89
* 1 848
+ 853 5
= 127 854
imp 855 89
all 856
imp 857 89
imp 858 89
imp 852 859
imp 860 89
imp 813 861
imp 798 862
all 863
all 864
imp 865 89
all 866
imp 867 89
imp 846 868
imp 634 869
imp 250 870
all 871
all 872
all 873
all 874
s 327
= 453 876
imp 877 89
all 878
imp 879 89
* 1 876
+ 881 127
= 17 882
imp 883 89
all 884
imp 885 89
imp 886 89
imp 880 887
imp 888 89
= 184 423
imp 890 89
all 891
imp 892 89
* 183 429
s 894
= 7 895
imp 896 89
all 897
imp 898 89
* 1 895
+ 900 5
= 486 901
imp 902 89
all 903
imp 904 89
imp 905 89
imp 899 906
imp 907 89
imp 908 300
imp 893 909
all 910
all 911
imp 912 89
imp 889 913
imp 914 89
imp 915 89
all 916
imp 917 89
imp 918 89
all 919
imp 920 89
all 921
all 922
all 923
all 924
* 183 486
s 926
= 7 927
imp 928 89
all 929
imp 930 89
v n9
* 1 927
+ 933 5
= 932 934
imp 935 89
all 936
imp 937 89
imp 938 89
imp 931 939
imp 940 89
imp 941 813
imp 798 942
all 943
all 944
= 184 127
imp 946 89
all 947
imp 948 89
= 321 854
imp 950 89
all 951
imp 952 89
imp 953 89
imp 852 954
imp 955 89
imp 956 813
imp 949 957
imp 945 958
all 959
all 960
all 961
all 962
all 963
all 964
all 965
imp 893 449
all 967
all 968
imp 889 89
imp 969 970
imp 971 89
imp 972 89
imp 422 973
imp 974 89
imp 975 89
all 976
imp 977 89
imp 978 89
all 979
imp 980 89
* 127 321
s 982
+ 983 1
= 984 456
imp 985 89
all 986
imp 987 89
+ 461 982
= 17 989
imp 990 89
all 991
imp 992 89
imp 993 89
imp 988 994
imp 995 89
imp 996 89
imp 452 997
imp 998 89
imp 999 89
imp 422 1000
imp 1001 89
imp 1002 89
all 1003
imp 1004 89
imp 1005 89
all 1006
imp 1007 89
imp 981 1008
all 1009
all 1010
all 1011
imp 981 89
all 1013
imp 1014 89
all 1015
all 1016
* 5 423
s 1018
+ 1019 1
= 1020 435
imp 1021 89
all 1022
imp 1023 89
+ 440 1018
= 142 1025
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
imp 1024 1030
imp 1031 89
imp 300 1032
imp 563 1033
all 1034
all 1035
= 453 409
imp 1037 89
all 1038
imp 1039 89
+ 414 127
= 17 1041
imp 1042 89
all 1043
imp 1044 89
imp 1045 89
imp 1040 1046
imp 1047 89
imp 1048 89
imp 1036 1049
imp 1050 89
imp 1051 89
imp 422 1052
imp 1053 89
imp 1054 89
all 1055
imp 1056 89
imp 1057 89
all 1058
imp 1059 89
= 1 51
imp 1060 1061
all 1062
all 1063
= 320 507
imp 1065 89
all 1066
imp 1067 89
+ 512 142
= 17 1069
imp 1070 89
all 1071
imp 1072 89
imp 1073 89
imp 1068 1074
imp 1075 89
imp 1076 89
imp 505 1077
imp 1078 89
imp 1079 89
imp 422 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
imp 1085 89
all 1086
imp 1087 89
imp 532 119
imp 1088 1089
all 1090
all 1091
all 1092
all 1093
* 5 932
s 1095
+ 1096 1
= 1097 435
imp 1098 89
all 1099
imp 1100 89
+ 440 1095
= 142 1102
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
imp 1101 1107
imp 1108 89
imp 300 1109
imp 893 1110
all 1111
all 1112
imp 1113 970
imp 1114 89
imp 1115 89
imp 422 1116
imp 1117 89
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
all 1122
imp 1123 89
+ 486 423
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
+ 423 142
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
imp 422 1156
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
imp 981 1167
all 1168
all 1169
all 1170
= 184 486
imp 1172 89
all 1173
imp 1174 89
imp 1175 1110
all 1176
all 1177
* 424 5
s 1179
= 320 1180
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
imp 422 1197
imp 1198 89
imp 1199 89
all 1200
imp 1201 89
imp 1202 89
all 1203
imp 1204 89
imp 485 1110
all 1206
all 1207
imp 1208 521
imp 1209 89
imp 1210 89
imp 422 1211
imp 1212 89
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
all 1217
imp 1218 89
imp 1219 555
imp 1205 1220
imp 147 1221
all 1222
all 1223
all 1224
all 1225
all 1226
imp 981 250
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
+ 69 1
= 1246 127
imp 1247 89
imp 725 1248
imp 1249 89
= 17 0
= 5 0
imp 1251 1252
= 7 142
imp 1254 89
all 1255
imp 1256 89
+ 655 1
= 1258 142
imp 1259 89
imp 1257 1260
imp 1261 89
imp 1262 89
all 1263
imp 1264 89
imp 780 1265
imp 1266 89
imp 1253 1267
imp 1268 89
imp 1250 1269
all 1270
all 1271
all 1272
all 1273
= 1 127
imp 1251 1275
+ 608 5
= 1277 142
imp 1278 89
all 1279
imp 1280 89
imp 1281 89
imp 725 1282
imp 1283 89
imp 780 1284
imp 1285 89
imp 1276 1286
imp 1287 89
imp 1250 1288
all 1289
all 1290
all 1291
all 1292
+ 127 51
s 406
s 1295
* 1296 17
= 1294 1297
+ 5 51
* 406 17
= 1299 1300
* 406 208
= 17 1302
+ 1296 1
= 1304 142
imp 1305 89
all 1306
imp 1307 89
= 406 0
imp 1309 1252
= 246 406
imp 1311 89
all 1312
imp 1313 89
= 7 406
imp 1315 89
all 1316
imp 1317 89
+ 1300 1
= 1319 142
imp 1320 89
imp 1318 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
imp 1314 1326
imp 1327 89
imp 1310 1328
imp 1329 89
* 406 1
+ 1331 51
= 17 1332
imp 1333 89
all 1334
imp 1335 89
s 1296
s 1337
s 1338
s 1339
= 1340 0
= 1339 127
imp 1341 1342
= 246 1340
imp 1344 89
all 1345
imp 1346 89
+ 1340 1
= 1348 1340
imp 1349 89
all 1350
imp 1351 89
* 1340 1
+ 1353 1339
= 1354 142
imp 1355 89
all 1356
imp 1357 89
imp 1358 89
imp 1352 1359
imp 1360 89
imp 1347 1361
imp 1362 89
imp 1343 1363
imp 1364 89
imp 1365 89
imp 1336 1366
imp 1367 89
imp 1368 89
imp 1330 1369
imp 1370 89
imp 1371 89
imp 1308 1372
imp 1373 89
imp 1303 1374
imp 1301 1375
imp 1298 1376
all 1377
all 1378
all 1379
all 1380
* 5 406
s 1382
+ 1383 1
= 1384 435
imp 1385 89
all 1386
imp 1387 89
+ 440 1382
= 142 1389
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
imp 1388 1394
imp 1395 89
imp 300 1396
imp 485 1397
all 1398
all 1399
imp 1400 1077
imp 1401 89
imp 1402 89
imp 422 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
imp 1408 89
all 1409
imp 1410 89
* 1296 5
= 1294 1412
+ 1 51
* 406 5
= 1414 1415
imp 1309 206
+ 1415 1
= 1418 142
imp 1419 89
imp 1318 1420
imp 1421 89
imp 1422 89
all 1423
imp 1424 89
imp 1314 1425
imp 1426 89
imp 1417 1427
imp 1428 89
= 5 1332
imp 1430 89
all 1431
imp 1432 89
imp 1433 1366
imp 1434 89
imp 1435 89
imp 1429 1436
imp 1437 89
imp 1438 89
imp 1308 1439
imp 1440 89
imp 1416 1441
imp 1413 1442
imp 1411 1443
imp 780 1444
all 1445
all 1446
all 1447
all 1448
imp 1250 89
all 1450
imp 1451 89
imp 1452 89
all 1453
imp 1454 89
imp 250 1455
all 1456
all 1457
= 1 17
imp 1252 1459
+ 70 5
= 1461 127
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
imp 315 1466
imp 1467 89
imp 599 1468
imp 1469 89
imp 1460 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
all 1475
all 1476
= 48 5
imp 1478 89
all 1479
imp 1480 89
imp 1481 206
all 1482
imp 631 119
imp 555 1484
all 1485
all 1486
= 59 51
imp 1488 89
all 1489
imp 1490 89
imp 1491 1061
all 1492
= 407 5
imp 1494 89
all 1495
imp 1496 89
imp 1061 89
= 1 5
imp 1498 1499
imp 631 1500
all 1501
imp 1502 89
imp 1497 1503
imp 1504 89
imp 1491 89
imp 1505 1506
all 1507
* 0 0
+ 1509 1
= 1510 0
imp 1511 89
all 1512
imp 1513 89
* 51 51
= 246 1515
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
imp 1514 1520
imp 1521 89
imp 201 89
imp 1523 219
all 1524
all 1525
s 646
+ 1527 1
* 6 6
= 1528 1529
imp 1530 89
all 1531
imp 1532 89
all 1533
+ 646 1
= 1535 646
imp 1536 89
all 1537
imp 1538 89
imp 1533 89
imp 1539 1540
imp 1541 89
all 1542
= 1535 17
imp 1544 89
all 1545
imp 1546 89
= 184 1529
imp 1548 89
all 1549
imp 1550 89
imp 1551 89
imp 1547 1552
imp 1553 89
= 1535 258
imp 1555 89
all 1556
imp 1557 89
s 258
+ 1559 1
= 1560 1529
imp 1561 89
all 1562
imp 1563 89
imp 1564 89
imp 1558 1565
imp 1566 89
imp 1567 89
all 1568
imp 1569 89
imp 1554 1570
all 1571
all 1572
imp 1554 89
all 1574
imp 1575 89
all 1576
= 5 51
imp 1578 89
imp 1505 89
imp 202 1580
imp 1579 1581
imp 555 1582
all 1583
all 1584
= 407 17
imp 1586 89
all 1587
imp 1588 89
imp 201 1580
imp 1589 1590
imp 555 1591
all 1592
all 1593
= 320 127
imp 1595 89
all 1596
imp 1597 89
s 161
+ 1599 1
= 1600 163
imp 1601 89
all 1602
imp 1603 89
imp 123 1604
imp 599 1605
imp 1598 1606
all 1607
all 1608
all 1609
all 1610
= 7 646
imp 1612 89
all 1613
imp 1614 89
imp 1497 1615
all 1616
imp 1554 315
imp 1589 1618
all 1619
all 1620
all 1618
imp 1497 1622
all 1623
imp 1499 89
imp 1625 89
imp 1498 1626
imp 1627 89
imp 1628 89
imp 631 1629
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
imp 1580 1634
imp 1497 1635
all 1636
imp 1252 89
imp 207 1638
imp 555 1639
all 1640
all 1641
imp 315 89
imp 1497 1643
imp 1644 89
imp 1645 89
imp 631 1646
imp 1647 89
imp 1648 89
all 1649
imp 1650 89
imp 1580 1651
imp 1497 1652
all 1653
* 17 17
+ 1655 1
= 1656 127
imp 1657 89
all 1658
imp 1659 89
= 1535 127
imp 1661 89
all 1662
imp 1663 89
= 453 1529
imp 1665 89
all 1666
imp 1667 89
imp 1668 89
imp 1664 1669
imp 1670 89
imp 1671 123
imp 1660 1672
all 1673
all 1674
all 1675
all 1672
imp 631 89
imp 1677 1678
imp 1497 1679
all 1680
imp 1681 89
imp 1497 1682
imp 1683 89
imp 1505 1684
imp 1684 1505
imp 1686 89
imp 1685 1687
imp 1688 89
all 1689
imp 718 89
imp 219 1691
imp 1497 1692
all 1693
imp 1498 1459
imp 718 1695
all 1696
imp 1697 89
imp 1589 1698
imp 1699 89
imp 1694 1700
imp 1551 1701
imp 1589 1702
all 1703
all 1704
= 407 1295
imp 1706 89
all 1707
imp 1708 89
= 59 1295
imp 1710 89
all 1711
imp 1712 89
= 1 1295
imp 1498 1714
imp 1713 1715
all 1716
imp 1717 89
imp 1709 1718
imp 1719 89
imp 231 89
all 1721
imp 1722 89
imp 1723 206
all 1724
imp 631 631
imp 102 1726
all 1727
imp 1728 89
imp 92 1729
imp 1730 89
imp 1731 89
imp 102 1732
imp 1733 89
all 1734
imp 718 631
imp 784 1736
all 1737
imp 1738 89
imp 631 1739
imp 1740 89
imp 1741 89
imp 718 1742
imp 1743 89
imp 784 631
imp 718 1745
all 1746
imp 1747 89
imp 718 1748
imp 1749 89
imp 1750 89
imp 631 1751
imp 1752 89
imp 1744 1753
all 1754
all 1755
all 1756
= 608 18
imp 1758 89
all 1759
imp 1760 89
= 608 5
imp 1762 89
all 1763
imp 1764 89
imp 1761 1765
imp 612 1766
all 1767
all 1768
all 1769
imp 1761 612
imp 1765 1771
all 1772
all 1773
all 1774
+ 17 163
+ 0 608
= 1776 1777
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 1784 555
all 1785
all 1786
* 321 5
+ 142 1788
* 321 1
+ 127 1790
= 1789 1791
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
all 1796
imp 1797 89
+ 127 1788
+ 17 1790
= 1799 1800
imp 1801 89
all 1802
imp 1803 89
imp 1804 89
all 1805
imp 1806 89
= 1789 1800
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
imp 1807 1814
imp 1798 1815
all 1816
all 1817
all 1818
all 1819
* 142 5
+ 127 1821
* 142 1
+ 17 1823
= 1822 1824
imp 1825 89
all 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
+ 17 1821
+ 127 1823
= 1832 1833
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1831 1840
all 1841
all 1842
all 1843
= 1823 127
imp 1845 89
all 1846
imp 1847 89
imp 1831 1807
imp 1848 1849
all 1850
all 1851
all 1852
all 1853
imp 555 1784
all 1855
all 1856
imp 674 631
imp 784 1858
all 1859
imp 1860 89
imp 784 1861
imp 1862 89
imp 1863 89
imp 718 1864
imp 1865 89
imp 718 1858
all 1867
imp 1868 89
imp 784 1869
imp 1870 89
imp 1871 89
imp 631 1872
imp 1873 89
imp 1866 1874
imp 1798 1875
all 1876
all 1877
all 1878
all 1879
imp 1252 206
imp 599 1452
imp 1882 89
imp 1881 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
all 1888
all 1889
= 453 321
imp 1891 89
all 1892
imp 1893 89
* 142 127
+ 1895 17
= 1896 321
imp 1897 89
imp 1894 1898
imp 1899 89
= 7 321
imp 1901 89
all 1902
imp 1903 89
+ 1821 1
= 1905 321
imp 1906 89
imp 1904 1907
imp 1908 89
= 127 5
= 17 1
imp 1911 89
imp 1910 1912
imp 1913 89
imp 1909 1914
imp 1900 1915
all 1916
all 1917
all 1918
all 1919
all 1920
all 1921
imp 1288 1250
imp 1269 1923
imp 780 1924
all 1925
all 1926
all 1927
all 1928
imp 1288 1247
imp 1269 1930
all 1931
all 1932
all 1933
all 1934
+ 142 608
= 1776 1936
imp 1937 89
all 1938
imp 1939 89
imp 1940 89
all 1941
imp 1942 89
imp 1472 1943
all 1944
all 1945
all 1946
= 127 0
= 5 17
imp 1948 1949
= 184 142
imp 1951 89
all 1952
imp 1953 89
+ 1823 17
= 1955 127
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
imp 1954 1960
imp 1961 89
imp 666 1962
imp 1963 89
imp 1950 1964
imp 1965 89
imp 674 1745
all 1967
imp 1968 89
imp 718 1969
imp 1970 89
imp 1971 89
imp 784 1972
imp 1973 89
imp 1874 1974
imp 1966 1975
all 1976
all 1977
all 1978
all 1979
imp 1744 89
all 1981
imp 1982 89
imp 681 1983
all 1984
all 1985
all 1986
all 1983
all 1988
imp 555 1765
imp 612 1990
all 1991
all 1992
all 1993
* 655 1
= 1995 163
imp 1996 89
all 1997
imp 1998 89
imp 555 1999
all 2000
all 2001
all 2002
imp 1251 89
imp 1999 555
imp 2004 2005
all 2006
all 2007
all 2008
= 608 321
imp 2010 89
all 2011
imp 2012 89
= 608 142
imp 2014 89
all 2015
imp 2016 89
= 59 423
imp 2018 89
all 2019
imp 2020 89
imp 674 784
imp 2021 2022
all 2023
imp 2024 89
imp 2017 2025
imp 2026 89
imp 2027 89
imp 2013 2028
imp 2029 89
* 17 321
= 59 2031
imp 2032 89
all 2033
imp 2034 89
* 17 142
= 59 2036
imp 2037 89
all 2038
imp 2039 89
* 17 127
= 59 2041
imp 2042 89
all 2043
imp 2044 89
imp 2040 2045
imp 2035 2046
imp 2030 2047
all 2048
all 2049
all 2050
all 2051
all 2052
imp 119 555
all 2054
all 2055
imp 631 1061
imp 718 2057
all 2058
= 55 17
imp 2060 89
all 2061
imp 2062 89
imp 631 1491
imp 718 2064
all 2065
imp 2066 89
imp 97 2067
imp 2068 89
imp 2069 89
imp 2063 2070
imp 2071 89
imp 2059 2072
all 2073
all 2074
imp 718 1061
imp 631 2076
all 2077
= 59 655
imp 2079 89
all 2080
imp 2081 89
imp 2082 718
imp 718 2082
imp 2084 89
imp 2083 2085
imp 2086 89
imp 2078 2087
all 2088
all 2089
all 2090
imp 784 1061
imp 631 2092
all 2093
imp 2082 631
imp 631 2082
imp 2096 89
imp 2095 2097
imp 2098 89
imp 2094 2099
all 2100
all 2101
all 2102
= 407 127
imp 2104 89
all 2105
imp 2106 89
imp 1498 1275
imp 784 2108
all 2109
imp 2110 89
imp 2107 2111
imp 2112 89
imp 612 89
imp 1765 89
imp 616 89
imp 2115 2116
imp 2114 2117
imp 2113 2118
all 2119
all 2120
all 2121
imp 893 1397
all 2123
all 2124
imp 2125 970
imp 2126 89
imp 2127 89
imp 422 2128
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
* 1295 1
= 2137 5
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
imp 2136 2142
all 2143
all 2144
imp 555 119
imp 2054 89
imp 2146 2147
imp 2148 89
imp 1505 2149
imp 1700 2150
all 2151
all 2152
+ 17 142
+ 2154 1788
+ 17 127
+ 2156 1790
= 2155 2157
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
imp 2164 1798
all 2165
all 2166
all 2167
all 2168
imp 1798 2164
all 2170
all 2171
all 2172
all 2173
+ 127 17
+ 2175 1823
= 1822 2176
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
imp 2183 1765
imp 1765 2183
imp 2185 89
imp 2184 2186
imp 2187 89
all 2188
all 2189
all 2190
+ 2156 1
= 2192 5
imp 2193 89
all 2194
imp 2195 89
imp 201 2196
imp 1831 2197
all 2198
all 2199
all 2200
+ 5 127
= 184 2202
imp 2203 89
all 2204
imp 2205 89
imp 2206 123
imp 1831 2207
all 2208
all 2209
all 2210
imp 725 119
imp 949 2212
imp 1831 2213
all 2214
all 2215
all 2216
+ 17 608
= 1776 2218
imp 2219 89
all 2220
imp 2221 89
imp 2222 89
all 2223
imp 2224 89
all 2225
all 2226
* 0 5
+ 127 2228
+ 17 48
= 2229 2230
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 2237 119
imp 119 2237
imp 2239 89
imp 2238 2240
imp 2241 89
all 2242
all 2243
= 142 0
= 5 127
imp 2245 2246
+ 1790 17
= 2248 142
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
imp 798 2253
imp 2254 89
imp 1236 2255
imp 2256 89
imp 2247 2257
imp 2258 89
imp 2245 1459
+ 1790 5
= 2261 127
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
imp 1904 2266
imp 2267 89
imp 1236 2268
imp 2269 89
imp 2260 2270
imp 2271 89
* 423 5
+ 321 2273
* 423 1
+ 142 2275
= 2274 2276
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
imp 2283 119
imp 119 2283
imp 2285 89
imp 2284 2286
imp 2287 89
imp 2272 2288
imp 2259 2289
all 2290
all 2291
all 2292
all 2293
all 2294
imp 1251 2246
+ 608 17
= 2297 142
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
imp 949 2302
imp 2303 89
imp 780 2304
imp 2305 89
imp 2296 2306
imp 2307 89
imp 1288 119
imp 2308 2309
all 2310
all 2311
all 2312
all 2313
= 1461 0
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
imp 315 2319
imp 2320 89
imp 599 2321
imp 2322 89
imp 1881 2323
imp 2324 89
imp 2325 206
all 2326
all 2327
= 70 127
imp 2329 89
all 2330
imp 2331 89
imp 206 2332
imp 2332 206
imp 2334 89
imp 2333 2335
imp 2336 89
imp 1472 2337
all 2338
all 2339
all 2340
= 1304 127
imp 2342 89
all 2343
imp 2344 89
s 424
= 184 2346
imp 2347 89
all 2348
imp 2349 89
imp 2350 1397
all 2351
all 2352
s 454
* 2354 5
s 2355
= 453 2356
imp 2357 89
all 2358
imp 2359 89
* 1 2356
+ 2361 127
= 17 2362
imp 2363 89
all 2364
imp 2365 89
imp 2366 89
imp 2360 2367
imp 2368 89
imp 2369 89
imp 2353 2370
imp 2371 89
imp 2372 89
imp 422 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
+ 17 51
= 2382 1
= 1295 0
= 51 17
imp 2384 2385
= 246 1295
imp 2387 89
all 2388
imp 2389 89
+ 2137 51
= 2391 127
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
imp 1709 2396
imp 2397 89
imp 2390 2398
imp 2399 89
imp 2386 2400
imp 2401 89
imp 2383 2402
imp 2381 2403
imp 2345 2404
imp 2113 2405
all 2406
all 2407
all 2408
hyp
mp 1449 2410 2410
mp 2409 2411 2410
intro 2412
intro 2413
imp 2384 1275
= 7 1295
imp 2416 89
all 2417
imp 2418 89
+ 2137 5
= 2420 142
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
imp 2419 2425
imp 2426 89
imp 2390 2427
imp 2428 89
imp 2415 2429
imp 2430 89
imp 2431 89
all 2432
= 1 142
imp 1252 2434
= 1461 321
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
imp 315 2440
imp 2441 89
imp 599 2442
imp 2443 89
imp 2435 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
spec 1476 17 2410
spec 2449 1295 2450
= 51 127
imp 2384 2452
= 2391 142
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
imp 1709 2458
imp 2459 89
imp 2390 2460
imp 2461 89
imp 2453 2462
imp 2463 89
imp 2384 2434
= 2420 321
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
imp 2419 2470
imp 2471 89
imp 2390 2472
imp 2473 89
imp 2465 2474
imp 2475 89
= 1 406
= 184 1295
imp 2478 89
all 2479
imp 2480 89
imp 2481 2422
imp 2482 89
= 2137 127
imp 2484 89
all 2485
imp 2486 89
s 486
s 2488
= 184 2489
imp 2490 89
all 2491
imp 2492 89
imp 2493 1397
all 2494
all 2495
+ 322 1
s 2346
* 2498 5
s 2499
= 2497 2500
imp 2501 89
all 2502
imp 2503 89
* 1 2500
+ 2505 321
= 17 2506
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
imp 2504 2511
imp 2512 89
imp 2513 89
imp 2496 2514
imp 2515 89
imp 2516 89
imp 422 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
s 932
s 2526
= 184 2527
imp 2528 89
all 2529
imp 2530 89
imp 2531 1397
all 2532
all 2533
s 429
s 2535
s 2536
* 2537 5
s 2538
= 453 2539
imp 2540 89
all 2541
imp 2542 89
* 1 2539
+ 2544 127
= 17 2545
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
imp 2543 2550
imp 2551 89
imp 2552 89
imp 2534 2553
imp 2554 89
imp 2555 89
imp 422 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
imp 2564 2142
spec 2144 1559 2410
spec 2565 17 2566
mp 2525 2567 2410
* 1295 208
= 2569 17
spec 2485 208 2410
* 1295 6
= 2572 1
+ 2137 406
+ 2574 51
* 1295 5
+ 2576 406
+ 2577 51
= 2578 1
+ 2420 51
+ 2576 17
+ 2581 51
= 2582 1
+ 142 51
= 2582 1414
refl 2580
law 2586
subst 2585 2420 142 2410 2587
subst 2583 2584 17 2410 2588
+ 2576 1
+ 2590 51
= 2578 2591
refl 5
law 2593
subst 1459 5 406 2410 2594
refl 2575
law 2596
subst 2592 406 5 2595 2597
subst 2579 2580 17 2589 2598
+ 1 1
+ 1 2600
+ 51 2601
+ 51 2602
+ 51 2603
= 1 2578
+ 2603 51
+ 5 5
+ 5 2607
+ 51 2608
+ 51 2609
+ 2610 51
= 2611 1
+ 2602 51
+ 51 2613
+ 2609 51
+ 51 2615
= 2616 246
= 2615 1
+ 2601 51
+ 51 2619
+ 2608 51
+ 51 2621
= 2622 246
= 2621 1
+ 51 2600
+ 1 2625
+ 5 246
+ 51 8
= 2627 2628
spec 34 1 2410
spec 33 51 2630
spec 2629 2600 2631
+ 2600 51
+ 1 2633
+ 2607 51
+ 5 2635
= 2636 8
= 2635 1
+ 1 246
spec 2629 1 2631
+ 1 1414
+ 5 1299
= 2642 8
spec 15 1 2410
spec 14 51 2644
refl 2641
law 2646
subst 2643 1414 246 2645 2647
+ 2607 1
+ 5 8
= 2649 2650
spec 23 1 2410
spec 22 1 2652
spec 2651 51 2653
subst 2638 2641 2639 2648 2654
subst 2638 2639 2625 2640 2655
refl 2634
law 2657
subst 2637 2633 2625 2656 2658
+ 2608 1
+ 5 2649
= 2660 2661
spec 22 2600 2652
spec 2662 51 2663
subst 2624 2634 2626 2659 2664
subst 2624 2626 2602 2632 2665
refl 2620
law 2667
subst 2623 2619 2602 2666 2668
+ 2609 1
+ 51 2660
= 2670 2671
+ 51 5
+ 2673 1
= 2674 2628
all 2675
spec 23 51 2410
spec 2676 2601 2677
spec 2672 51 2678
subst 2618 2620 2603 2669 2679
refl 2614
law 2681
subst 2617 2613 2603 2680 2682
+ 2610 1
+ 51 2670
= 2684 2685
spec 2676 2602 2677
spec 2686 51 2687
subst 2612 2614 2604 2683 2688
= 2578 1414
= 2577 1
+ 51 51
+ 2601 2692
+ 2608 2692
= 2694 1
+ 51 2625
+ 1 2696
+ 51 2607
+ 51 2698
+ 5 2699
= 2700 1
+ 51 2626
+ 5 2698
+ 51 2703
= 2704 246
refl 2702
law 2706
subst 2705 2626 2602 2632 2707
spec 2629 2625 2631
subst 2701 2702 2603 2708 2709
+ 2600 2692
+ 1 2711
+ 2607 2692
+ 5 2713
= 2714 8
= 2713 1
+ 51 246
+ 1 2717
+ 51 2673
+ 5 2719
= 2720 1
+ 51 2639
+ 5 2673
+ 51 2723
= 2724 246
refl 2722
law 2726
subst 2725 2639 2625 2640 2727
spec 2629 246 2631
subst 2721 2722 2696 2728 2729
+ 1 2692
+ 1 2731
+ 5 2692
+ 5 2733
= 2734 8
= 2733 1
+ 51 1414
+ 51 1299
= 2738 246
refl 2737
law 2740
subst 2739 1414 246 2645 2741
spec 2629 51 2631
subst 2736 2737 2717 2742 2743
refl 2732
law 2745
subst 2735 2731 2717 2744 2746
spec 2651 2692 2653
subst 2716 2732 2718 2747 2748
subst 2716 2718 2696 2730 2749
refl 2712
law 2751
subst 2715 2711 2696 2750 2752
spec 2662 2692 2663
subst 2695 2712 2697 2753 2754
subst 2695 2697 2603 2710 2755
+ 2601 406
+ 2608 406
= 2758 2660
= 1 2692
= 2692 1
+ 51 0
s 2762
= 2763 208
add0 51
law 2765
refl 2763
law 2767
subst 2764 2762 51 2766 2768
addS 51 0
law 2770
subst 2761 2763 406 2769 2771
refl 2692
law 2773
subst 2760 2692 406 2772 2774
refl 2757
law 2776
subst 2759 406 2692 2775 2777
+ 1 406
= 2577 2779
= 2576 1
+ 51 2692
* 2782 1
* 2782 5
= 2784 1
* 2692 1
+ 55 2786
* 2692 5
+ 408 2788
= 2789 1
+ 1 2786
+ 5 2788
= 2792 8
= 2788 1
+ 55 55
+ 408 408
= 2796 1
+ 1 55
+ 5 408
= 2799 8
spec 56 1 2410
refl 2798
law 2802
subst 2800 55 1 2801 2803
+ 1 408
= 2796 2805
refl 2795
law 2807
subst 2806 55 1 2801 2808
subst 2797 2798 2600 2804 2809
= 2786 2795
* 2673 1
+ 55 59
= 2812 2813
all 2814
spec 80 51 2410
spec 2815 51 2816
spec 2811 1 2817
subst 2794 2795 2600 2810 2818
refl 2791
law 2820
subst 2793 2786 2600 2819 2821
+ 1 2788
= 2789 2823
refl 2787
law 2825
subst 2824 55 1 2801 2826
subst 2790 2791 2601 2822 2827
= 2783 2787
spec 2815 2692 2816
spec 2829 1 2830
subst 2785 2787 2601 2828 2831
= 2576 64
= 1295 1
+ 2692 51
+ 2692 1
= 2836 2717
spec 2676 51 2677
spec 2837 51 2838
s 2692
= 1 2835
= 2835 1
+ 2692 0
s 2843
= 2844 208
add0 2692
law 2846
refl 2844
law 2848
subst 2845 2843 2692 2847 2849
addS 2692 0
law 2851
subst 2842 2844 2840 2850 2852
refl 2835
law 2854
subst 2841 2835 2840 2853 2855
= 1295 208
refl 1295
law 2858
subst 2857 406 2692 2775 2859
subst 2834 2840 2835 2856 2860
subst 2834 2835 2782 2839 2861
refl 2137
law 2863
subst 2833 1295 2782 2862 2864
subst 2781 2783 2601 2832 2865
refl 2574
law 2867
subst 2780 2137 2601 2866 2868
subst 2691 2757 2693 2778 2869
subst 2691 2693 2603 2756 2870
subst 2690 2574 2603 2871 2597
subst 2579 2606 2604 2689 2872
subst 2605 2575 2604 2873 2597
* 2782 246
* 2782 2673
= 2876 1
+ 246 2696
+ 2673 2699
= 2879 1
+ 51 2697
+ 51 2700
= 2882 246
refl 2881
law 2884
subst 2883 2697 2603 2710 2885
spec 2676 1 2677
spec 2675 2696 2887
subst 2880 2881 2604 2886 2888
* 51 246
* 2692 246
+ 2890 2891
* 51 2673
* 2692 2673
+ 2893 2894
= 2895 1
+ 246 2891
+ 2673 2894
= 2898 2674
= 2894 1
+ 246 246
+ 2673 2673
= 2902 1
spec 2675 246 2887
subst 2903 2722 2696 2728 2904
+ 2890 2890
+ 2893 2893
= 2907 1
+ 246 2890
+ 2673 2893
= 2910 2674
= 2893 1
+ 1515 55
+ 1515 408
= 2914 1
+ 51 55
+ 51 408
= 2917 246
refl 2916
law 2919
subst 2918 55 1 2801 2920
= 2914 2805
spec 56 51 2410
refl 2913
law 2924
subst 2922 1515 51 2923 2925
subst 2915 2916 246 2921 2926
= 2890 2913
* 51 8
+ 408 55
= 2929 2930
all 2931
spec 74 51 2410
spec 2932 51 2933
spec 2928 1 2934
subst 2912 2913 246 2927 2935
refl 2909
law 2937
subst 2911 2890 246 2936 2938
+ 1 2893
= 2907 2940
refl 2906
law 2942
subst 2941 2890 246 2936 2943
subst 2908 2909 2901 2939 2944
spec 2811 246 2817
subst 2900 2906 2901 2945 2946
subst 2900 2901 2696 2905 2947
refl 2897
law 2949
subst 2899 2891 2696 2948 2950
+ 1 2894
= 2895 2952
refl 2892
law 2954
subst 2953 2890 246 2936 2955
subst 2896 2897 2878 2951 2956
spec 2829 246 2830
subst 2877 2892 2878 2957 2958
subst 2877 2878 2604 2889 2959
* 2782 208
* 2782 6
= 2962 2783
= 6 1
= 1 1299
= 1299 1
+ 1 0
s 2967
+ 5 0
s 2969
= 2970 208
add0 1
law 2972
refl 2968
law 2974
subst 2971 2967 1 2973 2975
addS 1 0
law 2977
subst 2966 2968 208 2976 2978
refl 1414
law 2980
subst 2965 1414 208 2979 2981
subst 2964 1414 246 2645 2982
refl 2961
law 2984
subst 2963 208 246 2983 2985
* 1 6
= 2572 2987
refl 2569
law 2989
subst 2988 1295 2782 2862 2990
subst 2573 2961 2875 2986 2991
subst 2573 2875 2604 2960 2992
subst 2573 2604 2575 2874 2993
subst 2573 2575 17 2599 2994
mp 2570 2571 2995
intro 2996
mp 2487 2568 2997
intro 2998
mp 2481 2410 2410
mp 2421 3000 2410
intro 3001
mp 2483 2999 3002
mp 89 2410 3003
intro 3004
gen 3005
mp 2423 2410 3006
intro 3007
dne 3008
intro 3009
mp 2424 2410 2410
intro 3011
intro 3012
mp 2426 2410 3013
intro 3014
dne 3015
mp 2424 3010 3016
intro 3017
mp 2419 2410 2410
intro 3019
intro 3020
mp 2426 2410 3021
intro 3022
dne 3023
mp 2419 3018 3024
intro 3025
mp 2428 2410 2410
intro 3027
intro 3028
mp 2430 2410 3029
intro 3030
dne 3031
spec 256 406 2410
mp 2390 3032 3033
mp 2427 3026 3034
intro 3035
= 8 406
imp 3037 89
all 3038
imp 3039 89
spec 229 1 2410
spec 228 406 3041
spec 622 1 2410
spec 621 406 3043
mp 2426 3034 3021
intro 3045
dne 3046
mp 2419 3044 3047
mp 3040 3042 3048
= 51 1
imp 3050 89
imp 3051 1497
imp 250 3052
spec 225 51 2410
spec 3053 1 3054
= 0 1
imp 3056 89
imp 3057 250
imp 112 3058
spec 225 0 2410
spec 3059 1 3060
spec 112 1 2410
mp 112 3061 3062
= 2137 142
imp 3064 89
all 3065
imp 3066 89
= 1304 1295
imp 3068 89
all 3069
imp 3070 89
spec 196 1295 2410
= 143 1295
imp 3073 89
all 3074
imp 3075 89
= 1304 321
imp 3077 89
all 3078
imp 3079 89
+ 321 1
= 3081 5
imp 3082 89
all 3083
imp 3084 89
= 1304 5
imp 3086 89
all 3087
imp 3088 89
imp 3085 3089
imp 3080 3090
= 1304 17
imp 3092 89
all 3093
imp 3094 89
imp 123 3089
imp 3095 3096
all 3097
spec 140 1296 2410
spec 3098 127 3099
spec 3091 1295 3100
mp 1308 3101 2410
= 127 1295
= 142 1
imp 3104 3085
spec 125 127 2410
spec 3105 1295 3106
= 1295 127
imp 3067 3108
imp 3108 3067
imp 3110 89
imp 3109 3111
= 407 142
imp 3113 89
all 3114
imp 3115 89
imp 1498 2434
imp 674 3117
all 3118
imp 3119 89
imp 3116 3120
imp 3121 89
imp 2141 2834
imp 2834 2141
imp 3124 89
imp 3123 3125
imp 3126 89
imp 1505 3127
imp 1720 3128
spec 2152 1295 2410
spec 3129 127 3130
mp 1720 3131 2410
mp 3122 3132 2410
mp 3109 2410 2410
intro 3134
intro 3135
mp 3112 3133 3136
intro 3137
dne 3138
mp 3067 3139 2410
subst 1714 1295 127 3140 2859
mp 3103 3107 3141
mp 3076 3102 3142
mp 3071 3072 3143
intro 3144
imp 206 3067
imp 3067 206
imp 3147 89
imp 3146 3148
= 2137 321
imp 3150 89
all 3151
imp 3152 89
imp 206 3153
imp 3153 206
imp 3155 89
imp 3154 3156
imp 3157 89
imp 2476 3158
= 1 321
imp 1252 3160
= 1461 423
imp 3162 89
all 3163
imp 3164 89
imp 3165 89
imp 315 3166
imp 3167 89
imp 599 3168
imp 3169 89
imp 3161 3170
imp 3171 89
= 70 423
imp 3173 89
all 3174
imp 3175 89
imp 206 3176
imp 3176 206
imp 3178 89
imp 3177 3179
imp 3180 89
imp 3172 3181
all 3182
spec 2340 127 2410
spec 3183 1295 3184
spec 3159 1 3185
mp 2431 3186 2410
mp 3146 2410 2410
intro 3188
intro 3189
mp 3149 3187 3190
intro 3191
dne 3192
mp 206 3193 2410
mp 3067 3145 3194
intro 3195
refl 0
law 3197
subst 206 0 1 2410 3198
mp 206 3196 3199
intro 3200
mp 3057 3063 3201
mp 250 3055 3202
refl 51
law 3204
subst 1061 51 1 2410 3205
mp 1061 2410 3206
intro 3207
mp 3051 3203 3208
mp 1497 3049 3209
mp 2477 3036 3210
intro 3211
dne 3212
mp 1061 2410 3213
intro 3214
mp 1061 2410 2410
intro 3216
mp 1498 3215 3217
intro 3218
dne 3219
subst 2476 1 51 3220 2410
mp 2464 2410 3221
intro 3222
gen 3223
mp 2433 2451 3224
intro 3225
dne 3226
intro 3227
intro 3228
intro 3229
intro 3230
gen 3231
gen 3232
gen 3233
mp 2409 2414 3234
intro 3235
+ 142 163
= 3237 1777
imp 3238 89
all 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
+ 0 1823
= 1832 3245
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
imp 3252 1765
spec 1786 5 2410
spec 3253 17 3254
+ 321 1821
= 3256 1824
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
all 3261
imp 3262 89
+ 17 1788
= 3264 1791
imp 3265 89
all 3266
imp 3267 89
imp 3268 89
all 3269
imp 3270 89
imp 1807 3271
all 3272
spec 1843 5 2410
spec 3273 1 3274
spec 1841 17 3275
+ 321 1823
= 1832 3277
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 1288 3284
+ 423 608
= 1776 3286
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
imp 2446 3293
all 3294
spec 1946 17 2410
spec 3295 5 3296
spec 3285 1 3297
mp 1472 3298 2410
mp 1943 3276 3299
subst 3263 1 0 2410 3300
mp 3244 3255 3301
intro 3302
mp 2333 2410 3303
imp 1251 206
= 1277 0
imp 3306 89
all 3307
imp 3308 89
imp 3309 89
imp 725 3310
imp 3311 89
imp 780 3312
imp 3313 89
imp 3305 3314
imp 3315 89
imp 3316 89
all 3317
imp 2325 89
all 3319
imp 3320 89
spec 1476 0 2410
spec 3321 5 3322
imp 1948 206
+ 1823 5
= 3325 0
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
imp 1257 3330
imp 3331 89
imp 666 3332
imp 3333 89
imp 3324 3334
imp 3335 89
imp 3336 206
spec 2327 17 2410
spec 3337 1 3338
mp 3316 3339 2410
= 3256 3245
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
imp 3347 119
imp 119 3347
imp 3349 89
imp 3348 3350
= 17 142
imp 1948 3352
= 453 142
imp 3354 89
all 3355
imp 3356 89
+ 1823 127
= 3358 321
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
imp 3357 3363
imp 3364 89
imp 666 3365
imp 3366 89
imp 3353 3367
imp 3368 89
+ 423 1788
+ 0 1790
= 3370 3371
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3378 1911
imp 1911 3378
imp 3380 89
imp 3379 3381
imp 3382 89
imp 3336 3383
imp 3369 3384
= 5 321
imp 2245 3386
= 2248 423
imp 3388 89
all 3389
imp 3390 89
imp 3391 89
imp 798 3392
imp 3393 89
imp 1236 3394
imp 3395 89
imp 3387 3396
imp 3397 89
imp 2245 206
= 2261 0
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
imp 1904 3404
imp 3405 89
imp 1236 3406
imp 3407 89
imp 3399 3408
imp 3409 89
+ 429 2273
+ 0 2275
= 3411 3412
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 3419 119
imp 119 3419
imp 3421 89
imp 3420 3422
imp 3423 89
imp 3410 3424
imp 3398 3425
all 3426
= 321 0
= 5 423
imp 3428 3429
= 246 423
imp 3431 89
all 3432
imp 3433 89
+ 2275 17
= 3435 429
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
imp 893 3440
imp 3441 89
imp 3434 3442
imp 3443 89
imp 3430 3444
imp 3445 89
imp 3428 1459
= 7 423
imp 3448 89
all 3449
imp 3450 89
+ 2275 5
= 3452 127
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
imp 3451 3457
imp 3458 89
imp 3434 3459
imp 3460 89
imp 3447 3461
imp 3462 89
* 429 5
+ 486 3464
* 429 1
+ 142 3466
= 3465 3467
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
imp 3474 119
imp 119 3474
imp 3476 89
imp 3475 3477
imp 3478 89
imp 3463 3479
imp 3446 3480
all 3481
all 3482
= 423 0
imp 3484 2246
= 246 429
imp 3486 89
all 3487
imp 3488 89
+ 3466 17
= 3490 142
imp 3491 89
all 3492
imp 3493 89
imp 3494 89
imp 485 3495
imp 3496 89
imp 3489 3497
imp 3498 89
imp 3485 3499
imp 3500 89
imp 3484 1459
= 7 429
imp 3503 89
all 3504
imp 3505 89
+ 3466 5
= 3507 127
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
imp 3506 3512
imp 3513 89
imp 3489 3514
imp 3515 89
imp 3502 3516
imp 3517 89
* 486 5
+ 321 3519
* 486 1
+ 142 3521
= 3520 3522
imp 3523 89
all 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 3529 119
imp 119 3529
imp 3531 89
imp 3530 3532
imp 3533 89
imp 3518 3534
imp 3501 3535
all 3536
all 3537
all 3538
spec 2294 17 2410
spec 3539 127 3540
spec 3483 0 3541
spec 3427 5 3542
spec 3385 1 3543
mp 2308 3544 2410
mp 3316 3545 2410
mp 3348 2410 2410
intro 3547
intro 3548
mp 3351 3546 3549
intro 3550
dne 3551
= 1823 5
imp 3553 89
all 3554
imp 3555 89
= 3264 3371
imp 3557 89
all 3558
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
imp 3556 3563
spec 1856 17 2410
spec 3564 127 3565
mp 2017 3566 2410
mp 3347 3552 3567
subst 1911 1 0 3340 3568
mp 1252 2410 3569
intro 3570
gen 3571
mp 3318 3323 3572
intro 3573
dne 3574
intro 3575
mp 2334 3304 3576
intro 3577
intro 3578
gen 3579
gen 3580
gen 3581
mp 2341 3236 3582
intro 3583
= 0 0
imp 1252 3585
+ 70 0
= 3587 0
imp 3588 89
all 3589
imp 3590 89
imp 3591 89
imp 599 3592
imp 3593 89
imp 599 3594
imp 3595 89
imp 3586 3596
imp 3597 89
= 2297 0
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
imp 949 3603
imp 3604 89
imp 780 3605
imp 3606 89
imp 1253 3607
imp 3608 89
imp 3316 119
imp 3609 3610
imp 1948 1252
= 1955 0
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
imp 1954 3617
imp 3618 89
imp 666 3619
imp 3620 89
imp 3612 3621
imp 3622 89
imp 3336 119
imp 3623 3624
all 3625
all 3611
all 3627
spec 2313 0 2410
spec 3628 5 3629
spec 3626 1 3630
spec 3611 0 3631
mp 2325 3632 2410
intro 3198
mp 3586 2410 3634
mp 599 2410 2410
* 5 0
+ 3637 0
= 3638 0
spec 3589 0 2410
* 17 0
+ 3641 0
= 3642 1
+ 0 0
add0 0
law 3645
= 3642 2967
mul0 5
law 3648
refl 3638
law 3650
subst 3647 3637 0 3649 3651
subst 3643 3644 0 3646 3652
mp 3639 3640 3653
intro 3654
mp 3591 3636 3655
intro 3656
intro 3657
mp 3595 3635 3658
intro 3659
mp 3598 3633 3660
intro 3661
gen 3662
gen 3663
mp 2328 3584 3664
intro 3665
imp 3357 2299
imp 3667 89
= 1955 321
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
imp 1954 3673
imp 3674 89
= 127 17
imp 1894 3670
imp 3677 89
imp 3676 89
imp 119 3679
= 320 321
imp 3681 89
all 3682
imp 3683 89
+ 1821 127
= 3685 321
imp 3686 89
imp 3684 3687
imp 3688 89
= 2497 423
imp 3690 89
all 3691
imp 3692 89
* 321 17
+ 3694 142
= 3695 423
imp 3696 89
imp 3693 3697
imp 3698 89
+ 1788 1
= 3700 423
imp 3701 89
imp 3451 3702
imp 3703 89
imp 3104 89
imp 37 3705
imp 3706 89
imp 3704 3707
imp 3699 3708
+ 424 1
= 3710 429
imp 3711 89
all 3712
imp 3713 89
* 423 127
+ 3715 321
= 3716 429
imp 3717 89
imp 3714 3718
imp 3719 89
+ 2273 1
= 3721 429
imp 3722 89
imp 3506 3723
imp 3724 89
= 321 1
imp 3726 89
imp 1910 3727
imp 3728 89
imp 3725 3729
imp 3720 3730
all 3731
= 453 486
imp 3733 89
all 3734
imp 3735 89
* 429 142
+ 3737 17
= 3738 486
imp 3739 89
imp 3736 3740
imp 3741 89
= 7 486
imp 3743 89
all 3744
imp 3745 89
+ 3464 1
= 3747 486
imp 3748 89
imp 3746 3749
imp 3750 89
= 142 5
imp 3752 1912
imp 3753 89
imp 3751 3754
imp 3742 3755
all 3756
all 3757
= 453 932
imp 3759 89
all 3760
imp 3761 89
* 486 127
+ 3763 17
= 3764 932
imp 3765 89
imp 3762 3766
imp 3767 89
= 7 932
imp 3769 89
all 3770
imp 3771 89
+ 3519 1
= 3773 932
imp 3774 89
imp 3772 3775
imp 3776 89
imp 3777 1914
imp 3768 3778
all 3779
all 3780
all 3781
v n10
= 1896 3783
imp 3784 89
imp 1894 3785
imp 3786 89
= 1905 3783
imp 3788 89
imp 1904 3789
imp 3790 89
imp 3791 1914
imp 3787 3792
all 3793
all 3794
all 3795
all 3796
spec 1921 321 2410
spec 3797 142 3798
spec 3782 5 3799
spec 3758 127 3800
spec 3732 1 3801
spec 3709 17 3802
mp 3689 3803 2410
mp 3678 3804 2410
mp 3676 2410 2410
intro 3806
intro 3807
mp 3680 3805 3808
intro 3809
dne 3810
intro 3811
mp 1894 2410 2410
mp 3669 3813 2410
intro 3814
mp 3678 3812 3815
mp 3676 2410 3816
intro 3817
gen 3818
mp 3671 2410 3819
intro 3820
dne 3821
intro 3822
mp 3672 2410 2410
intro 3824
intro 3825
mp 3674 2410 3826
intro 3827
dne 3828
mp 3672 3823 3829
intro 3830
mp 1954 2410 2410
intro 3832
intro 3833
mp 3674 2410 3834
intro 3835
dne 3836
mp 1954 3831 3837
intro 3838
= 5 142
imp 1948 3840
imp 666 3675
imp 3842 89
imp 3841 3843
mp 3842 2410 2410
intro 3845
intro 3846
mp 3844 2410 3847
intro 3848
dne 3849
= 0 127
imp 3851 89
= 2 142
imp 3853 89
all 3854
imp 3855 89
spec 3059 127 3060
spec 112 127 2410
mp 3856 3857 3858
subst 206 0 127 2410 3198
mp 1948 2410 3860
intro 3861
mp 3852 3859 3862
mp 666 3850 3863
mp 3675 3839 3864
intro 3865
mp 3357 2410 2410
mp 2298 3867 2410
intro 3868
mp 3668 3866 3869
mp 37 2410 3870
intro 3871
gen 3872
mp 2300 2410 3873
intro 3874
dne 3875
intro 3876
mp 2301 2410 2410
intro 3878
intro 3879
mp 2303 2410 3880
intro 3881
dne 3882
mp 2301 3877 3883
intro 3884
mp 949 2410 2410
intro 3886
intro 3887
mp 2303 2410 3888
intro 3889
dne 3890
mp 949 3885 3891
intro 3892
mp 2305 2410 2410
intro 3894
intro 3895
mp 2307 2410 3896
intro 3897
dne 3898
= 0 17
imp 3900 89
= 2 127
imp 3902 89
all 3903
imp 3904 89
spec 3059 17 3060
spec 112 17 2410
mp 3905 3906 3907
subst 206 0 17 2410 3198
mp 1251 2410 3909
intro 3910
mp 3901 3908 3911
mp 780 3899 3912
mp 2304 3893 3913
mp 119 2410 3914
intro 3915
mp 1276 2410 2410
intro 3917
intro 3918
mp 1287 2410 3919
intro 3920
dne 3921
mp 1251 3922 2410
refl 1
law 3924
subst 1499 1 127 3923 3925
mp 2296 2410 2410
intro 3927
intro 3928
mp 2307 2410 3929
intro 3930
dne 3931
mp 1251 3932 2410
subst 1911 127 1 3926 3933
mp 119 2410 3934
intro 3935
mp 2004 3916 3936
intro 3937
dne 3938
intro 3939
intro 3940
gen 3941
gen 3942
gen 3943
gen 3944
mp 2314 3666 3945
intro 3946
imp 2245 89
+ 127 2273
+ 17 2275
= 3949 3950
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
+ 142 3464
+ 17 3466
= 3958 3959
imp 3960 89
all 3961
imp 3962 89
imp 3963 89
all 3964
imp 3965 89
= 453 423
imp 3967 89
all 3968
imp 3969 89
imp 3451 1911
imp 3970 3971
imp 3966 3972
+ 127 3519
+ 17 3521
= 3974 3975
imp 3976 89
all 3977
imp 3978 89
imp 3979 89
all 3980
imp 3981 89
imp 3506 119
imp 485 3983
imp 3982 3984
all 3985
spec 2216 142 2410
spec 3986 5 3987
spec 3973 1 3988
= 2274 3950
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
+ 321 2275
= 3949 3997
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
+ 423 3466
= 3958 4005
imp 4006 89
all 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
+ 423 3464
= 4013 3959
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
imp 4020 3966
imp 4012 4021
+ 127 3521
= 3520 4023
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
= 3520 3975
imp 4031 89
all 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 3982 4037
imp 4030 4038
all 4039
* 932 5
+ 142 4041
* 932 1
+ 127 4043
= 4042 4044
imp 4045 89
all 4046
imp 4047 89
imp 4048 89
all 4049
imp 4050 89
+ 127 4041
+ 17 4043
= 4052 4053
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
= 4042 4053
imp 4061 89
all 4062
imp 4063 89
imp 4064 89
all 4065
imp 4066 89
imp 4060 4067
imp 4051 4068
all 4069
all 4070
spec 1819 142 2410
spec 4071 5 4072
spec 4040 127 4073
spec 4022 1 4074
imp 3428 2434
= 3452 321
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
imp 3451 4081
imp 4082 89
imp 3434 4083
imp 4084 89
imp 4076 4085
imp 4086 89
+ 17 3464
= 4088 4005
imp 4089 89
all 4090
imp 4091 89
imp 4092 89
all 4093
imp 4094 89
imp 4087 4095
+ 429 608
= 1776 4097
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
imp 3172 4104
all 4105
spec 1946 127 2410
spec 4106 142 4107
spec 4096 5 4108
mp 2259 4109 2410
mp 4004 4075 4110
+ 142 2273
= 4112 3950
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
+ 321 3466
= 4013 4120
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
+ 321 3464
= 4128 3959
imp 4129 89
all 4130
imp 4131 89
imp 4132 89
all 4133
imp 4134 89
imp 4135 4020
imp 4127 4136
+ 429 3519
= 4138 4023
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
all 4143
imp 4144 89
= 4138 3975
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
all 4150
imp 4151 89
imp 3982 4152
imp 4145 4153
all 4154
spec 4071 127 4072
spec 4155 17 4156
spec 4137 1 4157
mp 2283 4158 2410
+ 17 2273
= 4160 2276
imp 4161 89
all 4162
imp 4163 89
imp 4164 89
all 4165
imp 4166 89
+ 127 3464
= 4168 3959
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
+ 127 3466
= 4088 4176
imp 4177 89
all 4178
imp 4179 89
imp 4180 89
all 4181
imp 4182 89
imp 4175 4183
+ 17 3519
= 4185 4023
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
imp 3982 4192
all 4193
spec 1843 142 2410
spec 4194 1 4195
spec 4184 17 4196
imp 3428 1275
= 3452 142
imp 4199 89
all 4200
imp 4201 89
imp 4202 89
imp 3451 4203
imp 4204 89
imp 3434 4205
imp 4206 89
imp 4198 4207
imp 4208 89
= 4088 4120
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
imp 4209 4216
spec 3295 142 3296
spec 4217 1 4218
mp 2272 4219 2410
mp 4167 4197 4220
mp 4119 4159 4221
mp 3996 4111 4222
mp 3957 3989 4223
mp 2256 2410 2410
intro 4225
intro 4226
mp 2258 2410 4227
intro 4228
dne 4229
= 0 142
imp 4231 89
= 2 321
imp 4233 89
all 4234
imp 4235 89
spec 3059 142 3060
spec 112 142 2410
mp 4236 4237 4238
subst 206 0 142 2410 3198
mp 2245 2410 4240
intro 4241
mp 4232 4239 4242
mp 1236 4230 4243
mp 798 2410 2410
intro 4245
intro 4246
mp 2254 4244 4247
intro 4248
dne 4249
mp 798 4224 4250
mp 2269 2410 2410
intro 4252
intro 4253
mp 2271 2410 4254
intro 4255
dne 4256
mp 1236 4257 4243
mp 1904 2410 2410
intro 4259
intro 4260
mp 2267 4258 4261
intro 4262
dne 4263
mp 1904 4251 4264
mp 119 2410 4265
intro 4266
mp 2260 2410 2410
intro 4268
intro 4269
mp 2271 2410 4270
intro 4271
dne 4272
mp 2245 4273 2410
subst 1499 1 17 4274 3925
+ 321 2228
+ 142 48
= 4276 4277
imp 4278 89
all 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 4284 3676
imp 3676 4284
imp 4286 89
imp 4285 4287
+ 423 2228
= 4289 2230
imp 4290 89
all 4291
imp 4292 89
imp 4293 89
all 4294
imp 4295 89
imp 4296 3104
imp 3104 4296
imp 4298 89
imp 4297 4299
imp 4300 89
spec 2243 127 2410
spec 4301 17 4302
mp 4285 2410 2410
intro 4304
intro 4305
mp 4288 4303 4306
intro 4307
dne 4308
+ 423 69
+ 321 70
= 4310 4311
imp 4312 89
all 4313
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
subst 4318 142 0 2410 2410
mp 4284 4309 4319
subst 3104 17 1 4275 4320
mp 2247 2410 2410
intro 4322
intro 4323
mp 2258 2410 4324
intro 4325
dne 4326
mp 2245 4327 2410
subst 1911 127 1 4321 4328
mp 119 2410 4329
intro 4330
mp 3948 4267 4331
intro 4332
dne 4333
intro 4334
mp 2284 2410 4335
= 3949 2276
imp 4337 89
all 4338
imp 4339 89
imp 4340 89
all 4341
imp 4342 89
+ 127 2275
= 2274 4344
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
= 4013 3467
imp 4352 89
all 4353
imp 4354 89
imp 4355 89
all 4356
imp 4357 89
imp 3966 4020
imp 4358 4359
spec 4155 5 4156
spec 4360 17 4361
= 4088 3467
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 3966 4369
spec 4194 5 4195
spec 4370 127 4371
mp 4004 4372 4110
mp 4351 4362 4373
subst 1459 5 1 2410 2594
subst 4216 1 5 4375 4220
mp 4343 4374 4376
intro 4377
mp 2285 4336 4378
intro 4379
intro 4380
intro 4381
gen 4382
gen 4383
gen 4384
gen 4385
gen 4386
mp 2295 3947 4387
intro 4388
* 0 17
+ 142 4390
= 4391 1
= 2229 1
+ 17 0
add0 17
law 4395
= 2229 128
spec 49 1 2410
refl 2230
law 4399
subst 4397 48 0 4398 4400
subst 4393 4394 17 4396 4401
subst 4392 2230 17 4402 2410
= 1 4391
+ 127 0
add0 127
law 4406
= 4391 143
spec 49 5 2410
refl 2229
law 4410
subst 4408 2228 0 4409 4411
subst 4392 4405 127 4407 4412
subst 4404 2229 127 4413 4411
subst 3104 2229 17 4403 4414
mp 3676 2410 4415
intro 4416
gen 4417
mp 2233 2410 4418
intro 4419
dne 4420
mp 37 2410 4421
intro 4422
gen 4423
mp 2236 2410 4424
intro 4425
dne 4426
intro 4427
mp 2238 2410 4428
+ 142 2228
= 4430 2230
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
all 4435
imp 4436 89
+ 17 2228
= 4438 2230
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
spec 2226 0 2410
spec 4445 5 4446
subst 4437 5 1 2410 4447
intro 4448
mp 2239 4429 4449
intro 4450
gen 4451
gen 4452
mp 2244 4389 4453
intro 4454
+ 5 3641
+ 5 70
= 4456 4457
imp 4458 89
all 4459
imp 4460 89
spec 2223 0 2410
+ 1 3637
= 4463 4463
spec 4459 0 2410
refl 4463
law 4466
mp 4464 4465 4467
intro 4468
mp 4461 4462 4469
intro 4470
gen 4471
gen 4472
mp 2227 4455 4473
intro 4474
imp 627 1911
imp 136 4476
spec 229 5 2410
spec 4477 1 4478
+ 5 142
= 453 4480
imp 4481 89
all 4482
imp 4483 89
imp 4484 136
imp 1814 4485
+ 5 321
= 184 4487
imp 4488 89
all 4489
imp 4490 89
imp 4491 123
imp 3957 4492
all 4493
spec 2210 17 2410
spec 4494 5 4495
spec 4486 1 4496
mp 1831 4497 2410
= 128 2202
imp 4499 89
all 4500
imp 4501 89
= 453 5
imp 4503 89
all 4504
imp 4505 89
imp 846 4506
imp 3357 4507
= 320 17
imp 4509 89
all 4510
imp 4511 89
= 320 5
imp 4513 89
all 4514
imp 4515 89
imp 123 4516
imp 4512 4517
all 4518
spec 140 6 2410
spec 4519 17 4520
spec 4508 42 4521
mp 949 4522 2410
= 25 42
spec 4500 1 2410
+ 1 127
= 128 4526
spec 15 17 2410
spec 4527 1 4528
mp 4524 4525 4529
intro 4530
mp 4502 4523 4531
mp 2206 4498 4532
mp 123 4479 4533
= 7 2156
imp 4535 89
all 4536
imp 4537 89
= 184 4480
imp 4539 89
all 4540
imp 4541 89
imp 4542 123
imp 1807 4543
spec 4494 1 4495
spec 4544 5 4545
+ 142 1790
= 3264 4547
imp 4548 89
all 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
imp 1814 4554
= 4160 4344
imp 4556 89
all 4557
imp 4558 89
imp 4559 89
all 4560
imp 4561 89
imp 3957 4562
all 4563
spec 1843 17 2410
spec 4564 5 4565
spec 4555 1 4566
mp 1831 4567 2410
mp 1840 4546 4568
= 128 2156
imp 4570 89
all 4571
imp 4572 89
imp 846 201
imp 1954 4574
+ 5 17
= 453 17
imp 4577 89
all 4578
imp 4579 89
imp 123 4506
imp 4580 4581
all 4582
spec 140 208 2410
spec 4583 17 4584
spec 4575 4576 4585
mp 725 4586 2410
= 18 4576
spec 4571 5 2410
spec 4527 5 4528
mp 4588 4589 4590
intro 4591
mp 4573 4587 4592
mp 4538 4569 4593
mp 219 4534 4594
intro 4595
intro 4596
intro 4597
gen 4598
gen 4599
gen 4600
mp 2217 4475 4601
intro 4602
= 184 17
imp 4604 89
all 4605
imp 4606 89
spec 196 5 2410
+ 2202 1
= 4609 17
imp 4610 89
all 4611
imp 4612 89
= 453 2154
imp 4614 89
all 4615
imp 4616 89
+ 2154 1
= 4618 5
imp 4619 89
all 4620
imp 4621 89
imp 4622 4506
imp 4617 4623
spec 4519 42 4520
spec 4624 5 4625
mp 2206 4626 2410
imp 201 4622
imp 1807 4628
+ 17 321
+ 4630 1
= 4631 5
imp 4632 89
all 4633
imp 4634 89
imp 201 4635
imp 3957 4636
all 4637
spec 2200 17 2410
spec 4638 1 4639
spec 4629 5 4640
mp 1840 4641 4568
imp 635 725
spec 317 5 2410
spec 4643 1 4644
mp 215 4645 2410
mp 315 4642 4646
mp 4613 4627 4647
mp 4607 4608 4648
intro 4649
dne 4650
intro 4651
intro 4652
gen 4653
gen 4654
gen 4655
mp 2211 4603 4656
intro 4657
= 25 183
imp 4659 89
all 4660
imp 4661 89
= 128 258
imp 4663 89
all 4664
imp 4665 89
imp 4506 136
imp 4666 4667
= 143 17
imp 4669 89
all 4670
imp 4671 89
imp 123 846
imp 4672 4673
all 4674
spec 140 5 2410
spec 4675 6 4676
spec 4668 1 4677
spec 117 5 2410
mp 4662 4678 4679
mp 201 4680 2410
+ 127 142
+ 4682 1
= 4683 17
imp 4684 89
all 4685
imp 4686 89
= 174 17
imp 4688 89
all 4689
imp 4690 89
= 4683 150
imp 4692 89
all 4693
imp 4694 89
+ 142 321
+ 4696 1
= 4697 148
imp 4698 89
all 4699
imp 4700 89
= 149 5
imp 4702 89
all 4703
imp 4704 89
= 4697 5
imp 4706 89
all 4707
imp 4708 89
imp 4705 4709
imp 4701 4710
+ 321 423
+ 4712 1
= 4713 17
imp 4714 89
all 4715
imp 4716 89
= 4713 5
imp 4718 89
all 4719
imp 4720 89
imp 123 4721
imp 4717 4722
all 4723
spec 140 2156 2410
spec 4724 25 4725
spec 4711 5 4726
= 128 127
imp 4728 89
all 4729
imp 4730 89
= 143 142
imp 4732 89
all 4733
imp 4734 89
+ 142 5
= 4697 4736
imp 4737 89
all 4738
imp 4739 89
imp 3085 4740
imp 4735 4741
= 3081 321
imp 4743 89
all 4744
imp 4745 89
+ 321 17
+ 4747 1
= 4748 762
imp 4749 89
all 4750
imp 4751 89
imp 123 4752
imp 4746 4753
all 4754
+ 423 1
= 4756 127
imp 4757 89
all 4758
imp 4759 89
+ 423 17
+ 4761 1
= 4762 150
imp 4763 89
all 4764
imp 4765 89
imp 123 4766
imp 4760 4767
all 4768
all 4769
spec 159 17 2410
spec 4770 17 4771
spec 4755 127 4772
spec 4742 1 4773
spec 107 17 2410
mp 4731 4774 4775
= 1790 5
imp 4777 89
all 4778
imp 4779 89
imp 207 3085
imp 4780 4781
spec 558 127 2410
spec 4782 1 4783
+ 148 1790
= 1789 4785
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
imp 4792 3556
imp 3556 4792
imp 4794 89
imp 4793 4795
+ 4747 2275
= 2274 4797
imp 4798 89
all 4799
imp 4800 89
imp 4801 89
all 4802
imp 4803 89
imp 4804 4780
imp 4780 4804
imp 4806 89
imp 4805 4807
imp 4808 89
+ 2175 3466
= 4168 4810
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
all 4815
imp 4816 89
= 2275 5
imp 4818 89
all 4819
imp 4820 89
imp 4817 4821
imp 4821 4817
imp 4823 89
imp 4822 4824
imp 4825 89
all 4826
spec 2190 127 2410
spec 4827 17 4828
spec 4809 1 4829
mp 4793 2410 2410
intro 4831
intro 4832
mp 4796 4830 4833
intro 4834
dne 4835
= 1 150
refl 25
law 4838
subst 4837 25 5 2410 4839
subst 3996 5 25 4840 2410
mp 4792 4836 4841
mp 3556 4784 4842
mp 207 4843 2410
mp 846 4776 4844
mp 4695 4727 4845
= 150 1
imp 4847 4705
spec 125 25 2410
spec 4848 5 4849
mp 120 4850 2410
mp 4691 4846 4851
intro 4852
= 127 1
imp 4854 89
imp 4516 4855
spec 204 17 2410
spec 4856 5 4857
mp 4580 4858 2410
= 4405 1
= 4405 128
subst 1499 1 0 2410 3925
refl 4394
law 4863
subst 4861 0 1 4862 4864
subst 4860 25 5 2410 4865
= 1 4405
subst 4867 4394 17 4396 4864
subst 4854 4394 5 4866 4868
mp 37 4859 4869
intro 4870
mp 207 4853 4871
mp 4687 2410 4872
intro 4873
gen 4874
mp 122 4681 4875
intro 4876
dne 4877
intro 4878
intro 4879
gen 4880
gen 4881
gen 4882
mp 2201 4658 4883
intro 4884
imp 3563 3556
spec 1786 17 2410
spec 4886 1 4887
+ 2175 1821
+ 4405 1823
= 4889 4890
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
all 4895
imp 4896 89
+ 2156 1788
+ 4394 1790
= 4898 4899
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
= 1799 3371
imp 4907 89
all 4908
imp 4909 89
imp 4910 89
all 4911
imp 4912 89
imp 4906 4913
+ 2154 2273
+ 2156 2275
= 4915 4916
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
all 4921
imp 4922 89
= 4112 4344
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
imp 4923 4930
all 4931
+ 2154 3464
+ 2156 3466
= 4933 4934
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
= 3958 4176
imp 4942 89
all 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
imp 4941 4948
all 4949
all 4950
spec 2168 17 2410
spec 4951 1 4952
spec 4932 0 4953
spec 4914 5 4954
+ 142 127
+ 4956 1788
= 4957 1800
imp 4958 89
all 4959
imp 4960 89
imp 4961 89
all 4962
imp 4963 89
= 1 4394
add0 5
law 4966
refl 2969
law 4968
subst 4965 2969 5 4967 4969
refl 8
law 4971
spec 4555 8 4566
mp 2183 4973 2410
subst 4554 8 8 4972 4974
subst 4964 5 2969 4970 4975
mp 4897 4955 4976
mp 3252 4888 4977
intro 4978
mp 2184 2410 4979
= 4889 1833
imp 4981 89
all 4982
imp 4983 89
imp 4984 89
all 4985
imp 4986 89
+ 4956 1790
= 3264 4988
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
imp 4964 4995
spec 4564 8 4565
spec 4996 5 4997
+ 142 0
+ 4999 1790
= 3264 5000
imp 5001 89
all 5002
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
imp 4913 4906
imp 4930 4923
all 5009
imp 4948 4941
all 5011
all 5012
spec 2173 17 2410
spec 5013 1 5014
spec 5010 0 5015
spec 5008 5 5016
spec 3564 1 3565
mp 1765 5018 2410
mp 3252 5017 5019
subst 5007 8 8 4972 5020
subst 4964 2969 5 4967 5021
mp 4987 4998 5022
intro 5023
mp 2185 4980 5024
intro 5025
gen 5026
gen 5027
gen 5028
mp 2191 4885 5029
intro 5030
+ 127 321
+ 5032 2273
+ 4682 2275
= 5033 5034
imp 5035 89
all 5036
imp 5037 89
imp 5038 89
all 5039
imp 5040 89
+ 142 423
+ 5042 3464
+ 4696 3466
= 5043 5044
imp 5045 89
all 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
* 423 17
+ 5032 5052
= 5053 5034
imp 5054 89
all 5055
imp 5056 89
spec 5049 5 2410
spec 5055 1 2410
= 5053 1
+ 17 1789
+ 321 5052
+ 127 5062
= 5063 1
+ 17 1791
+ 127 4112
= 5066 1
* 1 321
+ 5068 2156
+ 4682 2273
= 1 5070
= 5070 1
+ 2156 5068
+ 4682 1018
= 5074 1
+ 5068 127
+ 17 5076
+ 1018 1
+ 127 5078
+ 1018 128
= 5079 5080
+ 142 8
+ 5 143
= 5082 5083
all 5084
spec 34 17 2410
spec 5085 5068 5086
spec 5081 127 5087
+ 127 5068
+ 17 5089
+ 142 1018
+ 127 5091
= 5092 128
+ 1 142
= 143 5094
spec 15 127 2410
spec 5095 5068 5096
refl 5090
law 5098
subst 5093 5089 5076 5097 5099
+ 127 143
= 4683 5101
+ 4736 1
= 5103 5082
all 5104
spec 23 17 2410
spec 5105 127 5106
spec 5102 5068 5107
subst 5075 5090 5077 5100 5108
subst 5075 5077 5069 5088 5109
= 5070 4683
* 1 423
= 2275 5112
spec 66 321 2410
spec 5113 1 5114
refl 2157
law 5116
subst 5111 1790 5068 5115 5117
subst 5072 5073 5069 5110 5118
subst 5071 2157 5069 5119 5117
= 5066 128
= 4112 1
= 4112 143
refl 1791
law 5124
subst 5123 1790 5068 5115 5125
subst 5122 5089 5076 5097 5126
refl 5065
law 5128
subst 5121 1791 5076 5127 5129
subst 5067 5077 5069 5088 5130
subst 5067 5069 2157 5120 5131
= 5063 128
refl 5061
law 5134
subst 5133 1789 1791 2410 5135
subst 5064 5065 2157 5132 5136
+ 564 2154
= 1 5063
+ 564 142
+ 17 5140
* 17 423
+ 5142 1
+ 127 5143
+ 5142 128
= 5144 5145
spec 5085 564 5086
spec 5146 142 5147
= 5062 1
+ 142 564
+ 1 321
= 3081 5151
spec 15 142 2410
spec 5152 564 5153
= 5062 3081
spec 5113 5 5114
refl 1789
law 5157
subst 5155 1788 564 5156 5158
subst 5149 5150 5140 5154 5159
subst 5133 1789 5140 5160 5135
subst 5064 5141 5138 5148 5161
subst 5139 5061 5138 5162 5135
+ 2154 564
+ 5032 5142
= 5165 1
+ 17 5150
+ 321 5142
+ 127 5168
= 5169 128
refl 5167
law 5171
subst 5170 5150 5140 5154 5172
+ 5032 1
+ 127 3081
= 5174 5175
spec 5105 142 5106
spec 5176 564 5177
subst 5166 5167 5141 5173 5178
subst 5166 5141 5138 5148 5179
= 5053 5174
refl 2155
law 5182
subst 5181 1788 564 5156 5183
subst 5060 5164 5138 5180 5184
subst 5060 5138 5061 5163 5185
subst 5060 5061 2157 5137 5186
mp 2158 5059 5187
intro 5188
mp 5057 5058 5189
intro 5190
mp 5051 2410 5191
intro 5192
gen 5193
mp 1794 2410 5194
intro 5195
dne 5196
mp 5041 2410 5197
intro 5198
gen 5199
mp 1797 2410 5200
intro 5201
dne 5202
intro 5203
gen 5204
gen 5205
gen 5206
gen 5207
mp 2174 5031 5208
intro 5209
= 5062 2276
imp 5211 89
all 5212
imp 5213 89
spec 4125 5 2410
spec 5212 1 2410
= 5061 5065
+ 1 5062
+ 1 4112
= 5218 5219
= 5062 4112
imp 5220 5221
* 429 127
+ 423 5223
+ 1 5224
= 5225 13
= 5224 5
imp 5226 5227
all 5228
spec 46 1789 2410
spec 5229 1791 5230
spec 5222 17 5231
= 1 5066
subst 5233 5065 5069 5131 5129
subst 5072 5069 5065 5234 5119
subst 5060 2157 5065 5235 2410
= 1 5053
subst 5237 2155 5138 5185 5183
subst 5064 5138 2155 5238 5162
subst 5064 2155 5065 5236 5239
mp 5217 5232 5240
mp 1792 5216 5241
intro 5242
mp 5214 5215 5243
intro 5244
mp 4127 2410 5245
intro 5246
gen 5247
mp 2160 2410 5248
intro 5249
dne 5250
mp 2283 2410 5251
intro 5252
gen 5253
mp 2163 2410 5254
intro 5255
dne 5256
intro 5257
gen 5258
gen 5259
gen 5260
gen 5261
mp 2169 5210 5262
intro 5263
mp 1502 2410 2410
intro 5265
intro 5266
mp 1504 2410 5267
intro 5268
dne 5269
spec 1501 5 5270
mp 555 5271 2410
= 51 5
imp 1497 3051
spec 204 51 2410
spec 5274 5 5275
mp 1589 2410 2410
intro 5277
intro 5278
mp 1699 2410 5279
intro 5280
dne 5281
mp 1589 5276 5282
subst 1459 5 51 2410 2594
mp 5273 5283 5284
intro 5285
mp 1579 5272 5286
intro 5287
mp 2146 2410 5288
spec 92 5 2410
subst 1765 5 1 2410 5290
intro 5291
mp 2054 5289 5292
intro 5293
intro 5294
intro 5295
gen 5296
gen 5297
mp 2153 5264 5298
intro 5299
imp 428 1397
all 5301
all 5302
imp 5303 470
imp 5304 89
imp 5305 89
imp 422 5306
imp 5307 89
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
imp 5314 2142
all 5315
imp 2144 5316
all 5317
imp 563 1397
all 5319
all 5320
imp 5321 1049
imp 5322 89
imp 5323 89
imp 422 5324
imp 5325 89
imp 5326 89
all 5327
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
imp 5332 2142
all 5333
ind 2144
= 2137 51
imp 5336 89
all 5337
imp 5338 89
spec 1507 1295 2410
mp 1720 5340 2410
imp 5332 1061
spec 1063 406 2410
spec 5342 1 5343
mp 5332 5344 2410
subst 2141 1 51 5345 2410
mp 5339 5341 5346
intro 5347
intro 5348
gen 5349
mp 5334 5335 5350
imp 1400 521
imp 5352 89
imp 5353 89
imp 422 5354
imp 5355 89
imp 5356 89
all 5357
imp 5358 89
imp 5359 89
all 5360
imp 5361 89
* 1 406
= 5 5363
imp 5364 89
imp 5362 5365
imp 5366 89
imp 5367 89
all 5368
= 184 2535
imp 5370 89
all 5371
imp 5372 89
imp 5373 1397
all 5374
all 5375
s 322
* 5377 5
s 5378
= 453 5379
imp 5380 89
all 5381
imp 5382 89
* 1 5379
+ 5384 127
= 17 5385
imp 5386 89
all 5387
imp 5388 89
imp 5389 89
imp 5383 5390
imp 5391 89
imp 5392 89
imp 5376 5393
imp 5394 89
imp 5395 89
imp 422 5396
imp 5397 89
imp 5398 89
all 5399
imp 5400 89
imp 5401 89
all 5402
imp 5403 89
imp 1175 1397
all 5405
all 5406
= 453 1180
imp 5408 89
all 5409
imp 5410 89
+ 1185 127
= 17 5412
imp 5413 89
all 5414
imp 5415 89
imp 5416 89
imp 5411 5417
imp 5418 89
imp 5419 89
imp 5407 5420
imp 5421 89
imp 5422 89
imp 422 5423
imp 5424 89
imp 5425 89
all 5426
imp 5427 89
imp 5428 89
all 5429
imp 5430 89
imp 5431 5365
imp 5432 89
imp 5433 89
all 5434
imp 5435 89
imp 5404 5436
imp 5369 89
imp 5314 5438
all 5439
spec 543 406 2410
spec 5440 5 5441
spec 5437 1 5442
mp 5314 5443 2410
= 2137 17
imp 5445 89
all 5446
imp 5447 89
imp 5448 89
subst 1459 5 5363 2410 2594
= 2137 406
imp 5451 89
all 5452
imp 5453 89
imp 5454 89
= 2137 69
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
imp 2142 5460
imp 5449 5461
imp 1720 5462
all 5463
spec 2121 1295 2410
spec 5464 1 5465
spec 5463 406 5466
mp 1720 5467 2410
imp 5431 2142
spec 5469 1 2410
mp 5362 5470 2410
mp 2142 5468 5471
+ 1295 1
= 5473 406
imp 5474 89
all 5475
imp 5476 89
spec 196 406 2410
= 5473 1295
imp 5479 89
all 5480
imp 5481 89
= 5473 5
imp 5483 89
all 5484
imp 5485 89
imp 5486 5486
imp 5482 5487
= 5473 17
imp 5489 89
all 5490
imp 5491 89
imp 123 5486
imp 5492 5493
all 5494
spec 140 1295 2410
spec 5495 1295 5496
spec 5488 406 5497
spec 107 1295 2410
mp 5482 5498 5499
imp 1309 89
imp 207 5486
imp 2141 5502
spec 558 1295 2410
spec 5503 406 5504
mp 5454 5505 2410
= 0 406
imp 250 3057
spec 204 0 2410
spec 5508 406 5509
spec 256 51 2410
mp 1314 5510 5511
refl 406
law 5513
subst 2477 406 0 2410 5514
mp 5507 5512 5515
intro 5516
mp 5501 5506 5517
mp 5477 5500 5518
mp 5477 5478 5519
intro 5520
mp 5455 5472 5521
subst 2142 5363 5 5450 5522
intro 5523
mp 5364 2410 2410
intro 5525
intro 5526
mp 5366 2410 5527
intro 5528
dne 5529
mp 5364 5524 5530
intro 5531
mp 5362 2410 2410
intro 5533
intro 5534
mp 5366 2410 5535
intro 5536
dne 5537
mp 5362 5532 5538
intro 5539
mp 5367 5540 2410
mp 5449 2410 5541
intro 5542
gen 5543
mp 5369 5444 5544
intro 5545
dne 5546
intro 5547
gen 5548
intro 5549
gen 5550
mp 5318 5351 5551
mp 2145 5300 5552
intro 5553
imp 616 1765
imp 1765 616
imp 5556 89
imp 5555 5557
imp 784 2076
all 5559
imp 674 1061
imp 631 5561
all 5562
= 59 161
imp 5564 89
all 5565
imp 5566 89
imp 5567 631
imp 631 5567
imp 5569 89
imp 5568 5570
imp 5571 89
imp 5563 5572
all 5573
spec 2102 5 2410
spec 5574 1 5575
spec 2100 17 5576
mp 3119 2410 2410
intro 5578
intro 5579
mp 3121 2410 5580
intro 5581
dne 5582
spec 3118 1 5583
mp 784 5584 2410
mp 1498 5585 2410
subst 784 1 127 5586 2410
mp 1848 2410 5587
intro 5588
dne 5589
intro 5590
intro 5591
gen 5592
mp 5560 5577 5593
mp 5555 2410 2410
intro 5595
intro 5596
mp 5558 5594 5597
intro 5598
dne 5599
mp 616 5600 2410
mp 1765 2410 5601
intro 5602
intro 5603
intro 5604
intro 5605
gen 5606
gen 5607
gen 5608
mp 2122 5554 5609
intro 5610
imp 2045 631
imp 631 2045
imp 5613 89
imp 5612 5614
* 127 142
= 59 5616
imp 5617 89
all 5618
imp 5619 89
imp 5620 718
imp 718 5620
imp 5622 89
imp 5621 5623
imp 5624 89
imp 5563 5625
imp 5567 784
imp 784 5567
imp 5628 89
imp 5627 5629
imp 5630 89
imp 2078 5631
all 5632
spec 2090 5 2410
spec 5633 17 5634
spec 5626 1 5635
mp 2094 5636 2410
mp 5612 2410 2410
intro 5638
intro 5639
mp 5615 5637 5640
intro 5641
dne 5642
* 5 17
= 608 533
spec 66 17 2410
spec 5645 5 5646
subst 555 69 5644 5647 2410
mp 2045 5643 5648
intro 5649
mp 2095 2410 5650
= 1 655
refl 69
law 5653
subst 5652 69 5644 5647 5654
= 70 163
imp 5656 89
all 5657
imp 5658 89
imp 2332 5659
spec 619 1 2410
spec 618 5 5661
spec 5660 17 5662
mp 631 5663 2410
subst 555 5644 69 5655 5664
intro 5665
mp 2096 5651 5666
intro 5667
intro 5668
gen 5669
gen 5670
gen 5671
mp 2103 5611 5672
intro 5673
* 17 51
spec 53 17 2410
= 59 163
imp 5677 89
all 5678
imp 5679 89
imp 718 1491
imp 631 5681
all 5682
imp 5683 89
imp 2063 5684
imp 5685 89
imp 5686 89
imp 97 5687
imp 5688 89
= 55 127
imp 5690 89
all 5691
imp 5692 89
imp 784 1491
imp 718 5694
all 5695
imp 5696 89
imp 5693 5697
imp 5698 89
imp 5699 89
imp 2063 5700
imp 5701 89
= 59 1895
imp 5703 89
all 5704
imp 5705 89
* 142 51
= 59 5707
imp 5708 89
all 5709
imp 5710 89
imp 5706 5711
imp 5567 5712
imp 5702 5713
= 55 142
imp 5715 89
all 5716
imp 5717 89
imp 674 1491
imp 784 5719
all 5720
imp 5721 89
imp 5718 5722
imp 5723 89
imp 5724 89
imp 5693 5725
imp 5726 89
= 59 5675
imp 5728 89
all 5729
imp 5730 89
imp 2040 5731
imp 2045 5732
imp 5727 5733
all 5734
imp 2021 784
imp 674 5736
all 5737
imp 5738 89
imp 2013 5739
imp 5740 89
imp 5741 89
imp 2017 5742
imp 5743 89
imp 2035 2045
imp 2040 5745
imp 5744 5746
all 5747
all 5748
spec 2052 1 2410
spec 2051 5 5750
spec 5749 51 5751
spec 5735 17 5752
spec 5714 1 5753
spec 2074 1 2410
spec 2073 5 5755
mp 2078 5756 2410
mp 5689 5754 5757
* 1 17
= 5759 70
spec 5678 17 2410
= 1 163
spec 5645 1 5646
refl 70
law 5764
subst 5762 70 5759 5763 5765
mp 5760 5761 5766
intro 5767
mp 5680 5758 5768
mp 2082 5769 2410
subst 555 5675 17 5676 5770
intro 5771
mp 2083 2410 5772
= 70 142
imp 5774 89
all 5775
imp 5776 89
= 70 1821
imp 5778 89
all 5779
imp 5780 89
imp 5777 5781
spec 618 17 5661
spec 5782 5 5783
mp 718 5784 2410
intro 5785
mp 2084 5773 5786
intro 5787
intro 5788
gen 5789
gen 5790
gen 5791
mp 2091 5674 5792
intro 5793
spec 97 5 2410
mp 2063 2410 5795
spec 97 1 2410
mp 97 2410 5797
spec 2055 1 2410
spec 2054 51 5799
spec 5559 1 2410
mp 718 5801 2410
mp 631 5802 2410
mp 1061 5800 5803
intro 5804
intro 5805
gen 5806
mp 2066 5798 5807
intro 5808
mp 2069 5796 5809
intro 5810
intro 5811
gen 5812
gen 5813
mp 2075 5794 5814
intro 5815
gen 5292
gen 5817
mp 2056 5816 5818
intro 5819
* 127 423
= 59 5821
imp 5822 89
all 5823
imp 5824 89
= 59 982
imp 5826 89
all 5827
imp 5828 89
* 142 429
= 59 5830
imp 5831 89
all 5832
imp 5833 89
* 142 423
= 59 5835
imp 5836 89
all 5837
imp 5838 89
imp 5839 631
imp 5834 5840
all 5841
imp 5842 89
imp 5829 5843
imp 5844 89
imp 5845 89
imp 5825 5846
imp 5847 89
imp 5848 89
all 5849
* 321 486
= 59 5851
imp 5852 89
all 5853
imp 5854 89
imp 5855 1736
all 5856
imp 5857 89
imp 631 5858
imp 5859 89
imp 5860 89
imp 5834 5861
imp 5862 89
imp 5863 89
all 5864
imp 5865 89
* 5 127
* 5 142
spec 1988 5868 2410
spec 5866 5867 5869
= 70 5616
imp 5871 89
all 5872
imp 5873 89
= 608 982
imp 5875 89
all 5876
imp 5877 89
= 608 5821
imp 5879 89
all 5880
imp 5881 89
mp 5845 2410 2410
intro 5883
intro 5884
mp 5847 2410 5885
intro 5886
dne 5887
mp 5842 2410 2410
intro 5889
intro 5890
mp 5844 5888 5891
intro 5892
dne 5893
spec 5841 17 5894
= 2031 2031
spec 5880 321 2410
refl 2031
law 5898
mp 5896 5897 5899
intro 5900
mp 5882 5895 5901
= 2036 2036
spec 5876 142 2410
refl 2036
law 5905
mp 5903 5904 5906
intro 5907
mp 5878 5902 5908
* 142 321
= 608 5910
imp 5911 89
all 5912
imp 5913 89
= 70 5910
imp 5915 89
all 5916
imp 5917 89
imp 1765 3556
imp 1848 5919
= 1790 17
imp 5921 89
all 5922
imp 5923 89
imp 555 4780
imp 5924 5925
all 5926
spec 1993 17 2410
spec 5927 5 5928
spec 5920 5616 5929
= 608 5835
imp 5931 89
all 5932
imp 5933 89
= 608 5830
imp 5935 89
all 5936
imp 5937 89
* 321 429
= 59 5939
imp 5940 89
all 5941
imp 5942 89
imp 5943 718
imp 5855 5944
= 70 5835
imp 5946 89
all 5947
imp 5948 89
all 5945
imp 5950 89
imp 5949 5951
= 70 5830
imp 5953 89
all 5954
imp 5955 89
imp 5952 89
imp 5957 89
imp 5956 5958
mp 5957 2410 2410
intro 5960
intro 5961
mp 5959 2410 5962
intro 5963
dne 5964
mp 5950 2410 2410
intro 5966
intro 5967
mp 5952 5965 5968
intro 5969
dne 5970
spec 5945 17 5971
mp 5938 5972 2410
mp 5934 5973 2410
mp 612 5930 5974
* 321 423
= 59 5976
imp 5977 89
all 5978
imp 5979 89
* 3694 1
= 5981 1788
imp 5982 89
all 5983
imp 5984 89
imp 555 5985
* 5052 1
= 5987 2273
imp 5988 89
all 5989
imp 5990 89
imp 555 5991
all 5992
spec 2002 127 2410
spec 5993 1 5994
spec 5986 142 5995
= 59 429
imp 5997 89
all 5998
imp 5999 89
= 59 486
imp 6001 89
all 6002
imp 6003 89
imp 6000 2021
imp 6004 6005
= 1790 423
imp 6007 89
all 6008
imp 6009 89
all 6006
imp 6011 89
imp 6010 6012
= 1790 429
imp 6014 89
all 6015
imp 6016 89
imp 6013 89
imp 6018 89
imp 6017 6019
mp 6018 2410 2410
intro 6021
intro 6022
mp 6020 2410 6023
intro 6024
dne 6025
mp 6011 2410 2410
intro 6027
intro 6028
mp 6013 6026 6029
intro 6030
dne 6031
spec 6006 1 6032
* 1821 1
= 6034 5830
imp 6035 89
all 6036
imp 6037 89
imp 1948 89
imp 5985 555
imp 3948 6040
imp 3428 89
imp 5991 555
imp 6042 6043
all 6044
spec 2008 127 2410
spec 6045 1 6046
spec 6041 423 6047
mp 6039 6048 2410
= 1 1821
refl 608
law 6051
subst 6050 608 5 2410 6052
mp 5956 2410 2410
intro 6054
intro 6055
mp 5959 2410 6056
intro 6057
dne 6058
subst 5855 5 608 6053 6059
mp 6038 6049 6060
mp 6000 6033 6061
= 6034 5835
imp 6063 89
all 6064
imp 6065 89
spec 6041 321 6047
mp 6039 6067 2410
mp 5949 2410 2410
intro 6069
intro 6070
mp 5952 5965 6071
intro 6072
dne 6073
subst 5943 5 608 6053 6074
mp 6066 6068 6075
mp 2021 6062 6076
mp 674 5996 6077
subst 5980 608 5 2410 6078
mp 5918 5975 6079
mp 5914 2410 6080
intro 6081
gen 6082
mp 1764 5909 6083
intro 6084
dne 6085
mp 5874 2410 6086
intro 6087
gen 6088
mp 5850 5870 6089
intro 6090
dne 6091
mp 2045 2410 6092
intro 6093
= 1 2041
= 533 0
subst 1459 5 0 2410 2594
spec 49 17 2410
subst 6096 0 5 6097 6098
refl 5644
law 6100
subst 6095 5644 0 6099 6101
spec 102 1 2410
subst 555 0 5644 6102 6103
mp 2045 2410 6104
intro 6105
mp 1638 6094 6106
intro 6107
dne 6108
intro 6109
intro 6110
intro 6111
gen 6112
gen 6113
gen 6114
gen 6115
gen 6116
mp 2053 5820 6117
intro 6118
spec 610 1 2410
= 142 208
imp 6121 89
all 6122
spec 213 127 2410
mp 6039 6124 2410
= 163 17
* 163 208
= 6127 235
* 161 208
* 127 208
= 6129 6130
= 161 127
imp 6131 6132
* 1133 208
= 6134 236
= 1133 5
imp 6135 6136
all 6137
spec 244 163 2410
spec 6138 17 6139
spec 6133 1 6140
* 161 1
= 6142 608
* 161 321
= 6144 1
* 1895 5
* 321 142
* 6147 17
= 6148 1
= 1790 5068
spec 66 142 2410
spec 6150 17 6151
subst 6149 161 2036 6152 2410
* 5 5616
= 1 6148
* 5616 5
* 5910 17
= 6157 1
* 127 5868
* 142 2031
= 6160 1
* 5867 142
* 2036 1
* 17 1823
= 6163 6164
* 163 1
* 127 59
= 6166 6167
all 6168
spec 86 5 2410
spec 6169 127 6170
spec 6165 142 6171
* 163 142
= 6144 5068
* 1 142
= 1823 6175
spec 66 127 2410
spec 6176 5 6177
refl 6173
law 6179
subst 6174 163 5867 6178 6180
= 1 6144
* 142 70
= 6142 6183
* 1788 1
* 321 59
= 6185 6186
all 6187
spec 86 127 2410
spec 6188 5 6189
spec 6184 142 6190
subst 6182 6173 6159 6191 6180
subst 6161 6173 6162 6181 6192
subst 6161 6162 6154 6172 6193
* 127 1821
* 142 3694
= 6196 1823
spec 6150 5 6151
refl 6195
law 6199
subst 6197 1821 5868 6198 6200
* 5910 1
* 142 1790
= 6202 6203
spec 6188 142 6189
spec 6204 5 6205
subst 6158 6195 6159 6201 6206
subst 6158 6159 6154 6194 6207
= 6148 5759
spec 6150 127 6151
refl 6146
law 6211
subst 6209 1895 5616 6210 6212
subst 6149 6156 6154 6208 6213
subst 6155 6146 6154 6214 6212
subst 6145 6162 6154 6172 6181
subst 6145 6154 6146 6215 6216
subst 6145 6146 2036 6153 6217
subst 6143 142 208 2410 6218
mp 6128 6141 6219
mp 6126 2410 6220
intro 6221
gen 6222
mp 6123 6125 6223
intro 6224
dne 6225
mp 552 6120 6226
intro 6227
mp 612 2410 6228
intro 6229
gen 6230
mp 1998 2410 6231
intro 6232
dne 6233
intro 6234
intro 6235
gen 6236
gen 6237
gen 6238
mp 2009 6119 6239
intro 6240
* 1895 1
= 6242 161
imp 6243 89
all 6244
imp 6245 89
spec 6244 1 2410
= 6146 1
* 127 70
* 142 163
= 6250 1823
refl 6249
law 6252
subst 6251 70 5 2410 6253
* 1 2041
= 1 6250
= 6250 1
* 127 5759
* 142 5867
= 6259 1
* 1 655
* 5 1895
= 6262 59
spec 6176 17 6177
refl 6261
law 6265
subst 6263 655 2041 6264 6266
* 533 17
* 5868 1
* 5 1823
= 6269 6270
spec 86 1 2410
spec 85 127 6272
spec 6271 17 6273
* 608 17
* 1821 127
= 6276 533
spec 6176 1 6177
refl 6275
law 6279
subst 6277 608 533 6278 6280
= 1 6276
* 142 59
= 6034 6283
spec 6188 1 6189
spec 6284 17 6285
subst 6282 6275 6258 6286 6280
subst 6260 6275 6268 6281 6287
subst 6260 6268 6261 6274 6288
subst 6260 6261 6255 6267 6289
subst 6251 70 5759 5763 6253
subst 6257 6258 6255 6290 6291
subst 6256 6249 6255 6292 6253
* 2041 1
= 6156 1
* 17 533
= 6159 1
* 5759 127
* 5867 1
* 5 608
= 6299 6300
spec 85 17 6272
spec 6301 127 6302
* 70 127
= 6173 6175
refl 6304
law 6306
subst 6305 70 5759 5763 6307
= 1 6173
all 6284
spec 86 17 2410
spec 6310 1 6311
spec 6168 127 6312
subst 6309 6304 6296 6313 6307
subst 6297 6304 6298 6308 6314
subst 6297 6298 6255 6303 6315
* 17 608
= 6195 608
refl 6317
law 6319
subst 6318 608 533 6278 6320
* 5616 1
* 127 1823
= 6322 6323
spec 6310 127 6311
spec 6324 1 6325
subst 6295 6317 6296 6321 6326
subst 6295 6296 6255 6316 6327
= 6146 64
refl 1995
law 6330
subst 6329 655 2041 6264 6331
subst 6248 6294 6255 6328 6332
subst 6248 6255 6249 6293 6333
subst 6248 6249 163 6254 6334
mp 1996 6247 6335
intro 6336
mp 6246 2410 6337
intro 6338
gen 6339
mp 554 2410 6340
intro 6341
dne 6342
intro 6343
gen 6344
gen 6345
gen 6346
mp 2003 6241 6347
intro 6348
= 1823 17
imp 6350 89
all 6351
imp 6352 89
= 1790 127
imp 6354 89
all 6355
imp 6356 89
= 6283 17
spec 6355 59 2410
* 321 69
= 6360 1
* 3694 5
= 6362 1
= 6362 64
refl 6034
law 6365
subst 6364 1821 127 2410 6366
subst 6363 608 17 2410 6367
= 1 6362
* 321 70
= 5981 6370
* 2273 1
* 423 59
= 6372 6373
all 6374
spec 86 142 2410
spec 6375 5 6376
spec 6371 1 6377
subst 6369 6034 6283 6378 6366
subst 6361 6034 17 6368 6379
mp 6358 6359 6380
intro 6381
mp 6357 2410 6382
intro 6383
gen 6384
mp 611 2410 6385
intro 6386
dne 6387
mp 6353 2410 6388
intro 6389
gen 6390
mp 611 2410 6391
intro 6392
dne 6393
intro 6394
intro 6395
gen 6396
gen 6397
gen 6398
mp 1994 6349 6399
intro 6400
= 25 17
imp 6402 89
all 6403
imp 6404 89
imp 674 1736
all 6406
imp 6407 89
imp 631 6408
imp 6409 89
imp 6410 89
imp 784 6411
imp 6412 89
imp 6413 89
all 6414
imp 6415 89
imp 4731 6416
= 25 142
imp 6418 89
all 6419
imp 6420 89
imp 6421 1983
all 6422
spec 1986 5 2410
spec 6423 5 6424
spec 6417 1 6425
spec 107 5 2410
mp 6405 6426 6427
gen 6428
gen 6429
mp 1989 6401 6430
intro 6431
= 25 258
imp 6433 89
all 6434
imp 6435 89
imp 6436 1983
all 6437
all 6438
imp 1986 6439
all 6440
= 25 0
imp 6442 89
all 6443
imp 6444 89
imp 6445 1983
all 6446
all 6447
ind 1986
imp 718 1726
all 6450
imp 6451 89
imp 92 6452
imp 6453 89
imp 6454 89
imp 631 6455
imp 6456 89
spec 1981 1 2410
= 70 17
imp 6459 89
all 6460
imp 6461 89
imp 718 718
imp 631 6463
all 6464
imp 6465 89
imp 6462 6466
imp 6467 89
imp 6468 89
imp 555 6469
imp 6470 89
spec 1724 5 2410
mp 6445 6472 2410
subst 1459 5 0 6473 2594
spec 1734 1 2410
subst 6471 0 5 6474 6475
mp 6457 6458 6476
intro 6477
intro 6478
gen 6479
gen 6480
mp 6448 6449 6481
imp 1251 1499
= 1277 17
imp 6484 89
all 6485
imp 6486 89
imp 6487 89
imp 725 6488
imp 6489 89
imp 780 6490
imp 6491 89
imp 6483 6492
imp 6493 89
imp 6494 89
all 6495
spec 1476 1 2410
spec 1475 5 6497
imp 1974 89
all 6499
imp 6500 89
imp 1874 89
all 6502
= 25 321
imp 6504 89
all 6505
imp 6506 89
imp 6507 1983
= 25 423
imp 6509 89
all 6510
imp 6511 89
imp 6512 1983
all 6513
spec 6514 1 2410
spec 6508 17 6515
= 7 319
imp 6517 89
all 6518
imp 6519 89
spec 621 127 3043
= 128 319
imp 6522 89
all 6523
imp 6524 89
spec 4575 258 4585
mp 6491 2410 2410
intro 6527
intro 6528
mp 6493 2410 6529
intro 6530
dne 6531
mp 780 6532 3912
mp 725 2410 2410
intro 6534
intro 6535
mp 6489 6533 6536
intro 6537
dne 6538
mp 725 6526 6539
mp 6525 6540 2410
mp 6520 6521 6541
mp 670 6516 6542
imp 2021 1858
all 6544
imp 6545 89
imp 784 6546
imp 6547 89
imp 6548 89
imp 674 6549
imp 6550 89
imp 6551 89
all 6552
imp 6553 89
spec 6552 1 2410
= 17 127
imp 2245 6556
+ 1790 127
= 6558 142
imp 6559 89
all 6560
imp 6561 89
imp 6562 89
imp 1894 6563
imp 6564 89
imp 1236 6565
imp 6566 89
imp 6557 6567
imp 6568 89
imp 2021 631
imp 784 6570
all 6571
imp 6572 89
imp 674 6573
imp 6574 89
imp 6575 89
imp 718 6576
imp 6577 89
imp 6578 6551
imp 6569 6579
imp 3428 3840
= 3435 321
imp 6582 89
all 6583
imp 6584 89
imp 6585 89
imp 893 6586
imp 6587 89
imp 3434 6588
imp 6589 89
imp 6581 6590
imp 6591 89
imp 6000 631
imp 718 6593
all 6594
imp 6595 89
imp 2021 6596
imp 6597 89
imp 6598 89
imp 631 6599
imp 6600 89
imp 6000 6570
all 6602
imp 6603 89
imp 674 6604
imp 6605 89
imp 6606 89
imp 2021 6607
imp 6608 89
imp 6601 6609
imp 6592 6610
all 6611
imp 3484 1949
= 3490 127
imp 6614 89
all 6615
imp 6616 89
imp 6617 89
imp 485 6618
imp 6619 89
imp 3489 6620
imp 6621 89
imp 6613 6622
imp 6623 89
imp 6004 631
imp 718 6625
all 6626
imp 6627 89
imp 6000 6628
imp 6629 89
imp 6630 89
imp 631 6631
imp 6632 89
imp 6004 1745
all 6634
imp 6635 89
imp 718 6636
imp 6637 89
imp 6638 89
imp 6000 6639
imp 6640 89
imp 6633 6641
imp 6624 6642
all 6643
all 6644
spec 1979 127 2410
spec 6645 17 6646
spec 6612 5 6647
spec 6580 1 6648
mp 1966 6649 2410
mp 1874 6650 2410
mp 1974 6555 6651
intro 6652
mp 6554 2410 6653
intro 6654
gen 6655
mp 6503 6543 6656
intro 6657
dne 6658
mp 6501 2410 6659
intro 6660
gen 6661
mp 6496 6498 6662
intro 6663
dne 6664
mp 1983 2410 6665
intro 6666
subst 6471 0 5 6097 6475
mp 6457 6458 6668
intro 6669
mp 1983 2410 6670
intro 6671
mp 1638 6667 6672
intro 6673
dne 6674
intro 6675
gen 6676
gen 6677
intro 6678
gen 6679
mp 6441 6482 6680
mp 1987 6432 6681
intro 6682
imp 674 6570
all 6684
imp 6685 89
imp 674 6686
imp 6687 89
imp 6688 89
imp 784 6689
imp 6690 89
imp 6691 6551
imp 2021 1736
all 6693
imp 6694 89
imp 631 6695
imp 6696 89
imp 6697 89
imp 674 6698
imp 6699 89
imp 718 6570
all 6701
imp 6702 89
imp 674 6703
imp 6704 89
imp 6705 89
imp 631 6706
imp 6707 89
imp 6700 6708
all 6709
spec 1756 17 2410
spec 6710 127 6711
spec 6692 1 6712
= 1799 4547
imp 6714 89
all 6715
imp 6716 89
imp 6717 89
all 6718
imp 6719 89
= 4112 3997
imp 6721 89
all 6722
imp 6723 89
imp 6724 89
all 6725
imp 6726 89
imp 6578 6691
imp 6727 6728
= 4128 4176
imp 6730 89
all 6731
imp 6732 89
imp 6733 89
all 6734
imp 6735 89
imp 674 6593
all 6737
imp 6738 89
imp 2021 6739
imp 6740 89
imp 6741 89
imp 784 6742
imp 6743 89
imp 6744 6601
imp 6736 6745
all 6746
+ 142 3519
= 6748 4023
imp 6749 89
all 6750
imp 6751 89
imp 6752 89
all 6753
imp 6754 89
imp 784 6625
all 6756
imp 6757 89
imp 6000 6758
imp 6759 89
imp 6760 89
imp 718 6761
imp 6762 89
imp 6763 6633
imp 6755 6764
all 6765
all 6766
spec 1879 127 2410
spec 6767 5 6768
spec 6747 17 6769
spec 6729 1 6770
imp 2245 1275
= 2261 142
imp 6773 89
all 6774
imp 6775 89
imp 6776 89
imp 1904 6777
imp 6778 89
imp 1236 6779
imp 6780 89
imp 6772 6781
imp 6782 89
= 4160 3997
imp 6784 89
all 6785
imp 6786 89
imp 6787 89
all 6788
imp 6789 89
imp 6783 6790
spec 3295 127 3296
spec 6791 5 6792
mp 1966 6793 2410
mp 6720 6771 6794
mp 1874 6795 2410
mp 1866 6713 6796
intro 6797
intro 6798
gen 6799
gen 6800
gen 6801
gen 6802
mp 1980 6683 6803
intro 6804
+ 163 1
= 6806 142
imp 6807 89
imp 1257 6808
imp 6809 89
imp 6810 89
all 6811
imp 6812 89
imp 780 6813
imp 6814 89
imp 3305 6815
imp 6816 89
imp 6817 89
all 6818
= 1246 321
imp 6820 89
imp 725 6821
imp 6822 89
imp 6823 89
all 6824
imp 6825 89
imp 599 6826
imp 6827 89
imp 1881 6828
imp 6829 89
imp 6830 89
all 6831
imp 6832 89
spec 1889 17 2410
spec 6833 5 6834
= 1822 3277
imp 6836 89
all 6837
imp 6838 89
imp 6839 89
all 6840
imp 6841 89
spec 6840 1 2410
+ 127 3641
= 4457 6844
spec 1938 0 2410
= 1776 1
+ 163 17
= 6848 1
* 127 0
+ 142 6850
= 1 6851
= 6851 1
= 6851 143
mul0 17
law 6855
refl 6844
law 6857
subst 6854 3641 0 6856 6858
subst 6853 4405 127 4407 6859
subst 6852 6844 127 6860 6858
= 162 321
imp 6862 89
imp 1904 6863
imp 6864 89
imp 6865 89
all 6866
imp 6867 89
imp 666 6868
imp 6869 89
imp 3612 6870
imp 6871 89
imp 1948 2434
= 3325 321
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
imp 1257 6878
imp 6879 89
imp 666 6880
imp 6881 89
imp 6873 6882
imp 6883 89
imp 6884 6807
imp 6872 6885
imp 2245 1252
+ 3694 1
= 6888 423
imp 6889 89
imp 3451 6890
imp 6891 89
imp 6892 89
all 6893
imp 6894 89
imp 1236 6895
imp 6896 89
imp 6887 6897
imp 6898 89
imp 2245 3160
= 2261 423
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
imp 1904 6905
imp 6906 89
imp 1236 6907
imp 6908 89
imp 6900 6909
imp 6910 89
imp 6911 1906
imp 6899 6912
all 6913
= 1258 429
imp 6915 89
imp 1257 6916
imp 6917 89
imp 6918 89
all 6919
imp 6920 89
imp 780 6921
imp 6922 89
imp 1253 6923
imp 6924 89
= 1 423
imp 1251 6926
= 1277 429
imp 6928 89
all 6929
imp 6930 89
imp 6931 89
imp 725 6932
imp 6933 89
imp 780 6934
imp 6935 89
imp 6927 6936
imp 6937 89
= 1246 423
imp 6938 6939
imp 6925 6940
all 6941
all 6942
spec 1934 127 2410
spec 6943 17 6944
spec 6914 1 6945
spec 6886 5 6946
mp 6817 6947 2410
mp 2308 6948 2410
subst 6849 127 6844 6861 6949
+ 5759 5
= 1 6848
= 6848 42
refl 1461
law 6954
subst 6953 70 5759 5763 6955
subst 6952 1461 6951 6956 6955
+ 5 5759
spec 15 5 2410
spec 4524 5759 6959
= 1776 25
refl 4457
law 6962
subst 6961 70 5759 5763 6963
subst 6847 6958 6951 6960 6964
subst 6847 6951 1461 6957 6965
subst 6847 1461 6844 6950 6966
mp 6845 6846 6967
intro 6968
mp 1940 6843 6969
intro 6970
mp 6842 2410 6971
intro 6972
gen 6973
mp 6819 6835 6974
intro 6975
dne 6976
intro 6977
gen 6978
gen 6979
gen 6980
mp 1947 6805 6981
intro 6982
imp 1948 1251
+ 1895 1
= 6985 321
imp 6986 89
imp 1904 6987
imp 6988 89
imp 6989 89
all 6990
imp 6991 89
imp 666 6992
imp 6993 89
imp 6984 6994
imp 6995 89
imp 6884 1262
imp 6996 6997
imp 666 6998
imp 6911 1909
imp 6899 7000
imp 1236 7001
all 7002
imp 6939 89
imp 725 7004
imp 7005 89
imp 6938 7006
imp 6925 7007
imp 780 7008
all 7009
all 7010
spec 1928 127 2410
spec 7011 17 7012
spec 7003 5 7013
spec 6999 1 7014
mp 780 7015 3912
mp 1269 7016 2410
mp 1288 7017 2410
mp 1247 2410 2410
intro 7019
intro 7020
mp 1249 7018 7021
intro 7022
dne 7023
mp 1247 2410 7024
intro 7025
= 745 1
spec 3 1 2410
= 745 13
= 655 1
= 655 5759
subst 7031 17 0 2410 5654
subst 7030 2228 0 4409 7032
refl 1246
law 7034
subst 7029 69 0 7033 7035
subst 7027 2 1 7028 7036
subst 7027 1 127 3923 7037
mp 1247 2410 7038
intro 7039
mp 2004 7026 7040
intro 7041
dne 7042
intro 7043
intro 7044
gen 7045
gen 7046
gen 7047
gen 7048
mp 1935 6983 7049
intro 7050
mp 1266 2410 2410
intro 7052
intro 7053
mp 1268 2410 7054
intro 7055
dne 7056
mp 780 7057 2410
= 745 142
imp 7059 89
imp 1954 7060
imp 7061 89
+ 6147 1
= 7063 423
imp 7064 89
imp 3451 7065
imp 7066 89
imp 1949 89
imp 4854 7068
+ 1895 5
= 7070 321
imp 7071 89
imp 798 7072
imp 7073 89
+ 6147 17
= 7075 423
imp 7076 89
imp 3970 7077
imp 7078 89
imp 3704 3754
imp 7079 7080
= 320 429
imp 7082 89
all 7083
imp 7084 89
* 423 321
+ 7086 127
= 7087 429
imp 7088 89
imp 7085 7089
imp 7090 89
= 321 5
imp 7092 4855
imp 7093 89
imp 3725 7094
imp 7091 7095
all 7096
* 429 423
+ 7098 17
= 7099 486
imp 7100 89
imp 3736 7101
imp 7102 89
= 423 5
imp 7104 1912
imp 7105 89
imp 3751 7106
imp 7103 7107
all 7108
all 7109
spec 3782 127 3799
spec 7110 5 7111
spec 7097 1 7112
spec 7081 17 7113
mp 7074 7114 2410
mp 3678 7115 2410
mp 1949 2410 2410
intro 7117
intro 7118
mp 7069 7116 7119
intro 7120
dne 7121
subst 7067 5 17 7122 2410
intro 7123
mp 3678 7124 3815
mp 1900 2410 7125
intro 7126
gen 7127
mp 3671 2410 7128
intro 7129
dne 7130
intro 7131
mp 3672 7132 3829
intro 7133
mp 1954 7134 3837
intro 7135
mp 666 3850 2410
mp 3675 7136 7137
intro 7138
mp 1259 2410 2410
intro 7140
intro 7141
mp 1261 2410 7142
intro 7143
dne 7144
mp 1259 7139 7145
intro 7146
mp 1257 2410 2410
intro 7148
intro 7149
mp 1261 2410 7150
intro 7151
dne 7152
mp 1257 7147 7153
intro 7154
mp 1262 7155 2410
mp 7062 2410 7156
intro 7157
gen 7158
mp 1264 7058 7159
intro 7160
dne 7161
intro 7162
intro 7163
intro 7164
gen 7165
gen 7166
gen 7167
gen 7168
mp 1929 7051 7169
intro 7170
= 321 208
imp 7172 89
all 7173
spec 251 142 2410
= 246 258
imp 7176 89
all 7177
imp 7178 89
= 246 319
imp 7180 89
all 7181
imp 7182 89
imp 4516 250
imp 7183 7184
imp 123 250
imp 599 7186
all 7187
spec 140 51 2410
spec 7188 183 7189
spec 7185 142 7190
imp 112 256
spec 190 0 2410
spec 7192 17 7193
mp 3905 7194 3907
mp 7179 7191 7195
intro 3813
intro 7197
mp 1899 2410 7198
intro 7199
dne 7200
mp 1894 7196 7201
mp 1236 7175 7202
= 142 17
imp 1910 89
imp 7204 7205
imp 7206 89
= 320 6
imp 7208 89
all 7209
imp 7210 89
* 208 142
+ 7212 127
= 7213 423
imp 7214 89
imp 7211 7215
imp 7216 89
* 208 17
+ 7218 5
= 7219 423
imp 7220 89
imp 188 7221
imp 7222 89
= 128 321
imp 7224 89
all 7225
imp 7226 89
= 3081 127
imp 7228 89
all 7229
imp 7230 89
= 4756 5
imp 7232 89
all 7233
imp 7234 89
= 8 423
imp 7236 89
all 7237
imp 7238 89
imp 7239 3726
imp 7235 7240
spec 229 142 2410
spec 7241 17 7242
= 453 183
imp 7244 89
all 7245
imp 7246 89
* 6 127
+ 7248 17
= 7249 429
+ 58 142
= 7251 429
imp 7252 670
imp 7250 7253
imp 7247 7254
= 320 258
imp 7256 89
all 7257
imp 7258 89
* 183 5
+ 7260 127
= 7261 486
* 183 1
+ 7263 321
= 7264 486
imp 7265 219
imp 7262 7266
imp 7259 7267
all 7268
= 2497 319
imp 7270 89
all 7271
imp 7272 89
* 258 5
+ 7274 142
= 7275 932
= 346 932
imp 7277 219
imp 7276 7278
imp 7273 7279
all 7280
all 7281
= 328 3783
= 331 3783
imp 7284 219
imp 7283 7285
imp 326 7286
all 7287
all 7288
all 7289
v n11
= 328 7291
= 331 7291
imp 7293 219
imp 7292 7294
imp 326 7295
all 7296
all 7297
all 7298
all 7299
spec 340 423 2410
spec 7300 1 7301
spec 7290 5 7302
spec 7282 127 7303
spec 7269 17 7304
spec 7255 142 7305
mp 188 7306 2410
mp 7220 7307 2410
mp 7214 7308 2410
mp 7231 7243 7309
= 2497 183
imp 7311 89
all 7312
imp 7313 89
* 6 321
+ 7315 142
= 7316 429
+ 58 17
= 7318 429
imp 7319 7239
imp 7317 7320
imp 7314 7321
= 3710 258
imp 7323 89
all 7324
imp 7325 89
+ 7260 321
= 7327 486
+ 7263 127
= 7329 486
imp 7330 219
imp 7328 7331
imp 7326 7332
all 7333
+ 2535 1
= 7335 319
imp 7336 89
all 7337
imp 7338 89
+ 7274 423
= 7340 932
imp 7341 7278
imp 7339 7342
all 7343
all 7344
spec 7290 127 7302
spec 7345 5 7346
spec 7334 142 7347
spec 7322 17 7348
mp 7211 7349 2410
mp 7214 7350 2410
mp 7220 7351 2410
mp 7227 7310 7352
mp 7204 2410 7353
+ 7212 5
= 7213 7355
= 5094 42
imp 7357 7204
= 5151 13
imp 7359 7092
all 7360
spec 46 127 2410
spec 7361 5 7362
spec 7358 7212 7363
= 7316 1
= 429 1
= 7249 7318
refl 142
law 7368
subst 3160 142 17 7353 7369
refl 7219
law 7371
subst 7367 17 142 7370 7372
= 1 7249
subst 7374 7219 423 2410 7372
subst 7366 7219 7355 7373 7375
subst 7365 423 7355 7376 2410
mp 7356 7364 7377
mp 1910 7354 7378
intro 7379
intro 7380
mp 7220 2410 2410
intro 7382
intro 7383
mp 7222 2410 7384
intro 7385
dne 7386
mp 7220 7381 7387
intro 7388
mp 188 2410 2410
intro 7390
intro 7391
mp 7222 2410 7392
intro 7393
dne 7394
mp 188 7389 7395
intro 7396
+ 533 17
= 7398 429
imp 7399 89
imp 4506 7400
imp 7401 89
subst 7402 321 208 2410 2410
mp 7223 7397 7403
intro 7404
mp 7214 2410 2410
intro 7406
intro 7407
mp 7216 2410 7408
intro 7409
dne 7410
mp 7214 7405 7411
intro 7412
mp 7211 2410 2410
intro 7414
intro 7415
mp 7216 2410 7416
intro 7417
dne 7418
mp 7211 7413 7419
intro 7420
= 2497 5
imp 7422 89
all 7423
imp 7424 89
+ 5068 142
= 7426 429
imp 7427 89
imp 7425 7428
imp 7429 89
subst 7430 321 208 2410 2410
mp 7217 7421 7431
mp 7207 2410 7432
intro 7433
gen 7434
mp 7174 7203 7435
intro 7436
dne 7437
intro 7438
intro 7439
gen 7440
gen 7441
gen 7442
gen 7443
gen 7444
gen 7445
mp 1922 7171 7446
intro 7447
= 1246 142
imp 7449 89
imp 725 7450
imp 7451 89
imp 7452 89
all 7453
imp 7454 89
imp 7455 89
all 7456
imp 7457 89
imp 250 7458
spec 1457 5 2410
spec 7459 1 7460
mp 206 2410 3199
intro 7462
mp 3057 3063 7463
mp 250 7461 7464
imp 6819 89
imp 1909 89
all 7467
imp 7468 89
imp 666 7469
imp 7470 89
imp 3324 7471
imp 7472 89
imp 7473 89
all 7474
imp 7475 89
spec 7474 5 2410
imp 1262 6996
imp 1909 6899
all 7479
imp 7006 6925
all 7481
all 7482
spec 1273 127 2410
spec 7483 17 7484
spec 7480 5 7485
spec 7478 1 7486
mp 1250 7487 2410
mp 1269 7477 7488
intro 7489
mp 7476 2410 7490
intro 7491
gen 7492
mp 1451 2410 7493
intro 7494
dne 7495
mp 7466 2410 7496
intro 7497
gen 7498
mp 1454 7465 7499
intro 7500
dne 7501
mp 1888 2410 7502
intro 7503
imp 206 3585
+ 3637 1
= 7506 17
imp 7507 89
imp 315 7508
imp 7509 89
imp 7510 89
all 7511
imp 7512 89
imp 250 7513
imp 7514 89
imp 7505 7515
imp 7516 89
spec 1886 0 2410
mp 7505 2410 3634
spec 5508 1 5509
mp 250 7520 2410
mp 3056 7521 4862
intro 7522
dne 7523
intro 7524
mp 7514 7519 7525
intro 7526
mp 7517 7518 7527
intro 7528
mp 1888 2410 7529
intro 7530
mp 207 7504 7531
intro 7532
dne 7533
gen 7534
gen 7535
mp 1890 7448 7536
intro 7537
+ 127 69
+ 0 70
= 7539 7540
imp 7541 89
all 7542
imp 7543 89
imp 7544 89
all 7545
imp 7546 89
spec 1786 1 2410
spec 1785 5 7548
+ 142 69
= 7550 7540
imp 7551 89
all 7552
imp 7553 89
imp 7554 89
all 7555
imp 7556 89
+ 142 70
= 7539 7558
imp 7559 89
all 7560
imp 7561 89
imp 7562 89
all 7563
imp 7564 89
+ 321 608
= 3237 7566
imp 7567 89
all 7568
imp 7569 89
imp 7570 89
all 7571
imp 7572 89
+ 321 163
= 7574 2218
imp 7575 89
all 7576
imp 7577 89
imp 7578 89
all 7579
imp 7580 89
= 3237 2218
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
all 7586
imp 7587 89
imp 7581 7588
imp 7573 7589
= 3256 1833
imp 7591 89
all 7592
imp 7593 89
imp 7594 89
all 7595
imp 7596 89
imp 1831 3263
imp 7597 7598
all 7599
spec 1819 1 2410
spec 1818 5 7601
spec 7600 17 7602
spec 7590 0 7603
+ 127 70
= 7550 7605
imp 7606 89
all 7607
imp 7608 89
imp 7609 89
all 7610
imp 7611 89
= 1776 7566
imp 7613 89
all 7614
imp 7615 89
imp 7616 89
all 7617
imp 7618 89
imp 7581 7619
spec 1843 1 2410
spec 1842 17 7621
spec 7620 5 7622
= 70 321
imp 7624 89
all 7625
imp 7626 89
imp 3996 7581
imp 7627 7628
= 608 423
imp 7630 89
all 7631
imp 7632 89
imp 4175 1831
imp 7633 7634
all 7635
spec 1853 1 2410
spec 1852 127 7637
spec 7636 17 7638
spec 7629 5 7639
mp 1863 2410 2410
intro 7641
intro 7642
mp 1865 2410 7643
intro 7644
dne 7645
mp 784 2410 2410
intro 7647
intro 7648
mp 1862 7646 7649
intro 7650
dne 7651
mp 784 7640 7652
mp 1798 7653 2410
mp 7612 7623 7654
mp 7565 7604 7655
spec 1856 1 2410
spec 1855 17 7657
mp 718 2410 2410
intro 7659
intro 7660
mp 1865 2410 7661
intro 7662
dne 7663
mp 718 7658 7664
mp 7557 7656 7665
mp 7547 7549 7666
mp 631 2410 7667
mp 784 2410 7652
imp 2021 718
imp 674 7670
all 7671
imp 7672 89
imp 7627 7673
imp 7674 89
imp 7675 89
imp 5777 7676
mp 7675 2410 2410
intro 7678
intro 7679
mp 7677 2410 7680
intro 7681
dne 7682
mp 7672 2410 2410
intro 7684
intro 7685
mp 7674 7683 7686
intro 7687
dne 7688
spec 7671 1 7689
+ 321 69
= 7691 7540
imp 7692 89
all 7693
imp 7694 89
imp 7695 89
all 7696
imp 7697 89
spec 1785 127 7548
= 7691 7558
imp 7700 89
all 7701
imp 7702 89
imp 7703 89
all 7704
imp 7705 89
+ 423 163
= 7707 7566
imp 7708 89
all 7709
imp 7710 89
imp 7711 89
all 7712
imp 7713 89
= 7707 2218
imp 7715 89
all 7716
imp 7717 89
imp 7718 89
all 7719
imp 7720 89
imp 7581 7721
imp 7714 7722
+ 429 1821
= 7724 1833
imp 7725 89
all 7726
imp 7727 89
imp 7728 89
all 7729
imp 7730 89
= 7724 1824
imp 7732 89
all 7733
imp 7734 89
imp 7735 89
all 7736
imp 7737 89
imp 1831 7738
imp 7731 7739
all 7740
spec 1818 127 7601
spec 7741 17 7742
spec 7723 0 7743
= 7550 4311
imp 7745 89
all 7746
imp 7747 89
imp 7748 89
all 7749
imp 7750 89
spec 7620 127 7622
imp 4135 7581
imp 3176 7753
= 608 429
imp 7755 89
all 7756
imp 7757 89
imp 3982 1831
imp 7758 7759
all 7760
spec 1852 142 7637
spec 7761 17 7762
spec 7754 127 7763
mp 674 7764 2410
imp 4020 4095
spec 4194 127 4195
spec 7766 17 7767
mp 2283 7768 2410
mp 6727 7765 7769
mp 7751 7752 7770
mp 7706 7744 7771
mp 718 7658 2410
mp 7557 7772 7773
mp 7698 7699 7774
mp 784 7690 7775
mp 674 7776 2410
intro 7777
intro 7778
gen 7779
mp 1868 7669 7780
intro 7781
mp 1871 7668 7782
intro 7783
intro 7784
intro 7785
gen 7786
gen 7787
gen 7788
gen 7789
mp 1880 7538 7790
intro 7791
= 1822 3245
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
all 7797
imp 7798 89
+ 17 6850
= 7800 1777
imp 7801 89
all 7802
imp 7803 89
spec 7797 0 2410
= 4456 7540
spec 7802 1 2410
= 7800 1
= 163 1
+ 0 163
= 1 7810
= 7810 1
+ 0 5759
spec 3 5759 2410
= 7810 2
refl 7540
law 7816
subst 7815 70 5759 5763 7817
subst 7812 7813 5759 7814 7818
subst 7811 7540 5759 7819 7817
subst 7809 5759 7540 7820 5763
subst 5762 70 5 2410 5765
subst 1911 70 7540 7821 7822
= 7800 25
refl 4456
law 7825
subst 7824 3641 0 6856 7826
subst 7808 2969 5 4967 7827
subst 7808 5 7540 7823 7828
mp 7806 7807 7829
intro 7830
mp 7804 7805 7831
intro 7832
mp 7799 2410 7833
intro 7834
gen 7835
mp 554 2410 7836
intro 7837
dne 7838
intro 7839
gen 7840
gen 7841
mp 1857 7792 7842
intro 7843
= 4128 3467
imp 7845 89
all 7846
imp 7847 89
imp 7848 89
all 7849
imp 7850 89
+ 423 3519
+ 321 3521
= 7852 7853
imp 7854 89
all 7855
imp 7856 89
imp 7857 89
all 7858
imp 7859 89
* 429 655
+ 321 7861
= 7862 3467
imp 7863 89
all 7864
imp 7865 89
spec 7858 69 2410
* 423 69
+ 142 7868
* 423 70
+ 127 7870
= 7869 7871
spec 7864 70 2410
= 7862 1
* 5052 5
+ 142 7875
* 5223 17
+ 321 7877
= 7878 1
+ 127 5987
* 5223 5
+ 142 7881
= 7882 1
* 1 5142
+ 7884 127
* 429 163
+ 142 7886
= 1 7887
= 7887 1
+ 127 7884
spec 5095 7884 5096
= 7887 143
= 7886 1
* 423 5759
* 429 5867
= 7895 1
* 1 5052
* 5 5223
= 7898 59
* 1 429
= 3466 7900
spec 66 423 2410
spec 7901 17 7902
refl 7897
law 7904
subst 7899 5052 5142 7903 7905
* 5112 17
* 430 1
* 5 3466
= 7908 7909
spec 85 423 6272
spec 7910 17 7911
* 2275 17
* 3464 127
= 7914 533
spec 7901 1 7902
refl 7913
law 7917
subst 7915 2275 5112 7916 7918
= 1 7914
* 3464 1
* 429 59
= 7921 7922
* 3519 1
* 486 59
= 7924 7925
all 7926
spec 86 423 2410
spec 7927 1 7928
spec 7923 17 7929
subst 7920 7913 7894 7930 7918
subst 7896 7913 7907 7919 7931
subst 7896 7907 7897 7912 7932
subst 7896 7897 7884 7906 7933
= 7886 3466
refl 7870
law 7936
subst 7935 70 5759 5763 7937
subst 7893 7894 7884 7934 7938
refl 7871
law 7940
subst 7892 7870 7884 7939 7941
subst 7889 7890 7885 7891 7942
subst 7888 7871 7885 7943 7941
= 7882 143
= 7881 1
* 5142 1
* 127 429
* 7948 5
= 7949 1
* 17 5112
* 127 430
= 7952 1
* 5759 423
spec 6301 423 6302
* 70 423
* 163 429
= 7957 7900
refl 7956
law 7959
subst 7958 70 5759 5763 7960
= 1 7957
spec 6168 423 6312
subst 7962 7956 7951 7963 7960
subst 7953 7956 7954 7961 7964
subst 7953 7954 7884 7955 7965
* 17 2275
* 127 3464
= 7968 608
refl 7967
law 7970
subst 7969 2275 5112 7916 7971
* 7948 1
* 127 3466
= 7973 7974
spec 6310 423 6311
spec 7975 1 7976
subst 7950 7967 7951 7972 7977
subst 7950 7951 7884 7966 7978
= 7881 64
refl 5987
law 7981
subst 7980 5052 5142 7903 7982
subst 7946 7947 7884 7979 7983
refl 7880
law 7985
subst 7945 5987 7884 7984 7986
subst 7883 7890 7885 7891 7987
subst 7883 7885 7871 7944 7988
+ 142 64
= 4112 7990
= 1 5223
refl 5052
law 7993
subst 7992 5052 321 2410 7994
subst 7991 321 5052 7995 5125
subst 5122 7880 7871 7989 7996
subst 5149 1791 7871 7997 2410
+ 321 5759
= 7878 7999
refl 7876
law 8001
subst 8000 5052 321 2410 8002
subst 7879 1789 7871 7998 8003
* 5 5142
+ 8005 142
= 1 7878
+ 142 8005
spec 5152 8005 5153
= 7878 3081
= 7877 1
* 5142 5
* 7948 17
= 8013 1
* 17 1018
* 17 429
* 127 8016
= 8017 1
* 5644 423
= 6294 6317
spec 6169 17 6170
spec 8020 423 8021
* 69 423
* 655 429
= 8024 7900
refl 8023
law 8026
subst 8025 69 5644 5647 8027
= 1 8024
= 1995 6249
spec 6310 5 6311
spec 8030 423 8031
subst 8029 8023 8015 8032 8027
subst 8018 8023 8019 8028 8033
subst 8018 8019 8005 8022 8034
* 17 2273
* 429 17
* 127 8037
= 8038 608
spec 7901 5 7902
refl 8036
law 8041
subst 8039 2273 1018 8040 8042
spec 7975 5 7976
subst 8014 8036 8015 8043 8044
subst 8014 8015 8005 8035 8045
= 7877 5759
refl 7875
law 8048
subst 8047 5052 5142 7903 8049
subst 8011 8012 8005 8046 8050
subst 8010 7875 8005 8051 8002
subst 7879 8008 8006 8009 8052
subst 8007 7876 8006 8053 8002
= 7862 3081
= 7861 1
* 423 5644
* 429 2041
= 8058 1
* 5 5052
* 17 5223
= 8061 70
refl 8060
law 8063
subst 8062 5052 5142 7903 8064
* 1018 17
* 8016 1
* 17 3466
= 8067 8068
spec 6169 423 6170
spec 8069 17 8070
* 2273 17
* 8037 127
= 8073 533
refl 8072
law 8075
subst 8074 2273 1018 8040 8076
= 1 8073
* 8037 1
* 429 70
= 8079 8080
spec 7927 5 7928
spec 8081 17 8082
subst 8078 8072 8057 8083 8076
subst 8059 8072 8066 8077 8084
subst 8059 8066 8060 8071 8085
subst 8059 8060 8005 8065 8086
= 7861 3466
refl 7868
law 8089
subst 8088 69 5644 5647 8090
subst 8056 8057 8005 8087 8091
refl 7869
law 8093
subst 8055 7868 8005 8092 8094
subst 7874 8008 8006 8009 8095
subst 7874 8006 7876 8054 8096
subst 7874 7876 7871 8004 8097
mp 7872 7873 8098
intro 8099
mp 7866 7867 8100
intro 8101
mp 7860 2410 8102
intro 8103
gen 8104
mp 1794 2410 8105
intro 8106
dne 8107
mp 7851 2410 8108
intro 8109
gen 8110
mp 1797 2410 8111
intro 8112
dne 8113
mp 4930 2410 8114
intro 8115
gen 8116
mp 1847 2410 8117
intro 8118
dne 8119
intro 8120
intro 8121
gen 8122
gen 8123
gen 8124
gen 8125
mp 1854 7844 8126
intro 8127
spec 6725 1 2410
= 1824 1822
spec 6715 5 2410
+ 142 3694
= 1 8132
refl 1822
law 8134
subst 8133 1822 1824 2410 8135
mp 8130 8131 8136
intro 8137
mp 6717 8129 8138
intro 8139
mp 6727 2410 8140
intro 8141
gen 8142
mp 1827 2410 8143
intro 8144
dne 8145
mp 6720 2410 8146
intro 8147
gen 8148
mp 1830 2410 8149
intro 8150
dne 8151
intro 8152
gen 8153
gen 8154
gen 8155
mp 1844 8128 8156
intro 8157
= 4138 7853
imp 8159 89
all 8160
imp 8161 89
imp 8162 89
all 8163
imp 8164 89
+ 486 4041
+ 423 4043
= 8166 8167
imp 8168 89
all 8169
imp 8170 89
imp 8171 89
all 8172
imp 8173 89
* 486 148
+ 429 8175
= 8176 7853
imp 8177 89
all 8178
imp 8179 89
spec 8172 150 2410
* 429 150
+ 423 8182
* 429 25
+ 142 8184
= 8183 8185
spec 8178 25 2410
= 8176 1
+ 5224 3464
* 486 142
+ 429 8190
* 486 17
+ 8191 8192
= 8193 1
+ 321 8037
+ 8195 3464
+ 423 3763
+ 8197 8192
= 8198 1
+ 4128 8037
+ 423 8192
+ 8201 3763
= 8202 1
+ 3467 8037
+ 3520 3763
= 8205 1
+ 8016 142
+ 7900 8207
* 486 150
+ 321 8209
= 1 8210
= 8210 1
+ 7900 8016
+ 142 8213
* 127 486
+ 487 8215
+ 321 8216
= 8217 1
+ 142 8016
+ 7900 8219
+ 321 8215
+ 487 8221
+ 487 1
= 8222 8223
spec 5152 8016 5153
refl 8220
law 8226
subst 8224 8219 8207 8225 8227
+ 321 8223
+ 487 3081
= 8229 8230
+ 423 8
+ 5 4756
= 8232 8233
all 8234
spec 34 142 2410
spec 8235 7900 8236
spec 8231 8016 8237
subst 8218 8220 8208 8228 8238
= 8210 3081
= 8209 1
* 429 42
* 486 2202
= 8243 1
+ 3466 8037
+ 3519 3763
= 8246 1
+ 7900 8037
+ 487 3763
= 8249 8223
* 1 486
= 3521 8251
spec 66 429 2410
spec 8252 17 8253
refl 8248
law 8255
subst 8250 8037 8016 8254 8256
+ 1 3763
= 8246 8258
spec 8252 1 8253
refl 8245
law 8261
subst 8259 3466 7900 8260 8262
subst 8247 8248 8213 8257 8263
* 486 8
+ 3519 3521
= 8265 8266
* 932 8
+ 4041 4043
= 8268 8269
all 8270
spec 74 429 2410
spec 8271 1 8272
spec 8267 17 8273
subst 8244 8245 8213 8264 8274
= 8209 3521
refl 8184
law 8277
subst 8276 25 42 4529 8278
subst 8241 8242 8213 8275 8279
refl 8185
law 8281
subst 8240 8184 8213 8280 8282
subst 8212 8214 8208 8239 8283
subst 8211 8185 8208 8284 8282
+ 7900 142
+ 8286 8016
+ 487 321
+ 8288 8215
= 8289 1
+ 8288 1
= 8291 8230
* 17 932
+ 8293 5
+ 8294 1
+ 8293 8
= 8295 8296
all 8297
spec 23 7900 2410
spec 8298 142 8299
spec 8292 8016 8300
subst 8290 8220 8208 8228 8301
+ 8286 8037
+ 8288 3763
= 8304 8291
refl 8303
law 8306
subst 8305 8037 8016 8254 8307
= 8205 8258
= 3520 1
+ 142 7900
spec 5152 7900 5153
= 3520 3081
refl 3467
law 8314
subst 8313 3466 7900 8260 8315
subst 8310 8311 8286 8312 8316
refl 8204
law 8318
subst 8309 3467 8286 8317 8319
subst 8206 8303 8287 8308 8320
subst 8206 8287 8208 8302 8321
subst 8206 8208 8185 8285 8322
= 8202 8258
refl 8200
law 8325
subst 8324 4128 3467 2410 8326
subst 8203 8204 8185 8323 8327
+ 8016 321
+ 430 8329
= 1 8202
+ 430 321
+ 8332 8016
* 17 486
+ 8334 423
+ 8335 8215
= 8336 1
+ 321 8016
+ 430 8338
+ 423 8215
+ 8334 8340
+ 8334 1
= 8341 8342
+ 1 423
= 4756 8344
spec 15 321 2410
spec 8345 8016 8346
refl 8339
law 8348
subst 8343 8338 8329 8347 8349
+ 8335 1
+ 8334 4756
= 8351 8352
* 127 932
+ 8354 5
+ 8355 1
+ 8354 8
= 8356 8357
all 8358
spec 23 430 2410
spec 8359 321 8360
spec 8353 8016 8361
subst 8337 8339 8330 8350 8362
+ 8332 8037
+ 8335 3763
= 8365 8351
refl 8364
law 8367
subst 8366 8037 8016 8254 8368
= 8201 1
+ 321 430
spec 8345 430 8346
= 8201 4756
spec 8252 5 8253
refl 4128
law 8375
subst 8373 3464 430 8374 8376
subst 8370 8371 8332 8372 8377
subst 8324 4128 8332 8378 8326
subst 8203 8364 8333 8369 8379
subst 8203 8333 8330 8363 8380
subst 8331 8200 8330 8381 8326
+ 8329 430
+ 8215 423
+ 8384 8334
= 8385 1
+ 8016 8332
+ 8215 8342
+ 8215 1
+ 8334 8389
= 8388 8390
* 142 932
+ 8392 8
+ 8392 1
+ 5 8394
= 8393 8395
all 8396
spec 34 8016 2410
spec 8397 430 8398
spec 8391 321 8399
+ 8016 8371
+ 423 8334
+ 8215 8402
= 8403 8389
refl 8401
law 8405
subst 8404 8371 8332 8372 8406
+ 8384 1
+ 8215 4756
= 8408 8409
+ 8392 5
+ 8411 1
= 8412 8393
all 8413
spec 23 8016 2410
spec 8414 321 8415
spec 8410 430 8416
subst 8386 8401 8387 8407 8417
subst 8386 8387 8330 8400 8418
+ 8329 3464
+ 8384 8192
= 8421 8408
refl 8420
law 8423
subst 8422 3464 430 8374 8424
+ 1 8192
= 8198 8426
= 8197 1
= 8197 4756
refl 8195
law 8430
subst 8429 8037 8016 8254 8431
subst 8428 8338 8329 8347 8432
refl 8196
law 8434
subst 8427 8195 8329 8433 8435
subst 8199 8420 8383 8425 8436
subst 8199 8383 8330 8419 8437
subst 8199 8330 8200 8382 8438
subst 8199 8200 8185 8328 8439
= 8193 8426
refl 8189
law 8442
subst 8441 5224 8195 2410 8443
subst 8194 8196 8185 8440 8444
+ 7948 423
+ 430 8446
= 1 8193
+ 8446 430
* 142 486
+ 8450 429
+ 8451 8334
= 8452 1
+ 430 423
+ 7948 8454
+ 8450 8342
+ 8450 1
+ 8334 8457
= 8456 8458
* 321 932
+ 8460 8
+ 8460 1
+ 5 8462
= 8461 8463
all 8464
spec 34 7948 2410
spec 8465 430 8466
spec 8459 423 8467
+ 423 430
+ 7948 8469
+ 429 8334
+ 8450 8471
= 8472 8457
+ 429 1
+ 1 429
= 8474 8475
spec 15 423 2410
spec 8476 430 8477
refl 8470
law 8479
subst 8473 8469 8454 8478 8480
+ 8451 1
+ 8450 8474
= 8482 8483
+ 8460 5
+ 8485 1
= 8486 8461
all 8487
spec 23 7948 2410
spec 8488 423 8489
spec 8484 430 8490
subst 8453 8470 8455 8481 8491
subst 8453 8455 8447 8468 8492
+ 8446 3464
+ 8451 8192
= 8495 8482
refl 8494
law 8497
subst 8496 3464 430 8374 8498
= 8191 1
+ 423 7948
spec 8476 7948 8477
= 8191 8474
spec 8252 127 8253
refl 5224
law 8505
subst 8503 5223 7948 8504 8506
subst 8500 8501 8446 8502 8507
subst 8441 5224 8446 8508 8443
subst 8194 8494 8449 8499 8509
subst 8194 8449 8447 8493 8510
subst 8448 8189 8447 8511 8443
+ 430 7948
+ 423 8513
+ 8334 8450
+ 429 8515
= 8516 1
+ 430 8501
+ 429 8450
+ 8334 8519
= 8520 8342
refl 8518
law 8522
subst 8521 8501 8446 8502 8523
+ 429 8342
+ 8334 8474
= 8525 8526
+ 486 8
+ 486 1
+ 5 8529
= 8528 8530
all 8531
spec 34 423 2410
spec 8532 430 8533
spec 8527 7948 8534
subst 8517 8518 8447 8524 8535
= 8176 8474
= 8175 1
* 429 2202
* 486 2154
= 8540 1
+ 3464 5223
+ 8192 8190
= 8543 1
+ 430 5223
+ 8334 8190
= 8546 8342
refl 8545
law 8548
subst 8547 5223 7948 8504 8549
+ 1 8190
= 8543 8551
refl 8542
law 8553
subst 8552 3464 430 8374 8554
subst 8544 8545 8513 8550 8555
* 486 25
+ 8192 3521
= 8557 8558
spec 8271 5 8272
spec 8559 127 8560
subst 8541 8542 8513 8556 8561
= 8175 3521
spec 5095 5 5096
refl 8182
law 8565
subst 8563 150 2202 8564 8566
subst 8538 8539 8513 8562 8567
refl 8183
law 8569
subst 8537 8182 8513 8568 8570
subst 8188 8514 8447 8536 8571
subst 8188 8447 8189 8512 8572
subst 8188 8189 8185 8445 8573
mp 8186 8187 8574
intro 8575
mp 8180 8181 8576
intro 8577
mp 8174 2410 8578
intro 8579
gen 8580
mp 7847 2410 8581
intro 8582
dne 8583
mp 8165 2410 8584
intro 8585
gen 8586
mp 7850 2410 8587
intro 8588
dne 8589
mp 4358 2410 8590
intro 8591
gen 8592
mp 1794 2410 8593
intro 8594
dne 8595
mp 4351 2410 8596
intro 8597
gen 8598
mp 1797 2410 8599
intro 8600
dne 8601
intro 8602
intro 8603
gen 8604
gen 8605
gen 8606
gen 8607
mp 1820 8158 8608
intro 8609
+ 127 161
= 1823 8611
imp 8612 89
all 8613
imp 8614 89
= 1823 161
imp 8616 89
all 8617
imp 8618 89
= 1790 4736
imp 8620 89
all 8621
imp 8622 89
= 1790 142
imp 8624 89
all 8625
imp 8626 89
imp 8623 8627
imp 4780 8628
= 2275 18
imp 8630 89
all 8631
imp 8632 89
= 2275 17
imp 8634 89
all 8635
imp 8636 89
imp 8633 8637
imp 4821 8638
all 8639
spec 1774 127 2410
spec 8640 17 8641
spec 8629 163 8642
= 163 163
spec 8617 5 2410
refl 163
law 8646
mp 8644 8645 8647
intro 8648
mp 8619 8643 8649
= 608 1776
spec 8613 1 2410
= 1821 1
= 1 8611
refl 1776
law 8655
subst 8654 1776 1777 2410 8656
+ 0 1821
= 1 8658
= 8658 1
+ 0 533
spec 3 533 2410
= 8658 2
refl 1777
law 8664
subst 8663 608 533 6278 8665
subst 8660 8661 533 8662 8666
subst 8659 1777 533 8667 8665
subst 8653 533 1777 8668 6278
subst 8653 1777 1776 8657 8669
mp 8651 8652 8670
intro 8671
mp 8615 8650 8672
mp 1848 2410 8673
intro 8674
gen 8675
mp 1780 2410 8676
intro 8677
dne 8678
mp 612 2410 8679
intro 8680
gen 8681
mp 1783 2410 8682
intro 8683
dne 8684
intro 8685
gen 8686
gen 8687
mp 1787 8610 8688
intro 8689
= 608 4576
imp 8691 89
all 8692
imp 8693 89
= 1823 18
imp 8695 89
all 8696
imp 8697 89
imp 8698 3556
imp 6353 8699
= 1790 18
imp 8701 89
all 8702
imp 8703 89
imp 8704 4780
imp 5924 8705
all 8706
spec 1769 17 2410
spec 8707 1 8708
spec 8700 5 8709
mp 1765 8710 2410
spec 4524 1 6959
subst 3556 8 13 8712 2410
mp 8694 8711 8713
intro 8714
intro 8715
gen 8716
gen 8717
gen 8718
mp 1775 8690 8719
intro 8720
= 1823 2175
imp 8722 89
all 8723
+ 4956 1
= 8725 142
imp 8726 89
all 8727
imp 8728 89
refl 17
law 8730
subst 1275 17 0 2410 8731
spec 102 142 2410
subst 4821 0 17 8732 8733
intro 8734
= 128 0
imp 8736 89
all 8737
imp 8738 89
spec 1724 17 2410
+ 0 142
= 4683 8741
imp 8742 89
all 8743
imp 8744 89
+ 0 5
= 5103 8746
imp 8747 89
all 8748
imp 8749 89
= 143 0
imp 8751 89
all 8752
imp 8753 89
imp 8750 8754
+ 762 1
= 8756 18
imp 8757 89
all 8758
imp 8759 89
= 3081 17
imp 8761 89
all 8762
imp 8763 89
imp 8760 8764
all 8765
spec 181 17 2410
spec 8766 0 8767
spec 8755 127 8768
= 8725 8741
imp 8770 89
all 8771
imp 8772 89
= 4683 4956
imp 8774 89
all 8775
imp 8776 89
+ 321 142
= 4697 8778
imp 8779 89
all 8780
imp 8781 89
+ 8778 1
= 8783 5
imp 8784 89
all 8785
imp 8786 89
imp 8787 4709
imp 8782 8788
+ 0 127
spec 4724 2175 4725
spec 8789 8790 8791
= 2156 2175
= 4682 1
imp 8794 4709
spec 125 2156 2410
spec 8795 2175 8796
= 1 4956
spec 5095 17 5096
refl 2175
law 8800
subst 8798 2175 2156 8799 8801
mp 8793 8797 8802
mp 8777 8792 8803
= 143 8741
imp 8805 89
all 8806
imp 8807 89
= 8783 321
imp 8809 89
all 8810
imp 8811 89
imp 3085 8787
imp 8812 8813
+ 423 321
+ 8815 1
= 8816 17
imp 8817 89
all 8818
imp 8819 89
= 8816 5
imp 8821 89
all 8822
imp 8823 89
imp 123 8824
imp 8820 8825
all 8826
spec 140 2175 2410
spec 8827 127 8828
spec 8814 8790 8829
mp 8729 8830 2410
= 127 8790
spec 3105 8790 3106
= 1 8741
spec 3 127 2410
refl 8790
law 8836
subst 8834 8790 127 8835 8837
mp 8832 8833 8838
mp 8808 8831 8839
mp 8773 8804 8840
mp 8745 8769 8841
mp 8739 8740 8842
mp 1251 8735 8843
intro 8844
= 3700 142
imp 8846 89
all 8847
imp 8848 89
= 8725 1788
imp 8850 89
all 8851
imp 8852 89
= 8783 5052
imp 8854 89
all 8855
imp 8856 89
+ 5052 1
= 8858 5
imp 8859 89
all 8860
imp 8861 89
imp 8862 8787
imp 8857 8863
spec 8827 1823 8828
spec 8864 127 8865
= 2175 1823
= 4956 1
imp 8868 8787
spec 125 2175 2410
spec 8869 1823 8870
= 1 1788
refl 1823
law 8873
subst 8872 1823 2175 2410 8874
mp 8867 8871 8875
mp 8853 8866 8876
= 6888 142
imp 8878 89
all 8879
imp 8880 89
= 3700 3694
imp 8882 89
all 8883
imp 8884 89
= 8858 3715
imp 8886 89
all 8887
imp 8888 89
+ 3715 1
= 8890 5
imp 8891 89
all 8892
imp 8893 89
imp 8894 8862
imp 8889 8895
+ 5223 1
= 8897 17
imp 8898 89
all 8899
imp 8900 89
= 8897 5
imp 8902 89
all 8903
imp 8904 89
imp 123 8905
imp 8901 8906
all 8907
spec 140 1823 2410
spec 8908 1821 8909
spec 8896 127 8910
= 4756 423
imp 8912 89
all 8913
imp 8914 89
= 8858 2273
imp 8916 89
all 8917
imp 8918 89
imp 123 8919
imp 8915 8920
= 8474 429
imp 8922 89
all 8923
imp 8924 89
+ 8037 1
= 8926 3464
imp 8927 89
all 8928
imp 8929 89
imp 123 8930
imp 8925 8931
all 8932
= 8529 127
imp 8934 89
all 8935
imp 8936 89
+ 8192 1
= 8938 163
imp 8939 89
all 8940
imp 8941 89
imp 123 8942
imp 8937 8943
all 8944
all 8945
spec 172 142 2410
spec 8946 142 8947
spec 8933 1 8948
spec 8921 5 8949
spec 107 142 2410
mp 4746 8950 8951
imp 635 627
spec 221 5 2410
spec 8953 1 8954
mp 215 8955 2410
mp 219 8952 8956
mp 8885 8911 8957
= 1821 127
= 3694 1
imp 8960 8894
spec 125 1821 2410
spec 8961 127 8962
mp 8959 8963 2410
mp 8881 8958 8964
mp 8849 8877 8965
mp 8729 8845 8966
mp 6357 2410 8967
intro 8968
= 2275 142
imp 8970 89
all 8971
imp 8972 89
spec 8971 1 2410
= 4547 4956
+ 1 2273
= 8976 5094
= 2273 142
imp 8977 8978
+ 1 8037
= 8980 13
= 8037 5
imp 8981 8982
all 8983
spec 46 1790 2410
spec 8984 127 8985
spec 8979 142 8986
= 2274 1
+ 3694 1790
+ 3715 2273
= 8990 1
* 321 25
* 423 150
= 8993 1
= 8993 2275
refl 8992
law 8996
subst 8995 25 5 2410 8997
subst 8994 1788 4956 2410 8998
= 1 8993
* 423 128
+ 3715 2275
= 9001 9002
* 429 8
+ 3464 3466
= 9004 9005
all 9006
spec 74 321 2410
spec 9007 17 9008
spec 9003 1 9009
subst 9000 8992 8989 9010 8997
subst 8991 8992 4956 8999 9011
= 2274 8976
= 1 3715
refl 3694
law 9015
subst 9014 3694 142 2410 9016
refl 4547
law 9018
subst 9013 142 3694 9017 9019
subst 8988 8989 4956 9012 9020
mp 8975 8987 9021
mp 6354 8974 9022
intro 9023
mp 8973 2410 9024
intro 9025
gen 9026
mp 122 2410 9027
intro 9028
dne 9029
mp 6357 2410 9030
intro 9031
mp 215 8969 9032
intro 9033
dne 9034
mp 6357 2410 9035
intro 9036
gen 9037
mp 8724 2410 9038
intro 9039
dne 9040
mp 6353 2410 9041
intro 9042
gen 9043
mp 611 2410 9044
intro 9045
dne 9046
intro 9047
intro 9048
gen 9049
gen 9050
gen 9051
mp 1770 8721 9052
intro 9053
mp 1741 2410 2410
intro 9055
intro 9056
mp 1743 2410 9057
intro 9058
dne 9059
mp 631 2410 2410
intro 9061
intro 9062
mp 1740 9060 9063
intro 9064
dne 9065
mp 631 2410 9066
mp 1743 2410 7661
intro 9068
dne 9069
mp 718 2410 9070
imp 784 718
imp 674 9072
all 9073
imp 9074 89
imp 2332 9075
imp 9076 89
imp 9077 89
imp 5777 9078
mp 9077 2410 2410
intro 9080
intro 9081
mp 9079 2410 9082
intro 9083
dne 9084
mp 9074 2410 2410
intro 9086
intro 9087
mp 9076 9085 9088
intro 9089
dne 9090
spec 9073 1 9091
mp 784 9092 2410
mp 718 9093 2410
intro 9094
intro 9095
gen 9096
mp 1747 9071 9097
intro 9098
mp 1750 9067 9099
intro 9100
intro 9101
gen 9102
gen 9103
gen 9104
mp 1757 9054 9105
intro 9106
mp 102 2410 6103
spec 92 1 2410
mp 92 2410 9109
intro 2410
intro 9111
gen 9112
mp 1728 9110 9113
intro 9114
mp 1731 9108 9115
intro 9116
gen 9117
mp 1735 9107 9118
intro 9119
spec 228 0 3041
mp 1723 9121 2410
mp 112 9122 3062
intro 9123
gen 9124
mp 1725 9120 9125
intro 9126
= 8 51
imp 9128 89
all 9129
imp 9130 89
imp 1713 89
imp 9131 9132
imp 1497 9133
all 9134
* 406 406
= 1304 9136
imp 9137 89
all 9138
imp 9139 89
= 1304 1529
imp 9141 89
all 9142
imp 9143 89
imp 219 9132
imp 1497 9145
all 9146
imp 9147 1720
imp 9144 9148
imp 1709 9149
spec 1704 1295 2410
spec 9150 51 9151
+ 406 51
= 9153 1295
spec 1707 51 2410
= 9153 1
subst 1714 1295 2782 2862 2859
= 9153 1414
refl 9153
law 9159
subst 9158 406 2692 2775 9160
subst 9156 2835 2782 2839 9161
subst 9156 2782 1295 9157 9162
mp 9154 9155 9163
intro 9164
mp 1709 9152 9165
+ 1296 0
= 9167 9136
spec 9138 0 2410
= 9167 1
+ 51 2782
= 1 9136
= 9136 1
* 2692 2692
= 9174 1
+ 2692 2692
spec 2837 2692 2838
* 51 2692
+ 9178 9178
= 9179 1
+ 2692 9178
= 9181 2836
= 9178 1
+ 1515 1515
= 9184 1
+ 51 1515
= 9186 246
refl 9186
law 9188
subst 9187 1515 51 2923 9189
+ 1 1515
= 9184 9191
refl 9184
law 9193
subst 9192 1515 51 2923 9194
subst 9185 9186 2692 9190 9195
spec 2928 51 2934
subst 9183 9184 2692 9196 9197
refl 9181
law 9199
subst 9182 9178 2692 9198 9200
+ 1 9178
= 9179 9202
refl 9179
law 9204
subst 9203 9178 2692 9198 9205
subst 9180 9181 9176 9201 9206
spec 2811 2692 2817
subst 9175 9179 9176 9207 9208
subst 9175 9176 9171 9177 9209
* 2692 406
= 9211 2786
refl 9211
law 9213
subst 9212 406 2692 2775 9214
= 9136 5363
refl 9136
law 9217
subst 9216 406 2692 2775 9218
subst 9173 9211 9174 9215 9219
subst 9173 9174 9171 9210 9220
subst 9172 9136 9171 9221 9218
+ 9171 0
add0 9171
law 9224
= 9167 2967
= 1296 1
+ 2782 51
= 9228 1
+ 51 2835
= 9230 246
refl 9230
law 9232
subst 9231 2835 2782 2839 9233
+ 2782 1
+ 51 2836
= 9235 9236
spec 2676 2692 2677
spec 9237 51 9238
subst 9229 9230 9171 9234 9239
s 2782
= 1 9228
+ 2782 0
s 9243
= 9244 208
add0 2782
law 9246
refl 9244
law 9248
subst 9245 9243 2782 9247 9249
addS 2782 0
law 9251
subst 9229 9244 9241 9250 9252
refl 9228
law 9254
subst 9242 9228 9241 9253 9255
= 1296 208
refl 1296
law 9258
subst 9257 1295 2782 2862 9259
subst 9227 9241 9228 9256 9260
subst 9227 9228 9171 9240 9261
refl 9167
law 9263
subst 9226 1296 9171 9262 9264
subst 9170 9223 9171 9225 9265
subst 9170 9171 9136 9222 9266
mp 9168 9169 9267
intro 9268
mp 9140 9166 9269
= 407 51
imp 9271 89
all 9272
imp 9273 89
spec 196 51 2410
imp 123 1497
imp 1589 9276
all 9277
spec 140 406 2410
spec 9278 1 9279
spec 9277 51 9280
mp 1497 9281 2410
mp 9131 9282 2410
mp 9274 9275 9283
intro 9284
intro 9285
intro 9286
gen 9287
mp 9135 9270 9288
mp 1720 9127 9289
intro 9290
= 1535 142
imp 9292 89
all 9293
imp 9294 89
= 320 1529
imp 9296 89
all 9297
imp 9298 89
imp 9299 89
imp 9295 9300
imp 9301 89
imp 9302 123
all 9303
imp 9304 1691
imp 1497 9305
all 9306
imp 9307 89
imp 1589 9308
imp 9309 89
imp 1700 9310
imp 9310 1700
imp 9312 89
imp 9311 9313
spec 1689 5 2410
mp 9312 2410 2410
intro 9316
intro 9317
mp 9314 9315 9318
intro 9319
dne 9320
imp 784 89
imp 627 9322
imp 1497 9323
spec 9324 1 2410
mp 1497 9325 2410
imp 4506 89
imp 9327 627
spec 1525 5 2410
spec 9328 1 9329
imp 9302 89
all 9331
spec 1576 17 2410
= 320 142
imp 9334 89
all 9335
imp 9336 89
spec 196 127 2410
* 258 258
+ 9339 1
= 9340 142
imp 9341 89
all 9342
imp 9343 89
= 320 9339
imp 9345 89
all 9346
imp 9347 89
* 319 319
= 2497 9349
imp 9350 89
all 9351
imp 9352 89
+ 9349 1
= 9354 5
imp 9355 89
all 9356
imp 9357 89
imp 9358 7425
imp 9353 9359
= 3710 17
imp 9361 89
all 9362
imp 9363 89
= 3710 5
imp 9365 89
all 9366
imp 9367 89
imp 123 9368
imp 9364 9369
all 9370
* 183 183
spec 140 258 2410
spec 9371 9372 9373
spec 9360 127 9374
mp 9348 9375 2410
= 9340 646
imp 9377 89
all 9378
imp 9379 89
= 9354 1655
imp 9381 89
all 9382
imp 9383 89
= 1656 5
imp 9385 89
all 9386
imp 9387 89
imp 9388 9358
imp 9384 9389
* 322 322
+ 9391 1
= 9392 17
imp 9393 89
all 9394
imp 9395 89
= 9392 5
imp 9397 89
all 9398
imp 9399 89
imp 123 9400
imp 9396 9401
all 9402
* 1 1
spec 140 9372 2410
spec 9403 9404 9405
spec 9390 127 9406
= 9354 69
imp 9408 89
all 9409
imp 9410 89
imp 4516 9411
imp 4512 9412
= 2497 127
imp 9414 89
all 9415
imp 9416 89
* 322 17
+ 9418 1
= 9419 163
imp 9420 89
all 9421
imp 9422 89
imp 123 9423
imp 9417 9424
all 9425
= 3710 127
imp 9427 89
all 9428
imp 9429 89
* 424 17
+ 9431 1
= 9432 163
imp 9433 89
all 9434
imp 9435 89
imp 123 9436
imp 9430 9437
all 9438
all 9439
spec 172 183 2410
spec 9440 1 9441
spec 9426 183 9442
spec 9413 1 9443
imp 136 4516
imp 1598 9445
= 2497 17
imp 9447 89
all 9448
imp 9449 89
imp 123 7425
imp 9450 9451
all 9452
spec 140 183 2410
spec 9453 5 9454
spec 9446 1 9455
mp 4580 9456 2410
= 1535 321
imp 9458 89
all 9459
imp 9460 89
= 2497 1529
imp 9462 89
all 9463
imp 9464 89
imp 9465 89
imp 9461 9466
imp 9467 89
imp 9468 136
spec 9469 1 2410
mp 9302 9470 2410
mp 123 9457 9471
mp 4506 9444 9472
mp 4506 9473 9472
mp 9380 9407 9474
mp 9295 2410 2410
intro 9476
intro 9477
mp 9301 2410 9478
intro 9479
dne 9480
mp 9295 9475 9481
mp 9344 9376 9482
mp 9337 9338 9483
mp 89 2410 9484
intro 9485
gen 9486
mp 9332 9333 9487
intro 9488
dne 9489
intro 9490
mp 1523 9330 9491
mp 219 9326 9492
mp 718 9493 2410
intro 9494
intro 9495
intro 9496
gen 9497
mp 9307 5277 9498
intro 9499
mp 9310 9321 9500
intro 9501
intro 9502
intro 9503
gen 9504
gen 9505
mp 1705 9291 9506
intro 9507
mp 1497 2410 2410
intro 9509
intro 9510
mp 1504 2410 9511
intro 9512
dne 9513
mp 1497 2410 9514
imp 1671 89
all 9516
spec 1576 5 2410
imp 4506 1580
imp 2107 9519
imp 1765 9520
spec 1593 5 2410
spec 9521 17 9522
mp 2332 9523 2410
mp 1589 9524 2410
imp 201 4506
imp 7247 9526
spec 4519 208 4520
spec 9527 17 9528
= 453 6
imp 9530 89
all 9531
imp 9532 89
imp 136 9533
spec 190 5 2410
spec 9534 1 9535
imp 9302 136
spec 9537 1 2410
mp 1671 9538 2410
mp 123 9536 9539
mp 188 9529 9540
imp 9302 1257
spec 1623 17 2410
mp 2107 2410 2410
intro 9544
intro 9545
mp 2112 2410 9546
intro 9547
dne 9548
mp 2107 9543 9549
spec 9542 1 9550
mp 1671 9551 2410
mp 725 9541 9552
mp 949 9525 9553
mp 2113 9554 2410
mp 89 2410 9555
intro 9556
gen 9557
mp 9517 9518 9558
intro 9559
dne 9560
intro 9561
intro 9562
intro 9563
gen 9564
mp 1681 9515 9565
intro 9566
intro 9567
mp 1685 2410 9568
spec 1653 1 2410
mp 1497 9570 2410
mp 1580 9571 2410
imp 9468 123
all 9573
imp 9574 9322
imp 1497 9575
spec 9576 1 2410
spec 1641 1 2410
spec 1640 17 9578
= 64 17
spec 716 5 2410
= 5644 1
= 1 69
= 70 5759
spec 66 5 2410
spec 9584 1 9585
refl 59
law 9587
subst 9583 59 64 9586 9588
subst 9582 59 17 2410 9589
mp 9580 9581 9590
intro 9591
mp 718 9579 9592
spec 5508 17 5509
imp 1497 250
imp 1314 9595
spec 7188 406 7189
spec 9596 17 9597
spec 117 51 2410
mp 1314 9598 9599
mp 2107 9600 2410
mp 780 9594 9601
mp 3900 9602 8732
intro 9603
mp 2004 9593 9604
mp 206 9605 3199
intro 9606
mp 3057 3063 9607
mp 250 3055 9608
imp 4506 1912
spec 204 5 2410
spec 9610 17 9611
mp 949 9612 2410
subst 1499 1 51 2410 3925
spec 53 5 2410
subst 6459 51 1 9614 9615
subst 9583 59 5 9616 9588
subst 1911 59 17 2410 9617
mp 1949 9613 9618
intro 9619
mp 1061 9620 3206
intro 9621
mp 3051 9609 9622
mp 1497 9577 9623
= 1656 142
imp 9625 89
all 9626
imp 9627 89
* 127 127
+ 9629 1
= 9630 321
imp 9631 89
all 9632
imp 9633 89
imp 9634 9469
= 1656 423
imp 9636 89
all 9637
imp 9638 89
= 1535 423
imp 9640 89
all 9641
imp 9642 89
= 3710 1529
imp 9644 89
all 9645
imp 9646 89
imp 9647 89
imp 9643 9648
imp 9649 89
imp 9650 123
imp 9639 9651
all 9652
spec 1675 127 2410
spec 9653 5 9654
spec 9635 1 9655
all 1260
imp 9657 89
= 1656 655
imp 9659 89
all 9660
imp 9661 89
= 9630 1895
imp 9663 89
all 9664
imp 9665 89
= 6985 5
imp 9667 89
all 9668
imp 9669 89
= 9630 5
imp 9671 89
all 9672
imp 9673 89
imp 9670 9674
imp 9666 9675
* 142 142
+ 9677 1
= 9678 17
imp 9679 89
all 9680
imp 9681 89
= 9678 5
imp 9683 89
all 9684
imp 9685 89
imp 123 9686
imp 9682 9687
all 9688
spec 140 646 2410
spec 9689 69 9690
spec 9676 127 9691
= 128 142
imp 9693 89
all 9694
imp 9695 89
= 9630 1821
imp 9697 89
all 9698
imp 9699 89
imp 136 9700
imp 9696 9701
= 143 321
imp 9703 89
all 9704
imp 9705 89
= 162 1788
imp 9707 89
all 9708
imp 9709 89
imp 123 9710
imp 9706 9711
all 9712
= 6888 163
imp 9714 89
all 9715
imp 9716 89
imp 123 9717
imp 7231 9718
all 9719
all 9720
spec 172 5 2410
spec 9721 17 9722
spec 9713 5 9723
spec 9702 5 9724
imp 132 89
imp 846 89
imp 9727 670
spec 221 17 2410
spec 9728 5 9729
mp 9726 9730 2410
mp 681 9725 9731
mp 6405 9732 6427
mp 9662 9692 9733
= 69 127
imp 7030 9670
spec 125 69 2410
spec 9736 127 9737
mp 9735 9738 2410
mp 9658 9734 9739
mp 9628 9656 9740
mp 9302 9741 2410
intro 9742
gen 9743
mp 9304 9624 9744
mp 718 9745 9592
mp 89 2410 9746
intro 9747
all 9537
spec 9576 5 2410
mp 1589 9750 2410
= 9630 142
imp 9752 89
all 9753
imp 9754 89
= 9678 321
imp 9756 89
all 9757
imp 9758 89
imp 9468 846
imp 9759 9760
spec 9653 17 9654
spec 9761 1 9762
= 9630 655
imp 9764 89
all 9765
imp 9766 89
= 9678 1895
imp 9768 89
all 9769
imp 9770 89
imp 9670 9686
imp 9771 9772
* 321 321
+ 9774 1
= 9775 17
imp 9776 89
all 9777
imp 9778 89
= 9775 5
imp 9780 89
all 9781
imp 9782 89
imp 123 9783
imp 9779 9784
all 9785
spec 140 1655 2410
spec 9786 69 9787
spec 9773 127 9788
= 9678 1821
imp 9790 89
all 9791
imp 9792 89
imp 846 9793
imp 4735 9794
= 6888 1788
imp 9796 89
all 9797
imp 9798 89
imp 123 9799
imp 4746 9800
all 9801
= 8858 163
imp 9803 89
all 9804
imp 9805 89
imp 123 9806
imp 4760 9807
all 9808
all 9809
spec 172 17 2410
spec 9810 17 9811
spec 9802 17 9812
spec 9795 5 9813
mp 4731 9814 4775
mp 132 9815 2410
mp 9767 9789 9816
mp 9658 9817 9739
mp 9755 9763 9818
mp 9302 9819 2410
intro 9820
gen 9821
mp 9749 9751 9822
mp 2332 9823 2410
mp 89 2410 9824
intro 9825
mp 215 9748 9826
intro 9827
dne 9828
mp 89 2410 9829
intro 9830
gen 9831
mp 630 2410 9832
intro 9833
dne 9834
intro 9835
mp 315 2410 2410
intro 9837
intro 9838
mp 1644 2410 9839
intro 9840
dne 9841
mp 315 9836 9842
intro 9843
mp 1644 2410 9511
intro 9845
dne 9846
mp 1497 9844 9847
intro 9848
mp 1645 2410 2410
intro 9850
intro 9851
mp 1647 2410 9852
intro 9853
dne 9854
mp 1645 9849 9855
intro 9856
mp 1647 2410 9063
intro 9858
dne 9859
mp 631 9857 9860
intro 9861
mp 1648 9862 2410
mp 89 2410 9863
intro 9864
gen 9865
mp 1650 9572 9866
intro 9867
dne 9868
intro 9869
dne 9870
intro 9871
mp 1681 2410 2410
intro 9873
intro 9874
mp 1683 2410 9875
intro 9876
dne 9877
mp 1681 9872 9878
intro 9879
mp 1683 2410 9511
intro 9881
dne 9882
mp 1497 9880 9883
intro 9884
mp 1684 9885 2410
intro 9886
mp 1686 9569 9887
intro 9888
gen 9889
mp 1690 9508 9890
intro 9891
spec 1525 1 2410
spec 1524 5 9893
= 453 127
imp 9895 89
all 9896
imp 9897 89
spec 196 17 2410
+ 1529 1
= 9900 127
imp 9901 89
all 9902
imp 9903 89
= 320 9372
imp 9905 89
all 9906
imp 9907 89
+ 9372 1
= 9909 5
imp 9910 89
all 9911
imp 9912 89
imp 9913 4516
imp 9908 9914
* 208 208
spec 9453 9916 9454
spec 9915 17 9917
mp 1668 2410 2410
intro 9919
intro 9920
mp 1670 2410 9921
intro 9922
dne 9923
mp 1668 9918 9924
= 9900 1655
imp 9926 89
all 9927
imp 9928 89
= 9909 9629
imp 9930 89
all 9931
imp 9932 89
imp 9674 9913
imp 9933 9934
= 9340 17
imp 9936 89
all 9937
imp 9938 89
= 9340 5
imp 9940 89
all 9941
imp 9942 89
imp 123 9943
imp 9939 9944
all 9945
spec 140 9916 2410
spec 9946 646 9947
spec 9935 17 9948
= 9909 163
imp 9950 89
all 9951
imp 9952 89
imp 201 9953
imp 949 9954
* 258 17
+ 9956 1
= 9957 1821
imp 9958 89
all 9959
imp 9960 89
imp 123 9961
imp 3357 9962
all 9963
* 319 17
+ 9965 1
= 9966 163
imp 9967 89
all 9968
imp 9969 89
imp 123 9970
imp 1598 9971
all 9972
all 9973
spec 172 208 2410
spec 9974 5 9975
spec 9964 208 9976
spec 9955 5 9977
mp 315 9978 2410
mp 315 9979 2410
mp 9929 9949 9980
mp 1660 9981 2410
mp 9904 9925 9982
mp 9898 9899 9983
intro 9984
mp 1643 9894 9985
intro 9986
intro 9987
gen 9988
gen 9989
gen 9990
mp 1676 9892 9991
intro 9992
spec 1636 1 2410
mp 1497 9994 2410
mp 1580 9995 2410
imp 725 89
imp 1497 9997
imp 9998 89
imp 9999 89
imp 718 10000
imp 10001 89
imp 10002 89
all 10003
imp 10004 89
spec 10003 1 2410
spec 1640 5 9578
mp 631 10007 2410
= 0 5
spec 5508 5 5509
spec 9596 5 9597
mp 1314 10011 9599
mp 1589 10012 2410
mp 599 10010 10013
mp 10009 10014 6097
intro 10015
mp 1638 10008 10016
mp 206 10017 3199
intro 10018
mp 3057 3063 10019
mp 250 3055 10020
mp 3051 10021 3208
mp 1497 2410 10022
spec 225 1 2410
spec 224 5 10024
spec 558 1 2410
spec 557 5 10026
mp 631 10027 2410
mp 1638 10028 10016
mp 219 10025 10029
mp 1625 10030 2410
mp 315 10023 10031
intro 10032
mp 1645 9061 10033
intro 10034
mp 1648 10006 10035
intro 10036
intro 10037
mp 1625 2410 2410
intro 10039
intro 10040
mp 1627 2410 10041
intro 10042
dne 10043
mp 1625 10038 10044
intro 10045
mp 1498 2410 2410
intro 10047
intro 10048
mp 1627 2410 10049
intro 10050
dne 10051
mp 1498 10046 10052
intro 10053
mp 1628 2410 2410
intro 10055
intro 10056
mp 1630 2410 10057
intro 10058
dne 10059
mp 1628 10054 10060
intro 10061
mp 1630 2410 9063
intro 10063
dne 10064
mp 631 10062 10065
intro 10066
mp 1631 10067 2410
mp 10005 2410 10068
intro 10069
gen 10070
mp 1633 9996 10071
intro 10072
dne 10073
intro 10074
intro 10075
gen 10076
mp 1654 9993 10077
intro 10078
spec 1482 1 2410
subst 631 5 0 2410 2410
mp 1481 10080 10081
mp 206 2410 10082
intro 10083
intro 10084
intro 10085
gen 10086
gen 10087
mp 1642 10079 10088
intro 10089
imp 1459 89
imp 10091 89
imp 1498 10092
imp 10093 89
imp 10094 89
imp 718 10095
imp 10096 89
imp 10097 89
all 10098
imp 10099 89
spec 10098 1 2410
mp 1625 10047 2410
intro 10102
mp 1628 9061 10103
intro 10104
mp 1631 10101 10105
intro 10106
mp 10100 2410 10107
intro 10108
dne 10109
intro 10110
intro 10111
gen 10112
mp 1502 9509 10113
intro 10114
mp 1505 2410 10115
intro 10116
dne 10117
intro 10118
intro 10119
gen 10120
mp 1637 10090 10121
intro 10122
imp 1671 725
imp 2107 10124
spec 1620 5 2410
spec 10125 1 10126
mp 1589 10127 2410
mp 1554 10128 2410
intro 10129
gen 10130
intro 10131
gen 10132
mp 1624 10123 10133
intro 10134
= 1656 17
imp 10136 89
all 10137
imp 10138 89
= 184 1655
imp 10140 89
all 10141
imp 10142 89
= 453 9629
imp 10144 89
all 10145
imp 10146 89
imp 9674 4506
imp 10147 10148
spec 4519 646 4520
spec 10149 5 10150
spec 1616 5 2410
mp 1589 10152 2410
mp 10143 10151 10153
= 1656 646
imp 10155 89
all 10156
imp 10157 89
= 9630 1655
imp 10159 89
all 10160
imp 10161 89
imp 9388 9674
imp 10162 10163
spec 9689 9404 9690
spec 10164 5 10165
= 9630 69
imp 10167 89
all 10168
imp 10169 89
imp 136 10170
imp 132 10171
spec 9721 1 9722
spec 170 5 10173
spec 10172 1 10174
mp 123 10175 2410
mp 123 10176 2410
mp 10158 10166 10177
mp 1547 2410 2410
intro 10179
intro 10180
mp 1553 2410 10181
intro 10182
dne 10183
mp 1547 10178 10184
mp 10139 10154 10185
mp 4607 4608 10186
intro 10187
mp 215 4645 10188
intro 10189
intro 10190
gen 10191
gen 10192
mp 1621 10135 10193
intro 10194
+ 409 1
= 10196 646
imp 10197 89
all 10198
imp 10199 89
= 7 409
imp 10201 89
all 10202
imp 10203 89
* 51 17
s 10205
= 184 10206
imp 10207 89
all 10208
imp 10209 89
+ 10206 1
= 10211 5
imp 10212 89
all 10213
imp 10214 89
imp 10215 201
imp 10210 10216
s 55
spec 4583 10218 4584
spec 10217 9404 10219
= 208 10218
imp 2964 201
spec 125 208 2410
spec 10222 10218 10223
= 1 409
= 409 1
= 409 208
refl 10218
law 10228
subst 10227 55 1 2801 10229
subst 10226 208 1414 2982 10230
subst 10226 1414 246 2645 10231
subst 10225 10218 246 10232 10229
subst 2964 246 10218 10233 2983
mp 10221 10224 10234
mp 10204 10220 10235
= 10211 1655
imp 10237 89
all 10238
imp 10239 89
imp 9388 10215
imp 10240 10241
* 51 127
s 10243
+ 10244 1
= 10245 17
imp 10246 89
all 10247
imp 10248 89
= 10245 5
imp 10250 89
all 10251
imp 10252 89
imp 123 10253
imp 10249 10254
all 10255
spec 140 10218 2410
spec 10256 9404 10257
spec 10242 9404 10258
= 10211 69
imp 10260 89
all 10261
imp 10262 89
imp 123 10263
imp 599 10264
imp 1589 10265
= 10211 163
imp 10267 89
all 10268
imp 10269 89
imp 123 10270
imp 599 10271
imp 2107 10272
all 10273
all 10274
spec 1610 51 2410
spec 10275 1 10276
spec 10274 1 10277
spec 10266 1 10278
mp 1497 10279 2410
spec 9596 1 9597
mp 1314 10281 9599
mp 1497 10282 2410
mp 250 10280 10283
spec 107 1 2410
mp 107 10284 10285
mp 10200 10259 10286
= 9404 9404
= 646 1
imp 10289 9388
spec 125 9404 2410
spec 10290 9404 10291
refl 9404
law 10293
mp 10288 10292 10294
mp 1539 10287 10295
mp 10200 10236 10296
intro 10297
gen 10298
mp 1617 10195 10299
intro 10300
= 1600 9965
imp 10302 89
all 10303
imp 10304 89
* 322 127
= 1135 10306
imp 10307 89
all 10308
imp 10309 89
+ 10306 1
= 10311 5
imp 10312 89
all 10313
imp 10314 89
= 1135 5
imp 10316 89
all 10317
imp 10318 89
imp 10315 10319
imp 10310 10320
* 423 142
s 10322
+ 10323 1
= 10324 17
imp 10325 89
all 10326
imp 10327 89
= 10324 5
imp 10329 89
all 10330
imp 10331 89
imp 123 10332
imp 10328 10333
all 10334
s 163
spec 140 10336 2410
spec 10335 7274 10337
spec 10321 70 10338
+ 161 51
+ 10340 1
= 10341 9965
imp 10342 89
all 10343
imp 10344 89
= 1600 10340
imp 10346 89
all 10347
imp 10348 89
+ 1133 51
= 1135 10350
imp 10351 89
all 10352
imp 10353 89
+ 10350 1
= 10355 5
imp 10356 89
all 10357
imp 10358 89
imp 10359 10319
imp 10354 10360
+ 163 51
spec 10335 10362 10337
spec 10361 7274 10363
= 10336 10362
= 1599 1
imp 10366 10319
spec 125 10336 2410
spec 10367 10362 10368
+ 51 5867
= 1 10340
= 10340 1
+ 5867 51
+ 2036 1
+ 1 2036
= 10374 10375
spec 15 5867 2410
spec 10376 51 10377
= 10340 1414
refl 10362
law 10380
subst 10379 163 5867 6178 10381
subst 10372 10373 10370 10378 10382
subst 10371 10362 10370 10383 10381
s 5867
+ 2036 51
= 1 10386
= 10386 1
+ 5867 0
s 10389
+ 2036 0
s 10391
= 10392 208
add0 5867
law 10394
refl 10390
law 10396
subst 10393 10389 5867 10395 10397
addS 5867 0
law 10399
subst 10388 10390 10385 10398 10400
refl 10373
law 10402
subst 10387 10373 10385 10401 10403
= 1599 208
refl 10336
law 10406
subst 10405 163 5867 6178 10407
subst 10366 10385 10373 10404 10408
subst 10366 10373 10370 10378 10409
subst 10366 10370 10362 10384 10410
mp 10365 10369 10411
mp 10349 10364 10412
+ 161 17
+ 10414 1
= 10415 9965
imp 10416 89
all 10417
imp 10418 89
= 10341 10414
imp 10420 89
all 10421
imp 10422 89
+ 1133 127
= 10355 10424
imp 10425 89
all 10426
imp 10427 89
+ 10424 1
= 10429 5
imp 10430 89
all 10431
imp 10432 89
imp 10433 10359
imp 10428 10434
+ 10322 51
+ 10436 1
= 10437 17
imp 10438 89
all 10439
imp 10440 89
= 10437 5
imp 10442 89
all 10443
imp 10444 89
imp 123 10445
imp 10441 10446
all 10447
+ 163 5
spec 140 10362 2410
spec 10448 10449 10450
spec 10435 7274 10451
= 162 161
imp 10453 89
all 10454
imp 10455 89
+ 1133 1
= 10457 1133
imp 10458 89
all 10459
imp 10460 89
+ 1133 5
= 10355 10462
imp 10463 89
all 10464
imp 10465 89
imp 250 10466
imp 10461 10467
+ 10322 1
= 10469 10322
imp 10470 89
all 10471
imp 10472 89
+ 10322 17
+ 10474 1
+ 10322 5
= 10475 10476
imp 10477 89
all 10478
imp 10479 89
imp 123 10480
imp 10473 10481
all 10482
* 429 321
+ 10484 1
= 10485 127
imp 10486 89
all 10487
imp 10488 89
+ 10484 17
+ 10490 1
= 10491 150
imp 10492 89
all 10493
imp 10494 89
imp 123 10495
imp 10489 10496
all 10497
all 10498
spec 159 163 2410
spec 10499 163 10500
spec 10483 51 10501
spec 10468 5 10502
spec 107 163 2410
mp 10456 10503 10504
mp 599 10505 2410
mp 10423 10452 10506
= 10449 7274
= 10414 1
imp 10509 10433
spec 125 10449 2410
spec 10510 7274 10511
+ 5 5867
= 1 9965
= 9965 1
+ 51 127
* 10516 5
+ 51 142
* 10518 17
= 10519 1
+ 408 163
+ 10205 161
= 10522 1
+ 5 163
+ 17 161
= 10525 25
refl 10524
law 10527
subst 10526 163 5867 6178 10528
+ 1 161
= 10522 10530
spec 56 5 2410
refl 10521
law 10533
subst 10531 408 5 10532 10534
subst 10523 10524 10513 10529 10535
* 10518 1
+ 55 1823
= 10537 10538
spec 2815 127 2816
spec 10539 5 10540
subst 10520 10521 10513 10536 10541
= 9965 5759
= 319 1
spec 5095 51 5096
= 1 2584
= 2584 1
s 4405
s 4999
= 10549 208
refl 10548
law 10551
subst 10550 4405 127 4407 10552
addS 127 0
law 10554
subst 10547 10548 258 10553 10555
refl 1294
law 10557
subst 10546 1294 258 10556 10558
subst 10544 1294 10516 10545 10559
refl 7274
law 10561
subst 10543 258 10516 10560 10562
subst 10515 10517 10513 10542 10563
subst 10514 7274 10513 10564 10562
+ 5867 5
spec 10376 5 10377
= 10414 42
refl 10449
law 10569
subst 10568 163 5867 6178 10570
subst 10509 10566 10513 10567 10571
subst 10509 10513 7274 10565 10572
mp 10508 10512 10573
mp 10419 10507 10574
mp 10345 10413 10575
mp 10305 10339 10576
= 2497 142
imp 10578 89
all 10579
imp 10580 89
= 10311 1821
imp 10582 89
all 10583
imp 10584 89
imp 136 10585
imp 10581 10586
= 3710 321
imp 10588 89
all 10589
imp 10590 89
= 9432 1788
imp 10592 89
all 10593
imp 10594 89
imp 123 10595
imp 10591 10596
all 10597
= 7335 127
imp 10599 89
all 10600
imp 10601 89
* 2535 17
+ 10603 1
= 10604 163
imp 10605 89
all 10606
imp 10607 89
imp 123 10608
imp 10602 10609
all 10610
all 10611
spec 172 258 2410
spec 10612 17 10613
spec 10598 5 10614
spec 10587 1 10615
mp 1598 10616 2410
mp 123 10617 2410
mp 9970 10577 10618
intro 10619
intro 10620
intro 10621
gen 10622
gen 10623
gen 10624
gen 10625
mp 1611 10301 10626
intro 10627
= 17 51
imp 10629 89
imp 1912 1580
imp 10630 10631
imp 1765 10632
spec 1584 5 2410
spec 10633 1 10634
mp 555 10635 2410
mp 1589 5276 2410
mp 5273 10637 5284
intro 10638
mp 1579 10636 10639
spec 9610 1 9611
mp 201 10641 2410
mp 202 10640 10642
intro 10643
intro 10644
intro 10645
gen 10646
gen 10647
mp 1594 10628 10648
intro 10649
mp 1579 5272 2410
mp 119 2410 10651
intro 10652
intro 10653
intro 10654
intro 10655
gen 10656
gen 10657
mp 1585 10650 10658
intro 10659
= 1535 183
imp 10661 89
all 10662
imp 10663 89
+ 433 1
= 10665 1529
imp 10666 89
all 10667
imp 10668 89
imp 10669 89
imp 10664 10670
imp 10671 89
imp 10672 89
all 10673
imp 10674 89
imp 1576 10675
all 10676
= 1535 0
imp 10678 89
all 10679
imp 10680 89
= 246 1529
imp 10682 89
all 10683
imp 10684 89
imp 10685 89
imp 10681 10686
imp 10687 89
imp 10688 89
all 10689
imp 10690 89
ind 1576
spec 10689 0 2410
mp 1522 10693 2410
intro 10694
mp 10691 10692 10695
= 1535 319
imp 10697 89
all 10698
imp 10699 89
+ 454 1
= 10701 1529
imp 10702 89
all 10703
imp 10704 89
imp 10705 89
imp 10700 10706
imp 10707 89
imp 10708 89
all 10709
imp 10710 89
imp 1671 10711
spec 1572 5 2410
spec 10712 1 10713
mp 1554 10714 2410
mp 1570 2410 10715
intro 10716
gen 10717
mp 1575 2410 10718
intro 10719
dne 10720
intro 10721
gen 10722
mp 10677 10696 10723
mp 1577 10660 10724
intro 10725
= 9900 183
imp 10727 89
all 10728
imp 10729 89
s 6
* 10731 10731
= 10665 10732
imp 10733 89
all 10734
imp 10735 89
imp 10736 89
imp 10730 10737
imp 10738 89
spec 1568 208 2410
* 433 433
= 7 10741
imp 10742 89
all 10743
imp 10744 89
imp 10745 89
imp 9913 10746
imp 10747 89
= 8 9372
imp 10749 89
all 10750
imp 10751 89
= 1529 1
imp 10752 10753
imp 9913 10754
spec 229 9916 2410
spec 10755 6 10756
= 1560 5
imp 10758 89
all 10759
imp 10760 89
imp 10761 89
= 8 258
imp 10763 89
all 10764
imp 10765 89
imp 10762 10766
spec 1525 6 2410
spec 10767 9916 10768
mp 10670 10769 2410
mp 10730 10757 10770
mp 1551 2410 2410
intro 10772
intro 10773
mp 1553 2410 10774
intro 10775
dne 10776
mp 1551 10771 10777
spec 1542 208 2410
subst 10748 9916 6 10778 10779
mp 10739 10740 10780
intro 10781
mp 1570 2410 10782
intro 10783
spec 1568 1 2410
imp 136 9388
imp 1660 10786
= 9630 17
imp 10788 89
all 10789
imp 10790 89
imp 123 9674
imp 10791 10792
all 10793
spec 140 9404 2410
spec 10794 5 10795
spec 10787 6 10796
mp 1547 10797 10184
mp 4662 10798 4679
mp 10664 2410 10799
mp 10669 10800 2410
intro 10801
mp 10672 10785 10802
intro 10803
mp 1570 2410 10804
intro 10805
mp 10670 10784 10806
intro 10807
dne 10808
intro 10809
gen 10810
gen 10811
mp 1573 10726 10812
intro 10813
spec 107 9404 2410
mp 1539 2410 10815
spec 1533 1 2410
mp 1533 10816 10817
intro 10818
gen 10819
mp 1543 10814 10820
intro 10821
s 9404
+ 10823 2600
= 10824 9916
spec 1531 2600 2410
+ 1527 2607
= 10827 1
+ 1 9404
+ 1 10829
+ 51 10830
= 1 1529
* 246 246
* 2673 2673
= 10834 1
+ 246 10829
spec 2675 10829 2887
* 1 246
+ 2890 10838
* 5 2673
+ 2893 10840
= 10841 1
+ 246 10838
+ 2673 10840
= 10844 2674
= 10840 1
+ 52 9404
* 5 51
+ 10848 646
+ 1 646
= 10849 10850
spec 53 1 2410
refl 10847
law 10853
subst 10851 52 1 10852 10854
* 5 246
+ 10848 59
= 10856 10857
spec 74 1 2410
spec 73 51 10859
spec 10858 1 10860
subst 10846 10847 10829 10855 10861
refl 10843
law 10863
subst 10845 10838 10829 10862 10864
+ 1 10840
= 10841 10866
refl 10839
law 10868
subst 10867 2890 246 2936 10869
subst 10842 10843 10836 10865 10870
spec 2815 1 2816
spec 2814 246 10872
subst 10835 10839 10836 10871 10873
subst 10835 10836 10831 10837 10874
* 246 208
* 2673 6
= 10877 2812
refl 10876
law 10879
subst 10878 208 246 2983 10880
= 1529 2987
refl 9916
law 10883
subst 10882 208 246 2983 10884
subst 10753 10876 10833 10881 10885
subst 10753 10833 10831 10875 10886
subst 10832 9916 10831 10887 10884
+ 51 9404
+ 10889 2600
+ 51 646
+ 10891 2607
= 10892 1
+ 9404 2600
+ 51 10894
+ 646 2607
+ 51 10896
= 10897 246
= 10896 1
+ 9404 1
+ 1 10900
+ 646 5
+ 5 10902
= 10903 8
= 1535 10850
spec 15 9404 2410
spec 10905 1 10906
refl 10901
law 10908
subst 10904 10900 10829 10907 10909
+ 646 8
+ 5 1535
= 10911 10912
+ 1655 8
+ 5 1656
= 10914 10915
all 10916
spec 34 9404 2410
spec 10917 1 10918
spec 10913 1 10919
subst 10899 10901 10830 10910 10920
refl 10895
law 10922
subst 10898 10894 10830 10921 10923
+ 10891 1
+ 51 1535
= 10925 10926
spec 2676 9404 2677
spec 10927 2600 10928
subst 10893 10895 10831 10924 10929
+ 1 2607
= 10827 10931
= 1527 1
+ 9404 51
spec 10905 51 10906
+ 646 51
= 1 10936
= 10936 1
+ 9404 0
s 10939
+ 646 0
s 10941
= 10942 208
add0 9404
law 10944
refl 10940
law 10946
subst 10943 10939 9404 10945 10947
addS 9404 0
law 10949
subst 10938 10940 10823 10948 10950
refl 10934
law 10952
subst 10937 10934 10823 10951 10953
subst 10933 10934 10889 10935 10954
refl 10824
law 10956
subst 10932 10823 10889 10955 10957
subst 10828 10890 10831 10930 10958
subst 10828 10831 9916 10888 10959
mp 10825 10826 10960
intro 10961
gen 10962
mp 1534 10822 10963
intro 10964
imp 219 89
spec 317 1 2410
spec 316 5 10967
mp 10966 10968 2410
mp 201 2410 10969
intro 10970
dne 10971
intro 10972
gen 10973
gen 10974
mp 1526 10965 10975
intro 10976
+ 1509 0
= 10978 0
spec 1512 0 2410
= 10978 1
= 10978 2967
mul0 0
law 10983
refl 10978
law 10985
subst 10982 1509 0 10984 10986
subst 10981 3644 0 3646 10987
mp 10979 10980 10988
intro 10989
mp 1514 2410 10990
= 2762 1515
spec 1517 0 2410
= 2762 1
= 1 1515
refl 1515
law 10996
subst 10995 1515 51 2923 10997
subst 10994 51 1515 10998 2766
mp 10992 10993 10999
intro 11000
mp 1519 10991 11001
intro 11002
mp 1522 10977 11003
intro 11004
spec 5274 1 5275
mp 1497 11006 9514
mp 3050 11007 9614
intro 11008
spec 1492 1 2410
mp 1491 11010 2410
mp 1061 11009 11011
intro 11012
intro 11013
gen 11014
mp 1508 11005 11015
intro 11016
spec 1486 1 2410
spec 1485 51 11018
mp 1491 11019 2410
mp 97 11020 5797
intro 11021
gen 11022
mp 1493 11017 11023
intro 11024
imp 207 136
imp 1765 11026
spec 558 5 2410
spec 11027 1 11028
mp 555 11029 2410
mp 207 11030 2410
mp 123 4479 11031
mp 1638 10028 2410
mp 219 11032 11033
mp 119 2410 11034
intro 11035
subst 119 0 5 6097 2410
intro 11037
= 48 17
imp 11039 89
all 11040
imp 11041 89
spec 1482 5 2410
subst 718 1 0 2410 2410
mp 11042 11043 11044
mp 1252 11038 11045
subst 1499 1 5 11046 3925
mp 119 2410 11047
intro 11048
mp 207 11036 11049
intro 11050
dne 11051
mp 119 2410 11052
intro 11053
subst 1911 0 1 4862 2410
intro 11055
mp 206 11056 10082
mp 119 2410 11057
intro 11058
mp 1638 11054 11059
intro 11060
dne 11061
intro 11062
intro 11063
gen 11064
gen 11065
mp 1487 11025 11066
intro 11067
= 1 2228
refl 48
law 11070
subst 11069 48 5 2410 11071
subst 1911 48 0 4398 11072
mp 1252 2410 11073
intro 11074
gen 11075
mp 1480 2410 11076
intro 11077
dne 11078
intro 11079
gen 11080
mp 1483 11068 11081
intro 11082
imp 1288 89
all 11084
imp 11085 89
imp 6884 89
all 11087
imp 11088 89
spec 11087 1 2410
imp 1262 6884
imp 1909 6911
all 11092
imp 7006 6938
all 11094
all 11095
spec 1292 127 2410
spec 11096 17 11097
spec 11093 5 11098
spec 11091 1 11099
mp 1250 11100 2410
mp 1288 11090 11101
intro 11102
mp 11089 2410 11103
intro 11104
gen 11105
mp 1451 2410 11106
intro 11107
dne 11108
mp 11086 2410 11109
intro 11110
gen 11111
mp 1454 7465 11112
intro 11113
dne 11114
mp 1475 2410 11115
intro 11116
= 5 5
imp 206 11118
+ 59 17
= 11120 17
imp 11121 89
all 11122
imp 11123 89
imp 11124 89
imp 201 11125
imp 11126 89
imp 250 11127
imp 11128 89
imp 11119 11129
imp 11130 89
spec 1473 5 2410
intro 2594
mp 11119 2410 11133
mp 11128 11134 7525
intro 11135
mp 11131 11132 11136
intro 11137
mp 1475 2410 11138
intro 11139
mp 207 11117 11140
intro 11141
dne 11142
gen 11143
gen 11144
mp 1477 11083 11145
intro 11146
spec 251 1 2410
mp 250 11148 2410
imp 6813 89
all 11150
imp 11151 89
imp 6826 89
all 11153
imp 11154 89
subst 1459 5 208 2410 2594
= 7 183
imp 11157 89
all 11158
imp 11159 89
+ 7263 5
= 11161 142
imp 11162 89
all 11163
imp 11164 89
imp 11165 89
imp 11160 11166
imp 11167 89
imp 11168 89
all 11169
spec 275 1 2410
spec 274 17 11171
+ 7274 1
= 11173 321
imp 11174 89
imp 6520 11175
imp 11176 89
imp 11177 89
all 11178
imp 11179 89
imp 11180 89
all 11181
imp 11182 89
= 7 322
imp 11184 89
all 11185
imp 11186 89
+ 327 1
= 11188 423
imp 11189 89
imp 11187 11190
imp 11191 89
imp 11192 89
all 11193
imp 11194 89
imp 11195 89
all 11196
imp 11197 89
spec 11196 1 2410
imp 345 11163
imp 11200 89
spec 11178 5 2410
mp 345 2410 2410
mp 11162 11203 2410
intro 11204
mp 11201 11202 11205
intro 11206
mp 11180 11199 11207
intro 11208
mp 11198 2410 11209
intro 11210
gen 11211
mp 11164 2410 11212
intro 11213
dne 11214
intro 11215
mp 11165 2410 2410
intro 11217
intro 11218
mp 11167 2410 11219
intro 11220
dne 11221
mp 11165 11216 11222
intro 11223
mp 11160 2410 2410
intro 11225
intro 11226
mp 11167 2410 11227
intro 11228
dne 11229
mp 11160 11224 11230
intro 11231
mp 11168 11232 2410
mp 11183 2410 11233
intro 11234
gen 11235
mp 11170 11172 11236
intro 11237
dne 11238
subst 11155 208 5 11156 11239
mp 11152 2410 11240
intro 11241
gen 11242
mp 211 11149 11243
intro 11244
dne 11245
intro 11246
gen 11247
gen 11248
mp 1458 11147 11249
intro 11250
= 127 208
imp 11252 89
all 11253
spec 251 17 2410
mp 780 11255 2410
= 1319 321
imp 11257 89
imp 1318 11258
imp 11259 89
imp 11260 89
all 11261
imp 11262 89
imp 1314 11263
imp 11264 89
imp 1310 11265
imp 11266 89
= 1339 142
imp 1341 11268
= 1354 321
imp 11270 89
all 11271
imp 11272 89
imp 11273 89
imp 1352 11274
imp 11275 89
imp 1347 11276
imp 11277 89
imp 11269 11278
imp 11279 89
imp 11280 89
imp 1336 11281
imp 11282 89
imp 11283 89
imp 11267 11284
imp 11285 89
imp 11286 89
imp 3080 11287
imp 11288 89
= 127 5363
imp 11290 89
imp 2136 11291
imp 11292 89
imp 11293 89
all 11294
= 184 322
imp 11296 89
all 11297
imp 11298 89
imp 11299 1397
all 11300
all 11301
* 1559 5
s 11303
= 2497 11304
imp 11305 89
all 11306
imp 11307 89
* 1 11304
+ 11309 321
= 17 11310
imp 11311 89
all 11312
imp 11313 89
imp 11314 89
imp 11308 11315
imp 11316 89
imp 11317 89
imp 11302 11318
imp 11319 89
imp 11320 89
imp 422 11321
imp 11322 89
imp 11323 89
all 11324
imp 11325 89
imp 11326 89
all 11327
imp 11328 89
spec 5440 1 5441
spec 5439 17 11330
imp 798 1397
all 11332
all 11333
s 7274
= 3710 11335
imp 11336 89
all 11337
imp 11338 89
* 1 11335
+ 11340 423
= 17 11341
imp 11342 89
all 11343
imp 11344 89
imp 11345 89
imp 11339 11346
imp 11347 89
imp 11348 89
imp 11334 11349
imp 11350 89
imp 11351 89
imp 422 11352
imp 11353 89
imp 11354 89
all 11355
imp 11356 89
imp 11357 89
all 11358
imp 11359 89
subst 11360 127 208 2410 2410
mp 11329 11331 11361
= 1304 423
imp 11363 89
all 11364
imp 11365 89
imp 1309 1251
* 406 127
+ 11368 1
= 11369 423
imp 11370 89
imp 1318 11371
imp 11372 89
imp 11373 89
all 11374
imp 11375 89
imp 1314 11376
imp 11377 89
imp 11367 11378
imp 11379 89
= 127 1332
imp 11381 89
all 11382
imp 11383 89
= 1339 321
imp 1341 11385
= 1354 423
imp 11387 89
all 11388
imp 11389 89
imp 11390 89
imp 1352 11391
imp 11392 89
imp 1347 11393
imp 11394 89
imp 11386 11395
imp 11396 89
imp 11397 89
imp 11384 11398
imp 11399 89
imp 11400 89
imp 11380 11401
imp 11402 89
imp 11403 89
imp 11366 11404
imp 11405 89
= 246 0
imp 11407 89
all 11408
imp 11409 89
spec 196 0 2410
= 246 51
imp 11412 89
all 11413
imp 11414 89
imp 250 250
imp 11415 11416
spec 7188 51 7189
spec 11417 0 11418
spec 107 51 2410
mp 11415 11419 11420
imp 5321 583
imp 11422 89
imp 11423 89
imp 422 11424
imp 11425 89
imp 11426 89
all 11427
imp 11428 89
imp 11429 89
all 11430
imp 11431 89
= 2 17
imp 11433 89
all 11434
imp 11435 89
imp 5362 250
imp 11432 11437
imp 3905 11438
imp 1314 11439
= 320 409
imp 11441 89
all 11442
imp 11443 89
+ 414 142
= 17 11445
imp 11446 89
all 11447
imp 11448 89
imp 11449 89
imp 11444 11450
imp 11451 89
imp 11452 89
imp 5321 11453
imp 11454 89
imp 11455 89
imp 422 11456
imp 11457 89
imp 11458 89
all 11459
imp 11460 89
imp 11461 89
all 11462
imp 11463 89
imp 5431 123
imp 11464 11465
imp 3856 11466
imp 1314 11467
all 11468
imp 5362 123
imp 11464 11470
imp 3905 11471
imp 1314 11472
all 11473
all 11474
imp 5407 1194
imp 11476 89
imp 11477 89
imp 422 11478
imp 11479 89
imp 11480 89
all 11481
imp 11482 89
imp 11483 89
all 11484
imp 11485 89
imp 11486 11470
imp 147 11487
imp 1314 11488
all 11489
all 11490
all 11491
spec 1244 406 2410
spec 11492 0 11493
spec 11475 5 11494
spec 11469 51 11495
spec 11440 1 11496
mp 1314 11497 5511
spec 112 5 2410
mp 11436 11498 11499
spec 594 406 2410
mp 11432 11500 11501
mp 2136 11502 2410
subst 250 1 0 3199 11503
mp 11410 11421 11504
mp 11410 11411 11505
intro 11506
mp 3057 3063 11507
mp 250 11148 11508
= 1304 429
imp 11510 89
all 11511
imp 11512 89
imp 1309 1948
* 406 142
+ 11515 1
= 11516 429
imp 11517 89
imp 1318 11518
imp 11519 89
imp 11520 89
all 11521
imp 11522 89
imp 1314 11523
imp 11524 89
imp 11514 11525
imp 11526 89
= 142 1332
imp 11528 89
all 11529
imp 11530 89
= 1339 423
imp 1341 11532
= 1354 429
imp 11534 89
all 11535
imp 11536 89
imp 11537 89
imp 1352 11538
imp 11539 89
imp 1347 11540
imp 11541 89
imp 11533 11542
imp 11543 89
imp 11544 89
imp 11531 11545
imp 11546 89
imp 11547 89
imp 11527 11548
imp 11549 89
imp 11550 89
imp 11513 11551
imp 11552 89
= 142 1302
= 1294 11515
+ 423 51
* 1296 142
= 11556 11557
+ 429 51
* 1296 321
= 11559 11560
* 406 321
= 2584 11562
= 321 1302
= 1304 486
imp 11565 89
all 11566
imp 11567 89
imp 1309 2245
+ 11562 1
= 11570 486
imp 11571 89
imp 1318 11572
imp 11573 89
imp 11574 89
all 11575
imp 11576 89
imp 1314 11577
imp 11578 89
imp 11569 11579
imp 11580 89
= 321 1332
imp 11582 89
all 11583
imp 11584 89
= 1339 429
imp 1341 11586
= 1354 486
imp 11588 89
all 11589
imp 11590 89
imp 11591 89
imp 1352 11592
imp 11593 89
imp 1347 11594
imp 11595 89
imp 11587 11596
imp 11597 89
imp 11598 89
imp 11585 11599
imp 11600 89
imp 11601 89
imp 11581 11602
imp 11603 89
imp 11604 89
imp 11568 11605
imp 11606 89
imp 11564 11607
imp 11563 11608
imp 11561 11609
+ 486 51
* 1296 423
= 11611 11612
* 406 423
= 1299 11614
= 423 1302
= 1304 932
imp 11617 89
all 11618
imp 11619 89
= 1319 932
imp 11621 89
imp 1318 11622
imp 11623 89
imp 11624 89
all 11625
imp 11626 89
imp 1314 11627
imp 11628 89
imp 1310 11629
imp 11630 89
= 1339 486
imp 1341 11632
= 1354 932
imp 11634 89
all 11635
imp 11636 89
imp 11637 89
imp 1352 11638
imp 11639 89
imp 1347 11640
imp 11641 89
imp 11633 11642
imp 11643 89
imp 11644 89
imp 1336 11645
imp 11646 89
imp 11647 89
imp 11631 11648
imp 11649 89
imp 11650 89
imp 11620 11651
imp 11652 89
imp 11616 11653
imp 11615 11654
imp 11613 11655
all 11656
+ 932 51
= 11658 1297
= 1304 3783
imp 11660 89
all 11661
imp 11662 89
= 1319 3783
imp 11664 89
imp 1318 11665
imp 11666 89
imp 11667 89
all 11668
imp 11669 89
imp 1314 11670
imp 11671 89
imp 1310 11672
imp 11673 89
= 1339 932
imp 1341 11675
= 1354 3783
imp 11677 89
all 11678
imp 11679 89
imp 11680 89
imp 1352 11681
imp 11682 89
imp 1347 11683
imp 11684 89
imp 11676 11685
imp 11686 89
imp 11687 89
imp 1336 11688
imp 11689 89
imp 11690 89
imp 11674 11691
imp 11692 89
imp 11693 89
imp 11663 11694
imp 11695 89
imp 1303 11696
imp 1301 11697
imp 11659 11698
all 11699
all 11700
spec 1380 423 2410
spec 11701 142 11702
spec 11657 127 11703
spec 11610 1 11704
mp 11558 11705 2410
mp 11555 11706 2410
* 17 406
= 11708 1
* 208 406
* 6 406
= 11711 1
* 406 6
= 1 11713
= 11713 1
* 2692 208
* 2692 6
= 11717 2786
refl 11716
law 11719
subst 11718 208 246 2983 11720
= 11713 2987
refl 1302
law 11723
subst 11722 406 2692 2775 11724
subst 11715 11716 2891 11721 11725
subst 11715 2891 2696 2948 11726
subst 11714 1302 2696 11727 11724
* 246 2692
* 2673 2692
= 11730 1
+ 2692 2600
spec 2837 2600 2838
* 1 2692
+ 9178 11734
* 5 2692
+ 9178 11736
= 11737 1
+ 2692 11734
+ 2692 11736
= 11740 2836
= 11736 1
+ 52 52
+ 10848 10848
= 11744 1
+ 1 52
+ 5 10848
= 11747 8
refl 11746
law 11749
subst 11748 52 1 10852 11750
+ 1 10848
= 11744 11752
refl 11743
law 11754
subst 11753 52 1 10852 11755
subst 11745 11746 2600 11751 11756
spec 10858 51 10860
subst 11742 11743 2600 11757 11758
refl 11739
law 11760
subst 11741 11734 2600 11759 11761
+ 1 11736
= 11737 11763
refl 11735
law 11765
subst 11764 9178 2692 9198 11766
subst 11738 11739 11732 11762 11767
spec 2814 2692 10872
subst 11731 11735 11732 11768 11769
subst 11731 11732 2696 11733 11770
* 246 406
* 2673 406
= 11773 2812
refl 11772
law 11775
subst 11774 406 2692 2775 11776
= 11711 5363
refl 11710
law 11779
subst 11778 208 246 2983 11780
subst 11712 11772 11729 11777 11781
subst 11712 11729 2696 11771 11782
subst 11712 2696 1302 11728 11783
= 11708 5363
refl 1382
law 11786
subst 11785 5 208 2410 11787
subst 11709 11710 1302 11784 11788
subst 3726 1382 1302 11789 2410
mp 11554 11707 11790
mp 11553 2410 11791
intro 11792
gen 11793
mp 211 11509 11794
intro 11795
dne 11796
intro 11797
mp 11290 2410 2410
intro 11799
intro 11800
mp 11292 2410 11801
intro 11802
dne 11803
mp 11290 11798 11804
intro 11805
mp 2136 2410 2410
intro 11807
intro 11808
mp 11292 2410 11809
intro 11810
dne 11811
mp 2136 11806 11812
intro 11813
mp 11293 11814 2410
mp 11406 2410 11815
intro 11816
gen 11817
mp 11295 11362 11818
intro 11819
dne 11820
mp 11289 2410 11821
intro 11822
gen 11823
mp 11254 11256 11824
intro 11825
dne 11826
intro 11827
intro 11828
intro 11829
intro 11830
gen 11831
gen 11832
gen 11833
gen 11834
mp 1449 11251 11835
intro 11836
+ 1354 51
= 1294 11838
* 1340 5
+ 11840 1339
+ 11841 1
= 143 11842
= 142 11841
imp 11843 11844
= 3081 8
imp 11846 7092
all 11847
spec 40 127 2410
spec 11848 1354 11849
spec 11845 51 11850
* 1296 127
= 11852 1
* 1296 1302
* 1296 11713
= 11855 1
+ 1 2601
+ 1 11857
+ 1 11858
+ 1 11859
+ 1 11860
+ 51 11861
+ 51 11862
+ 51 11863
+ 51 11864
+ 51 11865
+ 51 11866
+ 51 11867
+ 51 11868
+ 11841 51
= 1 11870
= 11870 1
+ 11868 51
+ 5 2608
+ 5 11874
+ 5 11875
+ 5 11876
+ 5 11877
+ 51 11878
+ 51 11879
+ 51 11880
+ 51 11881
+ 51 11882
+ 51 11883
+ 51 11884
+ 11885 51
= 11886 1
+ 11867 51
+ 51 11888
+ 11884 51
+ 51 11890
= 11891 246
= 11890 1
+ 11866 51
+ 51 11894
+ 11883 51
+ 51 11896
= 11897 246
= 11896 1
+ 11865 51
+ 51 11900
+ 11882 51
+ 51 11902
= 11903 246
= 11902 1
+ 11864 51
+ 51 11906
+ 11881 51
+ 51 11908
= 11909 246
= 11908 1
+ 11863 51
+ 51 11912
+ 11880 51
+ 51 11914
= 11915 246
= 11914 1
+ 11862 51
+ 51 11918
+ 11879 51
+ 51 11920
= 11921 246
= 11920 1
+ 11861 51
+ 51 11924
+ 11878 51
+ 51 11926
= 11927 246
= 11926 1
+ 51 11860
+ 1 11930
spec 2629 11860 2631
+ 11860 51
+ 1 11933
+ 11877 51
+ 5 11935
= 11936 8
= 11935 1
+ 51 11859
+ 1 11939
spec 2629 11859 2631
+ 11859 51
+ 1 11942
+ 11876 51
+ 5 11944
= 11945 8
= 11944 1
+ 51 11858
+ 1 11948
spec 2629 11858 2631
+ 11858 51
+ 1 11951
+ 11875 51
+ 5 11953
= 11954 8
= 11953 1
+ 51 11857
+ 1 11957
spec 2629 11857 2631
+ 11857 51
+ 1 11960
+ 11874 51
+ 5 11962
= 11963 8
= 11962 1
+ 1 2602
spec 2629 2601 2631
+ 1 2619
+ 5 2621
= 11969 8
refl 11968
law 11971
subst 11970 2619 2602 2666 11972
+ 11874 1
+ 5 2660
= 11974 11975
spec 22 2601 2652
spec 11976 51 11977
subst 11965 11968 11966 11973 11978
subst 11965 11966 11957 11967 11979
refl 11961
law 11981
subst 11964 11960 11957 11980 11982
+ 11875 1
+ 5 11974
= 11984 11985
spec 22 11857 2652
spec 11986 51 11987
subst 11956 11961 11958 11983 11988
subst 11956 11958 11948 11959 11989
refl 11952
law 11991
subst 11955 11951 11948 11990 11992
+ 11876 1
+ 5 11984
= 11994 11995
spec 22 11858 2652
spec 11996 51 11997
subst 11947 11952 11949 11993 11998
subst 11947 11949 11939 11950 11999
refl 11943
law 12001
subst 11946 11942 11939 12000 12002
+ 11877 1
+ 5 11994
= 12004 12005
spec 22 11859 2652
spec 12006 51 12007
subst 11938 11943 11940 12003 12008
subst 11938 11940 11930 11941 12009
refl 11934
law 12011
subst 11937 11933 11930 12010 12012
+ 11878 1
+ 5 12004
= 12014 12015
spec 22 11860 2652
spec 12016 51 12017
subst 11929 11934 11931 12013 12018
subst 11929 11931 11862 11932 12019
refl 11925
law 12021
subst 11928 11924 11862 12020 12022
+ 11879 1
+ 51 12014
= 12024 12025
spec 2676 11861 2677
spec 12026 51 12027
subst 11923 11925 11863 12023 12028
refl 11919
law 12030
subst 11922 11918 11863 12029 12031
+ 11880 1
+ 51 12024
= 12033 12034
spec 2676 11862 2677
spec 12035 51 12036
subst 11917 11919 11864 12032 12037
refl 11913
law 12039
subst 11916 11912 11864 12038 12040
+ 11881 1
+ 51 12033
= 12042 12043
spec 2676 11863 2677
spec 12044 51 12045
subst 11911 11913 11865 12041 12046
refl 11907
law 12048
subst 11910 11906 11865 12047 12049
+ 11882 1
+ 51 12042
= 12051 12052
spec 2676 11864 2677
spec 12053 51 12054
subst 11905 11907 11866 12050 12055
refl 11901
law 12057
subst 11904 11900 11866 12056 12058
+ 11883 1
+ 51 12051
= 12060 12061
spec 2676 11865 2677
spec 12062 51 12063
subst 11899 11901 11867 12059 12064
refl 11895
law 12066
subst 11898 11894 11867 12065 12067
+ 11884 1
+ 51 12060
= 12069 12070
spec 2676 11866 2677
spec 12071 51 12072
subst 11893 11895 11868 12068 12073
refl 11889
law 12075
subst 11892 11888 11868 12074 12076
+ 11885 1
+ 51 12069
= 12078 12079
spec 2676 11867 2677
spec 12080 51 12081
subst 11887 11889 11869 12077 12082
= 11870 1414
= 11841 1
+ 51 9171
+ 51 12086
+ 51 12087
+ 11861 12088
+ 11878 12088
= 12090 1
+ 51 11930
+ 51 12092
+ 51 12093
+ 51 12094
+ 51 12095
+ 51 12096
+ 1 12097
+ 51 11877
+ 51 12099
+ 51 12100
+ 51 12101
+ 51 12102
+ 51 12103
+ 51 12104
+ 5 12105
= 12106 1
+ 1 12096
+ 51 12108
+ 5 12104
+ 51 12110
= 12111 246
= 12110 1
+ 1 12095
+ 51 12114
+ 5 12103
+ 51 12116
= 12117 246
= 12116 1
+ 1 12094
+ 51 12120
+ 5 12102
+ 51 12122
= 12123 246
= 12122 1
+ 1 12093
+ 51 12126
+ 5 12101
+ 51 12128
= 12129 246
= 12128 1
+ 1 12092
+ 51 12132
+ 5 12100
+ 51 12134
= 12135 246
= 12134 1
+ 51 11931
+ 5 12099
+ 51 12139
= 12140 246
refl 12138
law 12142
subst 12141 11931 11862 11932 12143
spec 2629 11930 2631
subst 12137 12138 11863 12144 12145
refl 12133
law 12147
subst 12136 12132 11863 12146 12148
spec 2629 12092 2631
subst 12131 12133 11864 12149 12150
refl 12127
law 12152
subst 12130 12126 11864 12151 12153
spec 2629 12093 2631
subst 12125 12127 11865 12154 12155
refl 12121
law 12157
subst 12124 12120 11865 12156 12158
spec 2629 12094 2631
subst 12119 12121 11866 12159 12160
refl 12115
law 12162
subst 12118 12114 11866 12161 12163
spec 2629 12095 2631
subst 12113 12115 11867 12164 12165
refl 12109
law 12167
subst 12112 12108 11867 12166 12168
spec 2629 12096 2631
subst 12107 12109 11868 12169 12170
+ 11860 12088
+ 1 12172
+ 11877 12088
+ 5 12174
= 12175 8
= 12174 1
+ 51 11939
+ 51 12178
+ 51 12179
+ 51 12180
+ 51 12181
+ 51 12182
+ 1 12183
+ 51 11876
+ 51 12185
+ 51 12186
+ 51 12187
+ 51 12188
+ 51 12189
+ 51 12190
+ 5 12191
= 12192 1
+ 1 12182
+ 51 12194
+ 5 12190
+ 51 12196
= 12197 246
= 12196 1
+ 1 12181
+ 51 12200
+ 5 12189
+ 51 12202
= 12203 246
= 12202 1
+ 1 12180
+ 51 12206
+ 5 12188
+ 51 12208
= 12209 246
= 12208 1
+ 1 12179
+ 51 12212
+ 5 12187
+ 51 12214
= 12215 246
= 12214 1
+ 1 12178
+ 51 12218
+ 5 12186
+ 51 12220
= 12221 246
= 12220 1
+ 51 11940
+ 5 12185
+ 51 12225
= 12226 246
refl 12224
law 12228
subst 12227 11940 11930 11941 12229
spec 2629 11939 2631
subst 12223 12224 12092 12230 12231
refl 12219
law 12233
subst 12222 12218 12092 12232 12234
spec 2629 12178 2631
subst 12217 12219 12093 12235 12236
refl 12213
law 12238
subst 12216 12212 12093 12237 12239
spec 2629 12179 2631
subst 12211 12213 12094 12240 12241
refl 12207
law 12243
subst 12210 12206 12094 12242 12244
spec 2629 12180 2631
subst 12205 12207 12095 12245 12246
refl 12201
law 12248
subst 12204 12200 12095 12247 12249
spec 2629 12181 2631
subst 12199 12201 12096 12250 12251
refl 12195
law 12253
subst 12198 12194 12096 12252 12254
spec 2629 12182 2631
subst 12193 12195 12097 12255 12256
+ 11859 12088
+ 1 12258
+ 11876 12088
+ 5 12260
= 12261 8
= 12260 1
+ 51 11948
+ 51 12264
+ 51 12265
+ 51 12266
+ 51 12267
+ 51 12268
+ 1 12269
+ 51 11875
+ 51 12271
+ 51 12272
+ 51 12273
+ 51 12274
+ 51 12275
+ 51 12276
+ 5 12277
= 12278 1
+ 1 12268
+ 51 12280
+ 5 12276
+ 51 12282
= 12283 246
= 12282 1
+ 1 12267
+ 51 12286
+ 5 12275
+ 51 12288
= 12289 246
= 12288 1
+ 1 12266
+ 51 12292
+ 5 12274
+ 51 12294
= 12295 246
= 12294 1
+ 1 12265
+ 51 12298
+ 5 12273
+ 51 12300
= 12301 246
= 12300 1
+ 1 12264
+ 51 12304
+ 5 12272
+ 51 12306
= 12307 246
= 12306 1
+ 51 11949
+ 5 12271
+ 51 12311
= 12312 246
refl 12310
law 12314
subst 12313 11949 11939 11950 12315
spec 2629 11948 2631
subst 12309 12310 12178 12316 12317
refl 12305
law 12319
subst 12308 12304 12178 12318 12320
spec 2629 12264 2631
subst 12303 12305 12179 12321 12322
refl 12299
law 12324
subst 12302 12298 12179 12323 12325
spec 2629 12265 2631
subst 12297 12299 12180 12326 12327
refl 12293
law 12329
subst 12296 12292 12180 12328 12330
spec 2629 12266 2631
subst 12291 12293 12181 12331 12332
refl 12287
law 12334
subst 12290 12286 12181 12333 12335
spec 2629 12267 2631
subst 12285 12287 12182 12336 12337
refl 12281
law 12339
subst 12284 12280 12182 12338 12340
spec 2629 12268 2631
subst 12279 12281 12183 12341 12342
+ 11858 12088
+ 1 12344
+ 11875 12088
+ 5 12346
= 12347 8
= 12346 1
+ 51 11957
+ 51 12350
+ 51 12351
+ 51 12352
+ 51 12353
+ 51 12354
+ 1 12355
+ 51 11874
+ 51 12357
+ 51 12358
+ 51 12359
+ 51 12360
+ 51 12361
+ 51 12362
+ 5 12363
= 12364 1
+ 1 12354
+ 51 12366
+ 5 12362
+ 51 12368
= 12369 246
= 12368 1
+ 1 12353
+ 51 12372
+ 5 12361
+ 51 12374
= 12375 246
= 12374 1
+ 1 12352
+ 51 12378
+ 5 12360
+ 51 12380
= 12381 246
= 12380 1
+ 1 12351
+ 51 12384
+ 5 12359
+ 51 12386
= 12387 246
= 12386 1
+ 1 12350
+ 51 12390
+ 5 12358
+ 51 12392
= 12393 246
= 12392 1
+ 51 11958
+ 5 12357
+ 51 12397
= 12398 246
refl 12396
law 12400
subst 12399 11958 11948 11959 12401
spec 2629 11957 2631
subst 12395 12396 12264 12402 12403
refl 12391
law 12405
subst 12394 12390 12264 12404 12406
spec 2629 12350 2631
subst 12389 12391 12265 12407 12408
refl 12385
law 12410
subst 12388 12384 12265 12409 12411
spec 2629 12351 2631
subst 12383 12385 12266 12412 12413
refl 12379
law 12415
subst 12382 12378 12266 12414 12416
spec 2629 12352 2631
subst 12377 12379 12267 12417 12418
refl 12373
law 12420
subst 12376 12372 12267 12419 12421
spec 2629 12353 2631
subst 12371 12373 12268 12422 12423
refl 12367
law 12425
subst 12370 12366 12268 12424 12426
spec 2629 12354 2631
subst 12365 12367 12269 12427 12428
+ 11857 12088
+ 1 12430
+ 11874 12088
+ 5 12432
= 12433 8
= 12432 1
+ 51 2604
+ 51 12436
+ 51 12437
+ 51 12438
+ 1 12439
+ 51 2610
+ 51 12441
+ 51 12442
+ 51 12443
+ 51 12444
+ 5 12445
= 12446 1
+ 1 12438
+ 51 12448
+ 5 12444
+ 51 12450
= 12451 246
= 12450 1
+ 1 12437
+ 51 12454
+ 5 12443
+ 51 12456
= 12457 246
= 12456 1
+ 1 12436
+ 51 12460
+ 5 12442
+ 51 12462
= 12463 246
= 12462 1
+ 1 2604
+ 51 12466
+ 5 12441
+ 51 12468
= 12469 246
= 12468 1
+ 1 2603
+ 51 12472
+ 5 2610
+ 51 12474
= 12475 246
= 12474 1
+ 51 11966
+ 5 2609
+ 51 12479
= 12480 246
refl 12478
law 12482
subst 12481 11966 11957 11967 12483
spec 2629 2602 2631
subst 12477 12478 12350 12484 12485
refl 12473
law 12487
subst 12476 12472 12350 12486 12488
spec 2629 2603 2631
subst 12471 12473 12351 12489 12490
refl 12467
law 12492
subst 12470 12466 12351 12491 12493
spec 2629 2604 2631
subst 12465 12467 12352 12494 12495
refl 12461
law 12497
subst 12464 12460 12352 12496 12498
spec 2629 12436 2631
subst 12459 12461 12353 12499 12500
refl 12455
law 12502
subst 12458 12454 12353 12501 12503
spec 2629 12437 2631
subst 12453 12455 12354 12504 12505
refl 12449
law 12507
subst 12452 12448 12354 12506 12508
spec 2629 12438 2631
subst 12447 12449 12355 12509 12510
+ 2601 12088
+ 1 12512
+ 2608 12088
+ 5 12514
= 12515 8
= 12514 1
+ 51 2696
+ 51 12518
+ 51 12519
+ 51 12520
+ 51 12521
+ 1 12522
+ 51 2699
+ 51 12524
+ 51 12525
+ 51 12526
+ 51 12527
+ 5 12528
= 12529 1
+ 1 12521
+ 51 12531
+ 5 12527
+ 51 12533
= 12534 246
= 12533 1
+ 1 12520
+ 51 12537
+ 5 12526
+ 51 12539
= 12540 246
= 12539 1
+ 1 12519
+ 51 12543
+ 5 12525
+ 51 12545
= 12546 246
= 12545 1
+ 1 12518
+ 51 12549
+ 5 12524
+ 51 12551
= 12552 246
= 12551 1
spec 2629 2696 2631
subst 12554 2881 2604 2886 12555
refl 12550
law 12557
subst 12553 12549 2604 12556 12558
spec 2629 12518 2631
subst 12548 12550 12436 12559 12560
refl 12544
law 12562
subst 12547 12543 12436 12561 12563
spec 2629 12519 2631
subst 12542 12544 12437 12564 12565
refl 12538
law 12567
subst 12541 12537 12437 12566 12568
spec 2629 12520 2631
subst 12536 12538 12438 12569 12570
refl 12532
law 12572
subst 12535 12531 12438 12571 12573
spec 2629 12521 2631
subst 12530 12532 12439 12574 12575
+ 2600 12088
+ 1 12577
+ 2607 12088
+ 5 12579
= 12580 8
= 12579 1
+ 51 2717
+ 51 12583
+ 51 12584
+ 51 12585
+ 51 12586
+ 1 12587
+ 51 2719
+ 51 12589
+ 51 12590
+ 51 12591
+ 51 12592
+ 5 12593
= 12594 1
+ 1 12586
+ 51 12596
+ 5 12592
+ 51 12598
= 12599 246
= 12598 1
+ 1 12585
+ 51 12602
+ 5 12591
+ 51 12604
= 12605 246
= 12604 1
+ 1 12584
+ 51 12608
+ 5 12590
+ 51 12610
= 12611 246
= 12610 1
+ 1 12583
+ 51 12614
+ 5 12589
+ 51 12616
= 12617 246
= 12616 1
+ 51 2718
+ 51 2720
= 12621 246
refl 12620
law 12623
subst 12622 2718 2696 2730 12624
spec 2629 2717 2631
subst 12619 12620 12518 12625 12626
refl 12615
law 12628
subst 12618 12614 12518 12627 12629
spec 2629 12583 2631
subst 12613 12615 12519 12630 12631
refl 12609
law 12633
subst 12612 12608 12519 12632 12634
spec 2629 12584 2631
subst 12607 12609 12520 12635 12636
refl 12603
law 12638
subst 12606 12602 12520 12637 12639
spec 2629 12585 2631
subst 12601 12603 12521 12640 12641
refl 12597
law 12643
subst 12600 12596 12521 12642 12644
spec 2629 12586 2631
subst 12595 12597 12522 12645 12646
+ 1 12088
+ 1 12648
+ 5 12088
+ 5 12650
= 12651 8
= 12650 1
+ 1 12087
+ 51 12654
+ 5 12087
+ 51 12656
= 12657 246
= 12656 1
+ 1 12086
+ 51 12660
+ 5 12086
+ 51 12662
= 12663 246
= 12662 1
+ 1 9171
+ 51 12666
+ 5 9171
+ 51 12668
= 12669 246
= 12668 1
+ 1 2782
+ 51 12672
+ 5 2782
+ 51 12674
= 12675 246
= 12674 1
+ 51 2731
+ 51 2733
= 12679 246
refl 12678
law 12681
subst 12680 2731 2717 2744 12682
spec 2629 2692 2631
subst 12677 12678 12583 12683 12684
refl 12673
law 12686
subst 12676 12672 12583 12685 12687
spec 2629 2782 2631
subst 12671 12673 12584 12688 12689
refl 12667
law 12691
subst 12670 12666 12584 12690 12692
spec 2629 9171 2631
subst 12665 12667 12585 12693 12694
refl 12661
law 12696
subst 12664 12660 12585 12695 12697
spec 2629 12086 2631
subst 12659 12661 12586 12698 12699
refl 12655
law 12701
subst 12658 12654 12586 12700 12702
spec 2629 12087 2631
subst 12653 12655 12587 12703 12704
refl 12649
law 12706
subst 12652 12648 12587 12705 12707
spec 2651 12088 2653
subst 12582 12649 12588 12708 12709
subst 12582 12588 12522 12647 12710
refl 12578
law 12712
subst 12581 12577 12522 12711 12713
spec 2662 12088 2663
subst 12517 12578 12523 12714 12715
subst 12517 12523 12439 12576 12716
refl 12513
law 12718
subst 12516 12512 12439 12717 12719
spec 11976 12088 11977
subst 12435 12513 12440 12720 12721
subst 12435 12440 12355 12511 12722
refl 12431
law 12724
subst 12434 12430 12355 12723 12725
spec 11986 12088 11987
subst 12349 12431 12356 12726 12727
subst 12349 12356 12269 12429 12728
refl 12345
law 12730
subst 12348 12344 12269 12729 12731
spec 11996 12088 11997
subst 12263 12345 12270 12732 12733
subst 12263 12270 12183 12343 12734
refl 12259
law 12736
subst 12262 12258 12183 12735 12737
spec 12006 12088 12007
subst 12177 12259 12184 12738 12739
subst 12177 12184 12097 12257 12740
refl 12173
law 12742
subst 12176 12172 12097 12741 12743
spec 12016 12088 12017
subst 12091 12173 12098 12744 12745
subst 12091 12098 11868 12171 12746
+ 11861 1339
+ 11878 1339
= 12749 12014
= 1339 1
+ 12087 51
= 12752 1
+ 12086 51
+ 51 12754
= 12755 246
= 12754 1
+ 9171 51
+ 51 12758
= 12759 246
= 12758 1
+ 51 9228
= 12762 246
refl 12762
law 12764
subst 12763 9228 9171 9240 12765
+ 9171 1
+ 51 9235
= 12767 12768
spec 2676 2782 2677
spec 12769 51 12770
subst 12761 12762 12086 12766 12771
refl 12759
law 12773
subst 12760 12758 12086 12772 12774
+ 12086 1
+ 51 12767
= 12776 12777
spec 2676 9171 2677
spec 12778 51 12779
subst 12757 12759 12087 12775 12780
refl 12755
law 12782
subst 12756 12754 12087 12781 12783
+ 12087 1
+ 51 12776
= 12785 12786
spec 2676 12086 2677
spec 12787 51 12788
subst 12753 12755 12088 12784 12789
s 12087
= 1 12752
+ 12087 0
s 12793
= 12794 208
add0 12087
law 12796
refl 12794
law 12798
subst 12795 12793 12087 12797 12799
addS 12087 0
law 12801
subst 12753 12794 12791 12800 12802
refl 12752
law 12804
subst 12792 12752 12791 12803 12805
= 1339 208
= 1338 1
s 12086
= 1 12754
+ 12086 0
s 12811
= 12812 208
add0 12086
law 12814
refl 12812
law 12816
subst 12813 12811 12086 12815 12817
addS 12086 0
law 12819
subst 12757 12812 12809 12818 12820
refl 12754
law 12822
subst 12810 12754 12809 12821 12823
= 1338 208
= 1337 1
s 9171
= 1 12758
s 9223
= 12829 208
refl 12829
law 12831
subst 12830 9223 9171 9225 12832
addS 9171 0
law 12834
subst 12761 12829 12827 12833 12835
refl 12758
law 12837
subst 12828 12758 12827 12836 12838
= 1337 208
refl 1337
law 12841
subst 12840 1296 9171 9262 12842
subst 12826 12827 12758 12839 12843
subst 12826 12758 12086 12772 12844
refl 1338
law 12846
subst 12825 1337 12086 12845 12847
subst 12808 12809 12754 12824 12848
subst 12808 12754 12087 12781 12849
refl 1339
law 12851
subst 12807 1338 12087 12850 12852
subst 12751 12791 12752 12806 12853
subst 12751 12752 12088 12790 12854
refl 12748
law 12856
subst 12750 1339 12088 12855 12857
+ 1 1339
= 11841 12859
= 11840 1
+ 51 12088
* 12862 1
* 12862 5
= 12864 1
* 12088 1
+ 55 12866
* 12088 5
+ 408 12868
= 12869 1
+ 1 12866
+ 5 12868
= 12872 8
= 12868 1
* 12087 1
+ 55 12875
* 12087 5
+ 408 12877
= 12878 1
+ 1 12875
+ 5 12877
= 12881 8
= 12877 1
* 12086 1
+ 55 12884
* 12086 5
+ 408 12886
= 12887 1
+ 1 12884
+ 5 12886
= 12890 8
= 12886 1
* 9171 1
+ 55 12893
* 9171 5
+ 408 12895
= 12896 1
+ 1 12893
+ 5 12895
= 12899 8
= 12895 1
+ 55 2783
+ 408 2784
= 12903 1
+ 1 2783
+ 5 2784
= 12906 8
refl 12905
law 12908
subst 12907 2783 2601 2832 12909
+ 1 2784
= 12903 12911
refl 12902
law 12913
subst 12912 55 1 2801 12914
subst 12904 12905 11857 12910 12915
= 12893 12902
spec 2815 2782 2816
spec 12917 1 12918
subst 12901 12902 11857 12916 12919
refl 12898
law 12921
subst 12900 12893 11857 12920 12922
+ 1 12895
= 12896 12924
refl 12894
law 12926
subst 12925 55 1 2801 12927
subst 12897 12898 11858 12923 12928
= 12884 12894
spec 2815 9171 2816
spec 12930 1 12931
subst 12892 12894 11858 12929 12932
refl 12889
law 12934
subst 12891 12884 11858 12933 12935
+ 1 12886
= 12887 12937
refl 12885
law 12939
subst 12938 55 1 2801 12940
subst 12888 12889 11859 12936 12941
= 12875 12885
spec 2815 12086 2816
spec 12943 1 12944
subst 12883 12885 11859 12942 12945
refl 12880
law 12947
subst 12882 12875 11859 12946 12948
+ 1 12877
= 12878 12950
refl 12876
law 12952
subst 12951 55 1 2801 12953
subst 12879 12880 11860 12949 12954
= 12866 12876
spec 2815 12087 2816
spec 12956 1 12957
subst 12874 12876 11860 12955 12958
refl 12871
law 12960
subst 12873 12866 11860 12959 12961
+ 1 12868
= 12869 12963
refl 12867
law 12965
subst 12964 55 1 2801 12966
subst 12870 12871 11861 12962 12967
= 12863 12867
spec 2815 12088 2816
spec 12969 1 12970
subst 12865 12867 11861 12968 12971
= 11840 64
= 1340 1
+ 12088 51
= 12975 1
+ 51 12752
= 12977 246
refl 12977
law 12979
subst 12978 12752 12088 12790 12980
+ 12088 1
+ 51 12785
= 12982 12983
spec 2676 12087 2677
spec 12984 51 12985
subst 12976 12977 12862 12981 12986
s 12088
= 1 12975
+ 12088 0
s 12990
= 12991 208
add0 12088
law 12993
refl 12991
law 12995
subst 12992 12990 12088 12994 12996
addS 12088 0
law 12998
subst 12976 12991 12988 12997 12999
refl 12975
law 13001
subst 12989 12975 12988 13000 13002
= 1340 208
refl 1340
law 13005
subst 13004 1339 12088 12855 13006
subst 12974 12988 12975 13003 13007
subst 12974 12975 12862 12987 13008
refl 1353
law 13010
subst 12973 1340 12862 13009 13011
subst 12861 12863 11861 12972 13012
refl 1354
law 13014
subst 12860 1353 11861 13013 13015
subst 12085 12748 12089 12858 13016
subst 12085 12089 11868 12747 13017
refl 11838
law 13019
subst 12084 1354 11868 13018 13020
subst 11872 11873 11869 12083 13021
subst 11871 11838 11869 13022 13020
* 9171 2696
* 9171 2699
= 13025 1
+ 2696 12182
+ 2699 12190
= 13028 1
+ 2625 12182
+ 51 13030
+ 2698 12190
+ 51 13032
= 13033 246
= 13032 1
+ 2600 12182
+ 51 13036
+ 2607 12190
+ 51 13038
= 13039 246
= 13038 1
+ 1 12194
+ 5 12196
= 13043 8
refl 13042
law 13045
subst 13044 12194 12096 12252 13046
spec 2651 12182 2653
subst 13041 13042 12108 13047 13048
subst 13041 12108 11867 12166 13049
refl 13037
law 13051
subst 13040 13036 11867 13050 13052
+ 2698 1
+ 51 2649
= 13054 13055
spec 2676 2600 2677
spec 13056 12182 13057
subst 13035 13037 11868 13053 13058
refl 13031
law 13060
subst 13034 13030 11868 13059 13061
+ 2699 1
+ 51 13054
= 13063 13064
spec 2676 2625 2677
spec 13065 12182 13066
subst 13029 13031 11869 13062 13067
* 51 2696
* 2782 2696
+ 13069 13070
* 51 2699
* 2782 2699
+ 13072 13073
= 13074 1
+ 2696 13070
+ 2699 13073
= 13077 13063
= 13073 1
+ 2696 12352
+ 2699 12360
= 13081 1
+ 2625 12352
+ 51 13083
+ 2698 12360
+ 51 13085
= 13086 246
= 13085 1
+ 2600 12352
+ 51 13089
+ 2607 12360
+ 51 13091
= 13092 246
= 13091 1
+ 1 12378
+ 5 12380
= 13096 8
refl 13095
law 13098
subst 13097 12378 12266 12414 13099
spec 2651 12352 2653
subst 13094 13095 12292 13100 13101
subst 13094 12292 12180 12328 13102
refl 13090
law 13104
subst 13093 13089 12180 13103 13105
spec 13056 12352 13057
subst 13088 13090 12181 13106 13107
refl 13084
law 13109
subst 13087 13083 12181 13108 13110
spec 13065 12352 13066
subst 13082 13084 12182 13111 13112
* 2692 2696
+ 13069 13114
* 2692 2699
+ 13072 13116
= 13117 1
+ 2696 13114
+ 2699 13116
= 13120 13063
= 13116 1
+ 2696 2696
+ 2699 2699
= 13124 1
+ 2625 2696
+ 51 13126
+ 2698 2699
+ 51 13128
= 13129 246
= 13128 1
+ 2600 2696
+ 51 13132
+ 2607 2699
+ 51 13134
= 13135 246
= 13134 1
+ 1 2697
+ 5 2700
= 13139 8
refl 13138
law 13141
subst 13140 2697 2603 2710 13142
spec 2651 2696 2653
subst 13137 13138 12472 13143 13144
subst 13137 12472 12350 12486 13145
refl 13133
law 13147
subst 13136 13132 12350 13146 13148
spec 13056 2696 13057
subst 13131 13133 12351 13149 13150
refl 13127
law 13152
subst 13130 13126 12351 13151 13153
spec 13065 2696 13066
subst 13125 13127 12352 13154 13155
+ 13069 13069
+ 13072 13072
= 13158 1
+ 2696 13069
+ 2699 13072
= 13161 13063
= 13072 1
* 51 2625
+ 1515 13164
* 51 2698
+ 1515 13166
= 13167 1
+ 51 13164
+ 51 13166
= 13170 246
= 13166 1
* 51 2600
+ 1515 13173
* 51 2607
+ 1515 13175
= 13176 1
+ 51 13173
+ 51 13175
= 13179 246
= 13175 1
spec 2932 1 2933
spec 2931 1 13182
subst 13181 2795 2600 2810 13183
refl 13178
law 13185
subst 13180 13173 2600 13184 13186
+ 1 13175
= 13176 13188
refl 13174
law 13190
subst 13189 1515 51 2923 13191
subst 13177 13178 2625 13187 13192
spec 2928 2600 2934
subst 13172 13174 2625 13193 13194
refl 13169
law 13196
subst 13171 13164 2625 13195 13197
+ 1 13166
= 13167 13199
refl 13165
law 13201
subst 13200 1515 51 2923 13202
subst 13168 13169 2696 13198 13203
spec 2928 2625 2934
subst 13163 13165 2696 13204 13205
refl 13160
law 13207
subst 13162 13069 2696 13206 13208
+ 1 13072
= 13158 13210
refl 13157
law 13212
subst 13211 13069 2696 13206 13213
subst 13159 13160 13123 13209 13214
spec 2811 2696 2817
subst 13122 13157 13123 13215 13216
subst 13122 13123 12352 13156 13217
refl 13119
law 13219
subst 13121 13114 12352 13218 13220
+ 1 13116
= 13117 13222
refl 13115
law 13224
subst 13223 13069 2696 13206 13225
subst 13118 13119 13080 13221 13226
spec 2829 2696 2830
subst 13079 13115 13080 13227 13228
subst 13079 13080 12182 13113 13229
refl 13076
law 13231
subst 13078 13070 12182 13230 13232
+ 1 13073
= 13074 13234
refl 13071
law 13236
subst 13235 13069 2696 13206 13237
subst 13075 13076 13027 13233 13238
spec 12917 2696 12918
subst 13026 13071 13027 13239 13240
subst 13026 13027 11869 13068 13241
* 9171 1302
* 9171 11713
= 13244 12893
refl 13243
law 13246
subst 13245 1302 2696 11727 13247
* 1 11713
= 11855 13249
refl 11854
law 13251
subst 13250 1296 9171 9262 13252
subst 11856 13243 13024 13248 13253
subst 11856 13024 11869 13242 13254
subst 11856 11869 11838 13023 13255
* 1296 1
= 11852 13257
refl 1297
law 13259
subst 13258 17 1302 2410 13260
subst 11853 11854 11838 13256 13261
subst 10547 1297 11838 13262 2410
mp 11839 11851 13263
refl 127
law 13265
subst 2434 127 1354 13264 13266
+ 0 1296
+ 13268 1
= 13269 11841
imp 13270 89
all 13271
imp 13272 89
= 1304 13268
imp 13274 89
all 13275
imp 13276 89
= 13269 5
imp 13278 89
all 13279
imp 13280 89
imp 13281 3089
imp 13277 13282
spec 3098 13268 3099
spec 13283 1354 13284
= 1296 13268
imp 9227 3089
spec 125 1296 2410
spec 13287 13268 13288
= 1 13268
= 13268 1
+ 0 9171
spec 3 9171 2410
= 13268 2
refl 13268
law 13295
subst 13294 1296 9171 9262 13296
subst 13291 13292 9171 13293 13297
subst 13290 13268 9171 13298 13296
subst 9227 9171 13268 13299 9262
mp 13286 13289 13300
mp 13277 13285 13301
= 11842 11841
imp 13303 89
all 13304
imp 13305 89
* 1340 17
+ 13307 1339
= 13269 13308
imp 13309 89
all 13310
imp 13311 89
+ 13308 1
= 13313 5
imp 13314 89
all 13315
imp 13316 89
imp 13317 13281
imp 13312 13318
= 13269 17
imp 13320 89
all 13321
imp 13322 89
imp 123 13281
imp 13323 13324
all 13325
spec 140 13268 2410
spec 13326 1354 13327
spec 13319 1354 13328
= 1304 1339
imp 13330 89
all 13331
imp 13332 89
= 2 11840
imp 13334 89
all 13335
imp 13336 89
= 2 13307
imp 13338 89
all 13339
imp 13340 89
+ 13307 5
= 13269 13342
imp 13343 89
all 13344
imp 13345 89
imp 3089 13346
imp 13341 13347
* 1340 127
= 2 13349
imp 13350 89
all 13351
imp 13352 89
+ 0 17
+ 13354 1
+ 13349 5
= 13355 13356
imp 13357 89
all 13358
imp 13359 89
imp 123 13360
imp 13353 13361
all 13362
= 13355 150
imp 13364 89
all 13365
imp 13366 89
imp 123 13367
imp 3905 13368
all 13369
all 13370
spec 159 0 2410
spec 13371 1353 13372
spec 13363 1296 13373
spec 13348 1339 13374
spec 112 1353 2410
mp 13337 13375 13376
+ 1296 1295
= 13378 1339
spec 13331 1295 2410
= 13378 1
= 1 1339
subst 13382 1339 12088 12855 12852
+ 9171 2782
= 13384 1
+ 2782 2782
+ 51 13386
= 13387 246
= 13386 1
+ 2692 2782
+ 51 13390
= 13391 246
spec 2837 2782 2838
refl 13391
law 13394
subst 13392 13390 12086 13393 13395
spec 9237 2782 9238
subst 13389 13391 12087 13396 13397
refl 13387
law 13399
subst 13388 13386 12087 13398 13400
spec 12769 2782 12770
subst 13385 13387 12088 13401 13402
+ 9171 1295
= 13404 12767
refl 13404
law 13406
subst 13405 1295 2782 2862 13407
+ 1 1295
= 13378 13409
refl 13378
law 13411
subst 13410 1296 9171 9262 13412
subst 13381 13404 13384 13408 13413
subst 13381 13384 12088 13403 13414
subst 13381 12088 1339 13383 13415
mp 13379 13380 13416
intro 13417
mp 13333 13377 13418
mp 13273 13329 13419
= 1354 1354
imp 12085 13317
spec 125 1354 2410
spec 13422 1354 13423
mp 13421 13424 13015
mp 13306 13420 13425
mp 13273 13302 13426
subst 3089 1354 127 13267 13427
mp 1308 2410 13428
= 407 406
imp 13430 89
all 13431
imp 13432 89
+ 1415 51
= 13434 127
imp 13435 89
imp 13433 13436
imp 13437 89
= 11369 321
imp 13439 89
imp 1318 13440
imp 13441 89
imp 13442 89
all 13443
imp 13444 89
imp 1314 13445
imp 13446 89
imp 11367 13447
imp 13448 89
imp 1323 13449
= 1418 321
imp 13451 89
imp 1318 13452
imp 13453 89
= 1319 423
imp 13455 89
imp 1318 13456
imp 13457 89
imp 13458 89
all 13459
imp 13460 89
imp 1314 13461
imp 13462 89
imp 1310 13463
imp 13464 89
imp 13454 13465
all 13466
spec 7483 406 7484
spec 13467 5 13468
spec 13450 51 13469
spec 107 406 2410
mp 13433 2410 13471
+ 1300 51
= 13473 1
+ 13257 1295
* 406 13475
+ 13476 51
+ 1412 1295
* 406 13478
+ 13479 51
= 13480 1
= 1 11841
subst 13482 1354 11868 13018 13015
= 13480 1414
= 13479 1
* 2692 12351
* 2692 12359
= 13487 1
+ 12351 12351
+ 12359 12359
= 13490 1
+ 12350 12351
+ 51 13492
+ 12358 12359
+ 51 13494
= 13495 246
= 13494 1
+ 11957 12351
+ 51 13498
+ 12357 12359
+ 51 13500
= 13501 246
= 13500 1
+ 11857 12351
+ 51 13504
+ 11874 12359
+ 51 13506
= 13507 246
= 13506 1
+ 2601 12351
+ 1 13510
+ 2608 12359
+ 5 13512
= 13513 8
= 13512 1
+ 2600 12351
+ 1 13516
+ 2607 12359
+ 5 13518
= 13519 8
= 13518 1
+ 1 12384
+ 5 12386
= 13523 8
refl 13522
law 13525
subst 13524 12384 12265 12409 13526
spec 2651 12351 2653
subst 13521 13522 12298 13527 13528
subst 13521 12298 12179 12323 13529
refl 13517
law 13531
subst 13520 13516 12179 13530 13532
spec 2662 12351 2663
subst 13515 13517 12212 13533 13534
subst 13515 12212 12093 12237 13535
refl 13511
law 13537
subst 13514 13510 12093 13536 13538
spec 11976 12351 11977
subst 13509 13511 12126 13539 13540
subst 13509 12126 11864 12151 13541
refl 13505
law 13543
subst 13508 13504 11864 13542 13544
+ 12357 1
+ 51 11974
= 13546 13547
spec 2676 11857 2677
spec 13548 12351 13549
subst 13503 13505 11865 13545 13550
refl 13499
law 13552
subst 13502 13498 11865 13551 13553
+ 12358 1
+ 51 13546
= 13555 13556
spec 2676 11957 2677
spec 13557 12351 13558
subst 13497 13499 11866 13554 13559
refl 13493
law 13561
subst 13496 13492 11866 13560 13562
+ 12359 1
+ 51 13555
= 13564 13565
spec 2676 12350 2677
spec 13566 12351 13567
subst 13491 13493 11867 13563 13568
* 51 12351
+ 13570 13570
* 51 12359
+ 13572 13572
= 13573 1
+ 12351 13570
+ 12359 13572
= 13576 13564
= 13572 1
* 51 12350
+ 1515 13579
* 51 12358
+ 1515 13581
= 13582 1
+ 51 13579
+ 51 13581
= 13585 246
= 13581 1
* 51 11957
+ 1515 13588
* 51 12357
+ 1515 13590
= 13591 1
+ 51 13588
+ 51 13590
= 13594 246
= 13590 1
* 51 11857
+ 1515 13597
* 51 11874
+ 1515 13599
= 13600 1
+ 51 13597
+ 51 13599
= 13603 246
= 13599 1
* 51 2601
+ 55 13606
* 51 2608
+ 408 13608
= 13609 1
+ 1 13606
+ 5 13608
= 13612 8
= 13608 1
+ 55 13173
+ 408 13175
= 13616 1
+ 1 13173
+ 5 13175
= 13619 8
refl 13618
law 13621
subst 13620 13173 2600 13184 13622
= 13616 13188
refl 13615
law 13625
subst 13624 55 1 2801 13626
subst 13617 13618 2601 13623 13627
spec 2931 2600 13182
subst 13614 13615 2601 13628 13629
refl 13611
law 13631
subst 13613 13606 2601 13630 13632
+ 1 13608
= 13609 13634
refl 13607
law 13636
subst 13635 55 1 2801 13637
subst 13610 13611 11857 13633 13638
spec 2931 2601 13182
subst 13605 13607 11857 13639 13640
refl 13602
law 13642
subst 13604 13597 11857 13641 13643
+ 1 13599
= 13600 13645
refl 13598
law 13647
subst 13646 1515 51 2923 13648
subst 13601 13602 11957 13644 13649
spec 2928 11857 2934
subst 13596 13598 11957 13650 13651
refl 13593
law 13653
subst 13595 13588 11957 13652 13654
+ 1 13590
= 13591 13656
refl 13589
law 13658
subst 13657 1515 51 2923 13659
subst 13592 13593 12350 13655 13660
spec 2928 11957 2934
subst 13587 13589 12350 13661 13662
refl 13584
law 13664
subst 13586 13579 12350 13663 13665
+ 1 13581
= 13582 13667
refl 13580
law 13669
subst 13668 1515 51 2923 13670
subst 13583 13584 12351 13666 13671
spec 2928 12350 2934
subst 13578 13580 12351 13672 13673
refl 13575
law 13675
subst 13577 13570 12351 13674 13676
+ 1 13572
= 13573 13678
refl 13571
law 13680
subst 13679 13570 12351 13674 13681
subst 13574 13575 13489 13677 13682
spec 2811 12351 2817
subst 13488 13571 13489 13683 13684
subst 13488 13489 11867 13569 13685
* 2692 13475
* 2692 13478
= 13688 2786
= 13478 1
+ 11857 2782
+ 11874 2782
= 13692 1
+ 2601 2782
+ 1 13694
+ 2608 2782
+ 5 13696
= 13697 8
= 13696 1
+ 2600 2782
+ 1 13700
+ 2607 2782
+ 5 13702
= 13703 8
= 13702 1
+ 1 12672
+ 5 12674
= 13707 8
refl 13706
law 13709
subst 13708 12672 12583 12685 13710
spec 2651 2782 2653
subst 13705 13706 12614 13711 13712
subst 13705 12614 12518 12627 13713
refl 13701
law 13715
subst 13704 13700 12518 13714 13716
spec 2662 2782 2663
subst 13699 13701 12549 13717 13718
subst 13699 12549 2604 12556 13719
refl 13695
law 13721
subst 13698 13694 2604 13720 13722
spec 11976 2782 11977
subst 13693 13695 12466 13723 13724
subst 13693 12466 12351 12491 13725
+ 11857 1295
+ 11874 1295
= 13728 11974
refl 13727
law 13730
subst 13729 1295 2782 2862 13731
= 13478 13409
= 1412 1
= 1412 64
refl 13257
law 13736
subst 13735 1296 9171 9262 13737
subst 13734 12893 11857 12920 13738
refl 13475
law 13740
subst 13733 13257 11857 13739 13741
subst 13690 13727 13691 13732 13742
subst 13690 13691 12351 13726 13743
refl 13687
law 13745
subst 13689 13475 12351 13744 13746
* 1 13478
= 13479 13748
refl 13476
law 13750
subst 13749 406 2692 2775 13751
subst 13485 13687 13486 13747 13752
subst 13485 13486 11867 13686 13753
refl 13477
law 13755
subst 13484 13476 11867 13754 13756
subst 13481 11888 11868 12074 13757
subst 13481 11868 1354 13483 13758
subst 13481 1354 127 13267 13759
= 13473 1332
+ 13475 51
= 1299 13762
+ 13478 1
= 25 13764
= 17 13478
imp 13765 13766
= 128 8
imp 13768 1910
all 13769
spec 40 5 2410
spec 13770 13475 13771
spec 13767 51 13772
= 11368 1
* 406 1302
* 406 11713
= 13776 1
+ 13478 51
= 1 13778
= 13778 1
+ 12351 51
+ 12359 51
= 13782 1
+ 12350 51
+ 51 13784
+ 12358 51
+ 51 13786
= 13787 246
= 13786 1
+ 11957 51
+ 51 13790
+ 12357 51
+ 51 13792
= 13793 246
= 13792 1
+ 51 11960
+ 51 11962
= 13797 246
refl 13796
law 13799
subst 13798 11960 11957 11980 13800
spec 13548 51 13549
subst 13795 13796 12350 13801 13802
refl 13791
law 13804
subst 13794 13790 12350 13803 13805
spec 13557 51 13558
subst 13789 13791 12351 13806 13807
refl 13785
law 13809
subst 13788 13784 12351 13808 13810
spec 13566 51 13567
subst 13783 13785 12352 13811 13812
= 13778 1414
refl 13762
law 13815
subst 13814 13475 12351 13744 13816
subst 13780 13781 12352 13813 13817
subst 13779 13762 12352 13818 13816
* 2692 1302
* 2692 11713
= 13821 2786
refl 13820
law 13823
subst 13822 1302 2696 11727 13824
= 13776 13249
refl 13775
law 13827
subst 13826 406 2692 2775 13828
subst 13777 13820 13114 13825 13829
subst 13777 13114 12352 13218 13830
subst 13777 12352 13762 13819 13831
= 11368 1331
refl 1300
law 13834
subst 13833 17 1302 2410 13835
subst 13774 13775 13762 13832 13836
subst 2383 1300 13762 13837 2410
mp 13763 13773 13838
refl 13434
law 13840
subst 13761 5 13475 13839 13841
subst 13474 13477 127 13760 13842
mp 13435 13472 13843
intro 13844
mp 13438 13470 13845
mp 1330 2410 13846
* 406 1332
+ 13848 51
= 5 13849
spec 1334 1332 2410
* 406 13434
+ 13852 51
= 1 13853
= 13853 1
= 13853 1414
= 13852 1
* 2692 2625
* 2692 2698
= 13859 1
+ 2625 2625
+ 2698 2698
= 13862 1
+ 2600 2625
+ 51 13864
+ 2607 2698
+ 51 13866
= 13867 246
= 13866 1
+ 1 2626
+ 5 2703
= 13871 8
refl 13870
law 13873
subst 13872 2626 2602 2632 13874
spec 2651 2625 2653
subst 13869 13870 11966 13875 13876
subst 13869 11966 11957 11967 13877
refl 13865
law 13879
subst 13868 13864 11957 13878 13880
spec 13056 2625 13057
subst 13863 13865 12350 13881 13882
+ 13164 13164
+ 13166 13166
= 13885 1
+ 2625 13164
+ 2698 13166
= 13888 13054
refl 13887
law 13890
subst 13889 13164 2625 13195 13891
= 13885 13199
refl 13884
law 13894
subst 13893 13164 2625 13195 13895
subst 13886 13887 13861 13892 13896
spec 2811 2625 2817
subst 13860 13884 13861 13897 13898
subst 13860 13861 12350 13883 13899
* 2692 1332
* 2692 13434
= 13902 2786
= 13434 1
= 13434 1414
= 1415 1
= 1415 64
refl 1331
law 13908
subst 13907 406 2692 2775 13909
subst 13906 2786 2600 2819 13910
refl 1332
law 13912
subst 13905 1331 2600 13911 13913
subst 13904 2633 2625 2656 13914
refl 13901
law 13916
subst 13903 1332 2625 13915 13917
* 1 13434
= 13852 13919
refl 13848
law 13921
subst 13920 406 2692 2775 13922
subst 13857 13901 13858 13918 13923
subst 13857 13858 12350 13900 13924
refl 13849
law 13926
subst 13856 13848 12350 13925 13927
subst 13855 13784 12351 13808 13928
subst 13854 13849 12351 13929 13927
subst 13690 12351 13849 13930 13744
subst 1911 13475 13849 13931 13839
mp 13850 13851 13932
intro 13933
mp 1336 2410 13934
= 1354 127
imp 13936 89
imp 1352 13937
imp 13938 89
= 7 1340
imp 13940 89
all 13941
imp 13942 89
+ 11840 1
= 13944 142
imp 13945 89
imp 13943 13946
imp 13947 89
imp 1341 2434
+ 1353 5
= 13950 321
imp 13951 89
all 13952
imp 13953 89
imp 13954 89
imp 13943 13955
imp 13956 89
imp 1347 13957
imp 13958 89
imp 13949 13959
imp 13960 89
imp 13948 13961
= 13944 321
imp 13963 89
imp 13943 13964
imp 13965 89
imp 1341 3160
= 13950 423
imp 13968 89
all 13969
imp 13970 89
imp 13971 89
imp 13943 13972
imp 13973 89
imp 1347 13974
imp 13975 89
imp 13967 13976
imp 13977 89
imp 13966 13978
all 13979
spec 11096 1340 11097
spec 13980 1 13981
spec 13962 1339 13982
spec 107 1340 2410
mp 1352 2410 13984
mp 13936 13985 13267
intro 13986
mp 13939 13983 13987
mp 1365 13935 13988
intro 13989
mp 1368 13847 13990
intro 13991
mp 1371 13429 13992
intro 13993
intro 13994
intro 13995
intro 13996
gen 13997
gen 13998
gen 13999
gen 14000
mp 1381 11837 14001
intro 14002
= 246 183
imp 14004 89
all 14005
imp 14006 89
imp 201 250
imp 14007 14008
spec 7188 208 7189
spec 14009 17 14010
spec 7192 1 7193
mp 112 14012 3062
mp 256 14011 14013
mp 1249 2410 6536
intro 14015
dne 14016
mp 725 14014 14017
mp 780 9594 14018
mp 3900 14019 8732
intro 14020
dne 14021
intro 14022
mp 1276 2410 14023
mp 725 2410 14017
spec 1279 5 2410
mp 1249 2410 7021
intro 14027
dne 14028
mp 1247 14026 14029
intro 14030
mp 1281 14025 14031
intro 14032
intro 14033
mp 1285 14024 14034
intro 14035
intro 14036
gen 14037
gen 14038
gen 14039
gen 14040
mp 1293 14003 14041
intro 14042
mp 1253 2410 14023
spec 1263 1 2410
mp 1250 14045 2410
intro 14046
intro 14047
mp 1266 14044 14048
intro 14049
intro 14050
gen 14051
gen 14052
gen 14053
gen 14054
mp 1274 14043 14055
intro 14056
= 3081 142
imp 14058 89
all 14059
imp 14060 89
= 184 932
imp 14062 89
all 14063
imp 14064 89
* 5 3783
s 14066
+ 14067 1
= 14068 435
imp 14069 89
all 14070
imp 14071 89
+ 440 14066
= 142 14073
imp 14074 89
all 14075
imp 14076 89
imp 14077 89
imp 14072 14078
imp 14079 89
imp 300 14080
imp 14065 14081
all 14082
all 14083
* 2535 5
s 14085
= 2497 14086
imp 14087 89
all 14088
imp 14089 89
* 1 14086
+ 14091 321
= 17 14092
imp 14093 89
all 14094
imp 14095 89
imp 14096 89
imp 14090 14097
imp 14098 89
imp 14099 89
imp 14084 14100
imp 14101 89
imp 14102 89
imp 422 14103
imp 14104 89
imp 14105 89
all 14106
imp 14107 89
imp 14108 89
all 14109
imp 14110 89
imp 1175 14081
all 14112
all 14113
imp 14114 5420
imp 14115 89
imp 14116 89
imp 422 14117
imp 14118 89
imp 14119 89
all 14120
imp 14121 89
imp 14122 89
all 14123
imp 14124 89
imp 14125 1765
imp 14111 14126
imp 14061 14127
= 4756 321
imp 14129 89
all 14130
imp 14131 89
= 184 3783
imp 14133 89
all 14134
imp 14135 89
* 5 7291
s 14137
+ 14138 1
= 14139 435
imp 14140 89
all 14141
imp 14142 89
+ 440 14137
= 142 14144
imp 14145 89
all 14146
imp 14147 89
imp 14148 89
imp 14143 14149
imp 14150 89
imp 300 14151
imp 14136 14152
all 14153
all 14154
* 2488 5
s 14156
= 320 14157
imp 14158 89
all 14159
imp 14160 89
* 1 14157
+ 14162 142
= 17 14163
imp 14164 89
all 14165
imp 14166 89
imp 14167 89
imp 14161 14168
imp 14169 89
imp 14170 89
imp 14155 14171
imp 14172 89
imp 14173 89
imp 422 14174
imp 14175 89
imp 14176 89
all 14177
imp 14178 89
imp 14179 89
all 14180
imp 14181 89
imp 14065 14152
all 14183
all 14184
= 453 14086
imp 14186 89
all 14187
imp 14188 89
+ 14091 127
= 17 14190
imp 14191 89
all 14192
imp 14193 89
imp 14194 89
imp 14189 14195
imp 14196 89
imp 14197 89
imp 14185 14198
imp 14199 89
imp 14200 89
imp 422 14201
imp 14202 89
imp 14203 89
all 14204
imp 14205 89
imp 14206 89
all 14207
imp 14208 89
imp 14209 555
imp 14182 14210
imp 14132 14211
all 14212
= 8474 127
imp 14214 89
all 14215
imp 14216 89
= 184 7291
imp 14218 89
all 14219
imp 14220 89
v n12
* 5 14222
s 14223
+ 14224 1
= 14225 435
imp 14226 89
all 14227
imp 14228 89
+ 440 14223
= 142 14230
imp 14231 89
all 14232
imp 14233 89
imp 14234 89
imp 14229 14235
imp 14236 89
imp 300 14237
imp 14221 14238
all 14239
all 14240
* 2526 5
s 14242
= 320 14243
imp 14244 89
all 14245
imp 14246 89
* 1 14243
+ 14248 142
= 17 14249
imp 14250 89
all 14251
imp 14252 89
imp 14253 89
imp 14247 14254
imp 14255 89
imp 14256 89
imp 14241 14257
imp 14258 89
imp 14259 89
imp 422 14260
imp 14261 89
imp 14262 89
all 14263
imp 14264 89
imp 14265 89
all 14266
imp 14267 89
imp 485 14238
all 14269
all 14270
imp 14271 521
imp 14272 89
imp 14273 89
imp 422 14274
imp 14275 89
imp 14276 89
all 14277
imp 14278 89
imp 14279 89
all 14280
imp 14281 89
imp 14282 555
imp 14268 14283
imp 14217 14284
all 14285
all 14286
v n13
* 5 14288
s 14289
+ 14290 1
= 14291 435
imp 14292 89
all 14293
imp 14294 89
+ 440 14289
= 142 14296
imp 14297 89
all 14298
imp 14299 89
imp 14300 89
imp 14295 14301
imp 14302 89
imp 300 14303
imp 1175 14304
all 14305
all 14306
imp 14307 1194
imp 14308 89
imp 14309 89
imp 422 14310
imp 14311 89
imp 14312 89
all 14313
imp 14314 89
imp 14315 89
all 14316
imp 14317 89
imp 485 14304
all 14319
all 14320
imp 14321 521
imp 14322 89
imp 14323 89
imp 422 14324
imp 14325 89
imp 14326 89
all 14327
imp 14328 89
imp 14329 89
all 14330
imp 14331 89
imp 14332 555
imp 14318 14333
imp 147 14334
all 14335
all 14336
all 14337
spec 1226 142 2410
spec 14338 127 14339
spec 14287 17 14340
spec 14213 5 14341
spec 14128 1 14342
mp 147 14343 2410
mp 1205 14344 2410
mp 1219 14345 2410
mp 555 11029 14346
imp 14125 250
imp 893 14152
all 14349
all 14350
imp 14351 970
imp 14352 89
imp 14353 89
imp 422 14354
imp 14355 89
imp 14356 89
all 14357
imp 14358 89
imp 14359 89
all 14360
imp 14361 89
imp 14362 250
all 14363
spec 1231 142 2410
mp 1236 14365 2410
spec 14364 17 14366
spec 14348 1 14367
mp 1219 14368 2410
mp 250 7520 14369
mp 3056 14370 4862
intro 14371
mp 207 14347 14372
intro 14373
intro 14374
intro 14375
intro 14376
gen 14377
gen 14378
gen 14379
gen 14380
gen 14381
mp 1245 14057 14382
intro 14383
imp 481 250
all 14385
imp 1229 14386
all 14387
imp 1060 250
all 14389
ind 1229
imp 563 449
all 14392
all 14393
imp 14394 1049
imp 14395 89
imp 14396 89
imp 422 14397
imp 14398 89
imp 14399 89
all 14400
imp 14401 89
imp 14402 89
all 14403
imp 14404 89
imp 14405 1061
spec 1063 5 2410
spec 14406 1 14407
mp 1060 14408 2410
subst 1499 1 51 14409 3925
subst 250 51 1 14410 11420
intro 14411
gen 14412
mp 14390 14391 14413
imp 5373 502
all 14415
all 14416
imp 14417 5393
imp 14418 89
imp 14419 89
imp 422 14420
imp 14421 89
imp 14422 89
all 14423
imp 14424 89
imp 14425 89
all 14426
imp 14427 89
imp 1178 5420
imp 14429 89
imp 14430 89
imp 422 14431
imp 14432 89
imp 14433 89
all 14434
imp 14435 89
imp 14436 89
all 14437
imp 14438 89
= 5 6175
imp 14440 89
imp 14439 14441
imp 14442 89
imp 14443 89
all 14444
imp 14445 89
imp 14428 14446
imp 428 1110
all 14448
all 14449
imp 14450 470
imp 14451 89
imp 14452 89
imp 422 14453
imp 14454 89
imp 14455 89
all 14456
imp 14457 89
imp 14458 89
all 14459
imp 14460 89
imp 485 14081
all 14462
all 14463
imp 14464 521
imp 14465 89
imp 14466 89
imp 422 14467
imp 14468 89
imp 14469 89
all 14470
imp 14471 89
imp 14472 89
all 14473
imp 14474 89
= 5 5068
imp 14476 89
imp 14475 14477
imp 14478 89
imp 14479 89
all 14480
imp 14481 89
imp 14461 14482
all 14483
spec 543 17 2410
spec 14484 5 14485
spec 14447 1 14486
mp 481 14487 2410
mp 534 2410 2410
intro 14489
intro 14490
mp 536 2410 14491
intro 14492
dne 14493
subst 1459 5 533 14494 2594
spec 606 1 2410
spec 605 127 14496
imp 14439 250
spec 14498 1 2410
mp 532 2410 2410
intro 14500
intro 14501
mp 536 2410 14502
intro 14503
dne 14504
mp 532 14499 14505
mp 250 14497 14506
mp 666 14507 2410
subst 250 533 5 14495 14508
mp 599 2410 14509
intro 14510
gen 14511
mp 539 14488 14512
intro 14513
dne 14514
intro 14515
gen 14516
intro 14517
gen 14518
mp 14388 14414 14519
intro 14520
gen 14521
mp 1232 14384 14522
intro 14523
imp 14362 89
all 14525
imp 893 14238
all 14527
all 14528
imp 14529 970
imp 14530 89
imp 14531 89
imp 422 14532
imp 14533 89
imp 14534 89
all 14535
imp 14536 89
imp 14537 89
all 14538
imp 14539 89
imp 14540 89
all 14541
imp 14542 89
spec 1016 321 2410
spec 14543 1 14544
imp 14185 14100
imp 14546 89
imp 14547 89
imp 422 14548
imp 14549 89
imp 14550 89
all 14551
imp 14552 89
imp 14553 89
all 14554
imp 14555 89
s 3715
+ 14557 1
= 14558 14086
imp 14559 89
all 14560
imp 14561 89
+ 14091 3715
= 17 14563
imp 14564 89
all 14565
imp 14566 89
imp 14567 89
imp 14562 14568
imp 14569 89
imp 14570 89
imp 14185 14571
imp 14572 89
imp 14573 89
imp 422 14574
imp 14575 89
imp 14576 89
all 14577
imp 14578 89
imp 14579 89
all 14580
imp 14581 89
imp 14136 14238
all 14583
all 14584
s 3737
+ 14586 1
= 14587 14157
imp 14588 89
all 14589
imp 14590 89
+ 14162 3737
= 17 14592
imp 14593 89
all 14594
imp 14595 89
imp 14596 89
imp 14591 14597
imp 14598 89
imp 14599 89
imp 14585 14600
imp 14601 89
imp 14602 89
imp 422 14603
imp 14604 89
imp 14605 89
all 14606
imp 14607 89
imp 14608 89
all 14609
imp 14610 89
= 453 14157
imp 14612 89
all 14613
imp 14614 89
+ 14162 127
= 17 14616
imp 14617 89
all 14618
imp 14619 89
imp 14620 89
imp 14615 14621
imp 14622 89
imp 14623 89
imp 14585 14624
imp 14625 89
imp 14626 89
imp 422 14627
imp 14628 89
imp 14629 89
all 14630
imp 14631 89
imp 14632 89
all 14633
imp 14634 89
imp 14635 8653
imp 14611 14636
imp 14221 14304
all 14638
all 14639
imp 14640 14257
imp 14641 89
imp 14642 89
imp 422 14643
imp 14644 89
imp 14645 89
all 14646
imp 14647 89
imp 14648 89
all 14649
imp 14650 89
= 453 14243
imp 14652 89
all 14653
imp 14654 89
+ 14248 127
= 17 14656
imp 14657 89
all 14658
imp 14659 89
imp 14660 89
imp 14655 14661
imp 14662 89
imp 14663 89
imp 14640 14664
imp 14665 89
imp 14666 89
imp 422 14667
imp 14668 89
imp 14669 89
all 14670
imp 14671 89
imp 14672 89
all 14673
imp 14674 89
imp 14675 119
imp 14651 14676
all 14677
v n14
* 5 14679
s 14680
+ 14681 1
= 14682 435
imp 14683 89
all 14684
imp 14685 89
+ 440 14680
= 142 14687
imp 14688 89
all 14689
imp 14690 89
imp 14691 89
imp 14686 14692
imp 14693 89
imp 300 14694
imp 485 14695
all 14696
all 14697
imp 14698 1077
imp 14699 89
imp 14700 89
imp 422 14701
imp 14702 89
imp 14703 89
all 14704
imp 14705 89
imp 14706 89
all 14707
imp 14708 89
imp 14698 521
imp 14710 89
imp 14711 89
imp 422 14712
imp 14713 89
imp 14714 89
all 14715
imp 14716 89
imp 14717 89
all 14718
imp 14719 89
imp 14720 119
imp 14709 14721
all 14722
all 14723
spec 1093 423 2410
spec 14724 142 14725
spec 14678 608 14726
spec 14637 17 14727
imp 798 14238
all 14729
all 14730
= 14587 11335
imp 14732 89
all 14733
imp 14734 89
+ 11340 3737
= 17 14736
imp 14737 89
all 14738
imp 14739 89
imp 14740 89
imp 14735 14741
imp 14742 89
imp 14743 89
imp 14731 14744
imp 14745 89
imp 14746 89
imp 422 14747
imp 14748 89
imp 14749 89
all 14750
imp 14751 89
imp 14752 89
all 14753
imp 14754 89
+ 7291 429
= 184 14756
imp 14757 89
all 14758
imp 14759 89
imp 14760 14238
all 14761
all 14762
s 5223
+ 14764 1
+ 932 321
s 14766
* 14767 5
s 14768
= 14765 14769
imp 14770 89
all 14771
imp 14772 89
* 1 14769
+ 14774 5223
= 17 14775
imp 14776 89
all 14777
imp 14778 89
imp 14779 89
imp 14773 14780
imp 14781 89
imp 14782 89
imp 14763 14783
imp 14784 89
imp 14785 89
imp 422 14786
imp 14787 89
imp 14788 89
all 14789
imp 14790 89
imp 14791 89
all 14792
imp 14793 89
imp 14282 14794
imp 893 14304
all 14796
all 14797
imp 14798 970
imp 14799 89
imp 14800 89
imp 422 14801
imp 14802 89
imp 14803 89
all 14804
imp 14805 89
imp 14806 89
all 14807
imp 14808 89
+ 14222 423
= 184 14810
imp 14811 89
all 14812
imp 14813 89
imp 14814 14304
all 14815
all 14816
s 3763
+ 14818 1
+ 3783 142
s 14820
* 14821 5
s 14822
= 14819 14823
imp 14824 89
all 14825
imp 14826 89
* 1 14823
+ 14828 3763
= 17 14829
imp 14830 89
all 14831
imp 14832 89
imp 14833 89
imp 14827 14834
imp 14835 89
imp 14836 89
imp 14817 14837
imp 14838 89
imp 14839 89
imp 422 14840
imp 14841 89
imp 14842 89
all 14843
imp 14844 89
imp 14845 89
all 14846
imp 14847 89
imp 14809 14848
all 14849
= 3710 14157
imp 14851 89
all 14852
imp 14853 89
+ 14162 423
= 17 14855
imp 14856 89
all 14857
imp 14858 89
imp 14859 89
imp 14854 14860
imp 14861 89
imp 14862 89
imp 14155 14863
imp 14864 89
imp 14865 89
imp 422 14866
imp 14867 89
imp 14868 89
all 14869
imp 14870 89
imp 14871 89
all 14872
imp 14873 89
imp 14241 14664
imp 14875 89
imp 14876 89
imp 422 14877
imp 14878 89
imp 14879 89
all 14880
imp 14881 89
imp 14882 89
all 14883
imp 14884 89
imp 893 14695
all 14886
all 14887
imp 14888 970
imp 14889 89
imp 14890 89
imp 422 14891
imp 14892 89
imp 14893 89
all 14894
imp 14895 89
imp 14896 89
all 14897
imp 14898 89
+ 14288 423
= 184 14900
imp 14901 89
all 14902
imp 14903 89
imp 14904 14695
all 14905
all 14906
+ 7291 142
s 14908
* 14909 5
s 14910
= 1135 14911
imp 14912 89
all 14913
imp 14914 89
* 1 14911
+ 14916 1133
= 17 14917
imp 14918 89
all 14919
imp 14920 89
imp 14921 89
imp 14915 14922
imp 14923 89
imp 14924 89
imp 14907 14925
imp 14926 89
imp 14927 89
imp 422 14928
imp 14929 89
imp 14930 89
all 14931
imp 14932 89
imp 14933 89
all 14934
imp 14935 89
imp 14899 14936
all 14937
all 14938
imp 14885 14939
v n15
* 5 14941
s 14942
+ 14943 1
= 14944 435
imp 14945 89
all 14946
imp 14947 89
+ 440 14942
= 142 14949
imp 14950 89
all 14951
imp 14952 89
imp 14953 89
imp 14948 14954
imp 14955 89
imp 300 14956
imp 893 14957
all 14958
all 14959
imp 14960 970
imp 14961 89
imp 14962 89
imp 422 14963
imp 14964 89
imp 14965 89
all 14966
imp 14967 89
imp 14968 89
all 14969
imp 14970 89
imp 1129 14957
all 14972
all 14973
imp 14974 1153
imp 14975 89
imp 14976 89
imp 422 14977
imp 14978 89
imp 14979 89
all 14980
imp 14981 89
imp 14982 89
all 14983
imp 14984 89
imp 14971 14985
all 14986
all 14987
imp 14809 14988
all 14989
spec 1170 423 2410
spec 14990 321 14991
spec 14940 127 14992
mp 14874 14993 2410
spec 14850 5 14994
spec 14795 1 14995
mp 14362 14996 2410
subst 14755 762 142 2410 14997
mp 14582 14728 14998
mp 14556 14999 2410
= 608 608
= 1823 1821
imp 15002 89
spec 15003 1 2410
mp 15001 15004 6052
intro 15005
subst 4780 608 17 15000 15006
mp 1848 2410 15007
intro 15008
gen 15009
mp 14526 14545 15010
intro 15011
dne 15012
mp 612 2410 15013
intro 15014
gen 15015
mp 146 2410 15016
intro 15017
dne 15018
intro 15019
intro 15020
intro 15021
gen 15022
gen 15023
gen 15024
gen 15025
gen 15026
mp 1227 14524 15027
intro 15028
+ 486 424
= 184 15030
imp 15031 89
all 15032
imp 15033 89
imp 15034 1110
all 15035
all 15036
+ 423 319
s 15038
* 15039 5
s 15040
= 1135 15041
imp 15042 89
all 15043
imp 15044 89
* 1 15041
+ 15046 1133
= 17 15047
imp 15048 89
all 15049
imp 15050 89
imp 15051 89
imp 15045 15052
imp 15053 89
imp 15054 89
imp 15037 15055
imp 15056 89
imp 15057 89
imp 422 15058
imp 15059 89
imp 15060 89
all 15061
imp 15062 89
imp 15063 89
all 15064
imp 15065 89
imp 14461 15066
all 15067
imp 1166 15068
all 15069
imp 563 502
all 15071
all 15072
imp 15073 1049
imp 15074 89
imp 15075 89
imp 422 15076
imp 15077 89
imp 15078 89
all 15079
imp 15080 89
imp 15081 89
all 15082
imp 15083 89
+ 429 0
= 184 15085
imp 15086 89
all 15087
imp 15088 89
imp 15089 502
all 15090
all 15091
s 1895
+ 15093 1
+ 321 0
s 15095
* 15096 5
s 15097
= 15094 15098
imp 15099 89
all 15100
imp 15101 89
* 1 15098
+ 15103 1895
= 17 15104
imp 15105 89
all 15106
imp 15107 89
imp 15108 89
imp 15102 15109
imp 15110 89
imp 15111 89
imp 15092 15112
imp 15113 89
imp 15114 89
imp 422 15115
imp 15116 89
imp 15117 89
all 15118
imp 15119 89
imp 15120 89
all 15121
imp 15122 89
imp 15084 15123
all 15124
ind 1166
+ 486 0
= 184 15127
imp 15128 89
all 15129
imp 15130 89
imp 15131 1110
all 15132
all 15133
+ 423 0
s 15135
* 15136 5
s 15137
= 453 15138
imp 15139 89
all 15140
imp 15141 89
* 1 15138
+ 15143 127
= 17 15144
imp 15145 89
all 15146
imp 15147 89
imp 15148 89
imp 15142 15149
imp 15150 89
imp 15151 89
imp 15134 15152
imp 15153 89
imp 15154 89
imp 422 15155
imp 15156 89
imp 15157 89
all 15158
imp 15159 89
imp 15160 89
all 15161
imp 15162 89
imp 563 1110
all 15164
all 15165
imp 15166 1049
imp 15167 89
imp 15168 89
imp 422 15169
imp 15170 89
imp 15171 89
all 15172
imp 15173 89
imp 15174 89
all 15175
imp 15176 89
imp 15177 1061
spec 1063 127 2410
spec 15178 1 15179
mp 15084 15180 2410
subst 1499 1 51 15181 3925
subst 6459 51 1 15182 9615
subst 9583 59 5 15183 9588
imp 798 1110
all 15185
all 15186
= 2497 11335
imp 15188 89
all 15189
imp 15190 89
+ 11340 321
= 17 15192
imp 15193 89
all 15194
imp 15195 89
imp 15196 89
imp 15191 15197
imp 15198 89
imp 15199 89
imp 15187 15200
imp 15201 89
imp 15202 89
imp 422 15203
imp 15204 89
imp 15205 89
all 15206
imp 15207 89
imp 15208 89
all 15209
imp 15210 89
subst 15211 17 4394 4868 2410
subst 15163 5 59 15184 15212
intro 15213
gen 15214
mp 15125 15126 15215
imp 5373 14081
all 15217
all 15218
imp 15219 5393
imp 15220 89
imp 15221 89
imp 422 15222
imp 15223 89
imp 15224 89
all 15225
imp 15226 89
imp 15227 89
all 15228
imp 15229 89
imp 1175 14152
all 15231
all 15232
imp 15233 5420
imp 15234 89
imp 15235 89
imp 422 15236
imp 15237 89
imp 15238 89
all 15239
imp 15240 89
imp 15241 89
all 15242
imp 15243 89
= 5 5112
imp 15245 89
imp 15244 15246
imp 15247 89
imp 15248 89
all 15249
imp 15250 89
imp 15230 15251
imp 428 14152
all 15253
all 15254
imp 15255 470
imp 15256 89
imp 15257 89
imp 422 15258
imp 15259 89
imp 15260 89
all 15261
imp 15262 89
imp 15263 89
all 15264
imp 15265 89
= 5 7900
imp 15267 89
imp 14282 15268
imp 15269 89
imp 15270 89
all 15271
imp 15272 89
imp 15266 15273
all 15274
spec 543 142 2410
spec 15275 5 15276
spec 15252 1 15277
mp 14461 15278 2410
+ 932 2535
= 184 15280
imp 15281 89
all 15282
imp 15283 89
imp 15284 14081
all 15285
all 15286
+ 429 322
s 15288
* 15289 5
s 15290
= 10324 15291
imp 15292 89
all 15293
imp 15294 89
* 1 15291
+ 15296 10322
= 17 15297
imp 15298 89
all 15299
imp 15300 89
imp 15301 89
imp 15295 15302
imp 15303 89
imp 15304 89
imp 15287 15305
imp 15306 89
imp 15307 89
imp 422 15308
imp 15309 89
imp 15310 89
all 15311
imp 15312 89
imp 15313 89
all 15314
imp 15315 89
+ 3783 2488
= 184 15317
imp 15318 89
all 15319
imp 15320 89
imp 15321 14152
all 15322
all 15323
s 15030
* 15325 5
s 15326
= 453 15327
imp 15328 89
all 15329
imp 15330 89
* 1 15327
+ 15332 127
= 17 15333
imp 15334 89
all 15335
imp 15336 89
imp 15337 89
imp 15331 15338
imp 15339 89
imp 15340 89
imp 15324 15341
imp 15342 89
imp 15343 89
imp 422 15344
imp 15345 89
imp 15346 89
all 15347
imp 15348 89
imp 15349 89
all 15350
imp 15351 89
* 608 321
* 1821 423
= 15354 1
* 127 5068
* 142 1018
= 15357 1823
subst 1459 5 5068 2410 2594
refl 15356
law 15360
subst 15358 5068 5 15359 15361
* 1 982
= 1 15357
= 15357 1
* 533 321
spec 6271 321 6273
= 15354 5112
refl 15353
law 15369
subst 15368 608 533 6278 15370
= 1 15354
spec 6284 321 6285
subst 15372 15353 15356 15373 15370
subst 15365 15353 15366 15371 15374
subst 15365 15366 15363 15367 15375
subst 15364 15356 15363 15376 15361
subst 15355 15366 15363 15367 15371
subst 15355 15363 15356 15377 15378
subst 15355 15356 163 15362 15379
imp 798 14152
all 15381
all 15382
* 3737 932
s 15384
+ 15385 1
= 15386 11335
imp 15387 89
all 15388
imp 15389 89
+ 11340 15384
= 17 15391
imp 15392 89
all 15393
imp 15394 89
imp 15395 89
imp 15390 15396
imp 15397 89
imp 15398 89
imp 15383 15399
imp 15400 89
imp 15401 89
imp 422 15402
imp 15403 89
imp 15404 89
all 15405
imp 15406 89
imp 15407 89
all 15408
imp 15409 89
s 148
+ 142 183
+ 321 127
s 15413
= 15414 1
+ 51 2154
+ 321 258
= 1 15417
= 15417 1
+ 51 17
+ 142 15420
+ 321 10516
= 15422 1
+ 51 148
+ 51 15413
= 15425 246
spec 5152 17 5153
refl 15424
law 15428
subst 15426 148 2154 15427 15429
+ 321 246
+ 51 3081
= 15431 15432
spec 8235 51 8236
spec 15433 17 15434
subst 15423 15424 15416 15430 15435
= 15417 3081
= 258 1
spec 4527 51 4528
= 1 1294
= 1294 1
s 4394
= 10548 208
refl 15442
law 15444
subst 15443 4394 17 4396 15445
addS 17 0
law 15447
subst 15441 15442 183 15446 15448
refl 2382
law 15450
subst 15440 2382 183 15449 15451
subst 15438 2382 15420 15439 15452
refl 15412
law 15454
subst 15437 183 15420 15453 15455
subst 15419 15421 15416 15436 15456
subst 15418 15412 15416 15457 15455
+ 2154 51
+ 5032 51
= 15460 1
+ 17 10518
+ 127 246
+ 51 128
= 15463 15464
spec 5085 51 5086
spec 15465 142 15466
+ 17 2584
+ 321 51
+ 127 15469
= 15470 128
spec 5152 51 5153
refl 15468
law 15473
subst 15471 2584 10518 15472 15474
spec 5176 51 5177
subst 15461 15468 15462 15475 15476
subst 15461 15462 15416 15467 15477
s 2154
= 1 15460
+ 2154 0
s 15481
+ 5032 0
s 15483
= 15484 208
add0 2154
law 15486
refl 15482
law 15488
subst 15485 15481 2154 15487 15489
addS 2154 0
law 15491
subst 15461 15482 15479 15490 15492
refl 15459
law 15494
subst 15480 15459 15479 15493 15495
= 15414 208
refl 15411
law 15498
subst 15497 148 2154 15427 15499
subst 15415 15479 15459 15496 15500
subst 15415 15459 15416 15478 15501
subst 15415 15416 15412 15458 15502
+ 932 429
= 184 15504
imp 15505 89
all 15506
imp 15507 89
imp 15508 14081
all 15509
all 15510
+ 429 321
s 15512
* 15513 5
s 15514
= 14558 15515
imp 15516 89
all 15517
imp 15518 89
* 1 15515
+ 15520 3715
= 17 15521
imp 15522 89
all 15523
imp 15524 89
imp 15525 89
imp 15519 15526
imp 15527 89
imp 15528 89
imp 15511 15529
imp 15530 89
imp 15531 89
imp 422 15532
imp 15533 89
imp 15534 89
all 15535
imp 15536 89
imp 15537 89
all 15538
imp 15539 89
+ 3783 486
= 184 15541
imp 15542 89
all 15543
imp 15544 89
imp 15545 14152
all 15546
all 15547
s 1125
* 15549 5
s 15550
= 453 15551
imp 15552 89
all 15553
imp 15554 89
* 1 15551
+ 15556 127
= 17 15557
imp 15558 89
all 15559
imp 15560 89
imp 15561 89
imp 15555 15562
imp 15563 89
imp 15564 89
imp 15548 15565
imp 15566 89
imp 15567 89
imp 422 15568
imp 15569 89
imp 15570 89
all 15571
imp 15572 89
imp 15573 89
all 15574
imp 15575 89
s 15541
= 184 15577
imp 15578 89
all 15579
imp 15580 89
imp 15581 14152
all 15582
all 15583
s 8354
+ 15585 1
s 15549
* 15587 5
s 15588
= 15586 15589
imp 15590 89
all 15591
imp 15592 89
* 1 15589
+ 15594 8354
= 17 15595
imp 15596 89
all 15597
imp 15598 89
imp 15599 89
imp 15593 15600
imp 15601 89
imp 15602 89
imp 15584 15603
imp 15604 89
imp 15605 89
imp 422 15606
imp 15607 89
imp 15608 89
all 15609
imp 15610 89
imp 15611 89
all 15612
imp 15613 89
imp 15576 15614
imp 428 14238
all 15616
all 15617
* 127 3783
s 15619
+ 15620 1
= 15621 456
imp 15622 89
all 15623
imp 15624 89
+ 461 15619
= 17 15626
imp 15627 89
all 15628
imp 15629 89
imp 15630 89
imp 15625 15631
imp 15632 89
imp 15633 89
imp 15618 15634
imp 15635 89
imp 15636 89
imp 422 15637
imp 15638 89
imp 15639 89
all 15640
imp 15641 89
imp 15642 89
all 15643
imp 15644 89
imp 14540 15645
all 15646
spec 1011 321 2410
spec 15647 148 15648
spec 15615 608 15649
= 14765 15551
imp 15651 89
all 15652
imp 15653 89
+ 15556 5223
= 17 15655
imp 15656 89
all 15657
imp 15658 89
imp 15659 89
imp 15654 15660
imp 15661 89
imp 15662 89
imp 15548 15663
imp 15664 89
imp 15665 89
imp 422 15666
imp 15667 89
imp 15668 89
all 15669
imp 15670 89
imp 15671 89
all 15672
imp 15673 89
imp 15244 15674
spec 15675 1 2410
mp 14475 15676 2410
mp 15540 15650 15677
subst 15410 15411 15412 15503 15678
subst 15352 15353 163 15380 15679
intro 15680
mp 14476 2410 2410
intro 15682
intro 15683
mp 14478 2410 15684
intro 15685
dne 15686
mp 14476 15681 15687
intro 15688
mp 14475 2410 2410
intro 15690
intro 15691
mp 14478 2410 15692
intro 15693
dne 15694
mp 14475 15689 15695
intro 15696
mp 14479 15697 2410
mp 15316 2410 15698
intro 15699
gen 15700
mp 14481 15279 15701
intro 15702
dne 15703
intro 15704
gen 15705
intro 15706
gen 15707
mp 15070 15216 15708
intro 15709
gen 15710
gen 15711
gen 15712
mp 1171 15029 15713
intro 15714
= 320 5379
imp 15716 89
all 15717
imp 15718 89
+ 5384 142
= 17 15720
imp 15721 89
all 15722
imp 15723 89
imp 15724 89
imp 15719 15725
imp 15726 89
imp 15727 89
imp 14417 15728
imp 15729 89
imp 15730 89
imp 422 15731
imp 15732 89
imp 15733 89
all 15734
imp 15735 89
imp 15736 89
all 15737
imp 15738 89
imp 14428 119
imp 15739 15740
all 15741
all 15742
imp 1092 15743
all 15744
imp 14394 11453
imp 15746 89
imp 15747 89
imp 422 15748
imp 15749 89
imp 15750 89
all 15751
imp 15752 89
imp 15753 89
all 15754
imp 15755 89
imp 14405 119
imp 15756 15757
all 15758
all 15759
ind 1092
imp 15084 1061
spec 1063 17 2410
spec 15762 1 15763
mp 14405 15764 2410
subst 1499 1 51 15765 3925
spec 15762 5 15763
mp 15756 15767 2410
subst 1911 51 1 15766 15768
intro 15769
intro 15770
gen 15771
gen 15772
mp 15760 15761 15773
= 17 6175
imp 15775 89
imp 14439 15776
imp 15777 89
imp 15778 89
all 15779
= 184 2488
imp 15781 89
all 15782
imp 15783 89
imp 15784 1110
all 15785
all 15786
* 2346 5
s 15788
= 453 15789
imp 15790 89
all 15791
imp 15792 89
* 1 15789
+ 15794 127
= 17 15795
imp 15796 89
all 15797
imp 15798 89
imp 15799 89
imp 15793 15800
imp 15801 89
imp 15802 89
imp 15787 15803
imp 15804 89
imp 15805 89
imp 422 15806
imp 15807 89
imp 15808 89
all 15809
imp 15810 89
imp 15811 89
all 15812
imp 15813 89
imp 14084 14198
imp 15815 89
imp 15816 89
imp 422 15817
imp 15818 89
imp 15819 89
all 15820
imp 15821 89
imp 15822 89
all 15823
imp 15824 89
imp 15825 14477
imp 15826 89
imp 15827 89
all 15828
imp 15829 89
imp 15814 15830
imp 428 14081
all 15832
all 15833
imp 15834 470
imp 15835 89
imp 15836 89
imp 422 15837
imp 15838 89
imp 15839 89
all 15840
imp 15841 89
imp 15842 89
all 15843
imp 15844 89
imp 485 14152
all 15846
all 15847
imp 15848 521
imp 15849 89
imp 15850 89
imp 422 15851
imp 15852 89
imp 15853 89
all 15854
imp 15855 89
imp 15856 89
all 15857
imp 15858 89
imp 15859 15246
imp 15860 89
imp 15861 89
all 15862
imp 15863 89
imp 15845 15864
all 15865
spec 543 127 2410
spec 15866 17 15867
spec 15831 5 15868
mp 15739 15869 2410
= 17 5068
imp 15871 89
imp 15825 15872
imp 15873 89
imp 15874 89
all 15875
= 320 15789
imp 15877 89
all 15878
imp 15879 89
+ 15794 142
= 17 15881
imp 15882 89
all 15883
imp 15884 89
imp 15885 89
imp 15880 15886
imp 15887 89
imp 15888 89
imp 15787 15889
imp 15890 89
imp 15891 89
imp 422 15892
imp 15893 89
imp 15894 89
all 15895
imp 15896 89
imp 15897 89
all 15898
imp 15899 89
= 184 2526
imp 15901 89
all 15902
imp 15903 89
imp 15904 14081
all 15905
all 15906
* 2536 5
s 15908
= 453 15909
imp 15910 89
all 15911
imp 15912 89
* 1 15909
+ 15914 127
= 17 15915
imp 15916 89
all 15917
imp 15918 89
imp 15919 89
imp 15913 15920
imp 15921 89
imp 15922 89
imp 15907 15923
imp 15924 89
imp 15925 89
imp 422 15926
imp 15927 89
imp 15928 89
all 15929
imp 15930 89
imp 15931 89
all 15932
imp 15933 89
imp 14155 14624
imp 15935 89
imp 15936 89
imp 422 15937
imp 15938 89
imp 15939 89
all 15940
imp 15941 89
imp 15942 89
all 15943
imp 15944 89
imp 15945 15246
imp 15946 89
imp 15947 89
all 15948
imp 15949 89
imp 15934 15950
spec 15275 127 15276
spec 15951 5 15952
mp 15900 15953 2410
= 5142 1
mp 15871 2410 2410
intro 15956
intro 15957
mp 15873 2410 15958
intro 15959
dne 15960
subst 1275 17 5068 15961 8731
= 5142 5112
= 320 14086
imp 15964 89
all 15965
imp 15966 89
+ 14091 142
= 17 15968
imp 15969 89
all 15970
imp 15971 89
imp 15972 89
imp 15967 15973
imp 15974 89
imp 15975 89
imp 14084 15976
imp 15977 89
imp 15978 89
imp 422 15979
imp 15980 89
imp 15981 89
all 15982
imp 15983 89
imp 15984 89
all 15985
imp 15986 89
= 2497 14157
imp 15988 89
all 15989
imp 15990 89
+ 14162 321
= 17 15992
imp 15993 89
all 15994
imp 15995 89
imp 15996 89
imp 15991 15997
imp 15998 89
imp 15999 89
imp 14155 16000
imp 16001 89
imp 16002 89
imp 422 16003
imp 16004 89
imp 16005 89
all 16006
imp 16007 89
imp 16008 89
all 16009
imp 16010 89
imp 15945 1911
imp 16011 16012
imp 14885 119
imp 14268 16014
all 16015
spec 16016 5 2410
spec 16013 1 16017
= 127 564
imp 16019 89
imp 15987 16020
mp 15987 2410 2410
intro 16022
intro 16023
mp 16021 2410 16024
intro 16025
dne 16026
mp 15987 16018 16027
mp 15825 2410 2410
intro 16029
intro 16030
mp 15873 2410 16031
intro 16032
dne 16033
mp 15825 16028 16034
refl 564
law 16036
subst 15963 5 1 16035 16037
subst 15955 5068 17 15962 16038
mp 16019 2410 2410
intro 16040
intro 16041
mp 16021 2410 16042
intro 16043
dne 16044
subst 3104 564 17 16039 16045
mp 3676 2410 16046
intro 16047
gen 16048
mp 15876 15954 16049
intro 16050
dne 16051
mp 37 2410 16052
intro 16053
gen 16054
mp 15780 15870 16055
intro 16056
dne 16057
intro 16058
intro 16059
gen 16060
gen 16061
intro 16062
gen 16063
mp 15745 15774 16064
gen 16065
mp 1094 15715 16066
intro 16067
= 320 10206
imp 16069 89
all 16070
imp 16071 89
* 1 10206
+ 16073 142
= 127 16074
imp 16075 89
all 16076
imp 16077 89
imp 16078 89
imp 16072 16079
imp 16080 89
= 7 10206
imp 16082 89
all 16083
imp 16084 89
+ 16073 5
= 127 16086
imp 16087 89
all 16088
imp 16089 89
imp 16090 89
imp 16085 16091
imp 16092 89
imp 16093 4854
imp 16081 16094
= 184 10244
imp 16096 89
all 16097
imp 16098 89
* 1 10244
+ 16100 17
= 142 16101
imp 16102 89
all 16103
imp 16104 89
imp 16105 89
imp 16099 16106
imp 16107 89
= 7 10244
imp 16109 89
all 16110
imp 16111 89
+ 16100 5
= 142 16113
imp 16114 89
all 16115
imp 16116 89
imp 16117 89
imp 16112 16118
imp 16119 89
imp 16120 119
imp 16108 16121
all 16122
= 423 379
imp 16124 89
all 16125
imp 16126 89
imp 16127 89
imp 377 16128
imp 16129 89
= 423 391
imp 16131 89
all 16132
imp 16133 89
imp 16134 89
imp 390 16135
imp 16136 89
imp 16137 119
imp 16130 16138
all 16139
all 16140
all 16141
spec 404 5 2410
spec 16142 1 16143
spec 402 0 16144
spec 16123 17 16145
spec 16095 51 16146
mp 1048 16147 2410
mp 422 16148 2410
intro 16149
mp 1048 2410 2410
intro 16151
intro 16152
mp 1050 2410 16153
intro 16154
dne 16155
mp 1048 16150 16156
intro 16157
mp 1036 2410 2410
intro 16159
intro 16160
mp 1050 2410 16161
intro 16162
dne 16163
mp 1036 16158 16164
intro 16165
mp 1051 2410 2410
intro 16167
intro 16168
mp 1053 2410 16169
intro 16170
dne 16171
mp 1051 16166 16172
intro 16173
mp 422 2410 2410
intro 16175
intro 16176
mp 1053 2410 16177
intro 16178
dne 16179
mp 422 16174 16180
intro 16181
mp 1054 16182 2410
mp 10629 2410 16183
intro 16184
gen 16185
mp 1056 2410 16186
intro 16187
dne 16188
mp 1578 2410 16189
intro 16190
gen 16191
mp 1059 2410 16192
intro 16193
dne 16194
intro 16195
gen 16196
gen 16197
mp 1064 16068 16198
intro 16199
imp 481 89
all 16201
imp 16202 89
imp 1015 16203
all 16204
imp 1060 89
all 16206
imp 16207 89
ind 1015
spec 16206 51 2410
spec 594 1 2410
mp 594 16210 16211
intro 16212
mp 16208 16209 16213
imp 14428 89
all 16215
imp 16216 89
spec 16215 5759 2410
s 5821
+ 16219 1
= 16220 5379
imp 16221 89
all 16222
imp 16223 89
+ 5384 5821
= 17 16225
imp 16226 89
all 16227
imp 16228 89
imp 16229 89
imp 16224 16230
imp 16231 89
imp 16232 89
imp 14417 16233
imp 16234 89
imp 16235 89
imp 422 16236
imp 16237 89
imp 16238 89
all 16239
imp 16240 89
imp 16241 89
all 16242
imp 16243 89
imp 532 16244
s 7948
+ 16246 1
= 16247 456
imp 16248 89
all 16249
imp 16250 89
+ 461 7948
= 17 16252
imp 16253 89
all 16254
imp 16255 89
imp 16256 89
imp 16251 16257
imp 16258 89
imp 16259 89
imp 14450 16260
imp 16261 89
imp 16262 89
imp 422 16263
imp 16264 89
imp 16265 89
all 16266
imp 16267 89
imp 16268 89
all 16269
imp 16270 89
imp 1124 16271
all 16272
spec 1011 17 2410
spec 16273 5 16274
spec 16245 1 16275
mp 981 16276 2410
mp 1008 16218 16277
intro 16278
mp 16217 2410 16279
intro 16280
gen 16281
mp 1014 2410 16282
intro 16283
dne 16284
intro 16285
gen 16286
mp 16205 16214 16287
gen 16288
mp 1017 16200 16289
intro 16290
s 5835
+ 16292 1
= 16293 5379
imp 16294 89
all 16295
imp 16296 89
+ 5384 5835
= 17 16298
imp 16299 89
all 16300
imp 16301 89
imp 16302 89
imp 16297 16303
imp 16304 89
imp 16305 89
imp 14417 16306
imp 16307 89
imp 16308 89
imp 422 16309
imp 16310 89
imp 16311 89
all 16312
imp 16313 89
imp 16314 89
all 16315
imp 16316 89
s 5939
+ 16318 1
= 16319 15789
imp 16320 89
all 16321
imp 16322 89
+ 15794 5939
= 17 16324
imp 16325 89
all 16326
imp 16327 89
imp 16328 89
imp 16323 16329
imp 16330 89
imp 16331 89
imp 15787 16332
imp 16333 89
imp 16334 89
imp 422 16335
imp 16336 89
imp 16337 89
all 16338
imp 16339 89
imp 16340 89
all 16341
imp 16342 89
= 7 683
imp 16344 89
all 16345
imp 16346 89
* 1 683
+ 16348 5
= 423 16349
imp 16350 89
all 16351
imp 16352 89
imp 16353 89
imp 16347 16354
imp 16355 89
imp 16356 300
imp 15784 16357
all 16358
all 16359
imp 16360 89
imp 16331 16361
imp 16362 89
imp 16363 89
all 16364
imp 16365 89
imp 16366 89
all 16367
imp 813 300
imp 15904 16369
all 16370
all 16371
imp 16372 89
imp 15922 16373
imp 16374 89
imp 16375 89
all 16376
imp 16377 89
imp 16378 89
all 16379
imp 16380 89
= 932 901
imp 16382 89
all 16383
imp 16384 89
imp 16385 89
imp 899 16386
imp 16387 89
imp 16388 300
imp 893 16389
all 16390
all 16391
imp 16392 89
imp 889 16393
imp 16394 89
imp 16395 89
all 16396
imp 16397 89
imp 16398 89
all 16399
imp 16400 89
all 16401
all 16402
spec 924 5 2410
spec 16403 1 16404
spec 922 258 16405
spec 16381 2036 16406
* 423 486
s 16408
+ 16409 1
= 16410 15909
imp 16411 89
all 16412
imp 16413 89
+ 15914 16408
= 17 16415
imp 16416 89
all 16417
imp 16418 89
imp 16419 89
imp 16414 16420
imp 16421 89
imp 16422 89
imp 15907 16423
imp 16424 89
imp 16425 89
imp 422 16426
imp 16427 89
imp 16428 89
all 16429
imp 16430 89
imp 16431 89
all 16432
imp 16433 89
s 3783
= 184 16435
imp 16436 89
all 16437
imp 16438 89
imp 16439 14152
all 16440
all 16441
* 429 932
s 16443
+ 16444 1
* 2489 5
s 16446
= 16445 16447
imp 16448 89
all 16449
imp 16450 89
* 1 16447
+ 16452 16443
= 17 16453
imp 16454 89
all 16455
imp 16456 89
imp 16457 89
imp 16451 16458
imp 16459 89
imp 16460 89
imp 16442 16461
imp 16462 89
imp 16463 89
imp 422 16464
imp 16465 89
imp 16466 89
all 16467
imp 16468 89
imp 16469 89
all 16470
imp 16471 89
= 127 415
imp 16473 89
all 16474
imp 16475 89
imp 16476 89
imp 413 16477
imp 16478 89
= 321 293
imp 16480 89
all 16481
imp 16482 89
imp 16483 89
imp 282 16484
imp 16485 89
= 321 14073
imp 16487 89
all 16488
imp 16489 89
imp 16490 89
imp 14072 16491
imp 16492 89
imp 16486 16493
imp 15904 16494
all 16495
all 16496
= 127 16415
imp 16498 89
all 16499
imp 16500 89
imp 16501 89
imp 16414 16502
imp 16503 89
imp 16504 89
imp 16497 16505
imp 16506 89
imp 16507 89
imp 16479 16508
imp 16509 89
imp 16510 89
all 16511
imp 16512 89
spec 16470 5 2410
spec 16511 1 2410
= 407 10244
imp 16516 89
all 16517
imp 16518 89
+ 16100 51
= 142 16520
imp 16521 89
all 16522
imp 16523 89
imp 16524 89
imp 16519 16525
imp 16526 89
= 246 424
imp 16528 89
all 16529
imp 16530 89
= 246 2535
imp 16532 89
all 16533
imp 16534 89
* 51 142
s 16536
= 7 16537
imp 16538 89
all 16539
imp 16540 89
* 1 16537
+ 16542 5
= 321 16543
imp 16544 89
all 16545
imp 16546 89
imp 16547 89
imp 16541 16548
imp 16549 89
imp 16550 16093
imp 16535 16551
spec 16359 0 2410
spec 16552 51 16553
spec 256 321 2410
mp 16531 16554 16555
mp 16527 16556 2410
mp 422 2410 16557
= 5 429
imp 16559 89
* 433 321
s 16561
= 1097 16562
imp 16563 89
all 16564
imp 16565 89
* 1 16562
+ 16567 1095
= 423 16568
imp 16569 89
all 16570
imp 16571 89
imp 16572 89
imp 16566 16573
imp 16574 89
= 10665 2488
imp 16576 89
all 16577
imp 16578 89
= 1560 2526
imp 16580 89
all 16581
imp 16582 89
* 1559 423
s 16584
= 7 16585
imp 16586 89
all 16587
imp 16588 89
* 1 16585
+ 16590 5
= 429 16591
imp 16592 89
all 16593
imp 16594 89
imp 16595 89
imp 16589 16596
imp 16597 89
* 1559 142
s 16599
= 7 16600
imp 16601 89
all 16602
imp 16603 89
* 1 16600
+ 16605 5
= 321 16606
imp 16607 89
all 16608
imp 16609 89
imp 16610 89
imp 16604 16611
imp 16612 89
imp 16598 16613
imp 16583 16614
imp 908 16356
imp 16439 16616
all 16617
spec 16618 6 2410
spec 16615 8251 16619
= 1560 6
imp 16621 89
all 16622
imp 16623 89
imp 4506 16624
spec 190 6 2410
spec 16625 429 16626
mp 1175 16627 2410
mp 16579 16620 16628
* 258 423
s 16630
= 7 16631
imp 16632 89
all 16633
imp 16634 89
* 1 16631
+ 16636 5
= 429 16637
imp 16638 89
all 16639
imp 16640 89
imp 16641 89
imp 16635 16642
imp 16643 89
= 14068 16585
imp 16645 89
all 16646
imp 16647 89
+ 16590 14066
= 429 16649
imp 16650 89
all 16651
imp 16652 89
imp 16653 89
imp 16648 16654
imp 16655 89
imp 16644 16656
imp 3762 16657
* 433 429
s 16659
= 14139 16660
imp 16661 89
all 16662
imp 16663 89
* 1 16660
+ 16665 14137
= 486 16666
imp 16667 89
all 16668
imp 16669 89
imp 16670 89
imp 16664 16671
imp 16672 89
imp 908 16673
imp 14136 16674
all 16675
spec 16676 5 2410
spec 16658 1 16677
mp 1175 16678 2410
all 16618
s 7291
= 184 16681
imp 16682 89
all 16683
imp 16684 89
imp 16685 942
all 16686
all 16687
= 453 2526
imp 16689 89
all 16690
imp 16691 89
imp 398 16644
imp 16692 16693
imp 16688 16694
s 14222
= 184 16696
imp 16697 89
all 16698
imp 16699 89
* 183 932
s 16701
= 7 16702
imp 16703 89
all 16704
imp 16705 89
* 1 16702
+ 16707 5
= 3783 16708
imp 16709 89
all 16710
imp 16711 89
imp 16712 89
imp 16706 16713
imp 16714 89
imp 16715 908
imp 16700 16716
all 16717
all 16718
imp 16356 908
imp 16439 16720
imp 16719 16721
all 16722
* 183 3783
s 16724
= 7 16725
imp 16726 89
all 16727
imp 16728 89
* 1 16725
+ 16730 5
= 7291 16731
imp 16732 89
all 16733
imp 16734 89
imp 16735 89
imp 16729 16736
imp 16737 89
imp 16738 941
imp 798 16739
all 16740
all 16741
imp 813 941
imp 949 16743
imp 16742 16744
all 16745
all 16746
* 183 7291
s 16748
= 7 16749
imp 16750 89
all 16751
imp 16752 89
* 1 16749
+ 16754 5
= 14222 16755
imp 16756 89
all 16757
imp 16758 89
imp 16759 89
imp 16753 16760
imp 16761 89
= 3783 806
imp 16763 89
all 16764
imp 16765 89
imp 16766 89
imp 804 16767
imp 16768 89
imp 16762 16769
imp 798 16770
all 16771
all 16772
= 486 854
imp 16774 89
all 16775
imp 16776 89
imp 16777 89
imp 852 16778
imp 16779 89
imp 16780 16715
imp 949 16781
imp 16773 16782
all 16783
all 16784
all 16785
* 183 14222
s 16787
= 7 16788
imp 16789 89
all 16790
imp 16791 89
* 1 16788
+ 16793 5
= 14288 16794
imp 16795 89
all 16796
imp 16797 89
imp 16798 89
imp 16792 16799
imp 16800 89
imp 16801 813
imp 798 16802
all 16803
all 16804
imp 956 16738
imp 949 16806
imp 16805 16807
all 16808
all 16809
all 16810
all 16811
= 14679 934
imp 16813 89
all 16814
imp 16815 89
imp 16816 89
imp 931 16817
imp 16818 89
imp 16819 813
imp 798 16820
all 16821
all 16822
= 14222 806
imp 16824 89
all 16825
imp 16826 89
imp 16827 89
imp 804 16828
imp 16829 89
imp 956 16830
imp 949 16831
imp 16823 16832
all 16833
all 16834
all 16835
all 16836
all 16837
spec 965 321 2410
spec 16838 142 16839
spec 16812 127 16840
spec 16786 17 16841
spec 16747 2535 16842
spec 16723 5 16843
spec 16695 1 16844
mp 16680 16845 2410
mp 15784 16846 2410
mp 300 16847 2410
mp 16356 16679 16848
mp 16575 16629 16849
intro 16850
= 25 486
imp 16852 89
all 16853
imp 16854 89
imp 1912 4506
imp 136 16856
spec 225 5 2410
spec 16857 429 16858
imp 9533 136
spec 622 5 2410
spec 16860 429 16861
mp 15784 16862 2410
mp 16855 16859 16863
mp 16560 16864 2410
mp 1175 16851 16865
mp 1109 2410 16866
intro 16867
* 17 3783
s 16869
+ 16870 1
* 10731 142
s 16872
= 16871 16873
imp 16874 89
all 16875
imp 16876 89
* 1 16873
+ 16878 16869
= 321 16879
imp 16880 89
all 16881
imp 16882 89
imp 16883 89
imp 16877 16884
imp 16885 89
subst 1459 5 429 2410 2594
* 2527 142
s 16888
= 14068 16889
imp 16890 89
all 16891
imp 16892 89
* 1 16889
+ 16894 14066
= 321 16895
imp 16896 89
all 16897
imp 16898 89
imp 16899 89
imp 16893 16900
imp 16901 89
* 2488 127
s 16903
= 7 16904
imp 16905 89
all 16906
imp 16907 89
* 1 16904
+ 16909 5
= 142 16910
imp 16911 89
all 16912
imp 16913 89
imp 16914 89
imp 16908 16915
imp 16916 89
= 7335 16904
imp 16918 89
all 16919
imp 16920 89
+ 16909 429
= 142 16922
imp 16923 89
all 16924
imp 16925 89
imp 16926 89
imp 16921 16927
imp 16928 89
+ 2488 1
* 2526 142
s 16931
= 16930 16932
imp 16933 89
all 16934
imp 16935 89
* 1 16932
+ 16937 486
= 321 16938
imp 16939 89
all 16940
imp 16941 89
imp 16942 89
imp 16936 16943
imp 16944 89
= 7 16932
imp 16946 89
all 16947
imp 16948 89
+ 16937 5
= 321 16950
imp 16951 89
all 16952
imp 16953 89
imp 16954 89
imp 16949 16955
imp 16956 89
imp 16957 7366
imp 16945 16958
* 16435 321
s 16960
= 184 16961
imp 16962 89
all 16963
imp 16964 89
* 1 16961
+ 16966 17
= 423 16967
imp 16968 89
all 16969
imp 16970 89
imp 16971 89
imp 16965 16972
imp 16973 89
= 7 16961
imp 16975 89
all 16976
imp 16977 89
+ 16966 5
= 423 16979
imp 16980 89
all 16981
imp 16982 89
imp 16983 89
imp 16978 16984
imp 16985 89
imp 16986 119
imp 16974 16987
all 16988
= 184 16631
imp 16990 89
all 16991
imp 16992 89
+ 16636 17
= 429 16994
imp 16995 89
all 16996
imp 16997 89
imp 16998 89
imp 16993 16999
imp 17000 89
imp 16644 119
imp 17001 17002
all 17003
all 17004
= 486 379
imp 17006 89
all 17007
imp 17008 89
imp 17009 89
imp 377 17010
imp 17011 89
= 486 391
imp 17013 89
all 17014
imp 17015 89
imp 17016 89
imp 390 17017
imp 17018 89
imp 17019 119
imp 17012 17020
all 17021
all 17022
all 17023
spec 404 127 2410
spec 17024 17 17025
spec 17005 429 17026
spec 16989 423 17027
spec 16959 1 17028
* 2488 321
s 17030
= 7335 17031
imp 17032 89
all 17033
imp 17034 89
* 1 17031
+ 17036 429
= 423 17037
imp 17038 89
all 17039
imp 17040 89
imp 17041 89
imp 17035 17042
imp 17043 89
= 16930 2488
imp 17045 89
all 17046
imp 17047 89
+ 2526 1
= 17049 2526
imp 17050 89
all 17051
imp 17052 89
* 2526 423
s 17054
= 7 17055
imp 17056 89
all 17057
imp 17058 89
* 1 17055
+ 17060 5
= 429 17061
imp 17062 89
all 17063
imp 17064 89
imp 17065 89
imp 17059 17066
imp 17067 89
imp 17068 16957
imp 17053 17069
spec 16618 429 2410
spec 17070 423 17071
spec 107 2535 2410
mp 17048 17072 17073
mp 17044 17074 2410
mp 16929 17029 17075
= 184 727
imp 17077 89
all 17078
imp 17079 89
* 1 727
+ 17081 17
= 321 17082
imp 17083 89
all 17084
imp 17085 89
imp 17086 89
imp 17080 17087
imp 17088 89
subst 17089 5 429 2410 2410
mp 16917 17076 17090
subst 16902 423 1 17091 2410
subst 16886 429 5 16887 17092
mp 1109 2410 17093
intro 17094
mp 16560 16868 17095
intro 17096
dne 17097
intro 17098
intro 17099
gen 17100
gen 17101
mp 15787 2410 17102
mp 16331 17103 2410
intro 17104
mp 16334 16558 17105
intro 17106
mp 16337 16515 17107
intro 17108
mp 16513 16514 17109
intro 17110
intro 17111
mp 16360 2410 2410
intro 17113
intro 17114
mp 16362 2410 17115
intro 17116
dne 17117
mp 16360 17112 17118
intro 17119
mp 16331 2410 2410
intro 17121
intro 17122
mp 16362 2410 17123
intro 17124
dne 17125
mp 16331 17120 17126
intro 17127
mp 16363 17128 2410
mp 16472 2410 17129
intro 17130
gen 17131
mp 16365 2410 17132
intro 17133
dne 17134
mp 16434 2410 17135
intro 17136
gen 17137
mp 16368 16407 17138
intro 17139
dne 17140
intro 17141
mp 889 2410 2410
intro 17143
intro 17144
mp 971 2410 17145
intro 17146
dne 17147
mp 889 17142 17148
intro 17149
mp 969 2410 2410
intro 17151
intro 17152
mp 971 2410 17153
intro 17154
dne 17155
mp 969 17150 17156
intro 17157
mp 972 2410 2410
intro 17159
intro 17160
mp 974 2410 17161
intro 17162
dne 17163
mp 972 17158 17164
intro 17165
mp 974 2410 16177
intro 17167
dne 17168
mp 422 17166 17169
intro 17170
mp 975 17171 2410
mp 16343 2410 17172
intro 17173
gen 17174
mp 977 2410 17175
intro 17176
dne 17177
mp 16317 2410 17178
intro 17179
gen 17180
mp 980 2410 17181
intro 17182
dne 17183
intro 17184
gen 17185
gen 17186
gen 17187
mp 1012 16291 17188
intro 17189
* 258 429
s 17191
= 7 17192
imp 17193 89
all 17194
imp 17195 89
* 1 17192
+ 17197 5
= 486 17198
imp 17199 89
all 17200
imp 17201 89
imp 17202 89
imp 17196 17203
imp 17204 89
imp 17205 89
all 17206
imp 941 89
all 17208
imp 17209 89
= 3783 293
imp 17211 89
all 17212
imp 17213 89
imp 17214 89
imp 282 17215
imp 17216 89
imp 17217 89
all 17218
imp 17219 89
all 17220
spec 310 423 2410
spec 17221 321 17222
spec 17210 5 17223
= 184 17192
imp 17225 89
all 17226
imp 17227 89
+ 17197 17
= 486 17229
imp 17230 89
all 17231
imp 17232 89
imp 17233 89
imp 17228 17234
imp 17235 89
* 319 486
s 17237
= 7 17238
imp 17239 89
all 17240
imp 17241 89
* 1 17238
+ 17243 5
= 932 17244
imp 17245 89
all 17246
imp 17247 89
imp 17248 89
imp 17242 17249
imp 17250 89
= 184 686
imp 17252 89
all 17253
imp 17254 89
* 1 686
+ 17256 17
= 423 17257
imp 17258 89
all 17259
imp 17260 89
imp 17261 89
imp 17255 17262
imp 17263 89
= 7 686
imp 17265 89
all 17266
imp 17267 89
+ 17256 5
= 423 17269
imp 17270 89
all 17271
imp 17272 89
imp 17273 89
imp 17268 17274
imp 17275 89
* 319 423
s 17277
= 184 17278
imp 17279 89
all 17280
imp 17281 89
* 1 17278
+ 17283 17
= 429 17284
imp 17285 89
all 17286
imp 17287 89
imp 17288 89
imp 17282 17289
imp 17290 89
= 7 17278
imp 17292 89
all 17293
imp 17294 89
+ 17283 5
= 429 17296
imp 17297 89
all 17298
imp 17299 89
imp 17300 89
imp 17295 17301
imp 17302 89
imp 17303 119
imp 17291 17304
* 322 429
s 17306
= 184 17307
imp 17308 89
all 17309
imp 17310 89
* 1 17307
+ 17312 17
= 486 17313
imp 17314 89
all 17315
imp 17316 89
imp 17317 89
imp 17311 17318
imp 17319 89
= 7 17307
imp 17321 89
all 17322
imp 17323 89
+ 17312 5
= 486 17325
imp 17326 89
all 17327
imp 17328 89
imp 17329 89
imp 17324 17330
imp 17331 89
imp 17332 119
imp 17320 17333
all 17334
* 258 486
s 17336
= 184 17337
imp 17338 89
all 17339
imp 17340 89
* 1 17337
+ 17342 17
= 932 17343
imp 17344 89
all 17345
imp 17346 89
imp 17347 89
imp 17341 17348
imp 17349 89
= 7 17337
imp 17351 89
all 17352
imp 17353 89
+ 17342 5
= 932 17355
imp 17356 89
all 17357
imp 17358 89
imp 17359 89
imp 17354 17360
imp 17361 89
imp 17362 119
imp 17350 17363
all 17364
all 17365
= 3783 379
imp 17367 89
all 17368
imp 17369 89
imp 17370 89
imp 377 17371
imp 17372 89
= 3783 391
imp 17374 89
all 17375
imp 17376 89
imp 17377 89
imp 390 17378
imp 17379 89
imp 17380 119
imp 17373 17381
all 17382
all 17383
all 17384
spec 404 321 2410
spec 17385 142 17386
spec 17366 17 17387
spec 17335 1 17388
spec 17305 5 17389
imp 17251 17303
imp 3684 17391
imp 893 16716
all 17393
spec 17394 17 2410
spec 17392 1 17395
mp 3357 17396 2410
mp 17205 17397 2410
mp 17276 17390 17398
mp 17264 17399 2410
subst 17251 1 5 17400 2410
mp 17236 2410 17401
intro 17402
gen 17403
mp 17207 17224 17404
intro 17405
dne 17406
intro 17407
intro 17408
intro 17409
gen 17410
gen 17411
gen 17412
gen 17413
gen 17414
gen 17415
gen 17416
mp 966 17190 17417
intro 17418
imp 670 631
imp 250 17420
all 17421
= 4748 5
imp 17423 89
all 17424
imp 17425 89
imp 17426 89
imp 17422 17427
imp 17428 89
imp 17429 89
imp 250 17430
imp 17431 89
imp 17432 89
all 17433
+ 423 127
+ 17435 1
= 17436 5
imp 17437 89
all 17438
imp 17439 89
imp 17440 89
imp 634 17441
imp 17442 89
imp 17443 89
imp 250 17444
imp 17445 89
imp 17446 89
all 17447
imp 17448 89
spec 644 128 2410
spec 17449 5 17450
imp 941 300
imp 485 17452
all 17453
all 17454
imp 17455 89
imp 1076 17456
imp 17457 89
imp 17458 89
all 17459
imp 17460 89
imp 17461 89
all 17462
imp 17463 89
imp 908 861
imp 893 17465
all 17466
all 17467
imp 17468 89
all 17469
= 8 321
imp 17471 89
all 17472
imp 17473 89
imp 17474 631
imp 250 17475
all 17476
imp 941 861
imp 485 17478
all 17479
all 17480
imp 17481 89
all 17482
imp 17483 89
imp 7235 17484
imp 17477 17485
imp 250 17486
= 8474 5
imp 17488 89
all 17489
imp 17490 89
imp 16715 861
imp 798 17492
all 17493
all 17494
imp 17495 89
all 17496
imp 17497 89
imp 17491 17498
imp 634 17499
imp 250 17500
all 17501
= 8529 5
imp 17503 89
all 17504
imp 17505 89
= 7291 806
imp 17507 89
all 17508
imp 17509 89
imp 17510 89
imp 804 17511
imp 17512 89
imp 17513 861
imp 798 17514
all 17515
all 17516
imp 17517 89
all 17518
imp 17519 89
imp 17506 17520
imp 634 17521
imp 250 17522
all 17523
all 17524
spec 874 142 2410
spec 17525 127 17526
spec 17502 17 17527
spec 17487 1 17528
mp 250 17529 2410
mp 17422 17530 2410
= 3081 4747
imp 17532 89
all 17533
imp 17534 89
= 4756 17435
imp 17536 89
all 17537
imp 17538 89
imp 17440 7235
imp 17539 17540
= 8474 17
imp 17542 89
all 17543
imp 17544 89
imp 123 17491
imp 17545 17546
all 17547
spec 140 142 2410
spec 17548 4736 17549
spec 17541 1 17550
= 4736 4736
spec 17533 5 2410
refl 4736
law 17554
mp 17552 17553 17555
intro 17556
mp 17535 17551 17557
mp 17426 17558 2410
mp 3085 17531 17559
= 2497 1180
imp 17561 89
all 17562
imp 17563 89
+ 1185 321
= 17 17565
imp 17566 89
all 17567
imp 17568 89
imp 17569 89
imp 17564 17570
imp 17571 89
imp 16715 300
imp 1175 17573
all 17574
all 17575
imp 17576 89
imp 17572 17577
imp 17578 89
imp 17579 89
all 17580
imp 17581 89
imp 17582 89
all 17583
imp 17584 89
s 10306
= 320 17586
imp 17587 89
all 17588
imp 17589 89
* 1 17586
+ 17591 142
= 5 17592
imp 17593 89
all 17594
imp 17595 89
imp 17596 89
imp 17590 17597
imp 17598 89
= 142 16349
imp 17600 89
all 17601
imp 17602 89
imp 17603 89
imp 16347 17604
imp 17605 89
= 127 16349
imp 17607 89
all 17608
imp 17609 89
imp 17610 89
imp 16347 17611
imp 17612 89
imp 17606 17613
imp 485 17614
all 17615
all 17616
imp 17617 89
imp 17599 17618
imp 17619 89
imp 17620 89
all 17621
imp 17474 718
imp 250 17623
all 17624
imp 7239 784
imp 250 17626
all 17627
* 424 142
s 17629
= 184 17630
imp 17631 89
all 17632
imp 17633 89
* 1 17630
+ 17635 17
= 5 17636
imp 17637 89
all 17638
imp 17639 89
imp 17640 89
imp 17634 17641
imp 17642 89
= 321 806
imp 17644 89
all 17645
imp 17646 89
imp 17647 89
imp 804 17648
imp 17649 89
imp 17650 820
imp 1175 17651
all 17652
all 17653
imp 17654 89
imp 17643 17655
imp 17656 89
imp 17657 89
all 17658
imp 17659 89
imp 627 17660
imp 17628 17661
imp 780 17662
imp 627 674
imp 250 17664
all 17665
= 5 17257
imp 17667 89
all 17668
imp 17669 89
imp 17670 89
imp 17255 17671
imp 17672 89
= 423 901
imp 17674 89
all 17675
imp 17676 89
imp 17677 89
imp 899 17678
imp 17679 89
= 127 901
imp 17681 89
all 17682
imp 17683 89
imp 17684 89
imp 899 17685
imp 17686 89
imp 17680 17687
imp 798 17688
all 17689
all 17690
imp 17691 89
imp 17673 17692
imp 17693 89
imp 17694 89
all 17695
imp 17696 89
imp 670 17697
imp 17666 17698
imp 666 17699
all 17700
spec 836 1 2410
spec 835 5 17702
spec 17701 127 17703
spec 17663 17 17704
mp 599 17705 2410
mp 17625 17706 2410
= 17436 17
imp 17708 89
all 17709
imp 17710 89
= 128 17435
imp 17712 89
all 17713
imp 17714 89
+ 429 142
= 143 17716
imp 17717 89
all 17718
imp 17719 89
+ 17716 1
= 17721 5
imp 17722 89
all 17723
imp 17724 89
imp 17725 846
imp 17720 17726
imp 123 3085
imp 8764 17728
all 17729
spec 140 17 2410
spec 17730 4747 17731
spec 17727 5 17732
= 4630 4747
spec 17713 321 2410
spec 4527 321 4528
mp 17734 17735 17736
intro 17737
mp 17715 17733 17738
mp 17711 17739 2410
mp 132 17707 17740
= 3710 14086
imp 17742 89
all 17743
imp 17744 89
+ 14091 423
= 17 17746
imp 17747 89
all 17748
imp 17749 89
imp 17750 89
imp 17745 17751
imp 17752 89
imp 16738 300
imp 14065 17754
all 17755
all 17756
imp 17757 89
imp 17753 17758
imp 17759 89
imp 17760 89
all 17761
imp 17762 89
imp 17763 89
all 17764
imp 17765 89
spec 17764 1 2410
imp 941 17613
imp 485 17768
all 17769
all 17770
imp 17771 89
imp 17599 17772
imp 17773 89
spec 17580 17 2410
mp 17599 2410 2410
= 321 16637
imp 17777 89
all 17778
imp 17779 89
imp 17780 89
imp 16635 17781
imp 17782 89
= 142 16637
imp 17784 89
all 17785
imp 17786 89
imp 17787 89
imp 16635 17788
imp 17789 89
imp 17783 17790
imp 3736 17791
= 321 901
imp 17793 89
all 17794
imp 17795 89
imp 17796 89
imp 899 17797
imp 17798 89
imp 17680 17799
imp 14065 17800
all 17801
spec 17802 5 2410
spec 17792 1 17803
mp 485 17804 2410
* 258 932
s 17806
= 7 17807
imp 17808 89
all 17809
imp 17810 89
* 1 17807
+ 17812 5
= 3783 17813
imp 17814 89
all 17815
imp 17816 89
imp 17817 89
imp 17811 17818
imp 17819 89
imp 17820 17783
imp 3736 17821
imp 16738 17680
imp 14065 17823
all 17824
spec 17825 5 2410
spec 17822 1 17826
mp 485 17827 2410
mp 941 17828 2410
mp 17606 17805 17829
intro 17830
intro 17831
gen 17832
gen 17833
mp 17771 17776 17834
intro 17835
mp 17774 17775 17836
intro 17837
mp 17582 17767 17838
intro 17839
intro 17840
mp 17617 2410 2410
intro 17842
intro 17843
mp 17619 2410 17844
intro 17845
dne 17846
mp 17617 17841 17847
intro 17848
intro 17776
intro 17850
mp 17619 2410 17851
intro 17852
dne 17853
mp 17599 17849 17854
intro 17855
mp 17620 17856 2410
mp 17766 2410 17857
intro 17858
gen 17859
mp 17622 17741 17860
intro 17861
dne 17862
mp 17585 2410 17863
intro 17864
gen 17865
mp 17470 17560 17866
intro 17867
dne 17868
intro 17869
mp 17426 2410 2410
intro 17871
intro 17872
mp 17428 2410 17873
intro 17874
dne 17875
mp 17426 17870 17876
intro 17877
mp 17422 2410 2410
intro 17879
intro 17880
mp 17428 2410 17881
intro 17882
dne 17883
mp 17422 17878 17884
intro 17885
mp 17429 2410 2410
intro 17887
intro 17888
mp 17431 2410 17889
intro 17890
dne 17891
mp 17429 17886 17892
intro 17893
mp 250 2410 2410
intro 17895
intro 17896
mp 17431 2410 17897
intro 17898
dne 17899
mp 250 17894 17900
intro 17901
mp 17432 17902 2410
mp 17464 2410 17903
intro 17904
gen 17905
mp 17434 17451 17906
intro 17907
dne 17908
gen 17909
gen 17910
gen 17911
gen 17912
mp 925 17419 17913
intro 17914
imp 908 17613
imp 1954 17916
all 17917
all 17918
imp 17919 89
all 17920
imp 17921 89
imp 627 17922
all 17923
spec 17923 5 2410
mp 6405 17925 6427
intro 17926
= 184 319
imp 17928 89
all 17929
imp 17930 89
imp 17931 17916
all 17932
all 17933
imp 17934 89
all 17935
imp 17936 89
imp 725 17937
imp 17923 17938
all 17939
imp 563 862
all 17941
all 17942
imp 17943 89
all 17944
imp 17945 89
imp 11436 17946
ind 17923
= 0 293
imp 17949 89
all 17950
imp 17951 89
imp 17952 89
imp 282 17953
imp 17954 89
imp 16356 17955
imp 563 17956
all 17957
all 17958
spec 17944 0 2410
= 453 0
imp 17961 89
all 17962
imp 17963 89
imp 112 4506
imp 17964 17965
spec 4519 0 4520
spec 17966 5 17967
mp 563 17968 2410
mp 11436 17969 11499
mp 4607 4608 17970
intro 17971
dne 17972
intro 17973
intro 17974
gen 17975
gen 17976
mp 17959 17960 17977
intro 17978
intro 17979
mp 17947 17948 17980
mp 627 2410 2410
imp 941 820
imp 11299 17983
all 17984
all 17985
imp 17986 89
all 17987
imp 17988 89
imp 16644 89
all 17990
imp 908 89
all 17992
imp 17993 89
= 932 293
imp 17995 89
all 17996
imp 17997 89
imp 17998 89
imp 282 17999
imp 18000 89
imp 18001 89
all 18002
imp 18003 89
all 18004
spec 310 321 2410
spec 18005 142 18006
spec 17994 5 18007
imp 16715 17687
imp 428 18009
all 18010
all 18011
imp 18012 89
all 18013
imp 18014 89
* 319 321
s 18016
= 184 18017
imp 18018 89
all 18019
imp 18020 89
* 1 18017
+ 18022 17
= 5 18023
imp 18024 89
all 18025
imp 18026 89
imp 18027 89
imp 18021 18028
imp 18029 89
imp 17799 17687
imp 893 18031
all 18032
all 18033
imp 18034 89
imp 18030 18035
imp 18036 89
imp 18037 89
all 18038
imp 17474 2021
imp 250 18040
all 18041
* 322 423
s 18043
= 184 18044
imp 18045 89
all 18046
imp 18047 89
* 1 18044
+ 18049 17
= 5 18050
imp 18051 89
all 18052
imp 18053 89
imp 18054 89
imp 18048 18055
imp 18056 89
= 423 934
imp 18058 89
all 18059
imp 18060 89
imp 18061 89
imp 931 18062
imp 18063 89
= 127 934
imp 18065 89
all 18066
imp 18067 89
imp 18068 89
imp 931 18069
imp 18070 89
imp 18064 18071
imp 485 18072
all 18073
all 18074
imp 18075 89
imp 18057 18076
imp 18077 89
imp 18078 89
all 18079
imp 18080 89
imp 17474 18081
imp 18042 18082
imp 1236 18083
imp 627 6000
imp 250 18085
all 18086
= 5 17229
imp 18088 89
all 18089
imp 18090 89
imp 18091 89
imp 17228 18092
imp 18093 89
= 429 16708
imp 18095 89
all 18096
imp 18097 89
imp 18098 89
imp 16706 18099
imp 18100 89
= 127 16708
imp 18102 89
all 18103
imp 18104 89
imp 18105 89
imp 16706 18106
imp 18107 89
imp 18101 18108
imp 798 18109
all 18110
all 18111
imp 18112 89
imp 18094 18113
imp 18114 89
imp 18115 89
all 18116
imp 18117 89
imp 7239 18118
imp 18087 18119
imp 3434 18120
all 18121
= 486 806
imp 18123 89
all 18124
imp 18125 89
imp 18126 89
imp 804 18127
imp 18128 89
imp 18129 820
imp 798 18130
all 18131
all 18132
imp 18133 89
imp 794 18134
imp 18135 89
imp 18136 89
all 18137
imp 18138 89
imp 627 18139
imp 787 18140
imp 780 18141
all 18142
all 18143
spec 836 5 2410
spec 18144 127 18145
spec 18122 17 18146
spec 18084 1 18147
mp 666 18148 2410
= 8 429
imp 18150 89
all 18151
imp 18152 89
imp 18153 2021
imp 250 18154
spec 18155 1 2410
mp 250 18156 2410
= 143 423
imp 18158 89
all 18159
imp 18160 89
imp 3085 123
imp 6507 18162
spec 140 1 2410
spec 139 127 18164
spec 18163 321 18165
mp 670 18166 2410
mp 18161 18167 2410
mp 7239 18157 18168
intro 18169
intro 18170
gen 18171
mp 677 18149 18172
= 8474 142
imp 18174 89
all 18175
imp 18176 89
imp 17506 123
imp 16855 18178
spec 139 423 18164
spec 18179 127 18180
* 319 429
s 18182
= 7 18183
imp 18184 89
all 18185
imp 18186 89
* 1 18183
+ 18188 5
= 486 18189
imp 18190 89
all 18191
imp 18192 89
imp 18193 89
imp 18187 18194
imp 18195 89
= 8 486
imp 18197 89
all 18198
imp 18199 89
imp 18196 18200
= 8 932
imp 18202 89
all 18203
imp 18204 89
imp 941 18205
all 18206
= 8 3783
imp 18208 89
all 18209
imp 18210 89
imp 17217 18211
all 18212
all 18213
spec 841 423 2410
spec 18214 321 18215
spec 18207 17 18216
spec 18201 1 18217
mp 16644 18218 2410
mp 18153 18181 18219
mp 18177 18220 2410
mp 670 18173 18221
imp 16738 18071
imp 5373 18223
all 18224
all 18225
imp 18226 89
all 18227
imp 18228 89
spec 18227 1 2410
imp 3386 89
= 453 429
imp 18232 89
all 18233
imp 18234 89
= 423 17355
imp 18236 89
all 18237
imp 18238 89
imp 18239 89
imp 17354 18240
imp 18241 89
= 142 17355
imp 18243 89
all 18244
imp 18245 89
imp 18246 89
imp 17354 18247
imp 18248 89
imp 18242 18249
imp 18235 18250
= 321 16708
imp 18252 89
all 18253
imp 18254 89
imp 18255 89
imp 16706 18256
imp 18257 89
imp 18101 18258
imp 1175 18259
all 18260
spec 18261 5 2410
spec 18251 1 18262
mp 893 18263 2410
* 258 3783
s 18265
= 7 18266
imp 18267 89
all 18268
imp 18269 89
* 1 18266
+ 18271 5
= 7291 18272
imp 18273 89
all 18274
imp 18275 89
imp 18276 89
imp 18270 18277
imp 18278 89
imp 18279 18242
imp 18235 18280
imp 16762 18101
imp 1175 18282
all 18283
spec 18284 5 2410
spec 18281 1 18285
mp 893 18286 2410
mp 16715 18287 2410
mp 17799 18264 18288
intro 18289
spec 16857 321 16858
spec 16860 321 16861
mp 428 18292 2410
mp 6512 18291 18293
mp 18231 18294 2410
mp 893 18290 18295
mp 17687 2410 18296
intro 18297
* 6 486
s 18299
= 184 18300
imp 18301 89
all 18302
imp 18303 89
* 1 18300
+ 18305 17
= 142 18306
imp 18307 89
all 18308
imp 18309 89
imp 18310 89
imp 18304 18311
imp 18312 89
subst 1459 5 321 2410 2594
* 424 932
s 18315
= 7 18316
imp 18317 89
all 18318
imp 18319 89
* 1 18316
+ 18321 5
= 3783 18322
imp 18323 89
all 18324
imp 18325 89
imp 18326 89
imp 18320 18327
imp 18328 89
* 2535 486
s 18330
= 7 18331
imp 18332 89
all 18333
imp 18334 89
* 1 18331
+ 18336 5
= 142 18337
imp 18338 89
all 18339
imp 18340 89
imp 18341 89
imp 18335 18342
imp 18343 89
= 320 18316
imp 18345 89
all 18346
imp 18347 89
+ 18321 142
= 3783 18349
imp 18350 89
all 18351
imp 18352 89
imp 18353 89
imp 18348 18354
imp 18355 89
* 2535 3783
s 18357
= 2497 18358
imp 18359 89
all 18360
imp 18361 89
* 1 18358
+ 18363 321
= 7291 18364
imp 18365 89
all 18366
imp 18367 89
imp 18368 89
imp 18362 18369
imp 18370 89
= 7 18358
imp 18372 89
all 18373
imp 18374 89
+ 18363 5
= 7291 18376
imp 18377 89
all 18378
imp 18379 89
imp 18380 89
imp 18375 18381
imp 18382 89
imp 18383 3104
imp 18371 18384
* 2488 7291
s 18386
= 184 18387
imp 18388 89
all 18389
imp 18390 89
* 1 18387
+ 18392 17
= 14222 18393
imp 18394 89
all 18395
imp 18396 89
imp 18397 89
imp 18391 18398
imp 18399 89
= 7 18387
imp 18401 89
all 18402
imp 18403 89
+ 18392 5
= 14222 18405
imp 18406 89
all 18407
imp 18408 89
imp 18409 89
imp 18404 18410
imp 18411 89
imp 18412 119
imp 18400 18413
all 18414
* 258 14222
s 18416
= 184 18417
imp 18418 89
all 18419
imp 18420 89
* 1 18417
+ 18422 17
= 14288 18423
imp 18424 89
all 18425
imp 18426 89
imp 18427 89
imp 18421 18428
imp 18429 89
= 7 18417
imp 18431 89
all 18432
imp 18433 89
+ 18422 5
= 14288 18435
imp 18436 89
all 18437
imp 18438 89
imp 18439 89
imp 18434 18440
imp 18441 89
imp 18442 119
imp 18430 18443
all 18444
all 18445
= 14679 379
imp 18447 89
all 18448
imp 18449 89
imp 18450 89
imp 377 18451
imp 18452 89
= 14679 391
imp 18454 89
all 18455
imp 18456 89
imp 18457 89
imp 390 18458
imp 18459 89
imp 18460 119
imp 18453 18461
all 18462
all 18463
all 18464
spec 404 932 2410
spec 18465 486 18466
spec 18446 321 18467
spec 18415 127 18468
spec 18385 1 18469
mp 18356 18470 2410
mp 18329 18471 2410
subst 18344 127 1 18472 2410
intro 18473
* 6 3783
s 18475
= 184 18476
imp 18477 89
all 18478
imp 18479 89
* 1 18476
+ 18481 17
= 7291 18482
imp 18483 89
all 18484
imp 18485 89
imp 18486 89
imp 18480 18487
imp 18488 89
refl 321
law 18490
subst 6926 321 5 18314 18491
subst 18489 5 321 18492 2410
mp 18329 18474 18493
subst 18313 321 5 18314 18494
mp 17687 2410 18495
intro 18496
mp 18231 18298 18497
intro 18498
dne 18499
intro 18500
intro 18501
gen 18502
gen 18503
mp 18012 18230 18504
intro 18505
intro 18506
mp 18034 2410 2410
intro 18508
intro 18509
mp 18036 2410 18510
intro 18511
dne 18512
mp 18034 18507 18513
intro 18514
mp 18030 2410 2410
intro 18516
intro 18517
mp 18036 2410 18518
intro 18519
dne 18520
mp 18030 18515 18521
intro 18522
mp 18037 18523 2410
mp 18229 2410 18524
intro 18525
gen 18526
mp 18039 18222 18527
intro 18528
dne 18529
mp 18015 2410 18530
intro 18531
gen 18532
mp 17991 18008 18533
intro 18534
dne 18535
mp 17989 2410 18536
intro 18537
gen 18538
mp 17921 17982 18539
intro 18540
dne 18541
intro 18542
imp 201 123
imp 4662 18544
spec 139 208 18164
spec 18545 17 18546
spec 117 1 2410
mp 117 18547 18548
mp 725 18549 2410
mp 627 18543 18550
intro 18551
intro 18552
gen 18553
mp 17940 17981 18554
mp 17924 17927 18555
intro 18556
intro 18557
intro 18558
gen 18559
gen 18560
gen 18561
gen 18562
mp 875 17915 18563
intro 18564
mp 297 2410 2410
intro 18566
intro 18567
mp 299 2410 18568
intro 18569
dne 18570
+ 5 292
= 18572 142
spec 6505 292 2410
* 5 373
+ 17 18575
= 18576 1
subst 3160 142 293 2410 7369
spec 4524 292 6959
subst 18577 293 142 18578 18579
mp 18573 18574 18580
intro 18581
mp 6507 2410 18582
intro 18583
gen 18584
mp 296 18571 18585
intro 18586
dne 18587
intro 18588
gen 18589
gen 18590
gen 18591
gen 18592
mp 842 18565 18593
intro 18594
s 7315
* 18596 1
* 18017 17
s 18598
= 18597 18599
imp 18600 89
all 18601
imp 18602 89
imp 1257 18603
all 18604
imp 18605 89
all 18606
imp 219 674
imp 250 18608
all 18609
* 6 423
s 18611
* 18612 1
* 16631 17
s 18614
= 18613 18615
imp 18616 89
all 18617
imp 18618 89
imp 725 18619
all 18620
imp 18621 89
all 18622
imp 18623 89
imp 18610 18624
imp 666 18625
spec 742 17 2410
spec 18626 5 18627
mp 780 18628 2410
mp 787 18629 2410
= 453 18017
imp 18631 89
all 18632
imp 18633 89
+ 18022 127
= 5 18635
imp 18636 89
all 18637
imp 18638 89
imp 18639 89
imp 18634 18640
imp 18641 89
imp 908 17687
imp 893 18643
all 18644
all 18645
imp 18646 89
imp 18642 18647
imp 18648 89
imp 18649 89
all 18650
imp 18651 89
* 373 5
s 18653
* 372 321
+ 18655 17
* 18654 18656
+ 321 18657
= 18658 379
imp 18659 89
all 18660
imp 18661 89
imp 18662 89
imp 377 18663
imp 18664 89
* 18044 127
s 18666
* 18043 429
+ 18668 142
* 18667 18669
+ 429 18670
= 18671 806
imp 18672 89
all 18673
imp 18674 89
imp 18675 89
imp 804 18676
imp 18677 89
imp 813 18678
imp 798 18679
all 18680
all 18681
imp 18682 89
imp 18665 18683
imp 18684 89
s 283
* 277 142
+ 18687 5
* 18686 18688
+ 142 18689
spec 18650 18690 2410
= 25 372
imp 18692 89
all 18693
imp 18694 89
spec 9534 277 9535
= 143 372
imp 18697 89
all 18698
imp 18699 89
imp 3085 136
imp 7227 18701
spec 4675 127 4676
spec 18702 277 18703
mp 6421 18704 2410
+ 16536 1
= 18706 372
imp 18707 89
all 18708
imp 18709 89
= 143 16536
imp 18711 89
all 18712
imp 18713 89
* 51 321
= 3081 18715
imp 18716 89
all 18717
imp 18718 89
+ 18715 1
= 18720 5
imp 18721 89
all 18722
imp 18723 89
imp 18724 3085
imp 18719 18725
= 4756 17
imp 18727 89
all 18728
imp 18729 89
imp 123 7235
imp 18730 18731
all 18732
spec 140 127 2410
spec 18733 10243 18734
spec 18726 277 18735
= 127 10243
spec 3105 10243 3106
= 1 16536
spec 56 127 2410
refl 10243
law 18741
subst 18739 10243 127 18740 18742
mp 18737 18738 18743
mp 18714 18736 18744
= 18720 327
imp 18746 89
all 18747
imp 18748 89
imp 3085 18749
imp 7183 18750
= 246 322
imp 18752 89
all 18753
imp 18754 89
+ 10205 1
= 18756 506
imp 18757 89
all 18758
imp 18759 89
imp 123 18760
imp 18755 18761
all 18762
= 18756 163
imp 18764 89
all 18765
imp 18766 89
imp 123 18767
imp 780 18768
all 18769
all 18770
spec 172 51 2410
spec 18771 183 18772
spec 18763 127 18773
spec 18751 127 18774
spec 256 17 2410
mp 7179 18775 18776
spec 107 127 2410
mp 4735 18777 18778
mp 18710 18745 18779
mp 18700 18705 18780
mp 18695 18696 18781
mp 377 2410 18782
* 1 18688
+ 18784 142
* 18785 278
+ 18786 5
= 18690 18787
spec 18660 18785 2410
s 757
* 18790 18656
+ 321 18791
* 1 18656
+ 18793 321
* 18794 373
+ 18795 17
= 18792 18796
* 18017 1
s 18798
* 18016 423
+ 18800 5
* 18799 18801
+ 423 18802
* 1 18801
+ 18804 423
* 18805 18017
+ 18806 5
= 18803 18807
all 18808
* 18044 1
s 18810
* 18043 17
+ 18812 5
* 18811 18813
+ 17 18814
* 1 18813
+ 18816 17
* 18817 18044
+ 18818 5
= 18815 18819
all 18820
all 18821
spec 755 277 2410
spec 18822 142 18823
spec 18809 5 18824
spec 18797 1 18825
mp 18788 18789 18826
intro 18827
mp 18662 18783 18828
intro 18829
mp 18665 2410 18830
* 800 1
= 18832 18670
imp 18833 89
all 18834
imp 18835 89
* 17192 1
= 18837 5
imp 18838 89
all 18839
imp 18840 89
+ 486 5
= 18842 17229
imp 18843 89
all 18844
imp 18845 89
imp 18846 89
imp 17228 18847
imp 18848 89
imp 18841 18849
imp 17236 18850
+ 18800 127
* 18599 18852
= 184 17238
imp 18854 89
all 18855
imp 18856 89
+ 17243 17
= 932 18858
imp 18859 89
all 18860
imp 18861 89
imp 18862 89
imp 18857 18863
imp 18864 89
* 17238 1
= 18866 5
imp 18867 89
all 18868
imp 18869 89
+ 932 5
= 18871 18858
imp 18872 89
all 18873
imp 18874 89
imp 18875 89
imp 18857 18876
imp 18877 89
imp 18870 18878
imp 18865 18879
all 18880
= 184 17807
imp 18882 89
all 18883
imp 18884 89
+ 17812 17
= 3783 18886
imp 18887 89
all 18888
imp 18889 89
imp 18890 89
imp 18885 18891
imp 18892 89
* 17807 1
= 18894 5
imp 18895 89
all 18896
imp 18897 89
+ 3783 5
= 18899 18886
imp 18900 89
all 18901
imp 18902 89
imp 18903 89
imp 18885 18904
imp 18905 89
imp 18898 18906
imp 18893 18907
all 18908
all 18909
= 7291 379
imp 18911 89
all 18912
imp 18913 89
imp 18914 89
imp 377 18915
imp 18916 89
+ 7291 5
= 18918 379
imp 18919 89
all 18920
imp 18921 89
imp 18922 89
imp 377 18923
imp 18924 89
imp 761 18925
imp 18917 18926
all 18927
all 18928
all 18929
spec 775 423 2410
spec 18930 321 18931
spec 18910 5 18932
spec 18881 1 18933
spec 18851 18853 18934
mp 813 18935 2410
= 18832 18667
imp 18937 89
all 18938
imp 18939 89
* 424 429
s 18941
* 18942 142
s 18943
= 18837 18944
imp 18945 89
all 18946
imp 18947 89
* 18944 5
= 18837 18949
imp 18950 89
all 18951
imp 18952 89
imp 18948 18953
= 18866 17
imp 18955 89
all 18956
imp 18957 89
= 18866 69
imp 18959 89
all 18960
imp 18961 89
imp 18958 18962
all 18963
spec 619 18596 2410
spec 18964 18599 18965
spec 18954 18852 18966
* 6 429
s 18968
* 18969 1
= 18970 18944
imp 18971 89
all 18972
imp 18973 89
imp 3451 18974
spec 18975 5 2410
mp 798 18976 2410
mp 18940 18967 18977
mp 18836 18936 18978
intro 18979
intro 18980
gen 18981
gen 18982
mp 18682 18831 18983
intro 18984
mp 18685 18691 18985
intro 18986
mp 18652 2410 18987
intro 18988
gen 18989
mp 18607 18630 18990
intro 18991
dne 18992
intro 18993
intro 18994
intro 18995
gen 18996
gen 18997
gen 18998
gen 18999
mp 837 18595 19000
intro 19001
mp 377 2410 2410
intro 19003
intro 19004
mp 385 2410 19005
intro 19006
dne 19007
mp 377 2410 19008
mp 383 2410 2410
intro 19010
intro 19011
mp 385 2410 19012
intro 19013
dne 19014
= 4761 18635
imp 19016 89
all 19017
imp 19018 89
= 18798 17
imp 19020 89
all 19021
+ 429 127
+ 18049 142
= 19023 19024
imp 19025 89
all 19026
imp 19027 89
* 8 18017
+ 19029 127
= 4761 19030
spec 19026 8 2410
* 18 18044
+ 19033 142
= 4526 19034
* 5 18017
+ 19036 127
= 1 429
refl 423
law 19039
subst 19038 423 19037 2410 19040
* 17 18044
+ 19042 142
+ 19043 1
= 19044 19034
* 18044 5
= 1 19046
refl 18798
law 19048
subst 19047 18798 17 2410 19049
subst 1275 17 18798 19050 8731
+ 19043 19046
= 19052 1
* 1 5910
* 5 5910
+ 564 127
+ 19055 19056
+ 5 19057
+ 5068 19058
+ 19054 19059
+ 1 19060
= 1 19034
= 19034 1
+ 19055 564
+ 5 19064
+ 5068 19065
+ 19054 19066
+ 1 19067
+ 19068 127
* 5 5976
* 17 5976
+ 19071 5142
+ 17 19072
+ 1018 19073
+ 19070 19074
+ 5 19075
+ 19076 142
= 19077 1
+ 19067 127
+ 1 19079
+ 19075 142
+ 5 19081
= 19082 8
= 19081 1
+ 19066 127
+ 19054 19085
+ 19074 142
+ 19070 19087
+ 19070 1
= 19088 19089
= 19087 1
+ 19065 127
+ 5068 19092
+ 19073 142
+ 1018 19094
= 19095 5078
= 19094 1
+ 19064 127
+ 5 19098
+ 19072 142
+ 17 19100
= 19101 25
+ 19072 1
+ 19071 5143
= 19103 19104
* 423 429
* 127 19106
+ 19107 5
+ 19108 1
+ 19107 8
= 19109 19110
all 19111
spec 23 19055 2410
spec 19112 564 19113
spec 19105 127 19114
refl 19099
law 19116
subst 19102 19098 19057 19115 19117
+ 19073 1
+ 17 19103
= 19119 19120
+ 127 8
= 174 19122
all 19123
spec 23 5 2410
spec 19124 19064 19125
spec 19121 127 19126
subst 19097 19099 19058 19118 19127
refl 19093
law 19129
subst 19096 19092 19058 19128 19130
+ 19074 1
+ 1018 19119
= 19132 19133
+ 8016 5
+ 19135 1
+ 8016 8
= 19136 19137
all 19138
spec 23 5068 2410
spec 19139 19065 19140
spec 19134 127 19141
subst 19091 19093 19059 19131 19142
refl 19086
law 19144
subst 19090 19085 19059 19143 19145
+ 19075 1
+ 19070 19132
= 19147 19148
* 17 19106
+ 19150 5
+ 19151 1
+ 19150 8
= 19152 19153
all 19154
spec 23 19054 2410
spec 19155 19066 19156
spec 19149 127 19157
subst 19084 19086 19060 19146 19158
refl 19080
law 19160
subst 19083 19079 19060 19159 19161
+ 19076 1
+ 5 19147
= 19163 19164
spec 22 19067 2652
spec 19165 127 19166
subst 19078 19080 19061 19162 19167
= 19034 5094
= 19033 1
+ 5910 321
+ 51 19171
* 13 19172
+ 5976 423
+ 51 19174
* 4576 19175
= 19176 1
+ 19054 5068
+ 1 19178
+ 19179 19065
+ 19070 1018
+ 5 19181
+ 19182 19073
= 19183 1
+ 19178 19065
+ 1 19185
+ 19181 19073
+ 5 19187
= 19188 8
+ 19181 1
+ 19070 5078
= 19190 19191
spec 19155 5068 19156
spec 19192 19065 19193
refl 19186
law 19195
subst 19189 19185 19067 19194 19196
+ 19182 1
+ 5 19190
= 19198 19199
spec 22 19178 2652
spec 19200 19065 19201
subst 19184 19186 19068 19197 19202
* 1 19172
* 5 19172
+ 19204 19205
* 5 19175
* 17 19175
+ 19207 19208
= 19209 1
+ 19179 19205
+ 19182 19208
= 19212 19198
= 19208 1
* 5 19171
+ 10848 19215
* 17 19174
+ 5675 19217
= 19218 1
+ 5 19215
+ 17 19217
= 19221 25
+ 5976 1
* 17 19223
+ 19071 70
= 19224 19225
* 127 8
+ 163 608
= 19227 19228
all 19229
spec 74 5 2410
spec 19230 5910 19231
spec 19226 321 19232
refl 19220
law 19234
subst 19222 19215 19064 19233 19235
+ 1 19217
= 19218 19237
refl 19216
law 19239
subst 19238 10848 5 9615 19240
subst 19219 19220 19065 19236 19241
* 17 246
+ 5675 70
= 19243 19244
spec 19230 51 19231
spec 19245 19171 19246
subst 19214 19216 19065 19242 19247
refl 19211
law 19249
subst 19213 19205 19065 19248 19250
+ 1 19208
= 19209 19252
= 19207 1
* 1 19171
+ 52 19255
* 5 19174
+ 10848 19257
= 19258 1
+ 1 19255
+ 5 19257
= 19261 8
* 5 19223
+ 19070 59
= 19263 19264
spec 73 5910 10859
spec 19265 321 19266
refl 19260
law 19268
subst 19262 19255 19178 19267 19269
+ 1 19257
= 19258 19271
refl 19256
law 19273
subst 19272 52 1 10852 19274
subst 19259 19260 19179 19270 19275
spec 10858 19171 10860
subst 19254 19256 19179 19276 19277
refl 19206
law 19279
subst 19253 19204 19179 19278 19280
subst 19210 19211 19180 19251 19281
* 4576 1
+ 59 70
= 19283 19284
spec 80 1 2410
spec 79 5 19286
spec 19285 19172 19287
subst 19177 19206 19180 19282 19288
subst 19177 19180 19068 19203 19289
* 13 18017
* 4576 18044
= 19292 19283
= 18044 1
+ 19171 51
+ 19174 51
= 19296 1
+ 51 321
+ 5910 19298
+ 5976 246
+ 51 19223
= 19300 19301
+ 19106 8
+ 19106 1
+ 5 19304
= 19303 19305
all 19306
spec 34 5910 2410
spec 19307 51 19308
spec 19302 321 19309
+ 5910 15469
+ 5976 11556
= 19312 19223
spec 8345 51 8346
refl 19311
law 19315
subst 19313 15469 19298 19314 19316
+ 19174 1
+ 5976 4756
= 19318 19319
+ 19106 5
+ 19321 1
= 19322 19303
all 19323
spec 23 5910 2410
spec 19324 321 19325
spec 19320 51 19326
subst 19297 19311 19299 19317 19327
subst 19297 19299 19172 19310 19328
s 19171
= 1 19296
+ 19171 0
s 19332
+ 19174 0
s 19334
= 19335 208
add0 19171
law 19337
refl 19333
law 19339
subst 19336 19332 19171 19338 19340
addS 19171 0
law 19342
subst 19297 19333 19330 19341 19343
refl 19295
law 19345
subst 19331 19295 19330 19344 19346
= 18044 208
= 18043 1
* 10518 321
* 19298 423
= 19351 1
+ 321 5910
spec 8345 5910 8346
+ 18715 5910
* 51 423
+ 19356 5976
+ 1 5976
= 19357 19358
spec 56 321 2410
refl 19355
law 19361
subst 19359 18715 321 19360 19362
* 19298 1
+ 55 1790
= 19364 19365
spec 2815 142 2816
spec 19366 321 19367
subst 19352 19355 19353 19363 19368
subst 19352 19353 19171 19354 19369
= 18043 5112
= 322 1
= 1 15469
= 15469 1
= 15096 208
add0 142
law 19376
refl 10549
law 19378
subst 19375 4999 142 19377 19379
addS 142 0
law 19381
subst 19374 10549 319 19380 19382
refl 2584
law 19384
subst 19373 2584 319 19383 19385
subst 19372 2584 10518 15472 19386
refl 18016
law 19388
subst 19371 319 10518 19387 19389
subst 19349 19350 19171 19370 19390
refl 18017
law 19392
subst 19348 18016 19171 19391 19393
subst 19294 19330 19295 19347 19394
subst 19294 19295 19172 19329 19395
refl 19291
law 19397
subst 19293 18017 19172 19396 19398
= 19033 18049
refl 19029
law 19401
subst 19400 8 13 8712 19402
subst 19170 19291 19173 19399 19403
subst 19170 19173 19068 19290 19404
refl 19030
law 19406
subst 19169 19029 19068 19405 19407
subst 19063 19069 19061 19168 19408
subst 19062 19030 19061 19409 19407
+ 19058 19179
+ 5142 142
+ 19071 19412
+ 17 19413
+ 19414 19182
= 19415 1
+ 5068 19057
+ 19054 19417
+ 1 19418
+ 5 19419
+ 1018 19413
+ 19070 19421
+ 5 19422
+ 17 19423
= 19424 1
+ 5 19418
+ 1 19426
+ 17 19422
+ 5 19428
= 19429 8
= 19428 1
+ 5 19417
+ 19054 19432
+ 17 19421
+ 19070 19434
= 19435 19089
+ 17 5078
+ 1018 25
= 19437 19438
+ 5 128
= 19122 19440
all 19441
spec 34 5 2410
spec 19442 5068 19443
spec 19439 19057 19444
refl 19433
law 19446
subst 19436 19432 19059 19445 19447
+ 17 19089
+ 19070 25
= 19449 19450
spec 19442 19054 19443
spec 19451 19417 19452
subst 19431 19433 19060 19448 19453
refl 19427
law 19455
subst 19430 19426 19060 19454 19456
spec 19442 1 19443
spec 32 19418 19458
subst 19425 19427 19061 19457 19459
+ 19057 19179
+ 5 19461
+ 19413 19182
+ 17 19463
= 19464 25
= 19463 1
+ 5068 19056
+ 19054 19467
+ 1 19468
+ 19055 19469
+ 1018 19412
+ 19070 19471
+ 5 19472
+ 19071 19473
= 19474 1
+ 19055 19468
+ 1 19476
+ 19071 19472
+ 5 19478
= 19479 8
= 19478 1
+ 19055 19467
+ 19054 19482
+ 19071 19471
+ 19070 19484
= 19485 19089
+ 19071 5078
+ 19071 1
+ 1018 19488
= 19487 19489
+ 19107 1
+ 5 19491
= 19110 19492
all 19493
spec 34 19055 2410
spec 19494 5068 19495
spec 19490 19056 19496
refl 19483
law 19498
subst 19486 19482 19417 19497 19499
+ 19071 19089
+ 19070 19488
= 19501 19502
spec 19494 19054 19495
spec 19503 19467 19504
subst 19481 19483 19418 19500 19505
refl 19477
law 19507
subst 19480 19476 19418 19506 19508
+ 19071 8
+ 5 19488
= 19510 19511
spec 19494 1 19495
spec 19512 19468 19513
subst 19475 19477 19419 19509 19514
+ 19056 19179
+ 19055 19516
+ 19412 19182
+ 19071 19518
= 19519 19488
= 19518 1
+ 19054 5076
+ 1 19522
+ 564 19523
+ 1018 142
+ 19070 19525
+ 5 19526
+ 5142 19527
= 19528 1
+ 564 19522
+ 1 19530
+ 5142 19526
+ 5 19532
= 19533 8
= 19532 1
+ 564 5076
+ 19054 19536
+ 5142 19525
+ 19070 19538
= 19539 19089
+ 5142 5078
+ 1018 5143
= 19541 19542
+ 7948 8
+ 7948 1
+ 5 19545
= 19544 19546
all 19547
spec 34 564 2410
spec 19548 5068 19549
spec 19543 127 19550
refl 19537
law 19552
subst 19540 19536 19467 19551 19553
+ 5142 19089
+ 19070 5143
= 19555 19556
spec 19548 19054 19549
spec 19557 5076 19558
subst 19535 19537 19468 19554 19559
refl 19531
law 19561
subst 19534 19530 19468 19560 19562
+ 5142 8
+ 5 5143
= 19564 19565
spec 19548 1 19549
spec 19566 19522 19567
subst 19529 19531 19469 19563 19568
+ 127 19179
+ 564 19570
+ 142 19182
+ 5142 19572
= 19573 5143
= 19572 1
+ 127 19178
+ 1 19576
+ 142 19181
+ 5 19578
= 19579 8
= 19578 1
+ 19054 5089
+ 19070 5091
= 19583 19089
refl 19582
law 19585
subst 19584 5089 5076 5097 19586
+ 142 19089
+ 19070 143
= 19588 19589
+ 321 8
+ 5 3081
= 19591 19592
all 19593
spec 34 127 2410
spec 19594 19054 19595
spec 19590 5068 19596
subst 19581 19582 19522 19587 19597
refl 19577
law 19599
subst 19580 19576 19522 19598 19600
spec 19594 1 19595
spec 5084 19178 19602
subst 19575 19577 19523 19601 19603
refl 19571
law 19605
subst 19574 19570 19523 19604 19606
+ 19412 1
+ 5142 143
= 19608 19609
+ 7948 5
+ 19611 1
= 19612 19544
all 19613
spec 23 564 2410
spec 19614 127 19615
spec 19610 19179 19616
subst 19521 19571 19524 19607 19617
subst 19521 19524 19469 19569 19618
refl 19517
law 19620
subst 19520 19516 19469 19619 19621
+ 19413 1
+ 19071 19608
= 19623 19624
spec 19112 19056 19113
spec 19625 19179 19626
subst 19466 19517 19470 19622 19627
subst 19466 19470 19419 19515 19628
refl 19462
law 19630
subst 19465 19461 19419 19629 19631
+ 19414 1
+ 17 19623
= 19633 19634
spec 19124 19057 19125
spec 19635 19179 19636
subst 19416 19462 19420 19632 19637
subst 19416 19420 19061 19460 19638
+ 19058 18798
+ 19414 19046
= 19641 19633
= 19046 1
* 19172 1
* 19175 5
= 19645 1
* 19171 1
+ 55 19647
* 19174 5
+ 408 19649
= 19650 1
+ 1 19647
+ 5 19649
= 19653 8
= 19649 1
+ 6202 1790
* 5976 5
+ 19657 2273
= 19658 1
+ 19054 1790
+ 19070 2273
= 19661 19089
refl 19660
law 19663
subst 19662 1790 5068 5115 19664
= 19658 8976
= 19657 1
* 142 5068
* 321 1018
= 19669 1
* 6175 321
* 564 1
* 5 1790
= 19672 19673
spec 85 142 6272
spec 19674 321 19675
* 1823 321
* 1788 423
= 19678 5112
spec 6150 1 6151
refl 19677
law 19681
subst 19679 1823 6175 19680 19682
= 1 19678
spec 6375 1 6376
spec 6187 321 19685
subst 19684 19677 19668 19686 19682
subst 19670 19677 19671 19683 19687
subst 19670 19671 19054 19676 19688
* 321 2273
= 19690 1790
refl 6203
law 19692
subst 19691 1790 5068 5115 19693
* 5976 1
* 321 2275
= 19695 19696
spec 6375 321 6376
spec 19697 1 19698
subst 19667 6203 19668 19694 19699
subst 19667 19668 19054 19689 19700
refl 19656
law 19702
subst 19666 6202 19054 19701 19703
subst 19659 19660 19178 19665 19704
* 19174 1
+ 19695 2275
= 19706 19707
* 19321 1
* 19106 1
+ 19710 59
= 19709 19711
all 19712
spec 80 5910 2410
spec 19713 321 19714
spec 19708 1 19715
subst 19655 19656 19178 19705 19716
refl 19652
law 19718
subst 19654 19647 19178 19717 19719
+ 1 19649
= 19650 19721
refl 19648
law 19723
subst 19722 55 1 2801 19724
subst 19651 19652 19179 19720 19725
* 19175 1
+ 55 19706
= 19727 19728
spec 2815 19171 2816
spec 19729 1 19730
subst 19646 19648 19179 19726 19731
= 19046 64
subst 19733 18017 19172 19396 19049
subst 19643 19644 19179 19732 19734
refl 19640
law 19736
subst 19642 18798 19179 19735 19737
+ 1 19046
= 19052 19739
= 19043 1
= 19043 5094
= 19042 1
= 19042 70
refl 19036
law 19745
subst 19744 18017 19172 19396 19746
subst 19743 19205 19065 19248 19747
refl 19037
law 19749
subst 19742 19036 19065 19748 19750
subst 19741 19092 19058 19128 19751
+ 19037 18798
refl 19753
law 19754
subst 19740 19037 19058 19752 19755
subst 19053 19640 19411 19738 19756
subst 19053 19411 19061 19639 19757
subst 19053 19061 19030 19410 19758
subst 19045 18798 17 19051 19759
subst 19035 19037 423 19041 19760
mp 19031 19032 19761
intro 19762
mp 19028 2410 19763
intro 19764
gen 19765
mp 19022 2410 19766
intro 19767
dne 19768
mp 19019 2410 19769
intro 19770
gen 19771
mp 382 19015 19772
intro 19773
dne 19774
mp 766 19009 19775
intro 19776
intro 19777
intro 19778
gen 19779
gen 19780
gen 19781
gen 19782
gen 19783
mp 776 19002 19784
intro 19785
* 876 1896
+ 127 19787
= 19788 1
* 1 5867
* 17 9629
* 1 19791
+ 17 2041
+ 5 19793
+ 19792 19794
+ 6255 19795
+ 19790 19796
+ 64 19797
* 5 1896
+ 19799 127
* 19800 319
+ 19801 17
= 1 19802
= 19802 1
+ 19792 19793
+ 6255 19805
+ 19790 19806
+ 64 19807
+ 19808 5
* 5 2036
* 127 9677
* 5 19811
+ 127 5616
+ 19812 19813
+ 6154 19814
+ 19810 19815
+ 5644 19816
+ 19817 17
= 19818 1
+ 19807 5
+ 64 19820
+ 19816 17
+ 5644 19822
+ 5644 1
= 19823 19824
= 19822 1
+ 19806 5
+ 19790 19827
+ 19815 17
+ 19810 19829
+ 19810 1
= 19830 19831
= 19829 1
+ 19805 5
+ 6255 19834
+ 19814 17
+ 6154 19836
+ 6154 1
= 19837 19838
= 19836 1
+ 19793 5
+ 19792 19841
+ 19813 17
+ 19812 19843
+ 19812 1
= 19844 19845
= 19843 1
+ 5 2041
+ 17 19848
+ 127 25
+ 17 128
= 19850 19851
spec 5085 5 5086
spec 19852 2041 19853
+ 2041 5
+ 17 19855
+ 5616 17
+ 127 19857
= 19858 128
+ 5616 1
+ 1 5616
= 19860 19861
spec 15 2041 2410
spec 19862 5 19863
refl 19856
law 19865
subst 19859 19855 19848 19864 19866
+ 19813 1
+ 127 19860
= 19868 19869
spec 5105 2041 5106
spec 19870 5 19871
subst 19847 19856 19849 19867 19872
subst 19847 19849 19794 19854 19873
refl 19842
law 19875
subst 19846 19841 19794 19874 19876
+ 19814 1
+ 19812 19868
= 19878 19879
* 142 9774
* 17 19881
+ 19882 5
+ 19883 1
+ 19882 8
= 19884 19885
all 19886
spec 23 19792 2410
spec 19887 19793 19888
spec 19880 5 19889
subst 19840 19842 19795 19877 19890
refl 19835
law 19892
subst 19839 19834 19795 19891 19893
+ 19815 1
+ 6154 19878
= 19895 19896
* 17 5910
+ 19898 5
+ 19899 1
+ 19898 8
= 19900 19901
all 19902
spec 23 6255 2410
spec 19903 19805 19904
spec 19897 5 19905
subst 19833 19835 19796 19894 19906
refl 19828
law 19908
subst 19832 19827 19796 19907 19909
+ 19816 1
+ 19810 19895
= 19911 19912
* 17 982
+ 19914 5
+ 19915 1
+ 19914 8
= 19916 19917
all 19918
spec 23 19790 2410
spec 19919 19806 19920
spec 19913 5 19921
subst 19826 19828 19797 19910 19922
refl 19821
law 19924
subst 19825 19820 19797 19923 19925
+ 19817 1
+ 5644 19911
= 19927 19928
+ 19855 1
+ 2041 8
= 19930 19931
all 19932
spec 23 64 2410
spec 19933 19807 19934
spec 19929 5 19935
subst 19819 19821 19798 19926 19936
= 19802 42
= 19801 1
+ 6255 17
+ 64 19940
* 19941 10516
+ 6154 127
+ 5644 19943
* 19944 10518
= 19945 1
+ 64 19790
+ 19947 19806
+ 5644 19810
+ 19949 1
+ 5644 19831
= 19950 19951
spec 19933 19790 19934
spec 19952 19806 19953
* 64 10516
* 19940 10516
+ 19955 19956
* 5644 10518
* 19943 10518
+ 19958 19959
= 19960 1
+ 19947 19956
+ 19949 19959
= 19963 19950
= 19959 1
+ 6255 19792
+ 19966 19793
+ 6154 19812
+ 19968 1
+ 6154 19845
= 19969 19970
spec 19903 19792 19904
spec 19971 19793 19972
* 6255 10516
* 17 10516
+ 19974 19975
* 6154 10518
* 127 10518
+ 19977 19978
= 19979 1
+ 19966 19975
+ 19968 19978
= 19982 19969
= 19978 1
+ 5675 2041
* 127 51
+ 19986 5616
= 19987 19861
refl 19985
law 19989
subst 19988 5675 17 5676 19990
* 127 246
+ 19986 608
= 19992 19993
* 142 8
+ 1821 1823
= 19995 19996
all 19997
spec 74 17 2410
spec 19998 51 19999
spec 19994 127 20000
subst 19984 19985 19793 19991 20001
refl 19981
law 20003
subst 19983 19975 19793 20002 20004
+ 1 19978
= 19979 20006
= 19977 1
* 6255 51
* 6255 127
+ 20009 20010
* 6154 51
* 6154 142
+ 20012 20013
= 20014 1
+ 6255 20010
+ 6154 20013
= 20017 19838
= 20013 1
* 2041 127
* 1 20020
* 5616 142
* 5 20022
= 20023 59
spec 6324 127 6325
refl 20021
law 20026
subst 20024 20020 19791 20025 20027
* 6154 1
* 5 6322
= 20029 20030
spec 85 2041 6272
spec 20031 127 20032
subst 20019 20021 19792 20028 20033
refl 20016
law 20035
subst 20018 20010 19792 20034 20036
+ 1 20013
= 20014 20038
spec 53 6255 2410
refl 20011
law 20041
subst 20039 20009 6255 20040 20042
subst 20015 20016 19966 20037 20043
* 6154 246
+ 20012 20029
= 20045 20046
* 19898 8
* 19898 5
* 19898 1
+ 20049 20050
= 20048 20051
all 20052
spec 74 6255 2410
spec 20053 51 20054
spec 20047 127 20055
subst 20008 20011 19966 20044 20056
refl 19976
law 20058
subst 20007 19974 19966 20057 20059
subst 19980 19981 19967 20005 20060
* 19943 1
+ 20029 608
= 20062 20063
* 19899 1
+ 20050 59
= 20065 20066
all 20067
spec 80 6255 2410
spec 20068 17 20069
spec 20064 10516 20070
subst 19965 19976 19967 20061 20071
subst 19965 19967 19806 19973 20072
refl 19962
law 20074
subst 19964 19956 19806 20073 20075
+ 1 19959
= 19960 20077
= 19958 1
* 64 51
* 64 127
+ 20080 20081
* 5644 51
* 5644 142
+ 20083 20084
= 20085 1
+ 64 20081
+ 5644 20084
= 20088 19824
* 5644 1
* 5 70
= 20090 20091
spec 85 5 6272
spec 20092 127 20093
refl 20087
law 20095
subst 20089 20081 19790 20094 20096
+ 1 20084
= 20085 20098
spec 53 64 2410
refl 20082
law 20101
subst 20099 20080 64 20100 20102
subst 20086 20087 19947 20097 20103
* 5644 246
+ 20083 20090
= 20105 20106
* 2041 8
* 2041 5
+ 20109 6294
= 20108 20110
all 20111
spec 74 64 2410
spec 20112 51 20113
spec 20107 127 20114
subst 20079 20082 19947 20104 20115
refl 19957
law 20117
subst 20078 19955 19947 20116 20118
subst 19961 19962 19948 20076 20119
* 19944 1
+ 20090 20062
= 20121 20122
* 19855 1
+ 6294 59
= 20124 20125
all 20126
spec 80 64 2410
spec 20127 19940 20128
spec 20123 10516 20129
subst 19946 19957 19948 20120 20130
subst 19946 19948 19808 19954 20131
* 19941 258
* 19944 319
= 20134 20121
refl 20133
law 20136
subst 20135 258 10516 10560 20137
* 1 319
= 19801 20139
= 19800 1
+ 64 6255
+ 20142 17
+ 5644 6154
+ 20144 1
+ 5644 19838
= 20145 20146
spec 19933 6255 19934
spec 20147 17 20148
= 19800 4526
= 19799 1
* 1 19848
* 5 25
+ 5644 59
= 20153 20154
spec 73 5 10859
spec 20155 2041 20156
= 19799 59
= 1896 1
= 1896 42
refl 745
law 20161
subst 20160 655 2041 6264 20162
subst 20159 19855 19848 19864 20163
refl 748
law 20165
subst 20158 745 19848 20164 20166
subst 20151 20152 20142 20157 20167
refl 749
law 20169
subst 20150 748 20142 20168 20170
subst 20141 20143 19941 20149 20171
refl 750
law 20173
subst 20140 749 19941 20172 20174
subst 19939 20133 19942 20138 20175
subst 19939 19942 19808 20132 20176
refl 751
law 20178
subst 19938 750 19808 20177 20179
subst 19804 19809 19798 19937 20180
subst 19803 751 19798 20181 20179
+ 19792 19848
+ 6255 20183
+ 19790 20184
+ 64 20185
+ 17 20186
+ 17 5616
+ 19812 20188
+ 6154 20189
+ 19810 20190
+ 5644 20191
+ 127 20192
= 20193 1
+ 17 20185
+ 64 20195
+ 127 20191
+ 5644 20197
= 20198 19824
= 20197 1
+ 17 20184
+ 19790 20201
+ 127 20190
+ 19810 20203
= 20204 19831
= 20203 1
+ 17 20183
+ 6255 20207
+ 127 20189
+ 6154 20209
= 20210 19838
= 20209 1
+ 19792 19849
+ 127 20188
+ 19812 20214
= 20215 19845
refl 20213
law 20217
subst 20216 19849 19794 19854 20218
+ 127 19845
+ 19812 128
= 20220 20221
spec 5085 19792 5086
spec 20222 19848 20223
subst 20212 20213 19795 20219 20224
refl 20208
law 20226
subst 20211 20207 19795 20225 20227
+ 127 19838
+ 6154 128
= 20229 20230
spec 5085 6255 5086
spec 20231 20183 20232
subst 20206 20208 19796 20228 20233
refl 20202
law 20235
subst 20205 20201 19796 20234 20236
+ 127 19831
+ 19810 128
= 20238 20239
spec 5085 19790 5086
spec 20240 20184 20241
subst 20200 20202 19797 20237 20242
refl 20196
law 20244
subst 20199 20195 19797 20243 20245
+ 127 19824
+ 5644 128
= 20247 20248
spec 5085 64 5086
spec 20249 20185 20250
subst 20194 20196 19798 20246 20251
= 19788 128
= 19787 1
+ 1 533
+ 51 20255
* 20256 19848
+ 5 5868
+ 51 20258
* 20259 20188
= 20260 1
+ 19790 19966
+ 64 20262
+ 19848 20263
+ 19810 19968
+ 5644 20265
+ 20188 20266
= 20267 1
+ 19792 2041
+ 6255 20269
+ 19790 20270
+ 64 20271
+ 5 20272
+ 19812 5616
+ 6154 20274
+ 19810 20275
+ 5644 20276
+ 17 20277
= 20278 1
+ 5 20271
+ 64 20280
+ 17 20276
+ 5644 20282
= 20283 19824
= 20282 1
+ 5 20270
+ 19790 20286
+ 17 20275
+ 19810 20288
= 20289 19831
= 20288 1
+ 5 20269
+ 6255 20292
+ 17 20274
+ 6154 20294
= 20295 19838
+ 17 19845
+ 19812 25
= 20297 20298
spec 19442 19792 19443
spec 20299 2041 20300
refl 20293
law 20302
subst 20296 20292 20183 20301 20303
+ 17 19838
+ 6154 25
= 20305 20306
spec 19442 6255 19443
spec 20307 20269 20308
subst 20291 20293 20184 20304 20309
refl 20287
law 20311
subst 20290 20286 20184 20310 20312
+ 17 19831
+ 19810 25
= 20314 20315
spec 19442 19790 19443
spec 20316 20270 20317
subst 20285 20287 20185 20313 20318
refl 20281
law 20320
subst 20284 20280 20185 20319 20321
+ 17 19824
+ 5644 25
= 20323 20324
spec 19442 64 19443
spec 20325 20271 20326
subst 20279 20281 20186 20322 20327
+ 2041 20263
+ 5 20329
+ 5616 20266
+ 17 20331
= 20332 25
= 20331 1
+ 2041 20262
+ 64 20335
+ 5616 20265
+ 5644 20337
= 20338 19824
= 20337 1
+ 2041 19966
+ 19790 20341
+ 5616 19968
+ 19810 20343
= 20344 19831
= 20343 1
+ 2041 19792
+ 6255 20347
+ 5616 19812
+ 6154 20349
= 20350 19838
spec 19862 19792 19863
refl 20348
law 20353
subst 20351 20347 20269 20352 20354
+ 5616 19838
+ 6154 19860
= 20356 20357
+ 5910 8
+ 5910 1
+ 5 20360
= 20359 20361
all 20362
spec 34 2041 2410
spec 20363 6255 20364
spec 20358 19792 20365
subst 20346 20348 20270 20355 20366
refl 20342
law 20368
subst 20345 20341 20270 20367 20369
+ 5616 19831
+ 19810 19860
= 20371 20372
spec 20363 19790 20364
spec 20373 19966 20374
subst 20340 20342 20271 20370 20375
refl 20336
law 20377
subst 20339 20335 20271 20376 20378
+ 5616 19824
+ 5644 19860
= 20380 20381
spec 20363 64 20364
spec 20382 20262 20383
subst 20334 20336 20272 20379 20384
refl 20330
law 20386
subst 20333 20329 20272 20385 20387
+ 20188 1
+ 17 19860
= 20389 20390
spec 19124 2041 19125
spec 20391 20263 20392
subst 20268 20330 20273 20388 20393
subst 20268 20273 20186 20328 20394
* 51 19848
* 20255 19848
+ 20396 20397
* 51 20188
* 20258 20188
+ 20399 20400
= 20401 1
+ 19848 20397
+ 20188 20400
= 20404 20389
= 20400 1
+ 19790 19792
+ 20142 20407
+ 19810 19812
+ 20144 20409
= 20410 1
+ 6255 20407
+ 64 20412
+ 6154 20409
+ 5644 20414
= 20415 19824
+ 6154 19831
+ 19810 19838
= 20417 20418
+ 19898 1
+ 5 20420
= 19901 20421
all 20422
spec 34 6255 2410
spec 20423 19790 20424
spec 20419 19792 20425
refl 20413
law 20427
subst 20416 20412 20262 20426 20428
spec 20147 20407 20148
subst 20411 20413 20263 20429 20430
* 533 19848
+ 20152 20432
* 5 20188
* 5868 20188
+ 20434 20435
= 20436 1
+ 20142 20432
+ 20144 20435
= 20439 20145
= 20435 1
* 533 5
* 533 2041
+ 20442 20443
* 5868 17
* 5868 5616
+ 20445 20446
= 20447 1
+ 19790 20443
+ 19810 20446
= 20450 19831
= 20446 1
* 127 2041
* 1 20453
* 142 5616
* 5 20455
= 20456 59
= 20455 1
* 655 127
* 1895 142
= 20460 6175
refl 20459
law 20462
subst 20461 655 2041 6264 20463
= 1 20460
* 142 608
= 6242 20466
spec 6188 17 6189
spec 20467 127 20468
subst 20465 20459 20453 20469 20463
subst 20458 20459 20020 20464 20470
subst 20458 20020 19791 20025 20471
refl 20454
law 20473
subst 20457 20453 19791 20472 20474
spec 6271 2041 6273
subst 20452 20454 19792 20475 20476
refl 20449
law 20478
subst 20451 20443 19792 20477 20479
+ 1 20446
= 20447 20481
= 20445 1
* 1 163
* 5 161
= 20485 59
refl 20484
law 20487
subst 20486 163 5867 6178 20488
spec 6271 5 6273
subst 20483 20484 19790 20489 20490
refl 20444
law 20492
subst 20482 20442 19790 20491 20493
subst 20448 20449 20407 20480 20494
* 5868 25
+ 20445 6269
= 20496 20497
* 2031 8
* 2031 5
* 2031 1
+ 20500 20501
= 20499 20502
all 20503
spec 74 533 2410
spec 20504 5 20505
spec 20498 2041 20506
subst 20441 20444 20407 20495 20507
refl 20438
law 20509
subst 20440 20432 20407 20508 20510
+ 1 20435
= 20436 20512
refl 20433
law 20514
subst 20513 20152 20142 20157 20515
subst 20437 20438 20408 20511 20516
* 20258 1
+ 59 6269
= 20518 20519
spec 79 533 19286
spec 20520 19848 20521
subst 20406 20433 20408 20517 20522
subst 20406 20408 20263 20431 20523
refl 20403
law 20525
subst 20405 20397 20263 20524 20526
+ 1 20400
= 20401 20528
= 20399 1
* 51 2041
+ 408 20531
* 51 5616
+ 10205 20533
= 20534 1
+ 5 20531
+ 17 20533
= 20537 25
spec 56 2041 2410
refl 20536
law 20540
subst 20538 20531 2041 20539 20541
+ 1 20533
= 20534 20543
refl 20532
law 20545
subst 20544 408 5 10532 20546
subst 20535 20536 19848 20542 20547
* 51 25
+ 10205 55
= 20549 20550
spec 2932 5 2933
spec 20551 2041 20552
subst 20530 20532 19848 20548 20553
refl 20398
law 20555
subst 20529 20396 19848 20554 20556
subst 20402 20403 20264 20527 20557
* 20259 1
+ 55 20518
= 20559 20560
spec 2815 20255 2816
spec 20561 19848 20562
subst 20261 20398 20264 20558 20563
subst 20261 20264 20186 20395 20564
* 20256 745
* 20259 1896
= 20567 20559
refl 20566
law 20569
subst 20568 745 19848 20164 20570
* 1 1896
= 19787 20572
= 876 1
+ 20255 51
+ 20258 51
= 20576 1
+ 51 533
+ 1 20578
spec 2629 533 2631
+ 533 51
+ 1 20581
+ 5868 51
+ 5 20583
= 20584 8
+ 5868 1
+ 1 5868
= 20586 20587
spec 15 533 2410
spec 20588 51 20589
refl 20582
law 20591
subst 20585 20581 20578 20590 20592
+ 20258 1
+ 5 20586
= 20594 20595
spec 22 533 2652
spec 20596 51 20597
subst 20577 20582 20579 20593 20598
subst 20577 20579 20256 20580 20599
s 20255
= 1 20576
+ 20255 0
s 20603
+ 20258 0
s 20605
= 20606 208
add0 20255
law 20608
refl 20604
law 20610
subst 20607 20603 20255 20609 20611
addS 20255 0
law 20613
subst 20577 20604 20601 20612 20614
refl 20575
law 20616
subst 20602 20575 20601 20615 20617
= 876 208
= 327 1
* 10516 1
* 10518 5
= 20622 1
+ 55 608
+ 408 1821
= 20625 1
+ 1 608
+ 5 1821
= 20628 8
refl 20627
law 20630
subst 20629 608 533 6278 20631
+ 1 1821
= 20625 20633
refl 20624
law 20635
subst 20634 55 1 2801 20636
subst 20626 20627 20255 20632 20637
spec 10539 1 10540
subst 20623 20624 20255 20638 20639
= 327 64
refl 263
law 20642
subst 20641 258 10516 10560 20643
subst 20620 20621 20255 20640 20644
refl 744
law 20646
subst 20619 263 20255 20645 20647
subst 20574 20601 20575 20618 20648
subst 20574 20575 20256 20600 20649
refl 746
law 20651
subst 20573 744 20256 20650 20652
subst 20254 20566 20257 20571 20653
subst 20254 20257 20186 20565 20654
refl 747
law 20656
subst 20253 746 20186 20655 20657
subst 19789 20187 19798 20252 20658
subst 19789 19798 751 20182 20659
gen 20660
gen 20661
gen 20662
gen 20663
mp 756 19786 20664
intro 20665
imp 725 18603
all 20667
imp 20668 89
all 20669
imp 20670 89
imp 219 20671
all 20672
spec 20672 1 2410
mp 107 20674 10285
intro 20675
imp 262 18603
all 20677
imp 20678 89
all 20679
imp 20680 89
imp 315 20681
imp 20672 20682
all 20683
= 7 0
imp 20685 89
all 20686
imp 20687 89
imp 20688 734
all 20689
imp 20690 89
all 20691
imp 20692 89
imp 112 20693
ind 20672
s 7248
* 20696 1
* 278 0
s 20698
= 20697 20699
imp 20700 89
all 20701
imp 20702 89
imp 20688 20703
all 20704
spec 20691 0 2410
spec 196 1 2410
imp 112 201
imp 563 20708
spec 4583 0 4584
spec 20709 1 20710
mp 20688 20711 2410
mp 112 20712 3062
mp 195 20707 20713
intro 20714
dne 20715
intro 20716
gen 20717
mp 20705 20706 20718
intro 20719
intro 20720
mp 20694 20695 20721
spec 18545 5 18546
mp 117 20723 18548
mp 315 20724 2410
mp 219 2410 20725
* 18044 17
s 20727
= 18613 20728
imp 20729 89
all 20730
imp 20731 89
imp 6520 20732
all 20733
imp 20734 89
all 20735
imp 20736 89
* 686 5
= 20738 18799
imp 20739 89
all 20740
imp 20741 89
imp 20742 89
all 20743
* 800 5
= 20745 18811
imp 20746 89
all 20747
imp 20748 89
imp 20749 89
all 20750
imp 20751 89
imp 1257 20752
imp 4735 20753
imp 18042 20754
imp 1236 20755
imp 7239 6000
imp 250 20757
all 20758
* 895 5
s 18837
= 20760 20761
imp 20762 89
all 20763
imp 20764 89
imp 20765 89
all 20766
imp 20767 89
imp 315 20768
imp 6507 20769
imp 20759 20770
imp 3434 20771
all 20772
imp 670 6004
imp 250 20774
all 20775
* 927 5
* 17337 1
s 20778
= 20777 20779
imp 20780 89
all 20781
imp 20782 89
imp 20783 89
all 20784
imp 20785 89
imp 315 20786
imp 681 20787
imp 20776 20788
imp 3489 20789
all 20790
all 20791
spec 702 127 2410
spec 20792 17 20793
spec 20773 17 20794
spec 20756 5 20795
mp 666 20796 2410
mp 677 20797 2410
mp 4731 20798 4775
mp 949 20799 2410
* 18942 17
s 20801
= 18970 20802
imp 20803 89
all 20804
imp 20805 89
imp 11187 20806
all 20807
imp 20808 89
all 20809
imp 20810 89
= 7 424
imp 20812 89
all 20813
imp 20814 89
* 18300 1
* 18331 17
s 20817
= 20816 20818
imp 20819 89
all 20820
imp 20821 89
imp 20815 20822
all 20823
imp 20824 89
all 20825
imp 20826 89
* 142 20802
+ 20828 17
* 18942 20829
s 20830
= 18970 20831
imp 20832 89
all 20833
imp 20834 89
imp 11187 20835
all 20836
* 17 18799
+ 20838 1
spec 20825 20839 2410
* 927 1
= 20841 5
imp 20842 89
all 20843
imp 20844 89
s 19046
* 18667 20846
* 127 20846
+ 20848 5
* 18044 20849
s 20850
= 1 20831
* 18942 1
s 20853
* 142 20854
+ 20855 1
* 18942 20856
s 20857
* 18944 20854
= 20858 20859
* 18331 1
s 20861
* 5 20862
+ 20863 1
* 18331 20864
s 20865
* 18331 5
s 20867
* 20868 20862
= 20866 20869
all 20870
spec 713 18044 2410
spec 20871 127 20872
spec 20860 5 20873
refl 20851
law 20875
subst 20852 20851 20847 20874 20876
imp 2434 89
* 18944 20802
= 18970 20879
imp 20880 89
all 20881
imp 20882 89
* 18331 321
s 20884
= 20841 20885
imp 20886 89
all 20887
imp 20888 89
* 20885 5
= 20841 20890
imp 20891 89
all 20892
imp 20893 89
imp 20889 20894
= 18894 17
imp 20896 89
all 20897
imp 20898 89
= 18894 69
imp 20900 89
all 20901
imp 20902 89
imp 20899 20903
all 20904
* 208 423
s 20906
spec 619 20907 2410
spec 20905 18667 20908
spec 20895 20846 20909
= 20816 20885
imp 20911 89
all 20912
imp 20913 89
imp 3451 20914
spec 20915 1 2410
spec 224 142 10024
spec 621 142 3043
mp 11187 20918 2410
mp 17474 20917 20919
mp 20878 20920 2410
mp 1904 20916 20921
mp 18974 20910 20922
mp 20883 2410 20923
intro 20924
* 18331 127
s 20926
* 20885 20927
= 20816 20928
imp 20929 89
all 20930
imp 20931 89
subst 1499 1 142 2410 3925
* 424 486
s 20934
* 20935 1
= 20936 5
imp 20937 89
all 20938
imp 20939 89
* 20846 18667
= 1 20879
* 18944 1
* 1 18944
= 20943 20944
spec 66 18667 2410
spec 20945 20846 20946
refl 20847
law 20948
subst 20942 20847 20941 20947 20949
* 17307 1
= 20951 20802
imp 20952 89
all 20953
imp 20954 89
= 20936 20927
imp 20956 89
all 20957
imp 20958 89
* 20927 5
= 20936 20960
imp 20961 89
all 20962
imp 20963 89
imp 20959 20964
* 2535 932
s 20966
* 20967 1
= 20968 17
imp 20969 89
all 20970
imp 20971 89
= 20968 69
imp 20973 89
all 20974
imp 20975 89
imp 20972 20976
all 20977
spec 619 17278 2410
spec 20978 20846 20979
spec 20965 18667 20980
* 17278 17
= 20982 20846
spec 20953 17 2410
mp 20983 20984 2410
intro 20985
mp 20955 20981 20986
subst 20940 20941 20847 20950 20987
subst 20932 142 1 20933 20988
mp 20883 2410 20989
intro 20990
mp 20878 20925 20991
intro 20992
dne 20993
subst 20845 20847 20851 20877 20994
intro 20995
gen 20996
mp 20837 20840 20997
intro 20998
mp 20827 2410 20999
intro 21000
gen 21001
mp 20741 2410 21002
intro 21003
dne 21004
mp 20811 2410 21005
intro 21006
gen 21007
mp 20744 20800 21008
intro 21009
dne 21010
mp 20737 2410 21011
intro 21012
gen 21013
mp 20670 20726 21014
intro 21015
dne 21016
intro 21017
intro 21018
gen 21019
mp 20684 20722 21020
mp 20673 20676 21021
intro 21022
intro 21023
gen 21024
gen 21025
mp 743 20666 21026
intro 21027
* 17 10336
+ 21029 5
* 127 21030
s 21031
= 21032 1
* 5 1655
* 1 21034
+ 5759 5644
+ 21035 21036
+ 51 21037
s 655
* 21039 10336
= 1 21040
= 21040 1
+ 51 5644
+ 51 5759
* 21043 21044
+ 51 2041
* 21046 10370
= 21047 1
+ 21035 5644
+ 21044 21049
* 5 19791
+ 21051 2041
+ 10370 21052
= 21053 1
+ 5759 21049
+ 51 21055
+ 5867 21052
+ 51 21057
= 21058 246
+ 21051 1
+ 5867 21060
+ 5867 1
+ 21051 21062
= 21061 21063
+ 2036 8
+ 5 10374
= 21065 21066
all 21067
spec 34 5759 2410
spec 21068 21035 21069
spec 21064 5644 21070
refl 21056
law 21072
subst 21059 21055 21037 21071 21073
+ 10370 1
+ 51 21062
= 21075 21076
spec 2676 5759 2677
spec 21077 21049 21078
subst 21054 21056 21038 21074 21079
* 51 21044
* 5644 21044
+ 21081 21082
* 51 10370
* 2041 10370
+ 21084 21085
= 21086 1
+ 21044 21082
+ 10370 21085
= 21089 21075
= 21085 1
+ 5644 21035
+ 2041 1
+ 1 2041
= 21093 21094
spec 15 5644 2410
spec 21095 21035 21096
* 5644 5759
+ 20083 21098
* 2041 51
* 2041 5867
+ 21100 21101
= 21102 1
+ 5644 21098
+ 2041 21101
= 21105 21093
= 21101 1
* 1 1655
* 5 21108
* 5 9629
* 17 21110
= 21111 1
* 64 1655
spec 20092 1655 20093
* 59 1655
* 69 9629
* 1 9629
= 21116 21117
refl 21115
law 21119
subst 21118 59 64 9586 21120
= 1 21116
spec 6169 1 6170
spec 84 1655 21123
subst 21122 21115 21109 21124 21120
subst 21112 21115 21113 21121 21125
subst 21112 21113 21035 21114 21126
* 17 5759
* 5 21128
* 127 5867
* 17 21130
= 21131 70
= 21130 1
* 5759 17
spec 6301 17 6302
* 70 17
* 163 127
= 21137 533
refl 21136
law 21139
subst 21138 70 5759 5763 21140
= 1 21137
spec 6168 17 6312
subst 21142 21136 21128 21143 21140
subst 21133 21136 21134 21141 21144
subst 21133 21134 21108 21135 21145
refl 21129
law 21147
subst 21132 21128 21108 21146 21148
spec 8020 5759 8021
subst 21107 21129 21109 21149 21150
subst 21107 21109 21035 21127 21151
refl 21104
law 21153
subst 21106 21098 21035 21152 21154
+ 1 21101
= 21102 21156
spec 53 5644 2410
refl 21099
law 21159
subst 21157 20083 5644 21158 21160
subst 21103 21104 21092 21155 21161
* 2041 246
+ 21100 6294
= 21163 21164
* 5616 8
+ 6156 6322
= 21166 21167
all 21168
spec 74 5644 2410
spec 21169 51 21170
spec 21165 5759 21171
subst 21091 21099 21092 21162 21172
subst 21091 21092 21049 21097 21173
refl 21088
law 21175
subst 21090 21082 21049 21174 21176
+ 1 21085
= 21086 21178
= 21084 1
* 51 5759
+ 1515 21181
* 51 5867
+ 1515 21183
= 21184 1
+ 51 21181
+ 51 21183
= 21187 246
spec 56 5759 2410
refl 21186
law 21190
subst 21188 21181 5759 21189 21191
+ 1 21183
= 21184 21193
refl 21182
law 21195
subst 21194 1515 51 2923 21196
subst 21185 21186 21044 21192 21197
spec 2928 5759 2934
subst 21180 21182 21044 21198 21199
refl 21083
law 21201
subst 21179 21081 21044 21200 21202
subst 21087 21088 21050 21177 21203
* 21046 1
+ 55 6294
= 21205 21206
spec 2815 5644 2816
spec 21207 21044 21208
subst 21048 21083 21050 21204 21209
subst 21048 21050 21038 21080 21210
* 21043 704
* 21046 10336
= 21213 21205
= 10336 1
+ 5759 51
+ 1 5867
= 21062 21217
spec 15 5759 2410
spec 21218 51 21219
s 5759
= 1 10373
= 10373 1
+ 5759 0
s 21224
= 10390 208
add0 5759
law 21227
refl 21225
law 21229
subst 21226 21224 5759 21228 21230
addS 5759 0
law 21232
subst 21223 21225 21221 21231 21233
refl 21216
law 21235
subst 21222 21216 21221 21234 21236
= 10336 208
refl 704
law 21239
subst 21238 70 5759 5763 21240
subst 21215 21221 21216 21237 21241
subst 21215 21216 21044 21220 21242
refl 21212
law 21244
subst 21214 704 21044 21243 21245
* 1 10336
= 21040 21247
= 21039 1
+ 5644 51
spec 21095 51 21096
s 5644
+ 2041 51
= 1 21253
= 21253 1
+ 5644 0
s 21256
+ 2041 0
s 21258
= 21259 208
add0 5644
law 21261
refl 21257
law 21263
subst 21260 21256 5644 21262 21264
addS 5644 0
law 21266
subst 21255 21257 21252 21265 21267
refl 21250
law 21269
subst 21254 21250 21252 21268 21270
= 21039 208
refl 709
law 21273
subst 21272 69 5644 5647 21274
subst 21249 21252 21250 21271 21275
subst 21249 21250 21043 21251 21276
refl 710
law 21278
subst 21248 709 21043 21277 21279
subst 21042 21212 21045 21246 21280
subst 21042 21045 21038 21211 21281
subst 21041 710 21038 21282 21279
+ 21037 51
+ 5867 2041
+ 21051 21285
+ 21286 51
= 21287 1
+ 51 21036
+ 21035 21289
+ 21051 246
+ 51 21060
= 21291 21292
* 17 19811
+ 21294 8
+ 21294 1
+ 5 21296
= 21295 21297
all 21298
spec 34 21035 2410
spec 21299 51 21300
spec 21293 21036 21301
+ 21036 51
+ 21035 21303
+ 21285 51
+ 21051 21305
= 21306 21060
= 21305 1
+ 5759 21043
+ 5867 246
= 21310 21076
spec 21068 51 21069
spec 21311 5644 21312
+ 5759 21250
+ 5867 21253
= 21315 21062
refl 21314
law 21317
subst 21316 21250 21043 21251 21318
+ 21285 1
+ 5867 21093
= 21320 21321
+ 2036 5
+ 21323 1
= 21324 21065
all 21325
spec 23 5759 2410
spec 21326 5644 21327
spec 21322 51 21328
subst 21308 21314 21309 21319 21329
subst 21308 21309 21289 21313 21330
refl 21304
law 21332
subst 21307 21303 21289 21331 21333
+ 21286 1
+ 21051 21320
= 21335 21336
+ 21294 5
+ 21338 1
= 21339 21295
all 21340
spec 23 21035 2410
spec 21341 21036 21342
spec 21337 51 21343
subst 21288 21304 21290 21334 21344
subst 21288 21290 21038 21302 21345
s 21037
= 1 21287
+ 21037 0
s 21349
+ 21286 0
s 21351
= 21352 208
add0 21037
law 21354
refl 21350
law 21356
subst 21353 21349 21037 21355 21357
addS 21037 0
law 21359
subst 21288 21350 21347 21358 21360
refl 21284
law 21362
subst 21348 21284 21347 21361 21363
= 21032 208
= 21031 1
* 1 5644
+ 21367 5
+ 1 21368
* 17 21369
* 5 2041
+ 21371 17
+ 5 21372
* 127 21373
= 21374 1
* 17 21368
+ 70 21376
* 127 21372
+ 163 21378
= 21379 1
+ 5759 21376
+ 5867 21378
= 21382 21062
= 21378 1
* 17 21367
+ 21385 69
* 127 21371
+ 21387 655
= 21388 1
+ 21035 69
+ 21051 655
= 21391 21060
refl 21390
law 21393
subst 21392 69 5644 5647 21394
+ 1 655
= 21388 21396
= 21387 1
* 17 5644
* 1 21399
* 5 20453
= 21401 59
= 20453 1
* 5644 17
spec 8020 17 8021
* 69 17
= 20459 533
refl 21406
law 21408
subst 21407 69 5644 5647 21409
= 1 20459
spec 8030 17 8031
subst 21411 21406 21399 21412 21409
subst 21403 21406 21404 21410 21413
subst 21403 21404 21034 21405 21414
refl 21400
law 21416
subst 21402 21399 21034 21415 21417
* 5759 5644
spec 6301 5644 6302
* 70 5644
* 163 2041
= 21422 6255
refl 21421
law 21424
subst 21423 70 5759 5763 21425
= 1 21422
spec 6168 5644 6312
subst 21427 21421 21385 21428 21425
subst 21398 21421 21419 21426 21429
subst 21398 21419 21400 21420 21430
subst 21398 21400 21035 21418 21431
refl 21386
law 21433
subst 21397 21385 21035 21432 21434
subst 21389 21390 21049 21395 21435
+ 21371 1
* 127 21437
+ 21387 608
= 21438 21439
spec 19998 21367 19999
spec 21440 5 21441
subst 21384 21386 21049 21436 21442
refl 21381
law 21444
subst 21383 21376 21049 21443 21445
+ 1 21378
= 21379 21447
refl 21377
law 21449
subst 21448 70 5759 5763 21450
subst 21380 21381 21055 21446 21451
spec 19998 1 19999
spec 19229 21368 21453
subst 21375 21377 21055 21452 21454
subst 21375 21055 21037 21071 21455
= 21031 608
= 21030 1
+ 21368 1
+ 21372 5
= 21460 1
+ 21367 13
+ 21371 8
+ 5 21437
= 21463 21464
* 17 5616
+ 21466 8
+ 21466 1
+ 5 21468
= 21467 21469
all 21470
spec 34 21367 2410
spec 21471 1 21472
spec 21465 5 21473
+ 21367 8
+ 21371 18
= 21476 21437
refl 21475
law 21478
subst 21477 8 13 8712 21479
+ 21372 1
+ 21371 25
= 21481 21482
+ 21466 5
+ 21484 1
= 21485 21467
all 21486
spec 23 21367 2410
spec 21487 5 21488
spec 21483 1 21489
subst 21461 21475 21462 21480 21490
subst 21461 21462 21369 21474 21491
= 21030 13
= 21029 1
* 5 21044
* 17 10370
= 21496 1
+ 5 21367
spec 4524 21367 6959
* 5 5759
+ 10848 21500
* 17 5867
+ 5675 21502
= 21503 1
+ 5 21500
+ 17 21502
= 21506 25
= 21502 1
* 64 17
spec 20092 17 20093
* 59 17
* 69 127
= 21512 533
refl 21511
law 21514
subst 21513 59 64 9586 21515
= 1 21512
spec 84 17 21123
subst 21517 21511 21500 21518 21515
subst 21508 21511 21509 21516 21519
subst 21508 21509 21367 21510 21520
refl 21505
law 21522
subst 21507 21500 21367 21521 21523
+ 1 21502
= 21503 21525
refl 21501
law 21527
subst 21526 10848 5 9615 21528
subst 21504 21505 21498 21524 21529
spec 19245 5759 19246
subst 21497 21501 21498 21530 21531
subst 21497 21498 21368 21499 21532
= 21029 70
refl 705
law 21535
subst 21534 704 21044 21243 21536
subst 21494 21495 21368 21533 21537
refl 706
law 21539
subst 21493 705 21368 21538 21540
subst 21458 21459 21369 21492 21541
refl 707
law 21543
subst 21457 706 21369 21542 21544
subst 21366 21370 21037 21456 21545
refl 708
law 21547
subst 21365 707 21037 21546 21548
subst 21033 21347 21284 21364 21549
subst 21033 21284 21038 21346 21550
subst 21033 21038 710 21283 21551
gen 21552
gen 21553
gen 21554
mp 714 21028 21555
intro 21556
* 16631 5
* 17278 1
s 21559
= 21558 21560
imp 21561 89
all 21562
imp 21563 89
imp 21564 89
all 21565
imp 21566 89
= 58 321
imp 21568 89
all 21569
spec 18041 208 2410
spec 256 1 2410
mp 256 21571 21572
spec 4575 127 4585
+ 208 5
= 21575 17
spec 723 5 2410
+ 6 17
= 21578 1
+ 51 13
+ 183 5
= 1 21581
= 21581 1
+ 15420 5
= 21584 1
+ 51 18
= 21586 246
refl 2628
law 21588
subst 21587 8 13 8712 21589
+ 15420 1
+ 51 25
= 21591 21592
spec 2676 5 2677
spec 21593 1 21594
subst 21585 2628 21580 21590 21595
= 21581 13
= 183 1
spec 4524 51 6959
= 1 2382
= 15442 208
refl 2970
law 21602
subst 21601 2969 5 4967 21603
addS 5 0
law 21605
subst 2383 2970 6 21604 21606
refl 1299
law 21608
subst 21600 1299 6 21607 21609
subst 21598 1299 2673 21599 21610
refl 7
law 21612
subst 21597 6 2673 21611 21613
subst 21583 2674 21580 21596 21614
subst 21582 7 21580 21615 21613
+ 246 5
spec 2675 5 2887
= 21578 42
refl 21575
law 21620
subst 21619 208 246 2983 21621
subst 21579 21617 21580 21618 21622
subst 21579 21580 7 21616 21623
subst 21579 7 17 2410 21624
mp 21576 21577 21625
intro 21626
mp 725 21574 21627
mp 9696 21628 2410
mp 1257 21573 21629
* 18183 5
s 20951
= 21631 21632
imp 21633 89
all 21634
imp 21635 89
imp 21636 89
all 21637
imp 21638 89
* 16631 1
* 16630 16630
* 16630 21641
s 21642
= 21640 21643
imp 21644 89
all 21645
= 246 16630
imp 21647 89
all 21648
imp 21649 89
spec 653 682 2410
= 246 327
imp 21652 89
all 21653
imp 21654 89
imp 250 21655
imp 7183 21656
spec 606 183 2410
spec 21657 321 21658
mp 7179 21659 18776
mp 3434 21660 2410
mp 21650 21651 21661
* 322 486
s 21663
* 21664 5
s 20936
= 21665 21666
imp 21667 89
all 21668
imp 21669 89
imp 21670 89
all 21671
imp 21672 89
* 319 18182
* 9965 21674
+ 21675 5
* 18183 21676
= 21677 21632
imp 21678 89
all 21679
imp 21680 89
* 258 16630
* 7274 21682
+ 21683 1
spec 21671 21684 2410
* 16631 21684
* 17278 21683
s 21687
= 21686 21688
spec 21679 21683 2410
= 21677 1
* 16631 21683
+ 21692 21640
* 18183 21675
+ 21694 21631
= 21695 1
+ 21692 21643
* 18182 18182
* 18182 21698
s 21699
+ 21694 21700
= 21701 1
* 799 21683
s 21703
+ 21692 21704
* 17191 21675
s 21706
+ 21694 21707
= 21708 1
+ 16631 799
* 21710 21683
s 21711
+ 18183 17191
* 21713 21675
s 21714
* 1 21675
s 21716
= 21715 21717
= 1 17307
= 17307 1
+ 258 183
* 21721 423
s 21722
+ 319 258
* 21724 429
s 21725
= 21726 1
+ 16630 799
s 21728
= 1 21713
+ 18183 1
+ 18182 1
s 21732
= 21731 21733
spec 11 16630 2410
spec 21734 799 21735
refl 21710
law 21737
subst 21730 21710 21729 21736 21738
= 21726 208
* 21724 1
+ 330 263
= 21741 21742
+ 322 5
* 21744 1
* 322 1
+ 21746 59
= 21745 21747
all 21748
spec 80 258 2410
spec 21749 183 21750
spec 21743 423 21751
refl 21723
law 21753
subst 21740 21722 21728 21752 21754
subst 21727 21729 21710 21739 21755
s 7900
= 17307 21757
+ 258 17
s 21759
= 1 21724
addS 258 17
law 21762
refl 21721
law 21764
subst 21761 21721 21760 21763 21765
= 322 208
+ 319 127
= 1 21768
refl 21759
law 21770
subst 21769 21759 142 2410 21771
refl 319
law 21773
subst 21767 142 21759 21772 21774
subst 19372 21760 21721 21766 21775
refl 17278
law 21777
subst 21758 319 21721 21776 21778
subst 21720 21723 21710 21756 21779
subst 21719 17278 21710 21780 21778
refl 21712
law 21782
subst 21718 21710 17278 21781 21783
+ 21692 21703
s 21785
+ 21694 21706
s 21787
= 21788 208
= 1 21714
* 21713 1
* 18183 1
* 17191 1
+ 21792 21793
= 21791 21794
+ 21664 5
* 21796 1
* 21664 1
+ 21798 59
= 21797 21799
all 21800
spec 80 16631 2410
spec 21801 799 21802
spec 21795 21683 21803
refl 21711
law 21805
subst 21790 21711 21785 21804 21806
refl 21786
law 21808
subst 21789 21785 21711 21807 21809
addS 21692 21703
law 21811
subst 21709 21786 21712 21810 21812
subst 21709 21712 21688 21784 21813
+ 21694 208
= 21701 21815
= 1 21706
= 21706 1
* 183 7274
* 423 21682
* 21819 21820
* 429 21674
* 1 21822
= 21823 21699
* 258 9965
= 1 21825
= 21825 1
* 258 7260
* 319 9956
= 21829 330
refl 21828
law 21831
subst 21830 7260 423 2410 21832
+ 21371 5867
+ 5644 21834
+ 5 21835
= 1 21829
= 21829 1
+ 5 5644
* 10516 21839
* 10518 19793
= 21841 1
+ 21839 21834
+ 19793 1
+ 17 21093
= 21844 21845
spec 19124 5644 19125
spec 21846 21834 21847
* 51 21839
* 127 21839
+ 21849 21850
* 51 19793
* 142 19793
+ 21852 21853
= 21854 1
+ 21839 21850
+ 19793 21853
= 21857 21844
= 21853 1
+ 5867 21371
spec 10376 21371 10377
* 127 5644
+ 163 21862
* 142 2041
+ 161 21864
= 21865 1
+ 5867 21862
+ 2036 21864
= 21868 10374
= 21864 1
* 5 655
* 17 1895
= 21872 70
refl 21871
law 21874
subst 21873 655 2041 6264 21875
* 5867 17
spec 6165 17 6171
* 163 17
* 161 127
= 21880 533
refl 21879
law 21882
subst 21881 163 5867 6178 21883
= 1 21880
spec 6184 17 6190
subst 21885 21879 21862 21886 21883
subst 21870 21879 21877 21884 21887
subst 21870 21877 21871 21878 21888
subst 21870 21871 21371 21876 21889
refl 21867
law 21891
subst 21869 21862 21371 21890 21892
+ 1 21864
= 21865 21894
refl 21863
law 21896
subst 21895 163 5867 6178 21897
subst 21866 21867 21860 21893 21898
* 142 25
+ 161 1823
= 21900 21901
* 321 8
+ 1788 1790
= 21903 21904
all 21905
spec 74 127 2410
spec 21906 5 21907
spec 21902 5644 21908
subst 21859 21863 21860 21899 21909
subst 21859 21860 21834 21861 21910
refl 21856
law 21912
subst 21858 21850 21834 21911 21913
+ 1 21853
= 21854 21915
= 21852 1
* 51 5644
+ 408 21918
+ 10205 20531
= 21920 1
+ 5 21918
+ 17 20531
= 21923 25
spec 56 5644 2410
refl 21922
law 21926
subst 21924 21918 5644 21925 21927
+ 1 20531
= 21920 21929
refl 21919
law 21931
subst 21930 408 5 10532 21932
subst 21921 21922 21839 21928 21933
spec 20551 5644 20552
subst 21917 21919 21839 21934 21935
refl 21851
law 21937
subst 21916 21849 21839 21936 21938
subst 21855 21856 21843 21914 21939
spec 10539 21839 10540
subst 21842 21851 21843 21940 21941
subst 21842 21843 21836 21848 21942
* 10516 7260
* 10518 9956
= 21945 10537
= 9956 1
* 15420 5
* 10516 17
= 21949 1
+ 408 69
+ 10205 655
= 21952 1
+ 5 69
+ 17 655
= 21955 25
refl 21954
law 21957
subst 21956 69 5644 5647 21958
= 21952 21396
refl 21951
law 21961
subst 21960 408 5 10532 21962
subst 21953 21954 21839 21959 21963
= 20621 20624
spec 2815 17 2816
spec 21965 5 21966
subst 21950 21951 21839 21964 21967
= 9956 5759
refl 7260
law 21970
subst 21969 183 15420 15453 21971
subst 21947 21948 21839 21968 21972
refl 21944
law 21974
subst 21946 7260 21839 21973 21975
* 1 9956
= 21829 21977
subst 21978 258 10516 10560 21832
subst 21838 21944 21840 21976 21979
subst 21838 21840 21836 21943 21980
subst 21837 21828 21836 21981 21832
* 15420 10513
+ 17 2036
* 10516 21984
= 21985 1
+ 5644 21371
+ 10513 21987
+ 2041 21466
+ 21984 21989
= 21990 1
+ 5867 21987
+ 5 21992
+ 2036 21989
+ 17 21994
= 21995 25
= 21994 1
+ 5644 21860
+ 2036 21466
+ 2041 21999
= 22000 21093
refl 21998
law 22002
subst 22001 21860 21834 21861 22003
+ 2036 21093
+ 2041 10374
= 22005 22006
+ 982 8
+ 982 1
+ 5 22009
= 22008 22010
all 22011
spec 34 5867 2410
spec 22012 5644 22013
spec 22007 21371 22014
subst 21997 21998 21835 22004 22015
refl 21993
law 22017
subst 21996 21992 21835 22016 22018
+ 21984 1
+ 17 10374
= 22020 22021
spec 19124 5867 19125
spec 22022 21987 22023
subst 21991 21993 21836 22019 22024
* 51 10513
* 17 10513
+ 22026 22027
* 51 21984
* 127 21984
+ 22029 22030
= 22031 1
+ 10513 22027
+ 21984 22030
= 22034 22020
= 22030 1
+ 69 21502
* 127 2036
+ 655 22038
= 22039 1
+ 5644 21502
+ 2041 22038
= 22042 21093
= 22038 1
* 5644 127
spec 8020 127 8021
* 655 142
= 22047 6175
refl 21512
law 22049
subst 22048 69 5644 5647 22050
= 1 22047
spec 8030 127 8031
subst 22052 21512 21502 22053 22050
subst 22044 21512 22045 22051 22054
subst 22044 22045 21371 22046 22055
refl 22041
law 22057
subst 22043 21502 21371 22056 22058
+ 1 22038
= 22039 22060
refl 22037
law 22062
subst 22061 69 5644 5647 22063
subst 22040 22041 21987 22059 22064
* 127 25
+ 655 608
= 22066 22067
spec 19998 5 19999
spec 22068 5867 22069
subst 22036 22037 21987 22065 22070
refl 22033
law 22072
subst 22035 22027 21987 22071 22073
+ 1 22030
= 22031 22075
= 22029 1
+ 408 21183
* 51 2036
+ 10205 22079
= 22080 1
+ 5 21183
+ 17 22079
= 22083 25
spec 56 5867 2410
refl 22082
law 22086
subst 22084 21183 5867 22085 22087
+ 1 22079
= 22080 22089
refl 22078
law 22091
subst 22090 408 5 10532 22092
subst 22081 22082 10513 22088 22093
spec 20551 5867 20552
subst 22077 22078 10513 22094 22095
refl 22028
law 22097
subst 22076 22026 10513 22096 22098
subst 22032 22033 21988 22074 22099
spec 21965 10513 21966
subst 21986 22028 21988 22100 22101
subst 21986 21988 21836 22025 22102
* 15420 7274
* 10516 9965
= 22105 20621
refl 22104
law 22107
subst 22106 7274 10513 10564 22108
* 1 9965
= 21825 22110
refl 21819
law 22112
subst 22111 183 15420 15453 22113
subst 21827 22104 21983 22109 22114
subst 21827 21983 21836 22103 22115
subst 21827 21836 21828 21982 22116
subst 21827 21828 16630 21833 22117
subst 21826 21819 16630 22118 22113
* 18182 1
= 22120 21699
= 1 21822
= 21822 1
* 423 258
* 22124 16630
* 429 319
* 22126 18182
* 1 18182
= 22127 22128
spec 7901 258 7902
refl 22125
law 22131
subst 22129 22124 16630 22130 22132
= 1 22127
* 22126 1
* 429 330
= 22135 22136
spec 7927 258 7928
spec 22137 16630 22138
subst 22134 22125 21820 22139 22132
subst 22123 22125 21641 22133 22140
refl 21820
law 22142
subst 22122 21820 21641 22141 22143
refl 21642
law 22145
subst 22121 21641 21820 22144 22146
subst 21824 16630 21819 22119 22147
* 9965 1
* 17191 22149
* 21825 3466
= 22150 22151
* 17237 59
* 327 3521
= 22153 22154
all 22155
* 9418 59
* 506 70
= 22157 22158
all 22159
all 22160
spec 661 183 2410
spec 22161 423 22162
spec 22156 7274 22163
spec 22152 21682 22164
subst 21818 21821 21642 22148 22165
refl 21703
law 22167
subst 21817 21703 21642 22166 22168
refl 21697
law 22170
subst 21816 21642 21703 22169 22171
subst 21702 21705 21688 21814 22172
+ 21694 1
= 21695 22174
refl 21693
law 22176
subst 22175 21640 21643 2410 22177
subst 21696 21697 21688 22173 22178
+ 21675 1
* 18183 22180
+ 21694 21792
= 22181 22182
* 21664 8
+ 21665 21798
= 22184 22185
all 22186
spec 74 16631 2410
spec 22187 21683 22188
spec 22183 1 22189
subst 21691 21693 21688 22179 22190
mp 21689 21690 22191
intro 22192
mp 21681 21685 22193
intro 22194
mp 21673 2410 22195
intro 22196
gen 22197
mp 21646 21662 22198
intro 22199
dne 22200
mp 21639 2410 22201
intro 22202
gen 22203
mp 21570 21630 22204
intro 22205
dne 22206
mp 21567 2410 22207
intro 22208
gen 22209
mp 314 2410 22210
intro 22211
dne 22212
intro 22213
intro 22214
intro 22215
intro 22216
gen 22217
gen 22218
gen 22219
gen 22220
mp 703 21557 22221
intro 22222
* 1895 69
= 22224 1
* 127 83
* 127 69
* 142 22227
= 22228 1
* 127 20091
* 161 163
= 1 22231
spec 6184 70 6190
refl 657
law 22234
subst 22232 657 22230 22233 22235
= 22228 1823
= 22227 1
* 17 163
= 1 22239
= 22239 1
= 22239 70
refl 20091
law 22243
subst 22242 70 5759 5763 22244
subst 22241 21500 21367 21521 22245
subst 22240 20091 21367 22246 22244
* 17 64
= 21862 1
* 1 69
= 21871 59
refl 22250
law 22252
subst 22251 69 5644 5647 22253
* 5759 5
spec 6301 5 6302
* 70 5
= 21879 5759
refl 22257
law 22259
subst 22258 70 5759 5763 22260
= 1 21879
spec 6168 5 6312
subst 22262 22257 22248 22263 22260
subst 22249 22257 22255 22261 22264
subst 22249 22255 22250 22256 22265
subst 22249 22250 21367 22254 22266
= 22227 608
refl 83
law 22269
subst 22268 59 64 9586 22270
subst 22238 22248 21367 22267 22271
subst 22238 21367 20091 22247 22272
refl 22226
law 22274
subst 22237 83 20091 22273 22275
subst 22229 22230 657 22236 22276
spec 20467 59 20468
subst 22225 22226 657 22277 22278
gen 22279
gen 22280
gen 22281
gen 22282
mp 662 22223 22283
intro 22284
* 17 1655
s 22286
= 7263 22287
imp 22288 89
all 22289
imp 22290 89
s 59
* 6 22292
= 22293 648
spec 22289 22292 2410
s 64
* 208 22296
* 1 9404
s 22298
= 22297 22299
* 6 5
s 22301
* 10731 22302
= 22303 1
+ 9404 22298
+ 9404 22305
+ 9404 22306
+ 1 22307
+ 1 22308
+ 1 22309
+ 51 22310
+ 51 22311
* 208 9916
s 22313
* 6 1529
s 22315
= 1 22316
= 22316 1
+ 22311 51
+ 646 647
+ 646 22320
+ 646 22321
+ 5 22322
+ 5 22323
+ 5 22324
+ 51 22325
+ 22326 51
= 22327 1
+ 22310 51
+ 51 22329
+ 22325 51
+ 51 22331
= 22332 246
= 22331 1
+ 51 22309
+ 1 22335
spec 2629 22309 2631
+ 22309 51
+ 1 22338
+ 22324 51
+ 5 22340
= 22341 8
= 22340 1
+ 51 22308
+ 1 22344
spec 2629 22308 2631
+ 22308 51
+ 1 22347
+ 22323 51
+ 5 22349
= 22350 8
= 22349 1
+ 51 22307
+ 1 22353
spec 2629 22307 2631
+ 22307 51
+ 1 22356
+ 22322 51
+ 5 22358
= 22359 8
= 22358 1
+ 51 22306
+ 9404 22362
+ 646 246
= 22364 10926
spec 10917 51 10918
spec 22365 22306 22366
+ 22306 51
+ 9404 22368
+ 22321 51
+ 646 22370
= 22371 1535
= 22370 1
+ 51 22305
+ 9404 22374
spec 22365 22305 22366
+ 22305 51
+ 9404 22377
+ 22320 51
+ 646 22379
= 22380 1535
= 22379 1
+ 51 22298
+ 9404 22383
spec 22365 22298 22366
+ 22298 51
+ 9404 22386
+ 647 51
+ 646 22388
= 22389 1535
+ 647 1
+ 1 647
= 22391 22392
spec 15 22298 2410
spec 22393 51 22394
refl 22387
law 22396
subst 22390 22386 22383 22395 22397
+ 22320 1
+ 646 22391
= 22399 22400
+ 1655 5
+ 22402 1
= 22403 10914
all 22404
spec 23 9404 2410
spec 22405 22298 22406
spec 22401 51 22407
subst 22382 22387 22384 22398 22408
subst 22382 22384 22374 22385 22409
refl 22378
law 22411
subst 22381 22377 22374 22410 22412
+ 22321 1
+ 646 22399
= 22414 22415
spec 22405 22305 22406
spec 22416 51 22417
subst 22373 22378 22375 22413 22418
subst 22373 22375 22362 22376 22419
refl 22369
law 22421
subst 22372 22368 22362 22420 22422
+ 22322 1
+ 646 22414
= 22424 22425
spec 22405 22306 22406
spec 22426 51 22427
subst 22361 22369 22363 22423 22428
subst 22361 22363 22353 22367 22429
refl 22357
law 22431
subst 22360 22356 22353 22430 22432
+ 22323 1
+ 5 22424
= 22434 22435
spec 22 22307 2652
spec 22436 51 22437
subst 22352 22357 22354 22433 22438
subst 22352 22354 22344 22355 22439
refl 22348
law 22441
subst 22351 22347 22344 22440 22442
+ 22324 1
+ 5 22434
= 22444 22445
spec 22 22308 2652
spec 22446 51 22447
subst 22343 22348 22345 22443 22448
subst 22343 22345 22335 22346 22449
refl 22339
law 22451
subst 22342 22338 22335 22450 22452
+ 22325 1
+ 5 22444
= 22454 22455
spec 22 22309 2652
spec 22456 51 22457
subst 22334 22339 22336 22453 22458
subst 22334 22336 22311 22337 22459
refl 22330
law 22461
subst 22333 22329 22311 22460 22462
+ 22326 1
+ 51 22454
= 22464 22465
spec 2676 22310 2677
spec 22466 51 22467
subst 22328 22330 22312 22463 22468
s 22311
= 1 22327
+ 22311 0
s 22472
+ 22326 0
s 22474
= 22475 208
add0 22311
law 22477
refl 22473
law 22479
subst 22476 22472 22311 22478 22480
addS 22311 0
law 22482
subst 22328 22473 22470 22481 22483
refl 22319
law 22485
subst 22471 22319 22470 22484 22486
= 22316 208
= 22315 1
* 246 10831
+ 5 646
+ 5 22491
+ 51 22492
* 2673 22493
= 22494 1
+ 1 22306
+ 10831 22496
+ 5 22321
+ 22493 22498
= 22499 1
+ 10830 22496
+ 51 22501
+ 22492 22498
+ 51 22503
= 22504 246
= 22503 1
+ 10829 22496
+ 1 22507
+ 22491 22498
+ 5 22509
= 22510 8
= 22509 1
+ 9404 22496
+ 1 22513
+ 646 22498
+ 5 22515
= 22516 8
spec 10913 22306 10919
refl 22514
law 22519
subst 22517 22513 22308 22518 22520
+ 22491 1
= 22522 10912
spec 22 9404 2652
spec 22523 22496 22524
subst 22512 22514 22309 22521 22525
refl 22508
law 22527
subst 22511 22507 22309 22526 22528
+ 22492 1
+ 5 22522
= 22530 22531
spec 22 10829 2652
spec 22532 22496 22533
subst 22506 22508 22310 22529 22534
refl 22502
law 22536
subst 22505 22501 22310 22535 22537
+ 22493 1
+ 51 22530
= 22539 22540
spec 2676 10830 2677
spec 22541 22496 22542
subst 22500 22502 22311 22538 22543
* 51 10831
* 1 10831
+ 22545 22546
* 51 22493
* 5 22493
+ 22548 22549
= 22550 1
+ 10831 22546
+ 22493 22549
= 22553 22539
= 22549 1
* 1 10830
+ 52 22556
* 5 22492
+ 10848 22558
= 22559 1
+ 1 22556
+ 5 22558
= 22562 8
= 22558 1
* 1 10829
+ 9404 22565
* 5 22491
+ 646 22567
= 22568 1535
* 5 8
+ 646 59
= 22570 22571
spec 73 1 10859
spec 22572 9404 22573
refl 22566
law 22575
subst 22569 22565 22305 22574 22576
spec 22572 10829 22573
subst 22564 22566 22306 22577 22578
refl 22561
law 22580
subst 22563 22556 22306 22579 22581
+ 1 22558
= 22559 22583
refl 22557
law 22585
subst 22584 52 1 10852 22586
subst 22560 22561 22496 22582 22587
spec 10858 10830 10860
subst 22555 22557 22496 22588 22589
refl 22552
law 22591
subst 22554 22546 22496 22590 22592
+ 1 22549
= 22550 22594
= 22548 1
* 51 10830
+ 1515 22597
* 51 22492
+ 1515 22599
= 22600 1
+ 51 22597
+ 51 22599
= 22603 246
= 22599 1
* 51 10829
+ 55 22606
* 51 22491
+ 408 22608
= 22609 1
+ 1 22606
+ 5 22608
= 22612 8
= 22608 1
* 51 9404
+ 55 22615
* 51 646
+ 408 22617
= 22618 1
+ 1 22615
+ 5 22617
= 22621 8
spec 56 9404 2410
refl 22620
law 22624
subst 22622 22615 9404 22623 22625
+ 1 22617
= 22618 22627
refl 22616
law 22629
subst 22628 55 1 2801 22630
subst 22619 22620 10829 22626 22631
spec 2931 9404 13182
subst 22614 22616 10829 22632 22633
refl 22611
law 22635
subst 22613 22606 10829 22634 22636
+ 1 22608
= 22609 22638
refl 22607
law 22640
subst 22639 55 1 2801 22641
subst 22610 22611 10830 22637 22642
spec 2931 10829 13182
subst 22605 22607 10830 22643 22644
refl 22602
law 22646
subst 22604 22597 10830 22645 22647
+ 1 22599
= 22600 22649
refl 22598
law 22651
subst 22650 1515 51 2923 22652
subst 22601 22602 10831 22648 22653
spec 2928 10830 2934
subst 22596 22598 10831 22654 22655
refl 22547
law 22657
subst 22595 22545 10831 22656 22658
subst 22551 22552 22497 22593 22659
spec 2814 10831 10872
subst 22495 22547 22497 22660 22661
subst 22495 22497 22311 22544 22662
* 246 9916
* 2673 1529
= 22665 2812
refl 22664
law 22667
subst 22666 9916 10831 10887 22668
* 1 1529
= 22315 22670
refl 22313
law 22672
subst 22671 208 246 2983 22673
subst 22489 22664 22490 22669 22674
subst 22489 22490 22311 22663 22675
refl 22314
law 22677
subst 22488 22313 22311 22676 22678
subst 22318 22470 22319 22487 22679
subst 22318 22319 22312 22469 22680
subst 22317 22314 22312 22681 22678
+ 51 10829
* 2717 22683
+ 51 22491
* 2719 22685
= 22686 1
+ 1 22496
+ 51 22688
+ 22683 22689
+ 5 22498
+ 51 22691
+ 22685 22692
= 22693 1
+ 10829 22689
+ 51 22695
+ 22491 22692
+ 51 22697
= 22698 246
= 22697 1
+ 9404 22689
+ 1 22701
+ 646 22692
+ 5 22703
= 22704 8
= 22703 1
+ 9404 22688
+ 51 22707
+ 646 22691
+ 51 22709
= 22710 246
= 22709 1
spec 10913 22496 10919
subst 22712 22514 22309 22521 22713
refl 22708
law 22715
subst 22711 22707 22309 22714 22716
spec 22365 22688 22366
subst 22706 22708 22335 22717 22718
refl 22702
law 22720
subst 22705 22701 22335 22719 22721
spec 22523 22689 22524
subst 22700 22702 22336 22722 22723
subst 22700 22336 22311 22337 22724
refl 22696
law 22726
subst 22699 22695 22311 22725 22727
+ 22685 1
+ 51 22522
= 22729 22730
spec 2676 10829 2677
spec 22731 22689 22732
subst 22694 22696 22312 22728 22733
* 51 22683
* 246 22683
+ 22735 22736
* 51 22685
* 2673 22685
+ 22738 22739
= 22740 1
+ 22683 22736
+ 22685 22739
= 22743 22729
= 22739 1
+ 1 22305
+ 22683 22746
+ 5 22320
+ 22685 22748
= 22749 1
+ 10829 22746
+ 51 22751
+ 22491 22748
+ 51 22753
= 22754 246
= 22753 1
+ 9404 22746
+ 1 22757
+ 646 22748
+ 5 22759
= 22760 8
spec 10913 22305 10919
refl 22758
law 22763
subst 22761 22757 22496 22762 22764
spec 22523 22746 22524
subst 22756 22758 22688 22765 22766
refl 22752
law 22768
subst 22755 22751 22688 22767 22769
spec 22731 22746 22732
subst 22750 22752 22689 22770 22771
* 1 22683
+ 22735 22773
* 5 22685
+ 22738 22775
= 22776 1
+ 22683 22773
+ 22685 22775
= 22779 22729
= 22775 1
+ 52 22565
+ 10848 22567
= 22783 1
+ 1 22565
+ 5 22567
= 22786 8
refl 22785
law 22788
subst 22787 22565 22305 22574 22789
+ 1 22567
= 22783 22791
refl 22782
law 22793
subst 22792 52 1 10852 22794
subst 22784 22785 22746 22790 22795
spec 10858 10829 10860
subst 22781 22782 22746 22796 22797
refl 22778
law 22799
subst 22780 22773 22746 22798 22800
+ 1 22775
= 22776 22802
= 22738 1
+ 1515 22606
+ 1515 22608
= 22806 1
+ 51 22606
+ 51 22608
= 22809 246
refl 22808
law 22811
subst 22810 22606 10829 22634 22812
= 22806 22638
refl 22805
law 22815
subst 22814 1515 51 2923 22816
subst 22807 22808 22683 22813 22817
spec 2928 10829 2934
subst 22804 22805 22683 22818 22819
refl 22774
law 22821
subst 22803 22735 22683 22820 22822
subst 22777 22778 22747 22801 22823
spec 2814 22683 10872
subst 22745 22774 22747 22824 22825
subst 22745 22747 22689 22772 22826
refl 22742
law 22828
subst 22744 22736 22689 22827 22829
+ 1 22739
= 22740 22831
refl 22737
law 22833
subst 22832 22735 22683 22820 22834
subst 22741 22742 22690 22830 22835
* 2719 1
+ 55 2812
= 22837 22838
spec 2815 246 2816
spec 22839 22683 22840
subst 22687 22737 22690 22836 22841
subst 22687 22690 22312 22734 22842
* 208 1
s 22844
* 2717 22845
* 2719 22302
= 22847 22837
= 22302 1
+ 10829 51
+ 22491 51
= 22851 1
+ 1 10889
spec 2629 9404 2631
+ 1 10934
+ 5 10936
= 22856 8
refl 22855
law 22858
subst 22857 10934 10889 10935 22859
spec 22523 51 22524
subst 22852 22855 22853 22860 22861
subst 22852 22853 22683 22854 22862
s 10829
= 1 22851
+ 10829 0
s 22866
+ 22491 0
s 22868
= 22869 208
add0 10829
law 22871
refl 22867
law 22873
subst 22870 22866 10829 22872 22874
addS 10829 0
law 22876
subst 22852 22867 22864 22875 22877
refl 22850
law 22879
subst 22865 22850 22864 22878 22880
= 22302 208
= 22301 1
* 246 1
* 2673 5
= 22885 1
+ 55 9404
+ 408 646
= 22888 10850
refl 22887
law 22890
subst 22889 55 1 2801 22891
spec 2814 1 10872
subst 22886 22887 10829 22892 22893
= 22301 64
refl 22844
law 22896
subst 22895 208 246 2983 22897
subst 22883 22884 10829 22894 22898
refl 22845
law 22900
subst 22882 22844 10829 22899 22901
subst 22849 22864 22850 22881 22902
subst 22849 22850 22683 22863 22903
refl 22846
law 22905
subst 22848 22845 22683 22904 22906
* 1 22302
= 22303 22908
s 208
= 10731 1
+ 246 51
+ 2673 51
= 22913 1
spec 2675 51 2887
subst 22914 2737 2717 2742 22915
s 246
= 1 22913
+ 246 0
s 22919
+ 2673 0
s 22921
= 22922 208
add0 246
law 22924
refl 22920
law 22926
subst 22923 22919 246 22925 22927
addS 246 0
law 22929
subst 22914 22920 22917 22928 22930
refl 22912
law 22932
subst 22918 22912 22917 22931 22933
= 10731 208
refl 22910
law 22936
subst 22935 208 246 2983 22937
subst 22911 22917 22912 22934 22938
subst 22911 22912 2717 22916 22939
* 22910 22845
refl 22941
law 22942
subst 22909 22910 2717 22940 22943
subst 22304 22846 22684 22907 22944
subst 22304 22684 22312 22843 22945
subst 22304 22312 22314 22682 22946
subst 22300 208 5 11156 22947
mp 22294 22295 22948
intro 22949
mp 22291 2410 22950
intro 22951
gen 22952
mp 211 11149 22953
intro 22954
dne 22955
intro 22956
gen 22957
mp 654 22285 22958
intro 22959
imp 10766 631
imp 250 22961
all 22962
imp 22963 635
imp 22964 89
imp 22965 89
imp 250 22966
imp 22967 89
imp 22968 89
all 22969
imp 22970 89
imp 643 22971
all 22972
imp 1723 631
imp 250 22974
all 22975
imp 22976 215
imp 22977 89
imp 22978 89
imp 250 22979
imp 22980 89
imp 22981 89
all 22982
imp 22983 89
ind 643
= 59 183
imp 22986 89
all 22987
imp 22988 89
imp 1723 22989
imp 250 22990
all 22991
imp 117 89
imp 22992 22993
imp 22994 89
imp 22995 89
imp 256 22996
imp 22997 89
spec 22982 208 2410
mp 256 2410 21572
spec 7188 1 7189
spec 7187 0 23001
mp 250 23002 2410
mp 1723 23003 2410
mp 11410 11411 23004
intro 23005
dne 23006
intro 23007
intro 23008
gen 23009
mp 22992 2410 23010
mp 117 23011 18548
intro 23012
mp 22995 23000 23013
intro 23014
mp 22998 22999 23015
intro 23016
mp 22984 22985 23017
= 8 319
imp 23019 89
all 23020
imp 23021 89
imp 23022 631
imp 250 23023
all 23024
imp 23025 9727
imp 23026 89
imp 23027 89
imp 250 23028
imp 23029 89
imp 23030 89
all 23031
imp 23032 89
* 5 183
= 246 23034
imp 23035 89
all 23036
imp 23037 89
* 17 258
= 59 23039
imp 23040 89
all 23041
imp 23042 89
imp 10766 23043
imp 250 23044
all 23045
= 128 23034
imp 23047 89
all 23048
imp 23049 89
imp 23050 89
imp 23046 23051
imp 23052 89
imp 23053 89
imp 23038 23054
imp 23055 89
spec 23031 2987 2410
spec 605 6 14496
mp 250 23058 2410
spec 256 5 2410
mp 14007 23059 23060
mp 23038 2410 23061
= 1 183
imp 23063 89
spec 5660 183 5662
imp 670 718
imp 250 23066
spec 23067 1 2410
mp 250 23068 2410
spec 621 17 3043
spec 224 183 10024
mp 10766 23071 2410
mp 23064 23072 2410
mp 262 23070 23073
mp 627 23069 23074
mp 631 23065 23075
mp 23043 2410 23076
intro 23077
= 64 23034
spec 23041 5 2410
= 5759 23039
subst 1499 1 183 2410 3925
* 1 258
= 263 23083
spec 66 183 2410
spec 23084 5 23085
subst 23081 183 1 23082 23086
mp 23079 23080 23087
intro 23088
mp 23043 2410 23089
intro 23090
mp 23064 23078 23091
intro 23092
dne 23093
intro 23094
intro 23095
gen 23096
mp 23046 2410 23097
= 8 23034
imp 23099 89
all 23100
imp 23101 89
spec 17730 1 17731
spec 4674 2987 23103
mp 136 23104 2410
spec 550 1 2410
spec 549 6 23106
mp 14007 23107 23060
mp 23102 23105 23108
mp 23050 23098 23109
intro 23110
mp 23053 23062 23111
intro 23112
mp 23056 23057 23113
intro 23114
intro 23115
mp 136 2410 2410
intro 23117
intro 23118
mp 636 2410 23119
intro 23120
dne 23121
mp 136 23116 23122
intro 23123
mp 634 2410 2410
intro 23125
intro 23126
mp 636 2410 23127
intro 23128
dne 23129
mp 634 23124 23130
intro 23131
mp 637 2410 2410
intro 23133
intro 23134
mp 639 2410 23135
intro 23136
dne 23137
mp 637 23132 23138
intro 23139
mp 639 2410 17897
intro 23141
dne 23142
mp 250 23140 23143
intro 23144
mp 640 23145 2410
mp 23033 2410 23146
intro 23147
gen 23148
mp 642 2410 23149
intro 23150
dne 23151
intro 23152
gen 23153
mp 22973 23018 23154
gen 23155
mp 645 22960 23156
intro 23157
+ 2382 1
= 23159 1299
imp 23160 89
all 23161
imp 23162 89
= 5103 18
imp 23164 89
all 23165
imp 23166 89
imp 23167 4672
all 23168
spec 181 5 2410
spec 23169 1 23170
spec 179 51 23171
= 184 1299
imp 23173 89
all 23174
imp 23175 89
= 23159 183
imp 23177 89
all 23178
imp 23179 89
+ 1294 1
= 23181 258
imp 23182 89
all 23183
imp 23184 89
= 23181 5
imp 23186 89
all 23187
imp 23188 89
imp 4506 23189
imp 23185 23190
+ 2584 1
= 23192 17
imp 23193 89
all 23194
imp 23195 89
= 23192 5
imp 23197 89
all 23198
imp 23199 89
imp 123 23200
imp 23196 23201
all 23202
spec 140 1299 2410
spec 23203 6 23204
spec 23191 1414 23205
= 1299 6
imp 2383 23189
spec 125 1299 2410
spec 23208 6 23209
refl 6
law 23211
subst 23063 6 2673 21611 23212
subst 2383 2673 6 23213 21599
mp 23207 23210 23214
mp 23180 23206 23215
= 7 1299
imp 23217 89
all 23218
imp 23219 89
spec 9527 1414 9528
mp 188 23221 2410
= 208 1414
spec 10222 1414 10223
subst 2965 1414 246 2645 2981
subst 2964 246 1414 23225 2983
mp 23223 23224 23226
mp 23220 23222 23227
mp 23176 23216 23228
mp 23163 23172 23229
intro 23230
gen 23231
gen 23232
mp 623 23158 23233
intro 23234
= 1823 655
imp 23236 89
all 23237
imp 23238 89
* 127 64
= 23240 69
spec 23237 64 2410
* 142 5644
= 23243 1
* 608 5
* 1821 17
= 23246 5759
refl 23245
law 23248
subst 23247 608 17 2410 23249
= 1 23246
spec 6284 5 6285
subst 23251 23245 23240 23252 23249
subst 23244 23245 69 23250 23253
mp 23241 23242 23254
intro 23255
mp 23239 2410 23256
intro 23257
gen 23258
mp 611 2410 23259
intro 23260
dne 23261
intro 23262
gen 23263
gen 23264
gen 23265
mp 620 23235 23266
intro 23267
+ 1515 1
= 23269 69
imp 23270 89
all 23271
imp 23272 89
= 23269 5
imp 23274 89
all 23275
imp 23276 89
imp 23277 250
imp 1519 23278
spec 7188 1515 7189
spec 23279 59 23280
= 51 1515
imp 3050 250
spec 125 51 2410
spec 23283 1515 23284
mp 23282 23285 10998
mp 1519 23281 23286
= 23269 163
imp 23288 89
all 23289
imp 23290 89
imp 250 23291
imp 780 23292
= 18756 1821
imp 23294 89
all 23295
imp 23296 89
imp 123 23297
imp 666 23298
all 23299
spec 18771 5 18772
spec 23300 51 23301
spec 23293 1 23302
mp 599 23303 2410
mp 250 23304 2410
mp 23273 23287 23305
intro 23306
intro 23307
gen 23308
gen 23309
mp 607 23268 23310
intro 23311
= 51 415
imp 23313 89
all 23314
imp 23315 89
imp 23316 89
imp 413 23317
imp 23318 89
= 51 293
imp 23320 89
all 23321
imp 23322 89
imp 23323 89
imp 282 23324
imp 23325 89
s 5868
+ 23327 1
= 23328 435
imp 23329 89
all 23330
imp 23331 89
+ 440 5868
= 51 23333
imp 23334 89
all 23335
imp 23336 89
imp 23337 89
imp 23332 23338
imp 23339 89
imp 23326 23340
imp 563 23341
all 23342
all 23343
imp 23319 89
imp 23344 23345
imp 23346 89
imp 23347 89
imp 23319 23348
imp 23349 89
imp 23350 89
all 23351
imp 23352 89
spec 592 51 2410
s 1515
= 407 23355
imp 23356 89
all 23357
imp 23358 89
* 1 23355
+ 23360 51
= 51 23361
imp 23362 89
all 23363
imp 23364 89
imp 23365 89
imp 23359 23366
imp 23367 89
* 183 51
s 23369
= 7 23370
imp 23371 89
all 23372
imp 23373 89
* 1 23370
+ 23375 5
= 51 23376
imp 23377 89
all 23378
imp 23379 89
imp 23380 89
imp 23374 23381
imp 23382 89
+ 10385 1
* 433 51
s 23385
= 23384 23386
imp 23387 89
all 23388
imp 23389 89
* 1 23386
+ 23391 5867
= 51 23392
imp 23393 89
all 23394
imp 23395 89
imp 23396 89
imp 23390 23397
imp 23398 89
imp 23383 23399
imp 563 23400
all 23401
all 23402
imp 23368 89
imp 23403 23404
imp 23405 89
imp 23406 89
imp 23368 23407
imp 23408 89
spec 23351 51 2410
+ 406 0
= 23411 23355
spec 23357 0 2410
= 23411 1
= 1 23355
= 23355 1
= 23355 208
refl 23355
law 23418
subst 23417 1515 51 2923 23419
subst 23416 406 2692 2775 23420
subst 23415 23355 2692 23421 23419
= 23411 2967
refl 23411
law 23424
subst 23423 406 2692 2775 23425
subst 23414 2843 2692 2847 23426
subst 23414 2692 23355 23422 23427
mp 23412 23413 23428
intro 23429
mp 23359 2410 23430
* 0 23355
+ 23432 51
= 51 23433
spec 23363 0 2410
= 1 23433
= 23433 1
+ 0 51
spec 3 51 2410
= 23433 1414
= 23432 1
* 0 2692
spec 49 2692 2410
= 23432 48
refl 23432
law 23445
subst 23444 23355 2692 23421 23446
subst 23441 23442 0 23443 23447
refl 23433
law 23449
subst 23440 23432 0 23448 23450
subst 23437 23438 51 23439 23451
subst 23436 23433 51 23452 23450
mp 23434 23435 23453
intro 23454
mp 23365 23431 23455
intro 23456
mp 23368 2410 23457
mp 23403 2410 17977
mp 23368 23459 23457
intro 23460
mp 23406 23458 23461
intro 23462
mp 23409 23410 23463
intro 23464
mp 23353 23354 23465
intro 23466
gen 23467
mp 595 23312 23468
intro 23469
= 6806 17
imp 23471 89
all 23472
imp 23473 89
= 128 163
imp 23475 89
all 23476
imp 23477 89
= 143 161
imp 23479 89
all 23480
imp 23481 89
= 162 5
imp 23483 89
all 23484
imp 23485 89
imp 23486 846
imp 23482 23487
spec 17730 70 17731
spec 23488 5 23489
= 143 1821
imp 23491 89
all 23492
imp 23493 89
imp 250 23494
spec 550 17 2410
spec 23495 1 23496
mp 250 23497 7464
mp 23478 23490 23498
imp 7809 23486
spec 125 70 2410
spec 23500 5 23501
mp 552 23502 2410
mp 23474 23499 23503
intro 23504
= 163 608
subst 23506 1 0 2410 5765
subst 7809 3641 0 6856 23507
subst 1911 70 0 23508 7822
mp 1252 2410 23509
intro 23510
mp 207 23505 23511
mp 132 2410 23512
intro 23513
gen 23514
mp 554 2410 23515
intro 23516
dne 23517
intro 23518
intro 23519
gen 23520
gen 23521
mp 559 23470 23522
intro 23523
+ 5675 1
= 23525 69
imp 23526 89
all 23527
imp 23528 89
= 25 5675
imp 23530 89
all 23531
imp 23532 89
= 128 19986
imp 23534 89
all 23535
imp 23536 89
+ 19986 1
= 23538 5
imp 23539 89
all 23540
imp 23541 89
imp 23542 136
imp 23537 23543
spec 4675 10848 4676
spec 23544 59 23545
= 5 10848
imp 1911 136
spec 125 5 2410
spec 23548 10848 23549
= 1 5675
refl 10848
law 23552
subst 23551 10848 5 9615 23553
mp 23547 23550 23554
mp 23533 23546 23555
= 23538 163
imp 23557 89
all 23558
imp 23559 89
imp 250 23560
imp 4731 23561
= 162 1821
imp 23563 89
all 23564
imp 23565 89
imp 123 23566
imp 4735 23567
all 23568
spec 9721 5 9722
spec 23569 51 23570
spec 23562 1 23571
mp 6405 23572 6427
mp 250 23573 2410
mp 23529 23556 23574
intro 23575
gen 23576
gen 23577
mp 551 23524 23578
intro 23579
imp 15780 89
= 127 5068
imp 23582 89
imp 15825 23583
imp 23584 89
imp 23585 89
all 23586
imp 23587 89
s 9418
= 7 23589
imp 23590 89
all 23591
imp 23592 89
* 1 23589
+ 23594 5
= 127 23595
imp 23596 89
all 23597
imp 23598 89
imp 23599 89
imp 23593 23600
imp 23601 89
imp 23602 89
all 23603
imp 16486 89
all 23605
imp 23606 89
all 23607
spec 310 5 2410
spec 23608 1 23609
spec 308 127 23610
= 142 5112
imp 23612 89
imp 15945 23613
imp 23614 89
imp 23615 89
all 23616
imp 23617 89
spec 23616 1 2410
= 142 415
imp 23620 89
all 23621
imp 23622 89
imp 23623 89
imp 413 23624
imp 23625 89
= 423 293
imp 23627 89
all 23628
imp 23629 89
imp 23630 89
imp 282 23631
imp 23632 89
= 423 1102
imp 23634 89
all 23635
imp 23636 89
imp 23637 89
imp 1101 23638
imp 23639 89
imp 23633 23640
imp 1175 23641
all 23642
all 23643
= 184 1180
imp 23645 89
all 23646
imp 23647 89
+ 1185 17
= 142 23649
imp 23650 89
all 23651
imp 23652 89
imp 23653 89
imp 23648 23654
imp 23655 89
imp 23656 89
imp 23644 23657
imp 23658 89
imp 23659 89
imp 23626 23660
imp 23661 89
imp 23662 89
all 23663
imp 23664 89
spec 15823 17 2410
= 407 10206
imp 23667 89
all 23668
imp 23669 89
+ 16073 51
= 127 23671
imp 23672 89
all 23673
imp 23674 89
imp 23675 89
imp 23670 23676
imp 23677 89
* 433 142
s 23679
= 489 23680
imp 23681 89
all 23682
imp 23683 89
* 1 23680
+ 23685 487
= 321 23686
imp 23687 89
all 23688
imp 23689 89
imp 23690 89
imp 23684 23691
imp 23692 89
imp 956 23693
imp 485 23694
all 23695
all 23696
imp 23697 23603
imp 23698 89
imp 23699 89
imp 23678 23700
imp 23701 89
spec 23663 5 2410
mp 23678 2410 2410
= 453 2488
imp 23705 89
all 23706
imp 23707 89
* 1559 321
s 23709
= 1097 23710
imp 23711 89
all 23712
imp 23713 89
* 1 23710
+ 23715 1095
= 423 23716
imp 23717 89
all 23718
imp 23719 89
imp 23720 89
imp 23714 23721
imp 23722 89
imp 17276 23723
imp 23708 23724
* 433 423
s 23726
= 14068 23727
imp 23728 89
all 23729
imp 23730 89
* 1 23727
+ 23732 14066
= 429 23733
imp 23734 89
all 23735
imp 23736 89
imp 23737 89
imp 23731 23738
imp 23739 89
imp 813 23740
imp 15904 23741
all 23742
spec 23743 5 2410
spec 23725 1 23744
= 8474 2535
imp 23746 89
all 23747
imp 23748 89
imp 17506 4506
imp 3736 23750
spec 4519 423 4520
spec 23751 424 23752
mp 485 23753 2410
spec 117 423 2410
mp 23749 23754 23755
mp 5373 23745 23756
mp 956 23757 2410
intro 23758
intro 23759
gen 23760
gen 23761
mp 23697 2410 23762
mp 23602 23763 2410
intro 23764
mp 23699 23704 23765
intro 23766
mp 23702 23703 23767
intro 23768
mp 23665 23666 23769
intro 23770
mp 15825 2410 23771
* 5377 17
s 23773
= 1020 23774
imp 23775 89
all 23776
imp 23777 89
* 1 23774
+ 23779 1018
= 127 23780
imp 23781 89
all 23782
imp 23783 89
imp 23784 89
imp 23778 23785
imp 23786 89
= 320 23774
imp 23788 89
all 23789
imp 23790 89
+ 23779 142
= 127 23792
imp 23793 89
all 23794
imp 23795 89
imp 23796 89
imp 23791 23797
imp 23798 89
* 2346 127
s 23800
= 2497 23801
imp 23802 89
all 23803
imp 23804 89
* 1 23801
+ 23806 321
= 142 23807
imp 23808 89
all 23809
imp 23810 89
imp 23811 89
imp 23805 23812
imp 23813 89
= 7 23801
imp 23815 89
all 23816
imp 23817 89
+ 23806 5
= 142 23819
imp 23820 89
all 23821
imp 23822 89
imp 23823 89
imp 23818 23824
imp 23825 89
imp 23826 3104
imp 23814 23827
* 2536 142
s 23829
= 184 23830
imp 23831 89
all 23832
imp 23833 89
* 1 23830
+ 23835 17
= 321 23836
imp 23837 89
all 23838
imp 23839 89
imp 23840 89
imp 23834 23841
imp 23842 89
= 7 23830
imp 23844 89
all 23845
imp 23846 89
+ 23835 5
= 321 23848
imp 23849 89
all 23850
imp 23851 89
imp 23852 89
imp 23847 23853
imp 23854 89
imp 23855 119
imp 23843 23856
all 23857
imp 17276 119
imp 17264 23859
all 23860
all 23861
= 429 379
imp 23863 89
all 23864
imp 23865 89
imp 23866 89
imp 377 23867
imp 23868 89
= 429 391
imp 23870 89
all 23871
imp 23872 89
imp 23873 89
imp 390 23874
imp 23875 89
imp 23876 119
imp 23869 23877
all 23878
all 23879
all 23880
spec 404 17 2410
spec 23881 5 23882
spec 23862 319 23883
spec 23858 127 23884
spec 23828 5068 23885
mp 23799 23886 2410
= 2497 322
imp 23888 89
all 23889
imp 23890 89
= 3710 424
imp 23892 89
all 23893
imp 23894 89
* 424 127
s 23896
= 7 23897
imp 23898 89
all 23899
imp 23900 89
* 1 23897
+ 23902 5
= 142 23903
imp 23904 89
all 23905
imp 23906 89
imp 23907 89
imp 23901 23908
imp 23909 89
= 432 23801
imp 23911 89
all 23912
imp 23913 89
+ 23806 430
= 142 23915
imp 23916 89
all 23917
imp 23918 89
imp 23919 89
imp 23914 23920
imp 23921 89
imp 23910 23922
imp 23895 23923
imp 5373 23694
all 23925
spec 23926 142 2410
spec 23924 1 23927
spec 107 319 2410
mp 23891 23928 23929
mp 23602 23930 2410
mp 23787 23887 23931
mp 23582 23772 23932
intro 23933
mp 23585 23619 23934
intro 23935
mp 23618 2410 23936
intro 23937
gen 23938
mp 23604 23611 23939
intro 23940
dne 23941
intro 23942
mp 469 2410 2410
intro 23944
intro 23945
mp 471 2410 23946
intro 23947
dne 23948
mp 469 23943 23949
intro 23950
mp 452 2410 2410
intro 23952
intro 23953
mp 471 2410 23954
intro 23955
dne 23956
mp 452 23951 23957
intro 23958
mp 472 2410 2410
intro 23960
intro 23961
mp 474 2410 23962
intro 23963
dne 23964
mp 472 23959 23965
intro 23966
mp 474 2410 16177
intro 23968
dne 23969
mp 422 23967 23970
intro 23971
mp 475 23972 2410
mp 23588 2410 23973
intro 23974
gen 23975
mp 477 2410 23976
intro 23977
dne 23978
mp 23581 2410 23979
intro 23980
gen 23981
mp 480 2410 23982
intro 23983
dne 23984
intro 23985
gen 23986
gen 23987
gen 23988
mp 544 23580 23989
intro 23990
+ 757 5
= 23992 321
imp 23993 89
all 23994
imp 23995 89
imp 23996 89
imp 390 23997
imp 23998 89
+ 757 17
= 24000 321
imp 24001 89
all 24002
imp 24003 89
imp 24004 89
imp 377 24005
imp 24006 89
+ 18798 127
= 24008 423
imp 24009 89
all 24010
imp 24011 89
imp 24012 89
imp 18634 24013
imp 24014 89
= 7 18017
imp 24016 89
all 24017
imp 24018 89
+ 18798 5
= 24020 423
imp 24021 89
all 24022
imp 24023 89
imp 24024 89
imp 24019 24025
imp 24026 89
imp 24027 1911
imp 24015 24028
+ 18810 17
= 24030 429
imp 24031 89
all 24032
imp 24033 89
imp 24034 89
imp 18048 24035
imp 24036 89
= 7 18044
imp 24038 89
all 24039
imp 24040 89
+ 18810 5
= 24042 429
imp 24043 89
all 24044
imp 24045 89
imp 24046 89
imp 24041 24047
imp 24048 89
imp 24049 119
imp 24037 24050
all 24051
= 346 486
imp 24053 89
all 24054
imp 24055 89
imp 24056 89
imp 345 24057
imp 24058 89
= 264 486
imp 24060 89
all 24061
imp 24062 89
imp 24063 89
imp 262 24064
imp 24065 89
imp 24066 119
imp 24059 24067
all 24068
all 24069
spec 365 142 2410
spec 24070 277 24071
spec 24052 5 24072
spec 24029 1 24073
+ 18022 5
= 423 24075
imp 24076 89
all 24077
imp 24078 89
imp 24079 89
imp 24019 24080
imp 24081 89
imp 24082 24027
+ 18832 5
= 24084 429
imp 24085 89
all 24086
imp 24087 89
imp 24088 89
imp 804 24089
imp 24090 89
imp 813 24091
all 24092
= 486 293
imp 24094 89
all 24095
imp 24096 89
imp 24097 89
imp 282 24098
imp 24099 89
= 284 486
imp 24101 89
all 24102
imp 24103 89
imp 24104 89
imp 282 24105
imp 24106 89
imp 24100 24107
all 24108
all 24109
spec 370 142 2410
spec 24110 127 24111
spec 24093 17 24112
spec 24083 5 24113
mp 386 24114 2410
mp 24007 24074 24115
spec 24083 1 24113
mp 398 24117 2410
mp 23999 24116 24118
intro 24119
intro 24120
gen 24121
gen 24122
gen 24123
gen 24124
gen 24125
mp 405 23991 24126
intro 24127
mp 282 2410 2410
intro 24129
intro 24130
mp 299 2410 24131
intro 24132
dne 24133
mp 282 2410 24134
spec 24002 1 2410
+ 18653 17
= 24137 1
= 24137 42
= 757 378
spec 66 278 2410
spec 24140 1 24141
refl 284
law 24143
subst 24139 283 292 24142 24144
subst 24138 293 142 18578 24145
mp 285 24136 24146
intro 24147
mp 24004 2410 24148
intro 24149
gen 24150
mp 296 18571 24151
intro 24152
dne 24153
mp 288 24135 24154
intro 24155
intro 24156
gen 24157
gen 24158
gen 24159
gen 24160
mp 371 24128 24161
intro 24162
imp 332 89
all 24164
+ 327 17
= 328 24166
= 5094 4526
= 142 127
imp 24168 24169
spec 7361 17 7362
spec 24170 327 24171
+ 9418 142
= 24173 1
= 423 1
+ 21746 127
+ 9418 127
= 24176 24177
= 453 322
imp 24179 89
all 24180
imp 24181 89
= 320 424
imp 24183 89
all 24184
imp 24185 89
+ 506 127
= 24187 423
+ 21746 142
= 24189 423
imp 24190 219
imp 24188 24191
imp 24186 24192
= 2497 2535
imp 24194 89
all 24195
imp 24196 89
+ 1179 142
= 24198 429
* 424 1
+ 24200 321
= 24201 429
imp 24202 219
imp 24199 24203
imp 24197 24204
all 24205
= 3710 2488
imp 24207 89
all 24208
imp 24209 89
+ 14085 321
= 24211 486
* 2535 1
+ 24213 17
= 24214 486
imp 24215 219
imp 24212 24216
imp 24210 24217
all 24218
all 24219
= 320 2526
imp 24221 89
all 24222
imp 24223 89
+ 14156 127
= 24225 932
* 2488 1
+ 24227 17
= 24228 932
imp 24229 219
imp 24226 24230
imp 24224 24231
all 24232
all 24233
all 24234
all 7290
spec 340 321 2410
spec 24236 142 24237
spec 24235 17 24238
spec 24220 127 24239
spec 24206 1 24240
spec 24193 5 24241
mp 24182 24242 2410
mp 332 24243 2410
mp 329 24244 2410
mp 123 4479 24245
= 2497 424
imp 24247 89
all 24248
imp 24249 89
= 24173 423
= 24176 423
imp 24252 627
imp 24251 24253
imp 24250 24254
= 3710 2535
imp 24256 89
all 24257
imp 24258 89
+ 1179 321
= 24260 429
+ 24200 142
= 24262 429
imp 24263 219
imp 24261 24264
imp 24259 24265
all 24266
= 7335 2488
imp 24268 89
all 24269
imp 24270 89
+ 14085 423
= 24272 486
imp 24273 24216
imp 24271 24274
all 24275
all 24276
spec 24235 127 24238
spec 24277 17 24278
spec 24267 5 24279
spec 24255 1 24280
mp 326 24281 2410
mp 329 24282 2410
mp 332 24283 2410
mp 219 24246 24284
subst 1459 5 1 24285 2594
subst 1499 1 5 24286 3925
refl 24166
law 24288
subst 24178 5 1 24287 24289
= 1 24187
refl 331
law 24292
subst 24291 331 321 2410 24293
subst 24175 331 24166 24290 24294
subst 24174 321 24166 24295 2410
mp 24167 24172 24296
mp 3676 2410 24297
intro 24298
gen 24299
mp 24165 2410 24300
intro 24301
dne 24302
mp 37 2410 24303
intro 24304
gen 24305
mp 349 2410 24306
intro 24307
dne 24308
intro 24309
mp 357 2410 2410
intro 24311
intro 24312
mp 359 2410 24313
intro 24314
dne 24315
mp 357 24310 24316
intro 24317
mp 262 2410 2410
intro 24319
intro 24320
mp 359 2410 24321
intro 24322
dne 24323
mp 262 24318 24324
intro 24325
mp 360 24326 2410
intro 24327
mp 350 2410 2410
intro 24329
intro 24330
mp 352 2410 24331
intro 24332
dne 24333
mp 350 24328 24334
intro 24335
intro 11203
intro 24337
mp 352 2410 24338
intro 24339
dne 24340
mp 345 24336 24341
intro 24342
mp 353 24343 2410
intro 24344
intro 24345
gen 24346
gen 24347
gen 24348
gen 24349
mp 366 24163 24350
intro 24351
s 24173
+ 24353 1
= 24354 24173
imp 24355 89
all 24356
imp 24357 89
spec 196 328 2410
+ 24187 1
= 24360 24173
imp 24361 89
all 24362
imp 24363 89
= 24354 24187
imp 24365 89
all 24366
imp 24367 89
+ 23896 321
s 24369
+ 24370 1
+ 9431 142
= 24371 24372
imp 24373 89
all 24374
imp 24375 89
+ 24372 1
= 24377 5
imp 24378 89
all 24379
imp 24380 89
= 24371 5
imp 24382 89
all 24383
imp 24384 89
imp 24381 24385
imp 24376 24386
* 2535 142
+ 24388 423
s 24389
+ 24390 1
= 24391 17
imp 24392 89
all 24393
imp 24394 89
= 24391 5
imp 24396 89
all 24397
imp 24398 89
imp 123 24399
imp 24395 24400
all 24401
s 328
spec 140 24403 2410
spec 24402 331 24404
spec 24387 328 24405
+ 9418 322
+ 24407 1
= 24408 24187
imp 24409 89
all 24410
imp 24411 89
= 24354 24407
imp 24413 89
all 24414
imp 24415 89
+ 23896 424
= 24371 24417
imp 24418 89
all 24419
imp 24420 89
+ 24417 1
= 24422 5
imp 24423 89
all 24424
imp 24425 89
imp 24426 24385
imp 24421 24427
+ 327 319
spec 24402 24429 24404
spec 24428 331 24430
+ 9418 319
+ 24432 1
= 24433 24407
imp 24434 89
all 24435
imp 24436 89
= 24354 24432
imp 24438 89
all 24439
imp 24440 89
+ 23896 322
= 24371 24442
imp 24443 89
all 24444
imp 24445 89
+ 24442 1
= 24447 5
imp 24448 89
all 24449
imp 24450 89
imp 24451 24385
imp 24446 24452
+ 327 258
spec 24402 24454 24404
spec 24453 24429 24455
= 24403 24454
= 24353 1
imp 24458 24385
spec 125 24403 2410
spec 24459 24454 24460
= 1 24432
addS 327 127
law 24463
refl 24454
law 24465
subst 24462 24454 24403 24464 24466
mp 24457 24461 24467
mp 24441 24456 24468
= 9419 9418
imp 24470 89
all 24471
imp 24472 89
+ 23896 1
= 24474 23896
imp 24475 89
all 24476
imp 24477 89
+ 23896 5
= 24447 24479
imp 24480 89
all 24481
imp 24482 89
imp 7425 24483
imp 24478 24484
+ 24388 1
= 24486 24388
imp 24487 89
all 24488
imp 24489 89
+ 24388 17
+ 24491 1
+ 24388 5
= 24492 24493
imp 24494 89
all 24495
imp 24496 89
imp 123 24497
imp 24490 24498
all 24499
+ 17030 1
= 24501 127
imp 24502 89
all 24503
imp 24504 89
+ 17030 17
+ 24506 1
= 24507 150
imp 24508 89
all 24509
imp 24510 89
imp 123 24511
imp 24505 24512
all 24513
all 24514
spec 159 327 2410
spec 24515 327 24516
spec 24500 258 24517
spec 24485 319 24518
spec 107 327 2410
mp 24473 24519 24520
mp 326 24521 2410
mp 24437 24469 24522
mp 24416 24431 24523
+ 506 1
= 24525 24187
imp 24526 89
all 24527
imp 24528 89
= 24408 506
imp 24530 89
all 24531
imp 24532 89
= 24422 9431
imp 24534 89
all 24535
imp 24536 89
= 9432 5
imp 24538 89
all 24539
imp 24540 89
imp 24541 24426
imp 24537 24542
+ 24388 2535
+ 24544 1
= 24545 17
imp 24546 89
all 24547
imp 24548 89
= 24545 5
imp 24550 89
all 24551
imp 24552 89
imp 123 24553
imp 24549 24554
all 24555
spec 140 24429 2410
spec 24556 330 24557
spec 24543 331 24558
* 322 183
+ 24560 1
= 24561 506
imp 24562 89
all 24563
imp 24564 89
= 24408 24560
imp 24566 89
all 24567
imp 24568 89
* 424 258
= 24422 24570
imp 24571 89
all 24572
imp 24573 89
+ 24570 1
= 24575 5
imp 24576 89
all 24577
imp 24578 89
imp 24579 24426
imp 24574 24580
* 319 6
spec 24556 24582 24557
spec 24581 330 24583
= 24429 24582
= 24407 1
imp 24586 24426
spec 125 24429 2410
spec 24587 24582 24588
= 1 24560
mulS 319 5
law 24591
refl 24582
law 24593
subst 24590 24582 24429 24592 24594
mp 24585 24589 24595
mp 24569 24584 24596
= 24575 1179
imp 24598 89
all 24599
imp 24600 89
imp 4506 24601
imp 23895 24602
= 7335 2535
imp 24604 89
all 24605
imp 24606 89
= 10604 14085
imp 24608 89
all 24609
imp 24610 89
imp 123 24611
imp 24607 24612
all 24613
= 16930 127
imp 24615 89
all 24616
imp 24617 89
* 2488 17
+ 24619 1
= 24620 163
imp 24621 89
all 24622
imp 24623 89
imp 123 24624
imp 24618 24625
all 24626
all 24627
spec 172 319 2410
spec 24628 319 24629
spec 24614 6 24630
spec 24603 1 24631
mp 23891 24632 23929
mp 201 24633 2410
mp 24565 24597 24634
mp 24533 24559 24635
= 331 331
spec 24527 17 2410
mp 24637 24638 24293
intro 24639
mp 24529 24636 24640
mp 24412 24524 24641
mp 24368 24406 24642
= 331 328
= 24187 1
imp 24645 24381
spec 125 331 2410
spec 24646 328 24647
= 1 24173
refl 328
law 24650
subst 24649 328 321 2410 24651
subst 24645 321 328 24652 2410
mp 24644 24648 24653
mp 24364 24643 24654
mp 24358 24359 24655
intro 24656
mp 201 24657 10969
intro 24658
dne 24659
intro 24660
intro 24661
intro 24662
gen 24663
gen 24664
gen 24665
gen 24666
gen 24667
gen 24668
mp 341 24352 24669
intro 24670
mp 219 10025 8956
spec 23548 1 23549
subst 1499 1 5 2410 3925
mp 119 24673 24674
mp 123 2410 24675
intro 24676
mp 1625 24672 24677
intro 24678
gen 24679
gen 24680
mp 318 24671 24681
intro 24682
imp 291 89
all 24684
= 23992 17
imp 24686 89
all 24687
imp 24688 89
imp 24689 89
imp 390 24690
imp 24691 89
imp 24692 89
all 24693
imp 24694 89
* 208 5
spec 275 24696 2410
spec 24695 17 24697
imp 398 89
all 24699
imp 24700 89
spec 24699 1 2410
imp 23999 398
* 683 1
+ 24704 5
= 24705 423
imp 24706 89
all 24707
imp 24708 89
imp 24709 89
imp 16347 24710
imp 24711 89
imp 24712 16356
all 24713
= 284 429
imp 24715 89
all 24716
imp 24717 89
imp 24718 89
imp 282 24719
imp 24720 89
= 429 293
imp 24722 89
all 24723
imp 24724 89
imp 24725 89
imp 282 24726
imp 24727 89
imp 24721 24728
all 24729
all 24730
spec 304 127 2410
spec 24731 17 24732
spec 24714 5 24733
spec 24703 1 24734
mp 291 24735 2410
mp 300 24702 24736
intro 24737
mp 24701 2410 24738
intro 24739
gen 24740
mp 24685 24698 24741
intro 24742
dne 24743
gen 24744
gen 24745
gen 24746
mp 311 24683 24747
intro 24748
mp 290 2410 24131
intro 24750
dne 24751
mp 282 2410 24752
mp 288 2410 2410
intro 24754
intro 24755
mp 290 2410 24756
intro 24757
dne 24758
spec 381 1 2410
= 1 24137
subst 24761 284 142 2410 24144
subst 3726 284 293 24145 24762
mp 294 24760 24763
intro 24764
mp 383 2410 24765
intro 24766
gen 24767
mp 287 24759 24768
intro 24769
dne 24770
mp 297 24753 24771
intro 24772
intro 24773
gen 24774
gen 24775
gen 24776
gen 24777
mp 305 24749 24778
intro 24779
= 264 183
imp 24781 89
all 24782
imp 24783 89
imp 24784 89
imp 262 24785
imp 24786 89
imp 24787 89
all 24788
imp 24789 89
imp 274 24790
all 24791
= 11161 0
imp 24793 89
all 24794
imp 24795 89
imp 24796 89
imp 11160 24797
imp 24798 89
imp 24799 89
all 24800
imp 24801 89
ind 274
+ 58 0
= 24804 0
imp 24805 89
all 24806
imp 24807 89
imp 24808 89
imp 256 24809
imp 24810 89
spec 24800 0 2410
* 208 0
+ 24813 0
= 24814 0
spec 24806 0 2410
* 6 0
+ 24817 0
= 24818 1
mul0 208
law 24820
add0 24813
law 24822
subst 24819 24813 0 24821 24823
mp 24815 24816 24824
intro 24825
mp 24808 23000 24826
intro 24827
mp 24811 24812 24828
intro 24829
mp 24802 24803 24830
+ 330 5
= 24832 258
imp 24833 89
all 24834
imp 24835 89
imp 24836 89
imp 6520 24837
imp 24838 89
imp 24839 89
all 24840
imp 24841 89
mp 268 2410 2410
intro 24843
intro 24844
mp 270 2410 24845
intro 24846
dne 24847
+ 21746 5
= 24849 319
imp 24850 89
all 24851
imp 24852 89
imp 24853 89
imp 11187 24854
imp 24855 89
imp 24856 89
all 24857
imp 24858 89
= 6 258
imp 24860 89
= 10665 319
imp 24862 89
all 24863
imp 24864 89
+ 330 183
= 24866 258
imp 24867 89
all 24868
imp 24869 89
imp 24870 89
imp 24865 24871
imp 24872 89
spec 24857 6 2410
imp 21598 89
imp 24875 10761
imp 4506 24876
spec 225 6 2410
spec 24877 258 24878
mp 17931 24879 2410
mp 24861 24880 2410
mp 24865 2410 24881
+ 263 6
= 24883 183
spec 24868 1 2410
+ 327 183
= 24886 1
s 264
s 24166
= 24889 208
refl 24888
law 24891
subst 24890 264 17 2410 24892
addS 263 5
law 24894
subst 24887 24888 183 24893 24895
mp 24884 24885 24896
intro 24897
mp 24870 24882 24898
intro 24899
mp 24873 24874 24900
intro 24901
mp 24859 2410 24902
intro 24903
+ 330 0
= 24905 258
imp 24906 89
all 24907
imp 24908 89
imp 24909 89
imp 7183 24910
imp 24911 89
spec 24857 0 2410
spec 256 127 2410
mp 7183 2410 24914
* 258 208
+ 24916 0
= 24917 183
spec 24907 208 2410
+ 24582 0
= 24920 1
+ 263 258
= 24429 1
+ 64 1
+ 64 183
= 24924 24925
= 1 319
subst 23063 6 258 2410 23212
refl 258
law 24929
subst 24927 258 6 24928 24930
+ 58 6
refl 24932
law 24933
subst 24926 6 258 24931 24934
subst 24923 24883 183 24896 24935
mulS 258 1
law 24937
add0 24916
law 24939
subst 24921 24916 24922 24938 24940
subst 24921 24922 183 24936 24941
mp 24918 24919 24942
intro 24943
mp 24909 24915 24944
intro 24945
mp 24912 24913 24946
intro 24947
mp 24859 2410 24948
intro 24949
mp 24861 24904 24950
intro 24951
dne 24952
mp 24859 2410 24953
intro 24954
gen 24955
mp 267 24848 24956
intro 24957
dne 24958
intro 24959
mp 270 2410 24321
intro 24961
dne 24962
mp 262 24960 24963
mp 24842 2410 24964
intro 24965
gen 24966
mp 273 2410 24967
intro 24968
dne 24969
intro 24970
gen 24971
mp 24792 24831 24972
gen 24973
mp 276 24780 24974
intro 24975
gen 14013
mp 257 24976 24977
intro 24978
spec 213 1 2410
mp 207 24980 7523
intro 24981
gen 24982
mp 252 24979 24983
intro 24984
= 236 235
= 235 6130
imp 24987 6556
imp 9696 24988
= 6130 236
imp 24990 1910
imp 4672 24991
all 24992
spec 241 5 2410
spec 24993 17 24994
spec 24989 1 24995
mp 681 24996 9731
* 127 6
= 1 24998
refl 235
law 25000
subst 24999 235 236 2410 25001
mp 24986 24997 25002
subst 1459 5 17 25003 2594
mp 37 2410 25004
intro 25005
= 6130 235
imp 25007 3676
imp 147 25008
* 142 208
= 25010 236
imp 25011 3752
imp 8764 25012
all 25013
spec 241 17 2410
spec 25014 5 25015
spec 25009 1 25016
mp 132 25017 2410
mp 237 25018 2410
mp 37 2410 25019
intro 25020
mp 9726 25006 25021
intro 25022
dne 25023
intro 25024
gen 25025
gen 25026
gen 25027
mp 245 24985 25028
intro 25029
= 2987 0
= 142 143
= 1 4999
refl 4405
law 25034
subst 25033 4405 127 4407 25035
subst 25032 0 1 4862 25036
subst 3104 128 17 2410 25037
intro 25038
= 24924 0
= 19824 0
imp 25041 206
spec 233 64 2410
spec 25042 1 25043
+ 5644 5
= 25045 1
= 1 23034
mulS 1 5
law 25048
refl 2987
law 25050
subst 25047 2987 24924 25049 25051
subst 25046 2987 0 2410 25052
mp 25040 25044 25053
mp 206 25039 25054
intro 25055
+ 24998 2987
+ 24998 0
= 25057 25058
+ 1 23034
= 25060 2967
= 23034 0
imp 25061 25062
+ 1 23039
= 25064 13
= 23039 5
imp 25065 25066
all 25067
spec 46 2987 2410
spec 25068 0 25069
spec 25063 24998 25070
* 142 183
+ 25072 23034
= 25073 1
* 128 6
* 4736 183
= 25076 1
* 17 6
* 127 183
= 25079 1
+ 25072 0
= 1 25081
add0 24998
law 25083
refl 25058
law 25085
subst 25082 25058 24998 25084 25086
= 1 25072
refl 24998
law 25089
subst 25088 24998 25078 2410 25090
subst 25080 24998 25058 25087 25091
* 1 183
= 25076 25093
refl 25075
law 25095
subst 25094 128 17 2410 25096
subst 25077 25078 25058 25092 25097
+ 5867 127
+ 64 25099
+ 1 25100
= 1 25076
* 4526 2673
* 4480 15420
= 25104 1
+ 1 64
+ 25106 25099
+ 21839 1
+ 5 19824
= 25108 25109
spec 22 64 2652
spec 25110 25099 25111
* 1 2673
* 127 2673
+ 25113 25114
* 5 15420
* 142 15420
+ 25116 25117
= 25118 1
+ 25106 25114
+ 21839 25117
= 25121 25108
= 25117 1
+ 127 5867
spec 5095 5867 5096
+ 19986 163
+ 5707 161
= 25127 1
+ 127 163
+ 142 161
= 25130 143
refl 25129
law 25132
subst 25131 163 5867 6178 25133
= 25127 10530
spec 53 127 2410
refl 25126
law 25137
subst 25135 19986 127 25136 25138
subst 25128 25129 25124 25134 25139
* 142 246
+ 5707 1823
= 25141 25142
spec 21906 51 21907
spec 25143 5 25144
subst 25123 25126 25124 25140 25145
subst 25123 25124 25099 25125 25146
refl 25120
law 25148
subst 25122 25114 25099 25147 25149
+ 1 25117
= 25118 25151
= 25116 1
+ 52 64
+ 10848 5644
+ 1 5644
= 25155 25156
refl 25154
law 25158
subst 25157 52 1 10852 25159
spec 10858 5 10860
subst 25153 25154 25106 25160 25161
refl 25115
law 25163
subst 25152 25113 25106 25162 25164
subst 25119 25120 25107 25150 25165
* 4480 1
+ 59 1823
= 25167 25168
spec 79 127 19286
spec 25169 2673 25170
subst 25105 25115 25107 25166 25171
subst 25105 25107 25101 25112 25172
* 4526 6
* 4480 183
= 25175 25167
refl 25174
law 25177
subst 25176 6 2673 21611 25178
spec 5095 1 5096
subst 25094 128 4526 25180 25096
subst 25077 25174 25103 25179 25181
subst 25077 25103 25101 25173 25182
subst 25102 25075 25101 25183 25096
+ 25099 25106
+ 2036 142
+ 25186 21839
= 25187 1
+ 64 127
+ 1 25189
+ 5867 25190
+ 5644 142
+ 5 25192
+ 2036 25193
= 25194 1
+ 5867 25189
+ 1 25196
+ 2036 25192
+ 5 25198
= 25199 8
+ 2036 19824
+ 5644 10374
= 25201 25202
spec 22012 64 22013
spec 25203 127 25204
refl 25197
law 25206
subst 25200 25196 25100 25205 25207
spec 22012 1 22013
spec 21067 25189 25209
subst 25195 25197 25101 25208 25210
+ 127 25106
+ 5867 25212
+ 142 21839
+ 2036 25214
= 25215 10374
= 25214 1
+ 127 64
+ 1 25218
+ 142 5644
+ 5 25220
= 25221 8
spec 5095 64 5096
refl 25219
law 25224
subst 25222 25218 25189 25223 25225
spec 5084 64 19602
subst 25217 25219 25190 25226 25227
refl 25213
law 25229
subst 25216 25212 25190 25228 25230
+ 25186 1
+ 2036 143
= 25232 25233
+ 982 5
+ 25235 1
= 25236 22008
all 25237
spec 23 5867 2410
spec 25238 127 25239
spec 25234 25106 25240
subst 25188 25213 25191 25231 25241
subst 25188 25191 25101 25211 25242
+ 25099 2987
+ 25186 23034
= 25245 25232
= 23034 1
= 23034 59
subst 25248 6 2673 21611 25051
subst 25247 25113 25106 25162 25249
refl 25244
law 25251
subst 25246 2987 25106 25250 25252
= 25073 25060
= 25072 1
= 25072 1823
subst 25256 6 2673 21611 25090
subst 25255 25114 25099 25147 25257
refl 25057
law 25259
subst 25254 24998 25099 25258 25260
subst 25074 25244 25185 25253 25261
subst 25074 25185 25101 25243 25262
subst 25074 25101 25075 25184 25263
subst 25074 25075 25058 25098 25264
mp 25059 25071 25265
mp 25031 25056 25266
mp 3676 2410 25267
intro 25268
gen 25269
mp 131 2410 25270
intro 25271
dne 25272
intro 25273
intro 25274
gen 25275
gen 25276
gen 25277
mp 242 25030 25278
intro 25279
+ 5 208
= 25281 0
= 208 0
imp 25282 25283
imp 232 25284
all 25285
= 2967 0
imp 25287 3585
ind 232
mp 25288 25289 3634
= 9 0
nz 8
law 25292
s 18
= 25294 1
+ 17 6
= 1 25296
addS 5 1
law 25298
refl 25281
law 25300
subst 25297 25281 9 25299 25301
subst 25295 25281 0 2410 25302
mp 25291 25293 25303
intro 25304
dne 25305
intro 25306
intro 25307
gen 25308
mp 25286 25290 25309
gen 25310
mp 234 25280 25311
intro 25312
spec 4519 1 4520
spec 4582 5 25314
spec 16857 1 16858
mp 123 25316 2410
mp 202 25317 2410
mp 201 25315 25318
mp 219 25319 2410
mp 4607 4608 25320
intro 25321
dne 25322
intro 25323
intro 25324
gen 25325
gen 25326
mp 230 25313 25327
intro 25328
mp 207 24980 2410
spec 1596 1 2410
+ 319 5
= 25332 1
= 1 148
refl 150
law 25335
subst 25334 150 17 2410 25336
subst 1275 17 150 25337 8731
= 25332 143
+ 51 4526
+ 127 208
+ 142 6
= 1 25342
= 25342 1
+ 142 2673
= 25345 1
+ 51 4736
= 25347 246
refl 15464
law 25349
subst 25348 128 4526 25180 25350
+ 142 246
+ 51 143
= 25352 25353
spec 19594 51 19595
spec 25354 1 25355
subst 25346 15464 25340 25351 25356
= 25342 143
refl 25341
law 25359
subst 25358 208 246 2983 25360
subst 25344 15463 25340 25357 25361
subst 25343 25341 25340 25362 25360
+ 10516 1
+ 10518 5
= 25365 1
+ 10518 1
= 25367 25353
spec 2676 127 2677
spec 25368 1 25369
subst 25366 15464 25340 25351 25370
= 25332 13
refl 453
law 25373
subst 25372 258 10516 10560 25374
subst 25333 25364 25340 25371 25375
subst 25333 25340 25341 25363 25376
subst 25339 208 5 11156 25377
subst 25333 150 17 25338 25378
mp 4577 25331 25379
intro 25380
mp 1598 2410 25381
intro 25382
gen 25383
mp 211 25330 25384
intro 25385
dne 25386
mp 4580 2410 25387
intro 25388
= 127 128
subst 25390 0 1 4862 4868
subst 4854 25 5 2410 25391
mp 37 2410 25392
intro 25393
dne 25394
mp 4580 2410 25395
intro 25396
mp 207 25389 25397
intro 25398
dne 25399
mp 4580 2410 25400
intro 25401
gen 25402
mp 122 2410 25403
intro 25404
dne 25405
intro 25406
intro 25407
gen 25408
gen 25409
mp 226 25329 25410
intro 25411
= 8 183
imp 25413 89
all 25414
imp 25415 89
imp 1523 25416
all 25417
imp 221 25418
all 25419
imp 112 89
imp 25421 1723
all 25422
ind 221
mp 112 2410 3062
intro 25425
dne 25426
intro 25427
gen 25428
mp 25423 25424 25429
spec 190 1 2410
spec 189 17 25431
spec 9728 1 2410
imp 846 7211
spec 190 17 2410
spec 25434 1 25435
mp 136 25436 2410
subst 4516 208 5 11156 25437
mp 4580 2410 25438
intro 25439
mp 635 25433 25440
mp 627 25432 25441
subst 23022 208 5 11156 25442
mp 6436 2410 25443
intro 25444
gen 25445
mp 211 25330 25446
intro 25447
dne 25448
mp 25416 2410 25449
intro 25450
spec 112 6 2410
subst 10766 0 1 4862 25452
mp 25416 2410 25453
intro 25454
mp 207 25451 25455
intro 25456
dne 25457
intro 25458
gen 25459
intro 25460
gen 25461
mp 25420 25430 25462
mp 222 25412 25463
intro 25464
imp 25283 89
= 6 208
imp 25467 89
all 25468
imp 25469 89
imp 25466 25470
imp 213 25471
all 25472
imp 3585 89
= 0 208
imp 25475 89
all 25476
imp 25477 89
imp 25474 25478
ind 213
mp 3585 2410 3198
intro 25481
dne 25482
intro 25483
mp 25479 25480 25484
= 208 208
spec 25468 1 2410
refl 208
law 25488
mp 25486 25487 25489
intro 25490
intro 25491
intro 25492
gen 25493
mp 25473 25485 25494
mp 214 25465 25495
intro 25496
mp 201 25315 2410
spec 125 1 2410
spec 124 5 25499
mp 1499 25500 4375
mp 219 25498 25501
mp 4607 4608 25502
intro 25503
intro 25504
gen 25505
gen 25506
mp 205 25497 25507
intro 25508
nz 1
law 25510
= 25281 2969
+ 1 6
= 25513 2967
= 6 0
imp 25514 25515
+ 1 183
= 25517 13
= 183 5
imp 25518 25519
all 25520
spec 46 208 2410
spec 25521 0 25522
spec 25516 5 25523
= 25296 1
subst 21583 5 2969 4970 2410
+ 17 2673
= 25527 1
+ 17 246
= 25529 21592
spec 19442 51 19443
spec 25530 1 25531
subst 25528 2628 21580 21590 25532
= 25296 25
subst 25534 208 246 2983 25301
subst 25525 2627 21580 25533 25535
subst 25525 21580 7 21616 25536
subst 25525 7 2969 25526 25537
mp 25512 25524 25538
mp 25283 25511 25539
mp 89 2410 25540
intro 25541
gen 25542
mp 194 2410 25543
intro 25544
dne 25545
intro 25546
gen 25547
mp 197 25509 25548
intro 25549
spec 7245 1 2410
+ 258 5
= 25552 208
subst 1459 5 25 4840 2594
= 25552 1
+ 51 42
s 25
s 150
= 1 25558
= 25558 1
+ 42 51
+ 2202 51
= 25562 1
+ 1 15420
spec 2629 17 2631
+ 1 2382
+ 5 1294
= 25567 8
refl 25566
law 25569
subst 25568 2382 15420 15439 25570
= 4609 19440
spec 22 17 2652
spec 25572 51 25573
subst 25563 25566 25564 25571 25574
subst 25563 25564 25556 25565 25575
s 42
= 1 25562
+ 42 0
s 25579
+ 2202 0
s 25581
= 25582 208
add0 42
law 25584
refl 25580
law 25586
subst 25583 25579 42 25585 25587
addS 42 0
law 25589
subst 25563 25580 25577 25588 25590
refl 25561
law 25592
subst 25578 25561 25577 25591 25593
= 25558 208
refl 25557
law 25596
subst 25595 25 42 4529 25597
subst 25560 25577 25561 25594 25598
subst 25560 25561 25556 25576 25599
subst 25559 25557 25556 25600 25597
+ 10516 5
= 25602 1
+ 51 150
= 25604 246
refl 21592
law 25606
subst 25605 25 42 4529 25607
= 25364 15464
spec 2676 17 2677
spec 25609 1 25610
subst 25603 21592 25556 25608 25611
= 25552 13
refl 184
law 25614
subst 25613 183 15420 15453 25615
subst 25555 21591 25556 25612 25616
subst 25555 25556 25557 25601 25617
subst 25553 25 5 25554 25618
mp 185 25551 25619
intro 25620
mp 7247 2410 25621
intro 25622
gen 25623
mp 122 2410 25624
intro 25625
dne 25626
intro 25627
gen 25628
gen 25629
mp 191 25550 25630
intro 25631
spec 145 1 2410
+ 128 5
= 25634 18
= 5103 128
= 4736 127
imp 25636 25637
= 4748 8
= 4747 5
imp 25639 25640
all 25641
spec 40 128 2410
spec 25642 17 25643
spec 25638 5 25644
+ 4736 17
= 25646 1
+ 1 2202
+ 148 5
= 1 25649
= 25649 1
+ 2154 5
= 25652 1
+ 5 4526
spec 32 127 19458
+ 17 4736
= 25656 25
refl 19440
law 25658
subst 25657 128 4526 25180 25659
+ 17 143
= 4618 25661
spec 19124 127 19125
spec 25662 1 25663
subst 25653 19440 25654 25660 25664
subst 25653 25654 25648 25655 25665
= 25649 13
refl 174
law 25668
subst 25667 150 2202 8564 25669
subst 25651 4609 25648 25666 25670
subst 25650 174 25648 25671 25669
+ 4526 5
+ 4480 17
= 25674 1
+ 1 150
+ 5 148
= 25677 8
refl 25676
law 25679
subst 25678 150 2202 8564 25680
+ 4480 1
= 25682 5083
spec 22 127 2652
spec 25683 5 25684
subst 25675 25676 25648 25681 25685
= 25646 42
refl 25634
law 25688
subst 25687 128 4526 25180 25689
subst 25647 25673 25648 25686 25690
subst 25647 25648 174 25672 25691
subst 25647 174 18 2410 25692
mp 25635 25645 25693
mp 129 25633 25694
intro 25695
mp 147 2410 25696
intro 25697
gen 25698
mp 177 2410 25699
intro 25700
dne 25701
intro 25702
gen 25703
gen 25704
gen 25705
mp 182 25632 25706
intro 25707
= 10457 161
imp 25709 89
all 25710
imp 25711 89
= 10469 1133
imp 25713 89
all 25714
imp 25715 89
+ 5867 1823
+ 1133 25717
= 25718 161
spec 25714 25717 2410
+ 2036 64
+ 10322 25721
= 25722 533
= 1 4761
refl 762
law 25725
subst 25724 762 142 2410 25726
subst 3160 142 762 25727 7369
* 4761 5
+ 2036 25729
+ 10322 25730
* 4761 1
= 25731 25732
= 1 4736
refl 128
law 25735
subst 25734 128 17 2410 25736
subst 1275 17 128 25737 8731
= 25731 1
+ 5867 982
+ 5068 25740
+ 64 25741
* 762 128
* 4761 4736
= 1 25744
= 25744 1
* 4487 4526
+ 17 423
* 25748 4480
= 25749 1
+ 64 5867
+ 5068 982
+ 25751 25752
+ 5644 2036
+ 1018 5835
+ 25754 25755
= 25756 1
+ 5867 25752
+ 64 25758
+ 2036 25755
+ 5644 25760
= 25761 19824
+ 2036 5078
+ 1018 10374
= 25763 25764
spec 22012 5068 22013
spec 25765 982 25766
refl 25759
law 25768
subst 25762 25758 25741 25767 25769
+ 25754 1
= 25771 25202
spec 19933 5867 19934
spec 25772 25752 25773
subst 25757 25759 25742 25770 25774
* 5 4526
* 321 4526
+ 25776 25777
* 17 4480
* 423 4480
+ 25779 25780
= 25781 1
+ 25751 25777
+ 25754 25780
= 25784 25771
= 25780 1
+ 1790 1133
+ 2273 10322
= 25788 1
+ 5068 1133
+ 1018 10322
= 25791 5078
spec 5113 127 5114
refl 25790
law 25794
subst 25792 1133 982 25793 25795
+ 1 10322
= 25788 25797
refl 25787
law 25799
subst 25798 1790 5068 5115 25800
subst 25789 25790 25752 25796 25801
* 423 8
+ 2273 2275
= 25803 25804
spec 9007 1 9008
spec 25805 127 25806
subst 25786 25787 25752 25802 25807
refl 25783
law 25809
subst 25785 25777 25752 25808 25810
+ 1 25780
= 25781 25812
= 25779 1
+ 59 5867
+ 69 2036
= 25816 10375
refl 25815
law 25818
subst 25817 59 64 9586 25819
spec 19230 1 19231
spec 72 127 25821
subst 25814 25815 25751 25820 25822
refl 25778
law 25824
subst 25813 25776 25751 25823 25825
subst 25782 25783 25753 25811 25826
* 25748 1
+ 70 2275
= 25828 25829
* 150 1
+ 608 59
= 25831 25832
all 25833
spec 80 5 2410
spec 25834 321 25835
spec 25830 4526 25836
subst 25750 25778 25753 25827 25837
subst 25750 25753 25742 25775 25838
* 4487 128
* 25748 4736
= 25841 25828
refl 25840
law 25843
subst 25842 128 4526 25180 25844
* 1 4736
= 25744 25846
spec 8345 5 8346
refl 25743
law 25849
subst 25847 762 4487 25848 25850
subst 25746 25840 25747 25845 25851
subst 25746 25747 25742 25839 25852
subst 25745 25743 25742 25853 25850
+ 5068 5867
+ 64 25855
+ 982 25856
+ 1018 2036
+ 5644 25858
+ 5835 25859
= 25860 1
+ 982 25855
+ 64 25862
+ 5835 25858
+ 5644 25864
= 25865 19824
= 25864 1
+ 982 5867
+ 5068 25868
+ 5835 2036
+ 1018 25870
= 25871 5078
+ 5835 1
+ 1 5835
= 25873 25874
spec 15 982 2410
spec 25875 5867 25876
refl 25869
law 25878
subst 25872 25868 25740 25877 25879
+ 5835 5078
+ 1018 25873
= 25881 25882
+ 5939 8
+ 5939 1
+ 5 25885
= 25884 25886
all 25887
spec 34 982 2410
spec 25888 5068 25889
spec 25883 5867 25890
subst 25867 25869 25741 25880 25891
refl 25863
law 25893
subst 25866 25862 25741 25892 25894
+ 5835 19824
+ 5644 25873
= 25896 25897
spec 25888 64 25889
spec 25898 25855 25899
subst 25861 25863 25742 25895 25900
* 762 1
+ 5867 25902
+ 982 25903
+ 5835 25730
= 25905 25873
= 25730 1
+ 64 5068
+ 5867 25908
+ 5644 1018
+ 2036 25910
= 25911 1
+ 5867 5068
+ 64 25913
+ 2036 1018
+ 5644 25915
= 25916 19824
spec 10376 5068 10377
refl 25914
law 25919
subst 25917 25913 25855 25918 25920
spec 25203 5068 25204
subst 25912 25914 25856 25921 25922
= 25730 10374
= 25729 1
* 4487 1
* 25748 5
= 25927 1
+ 59 1790
+ 69 2273
= 25930 1
+ 64 1790
+ 5644 2273
= 25933 19824
refl 25932
law 25935
subst 25934 1790 5068 5115 25936
= 25930 8976
refl 25929
law 25939
subst 25938 59 64 9586 25940
subst 25931 25932 25908 25937 25941
spec 25830 1 25836
subst 25928 25929 25908 25942 25943
= 25729 64
refl 25902
law 25946
subst 25945 762 4487 25848 25947
subst 25925 25926 25908 25944 25948
refl 25903
law 25950
subst 25924 25902 25908 25949 25951
subst 25907 25909 25856 25923 25952
refl 25904
law 25954
subst 25906 25903 25856 25953 25955
+ 1 25730
= 25731 25957
+ 1133 25903
refl 25959
law 25960
subst 25958 1133 982 25793 25961
subst 25739 25904 25857 25956 25962
subst 25739 25857 25742 25901 25963
subst 25739 25742 25743 25854 25964
subst 25733 128 17 25738 25965
subst 25723 762 142 25728 25966
mp 25719 25720 25967
intro 25968
mp 25716 2410 25969
intro 25970
gen 25971
mp 131 2410 25972
intro 25973
dne 25974
mp 25712 2410 25975
intro 25976
gen 25977
mp 146 2410 25978
intro 25979
dne 25980
intro 25981
intro 25982
gen 25983
gen 25984
gen 25985
gen 25986
mp 173 25708 25987
intro 25988
+ 15413 1
= 25990 148
imp 25991 89
all 25992
imp 25993 89
+ 1136 1
= 25995 15413
imp 25996 89
all 25997
imp 25998 89
+ 15413 8
= 26000 148
spec 25997 8 2410
+ 1136 18
= 26003 4526
= 26003 4762
= 26003 1
+ 5 5032
+ 1 26007
+ 762 128
+ 4761 4736
= 1 26010
= 26010 1
+ 4487 4526
+ 25748 4480
= 26014 1
+ 1 5032
+ 5 26016
spec 32 5032 19458
+ 321 4526
+ 5 26019
+ 423 4480
+ 17 26021
= 26022 25
= 26021 1
+ 1 15413
+ 5 1136
= 26026 8
spec 8345 127 8346
refl 26025
law 26029
subst 26027 15413 5032 26028 26030
+ 429 8
+ 5 8474
= 26032 26033
all 26034
spec 34 321 2410
spec 26035 1 26036
spec 8234 127 26037
subst 26024 26025 26016 26031 26038
refl 26020
law 26040
subst 26023 26019 26016 26039 26041
+ 25748 1
+ 17 4756
= 26043 26044
spec 19124 321 19125
spec 26045 4526 26046
subst 26015 26020 26017 26042 26047
subst 26015 26017 26008 26018 26048
+ 4487 128
+ 25748 4736
= 26051 26043
refl 26050
law 26053
subst 26052 128 4526 25180 26054
+ 1 4736
= 26010 26056
refl 26009
law 26058
subst 26057 762 4487 25848 26059
subst 26012 26050 26013 26055 26060
subst 26012 26013 26008 26049 26061
subst 26011 26009 26008 26062 26059
+ 5032 13
+ 5042 4576
= 26065 1
+ 1 4487
+ 127 26067
+ 5 25748
+ 142 26069
= 26070 1
+ 127 4487
+ 1 26072
+ 142 25748
+ 5 26074
= 26075 8
+ 142 25
= 26077 25661
spec 19594 5 19595
spec 26078 321 26079
refl 26073
law 26081
subst 26076 26072 26007 26080 26082
spec 5084 4487 19602
subst 26071 26073 26008 26083 26084
+ 321 13
+ 127 26086
+ 423 4576
+ 142 26088
= 26089 143
= 26088 1
+ 1 762
+ 5 4761
= 26093 8
refl 26092
law 26095
subst 26094 762 4487 25848 26096
spec 8234 5 26037
subst 26091 26092 26067 26097 26098
refl 26087
law 26100
subst 26090 26086 26067 26099 26101
+ 5042 1
+ 142 4756
= 26103 26104
= 8756 19591
all 26106
spec 23 127 2410
spec 26107 321 26108
spec 26105 13 26109
subst 26066 26087 26068 26102 26110
subst 26066 26068 26008 26085 26111
+ 5032 8
+ 5042 18
= 26114 26103
refl 26113
law 26116
subst 26115 8 13 8712 26117
+ 1 18
= 26003 26119
refl 26000
law 26121
subst 26120 15413 5032 26028 26122
subst 26006 26113 26064 26118 26123
subst 26006 26064 26008 26112 26124
subst 26006 26008 26009 26063 26125
subst 26005 128 17 25738 26126
subst 26004 762 142 25728 26127
mp 26001 26002 26128
intro 26129
mp 25999 2410 26130
intro 26131
gen 26132
mp 131 2410 26133
intro 26134
dne 26135
mp 25994 2410 26136
intro 26137
gen 26138
mp 146 2410 26139
intro 26140
dne 26141
intro 26142
intro 26143
gen 26144
gen 26145
gen 26146
gen 26147
mp 160 25989 26148
intro 26149
= 5082 17
spec 7229 8 2410
+ 321 18
= 26153 1
= 26153 13
= 1 4747
subst 26156 4736 127 2410 17555
subst 2434 127 4736 26157 13266
+ 1 4480
+ 4747 5
= 1 26160
= 26160 1
+ 4630 5
= 26163 1
+ 5 5094
spec 32 142 19458
+ 17 762
= 26167 25
spec 5152 1 5153
refl 5083
law 26170
subst 26168 143 5094 26169 26171
+ 17 3081
= 4631 26173
spec 19124 142 19125
spec 26174 1 26175
subst 26164 5083 26165 26172 26176
subst 26164 26165 26159 26166 26177
= 26160 13
spec 5152 5 5153
refl 5103
law 26181
subst 26179 4736 4480 26180 26182
subst 26162 25682 26159 26178 26183
subst 26161 5103 26159 26184 26182
+ 142 13
+ 321 4576
= 26187 1
+ 5 4747
= 26189 8
refl 26056
law 26191
subst 26190 4736 4480 26180 26192
spec 8235 1 8236
spec 19593 5 26194
subst 26188 26056 26159 26193 26195
= 26153 3081
refl 5082
law 26198
subst 26197 8 13 8712 26199
subst 26154 26186 26159 26196 26200
subst 26154 26159 5103 26185 26201
subst 26155 4736 127 26158 26202
subst 26154 128 17 25738 26203
mp 26151 26152 26204
intro 26205
mp 7231 2410 26206
intro 26207
gen 26208
mp 131 2410 26209
intro 26210
dne 26211
mp 4672 2410 26212
intro 26213
gen 26214
mp 131 2410 26215
intro 26216
dne 26217
intro 26218
intro 26219
gen 26220
gen 26221
gen 26222
mp 141 26150 26223
intro 26224
= 2969 1
spec 121 0 2410
= 4394 1
subst 26228 5 1 2410 4967
mp 26226 26227 26229
intro 26230
intro 26231
gen 26232
gen 26233
mp 126 26225 26234
intro 26235
= 1414 208
spec 115 51 2410
= 1 6
subst 26239 208 246 2983 25489
subst 2966 246 208 26240 2645
mp 26237 26238 26241
intro 26242
gen 26243
mp 118 26236 26244
intro 26245
spec 110 1 2410
mp 3 26247 7028
intro 26248
gen 26249
mp 113 26246 26250
intro 26251
= 2967 1
spec 105 0 2410
mp 26253 26254 2973
intro 26255
gen 26256
mp 108 26252 26257
intro 26258
* 1 0
= 26260 0
spec 100 0 2410
mul0 1
law 26263
mp 26261 26262 26264
intro 26265
gen 26266
mp 103 26259 26267
intro 26268
spec 95 1 2410
mp 56 26270 2801
intro 26271
gen 26272
mp 98 26269 26273
intro 26274
spec 90 51 2410
mp 53 26276 10852
intro 26277
gen 26278
mp 93 26275 26279
intro 26280
* 69 208
* 17 236
= 26282 26283
imp 84 26284
all 26285
* 59 0
* 5 26260
= 26287 26288
ind 84
* 69 0
= 26291 1
= 3641 70
= 1 3637
refl 26260
law 26295
subst 26294 26260 0 26264 26296
refl 3637
law 26298
subst 26293 0 26260 26297 26299
= 1 3641
subst 26301 3637 0 3649 26299
subst 3056 3637 26288 26300 26302
mul0 59
law 26304
subst 26292 0 26288 26303 26305
mp 26289 26290 26306
* 655 6
= 26308 1
+ 82 69
* 655 5
+ 26311 655
= 26312 1
+ 83 69
+ 22227 655
= 26315 1
+ 59 5
* 17 26317
+ 69 17
* 127 26319
= 26320 608
= 1 25078
mulS 5 1
law 26323
refl 236
law 26325
subst 26322 236 26317 26324 26326
refl 26318
law 26328
subst 26321 26317 236 26327 26329
= 1 26320
* 127 1246
+ 22227 608
= 26332 26333
spec 19998 59 19999
spec 26334 5 26335
subst 26331 26318 26314 26336 26329
subst 26316 26318 26283 26330 26337
= 26312 21396
refl 26310
law 26340
subst 26339 82 83 2410 26341
subst 26313 26314 26283 26338 26342
mulS 69 1
law 26344
subst 26309 26310 26283 26343 26345
intro 26346
gen 26347
mp 26286 26307 26348
gen 26349
gen 26350
mp 87 26281 26351
intro 26352
* 2175 5
= 26354 1
* 1 18
* 5 2175
= 26357 1
+ 5759 64
+ 5867 5644
= 26360 1
+ 70 64
+ 163 5644
= 26363 6806
spec 66 1 2410
spec 65 5 26365
refl 26362
law 26367
subst 26364 64 59 26366 26368
= 26360 25156
spec 65 17 26365
refl 26359
law 26372
subst 26370 5759 70 26371 26373
subst 26361 26362 77 26369 26374
* 5 128
+ 5867 59
= 26376 26377
spec 73 17 10859
spec 26378 5 26379
subst 26358 26359 77 26375 26380
* 2175 1
* 1 2175
= 26382 26383
spec 66 18 2410
spec 26384 1 26385
subst 26355 26356 77 26381 26386
gen 26387
gen 26388
gen 26389
mp 81 26353 26390
intro 26391
* 17 25281
+ 69 235
= 26393 26394
imp 72 26395
all 26396
* 5 2967
+ 59 3637
= 26398 26399
ind 72
* 17 2969
= 26402 1
= 69 1
+ 59 0
+ 69 0
= 26406 1246
refl 26405
law 26408
subst 26407 0 3637 26302 26409
= 1 26406
add0 59
law 26412
subst 26411 26405 59 26413 26409
subst 26404 26405 26399 26410 26414
= 26402 70
refl 26398
law 26417
subst 26416 2967 1 2973 26418
subst 26403 59 26399 26415 26419
mp 26400 26401 26420
* 127 25296
= 26422 1
* 17 9
* 127 25294
= 26425 1
+ 68 17
* 127 18
+ 26428 127
= 26429 1
+ 71 17
+ 655 163
+ 26432 127
= 26433 1
+ 70 17
+ 69 26435
+ 163 127
+ 655 26437
= 26438 1258
mulS 17 1
law 26440
subst 24999 235 26435 26441 25001
refl 26436
law 26443
subst 26439 26435 235 26442 26444
+ 26432 1
+ 655 6806
= 26446 26447
+ 7070 1
+ 1895 8
= 26449 26450
all 26451
spec 23 69 2410
spec 26452 70 26453
spec 26448 17 26454
subst 26434 26436 26394 26445 26455
= 26429 4526
refl 26427
law 26458
subst 26457 68 71 2410 26459
subst 26430 26431 26394 26456 26460
mulS 17 8
law 26462
subst 26426 26427 26394 26461 26463
= 26422 608
refl 26393
law 26466
subst 26465 25281 9 25299 26467
subst 26423 26424 26394 26464 26468
intro 26469
gen 26470
mp 26397 26421 26471
gen 26472
gen 26473
mp 75 26392 26474
intro 26475
= 236 24696
imp 65 26477
all 26478
= 26260 48
ind 65
= 3637 1
subst 11069 48 0 4398 11071
subst 26482 0 48 26483 26264
mp 26480 26481 26484
= 25078 1
= 26319 1
+ 64 5
* 6 17
= 1 26489
spec 62 1 2410
spec 61 5 26491
refl 24696
law 26493
subst 26490 24696 26488 26492 26494
= 26319 42
refl 26317
law 26497
subst 26496 59 64 2410 26498
subst 26487 26488 24696 26495 26499
subst 26486 26317 24696 26500 26324
intro 26501
gen 26502
mp 26479 26485 26503
gen 26504
mp 67 26476 26505
intro 26506
* 6 208
+ 236 208
= 26508 26509
imp 61 26510
all 26511
+ 26260 0
= 24813 26513
ind 61
= 24817 1
= 1 3638
add0 26260
law 26518
refl 26513
law 26520
subst 26517 26513 26260 26519 26521
subst 3056 26260 26513 26522 26297
subst 26516 0 26513 26523 24821
mp 26514 26515 26524
* 183 6
= 26526 1
+ 7260 183
= 26528 1
+ 60 6
+ 69 5
+ 26531 183
= 26532 1
+ 60 5
s 26534
+ 26531 17
s 26536
= 26537 1
+ 26317 1
s 26539
+ 26319 5
s 26541
= 26542 1
+ 26317 208
+ 26319 6
= 26545 25513
refl 26544
law 26547
subst 26546 26317 236 26327 26548
= 1 26545
addS 26317 1
law 26551
subst 26550 26544 26540 26552 26548
subst 26543 26544 26509 26549 26553
= 26537 208
+ 26531 1
+ 1246 5
= 26556 26557
+ 745 1
+ 1258 5
= 26559 26560
all 26561
spec 29 59 2410
spec 26562 1 26563
spec 26558 5 26564
refl 26535
law 26566
subst 26555 26534 26539 26565 26567
subst 26538 26540 26509 26554 26568
addS 60 5
law 26570
subst 26533 26535 26509 26569 26571
= 26528 25517
subst 26573 58 60 2410 24934
subst 26529 26530 26509 26572 26574
mulS 6 1
law 26576
subst 26527 24932 26509 26575 26577
intro 26578
gen 26579
mp 26512 26525 26580
gen 26581
mp 63 26507 26582
intro 26583
* 51 208
= 26585 208
imp 56 26586
all 26587
* 51 0
= 26589 0
ind 56
mul0 51
law 26592
mp 26590 26591 26593
* 51 6
= 26595 1
+ 55 51
+ 408 51
= 26598 1
+ 55 0
s 26600
+ 408 0
s 26602
= 26603 1
subst 10227 55 1 2410 10229
= 26603 208
add0 55
law 26607
refl 26601
law 26609
subst 26606 26600 55 26608 26610
subst 26604 10218 208 26605 26611
addS 55 0
law 26613
subst 26599 26601 208 26612 26614
mulS 51 1
law 26616
subst 26596 26597 208 26615 26617
intro 26618
gen 26619
mp 26588 26594 26620
mp 57 26584 26621
intro 26622
= 10848 1
+ 26260 1
+ 3637 5
= 26626 1
= 26626 13
refl 26625
law 26629
subst 26628 26260 0 26264 26630
subst 26627 2 1 7028 26631
mulS 1 0
law 26633
subst 26624 26625 1 26632 26634
gen 26635
mp 54 26623 26636
intro 26637
* 0 208
= 26639 0
imp 49 26640
all 26641
= 1509 0
ind 49
mp 26643 26644 10984
* 0 6
= 26646 1
+ 48 0
+ 2228 0
= 26649 1
add0 48
law 26651
subst 26650 48 0 2410 26652
mulS 0 1
law 26654
subst 26647 26648 0 26653 26655
intro 26656
gen 26657
mp 26642 26645 26658
mp 50 26638 26659
intro 26660
= 128 25
imp 26662 3676
= 143 8
imp 26664 3752
all 26665
spec 40 17 2410
spec 26666 5 26667
spec 26663 1 26668
= 2202 1
spec 14 5 2644
subst 26670 13 8 26671 2410
subst 4847 42 8 26672 4529
mp 36 26669 26673
intro 26674
gen 26675
gen 26676
gen 26677
mp 47 26661 26678
intro 26679
+ 17 208
= 26681 25281
imp 26682 37
imp 38 26683
all 26684
= 2969 2967
imp 26686 119
ind 38
subst 26228 2967 1 2973 2410
subst 1911 2969 1 26689 4970
intro 26690
mp 26687 26688 26691
= 25557 9
inj 25 8
law 26694
+ 127 6
= 26696 1
subst 26697 25281 9 25299 2410
= 1 26696
addS 17 1
law 26700
refl 26681
law 26702
subst 26699 26681 25557 26701 26703
subst 25560 26681 9 26698 26704
mp 26693 26695 26705
mp 36 2410 26706
intro 26707
intro 26708
gen 26709
mp 26685 26692 26710
gen 26711
gen 26712
mp 41 26680 26713
intro 26714
+ 127 18
= 26716 1
+ 2175 5
= 26718 1
+ 4576 1
= 2192 19851
spec 19124 17 19125
spec 26721 1 26722
= 26718 13
refl 19
law 26725
subst 26724 18 4576 4590 26726
subst 26719 26720 31 26723 26727
= 1 26718
+ 2175 1
= 26730 19850
spec 5105 5 5106
spec 26731 1 26732
subst 26729 19 20 26733 26726
subst 26717 19 31 26728 26734
gen 26735
gen 26736
gen 26737
mp 35 26715 26738
intro 26739
+ 17 13
+ 150 17
= 1 26742
spec 5105 1 5106
spec 19123 5 26744
refl 26
law 26746
subst 26743 26 26741 26745 26747
= 26716 128
refl 20
law 26750
subst 26749 8 13 8712 26751
subst 26717 26741 26 26748 26752
subst 26719 20 26 26753 26733
gen 26754
gen 26755
gen 26756
mp 30 26740 26757
intro 26758
+ 18 208
+ 17 25281
= 26760 26761
imp 21 26762
all 26763
+ 8 0
+ 5 2967
= 26765 26766
ind 21
+ 18 0
= 26769 1
= 18 25
= 1 2969
refl 2967
law 26773
subst 26772 2967 1 2973 26774
subst 26771 1 2967 26775 4972
add0 8
law 26777
subst 26770 8 26766 26776 26778
mp 26767 26768 26779
+ 2175 6
= 26781 1
s 19
s 26718
= 26784 1
s 20
s 26716
= 26787 1
+ 17 9
+ 127 25294
= 26790 128
refl 26789
law 26792
subst 26791 9 25281 25302 26793
= 1 26790
addS 17 8
law 26796
subst 26795 26789 26786 26797 26793
subst 26788 26789 26761 26794 26798
= 26784 208
refl 26783
law 26801
subst 26800 19 20 2410 26802
subst 26785 26786 26761 26799 26803
addS 18 1
law 26805
subst 26782 26783 26761 26804 26806
intro 26807
gen 26808
mp 26764 26780 26809
gen 26810
gen 26811
mp 24 26759 26812
intro 26813
= 25281 21575
imp 14 26815
all 26816
= 2967 2
ind 14
= 1 8746
refl 2
law 26821
subst 26820 2 1 7028 26822
subst 26226 1 2 26823 2973
mp 26818 26819 26824
s 13
= 1 21578
spec 11 1 2410
spec 10 5 26828
subst 26827 21575 26826 26829 21621
= 25294 208
refl 9
law 26832
subst 26831 8 13 2410 26833
subst 25295 26826 21575 26830 26834
subst 25525 9 21575 26835 25299
intro 26836
gen 26837
mp 26817 26825 26838
gen 26839
mp 16 26814 26840
intro 26841
+ 6 208
s 25281
= 26843 26844
imp 10 26845
all 26846
+ 208 0
= 26848 2968
ind 10
+ 6 0
= 26851 1
subst 25467 1 2967 26775 25489
add0 208
law 26854
subst 26852 208 2968 26853 26855
mp 26849 26850 26856
+ 183 6
= 26858 1
s 7
s 21581
= 26861 1
s 9
s 25294
= 26864 208
refl 26863
law 26866
subst 26865 9 25281 25302 26867
= 26861 208
refl 26860
law 26870
subst 26869 7 9 2410 26871
subst 26862 26863 26844 26868 26872
addS 6 1
law 26874
subst 26859 26860 26844 26873 26875
intro 26876
gen 26877
mp 26847 26857 26878
gen 26879
mp 12 26842 26880
intro 26881
+ 0 208
= 26883 208
imp 3 26884
all 26885
= 3644 0
ind 3
mp 26887 26888 3646
+ 0 6
= 26890 1
s 2
s 8746
= 26893 208
refl 26892
law 26895
subst 26894 2 1 2410 26896
addS 0 1
law 26898
subst 26891 26892 208 26897 26899
intro 26900
gen 26901
mp 26886 26889 26902
mp 4 26882 26903"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2)) → (((n3 + (Nat.succ 0)) = ((Nat.succ (Nat.succ 0)) * n2)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n4) = n0) → False)) → False) → ((((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n3) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n4 : Nat, ((n3 = (((Nat.succ (Nat.succ 0)) * n4) + (Nat.succ 0))) → False)) → False) → ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) = n0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n4) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n4 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n4) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = n0) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ (Nat.succ n1))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n1))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n1))) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n0 + (Nat.succ 0)) = n2) → (((((Nat.succ (Nat.succ (Nat.succ 0))) = 0) → ((Nat.succ 0) = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ (Nat.succ 0))) * n3) + (Nat.succ 0)) = n0) → False)) → False) → False)) → False)) → False)) → False)))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → (((n0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2)) → (((n3 + (Nat.succ 0)) = ((Nat.succ (Nat.succ 0)) * n2)) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n4) = n0)) ∧ (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n3) + n4) = n0))))) ∧ ((∃ n4 : Nat, (n3 = (((Nat.succ (Nat.succ 0)) * n4) + (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = 0) → ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) = n0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n4) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n4 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n4) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) = n0)))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n3) = n0)) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ (Nat.succ n1)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n1))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n1))) * n4))) + n2)))))))) → (((n0 + (Nat.succ 0)) = n2) → ((((Nat.succ (Nat.succ (Nat.succ 0))) = 0) → ((Nat.succ 0) = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ (Nat.succ 0))))) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ (Nat.succ (Nat.succ 0))))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) * n3) + (Nat.succ 0)) = n0))))))))))))) :=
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
