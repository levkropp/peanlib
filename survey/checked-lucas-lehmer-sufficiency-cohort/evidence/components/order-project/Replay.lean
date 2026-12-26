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
v n7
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
* 5 2
s 49
+ 50 3
s 23
* 52 32
s 53
= 51 54
imp 55 9
all 56
imp 57 9
* 3 54
+ 59 49
= 39 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 58 65
imp 66 9
imp 48 67
imp 29 68
all 69
all 70
s 39
+ 72 3
v n5
s 74
* 75 5
s 76
= 73 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 39
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 71 91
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
* 5 3
= 103 13
imp 104 9
all 105
imp 106 9
+ 5 3
= 108 39
imp 109 9
all 110
imp 111 9
= 24 74
imp 113 9
all 114
imp 115 9
imp 116 68
all 117
all 118
s 32
* 120 5
s 121
= 73 122
imp 123 9
all 124
imp 125 9
* 3 122
+ 127 39
= 13 128
imp 129 9
all 130
imp 131 9
imp 132 9
imp 126 133
imp 134 9
imp 135 9
imp 119 136
imp 137 9
imp 138 9
imp 22 139
imp 140 9
imp 141 9
all 142
imp 143 9
imp 144 9
all 145
imp 146 9
imp 147 9
imp 112 148
imp 149 9
imp 150 9
all 151
imp 152 9
imp 107 153
imp 102 154
all 155
all 156
all 157
+ 1 3
= 159 5
imp 160 9
all 161
imp 162 9
* 1 32
s 164
= 4 165
imp 166 9
all 167
imp 168 9
* 3 165
+ 170 1
= 39 171
imp 172 9
all 173
imp 174 9
imp 175 9
imp 169 176
imp 177 9
= 159 7
imp 179 9
all 180
imp 181 9
+ 14 0
= 13 183
imp 184 9
all 185
imp 186 9
imp 187 9
imp 182 188
imp 189 9
+ 75 3
v n10
= 191 192
imp 193 9
all 194
imp 195 9
v n8
* 75 197
s 198
= 73 199
imp 200 9
all 201
imp 202 9
v n9
* 3 199
+ 205 39
= 204 206
imp 207 9
all 208
imp 209 9
imp 210 9
imp 203 211
imp 212 9
+ 120 3
v n6
* 75 215
s 216
= 214 217
imp 218 9
all 219
imp 220 9
* 3 217
+ 222 32
= 25 223
imp 224 9
all 225
imp 226 9
imp 227 9
imp 221 228
imp 229 9
s 75
* 231 197
s 232
= 24 233
imp 234 9
all 235
imp 236 9
* 3 233
+ 238 13
= 204 239
imp 240 9
all 241
imp 242 9
imp 243 9
imp 237 244
imp 245 9
* 231 215
s 247
= 31 248
imp 249 9
all 250
imp 251 9
* 3 248
+ 253 5
= 25 254
imp 255 9
all 256
imp 257 9
imp 258 9
imp 252 259
imp 260 9
v n11
= 24 262
imp 263 9
all 264
imp 265 9
= 31 262
imp 267 9
all 268
imp 269 9
imp 270 9
imp 266 271
imp 272 9
* 2 74
s 2
* 275 39
+ 274 276
v n12
* 278 5
+ 277 279
* 278 3
+ 32 281
= 280 282
imp 283 9
all 284
imp 285 9
imp 286 9
all 287
imp 288 9
* 2 39
+ 74 290
+ 291 279
+ 13 281
= 292 293
imp 294 9
all 295
imp 296 9
imp 297 9
all 298
imp 299 9
imp 300 9
imp 289 301
imp 302 9
imp 303 9
imp 273 304
imp 305 9
imp 261 306
imp 246 307
imp 230 308
imp 213 309
imp 196 310
all 311
all 312
all 313
all 314
all 315
* 75 32
s 317
= 4 318
imp 319 9
all 320
imp 321 9
* 3 318
+ 323 1
= 39 324
imp 325 9
all 326
imp 327 9
imp 328 9
imp 322 329
imp 330 9
= 159 77
imp 332 9
all 333
imp 334 9
+ 82 0
= 13 336
imp 337 9
all 338
imp 339 9
imp 340 9
imp 335 341
imp 342 9
imp 343 9
imp 331 344
imp 345 9
imp 346 9
imp 316 347
imp 348 9
imp 349 9
imp 190 350
imp 351 9
imp 352 9
imp 178 353
imp 354 9
imp 355 9
all 356
imp 357 9
imp 358 9
all 359
imp 360 9
imp 361 9
all 362
imp 363 9
imp 364 9
all 365
imp 366 9
imp 367 9
imp 163 368
imp 369 9
= 24 278
imp 371 9
all 372
imp 373 9
= 31 278
imp 375 9
all 376
imp 377 9
imp 378 9
imp 374 379
imp 380 9
v n13
* 382 5
+ 277 383
* 382 3
+ 32 385
= 384 386
imp 387 9
all 388
imp 389 9
imp 390 9
all 391
imp 392 9
+ 291 383
+ 13 385
= 394 395
imp 396 9
all 397
imp 398 9
imp 399 9
all 400
imp 401 9
imp 402 9
imp 393 403
imp 404 9
imp 405 9
imp 381 406
imp 407 9
imp 261 408
imp 246 409
imp 230 410
imp 213 411
imp 196 412
all 413
all 414
all 415
all 416
all 417
imp 418 347
imp 419 9
imp 420 9
imp 190 421
imp 422 9
imp 423 9
imp 178 424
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
imp 435 9
all 436
imp 437 9
imp 438 9
imp 163 439
imp 440 9
= 24 382
imp 442 9
all 443
imp 444 9
= 31 382
imp 446 9
all 447
imp 448 9
imp 449 9
imp 445 450
imp 451 9
v n14
* 453 5
+ 277 454
* 453 3
+ 32 456
= 455 457
imp 458 9
all 459
imp 460 9
imp 461 9
all 462
imp 463 9
+ 291 454
+ 13 456
= 465 466
imp 467 9
all 468
imp 469 9
imp 470 9
all 471
imp 472 9
imp 473 9
imp 464 474
imp 475 9
imp 476 9
imp 452 477
imp 478 9
imp 261 479
imp 246 480
imp 230 481
imp 213 482
imp 196 483
all 484
all 485
all 486
all 487
all 488
imp 489 347
imp 490 9
imp 491 9
imp 190 492
imp 493 9
imp 494 9
imp 178 495
imp 496 9
imp 497 9
all 498
imp 499 9
imp 500 9
all 501
imp 502 9
imp 503 9
all 504
imp 505 9
imp 506 9
all 507
imp 508 9
imp 509 9
imp 163 510
imp 511 9
+ 13 3
= 513 5
imp 514 9
all 515
imp 516 9
imp 512 517
all 518
imp 519 9
imp 441 520
imp 521 9
imp 522 9
all 523
imp 524 9
imp 370 525
all 526
all 527
= 4 13
imp 529 9
all 530
imp 531 9
* 262 192
= 191 533
imp 534 9
all 535
imp 536 9
imp 537 412
all 538
all 539
all 540
all 541
all 542
* 215 74
s 544
* 545 32
s 546
= 4 547
imp 548 9
all 549
imp 550 9
* 3 547
+ 552 1
= 39 553
imp 554 9
all 555
imp 556 9
imp 557 9
imp 551 558
imp 559 9
* 545 5
s 561
= 159 562
imp 563 9
all 564
imp 565 9
* 3 562
+ 567 0
= 13 568
imp 569 9
all 570
imp 571 9
imp 572 9
imp 566 573
imp 574 9
imp 575 9
imp 560 576
imp 577 9
imp 578 9
imp 543 579
imp 580 9
imp 581 9
imp 190 582
imp 583 9
imp 584 9
imp 178 585
imp 586 9
imp 587 9
all 588
imp 589 9
imp 590 9
all 591
imp 592 9
imp 593 9
all 594
imp 595 9
imp 596 9
all 597
imp 598 9
all 599
imp 367 600
imp 532 601
all 602
all 603
= 4 32
imp 605 9
all 606
imp 607 9
= 159 13
imp 609 9
all 610
imp 611 9
= 191 262
imp 613 9
all 614
imp 615 9
imp 616 412
all 617
all 618
all 619
all 620
all 621
s 215
* 623 32
s 624
= 4 625
imp 626 9
all 627
imp 628 9
* 3 625
+ 630 1
= 39 631
imp 632 9
all 633
imp 634 9
imp 635 9
imp 629 636
imp 637 9
* 623 5
s 639
= 159 640
imp 641 9
all 642
imp 643 9
* 3 640
+ 645 0
= 13 646
imp 647 9
all 648
imp 649 9
imp 650 9
imp 644 651
imp 652 9
imp 653 9
imp 638 654
imp 655 9
imp 656 9
imp 622 657
imp 658 9
imp 659 9
imp 190 660
imp 661 9
imp 662 9
imp 178 663
imp 664 9
imp 665 9
all 666
imp 667 9
imp 668 9
all 669
imp 670 9
imp 671 9
all 672
imp 673 9
imp 674 9
all 675
imp 676 9
imp 677 9
imp 612 678
imp 679 9
+ 32 3
= 681 5
imp 682 9
all 683
imp 684 9
imp 512 685
all 686
imp 687 9
imp 680 688
imp 689 9
* 13 3
= 691 5
imp 692 9
all 693
imp 694 9
imp 438 695
imp 690 696
imp 608 697
all 698
all 699
all 700
= 4 39
imp 702 9
all 703
imp 704 9
s 25
= 24 706
imp 707 9
all 708
imp 709 9
imp 710 68
all 711
all 712
* 231 5
s 714
= 214 715
imp 716 9
all 717
imp 718 9
* 3 715
+ 720 32
= 13 721
imp 722 9
all 723
imp 724 9
imp 725 9
imp 719 726
imp 727 9
imp 728 9
imp 713 729
imp 730 9
imp 731 9
imp 22 732
imp 733 9
imp 734 9
all 735
imp 736 9
imp 737 9
all 738
imp 739 9
imp 616 483
all 741
all 742
all 743
all 744
all 745
imp 746 657
imp 747 9
imp 748 9
imp 190 749
imp 750 9
imp 751 9
imp 178 752
imp 753 9
imp 754 9
all 755
imp 756 9
imp 757 9
all 758
imp 759 9
imp 760 9
all 761
imp 762 9
imp 763 9
all 764
imp 765 9
imp 766 9
= 31 13
imp 768 9
all 769
imp 770 9
= 24 453
imp 772 9
all 773
imp 774 9
= 31 453
imp 776 9
all 777
imp 778 9
imp 779 9
imp 775 780
imp 781 9
v n15
* 783 5
+ 277 784
* 783 3
+ 32 786
= 785 787
imp 788 9
all 789
imp 790 9
imp 791 9
all 792
imp 793 9
+ 291 784
+ 13 786
= 795 796
imp 797 9
all 798
imp 799 9
imp 800 9
all 801
imp 802 9
imp 803 9
imp 794 804
imp 805 9
imp 806 9
imp 782 807
imp 808 9
imp 261 809
imp 246 810
imp 230 811
imp 213 812
imp 196 813
all 814
all 815
all 816
all 817
all 818
imp 819 347
imp 820 9
imp 821 9
imp 190 822
imp 823 9
imp 824 9
imp 178 825
imp 826 9
imp 827 9
all 828
imp 829 9
imp 830 9
all 831
imp 832 9
imp 833 9
all 834
imp 835 9
imp 836 9
all 837
imp 838 9
imp 839 9
imp 771 840
imp 163 841
all 842
imp 767 843
imp 509 844
imp 740 845
imp 102 846
imp 705 847
all 848
all 849
all 850
all 851
imp 852 9
imp 701 853
imp 854 9
imp 855 9
imp 604 856
imp 857 9
imp 858 9
imp 528 859
imp 860 9
imp 861 9
imp 158 862
imp 863 9
imp 864 852"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n3
= 4 5
bot
imp 6 7
all 8
imp 9 7
+ 1 3
v n2
= 11 12
imp 13 7
all 14
imp 15 7
* 1 5
s 17
= 4 18
imp 19 7
all 20
imp 21 7
v n4
* 3 18
+ 24 1
= 23 25
imp 26 7
all 27
imp 28 7
imp 29 7
imp 22 30
imp 31 7
v n1
* 1 33
s 34
= 11 35
imp 36 7
all 37
imp 38 7
* 3 35
+ 40 0
= 12 41
imp 42 7
all 43
imp 44 7
imp 45 7
imp 39 46
imp 47 7
v n5
s 49
+ 50 3
v n11
= 51 52
imp 53 7
all 54
imp 55 7
s 23
+ 57 3
v n8
* 50 59
s 60
= 58 61
imp 62 7
all 63
imp 64 7
v n9
* 3 61
+ 67 23
= 66 68
imp 69 7
all 70
imp 71 7
imp 72 7
imp 65 73
imp 74 7
s 5
+ 76 3
v n6
* 50 78
s 79
= 77 80
imp 81 7
all 82
imp 83 7
v n7
* 3 80
+ 86 5
= 85 87
imp 88 7
all 89
imp 90 7
imp 91 7
imp 84 92
imp 93 7
s 12
+ 95 3
s 50
* 97 59
s 98
= 96 99
imp 100 7
all 101
imp 102 7
* 3 99
+ 104 12
= 66 105
imp 106 7
all 107
imp 108 7
imp 109 7
imp 103 110
imp 111 7
s 33
+ 113 3
* 97 78
s 115
= 114 116
imp 117 7
all 118
imp 119 7
* 3 116
+ 121 33
= 85 122
imp 123 7
all 124
imp 125 7
imp 126 7
imp 120 127
imp 128 7
v n12
= 96 130
imp 131 7
all 132
imp 133 7
= 114 130
imp 135 7
all 136
imp 137 7
imp 138 7
imp 134 139
imp 140 7
* 2 49
s 2
* 143 23
+ 142 144
v n13
* 146 33
+ 145 147
* 146 3
+ 5 149
= 148 150
imp 151 7
all 152
imp 153 7
imp 154 7
all 155
imp 156 7
* 2 23
+ 49 158
+ 159 147
+ 12 149
= 160 161
imp 162 7
all 163
imp 164 7
imp 165 7
all 166
imp 167 7
imp 168 7
imp 157 169
imp 170 7
imp 171 7
imp 141 172
imp 173 7
imp 129 174
imp 112 175
imp 94 176
imp 75 177
imp 56 178
all 179
all 180
all 181
all 182
all 183
s 78
* 185 5
s 186
= 4 187
imp 188 7
all 189
imp 190 7
* 3 187
+ 192 1
= 23 193
imp 194 7
all 195
imp 196 7
imp 197 7
imp 191 198
imp 199 7
* 185 33
s 201
= 11 202
imp 203 7
all 204
imp 205 7
* 3 202
+ 207 0
= 12 208
imp 209 7
all 210
imp 211 7
imp 212 7
imp 206 213
imp 214 7
imp 215 7
imp 200 216
imp 217 7
imp 218 7
imp 184 219
imp 220 7
imp 221 7
imp 48 222
imp 223 7
imp 224 7
imp 32 225
imp 226 7
imp 227 7
all 228
imp 229 7
imp 230 7
all 231
imp 232 7
imp 233 7
all 234
imp 235 7
imp 236 7
all 237
imp 238 7
imp 239 7
imp 16 240
imp 241 7
= 11 33
imp 243 7
all 244
imp 245 7
v n10
= 51 247
imp 248 7
all 249
imp 250 7
= 96 146
imp 252 7
all 253
imp 254 7
= 114 146
imp 256 7
all 257
imp 258 7
imp 259 7
imp 255 260
imp 261 7
v n14
* 263 33
+ 145 264
* 263 3
+ 5 266
= 265 267
imp 268 7
all 269
imp 270 7
imp 271 7
all 272
imp 273 7
+ 159 264
+ 12 266
= 275 276
imp 277 7
all 278
imp 279 7
imp 280 7
all 281
imp 282 7
imp 283 7
imp 274 284
imp 285 7
imp 286 7
imp 262 287
imp 288 7
imp 129 289
imp 112 290
imp 94 291
imp 75 292
imp 251 293
all 294
all 295
all 296
all 297
all 298
* 50 5
s 300
= 4 301
imp 302 7
all 303
imp 304 7
* 3 301
+ 306 1
= 23 307
imp 308 7
all 309
imp 310 7
imp 311 7
imp 305 312
imp 313 7
* 50 33
s 315
= 11 316
imp 317 7
all 318
imp 319 7
* 3 316
+ 321 0
= 12 322
imp 323 7
all 324
imp 325 7
imp 326 7
imp 320 327
imp 328 7
imp 329 7
imp 314 330
imp 331 7
imp 332 7
imp 299 333
imp 334 7
imp 335 7
imp 48 336
imp 337 7
imp 338 7
imp 32 339
imp 340 7
imp 341 7
all 342
imp 343 7
imp 344 7
all 345
imp 346 7
imp 347 7
all 348
imp 349 7
imp 350 7
all 351
imp 352 7
imp 353 7
imp 246 354
imp 355 7
+ 5 3
= 357 33
imp 358 7
all 359
imp 360 7
imp 356 361
all 362
imp 363 7
imp 242 364
imp 365 7
imp 251 178
all 367
all 368
all 369
all 370
all 371
imp 372 333
imp 373 7
imp 374 7
imp 48 375
imp 376 7
imp 377 7
imp 32 378
imp 379 7
imp 380 7
all 381
imp 382 7
imp 383 7
all 384
imp 385 7
imp 386 7
all 387
imp 388 7
imp 389 7
all 390
imp 391 7
* 12 3
= 393 33
imp 394 7
all 395
imp 396 7
imp 392 397
imp 366 398
imp 10 399
all 400
all 401
all 402
= 4 23
imp 404 7
all 405
imp 406 7
= 4 35
imp 408 7
all 409
imp 410 7
+ 40 1
= 12 412
imp 413 7
all 414
imp 415 7
imp 416 7
imp 411 417
imp 418 7
= 96 85
imp 420 7
all 421
imp 422 7
* 95 5
s 424
= 114 425
imp 426 7
all 427
imp 428 7
* 3 425
+ 430 33
= 23 431
imp 432 7
all 433
imp 434 7
imp 435 7
imp 429 436
imp 437 7
* 33 2
s 439
+ 440 3
s 95
* 442 5
s 443
= 441 444
imp 445 7
all 446
imp 447 7
* 3 444
+ 449 439
= 23 450
imp 451 7
all 452
imp 453 7
imp 454 7
imp 448 455
imp 456 7
imp 438 457
imp 423 458
all 459
all 460
= 58 316
imp 462 7
all 463
imp 464 7
+ 321 23
= 12 466
imp 467 7
all 468
imp 469 7
imp 470 7
imp 465 471
imp 472 7
imp 473 7
imp 461 474
imp 475 7
imp 476 7
imp 419 477
imp 478 7
imp 479 7
all 480
imp 481 7
imp 482 7
all 483
imp 484 7
s 85
= 96 486
imp 487 7
all 488
imp 489 7
imp 490 458
all 491
all 492
* 97 33
s 494
= 77 495
imp 496 7
all 497
imp 498 7
* 3 495
+ 500 5
= 12 501
imp 502 7
all 503
imp 504 7
imp 505 7
imp 499 506
imp 507 7
imp 508 7
imp 493 509
imp 510 7
imp 511 7
imp 419 512
imp 513 7
imp 514 7
all 515
imp 516 7
imp 517 7
all 518
imp 519 7
imp 56 293
all 521
all 522
all 523
all 524
all 525
imp 526 219
imp 527 7
imp 528 7
imp 48 529
imp 530 7
imp 531 7
imp 32 532
imp 533 7
imp 534 7
all 535
imp 536 7
imp 537 7
all 538
imp 539 7
imp 540 7
all 541
imp 542 7
imp 543 7
all 544
imp 545 7
imp 546 7
= 114 12
imp 548 7
all 549
imp 550 7
= 96 263
imp 552 7
all 553
imp 554 7
= 114 263
imp 556 7
all 557
imp 558 7
imp 559 7
imp 555 560
imp 561 7
v n15
* 563 33
+ 145 564
* 563 3
+ 5 566
= 565 567
imp 568 7
all 569
imp 570 7
imp 571 7
all 572
imp 573 7
+ 159 564
+ 12 566
= 575 576
imp 577 7
all 578
imp 579 7
imp 580 7
all 581
imp 582 7
imp 583 7
imp 574 584
imp 585 7
imp 586 7
imp 562 587
imp 588 7
imp 129 589
imp 112 590
imp 94 591
imp 75 592
imp 251 593
all 594
all 595
all 596
all 597
all 598
imp 599 333
imp 600 7
imp 601 7
imp 48 602
imp 603 7
imp 604 7
imp 32 605
imp 606 7
imp 607 7
all 608
imp 609 7
imp 610 7
all 611
imp 612 7
imp 613 7
all 614
imp 615 7
imp 616 7
all 617
imp 618 7
imp 619 7
imp 551 620
imp 246 621
all 622
imp 547 623
imp 353 624
imp 520 625
imp 485 626
imp 407 627
all 628
all 629
all 630
all 631
imp 632 7
imp 403 633
= 4 12
imp 635 7
all 636
imp 637 7
= 96 52
imp 639 7
all 640
imp 641 7
= 114 52
imp 643 7
all 644
imp 645 7
imp 646 7
imp 642 647
imp 648 7
* 130 33
+ 145 650
* 130 3
+ 5 652
= 651 653
imp 654 7
all 655
imp 656 7
imp 657 7
all 658
imp 659 7
+ 159 650
+ 12 652
= 661 662
imp 663 7
all 664
imp 665 7
imp 666 7
all 667
imp 668 7
imp 669 7
imp 660 670
imp 671 7
imp 672 7
imp 649 673
imp 674 7
imp 129 675
imp 112 676
imp 94 677
imp 75 678
imp 251 679
all 680
all 681
all 682
all 683
all 684
imp 685 333
imp 686 7
imp 687 7
imp 48 688
imp 689 7
imp 690 7
imp 32 691
imp 692 7
imp 693 7
all 694
imp 695 7
imp 696 7
all 697
imp 698 7
imp 699 7
all 700
imp 701 7
imp 702 7
all 703
imp 704 7
* 52 247
= 51 706
imp 707 7
all 708
imp 709 7
imp 710 178
all 711
all 712
all 713
all 714
all 715
* 78 49
s 717
* 718 5
s 719
= 4 720
imp 721 7
all 722
imp 723 7
* 3 720
+ 725 1
= 23 726
imp 727 7
all 728
imp 729 7
imp 730 7
imp 724 731
imp 732 7
* 718 33
s 734
= 11 735
imp 736 7
all 737
imp 738 7
* 3 735
+ 740 0
= 12 741
imp 742 7
all 743
imp 744 7
imp 745 7
imp 739 746
imp 747 7
imp 748 7
imp 733 749
imp 750 7
imp 751 7
imp 716 752
imp 753 7
imp 754 7
imp 48 755
imp 756 7
imp 757 7
imp 32 758
imp 759 7
imp 760 7
all 761
imp 762 7
imp 763 7
all 764
imp 765 7
imp 766 7
all 767
imp 768 7
imp 769 7
all 770
imp 771 7
all 772
imp 705 773
imp 638 774
all 775
all 776
imp 634 7
imp 778 7
imp 777 779
imp 705 7
imp 246 781
imp 782 7
imp 392 7
imp 246 784
imp 785 7
+ 12 3
= 787 33
imp 788 7
all 789
imp 790 7
imp 356 791
all 792
imp 793 7
imp 786 794
imp 795 7
imp 796 7
all 797
imp 798 7
imp 783 799
all 800
all 801
imp 780 7
imp 803 7
imp 802 804
* 33 3
= 806 12
imp 807 7
all 808
imp 809 7
+ 33 3
= 811 23
imp 812 7
all 813
imp 814 7
= 96 49
imp 816 7
all 817
imp 818 7
imp 819 458
all 820
all 821
* 76 33
s 823
= 58 824
imp 825 7
all 826
imp 827 7
* 3 824
+ 829 23
= 12 830
imp 831 7
all 832
imp 833 7
imp 834 7
imp 828 835
imp 836 7
imp 837 7
imp 822 838
imp 839 7
imp 840 7
imp 419 841
imp 842 7
imp 843 7
all 844
imp 845 7
imp 846 7
all 847
imp 848 7
imp 849 7
imp 815 850
imp 851 7
imp 852 7
all 853
imp 854 7
imp 810 855
imp 485 856
all 857
all 858
all 859
imp 805 7
imp 861 7
imp 860 862
hyp
mp 861 864 864
intro 865
intro 866
mp 863 864 867
intro 868
dne 869
mp 803 864 864
intro 871
intro 872
mp 805 870 873
intro 874
dne 875
mp 778 864 864
intro 877
intro 878
mp 780 876 879
intro 880
dne 881
mp 632 864 864
intro 883
intro 884
mp 634 882 885
intro 886
dne 887
intro 888"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, (((n3 + n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n3) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n3) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n3) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n6) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n6) * n3))) + n7)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n6) * n5))) + n8)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n10)) → False)) → False) → False)) → False) → ((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n0) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, ((((((Nat.succ (Nat.succ 0)) * n7) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n8)) + (n0 * n11)) = (n9 + (n0 * n12))) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, ((((n7 + ((Nat.succ (Nat.succ 0)) * n8)) + (n0 * n11)) = (n10 + (n0 * n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ n1) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n1) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n7) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n7) * n4))) → False)) → False) → (((∀ n12 : Nat, ((n3 = ((n12 * (Nat.succ ((Nat.succ n7) * n4))) + n8)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n7) * n6))) + n9)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n4))) → False)) → False) → (((∀ n12 : Nat, ((n3 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n4))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n0) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, ((((((Nat.succ (Nat.succ 0)) * n8) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9)) + (n0 * n12)) = (n10 + (n0 * n13))) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, ((((n8 + ((Nat.succ (Nat.succ 0)) * n9)) + (n0 * n12)) = (n11 + (n0 * n13))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n2) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n8) + n13) = n3) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n9)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n10)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n12)) → False)) → False) → False)) → False) → ((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n0) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, ((((((Nat.succ (Nat.succ 0)) * n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) + (n0 * n13)) = (n11 + (n0 * n14))) → False)) → False) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, ((((n9 + ((Nat.succ (Nat.succ 0)) * n10)) + (n0 * n13)) = (n12 + (n0 * n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n3) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n3) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False))) → False)) → False) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n6) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n6) * n3))) + n7)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n6) * n5))) + n8)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n10)) → False)) → False) → False)) → False) → ((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n0) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, ((((((Nat.succ (Nat.succ 0)) * n7) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n8)) + (n0 * n11)) = (n9 + (n0 * n12))) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, ((((n7 + ((Nat.succ (Nat.succ 0)) * n8)) + (n0 * n11)) = (n10 + (n0 * n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ n1) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n1) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (n1 * n2)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n7) * n4))) → False)) → False) → (((∀ n12 : Nat, ((n3 = ((n12 * (Nat.succ ((Nat.succ n7) * n4))) + n8)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n7) * n6))) + n9)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n4))) → False)) → False) → (((∀ n12 : Nat, ((n3 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n4))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n0) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, ((((((Nat.succ (Nat.succ 0)) * n8) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9)) + (n0 * n12)) = (n10 + (n0 * n13))) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, ((((n8 + ((Nat.succ (Nat.succ 0)) * n9)) + (n0 * n12)) = (n11 + (n0 * n13))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (n1 * n2)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (n1 * n2)) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ (n1 * n2)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (n1 * n2)) * n6))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n7) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n7) * n4))) → False)) → False) → (((∀ n12 : Nat, ((n3 = ((n12 * (Nat.succ ((Nat.succ n7) * n4))) + n8)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n7) * n6))) + n9)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n4))) → False)) → False) → (((∀ n12 : Nat, ((n3 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n4))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n0) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, ((((((Nat.succ (Nat.succ 0)) * n8) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9)) + (n0 * n12)) = (n10 + (n0 * n13))) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, ((((n8 + ((Nat.succ (Nat.succ 0)) * n9)) + (n0 * n12)) = (n11 + (n0 * n13))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n1) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n8) + n13) = n3) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n9)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n10)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n12)) → False)) → False) → False)) → False) → ((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n0) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, ((((((Nat.succ (Nat.succ 0)) * n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) + (n0 * n13)) = (n11 + (n0 * n14))) → False)) → False) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, ((((n9 + ((Nat.succ (Nat.succ 0)) * n10)) + (n0 * n13)) = (n12 + (n0 * n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n3) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n3) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n1 + n4) = n3) → False)) → False))) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n7) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n7) * n4))) → False)) → False) → (((∀ n12 : Nat, ((n3 = ((n12 * (Nat.succ ((Nat.succ n7) * n4))) + n8)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n7) * n6))) + n9)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n4))) → False)) → False) → (((∀ n12 : Nat, ((n3 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n4))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n0) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, ((((((Nat.succ (Nat.succ 0)) * n8) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9)) + (n0 * n12)) = (n10 + (n0 * n13))) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, ((((n8 + ((Nat.succ (Nat.succ 0)) * n9)) + (n0 * n12)) = (n11 + (n0 * n13))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n2) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n1 * n3) = n2) → False)) → False))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n1)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n8) + n13) = n3) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n9)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n10)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n12)) → False)) → False) → False)) → False) → ((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n0) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, ((((((Nat.succ (Nat.succ 0)) * n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) + (n0 * n13)) = (n11 + (n0 * n14))) → False)) → False) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, ((((n9 + ((Nat.succ (Nat.succ 0)) * n10)) + (n0 * n13)) = (n12 + (n0 * n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n3) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n3) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n8) + n13) = n2) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n9)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n10)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n12)) → False)) → False) → False)) → False) → ((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n0) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, ((((((Nat.succ (Nat.succ 0)) * n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) + (n0 * n13)) = (n11 + (n0 * n14))) → False)) → False) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, ((((n9 + ((Nat.succ (Nat.succ 0)) * n10)) + (n0 * n13)) = (n12 + (n0 * n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n2) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n9) + n14) = n4) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n14 : Nat, ((n5 = ((n14 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n14 : Nat, ((n5 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n13)) → False)) → False) → False)) → False) → ((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n0) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, ((((((Nat.succ (Nat.succ 0)) * n10) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11)) + (n0 * n14)) = (n12 + (n0 * n15))) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, ((((n10 + ((Nat.succ (Nat.succ 0)) * n11)) + (n0 * n14)) = (n13 + (n0 * n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ n4) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n4) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n1)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n8) + n13) = n3) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n9)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n10)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n12)) → False)) → False) → False)) → False) → ((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n0) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, ((((((Nat.succ (Nat.succ 0)) * n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) + (n0 * n13)) = (n11 + (n0 * n14))) → False)) → False) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, ((((n9 + ((Nat.succ (Nat.succ 0)) * n10)) + (n0 * n13)) = (n12 + (n0 * n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n3) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n3) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n8) + n13) = n2) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n9)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n10)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n12)) → False)) → False) → False)) → False) → ((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n0) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, ((((((Nat.succ (Nat.succ 0)) * n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) + (n0 * n13)) = (n11 + (n0 * n14))) → False)) → False) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, ((((n9 + ((Nat.succ (Nat.succ 0)) * n10)) + (n0 * n13)) = (n12 + (n0 * n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n2) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n9) + n14) = n4) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n14 : Nat, ((n5 = ((n14 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n14 : Nat, ((n5 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n13)) → False)) → False) → False)) → False) → ((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n0) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, ((((((Nat.succ (Nat.succ 0)) * n10) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11)) + (n0 * n14)) = (n12 + (n0 * n15))) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, ((((n10 + ((Nat.succ (Nat.succ 0)) * n11)) + (n0 * n14)) = (n13 + (n0 * n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ n4) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n4) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)))))))) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, ((n3 + n4) = n0)) ∧ (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n3)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n3) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n3) * n5))) + n2))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n6) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n6) * n3))) + n7)))) → (((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n6) * n5))) + n8)))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n10)))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) ∧ (∃ n11 : Nat, (((Nat.succ n10) + n11) = n0))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((((Nat.succ (Nat.succ 0)) * n7) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n8)) + (n0 * n11)) = (n9 + (n0 * n12))))) ∧ (∃ n11 : Nat, (∃ n12 : Nat, (((n7 + ((Nat.succ (Nat.succ 0)) * n8)) + (n0 * n11)) = (n10 + (n0 * n12))))))))))))))))) ∧ (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ n1) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n1) * n3))) + (Nat.succ 0))))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + 0))))))))))))) → (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n7) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n7) * n4)))) ∧ (∃ n12 : Nat, (n3 = ((n12 * (Nat.succ ((Nat.succ n7) * n4))) + n8)))) → (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n7) * n6))) + n9)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n4)))) ∧ (∃ n12 : Nat, (n3 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n4))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) ∧ (∃ n12 : Nat, (((Nat.succ n11) + n12) = n0))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((((Nat.succ (Nat.succ 0)) * n8) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9)) + (n0 * n12)) = (n10 + (n0 * n13))))) ∧ (∃ n12 : Nat, (∃ n13 : Nat, (((n8 + ((Nat.succ (Nat.succ 0)) * n9)) + (n0 * n12)) = (n11 + (n0 * n13))))))))))))))))) ∧ (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n2) * n4))) + (Nat.succ 0))))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + 0))))))))))))) ∧ (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) ∧ (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n8) + n13) = n3)) → (((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n9)))) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n10)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n12)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) ∧ (∃ n13 : Nat, (((Nat.succ n12) + n13) = n0))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((((Nat.succ (Nat.succ 0)) * n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) + (n0 * n13)) = (n11 + (n0 * n14))))) ∧ (∃ n13 : Nat, (∃ n14 : Nat, (((n9 + ((Nat.succ (Nat.succ 0)) * n10)) + (n0 * n13)) = (n12 + (n0 * n14))))))))))))))))) ∧ (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n3) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n3) * n5))) + (Nat.succ 0))))) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + 0))))))))))))) → (∃ n4 : Nat, ((n2 + n4) = n3))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n6) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n6) * n3))) + n7)))) → (((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n6) * n5))) + n8)))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n10)))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) ∧ (∃ n11 : Nat, (((Nat.succ n10) + n11) = n0))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((((Nat.succ (Nat.succ 0)) * n7) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n8)) + (n0 * n11)) = (n9 + (n0 * n12))))) ∧ (∃ n11 : Nat, (∃ n12 : Nat, (((n7 + ((Nat.succ (Nat.succ 0)) * n8)) + (n0 * n11)) = (n10 + (n0 * n12))))))))))))))))) ∧ (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ n1) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n1) * n3))) + (Nat.succ 0))))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + 0)))))))))))) → (∀ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (n1 * n2))) → (((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n7) * n4)))) ∧ (∃ n12 : Nat, (n3 = ((n12 * (Nat.succ ((Nat.succ n7) * n4))) + n8)))) → (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n7) * n6))) + n9)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n4)))) ∧ (∃ n12 : Nat, (n3 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n4))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) ∧ (∃ n12 : Nat, (((Nat.succ n11) + n12) = n0))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((((Nat.succ (Nat.succ 0)) * n8) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9)) + (n0 * n12)) = (n10 + (n0 * n13))))) ∧ (∃ n12 : Nat, (∃ n13 : Nat, (((n8 + ((Nat.succ (Nat.succ 0)) * n9)) + (n0 * n12)) = (n11 + (n0 * n13))))))))))))))))) ∧ (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (n1 * n2)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (n1 * n2)) * n4))) + (Nat.succ 0))))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ (n1 * n2)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (n1 * n2)) * n6))) + 0))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n7) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n7) * n4)))) ∧ (∃ n12 : Nat, (n3 = ((n12 * (Nat.succ ((Nat.succ n7) * n4))) + n8)))) → (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n7) * n6))) + n9)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n4)))) ∧ (∃ n12 : Nat, (n3 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n4))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) ∧ (∃ n12 : Nat, (((Nat.succ n11) + n12) = n0))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((((Nat.succ (Nat.succ 0)) * n8) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9)) + (n0 * n12)) = (n10 + (n0 * n13))))) ∧ (∃ n12 : Nat, (∃ n13 : Nat, (((n8 + ((Nat.succ (Nat.succ 0)) * n9)) + (n0 * n12)) = (n11 + (n0 * n13))))))))))))))))) ∧ (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n1) * n4))) + (Nat.succ 0))))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + 0))))))))))))) ∧ (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) ∧ (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n8) + n13) = n3)) → (((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n9)))) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n10)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n12)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) ∧ (∃ n13 : Nat, (((Nat.succ n12) + n13) = n0))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((((Nat.succ (Nat.succ 0)) * n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) + (n0 * n13)) = (n11 + (n0 * n14))))) ∧ (∃ n13 : Nat, (∃ n14 : Nat, (((n9 + ((Nat.succ (Nat.succ 0)) * n10)) + (n0 * n13)) = (n12 + (n0 * n14))))))))))))))))) ∧ (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n3) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n3) * n5))) + (Nat.succ 0))))) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + 0))))))))))))) → (∃ n4 : Nat, ((n1 + n4) = n3))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n7) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n7) * n4)))) ∧ (∃ n12 : Nat, (n3 = ((n12 * (Nat.succ ((Nat.succ n7) * n4))) + n8)))) → (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n7) * n6))) + n9)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n4)))) ∧ (∃ n12 : Nat, (n3 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n4))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) ∧ (∃ n12 : Nat, (((Nat.succ n11) + n12) = n0))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((((Nat.succ (Nat.succ 0)) * n8) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9)) + (n0 * n12)) = (n10 + (n0 * n13))))) ∧ (∃ n12 : Nat, (∃ n13 : Nat, (((n8 + ((Nat.succ (Nat.succ 0)) * n9)) + (n0 * n12)) = (n11 + (n0 * n13))))))))))))))))) ∧ (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n2) * n4))) + (Nat.succ 0))))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + 0)))))))))))) → (∃ n3 : Nat, ((n1 * n3) = n2)))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n1))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n3)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n8) + n13) = n3)) → (((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n9)))) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n10)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n12)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) ∧ (∃ n13 : Nat, (((Nat.succ n12) + n13) = n0))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((((Nat.succ (Nat.succ 0)) * n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) + (n0 * n13)) = (n11 + (n0 * n14))))) ∧ (∃ n13 : Nat, (∃ n14 : Nat, (((n9 + ((Nat.succ (Nat.succ 0)) * n10)) + (n0 * n13)) = (n12 + (n0 * n14))))))))))))))))) ∧ (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n3) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n3) * n5))) + (Nat.succ 0))))) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + 0)))))))))))) → (((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n8) + n13) = n2)) → (((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n9)))) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n10)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n12)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) ∧ (∃ n13 : Nat, (((Nat.succ n12) + n13) = n0))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((((Nat.succ (Nat.succ 0)) * n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) + (n0 * n13)) = (n11 + (n0 * n14))))) ∧ (∃ n13 : Nat, (∃ n14 : Nat, (((n9 + ((Nat.succ (Nat.succ 0)) * n10)) + (n0 * n13)) = (n12 + (n0 * n14))))))))))))))))) ∧ (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n2) * n5))) + (Nat.succ 0))))) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + 0)))))))))))) → False) → (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n4)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n3)) → ((∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n9) + n14) = n4)) → (((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n14 : Nat, (n5 = ((n14 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n14 : Nat, (n5 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n13)))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) ∧ (∃ n14 : Nat, (((Nat.succ n13) + n14) = n0))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n10) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11)) + (n0 * n14)) = (n12 + (n0 * n15))))) ∧ (∃ n14 : Nat, (∃ n15 : Nat, (((n10 + ((Nat.succ (Nat.succ 0)) * n11)) + (n0 * n14)) = (n13 + (n0 * n15))))))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ n4) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n4) * n6))) + (Nat.succ 0))))) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + 0)))))))))))) → False))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n1))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n3)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n8) + n13) = n3)) → (((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n9)))) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n10)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n12)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) ∧ (∃ n13 : Nat, (((Nat.succ n12) + n13) = n0))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((((Nat.succ (Nat.succ 0)) * n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) + (n0 * n13)) = (n11 + (n0 * n14))))) ∧ (∃ n13 : Nat, (∃ n14 : Nat, (((n9 + ((Nat.succ (Nat.succ 0)) * n10)) + (n0 * n13)) = (n12 + (n0 * n14))))))))))))))))) ∧ (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n3) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n3) * n5))) + (Nat.succ 0))))) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + 0)))))))))))) → (((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n8) + n13) = n2)) → (((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n9)))) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n10)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n12)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) ∧ (∃ n13 : Nat, (((Nat.succ n12) + n13) = n0))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((((Nat.succ (Nat.succ 0)) * n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) + (n0 * n13)) = (n11 + (n0 * n14))))) ∧ (∃ n13 : Nat, (∃ n14 : Nat, (((n9 + ((Nat.succ (Nat.succ 0)) * n10)) + (n0 * n13)) = (n12 + (n0 * n14))))))))))))))))) ∧ (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n2) * n5))) + (Nat.succ 0))))) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + 0)))))))))))) → False) → (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n4)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n3)) → ((∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n9) + n14) = n4)) → (((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n14 : Nat, (n5 = ((n14 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n14 : Nat, (n5 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n13)))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) ∧ (∃ n14 : Nat, (((Nat.succ n13) + n14) = n0))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n10) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11)) + (n0 * n14)) = (n12 + (n0 * n15))))) ∧ (∃ n14 : Nat, (∃ n15 : Nat, (((n10 + ((Nat.succ (Nat.succ 0)) * n11)) + (n0 * n14)) = (n13 + (n0 * n15))))))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ n4) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n4) * n6))) + (Nat.succ 0))))) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + 0)))))))))))) → False)))))))))))))) :=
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
