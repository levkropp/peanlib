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
v n5
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n6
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
s 2
+ 27 3
= 28 5
imp 29 7
all 30
imp 31 7
* 5 3
v n4
= 33 34
imp 35 7
all 36
imp 37 7
= 4 34
imp 39 7
all 40
imp 41 7
v n2
+ 2 43
v n3
= 44 45
imp 42 46
+ 34 3
= 48 2
imp 49 7
all 50
imp 51 7
= 43 0
imp 52 53
imp 54 7
imp 47 55
imp 56 7
* 1 11
s 58
= 4 59
imp 60 7
all 61
imp 62 7
* 3 59
+ 64 1
= 43 65
imp 66 7
all 67
imp 68 7
imp 69 7
imp 63 70
imp 71 7
s 43
+ 73 3
= 74 13
imp 75 7
all 76
imp 77 7
s 11
+ 79 3
* 73 45
s 81
= 80 82
imp 83 7
all 84
imp 85 7
* 3 82
+ 87 11
= 34 88
imp 89 7
all 90
imp 91 7
imp 92 7
imp 86 93
imp 94 7
* 11 2
s 96
+ 97 3
s 73
* 99 45
s 100
= 98 101
imp 102 7
all 103
imp 104 7
* 3 101
+ 106 96
= 34 107
imp 108 7
all 109
imp 110 7
imp 111 7
imp 105 112
imp 113 7
imp 95 114
imp 78 115
all 116
all 117
s 45
+ 119 3
s 34
* 121 11
s 122
= 120 123
imp 124 7
all 125
imp 126 7
* 3 123
+ 128 45
= 43 129
imp 130 7
all 131
imp 132 7
imp 133 7
imp 127 134
imp 135 7
imp 136 7
imp 118 137
imp 138 7
imp 139 7
imp 72 140
imp 141 7
imp 142 7
all 143
imp 144 7
imp 145 7
all 146
imp 147 7
= 13 0
s 27
= 43 150
imp 149 151
+ 1 3
v n7
= 153 154
imp 155 7
all 156
imp 157 7
= 120 154
imp 159 7
all 160
imp 161 7
* 154 3
+ 163 45
= 164 150
imp 165 7
all 166
imp 167 7
imp 168 7
imp 162 169
imp 170 7
imp 158 171
imp 172 7
imp 152 173
imp 174 7
= 120 59
imp 176 7
all 177
imp 178 7
+ 64 45
= 43 180
imp 181 7
all 182
imp 183 7
imp 184 7
imp 179 185
imp 186 7
= 74 154
imp 188 7
all 189
imp 190 7
v n9
= 192 0
* 11 11
v n8
+ 194 195
= 3 196
imp 193 197
v n10
= 153 199
imp 200 7
all 201
imp 202 7
= 80 199
imp 204 7
all 205
imp 206 7
* 199 3
+ 208 11
* 43 43
+ 210 192
= 209 211
imp 212 7
all 213
imp 214 7
imp 215 7
imp 207 216
imp 217 7
imp 203 218
imp 219 7
imp 198 220
imp 221 7
s 119
* 223 34
s 224
= 80 225
imp 226 7
all 227
imp 228 7
* 3 225
+ 230 11
= 5 231
imp 232 7
all 233
imp 234 7
imp 235 7
imp 229 236
imp 237 7
imp 238 7
imp 222 239
imp 240 7
imp 241 7
all 242
imp 243 7
imp 95 244
imp 191 245
all 246
all 247
s 5
* 249 11
s 250
= 153 251
imp 252 7
all 253
imp 254 7
* 3 251
+ 256 0
= 43 257
imp 258 7
all 259
imp 260 7
imp 261 7
imp 255 262
imp 263 7
imp 264 7
imp 248 265
imp 266 7
imp 267 7
imp 187 268
imp 269 7
imp 270 7
imp 175 271
imp 272 7
imp 273 7
all 274
imp 275 7
imp 276 7
all 277
imp 278 7
imp 279 7
all 280
imp 281 7
* 1 45
s 283
= 4 284
imp 285 7
all 286
imp 287 7
* 3 284
+ 289 1
= 34 290
imp 291 7
all 292
imp 293 7
imp 294 7
imp 288 295
imp 296 7
= 153 59
imp 298 7
all 299
imp 300 7
+ 64 0
= 43 302
imp 303 7
all 304
imp 305 7
imp 306 7
imp 301 307
imp 308 7
+ 249 3
* 150 199
= 310 311
imp 312 7
all 313
imp 314 7
+ 121 3
* 249 195
s 317
= 316 318
imp 319 7
all 320
imp 321 7
* 3 318
+ 323 34
= 192 324
imp 325 7
all 326
imp 327 7
imp 328 7
imp 322 329
imp 330 7
* 249 13
s 332
= 120 333
imp 334 7
all 335
imp 336 7
* 3 333
+ 338 45
= 154 339
imp 340 7
all 341
imp 342 7
imp 343 7
imp 337 344
imp 345 7
s 249
* 347 195
s 348
= 74 349
imp 350 7
all 351
imp 352 7
* 3 349
+ 354 43
= 192 355
imp 356 7
all 357
imp 358 7
imp 359 7
imp 353 360
imp 361 7
* 347 13
s 363
= 80 364
imp 365 7
all 366
imp 367 7
* 3 364
+ 369 11
= 154 370
imp 371 7
all 372
imp 373 7
imp 374 7
imp 368 375
imp 376 7
v n14
= 74 378
imp 379 7
all 380
imp 381 7
= 80 378
imp 383 7
all 384
imp 385 7
imp 386 7
imp 382 387
imp 388 7
* 2 5
* 27 34
+ 390 391
v n15
* 393 11
+ 392 394
* 393 3
+ 45 396
= 395 397
imp 398 7
all 399
imp 400 7
imp 401 7
all 402
imp 403 7
* 2 34
+ 5 405
+ 406 394
+ 43 396
= 407 408
imp 409 7
all 410
imp 411 7
imp 412 7
all 413
imp 414 7
imp 415 7
imp 404 416
imp 417 7
imp 418 7
imp 389 419
imp 420 7
imp 377 421
imp 362 422
imp 346 423
imp 331 424
imp 315 425
all 426
all 427
all 428
all 429
all 430
* 150 5
s 432
* 433 45
s 434
= 4 435
imp 436 7
all 437
imp 438 7
* 3 435
+ 440 1
= 34 441
imp 442 7
all 443
imp 444 7
imp 445 7
imp 439 446
imp 447 7
* 433 11
s 449
= 153 450
imp 451 7
all 452
imp 453 7
* 3 450
+ 455 0
= 43 456
imp 457 7
all 458
imp 459 7
imp 460 7
imp 454 461
imp 462 7
imp 463 7
imp 448 464
imp 465 7
imp 466 7
imp 431 467
imp 468 7
imp 469 7
imp 309 470
imp 471 7
imp 472 7
imp 297 473
imp 474 7
imp 475 7
all 476
imp 477 7
imp 478 7
all 479
imp 480 7
imp 481 7
all 482
imp 483 7
imp 484 7
all 485
imp 486 7
* 2 199
= 310 488
imp 489 7
all 490
imp 491 7
imp 492 425
all 493
all 494
all 495
all 496
all 497
s 390
* 499 45
s 500
= 4 501
imp 502 7
all 503
imp 504 7
* 3 501
+ 506 1
= 34 507
imp 508 7
all 509
imp 510 7
imp 511 7
imp 505 512
imp 513 7
* 499 11
s 515
= 153 516
imp 517 7
all 518
imp 519 7
* 3 516
+ 521 0
= 43 522
imp 523 7
all 524
imp 525 7
imp 526 7
imp 520 527
imp 528 7
imp 529 7
imp 514 530
imp 531 7
imp 532 7
imp 498 533
imp 534 7
imp 535 7
imp 309 536
imp 537 7
imp 538 7
imp 297 539
imp 540 7
imp 541 7
all 542
imp 543 7
imp 544 7
all 545
imp 546 7
imp 547 7
all 548
imp 549 7
imp 550 7
all 551
imp 552 7
imp 553 7
imp 554 7
imp 487 555
imp 556 7
imp 282 557
imp 148 558
imp 57 559
imp 42 560
imp 38 561
imp 32 562
imp 26 563
all 564
all 565
all 566
all 567
all 568
imp 191 115
all 570
all 571
= 316 251
imp 573 7
all 574
imp 575 7
+ 256 34
= 43 577
imp 578 7
all 579
imp 580 7
imp 581 7
imp 576 582
imp 583 7
imp 584 7
imp 572 585
imp 586 7
imp 587 7
imp 72 588
imp 589 7
imp 590 7
all 591
imp 592 7
imp 593 7
all 594
imp 595 7
s 154
= 74 597
imp 598 7
all 599
imp 600 7
imp 601 115
all 602
all 603
* 347 11
s 605
= 120 606
imp 607 7
all 608
imp 609 7
* 3 606
+ 611 45
= 43 612
imp 613 7
all 614
imp 615 7
imp 616 7
imp 610 617
imp 618 7
imp 619 7
imp 604 620
imp 621 7
imp 622 7
imp 72 623
imp 624 7
imp 625 7
all 626
imp 627 7
imp 628 7
all 629
imp 630 7
= 310 199
imp 632 7
all 633
imp 634 7
v n13
= 74 636
imp 637 7
all 638
imp 639 7
= 80 636
imp 641 7
all 642
imp 643 7
imp 644 7
imp 640 645
imp 646 7
* 378 11
+ 392 648
* 378 3
+ 45 650
= 649 651
imp 652 7
all 653
imp 654 7
imp 655 7
all 656
imp 657 7
+ 406 648
+ 43 650
= 659 660
imp 661 7
all 662
imp 663 7
imp 664 7
all 665
imp 666 7
imp 667 7
imp 658 668
imp 669 7
imp 670 7
imp 647 671
imp 672 7
imp 377 673
imp 362 674
imp 346 675
imp 331 676
imp 635 677
all 678
all 679
all 680
all 681
all 682
* 249 45
s 684
= 4 685
imp 686 7
all 687
imp 688 7
* 3 685
+ 690 1
= 34 691
imp 692 7
all 693
imp 694 7
imp 695 7
imp 689 696
imp 697 7
imp 698 265
imp 699 7
imp 700 7
imp 683 701
imp 702 7
imp 703 7
imp 309 704
imp 705 7
imp 706 7
imp 297 707
imp 708 7
imp 709 7
all 710
imp 711 7
imp 712 7
all 713
imp 714 7
imp 715 7
all 716
imp 717 7
imp 718 7
all 719
imp 720 7
v n11
= 310 722
imp 723 7
all 724
imp 725 7
imp 726 677
all 727
all 728
all 729
all 730
all 731
s 13
* 733 45
s 734
= 4 735
imp 736 7
all 737
imp 738 7
* 3 735
+ 740 1
= 34 741
imp 742 7
all 743
imp 744 7
imp 745 7
imp 739 746
imp 747 7
* 733 11
s 749
= 153 750
imp 751 7
all 752
imp 753 7
* 3 750
+ 755 0
= 43 756
imp 757 7
all 758
imp 759 7
imp 760 7
imp 754 761
imp 762 7
imp 763 7
imp 748 764
imp 765 7
imp 766 7
imp 732 767
imp 768 7
imp 769 7
imp 309 770
imp 771 7
imp 772 7
imp 297 773
imp 774 7
imp 775 7
all 776
imp 777 7
imp 778 7
all 779
imp 780 7
imp 781 7
all 782
imp 783 7
imp 784 7
all 785
imp 786 7
imp 787 7
= 153 11
imp 789 7
all 790
imp 791 7
= 80 43
imp 793 7
all 794
imp 795 7
imp 635 425
all 797
all 798
all 799
all 800
all 801
imp 802 701
imp 803 7
imp 804 7
imp 309 805
imp 806 7
imp 807 7
imp 297 808
imp 809 7
imp 810 7
all 811
imp 812 7
imp 813 7
all 814
imp 815 7
imp 816 7
all 817
imp 818 7
imp 819 7
all 820
imp 821 7
imp 822 7
imp 796 823
imp 792 824
all 825
imp 788 826
imp 721 827
imp 631 828
imp 596 829
imp 42 830
all 831
all 832
all 833
all 834
= 4 43
imp 836 7
all 837
imp 838 7
v n12
= 74 840
imp 841 7
all 842
imp 843 7
= 80 840
imp 845 7
all 846
imp 847 7
imp 848 7
imp 844 849
imp 850 7
* 636 11
+ 392 852
* 636 3
+ 45 854
= 853 855
imp 856 7
all 857
imp 858 7
imp 859 7
all 860
imp 861 7
+ 406 852
+ 43 854
= 863 864
imp 865 7
all 866
imp 867 7
imp 868 7
all 869
imp 870 7
imp 871 7
imp 862 872
imp 873 7
imp 874 7
imp 851 875
imp 876 7
imp 377 877
imp 362 878
imp 346 879
imp 331 880
imp 635 881
all 882
all 883
all 884
all 885
all 886
imp 887 701
imp 888 7
imp 889 7
imp 309 890
imp 891 7
imp 892 7
imp 297 893
imp 894 7
imp 895 7
all 896
imp 897 7
imp 898 7
all 899
imp 900 7
imp 901 7
all 902
imp 903 7
imp 904 7
all 905
imp 906 7
imp 907 7
imp 796 908
imp 792 909
all 910
= 80 210
imp 912 7
all 913
imp 914 7
imp 911 915
imp 839 916
all 917
all 918
= 74 199
imp 920 7
all 921
imp 922 7
imp 923 115
all 924
all 925
+ 597 3
s 195
* 928 11
s 929
= 927 930
imp 931 7
all 932
imp 933 7
* 3 930
+ 935 154
= 43 936
imp 937 7
all 938
imp 939 7
imp 940 7
imp 934 941
imp 942 7
imp 943 7
imp 926 944
imp 945 7
imp 946 7
imp 72 947
imp 948 7
imp 949 7
all 950
imp 951 7
imp 952 7
all 953
imp 954 7
s 199
s 956
= 74 957
imp 958 7
all 959
imp 960 7
imp 961 115
all 962
all 963
+ 733 3
s 928
s 966
* 967 11
s 968
= 965 969
imp 970 7
all 971
imp 972 7
* 3 969
+ 974 13
= 43 975
imp 976 7
all 977
imp 978 7
imp 979 7
imp 973 980
imp 981 7
imp 982 7
imp 964 983
imp 984 7
imp 985 7
imp 72 986
imp 987 7
imp 988 7
all 989
imp 990 7
imp 991 7
all 992
imp 993 7
+ 43 1
= 995 45
= 4 45
imp 997 7
all 998
imp 999 7
+ 2 11
= 1001 43
imp 1000 1002
+ 45 3
= 1004 2
imp 1005 7
all 1006
imp 1007 7
= 11 0
imp 1008 1009
imp 1010 7
imp 1003 1011
imp 1012 7
= 5 0
imp 1014 151
= 153 13
imp 1016 7
all 1017
imp 1018 7
= 120 13
imp 1020 7
all 1021
imp 1022 7
* 13 3
+ 1024 45
= 1025 150
imp 1026 7
all 1027
imp 1028 7
imp 1029 7
imp 1023 1030
imp 1031 7
imp 1019 1032
imp 1033 7
imp 1015 1034
imp 1035 7
= 74 722
imp 1037 7
all 1038
imp 1039 7
= 195 0
+ 194 154
= 3 1042
imp 1041 1043
= 153 192
imp 1045 7
all 1046
imp 1047 7
= 80 192
imp 1049 7
all 1050
imp 1051 7
* 192 3
+ 1053 11
+ 210 195
= 1054 1055
imp 1056 7
all 1057
imp 1058 7
imp 1059 7
imp 1052 1060
imp 1061 7
imp 1048 1062
imp 1063 7
imp 1044 1064
imp 1065 7
imp 1066 239
imp 1067 7
imp 1068 7
all 1069
imp 1070 7
imp 95 1071
imp 1040 1072
all 1073
all 1074
s 192
* 1076 11
s 1077
= 153 1078
imp 1079 7
all 1080
imp 1081 7
* 3 1078
+ 1083 0
= 43 1084
imp 1085 7
all 1086
imp 1087 7
imp 1088 7
imp 1082 1089
imp 1090 7
imp 1091 7
imp 1075 1092
imp 1093 7
imp 1094 7
imp 187 1095
imp 1096 7
imp 1097 7
imp 1036 1098
imp 1099 7
imp 1100 7
all 1101
imp 1102 7
imp 1103 7
all 1104
imp 1105 7
imp 1106 7
all 1107
imp 1108 7
= 4 11
imp 1110 7
all 1111
imp 1112 7
= 12 43
imp 1114 7
all 1115
imp 1116 7
= 3 11
imp 19 1118
imp 1117 1119
all 1120
imp 1121 7
imp 1113 1122
imp 1123 7
= 12 45
imp 1125 7
all 1126
imp 1127 7
= 316 194
imp 1129 7
all 1130
imp 1131 7
imp 1128 1132
imp 1124 1133
imp 1109 1134
imp 1013 1135
imp 996 1136
imp 994 1137
imp 955 1138
all 1139
all 1140
all 1141
all 1142
all 1143
all 1144
imp 919 1145
imp 835 1146
imp 569 1147"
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
= 55 5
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
+ 51 1
= 226 5
imp 227 89
all 228
imp 229 89
= 25 69
imp 231 89
all 232
imp 233 89
imp 230 234
all 235
all 236
= 70 5
imp 238 89
all 239
imp 240 89
imp 202 118
imp 241 242
all 243
all 244
= 48 5
imp 246 89
all 247
imp 248 89
imp 249 201
all 250
= 59 17
imp 252 89
all 253
imp 254 89
imp 255 114
imp 241 256
all 257
all 258
= 59 51
imp 260 89
all 261
imp 262 89
= 1 51
imp 263 264
all 265
= 8 0
imp 267 89
all 268
imp 269 89
imp 270 201
all 271
* 122 1
= 273 17
imp 274 89
all 275
imp 276 89
= 273 18
imp 278 89
all 279
imp 280 89
= 273 5
imp 282 89
all 283
imp 284 89
imp 281 285
imp 277 286
all 287
all 288
all 289
s 51
+ 291 1
* 51 5
s 293
= 292 294
imp 295 89
all 296
imp 297 89
* 1 294
+ 299 51
= 17 300
imp 301 89
all 302
imp 303 89
imp 304 89
imp 298 305
imp 306 89
= 179 0
imp 308 89
all 309
imp 310 89
* 178 122
s 312
= 7 313
imp 314 89
all 315
imp 316 89
* 1 313
+ 318 5
= 137 319
imp 320 89
all 321
imp 322 89
imp 323 89
imp 317 324
imp 325 89
v n5
* 5 327
s 328
+ 329 1
s 178
* 331 122
s 332
= 330 333
imp 334 89
all 335
imp 336 89
* 1 333
+ 338 328
= 137 339
imp 340 89
all 341
imp 342 89
imp 343 89
imp 337 344
imp 345 89
imp 326 346
imp 311 347
all 348
all 349
imp 307 89
imp 350 351
imp 352 89
imp 353 89
imp 307 354
imp 355 89
imp 356 89
all 357
imp 358 89
imp 359 89
all 360
imp 361 89
all 362
= 226 6
imp 364 89
all 365
imp 366 89
all 367
= 226 17
imp 369 89
all 370
imp 371 89
= 226 69
imp 373 89
all 374
imp 375 89
imp 230 376
imp 372 377
all 378
all 379
= 273 69
imp 381 89
all 382
imp 383 89
imp 277 384
all 385
all 386
all 387
imp 183 118
all 389
all 390
= 8 122
imp 392 89
all 393
imp 394 89
imp 395 255
imp 230 396
all 397
imp 131 89
imp 398 399
imp 400 89
imp 401 89
imp 230 402
imp 403 89
imp 404 89
all 405
imp 406 89
all 407
all 408
s 122
= 7 410
imp 411 89
all 412
imp 413 89
* 410 1
+ 415 5
= 416 17
imp 417 89
all 418
imp 419 89
imp 420 89
imp 414 421
imp 422 89
imp 423 89
all 424
imp 425 89
all 426
all 427
* 313 1
+ 429 5
= 430 137
imp 431 89
all 432
imp 433 89
imp 434 89
imp 317 435
imp 436 89
imp 437 326
all 438
all 439
all 440
all 441
imp 326 89
all 443
imp 444 89
all 445
all 446
all 447
imp 230 207
all 449
* 5 5
* 5 451
s 452
= 58 453
imp 454 89
all 455
imp 456 89
imp 230 457
all 458
* 122 17
* 460 59
* 158 70
= 461 462
all 463
all 464
all 465
all 466
= 226 137
imp 468 89
all 469
imp 470 89
= 8 137
imp 472 89
all 473
imp 474 89
= 59 327
imp 476 89
all 477
imp 478 89
imp 475 479
imp 230 480
all 481
= 25 122
imp 483 89
all 484
imp 485 89
= 7 17
imp 487 89
all 488
imp 489 89
* 178 327
s 491
* 492 5
* 410 327
s 494
* 495 1
s 496
= 493 497
imp 498 89
all 499
imp 500 89
imp 501 89
all 502
imp 503 89
imp 490 504
imp 486 505
imp 482 506
imp 471 507
all 508
all 509
all 510
all 511
s 70
* 5 513
+ 514 1
* 17 515
s 516
s 69
* 518 513
= 517 519
all 520
all 521
all 522
= 59 122
imp 524 89
all 525
imp 526 89
imp 214 527
imp 230 528
all 529
= 7 122
imp 531 89
all 532
imp 533 89
* 6 137
s 535
* 536 1
* 410 137
s 538
* 539 17
s 540
= 537 541
imp 542 89
all 543
imp 544 89
imp 534 545
all 546
imp 547 89
all 548
imp 549 89
imp 530 550
imp 372 551
all 552
all 553
s 415
+ 460 5
* 555 556
+ 17 557
* 1 556
+ 559 17
* 560 410
+ 561 5
= 558 562
all 563
all 564
all 565
all 566
= 179 539
imp 568 89
all 569
imp 570 89
* 1 539
+ 572 17
= 327 573
imp 574 89
all 575
imp 576 89
imp 577 89
imp 571 578
imp 579 89
* 539 1
= 581 5
imp 582 89
all 583
imp 584 89
+ 327 5
= 586 573
imp 587 89
all 588
imp 589 89
imp 590 89
imp 571 591
imp 592 89
imp 585 593
imp 580 594
all 595
all 596
all 597
all 598
all 599
= 226 122
imp 601 89
all 602
imp 603 89
= 59 137
imp 605 89
all 606
imp 607 89
imp 395 608
imp 230 609
all 610
= 5 573
imp 612 89
all 613
imp 614 89
imp 615 89
imp 571 616
imp 617 89
= 179 327
imp 619 89
all 620
imp 621 89
v n6
* 178 623
s 624
= 7 625
imp 626 89
all 627
imp 628 89
v n7
* 1 625
+ 631 5
= 630 632
imp 633 89
all 634
imp 635 89
imp 636 89
imp 629 637
imp 638 89
= 122 632
imp 640 89
all 641
imp 642 89
imp 643 89
imp 629 644
imp 645 89
imp 639 646
imp 622 647
all 648
all 649
imp 650 89
imp 618 651
imp 652 89
imp 653 89
all 654
imp 655 89
imp 395 656
imp 611 657
imp 604 658
all 659
all 660
all 661
all 662
imp 326 475
all 664
all 665
all 666
all 667
imp 210 490
all 669
all 670
s 137
+ 672 1
s 327
= 673 674
imp 675 89
all 676
imp 677 89
* 672 5
+ 679 122
= 680 327
* 672 1
+ 682 17
= 683 327
imp 684 214
imp 681 685
imp 678 686
all 687
all 688
all 689
all 690
all 691
all 692
= 179 410
imp 694 89
all 695
imp 696 89
+ 415 17
= 698 137
imp 699 89
all 700
imp 701 89
imp 702 89
imp 697 703
imp 704 89
= 416 137
imp 706 89
all 707
imp 708 89
imp 709 89
imp 414 710
imp 711 89
imp 712 114
imp 705 713
all 714
all 715
all 716
all 717
imp 326 437
all 719
all 720
all 721
all 722
= 7 539
imp 724 89
all 725
imp 726 89
+ 572 5
= 327 728
imp 729 89
all 730
imp 731 89
imp 732 89
imp 727 733
imp 734 89
imp 735 114
imp 580 736
all 737
all 738
all 739
all 740
all 741
= 138 5
imp 743 89
all 744
imp 745 89
* 178 137
s 747
= 7 748
imp 749 89
all 750
imp 751 89
* 1 748
+ 753 5
= 122 754
imp 755 89
all 756
imp 757 89
imp 758 89
imp 752 759
imp 760 89
imp 639 761
imp 622 762
all 763
all 764
imp 765 89
all 766
imp 767 89
imp 746 768
imp 398 769
imp 230 770
all 771
all 772
all 773
all 774
+ 410 1
s 679
= 776 777
imp 778 89
all 779
imp 780 89
* 1 777
+ 782 122
= 17 783
imp 784 89
all 785
imp 786 89
imp 787 89
imp 781 788
imp 789 89
= 179 623
imp 791 89
all 792
imp 793 89
* 178 630
s 795
= 7 796
imp 797 89
all 798
imp 799 89
v n8
* 1 796
+ 802 5
= 801 803
imp 804 89
all 805
imp 806 89
imp 807 89
imp 800 808
imp 809 89
imp 810 326
imp 794 811
all 812
all 813
imp 814 89
imp 790 815
imp 816 89
imp 817 89
all 818
imp 819 89
imp 820 89
all 821
imp 822 89
all 823
all 824
all 825
all 826
* 178 801
s 828
= 7 829
imp 830 89
all 831
imp 832 89
v n9
* 1 829
+ 835 5
= 834 836
imp 837 89
all 838
imp 839 89
imp 840 89
imp 833 841
imp 842 89
imp 843 639
imp 622 844
all 845
all 846
= 179 122
imp 848 89
all 849
imp 850 89
= 327 754
imp 852 89
all 853
imp 854 89
imp 855 89
imp 752 856
imp 857 89
imp 858 639
imp 851 859
imp 847 860
all 861
all 862
all 863
all 864
all 865
all 866
all 867
* 5 630
s 869
+ 870 1
= 871 333
imp 872 89
all 873
imp 874 89
+ 338 869
= 137 876
imp 877 89
all 878
imp 879 89
imp 880 89
imp 875 881
imp 882 89
imp 326 883
imp 794 884
all 885
all 886
imp 790 89
imp 887 888
imp 889 89
imp 890 89
imp 307 891
imp 892 89
imp 893 89
all 894
imp 895 89
imp 896 89
all 897
imp 898 89
s 623
= 179 900
imp 901 89
all 902
imp 903 89
imp 904 884
all 905
all 906
* 122 327
s 908
+ 909 1
s 672
* 911 5
s 912
= 910 913
imp 914 89
all 915
imp 916 89
* 1 913
+ 918 908
= 17 919
imp 920 89
all 921
imp 922 89
imp 923 89
imp 917 924
imp 925 89
imp 926 89
imp 907 927
imp 928 89
imp 929 89
imp 307 930
imp 931 89
imp 932 89
all 933
imp 934 89
imp 935 89
all 936
imp 937 89
imp 899 938
all 939
all 940
all 941
imp 899 89
all 943
imp 944 89
all 945
all 946
* 5 623
s 948
+ 949 1
= 950 333
imp 951 89
all 952
imp 953 89
+ 338 948
= 137 955
imp 956 89
all 957
imp 958 89
imp 959 89
imp 954 960
imp 961 89
imp 326 962
imp 311 963
all 964
all 965
= 776 294
imp 967 89
all 968
imp 969 89
+ 299 122
= 17 971
imp 972 89
all 973
imp 974 89
imp 975 89
imp 970 976
imp 977 89
imp 978 89
imp 966 979
imp 980 89
imp 981 89
imp 307 982
imp 983 89
imp 984 89
all 985
imp 986 89
imp 987 89
all 988
imp 989 89
imp 990 264
all 991
all 992
= 776 913
imp 994 89
all 995
imp 996 89
+ 918 122
= 17 998
imp 999 89
all 1000
imp 1001 89
imp 1002 89
imp 997 1003
imp 1004 89
imp 1005 89
imp 907 1006
imp 1007 89
imp 1008 89
imp 307 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
all 1015
imp 1016 89
= 179 630
imp 1018 89
all 1019
imp 1020 89
* 5 801
s 1022
+ 1023 1
= 1024 333
imp 1025 89
all 1026
imp 1027 89
+ 338 1022
= 137 1029
imp 1030 89
all 1031
imp 1032 89
imp 1033 89
imp 1028 1034
imp 1035 89
imp 326 1036
imp 1021 1037
all 1038
all 1039
* 674 5
s 1041
= 776 1042
imp 1043 89
all 1044
imp 1045 89
* 1 1042
+ 1047 122
= 17 1048
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
imp 1046 1053
imp 1054 89
imp 1055 89
imp 1040 1056
imp 1057 89
imp 1058 89
imp 307 1059
imp 1060 89
imp 1061 89
all 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
* 1 122
= 5 1068
imp 1069 89
imp 1067 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
imp 1017 1075
all 1076
all 1077
all 1078
= 673 1042
imp 1080 89
all 1081
imp 1082 89
+ 1047 137
= 17 1084
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
imp 1083 1089
imp 1090 89
imp 1091 89
imp 1040 1092
imp 1093 89
imp 1094 89
imp 307 1095
imp 1096 89
imp 1097 89
all 1098
imp 1099 89
imp 1100 89
all 1101
imp 1102 89
imp 1067 114
imp 1103 1104
all 1105
all 1106
all 1107
all 1108
* 5 834
s 1110
+ 1111 1
= 1112 333
imp 1113 89
all 1114
imp 1115 89
+ 338 1110
= 137 1117
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
imp 1116 1122
imp 1123 89
imp 326 1124
imp 794 1125
all 1126
all 1127
imp 1128 888
imp 1129 89
imp 1130 89
imp 307 1131
imp 1132 89
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
all 1137
imp 1138 89
+ 801 623
= 179 1140
imp 1141 89
all 1142
imp 1143 89
imp 1144 1125
all 1145
all 1146
* 327 122
s 1148
+ 1149 1
+ 623 137
s 1151
* 1152 5
s 1153
= 1150 1154
imp 1155 89
all 1156
imp 1157 89
* 1 1154
+ 1159 1148
= 17 1160
imp 1161 89
all 1162
imp 1163 89
imp 1164 89
imp 1158 1165
imp 1166 89
imp 1167 89
imp 1147 1168
imp 1169 89
imp 1170 89
imp 307 1171
imp 1172 89
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
all 1177
imp 1178 89
imp 1139 1179
all 1180
all 1181
imp 899 1182
all 1183
all 1184
all 1185
= 179 801
imp 1187 89
all 1188
imp 1189 89
imp 1190 1125
all 1191
all 1192
* 900 5
s 1194
= 673 1195
imp 1196 89
all 1197
imp 1198 89
* 1 1195
+ 1200 137
= 17 1201
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
imp 1199 1206
imp 1207 89
imp 1208 89
imp 1193 1209
imp 1210 89
imp 1211 89
imp 307 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
imp 1021 1125
all 1221
all 1222
imp 1223 1056
imp 1224 89
imp 1225 89
imp 307 1226
imp 1227 89
imp 1228 89
all 1229
imp 1230 89
imp 1231 89
all 1232
imp 1233 89
imp 1234 241
imp 1220 1235
imp 142 1236
all 1237
all 1238
all 1239
all 1240
all 1241
= 179 51
imp 1243 89
all 1244
imp 1245 89
imp 1246 347
all 1247
all 1248
* 291 5
s 1250
= 776 1251
imp 1252 89
all 1253
imp 1254 89
* 1 1251
+ 1256 122
= 17 1257
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
imp 1255 1262
imp 1263 89
imp 1264 89
imp 1249 1265
imp 1266 89
imp 1267 89
imp 307 1268
imp 1269 89
imp 1270 89
all 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
all 1276
imp 899 230
all 1278
all 1279
imp 230 1280
all 1281
= 226 327
imp 1283 89
all 1284
imp 1285 89
imp 1234 118
imp 1220 1287
imp 142 1288
imp 1286 1289
all 1290
all 1291
all 1292
all 1293
all 1294
= 179 291
imp 1296 89
all 1297
imp 1298 89
imp 1299 347
all 1300
all 1301
* 122 122
s 1303
+ 1304 1
s 291
* 1306 5
s 1307
= 1305 1308
imp 1309 89
all 1310
imp 1311 89
* 1 1308
+ 1313 1303
= 17 1314
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
imp 1312 1319
imp 1320 89
imp 1321 89
imp 1302 1322
imp 1323 89
imp 1324 89
imp 307 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
all 1331
imp 1332 89
all 1333
= 7 327
imp 1335 89
all 1336
imp 1337 89
* 51 122
s 1339
= 292 1340
imp 1341 89
all 1342
imp 1343 89
* 1 1340
+ 1345 51
= 137 1346
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
imp 1344 1351
imp 1352 89
= 226 294
imp 1354 89
all 1355
imp 1356 89
+ 299 0
= 17 1358
imp 1359 89
all 1360
imp 1361 89
imp 1362 89
imp 1357 1363
imp 1364 89
+ 674 1
v n10
= 1366 1367
imp 1368 89
all 1369
imp 1370 89
* 674 801
s 1372
= 673 1373
imp 1374 89
all 1375
imp 1376 89
* 1 1373
+ 1378 137
= 834 1379
imp 1380 89
all 1381
imp 1382 89
imp 1383 89
imp 1377 1384
imp 1385 89
* 674 623
s 1387
= 776 1388
imp 1389 89
all 1390
imp 1391 89
* 1 1388
+ 1393 122
= 630 1394
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
imp 1392 1399
imp 1400 89
s 674
* 1402 801
s 1403
= 179 1404
imp 1405 89
all 1406
imp 1407 89
* 1 1404
+ 1409 17
= 834 1410
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
imp 1408 1415
imp 1416 89
* 1402 623
s 1418
= 7 1419
imp 1420 89
all 1421
imp 1422 89
* 1 1419
+ 1424 5
= 630 1425
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
imp 1423 1430
imp 1431 89
v n11
= 179 1433
imp 1434 89
all 1435
imp 1436 89
= 7 1433
imp 1438 89
all 1439
imp 1440 89
imp 1441 89
imp 1437 1442
imp 1443 89
* 291 327
* 1306 137
+ 1445 1446
v n12
* 1448 5
+ 1447 1449
* 1448 1
+ 122 1451
= 1450 1452
imp 1453 89
all 1454
imp 1455 89
imp 1456 89
all 1457
imp 1458 89
* 291 137
+ 327 1460
+ 1461 1449
+ 17 1451
= 1462 1463
imp 1464 89
all 1465
imp 1466 89
imp 1467 89
all 1468
imp 1469 89
imp 1470 89
imp 1459 1471
imp 1472 89
imp 1473 89
imp 1444 1474
imp 1475 89
imp 1432 1476
imp 1417 1477
imp 1401 1478
imp 1386 1479
imp 1371 1480
all 1481
all 1482
all 1483
all 1484
all 1485
* 674 122
s 1487
= 292 1488
imp 1489 89
all 1490
imp 1491 89
* 1 1488
+ 1493 51
= 137 1494
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
imp 1492 1499
imp 1500 89
= 226 1042
imp 1502 89
all 1503
imp 1504 89
+ 1047 0
= 17 1506
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
imp 1505 1511
imp 1512 89
imp 1513 89
imp 1501 1514
imp 1515 89
imp 1516 89
imp 1486 1517
imp 1518 89
imp 1519 89
imp 1365 1520
imp 1521 89
imp 1522 89
imp 1353 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 1537 89
imp 1338 1538
imp 230 1539
all 1540
= 292 5
imp 1542 89
all 1543
imp 1544 89
= 292 17
imp 1546 89
all 1547
imp 1548 89
= 179 1448
imp 1550 89
all 1551
imp 1552 89
= 7 1448
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
imp 1553 1558
imp 1559 89
v n13
* 1561 5
+ 1447 1562
* 1561 1
+ 122 1564
= 1563 1565
imp 1566 89
all 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
+ 1461 1562
+ 17 1564
= 1573 1574
imp 1575 89
all 1576
imp 1577 89
imp 1578 89
all 1579
imp 1580 89
imp 1581 89
imp 1572 1582
imp 1583 89
imp 1584 89
imp 1560 1585
imp 1586 89
imp 1432 1587
imp 1417 1588
imp 1401 1589
imp 1386 1590
imp 1371 1591
all 1592
all 1593
all 1594
all 1595
all 1596
imp 1597 1517
imp 1598 89
imp 1599 89
imp 1365 1600
imp 1601 89
imp 1602 89
imp 1353 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1614 89
all 1615
imp 1616 89
imp 1617 89
imp 490 1618
imp 230 1619
all 1620
* 17 17
= 7 1622
imp 1623 89
all 1624
imp 1625 89
imp 1621 1626
imp 1549 1627
all 1628
hyp
spec 1629 1 1630
spec 1628 122 1631
= 292 291
imp 1633 89
all 1634
imp 1635 89
imp 1545 1545
imp 1636 1637
imp 118 1545
imp 1549 1639
all 1640
spec 135 291 1630
spec 1641 291 1642
spec 1638 1 1643
spec 102 291 1630
mp 1636 1644 1645
+ 1306 1
= 1647 5
imp 1648 89
all 1649
imp 1650 89
= 292 1306
imp 1652 89
all 1653
imp 1654 89
imp 1651 1545
imp 1655 1656
spec 1641 1306 1642
spec 1657 1 1658
spec 112 291 1630
mp 1655 1659 1660
= 291 1
imp 1662 89
imp 1663 1651
imp 1545 1664
spec 220 291 1630
spec 1665 1 1666
imp 264 89
= 1 5
imp 1668 1669
imp 255 1670
all 1671
imp 1672 89
imp 1545 1673
mp 1545 1630 1630
intro 1675
intro 1676
mp 1674 1630 1677
intro 1678
dne 1679
mp 1545 1667 1680
= 51 291
= 51 1
imp 1683 89
imp 1545 1684
spec 199 51 1630
spec 1685 291 1686
+ 291 0
= 1688 291
spec 1634 0 1630
= 1688 1
+ 51 51
= 1 291
= 1 1692
= 1692 1
+ 51 0
s 1696
= 1697 203
add0 51
law 1699
refl 1697
law 1701
subst 1698 1696 51 1700 1702
addS 51 0
law 1704
subst 1695 1697 291 1703 1705
refl 1692
law 1707
subst 1694 1692 291 1706 1708
refl 291
law 1710
subst 1693 291 1692 1709 1711
+ 1692 0
add0 1692
law 1714
+ 1 0
= 1688 1716
refl 1688
law 1718
subst 1717 291 1692 1709 1719
subst 1691 1713 1692 1715 1720
subst 1691 1692 291 1712 1721
mp 1689 1690 1722
intro 1723
mp 1636 1687 1724
* 291 1
= 1726 51
imp 1727 89
all 1728
imp 1729 89
spec 265 291 1630
+ 122 51
= 1726 1732
imp 1733 89
all 1734
imp 1735 89
= 1726 122
imp 1737 89
all 1738
imp 1739 89
= 1726 137
imp 1741 89
all 1742
imp 1743 89
+ 137 5
= 1726 1745
imp 1746 89
all 1747
imp 1748 89
= 1726 5
imp 1750 89
all 1751
imp 1752 89
imp 1749 1753
imp 1744 1754
= 1726 17
imp 1756 89
all 1757
imp 1758 89
= 1726 18
imp 1760 89
all 1761
imp 1762 89
imp 1763 1753
imp 1759 1764
all 1765
spec 289 291 1630
spec 1766 17 1767
spec 1755 51 1768
subst 1693 291 1 1630 1711
subst 608 1 291 1770 1630
mp 1740 1769 1771
+ 17 51
= 1 1732
refl 1773
law 1775
subst 1774 1773 122 1630 1776
s 1367
s 1778
= 179 1779
imp 1780 89
all 1781
imp 1782 89
* 5 291
s 1784
+ 1785 1
= 1786 333
imp 1787 89
all 1788
imp 1789 89
+ 338 1784
= 137 1791
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
imp 1790 1796
imp 1797 89
imp 326 1798
imp 1783 1799
all 1800
all 1801
+ 900 1
s 801
s 1804
s 1805
* 1806 5
s 1807
= 1803 1808
imp 1809 89
all 1810
imp 1811 89
* 1 1808
+ 1813 623
= 17 1814
imp 1815 89
all 1816
imp 1817 89
imp 1818 89
imp 1812 1819
imp 1820 89
imp 1821 89
imp 1802 1822
imp 1823 89
imp 1824 89
imp 307 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
imp 1246 1799
all 1834
all 1835
= 1647 1251
imp 1837 89
all 1838
imp 1839 89
+ 1256 291
= 17 1841
imp 1842 89
all 1843
imp 1844 89
imp 1845 89
imp 1840 1846
imp 1847 89
imp 1848 89
imp 1836 1849
imp 1850 89
imp 1851 89
imp 307 1852
imp 1853 89
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
s 900
= 226 1861
imp 1862 89
all 1863
imp 1864 89
s 630
s 1866
= 226 1867
imp 1868 89
all 1869
imp 1870 89
s 1433
s 1872
= 179 1873
imp 1874 89
all 1875
imp 1876 89
imp 1877 1799
all 1878
all 1879
s 834
s 1881
s 1882
* 1883 5
s 1884
= 776 1885
imp 1886 89
all 1887
imp 1888 89
* 1 1885
+ 1890 122
= 17 1891
imp 1892 89
all 1893
imp 1894 89
imp 1895 89
imp 1889 1896
imp 1897 89
imp 1898 89
imp 1880 1899
imp 1900 89
imp 1901 89
imp 307 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
imp 1907 89
all 1908
imp 1909 89
imp 1910 1753
imp 1860 1911
imp 1871 1912
= 226 1805
imp 1914 89
all 1915
imp 1916 89
= 673 1251
imp 1918 89
all 1919
imp 1920 89
+ 1256 137
= 17 1922
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
imp 1921 1927
imp 1928 89
imp 1929 89
imp 1836 1930
imp 1931 89
imp 1932 89
imp 307 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
s 1448
s 1942
= 179 1943
imp 1944 89
all 1945
imp 1946 89
imp 1947 1799
all 1948
all 1949
s 1779
* 1951 5
s 1952
= 776 1953
imp 1954 89
all 1955
imp 1956 89
* 1 1953
+ 1958 122
= 17 1959
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
imp 1957 1964
imp 1965 89
imp 1966 89
imp 1950 1967
imp 1968 89
imp 1969 89
imp 307 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
imp 1975 89
all 1976
imp 1977 89
imp 1978 241
imp 1941 1979
imp 1917 1980
all 1981
imp 1021 1799
all 1983
all 1984
imp 1985 1056
imp 1986 89
imp 1987 89
imp 307 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1996 241
imp 1941 1997
imp 604 1998
all 1999
all 2000
imp 1190 1799
all 2002
all 2003
imp 2004 1209
imp 2005 89
imp 2006 89
imp 307 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
imp 2015 1997
imp 142 2016
all 2017
all 2018
all 2019
spec 1241 291 1630
spec 2020 51 2021
spec 2001 1402 2022
spec 1982 291 2023
spec 1913 122 2024
= 2 900
imp 2026 89
all 2027
imp 2028 89
imp 107 367
spec 185 0 1630
spec 2030 674 2031
spec 107 674 1630
mp 2029 2032 2033
mp 1865 2025 2034
spec 1276 291 1630
mp 1860 2035 2036
mp 1833 2037 1630
subst 1753 122 1773 1777 2038
mp 1736 1772 2039
mp 1730 1731 2040
subst 1693 291 51 2041 1711
mp 1682 1725 2042
intro 2043
mp 1663 1681 2044
mp 1651 1661 2045
mp 1545 1646 2046
mp 1545 1632 2047
v n14
* 291 2049
= 1366 2050
imp 2051 89
all 2052
imp 2053 89
= 179 1367
imp 2055 89
all 2056
imp 2057 89
= 7 1367
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
imp 2058 2063
imp 2064 89
* 1433 5
+ 1447 2066
* 1433 1
+ 122 2068
= 2067 2069
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
all 2074
imp 2075 89
+ 1461 2066
+ 17 2068
= 2077 2078
imp 2079 89
all 2080
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
imp 2076 2086
imp 2087 89
imp 2088 89
imp 2065 2089
imp 2090 89
imp 1432 2091
imp 1417 2092
imp 1401 2093
imp 1386 2094
imp 2054 2095
all 2096
all 2097
all 2098
all 2099
all 2100
* 291 834
s 2102
* 2103 122
s 2104
= 292 2105
imp 2106 89
all 2107
imp 2108 89
* 1 2105
+ 2110 51
= 137 2111
imp 2112 89
all 2113
imp 2114 89
imp 2115 89
imp 2109 2116
imp 2117 89
* 2103 5
s 2119
= 226 2120
imp 2121 89
all 2122
imp 2123 89
* 1 2120
+ 2125 0
= 17 2126
imp 2127 89
all 2128
imp 2129 89
imp 2130 89
imp 2124 2131
imp 2132 89
imp 2133 89
imp 2118 2134
imp 2135 89
imp 2136 89
imp 2101 2137
imp 2138 89
imp 2139 89
imp 1365 2140
imp 2141 89
imp 2142 89
imp 1353 2143
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
= 1366 1561
imp 2159 89
all 2160
imp 2161 89
imp 2162 2095
all 2163
all 2164
all 2165
all 2166
all 2167
* 1804 122
s 2169
= 292 2170
imp 2171 89
all 2172
imp 2173 89
* 1 2170
+ 2175 51
= 137 2176
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
imp 2174 2181
imp 2182 89
* 1804 5
s 2184
= 226 2185
imp 2186 89
all 2187
imp 2188 89
* 1 2185
+ 2190 0
= 17 2191
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
imp 2189 2196
imp 2197 89
imp 2198 89
imp 2183 2199
imp 2200 89
imp 2201 89
imp 2168 2202
imp 2203 89
imp 2204 89
imp 1365 2205
imp 2206 89
imp 2207 89
imp 1353 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
= 179 1778
imp 2223 89
all 2224
imp 2225 89
imp 2226 1799
all 2227
all 2228
* 291 630
s 2230
+ 2231 1
* 1805 5
s 2233
= 2232 2234
imp 2235 89
all 2236
imp 2237 89
* 1 2234
+ 2239 2230
= 17 2240
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
imp 2238 2245
imp 2246 89
imp 2247 89
imp 2229 2248
imp 2249 89
imp 2250 89
imp 307 2251
imp 2252 89
imp 2253 89
all 2254
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
= 179 1872
imp 2260 89
all 2261
imp 2262 89
imp 2263 1799
all 2264
all 2265
* 291 801
s 2267
+ 2268 1
* 1882 5
s 2270
= 2269 2271
imp 2272 89
all 2273
imp 2274 89
* 1 2271
+ 2276 2267
= 17 2277
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
imp 2275 2282
imp 2283 89
imp 2284 89
imp 2266 2285
imp 2286 89
imp 2287 89
imp 307 2288
imp 2289 89
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
v n15
* 291 2297
= 1366 2298
imp 2299 89
all 2300
imp 2301 89
imp 2302 1480
all 2303
all 2304
all 2305
all 2306
all 2307
* 291 1367
s 2309
* 2310 122
s 2311
= 292 2312
imp 2313 89
all 2314
imp 2315 89
* 1 2312
+ 2317 51
= 137 2318
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
imp 2316 2323
imp 2324 89
* 2310 5
s 2326
= 226 2327
imp 2328 89
all 2329
imp 2330 89
* 1 2327
+ 2332 0
= 17 2333
imp 2334 89
all 2335
imp 2336 89
imp 2337 89
imp 2331 2338
imp 2339 89
imp 2340 89
imp 2325 2341
imp 2342 89
imp 2343 89
imp 2308 2344
imp 2345 89
imp 2346 89
imp 1365 2347
imp 2348 89
imp 2349 89
imp 1353 2350
imp 2351 89
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
imp 2365 1621
imp 1537 2366
imp 1910 2367
imp 2296 2368
imp 1549 2369
= 292 122
imp 2371 89
all 2372
imp 2373 89
= 179 1942
imp 2375 89
all 2376
imp 2377 89
imp 2378 1799
all 2379
all 2380
* 1779 5
s 2382
= 673 2383
imp 2384 89
all 2385
imp 2386 89
* 1 2383
+ 2388 137
= 17 2389
imp 2390 89
all 2391
imp 2392 89
imp 2393 89
imp 2387 2394
imp 2395 89
imp 2396 89
imp 2381 2397
imp 2398 89
imp 2399 89
imp 307 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
= 1366 1433
imp 2409 89
all 2410
imp 2411 89
imp 2412 1591
all 2413
all 2414
all 2415
all 2416
all 2417
* 900 122
s 2419
= 292 2420
imp 2421 89
all 2422
imp 2423 89
* 1 2420
+ 2425 51
= 137 2426
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
imp 2424 2431
imp 2432 89
= 226 1195
imp 2434 89
all 2435
imp 2436 89
+ 1200 0
= 17 2438
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
imp 2437 2443
imp 2444 89
imp 2445 89
imp 2433 2446
imp 2447 89
imp 2448 89
imp 2418 2449
imp 2450 89
imp 2451 89
imp 1365 2452
imp 2453 89
imp 2454 89
imp 1353 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
= 179 1561
imp 2471 89
all 2472
imp 2473 89
= 7 1561
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
imp 2474 2479
imp 2480 89
* 2049 5
+ 1447 2482
* 2049 1
+ 122 2484
= 2483 2485
imp 2486 89
all 2487
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
+ 1461 2482
+ 17 2484
= 2493 2494
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
imp 2492 2502
imp 2503 89
imp 2504 89
imp 2481 2505
imp 2506 89
imp 1432 2507
imp 1417 2508
imp 1401 2509
imp 1386 2510
imp 1371 2511
all 2512
all 2513
all 2514
all 2515
all 2516
imp 2517 1517
imp 2518 89
imp 2519 89
imp 1365 2520
imp 2521 89
imp 2522 89
imp 1353 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
all 2529
imp 2530 89
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
all 2535
imp 2536 89
imp 2537 89
imp 490 2538
imp 230 2539
all 2540
imp 2470 2541
imp 1617 2542
imp 1978 2543
imp 2408 2544
imp 2374 2545
all 2546
= 292 137
imp 2548 89
all 2549
imp 2550 89
imp 1985 1092
imp 2552 89
imp 2553 89
imp 307 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
= 179 1866
imp 2563 89
all 2564
imp 2565 89
imp 2566 1799
all 2567
all 2568
* 1402 5
s 2570
= 776 2571
imp 2572 89
all 2573
imp 2574 89
* 1 2571
+ 2576 122
= 17 2577
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
imp 2575 2582
imp 2583 89
imp 2584 89
imp 2569 2585
imp 2586 89
imp 2587 89
imp 307 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2412 2511
all 2597
all 2598
all 2599
all 2600
all 2601
imp 2602 2449
imp 2603 89
imp 2604 89
imp 1365 2605
imp 2606 89
imp 2607 89
imp 1353 2608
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
= 179 2049
imp 2624 89
all 2625
imp 2626 89
= 7 2049
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
imp 2627 2632
imp 2633 89
* 2297 5
+ 1447 2635
* 2297 1
+ 122 2637
= 2636 2638
imp 2639 89
all 2640
imp 2641 89
imp 2642 89
all 2643
imp 2644 89
+ 1461 2635
+ 17 2637
= 2646 2647
imp 2648 89
all 2649
imp 2650 89
imp 2651 89
all 2652
imp 2653 89
imp 2654 89
imp 2645 2655
imp 2656 89
imp 2657 89
imp 2634 2658
imp 2659 89
imp 1432 2660
imp 1417 2661
imp 1401 2662
imp 1386 2663
imp 1371 2664
all 2665
all 2666
all 2667
all 2668
all 2669
imp 2670 1517
imp 2671 89
imp 2672 89
imp 1365 2673
imp 2674 89
imp 2675 89
imp 1353 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
imp 2690 89
imp 490 2691
imp 230 2692
all 2693
imp 2623 2694
imp 2537 2695
imp 2596 2696
imp 2562 2697
imp 2551 2698
all 2699
all 2700
all 2701
spec 2702 1 1630
spec 2701 674 2703
spec 2547 1460 2704
spec 2370 122 2705
mp 1545 2706 2047
= 776 2271
imp 2708 89
all 2709
imp 2710 89
+ 2276 122
= 17 2712
imp 2713 89
all 2714
imp 2715 89
imp 2716 89
imp 2711 2717
imp 2718 89
imp 2719 89
imp 2266 2720
imp 2721 89
imp 2722 89
imp 307 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
* 137 291
* 327 291
= 2733 1
+ 137 137
= 1 1445
= 1445 1
* 1692 137
* 1692 327
= 2739 1
* 51 137
+ 2741 2741
* 51 327
+ 2743 2743
= 2744 1
+ 137 2741
+ 327 2743
+ 327 1
= 2747 2748
spec 56 137 1630
refl 2746
law 2751
subst 2749 2741 137 2750 2752
+ 1 2743
= 2744 2754
refl 2742
law 2756
subst 2755 2741 137 2750 2757
subst 2745 2746 2735 2753 2758
* 1692 1
+ 55 55
= 2760 2761
+ 51 5
* 2763 1
+ 55 59
= 2764 2765
all 2766
spec 80 51 1630
spec 2767 51 2768
spec 2762 137 2769
subst 2740 2742 2735 2759 2770
* 1 327
= 1445 2772
refl 1460
law 2774
subst 2773 291 1692 1709 2775
subst 2737 2738 2735 2771 2776
subst 2736 1460 2735 2777 2775
* 137 1692
* 327 1692
= 2780 1
* 137 51
+ 2782 2782
* 327 51
+ 2784 2784
= 2785 1
+ 137 2782
+ 327 2784
= 2788 2748
spec 53 137 1630
refl 2787
law 2791
subst 2789 2782 137 2790 2792
+ 1 2784
= 2785 2794
refl 2783
law 2796
subst 2795 2782 137 2790 2797
subst 2786 2787 2735 2793 2798
* 327 226
* 327 1
+ 2784 2801
= 2800 2802
* 623 8
* 623 5
* 623 1
+ 2805 2806
= 2804 2807
all 2808
spec 74 137 1630
spec 2809 51 2810
spec 2803 51 2811
subst 2781 2783 2735 2799 2812
= 2733 2801
refl 2732
law 2815
subst 2814 291 1692 1709 2816
subst 2734 2779 2735 2813 2817
subst 2734 2735 1460 2778 2818
imp 2058 1799
all 2820
all 2821
+ 1866 1
= 2823 2185
imp 2824 89
all 2825
imp 2826 89
+ 2190 630
= 17 2828
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
imp 2827 2833
imp 2834 89
imp 2835 89
imp 2822 2836
imp 2837 89
imp 2838 89
imp 307 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 1437 1799
all 2848
all 2849
* 1881 5
s 2851
= 776 2852
imp 2853 89
all 2854
imp 2855 89
* 1 2852
+ 2857 122
= 17 2858
imp 2859 89
all 2860
imp 2861 89
imp 2862 89
imp 2856 2863
imp 2864 89
imp 2865 89
imp 2850 2866
imp 2867 89
imp 2868 89
imp 307 2869
imp 2870 89
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
all 2875
imp 2876 89
* 122 291
s 2878
+ 2879 1
= 2880 2271
imp 2881 89
all 2882
imp 2883 89
+ 2276 2878
= 17 2885
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
imp 2884 2890
imp 2891 89
imp 2892 89
imp 2266 2893
imp 2894 89
imp 2895 89
imp 307 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
imp 2877 2904
imp 794 1799
all 2906
all 2907
imp 2908 888
imp 2909 89
imp 2910 89
imp 307 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
imp 904 1799
all 2920
all 2921
= 2880 913
imp 2923 89
all 2924
imp 2925 89
+ 918 2878
= 17 2927
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
imp 2926 2932
imp 2933 89
imp 2934 89
imp 2922 2935
imp 2936 89
imp 2937 89
imp 307 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2919 2946
all 2947
spec 941 291 1630
spec 2948 327 2949
spec 2905 137 2950
mp 2847 2951 1630
subst 2731 2732 1460 2819 2952
mp 2259 2707 2953
mp 1833 2954 1630
s 1306
* 2956 137
* 2956 630
s 2958
+ 2959 1
= 2960 1808
imp 2961 89
all 2962
imp 2963 89
+ 1813 2958
= 17 2965
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
imp 2964 2970
imp 2971 89
imp 2972 89
imp 1802 2973
imp 2974 89
imp 2975 89
imp 307 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
* 2956 801
s 2985
+ 2986 1
= 2987 1885
imp 2988 89
all 2989
imp 2990 89
+ 1890 2985
= 17 2992
imp 2993 89
all 2994
imp 2995 89
imp 2996 89
imp 2991 2997
imp 2998 89
imp 2999 89
imp 1880 3000
imp 3001 89
imp 3002 89
imp 307 3003
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
* 2956 327
= 3012 1
imp 1910 3013
imp 3011 3014
= 673 1953
imp 3016 89
all 3017
imp 3018 89
+ 1958 137
= 17 3020
imp 3021 89
all 3022
imp 3023 89
imp 3024 89
imp 3019 3025
imp 3026 89
imp 3027 89
imp 1950 3028
imp 3029 89
imp 3030 89
imp 307 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 1978 114
imp 3039 3040
all 3041
imp 1996 114
imp 2562 3043
all 3044
all 3045
spec 1108 291 1630
spec 3046 1402 3047
spec 3042 2957 3048
spec 3015 122 3049
* 1460 291
* 1445 291
= 3052 1
+ 137 2735
+ 137 3054
= 1 3012
+ 51 1692
+ 51 3057
* 3058 137
* 3058 327
= 3060 1
* 3057 137
+ 2741 3062
* 3057 327
+ 2743 3064
= 3065 1
+ 137 3062
+ 327 3064
= 3068 2748
= 3064 1
+ 2741 2738
+ 2743 2739
= 3072 1
+ 137 2738
+ 327 2739
= 3075 2748
refl 3074
law 3077
subst 3076 2738 2735 2771 3078
+ 1 2739
= 3072 3080
refl 3071
law 3082
subst 3081 2741 137 2750 3083
subst 3073 3074 3054 3079 3084
* 3057 1
+ 55 2760
= 3086 3087
spec 2767 1692 2768
spec 3088 137 3089
subst 3070 3071 3054 3085 3090
refl 3067
law 3092
subst 3069 3062 3054 3091 3093
+ 1 3064
= 3065 3095
refl 3063
law 3097
subst 3096 2741 137 2750 3098
subst 3066 3067 3055 3094 3099
* 3058 1
+ 55 3086
= 3101 3102
spec 2767 3057 2768
spec 3103 137 3104
subst 3061 3063 3055 3100 3105
= 3012 2772
= 2956 1
+ 3057 51
= 3109 1
+ 1692 51
+ 51 3111
= 3112 226
+ 1692 1
+ 51 226
= 3114 3115
+ 2763 1
+ 51 8
= 3117 3118
all 3119
spec 23 51 1630
spec 3120 51 3121
spec 3116 51 3122
refl 3112
law 3124
subst 3113 3111 3057 3123 3125
+ 3057 1
+ 51 3114
= 3127 3128
spec 3120 1692 3121
spec 3129 51 3130
subst 3110 3112 3058 3126 3131
s 3057
= 1 3109
+ 3057 0
s 3135
= 3136 203
add0 3057
law 3138
refl 3136
law 3140
subst 3137 3135 3057 3139 3141
addS 3057 0
law 3143
subst 3110 3136 3133 3142 3144
refl 3109
law 3146
subst 3134 3109 3133 3145 3147
= 2956 203
= 1306 1
s 1692
= 1 3111
= 3111 1
s 1713
= 3154 203
refl 3154
law 3156
subst 3155 1713 1692 1715 3157
addS 1692 0
law 3159
subst 3153 3154 3151 3158 3160
refl 3111
law 3162
subst 3152 3111 3151 3161 3163
= 1306 203
refl 1306
law 3166
subst 3165 291 1692 1709 3167
subst 3150 3151 3111 3164 3168
subst 3150 3111 3057 3123 3169
refl 2956
law 3171
subst 3149 1306 3057 3170 3172
subst 3108 3133 3109 3148 3173
subst 3108 3109 3058 3132 3174
refl 2957
law 3176
subst 3107 2956 3058 3175 3177
subst 3013 3059 3055 3106 3178
subst 3056 2957 3055 3179 3177
* 2735 1692
+ 327 327
* 3182 1692
= 3183 1
+ 2735 2735
+ 3182 1
+ 327 2748
= 3186 3187
+ 623 5
+ 3189 1
+ 623 8
= 3190 3191
all 3192
spec 23 137 1630
spec 3193 137 3194
spec 3188 2735 3195
+ 2779 2779
+ 2780 2780
= 3198 1
+ 2735 2779
+ 3182 2780
= 3201 3186
refl 3200
law 3203
subst 3202 2779 2735 2813 3204
+ 1 2780
= 3198 3206
refl 3197
law 3208
subst 3207 2779 2735 2813 3209
subst 3199 3200 3185 3205 3210
* 3182 1
+ 2801 2801
= 3212 3213
* 3189 1
+ 2806 59
= 3215 3216
all 3217
spec 80 137 1630
spec 3218 137 3219
spec 3214 1692 3220
subst 3184 3197 3185 3211 3221
subst 3184 3185 3055 3196 3222
* 2735 291
* 3182 291
= 3225 3212
refl 3224
law 3227
subst 3226 291 1692 1709 3228
* 1 291
= 3052 3230
refl 3051
law 3232
subst 3231 1460 2735 2777 3233
subst 3053 3224 3181 3229 3234
subst 3053 3181 3055 3223 3235
subst 3053 3055 2957 3180 3236
= 2880 1885
imp 3238 89
all 3239
imp 3240 89
+ 1890 2878
= 17 3242
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
imp 3241 3247
imp 3248 89
imp 3249 89
imp 1880 3250
imp 3251 89
imp 3252 89
imp 307 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
imp 2731 3261
spec 2948 674 2949
spec 3262 1460 3263
mp 2259 3264 2953
subst 1910 3051 2957 3237 3265
mp 2984 3050 3266
mp 1833 3267 1630
* 2956 2049
= 1366 3269
imp 3270 89
all 3271
imp 3272 89
imp 3273 2095
all 3274
all 3275
all 3276
all 3277
all 3278
* 2956 834
s 3280
* 3281 122
s 3282
= 292 3283
imp 3284 89
all 3285
imp 3286 89
* 1 3283
+ 3288 51
= 137 3289
imp 3290 89
all 3291
imp 3292 89
imp 3293 89
imp 3287 3294
imp 3295 89
* 3281 5
s 3297
= 226 3298
imp 3299 89
all 3300
imp 3301 89
* 1 3298
+ 3303 0
= 17 3304
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
imp 3302 3309
imp 3310 89
imp 3311 89
imp 3296 3312
imp 3313 89
imp 3314 89
imp 3279 3315
imp 3316 89
imp 3317 89
imp 1365 3318
imp 3319 89
imp 3320 89
imp 1353 3321
imp 3322 89
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
all 3333
imp 3334 89
imp 2158 89
imp 3335 3336
= 327 0
= 17 2956
imp 3338 3339
= 226 623
imp 3341 89
all 3342
imp 3343 89
= 776 623
imp 3345 89
all 3346
imp 3347 89
+ 2806 122
= 3349 2956
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
imp 3348 3354
imp 3355 89
imp 3344 3356
imp 3357 89
imp 3340 3358
imp 3359 89
= 801 0
+ 451 630
= 1 3362
imp 3361 3363
= 226 834
imp 3365 89
all 3366
imp 3367 89
= 7 834
imp 3369 89
all 3370
imp 3371 89
* 834 1
+ 3373 5
+ 1622 801
= 3374 3375
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
imp 3372 3380
imp 3381 89
imp 3368 3382
imp 3383 89
imp 3364 3384
imp 3385 89
s 410
* 3387 137
s 3388
= 7 3389
imp 3390 89
all 3391
imp 3392 89
* 1 3389
+ 3394 5
= 327 3395
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
imp 3393 3400
imp 3401 89
imp 3402 89
imp 3386 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
imp 326 3408
imp 1437 3409
all 3410
all 3411
= 226 2852
imp 3413 89
all 3414
imp 3415 89
+ 2857 0
= 17 3417
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
imp 3416 3422
imp 3423 89
imp 3424 89
imp 3412 3425
imp 3426 89
imp 3427 89
imp 978 3428
imp 3429 89
imp 3430 89
imp 3360 3431
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
+ 291 5
= 3443 17
imp 2374 3444
= 123 291
imp 3446 89
all 3447
imp 3448 89
= 5 0
imp 3449 3450
imp 3451 89
imp 3445 3452
imp 3453 89
imp 1674 89
= 1 17
imp 1668 3456
imp 527 3457
all 3458
imp 3459 89
imp 1549 3460
imp 3461 89
= 1647 17
imp 3463 89
all 3464
imp 3465 89
= 70 137
imp 3467 89
all 3468
imp 3469 89
+ 291 17
= 3471 122
imp 2551 3472
= 138 291
imp 3474 89
all 3475
imp 3476 89
= 17 0
imp 3477 3478
imp 3479 89
imp 3473 3480
imp 3481 89
= 623 0
imp 3483 3339
= 226 630
imp 3485 89
all 3486
imp 3487 89
= 776 630
imp 3489 89
all 3490
imp 3491 89
* 630 1
+ 3493 122
= 3494 2956
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
imp 3492 3499
imp 3500 89
imp 3488 3501
imp 3502 89
imp 3484 3503
imp 3504 89
= 834 0
+ 451 801
= 1 3507
imp 3506 3508
= 226 1367
imp 3510 89
all 3511
imp 3512 89
* 1367 1
+ 3514 5
+ 1622 834
= 3515 3516
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
imp 2062 3521
imp 3522 89
imp 3513 3523
imp 3524 89
imp 3509 3525
imp 3526 89
imp 3527 3403
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
imp 326 3532
imp 1553 3533
all 3534
all 3535
* 1778 5
s 3537
= 226 3538
imp 3539 89
all 3540
imp 3541 89
* 1 3538
+ 3543 0
= 17 3544
imp 3545 89
all 3546
imp 3547 89
imp 3548 89
imp 3542 3549
imp 3550 89
imp 3551 89
imp 3536 3552
imp 3553 89
imp 3554 89
imp 978 3555
imp 3556 89
imp 3557 89
imp 3505 3558
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
* 2956 1367
= 1366 3570
imp 3571 89
all 3572
imp 3573 89
imp 3574 1480
all 3575
all 3576
all 3577
all 3578
all 3579
s 3012
* 3581 122
s 3582
= 292 3583
imp 3584 89
all 3585
imp 3586 89
* 1 3583
+ 3588 51
= 137 3589
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
imp 3587 3594
imp 3595 89
* 3581 5
s 3597
= 226 3598
imp 3599 89
all 3600
imp 3601 89
* 1 3598
+ 3603 0
= 17 3604
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
imp 3602 3609
imp 3610 89
imp 3611 89
imp 3596 3612
imp 3613 89
imp 3614 89
imp 3580 3615
imp 3616 89
imp 3617 89
imp 1365 3618
imp 3619 89
imp 3620 89
imp 1353 3621
imp 3622 89
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
= 1366 2309
imp 3636 89
all 3637
imp 3638 89
imp 3639 1480
all 3640
all 3641
all 3642
all 3643
all 3644
s 1445
* 3646 122
s 3647
= 292 3648
imp 3649 89
all 3650
imp 3651 89
* 1 3648
+ 3653 51
= 137 3654
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
imp 3652 3659
imp 3660 89
* 3646 5
s 3662
= 226 3663
imp 3664 89
all 3665
imp 3666 89
* 1 3663
+ 3668 0
= 17 3669
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
imp 3667 3674
imp 3675 89
imp 3676 89
imp 3661 3677
imp 3678 89
imp 3679 89
imp 3645 3680
imp 3681 89
imp 3682 89
imp 1365 3683
imp 3684 89
imp 3685 89
imp 1353 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
imp 3701 89
imp 3635 3702
imp 3703 89
imp 3569 3704
imp 2877 3705
imp 3482 3706
imp 2551 3707
imp 3470 3708
imp 3466 3709
imp 3462 3710
= 1 122
imp 1668 3712
imp 608 3713
all 3714
imp 3715 89
imp 2374 3716
imp 3717 89
= 1647 122
imp 3719 89
all 3720
imp 3721 89
= 273 327
imp 3723 89
all 3724
imp 3725 89
= 292 327
imp 3727 89
all 3728
imp 3729 89
+ 291 122
= 3731 137
imp 3730 3732
= 2748 291
imp 3734 89
all 3735
imp 3736 89
= 122 0
imp 3737 3738
imp 3739 89
imp 3733 3740
imp 3741 89
= 630 0
imp 3743 3339
= 226 801
imp 3745 89
all 3746
imp 3747 89
= 776 801
imp 3749 89
all 3750
imp 3751 89
* 801 1
+ 3753 122
= 3754 2956
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
imp 3752 3759
imp 3760 89
imp 3748 3761
imp 3762 89
imp 3744 3763
imp 3764 89
= 1367 0
+ 451 834
= 1 3767
imp 3766 3768
= 226 1433
imp 3770 89
all 3771
imp 3772 89
+ 2068 5
+ 1622 1367
= 3774 3775
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
imp 1441 3780
imp 3781 89
imp 3773 3782
imp 3783 89
imp 3769 3784
imp 3785 89
imp 3786 3403
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 326 3791
imp 1021 3792
all 3793
all 3794
imp 3795 1514
imp 3796 89
imp 3797 89
imp 978 3798
imp 3799 89
imp 3800 89
imp 3765 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
imp 3574 1591
all 3813
all 3814
all 3815
all 3816
all 3817
imp 3818 3615
imp 3819 89
imp 3820 89
imp 1365 3821
imp 3822 89
imp 3823 89
imp 1353 3824
imp 3825 89
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
all 3830
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
imp 3639 1591
all 3839
all 3840
all 3841
all 3842
all 3843
imp 3844 3680
imp 3845 89
imp 3846 89
imp 1365 3847
imp 3848 89
imp 3849 89
imp 1353 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
imp 3865 89
imp 3838 3866
imp 3867 89
imp 3812 3868
imp 2919 3869
imp 3742 3870
imp 3730 3871
imp 3726 3872
imp 3722 3873
imp 3718 3874
all 3875
= 1 137
imp 1668 3877
imp 479 3878
all 3879
imp 3880 89
imp 2551 3881
imp 3882 89
= 1647 137
imp 3884 89
all 3885
imp 3886 89
* 137 1
= 3888 623
imp 3889 89
all 3890
imp 3891 89
= 292 623
imp 3893 89
all 3894
imp 3895 89
= 3471 327
imp 3896 3897
+ 623 1
= 3899 291
imp 3900 89
all 3901
imp 3902 89
imp 3903 3478
imp 3904 89
imp 3898 3905
imp 3906 89
imp 3361 3339
= 776 834
imp 3909 89
all 3910
imp 3911 89
+ 3373 122
= 3913 2956
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
imp 3912 3918
imp 3919 89
imp 3368 3920
imp 3921 89
imp 3908 3922
imp 3923 89
= 1433 0
imp 3925 3508
= 226 1448
imp 3927 89
all 3928
imp 3929 89
+ 1451 5
= 3931 3516
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
imp 1557 3936
imp 3937 89
imp 3930 3938
imp 3939 89
imp 3926 3940
imp 3941 89
imp 3942 3403
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
imp 326 3947
imp 1021 3948
all 3949
all 3950
imp 3951 1514
imp 3952 89
imp 3953 89
imp 978 3954
imp 3955 89
imp 3956 89
imp 3924 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 3574 2511
all 3969
all 3970
all 3971
all 3972
all 3973
imp 3974 3615
imp 3975 89
imp 3976 89
imp 1365 3977
imp 3978 89
imp 3979 89
imp 1353 3980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
imp 3991 89
all 3992
imp 3993 89
imp 3639 2511
all 3995
all 3996
all 3997
all 3998
all 3999
imp 4000 3680
imp 4001 89
imp 4002 89
imp 1365 4003
imp 4004 89
imp 4005 89
imp 1353 4006
imp 4007 89
imp 4008 89
all 4009
imp 4010 89
imp 4011 89
all 4012
imp 4013 89
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
imp 4021 89
imp 3994 4022
imp 4023 89
imp 3968 4024
imp 2919 4025
imp 3907 4026
imp 3896 4027
imp 3892 4028
imp 3887 4029
imp 3883 4030
all 4031
all 4032
= 59 623
imp 4034 89
all 4035
imp 4036 89
= 1 327
imp 1668 4038
imp 4037 4039
all 4040
imp 4041 89
imp 3730 4042
imp 4043 89
= 1647 327
imp 4045 89
all 4046
imp 4047 89
= 2801 137
imp 4049 89
all 4050
imp 4051 89
imp 1021 3533
all 4053
all 4054
imp 4055 1514
imp 4056 89
imp 4057 89
imp 978 4058
imp 4059 89
imp 4060 89
imp 3505 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
imp 3574 2664
all 4073
all 4074
all 4075
all 4076
all 4077
imp 4078 3615
imp 4079 89
imp 4080 89
imp 1365 4081
imp 4082 89
imp 4083 89
imp 1353 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
imp 4092 89
all 4093
imp 4094 89
imp 4095 89
all 4096
imp 4097 89
imp 3639 2664
all 4099
all 4100
all 4101
all 4102
all 4103
imp 4104 3680
imp 4105 89
imp 4106 89
imp 1365 4107
imp 4108 89
imp 4109 89
imp 1353 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
imp 4125 89
imp 4098 4126
imp 4127 89
imp 4072 4128
imp 2919 4129
imp 3482 4130
imp 2551 4131
imp 4052 4132
imp 4048 4133
imp 4044 4134
all 4135
all 4136
all 4137
all 4138
spec 4139 1 1630
spec 4138 17 4140
spec 4033 5 4141
spec 3876 327 4142
spec 3711 137 4143
mp 3455 4144 1630
mp 1651 4145 2045
mp 527 4146 1630
spec 1657 17 1658
+ 291 51
= 4149 1306
spec 1653 51 1630
= 4149 1
= 1 1306
subst 4153 1306 3057 3170 3167
+ 1 51
= 4149 4155
refl 4149
law 4157
subst 4156 291 1692 1709 4158
subst 4152 3111 3057 3123 4159
subst 4152 3057 1306 4154 4160
mp 4150 4151 4161
intro 4162
mp 1655 4148 4163
+ 2956 1
= 4165 410
imp 4166 89
all 4167
imp 4168 89
= 4165 6
imp 4170 89
all 4171
imp 4172 89
imp 4173 1651
spec 390 1306 1630
spec 4174 17 4175
= 4165 5
imp 4177 89
all 4178
imp 4179 89
= 137 1
= 1732 1
+ 51 17
= 1 410
= 410 1
+ 1 122
= 123 4186
spec 15 17 1630
spec 4187 51 4188
+ 17 0
s 4190
+ 122 0
s 4192
= 4193 203
add0 17
law 4195
refl 4191
law 4197
subst 4194 4190 17 4196 4198
addS 17 0
law 4200
subst 4182 4191 178 4199 4201
subst 1774 1773 178 4202 1776
subst 4185 1773 4183 4189 4203
refl 178
law 4205
subst 4184 178 4183 4204 4206
subst 4182 4183 178 4207 4189
subst 4181 1773 178 4208 1777
imp 1299 1799
all 4210
all 4211
s 2956
+ 4213 1
= 4214 1308
imp 4215 89
all 4216
imp 4217 89
+ 1313 2956
= 17 4219
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
imp 4218 4224
imp 4225 89
imp 4226 89
imp 4212 4227
imp 4228 89
imp 4229 89
imp 307 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
= 292 1861
imp 4239 89
all 4240
imp 4241 89
= 226 291
imp 4243 89
all 4244
imp 4245 89
= 292 1867
imp 4247 89
all 4248
imp 4249 89
imp 1910 4180
imp 4238 4251
imp 4250 4252
imp 4246 4253
= 292 1805
imp 4255 89
all 4256
imp 4257 89
= 673 1308
imp 4259 89
all 4260
imp 4261 89
+ 1313 137
= 17 4263
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
imp 4262 4268
imp 4269 89
imp 4270 89
imp 4212 4271
imp 4272 89
imp 4273 89
imp 307 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
imp 1978 118
imp 4282 4283
imp 4258 4284
imp 4246 4285
all 4286
imp 1996 118
imp 4282 4288
imp 2374 4289
imp 4246 4290
all 4291
all 4292
imp 2015 4288
imp 142 4294
imp 4246 4295
all 4296
all 4297
all 4298
spec 1294 291 1630
spec 4299 291 4300
spec 4293 1402 4301
spec 4287 2956 4302
spec 4254 122 4303
spec 367 51 1630
mp 4246 4304 4305
= 226 900
imp 4307 89
all 4308
imp 4309 89
= 292 6
imp 4311 89
all 4312
imp 4313 89
imp 230 4314
spec 185 51 1630
spec 4315 674 4316
= 2 623
imp 4318 89
all 4319
imp 4320 89
spec 2030 327 2031
spec 107 327 1630
mp 4321 4322 4323
mp 4310 4317 4324
mp 4242 4306 4325
= 776 1308
imp 4327 89
all 4328
imp 4329 89
+ 1313 122
= 17 4331
imp 4332 89
all 4333
imp 4334 89
imp 4335 89
imp 4330 4336
imp 4337 89
imp 4338 89
imp 4212 4339
imp 4340 89
imp 4341 89
imp 307 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
* 291 291
= 4351 1
= 1 2956
subst 4353 2956 3058 3175 3172
* 1692 1692
= 4355 1
+ 1692 1692
spec 3116 1692 3122
* 51 1692
+ 4359 4359
= 4360 1
+ 1692 4359
= 4362 3114
= 4359 1
* 51 51
+ 4365 4365
= 4366 1
+ 51 4365
= 4368 226
spec 56 51 1630
refl 4368
law 4371
subst 4369 4365 51 4370 4372
+ 1 4365
= 4366 4374
refl 4366
law 4376
subst 4375 4365 51 4370 4377
subst 4367 4368 1692 4373 4378
* 51 226
+ 4365 55
= 4380 4381
* 51 8
+ 293 55
= 4383 4384
all 4385
spec 74 51 1630
spec 4386 51 4387
spec 4382 51 4388
subst 4364 4366 1692 4379 4389
refl 4362
law 4391
subst 4363 4359 1692 4390 4392
+ 1 4359
= 4360 4394
refl 4360
law 4396
subst 4395 4359 1692 4390 4397
subst 4361 4362 4357 4393 4398
spec 2762 1692 2769
subst 4356 4360 4357 4399 4400
subst 4356 4357 3058 4358 4401
* 1692 291
= 4403 2760
refl 4403
law 4405
subst 4404 291 1692 1709 4406
= 4351 3230
refl 4351
law 4409
subst 4408 291 1692 1709 4410
subst 4352 4403 4355 4407 4411
subst 4352 4355 3058 4402 4412
subst 4352 3058 2956 4354 4413
spec 1333 291 1630
subst 4350 4351 2956 4414 4415
mp 4238 4326 4416
mp 1833 4417 1630
subst 4180 122 178 4209 4418
mp 4169 4176 4419
mp 3722 4164 4420
mp 2374 4147 4421
mp 3454 4422 1630
mp 2847 4423 1630
mp 3442 4424 1630
mp 3335 1630 1630
intro 4426
intro 4427
mp 3337 4425 4428
intro 4429
dne 4430
subst 1537 2957 122 3268 4431
mp 2222 2955 4432
mp 2158 1630 1630
intro 4434
intro 4435
mp 3337 4425 4436
intro 4437
dne 4438
mp 2158 4433 4439
mp 1541 2048 4440
intro 4441
intro 4442
intro 4443
intro 4444
intro 4445
intro 4446
intro 4447
gen 4448
gen 4449
gen 4450
gen 4451
gen 4452
gen 4453
intro 4454
intro 4455
intro 4456
intro 4457
imp 1246 963
all 4459
all 4460
imp 4461 1265
imp 4462 89
imp 4463 89
imp 307 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
all 4470
imp 4471 89
imp 1299 963
all 4473
all 4474
* 122 137
s 4476
+ 4477 1
= 4478 1308
imp 4479 89
all 4480
imp 4481 89
+ 1313 4476
= 17 4483
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
imp 4482 4488
imp 4489 89
imp 4490 89
imp 4475 4491
imp 4492 89
imp 4493 89
imp 307 4494
imp 4495 89
imp 4496 89
all 4497
imp 4498 89
imp 4499 89
all 4500
imp 4501 89
imp 4472 4502
spec 941 1 1630
spec 940 51 4504
spec 4503 1 4505
spec 1276 1 1630
mp 1276 4506 4507
gen 4508
mp 1334 4458 4509
intro 4510
imp 202 131
imp 285 4512
spec 244 5 1630
spec 4513 1 4514
= 2748 137
imp 4516 89
all 4517
imp 4518 89
= 179 834
imp 4520 89
all 4521
imp 4522 89
* 5 1367
s 4524
+ 4525 1
= 4526 333
imp 4527 89
all 4528
imp 4529 89
+ 338 4524
= 137 4531
imp 4532 89
all 4533
imp 4534 89
imp 4535 89
imp 4530 4536
imp 4537 89
imp 326 4538
imp 4523 4539
all 4540
all 4541
* 1866 5
s 4543
= 1366 4544
imp 4545 89
all 4546
imp 4547 89
* 1 4544
+ 4549 327
= 17 4550
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
imp 4548 4555
imp 4556 89
imp 4557 89
imp 4542 4558
imp 4559 89
imp 4560 89
imp 307 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
imp 1190 4539
all 4570
all 4571
= 776 1195
imp 4573 89
all 4574
imp 4575 89
+ 1200 122
= 17 4577
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
imp 4576 4582
imp 4583 89
imp 4584 89
imp 4572 4585
imp 4586 89
imp 4587 89
imp 307 4588
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
imp 4596 285
imp 4569 4597
imp 4519 4598
= 3899 327
imp 4600 89
all 4601
imp 4602 89
* 5 1433
s 4604
+ 4605 1
= 4606 333
imp 4607 89
all 4608
imp 4609 89
+ 338 4604
= 137 4611
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
imp 4610 4616
imp 4617 89
imp 326 4618
imp 2058 4619
all 4620
all 4621
= 673 2185
imp 4623 89
all 4624
imp 4625 89
+ 2190 137
= 17 4627
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
imp 4626 4632
imp 4633 89
imp 4634 89
imp 4622 4635
imp 4636 89
imp 4637 89
imp 307 4638
imp 4639 89
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
all 4644
imp 4645 89
imp 4523 4619
all 4647
all 4648
= 776 4544
imp 4650 89
all 4651
imp 4652 89
+ 4549 122
= 17 4654
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
imp 4653 4659
imp 4660 89
imp 4661 89
imp 4649 4662
imp 4663 89
imp 4664 89
imp 307 4665
imp 4666 89
imp 4667 89
all 4668
imp 4669 89
imp 4670 89
all 4671
imp 4672 89
imp 4673 241
imp 4646 4674
imp 4603 4675
all 4676
+ 630 1
= 4678 122
imp 4679 89
all 4680
imp 4681 89
* 5 1448
s 4683
+ 4684 1
= 4685 333
imp 4686 89
all 4687
imp 4688 89
+ 338 4683
= 137 4690
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
imp 4689 4695
imp 4696 89
imp 326 4697
imp 1437 4698
all 4699
all 4700
= 673 2852
imp 4702 89
all 4703
imp 4704 89
+ 2857 137
= 17 4706
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
imp 4705 4711
imp 4712 89
imp 4713 89
imp 4701 4714
imp 4715 89
imp 4716 89
imp 307 4717
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
imp 1021 4698
all 4726
all 4727
imp 4728 1056
imp 4729 89
imp 4730 89
imp 307 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
imp 4739 241
imp 4725 4740
imp 4682 4741
all 4742
all 4743
* 5 1561
s 4745
+ 4746 1
= 4747 333
imp 4748 89
all 4749
imp 4750 89
+ 338 4745
= 137 4752
imp 4753 89
all 4754
imp 4755 89
imp 4756 89
imp 4751 4757
imp 4758 89
imp 326 4759
imp 1190 4760
all 4761
all 4762
imp 4763 1209
imp 4764 89
imp 4765 89
imp 307 4766
imp 4767 89
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
all 4772
imp 4773 89
imp 1021 4760
all 4775
all 4776
imp 4777 1056
imp 4778 89
imp 4779 89
imp 307 4780
imp 4781 89
imp 4782 89
all 4783
imp 4784 89
imp 4785 89
all 4786
imp 4787 89
imp 4788 241
imp 4774 4789
imp 142 4790
all 4791
all 4792
all 4793
spec 1241 137 1630
spec 4794 122 4795
spec 4744 17 4796
spec 4677 5 4797
spec 4599 1 4798
mp 142 4799 1630
mp 1220 4800 1630
mp 1234 4801 1630
mp 241 4515 4802
= 0 1
imp 4804 89
imp 230 4805
spec 199 0 1630
spec 4806 1 4807
imp 4596 230
imp 794 4619
all 4810
all 4811
imp 4812 888
imp 4813 89
imp 4814 89
imp 307 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 4823 230
all 4824
spec 1281 137 1630
mp 1286 4826 1630
spec 4825 17 4827
spec 4809 1 4828
mp 1234 4829 1630
mp 230 4808 4830
refl 1
law 4832
subst 1669 1 0 1630 4833
mp 4804 4831 4834
intro 4835
mp 202 4803 4836
intro 4837
intro 4838
intro 4839
intro 4840
gen 4841
gen 4842
gen 4843
gen 4844
gen 4845
mp 1295 4511 4846
intro 4847
imp 1017 230
all 4849
imp 1279 4850
all 4851
imp 990 230
all 4853
ind 1279
imp 311 884
all 4856
all 4857
imp 4858 979
imp 4859 89
imp 4860 89
imp 307 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
imp 4866 89
all 4867
imp 4868 89
imp 4869 264
spec 992 5 1630
spec 4870 1 4871
mp 990 4872 1630
subst 1669 1 51 4873 4833
spec 102 51 1630
subst 230 51 1 4874 4875
intro 4876
gen 4877
mp 4854 4855 4878
imp 2566 1037
all 4880
all 4881
imp 4882 2585
imp 4883 89
imp 4884 89
imp 307 4885
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
imp 4890 89
all 4891
imp 4892 89
imp 1193 4585
imp 4894 89
imp 4895 89
imp 307 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
all 4902
imp 4903 89
* 1 137
= 5 4905
imp 4906 89
imp 4904 4907
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
imp 4893 4912
imp 904 1125
all 4914
all 4915
imp 4916 1006
imp 4917 89
imp 4918 89
imp 307 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
imp 1021 4539
all 4928
all 4929
imp 4930 1056
imp 4931 89
imp 4932 89
imp 307 4933
imp 4934 89
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
= 5 2772
imp 4942 89
imp 4941 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
imp 4927 4948
all 4949
spec 1078 17 1630
spec 4950 5 4951
spec 4913 1 4952
mp 1017 4953 1630
mp 1069 1630 1630
intro 4955
intro 4956
mp 1071 1630 4957
intro 4958
dne 4959
refl 5
law 4961
subst 3456 5 1068 4960 4962
spec 379 1 1630
spec 378 122 4964
imp 4904 230
spec 4966 1 1630
mp 1067 1630 1630
intro 4968
intro 4969
mp 1071 1630 4970
intro 4971
dne 4972
mp 1067 4967 4973
mp 230 4965 4974
mp 471 4975 1630
subst 230 1068 5 4963 4976
mp 372 1630 4977
intro 4978
gen 4979
mp 1074 4954 4980
intro 4981
dne 4982
intro 4983
gen 4984
intro 4985
gen 4986
mp 4852 4879 4987
intro 4988
gen 4989
mp 1282 4848 4990
intro 4991
spec 56 1 1630
= 4478 1251
imp 4994 89
all 4995
imp 4996 89
+ 1256 4476
= 17 4998
imp 4999 89
all 5000
imp 5001 89
imp 5002 89
imp 4997 5003
imp 5004 89
imp 5005 89
imp 4461 5006
imp 5007 89
imp 5008 89
imp 307 5009
imp 5010 89
imp 5011 89
all 5012
imp 5013 89
imp 5014 89
all 5015
imp 5016 89
imp 990 5017
spec 940 0 4504
spec 5018 51 5019
spec 362 1 1630
mp 362 5020 5021
subst 4472 55 1 4993 5022
gen 5023
mp 1277 4992 5024
intro 5025
imp 4823 89
all 5027
imp 794 4698
all 5029
all 5030
imp 5031 888
imp 5032 89
imp 5033 89
imp 307 5034
imp 5035 89
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
all 5040
imp 5041 89
imp 5042 89
all 5043
imp 5044 89
spec 946 327 1630
spec 5045 1 5046
= 3888 122
imp 5048 89
all 5049
imp 5050 89
= 2801 5
imp 5052 89
all 5053
imp 5054 89
imp 4649 4558
imp 5056 89
imp 5057 89
imp 307 5058
imp 5059 89
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
* 623 122
s 5067
+ 5068 1
= 5069 4544
imp 5070 89
all 5071
imp 5072 89
+ 4549 5067
= 17 5074
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
imp 5073 5079
imp 5080 89
imp 5081 89
imp 4649 5082
imp 5083 89
imp 5084 89
imp 307 5085
imp 5086 89
imp 5087 89
all 5088
imp 5089 89
imp 5090 89
all 5091
imp 5092 89
imp 2058 4698
all 5094
all 5095
* 630 137
s 5097
+ 5098 1
= 5099 2185
imp 5100 89
all 5101
imp 5102 89
+ 2190 5097
= 17 5104
imp 5105 89
all 5106
imp 5107 89
imp 5108 89
imp 5103 5109
imp 5110 89
imp 5111 89
imp 5096 5112
imp 5113 89
imp 5114 89
imp 307 5115
imp 5116 89
imp 5117 89
all 5118
imp 5119 89
imp 5120 89
all 5121
imp 5122 89
= 776 2185
imp 5124 89
all 5125
imp 5126 89
+ 2190 122
= 17 5128
imp 5129 89
all 5130
imp 5131 89
imp 5132 89
imp 5127 5133
imp 5134 89
imp 5135 89
imp 5096 5136
imp 5137 89
imp 5138 89
imp 307 5139
imp 5140 89
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
all 5145
imp 5146 89
* 137 5
= 5148 1
imp 5147 5149
imp 5123 5150
imp 1437 4760
all 5152
all 5153
imp 5154 4714
imp 5155 89
imp 5156 89
imp 307 5157
imp 5158 89
imp 5159 89
all 5160
imp 5161 89
imp 5162 89
all 5163
imp 5164 89
imp 5154 2866
imp 5166 89
imp 5167 89
imp 307 5168
imp 5169 89
imp 5170 89
all 5171
imp 5172 89
imp 5173 89
all 5174
imp 5175 89
imp 5176 114
imp 5165 5177
all 5178
* 5 2049
s 5180
+ 5181 1
= 5182 333
imp 5183 89
all 5184
imp 5185 89
+ 338 5180
= 137 5187
imp 5188 89
all 5189
imp 5190 89
imp 5191 89
imp 5186 5192
imp 5193 89
imp 326 5194
imp 1021 5195
all 5196
all 5197
imp 5198 1092
imp 5199 89
imp 5200 89
imp 307 5201
imp 5202 89
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
all 5207
imp 5208 89
imp 5198 1056
imp 5210 89
imp 5211 89
imp 307 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
imp 5217 89
all 5218
imp 5219 89
imp 5220 114
imp 5209 5221
all 5222
all 5223
spec 1108 623 1630
spec 5224 137 5225
spec 5179 273 5226
spec 5151 17 5227
imp 622 4698
all 5229
all 5230
* 410 5
s 5232
= 5099 5233
imp 5234 89
all 5235
imp 5236 89
* 1 5233
+ 5238 5097
= 17 5239
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
imp 5237 5244
imp 5245 89
imp 5246 89
imp 5231 5247
imp 5248 89
imp 5249 89
imp 307 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
imp 5255 89
all 5256
imp 5257 89
+ 1433 630
= 179 5259
imp 5260 89
all 5261
imp 5262 89
imp 5263 4698
all 5264
all 5265
* 630 122
s 5267
+ 5268 1
+ 834 327
s 5270
* 5271 5
s 5272
= 5269 5273
imp 5274 89
all 5275
imp 5276 89
* 1 5273
+ 5278 5267
= 17 5279
imp 5280 89
all 5281
imp 5282 89
imp 5283 89
imp 5277 5284
imp 5285 89
imp 5286 89
imp 5266 5287
imp 5288 89
imp 5289 89
imp 307 5290
imp 5291 89
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 4739 5298
imp 794 4760
all 5300
all 5301
imp 5302 888
imp 5303 89
imp 5304 89
imp 307 5305
imp 5306 89
imp 5307 89
all 5308
imp 5309 89
imp 5310 89
all 5311
imp 5312 89
+ 1448 623
= 179 5314
imp 5315 89
all 5316
imp 5317 89
imp 5318 4760
all 5319
all 5320
* 801 122
s 5322
+ 5323 1
+ 1367 137
s 5325
* 5326 5
s 5327
= 5324 5328
imp 5329 89
all 5330
imp 5331 89
* 1 5328
+ 5333 5322
= 17 5334
imp 5335 89
all 5336
imp 5337 89
imp 5338 89
imp 5332 5339
imp 5340 89
imp 5341 89
imp 5321 5342
imp 5343 89
imp 5344 89
imp 307 5345
imp 5346 89
imp 5347 89
all 5348
imp 5349 89
imp 5350 89
all 5351
imp 5352 89
imp 5313 5353
all 5354
= 1803 2185
imp 5356 89
all 5357
imp 5358 89
+ 2190 623
= 17 5360
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
imp 5359 5365
imp 5366 89
imp 5367 89
imp 4622 5368
imp 5369 89
imp 5370 89
imp 307 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
imp 4701 2866
imp 5380 89
imp 5381 89
imp 307 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
all 5388
imp 5389 89
imp 794 5195
all 5391
all 5392
imp 5393 888
imp 5394 89
imp 5395 89
imp 307 5396
imp 5397 89
imp 5398 89
all 5399
imp 5400 89
imp 5401 89
all 5402
imp 5403 89
+ 1561 623
= 179 5405
imp 5406 89
all 5407
imp 5408 89
imp 5409 5195
all 5410
all 5411
+ 1433 137
s 5413
* 5414 5
s 5415
= 1150 5416
imp 5417 89
all 5418
imp 5419 89
* 1 5416
+ 5421 1148
= 17 5422
imp 5423 89
all 5424
imp 5425 89
imp 5426 89
imp 5420 5427
imp 5428 89
imp 5429 89
imp 5412 5430
imp 5431 89
imp 5432 89
imp 307 5433
imp 5434 89
imp 5435 89
all 5436
imp 5437 89
imp 5438 89
all 5439
imp 5440 89
imp 5404 5441
all 5442
all 5443
imp 5390 5444
* 5 2297
s 5446
+ 5447 1
= 5448 333
imp 5449 89
all 5450
imp 5451 89
+ 338 5446
= 137 5453
imp 5454 89
all 5455
imp 5456 89
imp 5457 89
imp 5452 5458
imp 5459 89
imp 326 5460
imp 794 5461
all 5462
all 5463
imp 5464 888
imp 5465 89
imp 5466 89
imp 307 5467
imp 5468 89
imp 5469 89
all 5470
imp 5471 89
imp 5472 89
all 5473
imp 5474 89
imp 1144 5461
all 5476
all 5477
imp 5478 1168
imp 5479 89
imp 5480 89
imp 307 5481
imp 5482 89
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
all 5487
imp 5488 89
imp 5475 5489
all 5490
all 5491
imp 5313 5492
all 5493
spec 1185 623 1630
spec 5494 327 5495
spec 5445 122 5496
mp 5379 5497 1630
spec 5355 5 5498
spec 5299 1 5499
mp 4823 5500 1630
subst 5258 586 137 1630 5501
mp 5093 5228 5502
mp 5066 5503 1630
= 273 273
= 3888 5148
imp 5506 89
spec 5507 1 1630
refl 273
law 5509
mp 5505 5508 5510
intro 5511
subst 5055 273 17 5504 5512
mp 5051 1630 5513
intro 5514
gen 5515
mp 5028 5047 5516
intro 5517
dne 5518
mp 277 1630 5519
intro 5520
gen 5521
mp 141 1630 5522
intro 5523
dne 5524
intro 5525
intro 5526
intro 5527
gen 5528
gen 5529
gen 5530
gen 5531
gen 5532
mp 1242 5026 5533
intro 5534
+ 801 900
= 179 5536
imp 5537 89
all 5538
imp 5539 89
imp 5540 1125
all 5541
all 5542
+ 623 672
s 5544
* 5545 5
s 5546
= 1150 5547
imp 5548 89
all 5549
imp 5550 89
* 1 5547
+ 5552 1148
= 17 5553
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
imp 5551 5558
imp 5559 89
imp 5560 89
imp 5543 5561
imp 5562 89
imp 5563 89
imp 307 5564
imp 5565 89
imp 5566 89
all 5567
imp 5568 89
imp 5569 89
all 5570
imp 5571 89
imp 4927 5572
all 5573
imp 1181 5574
all 5575
imp 311 1037
all 5577
all 5578
imp 5579 979
imp 5580 89
imp 5581 89
imp 307 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
imp 5587 89
all 5588
imp 5589 89
+ 630 0
= 179 5591
imp 5592 89
all 5593
imp 5594 89
imp 5595 1037
all 5596
all 5597
* 137 122
s 5599
+ 5600 1
+ 327 0
s 5602
* 5603 5
s 5604
= 5601 5605
imp 5606 89
all 5607
imp 5608 89
* 1 5605
+ 5610 5599
= 17 5611
imp 5612 89
all 5613
imp 5614 89
imp 5615 89
imp 5609 5616
imp 5617 89
imp 5618 89
imp 5598 5619
imp 5620 89
imp 5621 89
imp 307 5622
imp 5623 89
imp 5624 89
all 5625
imp 5626 89
imp 5627 89
all 5628
imp 5629 89
imp 5590 5630
all 5631
ind 1181
+ 801 0
= 179 5634
imp 5635 89
all 5636
imp 5637 89
imp 5638 1125
all 5639
all 5640
+ 623 0
s 5642
* 5643 5
s 5644
= 776 5645
imp 5646 89
all 5647
imp 5648 89
* 1 5645
+ 5650 122
= 17 5651
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
imp 5649 5656
imp 5657 89
imp 5658 89
imp 5641 5659
imp 5660 89
imp 5661 89
imp 307 5662
imp 5663 89
imp 5664 89
all 5665
imp 5666 89
imp 5667 89
all 5668
imp 5669 89
= 1 69
= 70 17
imp 311 1125
all 5673
all 5674
imp 5675 979
imp 5676 89
imp 5677 89
imp 307 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
imp 5686 264
spec 992 122 1630
spec 5687 1 5688
mp 5590 5689 1630
subst 1669 1 51 5690 4833
spec 53 5 1630
subst 5672 51 1 5691 5692
refl 59
law 5694
subst 5671 59 5 5693 5695
imp 622 1125
all 5697
all 5698
= 1366 5233
imp 5700 89
all 5701
imp 5702 89
+ 5238 327
= 17 5704
imp 5705 89
all 5706
imp 5707 89
imp 5708 89
imp 5703 5709
imp 5710 89
imp 5711 89
imp 5699 5712
imp 5713 89
imp 5714 89
imp 307 5715
imp 5716 89
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
all 5721
imp 5722 89
= 1 4192
refl 4190
law 5725
subst 5724 4190 17 4196 5726
subst 5723 17 4190 5727 1630
subst 5670 5 59 5696 5728
intro 5729
gen 5730
mp 5632 5633 5731
imp 2566 4539
all 5733
all 5734
imp 5735 2585
imp 5736 89
imp 5737 89
imp 307 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
all 5744
imp 5745 89
imp 1190 4619
all 5747
all 5748
imp 5749 4585
imp 5750 89
imp 5751 89
imp 307 5752
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
* 1 623
= 5 5761
imp 5762 89
imp 5760 5763
imp 5764 89
imp 5765 89
all 5766
imp 5767 89
imp 5746 5768
imp 904 4619
all 5770
all 5771
imp 5772 1006
imp 5773 89
imp 5774 89
imp 307 5775
imp 5776 89
imp 5777 89
all 5778
imp 5779 89
imp 5780 89
all 5781
imp 5782 89
* 1 630
= 5 5784
imp 5785 89
imp 4739 5786
imp 5787 89
imp 5788 89
all 5789
imp 5790 89
imp 5783 5791
all 5792
spec 1078 137 1630
spec 5793 5 5794
spec 5769 1 5795
mp 4927 5796 1630
+ 834 1866
= 179 5798
imp 5799 89
all 5800
imp 5801 89
imp 5802 4539
all 5803
all 5804
* 623 137
s 5806
+ 5807 1
+ 630 674
s 5809
* 5810 5
s 5811
= 5808 5812
imp 5813 89
all 5814
imp 5815 89
* 1 5812
+ 5817 5806
= 17 5818
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
imp 5816 5823
imp 5824 89
imp 5825 89
imp 5805 5826
imp 5827 89
imp 5828 89
imp 307 5829
imp 5830 89
imp 5831 89
all 5832
imp 5833 89
imp 5834 89
all 5835
imp 5836 89
+ 1367 1804
= 179 5838
imp 5839 89
all 5840
imp 5841 89
imp 5842 4619
all 5843
all 5844
s 5536
* 5846 5
s 5847
= 776 5848
imp 5849 89
all 5850
imp 5851 89
* 1 5848
+ 5853 122
= 17 5854
imp 5855 89
all 5856
imp 5857 89
imp 5858 89
imp 5852 5859
imp 5860 89
imp 5861 89
imp 5845 5862
imp 5863 89
imp 5864 89
imp 307 5865
imp 5866 89
imp 5867 89
all 5868
imp 5869 89
imp 5870 89
all 5871
imp 5872 89
* 273 327
* 5148 623
= 5875 1
* 122 2772
* 137 948
= 5878 3888
subst 3456 5 2772 1630 4962
refl 5877
law 5881
subst 5879 2772 5 5880 5882
* 1 908
= 1 5878
= 5878 1
* 1068 327
* 5 137
* 5888 1
* 5 3888
= 5889 5890
spec 86 1 1630
spec 85 122 5892
spec 5891 327 5893
= 5875 5761
= 3888 4905
spec 66 122 1630
spec 5896 1 5897
refl 5874
law 5899
subst 5895 273 1068 5898 5900
= 1 5875
* 5148 1
* 137 59
= 5903 5904
* 327 5
* 5906 1
* 327 59
= 5907 5908
all 5909
spec 86 122 1630
spec 5910 1 5911
spec 5905 327 5912
subst 5902 5874 5877 5913 5900
subst 5886 5874 5887 5901 5914
subst 5886 5887 5884 5894 5915
subst 5885 5877 5884 5916 5882
subst 5876 5887 5884 5894 5901
subst 5876 5884 5877 5917 5918
subst 5876 5877 158 5883 5919
imp 622 4619
all 5921
all 5922
* 5097 834
s 5924
+ 5925 1
= 5926 5233
imp 5927 89
all 5928
imp 5929 89
+ 5238 5924
= 17 5931
imp 5932 89
all 5933
imp 5934 89
imp 5935 89
imp 5930 5936
imp 5937 89
imp 5938 89
imp 5923 5939
imp 5940 89
imp 5941 89
imp 307 5942
imp 5943 89
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
all 5948
imp 5949 89
s 143
+ 137 178
+ 327 122
s 5953
= 5954 1
+ 17 137
+ 51 5956
+ 327 410
= 1 5958
= 5958 1
+ 137 4183
+ 51 122
+ 327 5962
= 5963 1
+ 51 143
+ 51 5953
= 5966 226
+ 1 327
= 2748 5968
spec 15 137 1630
spec 5969 17 5970
refl 5965
law 5972
subst 5967 143 5956 5971 5973
+ 327 226
+ 51 2748
= 5975 5976
+ 5 3899
= 3191 5978
all 5979
spec 34 137 1630
spec 5980 51 5981
spec 5977 17 5982
subst 5964 5965 5957 5974 5983
= 5958 2748
refl 5952
law 5986
subst 5985 178 4183 4204 5987
subst 5960 5961 5957 5984 5988
subst 5959 5952 5957 5989 5987
+ 5956 51
+ 122 327
+ 5992 51
= 5993 1
+ 51 137
+ 17 5995
+ 122 226
+ 51 123
= 5997 5998
+ 137 8
+ 5 138
= 6000 6001
all 6002
spec 34 17 1630
spec 6003 51 6004
spec 5999 137 6005
+ 137 51
+ 17 6007
+ 327 51
+ 122 6009
= 6010 123
spec 5969 51 5970
refl 6008
law 6013
subst 6011 6007 5995 6012 6014
+ 5992 1
+ 122 2748
= 6016 6017
+ 1745 1
= 6019 6000
all 6020
spec 23 17 1630
spec 6021 137 6022
spec 6018 51 6023
subst 5994 6008 5996 6015 6024
subst 5994 5996 5957 6006 6025
s 5956
= 1 5993
+ 5956 0
s 6029
+ 5992 0
s 6031
= 6032 203
add0 5956
law 6034
refl 6030
law 6036
subst 6033 6029 5956 6035 6037
addS 5956 0
law 6039
subst 5994 6030 6027 6038 6040
refl 5991
law 6042
subst 6028 5991 6027 6041 6043
= 5954 203
refl 5951
law 6046
subst 6045 143 5956 5971 6047
subst 5955 6027 5991 6044 6048
subst 5955 5991 5957 6026 6049
subst 5955 5957 5952 5990 6050
+ 834 630
= 179 6052
imp 6053 89
all 6054
imp 6055 89
imp 6056 4539
all 6057
all 6058
+ 630 327
s 6060
* 6061 5
s 6062
= 5069 6063
imp 6064 89
all 6065
imp 6066 89
* 1 6063
+ 6068 5067
= 17 6069
imp 6070 89
all 6071
imp 6072 89
imp 6073 89
imp 6067 6074
imp 6075 89
imp 6076 89
imp 6059 6077
imp 6078 89
imp 6079 89
imp 307 6080
imp 6081 89
imp 6082 89
all 6083
imp 6084 89
imp 6085 89
all 6086
imp 6087 89
+ 1367 801
= 179 6089
imp 6090 89
all 6091
imp 6092 89
imp 6093 4619
all 6094
all 6095
s 1140
* 6097 5
s 6098
= 776 6099
imp 6100 89
all 6101
imp 6102 89
* 1 6099
+ 6104 122
= 17 6105
imp 6106 89
all 6107
imp 6108 89
imp 6109 89
imp 6103 6110
imp 6111 89
imp 6112 89
imp 6096 6113
imp 6114 89
imp 6115 89
imp 307 6116
imp 6117 89
imp 6118 89
all 6119
imp 6120 89
imp 6121 89
all 6122
imp 6123 89
s 6089
= 179 6125
imp 6126 89
all 6127
imp 6128 89
imp 6129 4619
all 6130
all 6131
* 122 834
s 6133
+ 6134 1
s 6097
* 6136 5
s 6137
= 6135 6138
imp 6139 89
all 6140
imp 6141 89
* 1 6138
+ 6143 6133
= 17 6144
imp 6145 89
all 6146
imp 6147 89
imp 6148 89
imp 6142 6149
imp 6150 89
imp 6151 89
imp 6132 6152
imp 6153 89
imp 6154 89
imp 307 6155
imp 6156 89
imp 6157 89
all 6158
imp 6159 89
imp 6160 89
all 6161
imp 6162 89
imp 6124 6163
imp 904 4698
all 6165
all 6166
* 122 1367
s 6168
+ 6169 1
= 6170 913
imp 6171 89
all 6172
imp 6173 89
+ 918 6168
= 17 6175
imp 6176 89
all 6177
imp 6178 89
imp 6179 89
imp 6174 6180
imp 6181 89
imp 6182 89
imp 6167 6183
imp 6184 89
imp 6185 89
imp 307 6186
imp 6187 89
imp 6188 89
all 6189
imp 6190 89
imp 6191 89
all 6192
imp 6193 89
imp 5042 6194
all 6195
spec 941 327 1630
spec 6196 143 6197
spec 6164 273 6198
= 5269 6099
imp 6200 89
all 6201
imp 6202 89
+ 6104 5267
= 17 6204
imp 6205 89
all 6206
imp 6207 89
imp 6208 89
imp 6203 6209
imp 6210 89
imp 6211 89
imp 6096 6212
imp 6213 89
imp 6214 89
imp 307 6215
imp 6216 89
imp 6217 89
all 6218
imp 6219 89
imp 6220 89
all 6221
imp 6222 89
imp 5760 6223
spec 6224 1 1630
mp 4941 6225 1630
mp 6088 6199 6226
subst 5950 5951 5952 6051 6227
subst 5873 5874 158 5920 6228
intro 6229
mp 4942 1630 1630
intro 6231
intro 6232
mp 4944 1630 6233
intro 6234
dne 6235
mp 4942 6230 6236
intro 6237
mp 4941 1630 1630
intro 6239
intro 6240
mp 4944 1630 6241
intro 6242
dne 6243
mp 4941 6238 6244
intro 6245
mp 4945 6246 1630
mp 5837 1630 6247
intro 6248
gen 6249
mp 4947 5797 6250
intro 6251
dne 6252
intro 6253
gen 6254
intro 6255
gen 6256
mp 5576 5732 6257
intro 6258
gen 6259
gen 6260
gen 6261
mp 1186 5535 6262
intro 6263
= 673 2571
imp 6265 89
all 6266
imp 6267 89
+ 2576 137
= 17 6269
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
imp 6268 6274
imp 6275 89
imp 6276 89
imp 4882 6277
imp 6278 89
imp 6279 89
imp 307 6280
imp 6281 89
imp 6282 89
all 6283
imp 6284 89
imp 6285 89
all 6286
imp 6287 89
imp 4893 114
imp 6288 6289
all 6290
all 6291
imp 1107 6292
all 6293
= 673 294
imp 6295 89
all 6296
imp 6297 89
+ 299 137
= 17 6299
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
imp 6298 6304
imp 6305 89
imp 6306 89
imp 4858 6307
imp 6308 89
imp 6309 89
imp 307 6310
imp 6311 89
imp 6312 89
all 6313
imp 6314 89
imp 6315 89
all 6316
imp 6317 89
imp 4869 114
imp 6318 6319
all 6320
all 6321
ind 1107
= 17 1
imp 5590 264
spec 992 17 1630
spec 6325 1 6326
mp 4869 6327 1630
subst 1669 1 51 6328 4833
spec 6325 5 6326
mp 6318 6330 1630
subst 6324 51 1 6329 6331
intro 6332
intro 6333
gen 6334
gen 6335
mp 6322 6323 6336
= 17 4905
imp 6338 89
imp 4904 6339
imp 6340 89
imp 6341 89
all 6342
= 179 1804
imp 6344 89
all 6345
imp 6346 89
imp 6347 1125
all 6348
all 6349
* 1861 5
s 6351
= 776 6352
imp 6353 89
all 6354
imp 6355 89
* 1 6352
+ 6357 122
= 17 6358
imp 6359 89
all 6360
imp 6361 89
imp 6362 89
imp 6356 6363
imp 6364 89
imp 6365 89
imp 6350 6366
imp 6367 89
imp 6368 89
imp 307 6369
imp 6370 89
imp 6371 89
all 6372
imp 6373 89
imp 6374 89
all 6375
imp 6376 89
imp 4542 4662
imp 6378 89
imp 6379 89
imp 307 6380
imp 6381 89
imp 6382 89
all 6383
imp 6384 89
imp 6385 89
all 6386
imp 6387 89
imp 6388 4943
imp 6389 89
imp 6390 89
all 6391
imp 6392 89
imp 6377 6393
imp 904 4539
all 6395
all 6396
imp 6397 1006
imp 6398 89
imp 6399 89
imp 307 6400
imp 6401 89
imp 6402 89
all 6403
imp 6404 89
imp 6405 89
all 6406
imp 6407 89
imp 1021 4619
all 6409
all 6410
imp 6411 1056
imp 6412 89
imp 6413 89
imp 307 6414
imp 6415 89
imp 6416 89
all 6417
imp 6418 89
imp 6419 89
all 6420
imp 6421 89
imp 6422 5763
imp 6423 89
imp 6424 89
all 6425
imp 6426 89
imp 6408 6427
all 6428
spec 1078 122 1630
spec 6429 17 6430
spec 6394 5 6431
mp 6288 6432 1630
= 17 2772
imp 6434 89
imp 6388 6435
imp 6436 89
imp 6437 89
all 6438
= 673 6352
imp 6440 89
all 6441
imp 6442 89
+ 6357 137
= 17 6444
imp 6445 89
all 6446
imp 6447 89
imp 6448 89
imp 6443 6449
imp 6450 89
imp 6451 89
imp 6350 6452
imp 6453 89
imp 6454 89
imp 307 6455
imp 6456 89
imp 6457 89
all 6458
imp 6459 89
imp 6460 89
all 6461
imp 6462 89
= 179 1881
imp 6464 89
all 6465
imp 6466 89
imp 6467 4539
all 6468
all 6469
* 1867 5
s 6471
= 776 6472
imp 6473 89
all 6474
imp 6475 89
* 1 6472
+ 6477 122
= 17 6478
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
imp 6476 6483
imp 6484 89
imp 6485 89
imp 6470 6486
imp 6487 89
imp 6488 89
imp 307 6489
imp 6490 89
imp 6491 89
all 6492
imp 6493 89
imp 6494 89
all 6495
imp 6496 89
imp 4622 5136
imp 6498 89
imp 6499 89
imp 307 6500
imp 6501 89
imp 6502 89
all 6503
imp 6504 89
imp 6505 89
all 6506
imp 6507 89
imp 6508 5763
imp 6509 89
imp 6510 89
all 6511
imp 6512 89
imp 6497 6513
spec 5793 122 5794
spec 6514 5 6515
mp 6463 6516 1630
= 122 17
* 17 623
= 6519 1
mp 6434 1630 1630
intro 6521
intro 6522
mp 6436 1630 6523
intro 6524
dne 6525
refl 17
law 6527
subst 3712 17 2772 6526 6528
= 6519 5761
= 673 4544
imp 6531 89
all 6532
imp 6533 89
+ 4549 137
= 17 6535
imp 6536 89
all 6537
imp 6538 89
imp 6539 89
imp 6534 6540
imp 6541 89
imp 6542 89
imp 4542 6543
imp 6544 89
imp 6545 89
imp 307 6546
imp 6547 89
imp 6548 89
all 6549
imp 6550 89
imp 6551 89
all 6552
imp 6553 89
= 1366 2185
imp 6555 89
all 6556
imp 6557 89
+ 2190 327
= 17 6559
imp 6560 89
all 6561
imp 6562 89
imp 6563 89
imp 6558 6564
imp 6565 89
imp 6566 89
imp 4622 6567
imp 6568 89
imp 6569 89
imp 307 6570
imp 6571 89
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
all 6576
imp 6577 89
imp 6508 6324
imp 6578 6579
imp 5390 114
imp 4725 6581
all 6582
spec 6583 5 1630
spec 6580 1 6584
= 122 328
imp 6586 89
imp 6554 6587
mp 6554 1630 1630
intro 6589
intro 6590
mp 6588 1630 6591
intro 6592
dne 6593
mp 6554 6585 6594
mp 6388 1630 1630
intro 6596
intro 6597
mp 6436 1630 6598
intro 6599
dne 6600
mp 6388 6595 6601
refl 328
law 6603
subst 6530 5 1 6602 6604
subst 6520 2772 17 6529 6605
mp 6586 1630 1630
intro 6607
intro 6608
mp 6588 1630 6609
intro 6610
dne 6611
subst 4181 328 17 6606 6612
mp 6518 1630 6613
intro 6614
gen 6615
mp 6439 6517 6616
intro 6617
dne 6618
mp 37 1630 6619
intro 6620
gen 6621
mp 6343 6433 6622
intro 6623
dne 6624
intro 6625
intro 6626
gen 6627
gen 6628
intro 6629
gen 6630
mp 6294 6337 6631
gen 6632
mp 1109 6264 6633
intro 6634
imp 6343 89
= 122 2772
imp 6637 89
imp 6388 6638
imp 6639 89
imp 6640 89
all 6641
imp 6642 89
* 674 17
s 6644
= 7 6645
imp 6646 89
all 6647
imp 6648 89
* 1 6645
+ 6650 5
= 122 6651
imp 6652 89
all 6653
imp 6654 89
imp 6655 89
imp 6649 6656
imp 6657 89
imp 6658 89
all 6659
= 327 319
imp 6661 89
all 6662
imp 6663 89
imp 6664 89
imp 317 6665
imp 6666 89
imp 6667 89
all 6668
imp 6669 89
all 6670
spec 447 5 1630
spec 6671 1 6672
spec 445 122 6673
= 137 5761
imp 6675 89
imp 6508 6676
imp 6677 89
imp 6678 89
all 6679
imp 6680 89
spec 6679 1 1630
= 137 300
imp 6683 89
all 6684
imp 6685 89
imp 6686 89
imp 298 6687
imp 6688 89
= 623 319
imp 6690 89
all 6691
imp 6692 89
imp 6693 89
imp 317 6694
imp 6695 89
= 623 1117
imp 6697 89
all 6698
imp 6699 89
imp 6700 89
imp 1116 6701
imp 6702 89
imp 6696 6703
imp 1190 6704
all 6705
all 6706
= 179 1195
imp 6708 89
all 6709
imp 6710 89
+ 1200 17
= 137 6712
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
imp 6689 6723
imp 6724 89
imp 6725 89
all 6726
imp 6727 89
spec 6386 17 1630
* 51 17
s 6730
= 292 6731
imp 6732 89
all 6733
imp 6734 89
* 1 6731
+ 6736 51
= 122 6737
imp 6738 89
all 6739
imp 6740 89
imp 6741 89
imp 6735 6742
imp 6743 89
* 331 137
s 6745
= 1024 6746
imp 6747 89
all 6748
imp 6749 89
* 1 6746
+ 6751 1022
= 327 6752
imp 6753 89
all 6754
imp 6755 89
imp 6756 89
imp 6750 6757
imp 6758 89
imp 858 6759
imp 1021 6760
all 6761
all 6762
imp 6763 6659
imp 6764 89
imp 6765 89
imp 6744 6766
imp 6767 89
spec 6726 5 1630
mp 6744 1630 1630
= 776 1804
imp 6771 89
all 6772
imp 6773 89
= 7 495
imp 6775 89
all 6776
imp 6777 89
* 1 495
+ 6779 5
= 623 6780
imp 6781 89
all 6782
imp 6783 89
imp 6784 89
imp 6778 6785
imp 6786 89
* 3387 327
s 6788
= 1112 6789
imp 6790 89
all 6791
imp 6792 89
* 1 6789
+ 6794 1110
= 623 6795
imp 6796 89
all 6797
imp 6798 89
imp 6799 89
imp 6793 6800
imp 6801 89
imp 6787 6802
imp 6774 6803
* 331 623
s 6805
= 4526 6806
imp 6807 89
all 6808
imp 6809 89
* 1 6806
+ 6811 4524
= 630 6812
imp 6813 89
all 6814
imp 6815 89
imp 6816 89
imp 6810 6817
imp 6818 89
imp 639 6819
imp 6467 6820
all 6821
spec 6822 5 1630
spec 6804 1 6823
= 4678 1866
imp 6825 89
all 6826
imp 6827 89
+ 801 1
= 6829 5
imp 6830 89
all 6831
imp 6832 89
= 776 5
imp 6834 89
all 6835
imp 6836 89
imp 6833 6837
imp 3752 6838
= 673 17
imp 6840 89
all 6841
imp 6842 89
= 673 5
imp 6844 89
all 6845
imp 6846 89
imp 118 6847
imp 6843 6848
all 6849
spec 135 6 1630
spec 6850 623 6851
spec 6839 900 6852
mp 1021 6853 1630
spec 112 623 1630
mp 6828 6854 6855
mp 2566 6824 6856
mp 858 6857 1630
intro 6858
intro 6859
gen 6860
gen 6861
mp 6763 1630 6862
mp 6658 6863 1630
intro 6864
mp 6765 6770 6865
intro 6866
mp 6768 6769 6867
intro 6868
mp 6728 6729 6869
intro 6870
mp 6388 1630 6871
* 1402 17
s 6873
= 950 6874
imp 6875 89
all 6876
imp 6877 89
* 1 6874
+ 6879 948
= 122 6880
imp 6881 89
all 6882
imp 6883 89
imp 6884 89
imp 6878 6885
imp 6886 89
= 673 6874
imp 6888 89
all 6889
imp 6890 89
+ 6879 137
= 122 6892
imp 6893 89
all 6894
imp 6895 89
imp 6896 89
imp 6891 6897
imp 6898 89
* 1861 122
s 6900
= 1366 6901
imp 6902 89
all 6903
imp 6904 89
* 1 6901
+ 6906 327
= 137 6907
imp 6908 89
all 6909
imp 6910 89
imp 6911 89
imp 6905 6912
imp 6913 89
= 7 6901
imp 6915 89
all 6916
imp 6917 89
+ 6906 5
= 137 6919
imp 6920 89
all 6921
imp 6922 89
imp 6923 89
imp 6918 6924
imp 6925 89
imp 6926 4181
imp 6914 6927
* 1867 137
s 6929
= 179 6930
imp 6931 89
all 6932
imp 6933 89
* 1 6930
+ 6935 17
= 327 6936
imp 6937 89
all 6938
imp 6939 89
imp 6940 89
imp 6934 6941
imp 6942 89
= 7 6930
imp 6944 89
all 6945
imp 6946 89
+ 6935 5
= 327 6948
imp 6949 89
all 6950
imp 6951 89
imp 6952 89
imp 6947 6953
imp 6954 89
imp 6955 114
imp 6943 6956
all 6957
= 179 495
imp 6959 89
all 6960
imp 6961 89
+ 6779 17
= 623 6963
imp 6964 89
all 6965
imp 6966 89
imp 6967 89
imp 6962 6968
imp 6969 89
imp 6787 114
imp 6970 6971
all 6972
all 6973
= 630 573
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
imp 571 6979
imp 6980 89
= 630 728
imp 6982 89
all 6983
imp 6984 89
imp 6985 89
imp 727 6986
imp 6987 89
imp 6988 114
imp 6981 6989
all 6990
all 6991
all 6992
spec 741 17 1630
spec 6993 5 6994
spec 6974 672 6995
spec 6958 122 6996
spec 6928 2772 6997
mp 6899 6998 1630
= 1366 674
imp 7000 89
all 7001
imp 7002 89
= 1803 900
imp 7004 89
all 7005
imp 7006 89
= 7 2420
imp 7008 89
all 7009
imp 7010 89
+ 2425 5
= 137 7012
imp 7013 89
all 7014
imp 7015 89
imp 7016 89
imp 7011 7017
imp 7018 89
= 871 6901
imp 7020 89
all 7021
imp 7022 89
+ 6906 869
= 137 7024
imp 7025 89
all 7026
imp 7027 89
imp 7028 89
imp 7023 7029
imp 7030 89
imp 7019 7031
imp 7007 7032
imp 2566 6760
all 7034
spec 7035 137 1630
spec 7033 1 7036
spec 102 672 1630
mp 7003 7037 7038
mp 6658 7039 1630
mp 6887 6999 7040
mp 6637 6872 7041
intro 7042
mp 6640 6682 7043
intro 7044
mp 6681 1630 7045
intro 7046
gen 7047
mp 6660 6674 7048
intro 7049
dne 7050
intro 7051
mp 1005 1630 1630
intro 7053
intro 7054
mp 1007 1630 7055
intro 7056
dne 7057
mp 1005 7052 7058
intro 7059
mp 907 1630 1630
intro 7061
intro 7062
mp 1007 1630 7063
intro 7064
dne 7065
mp 907 7060 7066
intro 7067
mp 1008 1630 1630
intro 7069
intro 7070
mp 1010 1630 7071
intro 7072
dne 7073
mp 1008 7068 7074
intro 7075
mp 307 1630 1630
intro 7077
intro 7078
mp 1010 1630 7079
intro 7080
dne 7081
mp 307 7076 7082
intro 7083
mp 1011 7084 1630
mp 6643 1630 7085
intro 7086
gen 7087
mp 1013 1630 7088
intro 7089
dne 7090
mp 6636 1630 7091
intro 7092
gen 7093
mp 1016 1630 7094
intro 7095
dne 7096
intro 7097
gen 7098
gen 7099
gen 7100
mp 1079 6635 7101
intro 7102
= 5 51
= 17 51
= 673 6731
imp 7106 89
all 7107
imp 7108 89
+ 6736 137
= 122 7110
imp 7111 89
all 7112
imp 7113 89
imp 7114 89
imp 7109 7115
imp 7116 89
= 7 6731
imp 7118 89
all 7119
imp 7120 89
+ 6736 5
= 122 7122
imp 7123 89
all 7124
imp 7125 89
imp 7126 89
imp 7121 7127
imp 7128 89
= 122 1
imp 7129 7130
imp 7117 7131
= 179 1340
imp 7133 89
all 7134
imp 7135 89
+ 1345 17
= 137 7137
imp 7138 89
all 7139
imp 7140 89
imp 7141 89
imp 7136 7142
imp 7143 89
= 7 1340
imp 7145 89
all 7146
imp 7147 89
+ 1345 5
= 137 7149
imp 7150 89
all 7151
imp 7152 89
imp 7153 89
imp 7148 7154
imp 7155 89
imp 7156 114
imp 7144 7157
all 7158
= 623 573
imp 7160 89
all 7161
imp 7162 89
imp 7163 89
imp 571 7164
imp 7165 89
= 623 728
imp 7167 89
all 7168
imp 7169 89
imp 7170 89
imp 727 7171
imp 7172 89
imp 7173 114
imp 7166 7174
all 7175
all 7176
all 7177
spec 741 5 1630
spec 7178 1 7179
spec 739 0 7180
spec 7159 17 7181
spec 7132 51 7182
mp 978 7183 1630
mp 307 7184 1630
intro 7185
mp 978 1630 1630
intro 7187
intro 7188
mp 980 1630 7189
intro 7190
dne 7191
mp 978 7186 7192
intro 7193
mp 966 1630 1630
intro 7195
intro 7196
mp 980 1630 7197
intro 7198
dne 7199
mp 966 7194 7200
intro 7201
mp 981 1630 1630
intro 7203
intro 7204
mp 983 1630 7205
intro 7206
dne 7207
mp 981 7202 7208
intro 7209
mp 983 1630 7079
intro 7211
dne 7212
mp 307 7210 7213
intro 7214
mp 984 7215 1630
mp 7105 1630 7216
intro 7217
gen 7218
mp 986 1630 7219
intro 7220
dne 7221
mp 7104 1630 7222
intro 7223
gen 7224
mp 989 1630 7225
intro 7226
dne 7227
intro 7228
gen 7229
gen 7230
mp 993 7103 7231
intro 7232
imp 1017 89
all 7234
imp 7235 89
imp 945 7236
all 7237
imp 990 89
all 7239
imp 7240 89
ind 945
spec 7239 51 1630
mp 362 7243 5021
intro 7244
mp 7241 7242 7245
imp 4893 89
all 7247
imp 7248 89
* 1 17
spec 7247 7250 1630
* 122 623
s 7252
+ 7253 1
= 7254 2571
imp 7255 89
all 7256
imp 7257 89
+ 2576 7252
= 17 7259
imp 7260 89
all 7261
imp 7262 89
imp 7263 89
imp 7258 7264
imp 7265 89
imp 7266 89
imp 4882 7267
imp 7268 89
imp 7269 89
imp 307 7270
imp 7271 89
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
all 7276
imp 7277 89
imp 1067 7278
* 122 630
s 7280
+ 7281 1
= 7282 913
imp 7283 89
all 7284
imp 7285 89
+ 918 7280
= 17 7287
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
imp 7286 7292
imp 7293 89
imp 7294 89
imp 4916 7295
imp 7296 89
imp 7297 89
imp 307 7298
imp 7299 89
imp 7300 89
all 7301
imp 7302 89
imp 7303 89
all 7304
imp 7305 89
imp 1139 7306
all 7307
spec 941 17 1630
spec 7308 5 7309
spec 7279 1 7310
mp 899 7311 1630
mp 938 7251 7312
intro 7313
mp 7249 1630 7314
intro 7315
gen 7316
mp 944 1630 7317
intro 7318
dne 7319
intro 7320
gen 7321
mp 7238 7246 7322
gen 7323
mp 947 7233 7324
intro 7325
* 137 623
s 7327
+ 7328 1
= 7329 2571
imp 7330 89
all 7331
imp 7332 89
+ 2576 7327
= 17 7334
imp 7335 89
all 7336
imp 7337 89
imp 7338 89
imp 7333 7339
imp 7340 89
imp 7341 89
imp 4882 7342
imp 7343 89
imp 7344 89
imp 307 7345
imp 7346 89
imp 7347 89
all 7348
imp 7349 89
imp 7350 89
all 7351
imp 7352 89
* 327 630
s 7354
+ 7355 1
= 7356 6352
imp 7357 89
all 7358
imp 7359 89
+ 6357 7354
= 17 7361
imp 7362 89
all 7363
imp 7364 89
imp 7365 89
imp 7360 7366
imp 7367 89
imp 7368 89
imp 6350 7369
imp 7370 89
imp 7371 89
imp 307 7372
imp 7373 89
imp 7374 89
all 7375
imp 7376 89
imp 7377 89
all 7378
imp 7379 89
= 7 492
imp 7381 89
all 7382
imp 7383 89
* 1 492
+ 7385 5
= 623 7386
imp 7387 89
all 7388
imp 7389 89
imp 7390 89
imp 7384 7391
imp 7392 89
imp 7393 326
imp 6347 7394
all 7395
all 7396
imp 7397 89
imp 7368 7398
imp 7399 89
imp 7400 89
all 7401
imp 7402 89
imp 7403 89
all 7404
imp 639 326
imp 6467 7406
all 7407
all 7408
imp 7409 89
imp 6485 7410
imp 7411 89
imp 7412 89
all 7413
imp 7414 89
imp 7415 89
all 7416
imp 7417 89
* 17 137
= 834 803
imp 7420 89
all 7421
imp 7422 89
imp 7423 89
imp 800 7424
imp 7425 89
imp 7426 326
imp 794 7427
all 7428
all 7429
imp 7430 89
imp 790 7431
imp 7432 89
imp 7433 89
all 7434
imp 7435 89
imp 7436 89
all 7437
imp 7438 89
all 7439
all 7440
spec 826 5 1630
spec 7441 1 7442
spec 824 410 7443
spec 7418 7419 7444
* 623 801
s 7446
+ 7447 1
= 7448 6472
imp 7449 89
all 7450
imp 7451 89
+ 6477 7446
= 17 7453
imp 7454 89
all 7455
imp 7456 89
imp 7457 89
imp 7452 7458
imp 7459 89
imp 7460 89
imp 6470 7461
imp 7462 89
imp 7463 89
imp 307 7464
imp 7465 89
imp 7466 89
all 7467
imp 7468 89
imp 7469 89
all 7470
imp 7471 89
imp 2226 4619
all 7473
all 7474
* 630 834
s 7476
+ 7477 1
= 7478 2234
imp 7479 89
all 7480
imp 7481 89
+ 2239 7476
= 17 7483
imp 7484 89
all 7485
imp 7486 89
imp 7487 89
imp 7482 7488
imp 7489 89
imp 7490 89
imp 7475 7491
imp 7492 89
imp 7493 89
imp 307 7494
imp 7495 89
imp 7496 89
all 7497
imp 7498 89
imp 7499 89
all 7500
imp 7501 89
= 122 300
imp 7503 89
all 7504
imp 7505 89
imp 7506 89
imp 298 7507
imp 7508 89
= 327 4531
imp 7510 89
all 7511
imp 7512 89
imp 7513 89
imp 4530 7514
imp 7515 89
imp 6667 7516
imp 6467 7517
all 7518
all 7519
= 122 7453
imp 7521 89
all 7522
imp 7523 89
imp 7524 89
imp 7452 7525
imp 7526 89
imp 7527 89
imp 7520 7528
imp 7529 89
imp 7530 89
imp 7509 7531
imp 7532 89
imp 7533 89
all 7534
imp 7535 89
spec 7500 5 1630
spec 7534 1 1630
= 226 1866
imp 7539 89
all 7540
imp 7541 89
s 2741
= 7 7543
imp 7544 89
all 7545
imp 7546 89
* 1 7543
+ 7548 5
= 327 7549
imp 7550 89
all 7551
imp 7552 89
imp 7553 89
imp 7547 7554
imp 7555 89
imp 7556 7129
imp 7542 7557
spec 7396 0 1630
spec 7558 51 7559
spec 367 327 1630
mp 4310 7560 7561
mp 1353 7562 1630
mp 307 1630 7563
= 5 630
imp 7565 89
* 331 327
s 7567
= 1112 7568
imp 7569 89
all 7570
imp 7571 89
* 1 7568
+ 7573 1110
= 623 7574
imp 7575 89
all 7576
imp 7577 89
imp 7578 89
imp 7572 7579
imp 7580 89
+ 331 1
= 7582 1804
imp 7583 89
all 7584
imp 7585 89
+ 3387 1
= 7587 1881
imp 7588 89
all 7589
imp 7590 89
* 3387 623
s 7592
= 7 7593
imp 7594 89
all 7595
imp 7596 89
* 1 7593
+ 7598 5
= 630 7599
imp 7600 89
all 7601
imp 7602 89
imp 7603 89
imp 7597 7604
imp 7605 89
imp 7606 3402
imp 7591 7607
* 1 801
imp 810 7393
imp 2226 7610
all 7611
spec 7612 6 1630
spec 7608 7609 7613
= 7587 6
imp 7615 89
all 7616
imp 7617 89
imp 6837 7618
spec 185 6 1630
spec 7619 630 7620
mp 1190 7621 1630
mp 7586 7614 7622
* 410 623
s 7624
= 7 7625
imp 7626 89
all 7627
imp 7628 89
* 1 7625
+ 7630 5
= 630 7631
imp 7632 89
all 7633
imp 7634 89
imp 7635 89
imp 7629 7636
imp 7637 89
= 4526 7593
imp 7639 89
all 7640
imp 7641 89
+ 7598 4524
= 630 7643
imp 7644 89
all 7645
imp 7646 89
imp 7647 89
imp 7642 7648
imp 7649 89
imp 7638 7650
imp 3912 7651
* 331 630
s 7653
= 4606 7654
imp 7655 89
all 7656
imp 7657 89
* 1 7654
+ 7659 4604
= 801 7660
imp 7661 89
all 7662
imp 7663 89
imp 7664 89
imp 7658 7665
imp 7666 89
imp 810 7667
imp 2058 7668
all 7669
spec 7670 5 1630
spec 7652 1 7671
mp 1190 7672 1630
all 7612
imp 2263 844
all 7675
all 7676
= 776 1881
imp 7678 89
all 7679
imp 7680 89
imp 735 7638
imp 7681 7682
imp 7677 7683
* 178 834
s 7685
= 7 7686
imp 7687 89
all 7688
imp 7689 89
* 1 7686
+ 7691 5
= 1367 7692
imp 7693 89
all 7694
imp 7695 89
imp 7696 89
imp 7690 7697
imp 7698 89
imp 7699 810
imp 2378 7700
all 7701
all 7702
imp 7393 810
imp 2226 7704
imp 7703 7705
all 7706
* 178 1367
s 7708
= 7 7709
imp 7710 89
all 7711
imp 7712 89
* 1 7709
+ 7714 5
= 1433 7715
imp 7716 89
all 7717
imp 7718 89
imp 7719 89
imp 7713 7720
imp 7721 89
imp 7722 843
imp 622 7723
all 7724
all 7725
imp 639 843
imp 851 7727
imp 7726 7728
all 7729
all 7730
* 178 1433
s 7732
= 7 7733
imp 7734 89
all 7735
imp 7736 89
* 1 7733
+ 7738 5
= 1448 7739
imp 7740 89
all 7741
imp 7742 89
imp 7743 89
imp 7737 7744
imp 7745 89
= 1367 632
imp 7747 89
all 7748
imp 7749 89
imp 7750 89
imp 629 7751
imp 7752 89
imp 7746 7753
imp 622 7754
all 7755
all 7756
= 801 754
imp 7758 89
all 7759
imp 7760 89
imp 7761 89
imp 752 7762
imp 7763 89
imp 7764 7699
imp 851 7765
imp 7757 7766
all 7767
all 7768
all 7769
* 178 1448
s 7771
= 7 7772
imp 7773 89
all 7774
imp 7775 89
* 1 7772
+ 7777 5
= 1561 7778
imp 7779 89
all 7780
imp 7781 89
imp 7782 89
imp 7776 7783
imp 7784 89
imp 7785 639
imp 622 7786
all 7787
all 7788
imp 858 7722
imp 851 7790
imp 7789 7791
all 7792
all 7793
all 7794
all 7795
= 2049 836
imp 7797 89
all 7798
imp 7799 89
imp 7800 89
imp 833 7801
imp 7802 89
imp 7803 639
imp 622 7804
all 7805
all 7806
= 1448 632
imp 7808 89
all 7809
imp 7810 89
imp 7811 89
imp 629 7812
imp 7813 89
imp 858 7814
imp 851 7815
imp 7807 7816
all 7817
all 7818
all 7819
all 7820
all 7821
spec 867 327 1630
spec 7822 137 7823
spec 7796 122 7824
spec 7770 17 7825
spec 7731 1866 7826
spec 7707 5 7827
spec 7684 1 7828
mp 7674 7829 1630
mp 6347 7830 1630
mp 326 7831 1630
mp 7393 7673 7832
mp 7581 7623 7833
intro 7834
= 25 801
imp 7836 89
all 7837
imp 7838 89
imp 6324 89
imp 7840 6837
imp 131 7841
spec 220 5 1630
spec 7842 630 7843
= 776 6
imp 7845 89
all 7846
imp 7847 89
imp 7848 131
spec 390 5 1630
spec 7849 630 7850
mp 6347 7851 1630
mp 7839 7844 7852
mp 7566 7853 1630
mp 1190 7835 7854
mp 1124 1630 7855
intro 7856
* 17 1367
s 7858
+ 7859 1
s 6
* 7861 137
s 7862
= 7860 7863
imp 7864 89
all 7865
imp 7866 89
* 1 7863
+ 7868 7858
= 327 7869
imp 7870 89
all 7871
imp 7872 89
imp 7873 89
imp 7867 7874
imp 7875 89
subst 3456 5 630 1630 4962
* 1882 137
s 7878
= 4526 7879
imp 7880 89
all 7881
imp 7882 89
* 1 7879
+ 7884 4524
= 327 7885
imp 7886 89
all 7887
imp 7888 89
imp 7889 89
imp 7883 7890
imp 7891 89
= 7 2170
imp 7893 89
all 7894
imp 7895 89
+ 2175 5
= 137 7897
imp 7898 89
all 7899
imp 7900 89
imp 7901 89
imp 7896 7902
imp 7903 89
= 2823 2170
imp 7905 89
all 7906
imp 7907 89
+ 2175 630
= 137 7909
imp 7910 89
all 7911
imp 7912 89
imp 7913 89
imp 7908 7914
imp 7915 89
+ 1804 1
* 1881 137
s 7918
= 7917 7919
imp 7920 89
all 7921
imp 7922 89
* 1 7919
+ 7924 801
= 327 7925
imp 7926 89
all 7927
imp 7928 89
imp 7929 89
imp 7923 7930
imp 7931 89
= 7 7919
imp 7933 89
all 7934
imp 7935 89
+ 7924 5
= 327 7937
imp 7938 89
all 7939
imp 7940 89
imp 7941 89
imp 7936 7942
imp 7943 89
= 630 1
imp 7944 7945
imp 7932 7946
* 1778 327
s 7948
= 179 7949
imp 7950 89
all 7951
imp 7952 89
* 1 7949
+ 7954 17
= 623 7955
imp 7956 89
all 7957
imp 7958 89
imp 7959 89
imp 7953 7960
imp 7961 89
= 7 7949
imp 7963 89
all 7964
imp 7965 89
+ 7954 5
= 623 7967
imp 7968 89
all 7969
imp 7970 89
imp 7971 89
imp 7966 7972
imp 7973 89
imp 7974 114
imp 7962 7975
all 7976
= 179 7625
imp 7978 89
all 7979
imp 7980 89
+ 7630 17
= 630 7982
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
imp 7981 7987
imp 7988 89
imp 7638 114
imp 7989 7990
all 7991
all 7992
= 801 573
imp 7994 89
all 7995
imp 7996 89
imp 7997 89
imp 571 7998
imp 7999 89
= 801 728
imp 8001 89
all 8002
imp 8003 89
imp 8004 89
imp 727 8005
imp 8006 89
imp 8007 114
imp 8000 8008
all 8009
all 8010
all 8011
spec 741 122 1630
spec 8012 17 8013
spec 7993 630 8014
spec 7977 623 8015
spec 7947 1 8016
* 1804 327
s 8018
= 2823 8019
imp 8020 89
all 8021
imp 8022 89
* 1 8019
+ 8024 630
= 623 8025
imp 8026 89
all 8027
imp 8028 89
imp 8029 89
imp 8023 8030
imp 8031 89
= 7917 1804
imp 8033 89
all 8034
imp 8035 89
+ 1881 1
= 8037 1881
imp 8038 89
all 8039
imp 8040 89
* 1881 623
s 8042
= 7 8043
imp 8044 89
all 8045
imp 8046 89
* 1 8043
+ 8048 5
= 630 8049
imp 8050 89
all 8051
imp 8052 89
imp 8053 89
imp 8047 8054
imp 8055 89
imp 8056 7944
imp 8041 8057
spec 7612 630 1630
spec 8058 623 8059
spec 102 1866 1630
mp 8036 8060 8061
mp 8032 8062 1630
mp 7916 8017 8063
= 179 536
imp 8065 89
all 8066
imp 8067 89
* 1 536
+ 8069 17
= 327 8070
imp 8071 89
all 8072
imp 8073 89
imp 8074 89
imp 8068 8075
imp 8076 89
subst 8077 5 630 1630 1630
mp 7904 8064 8078
subst 7892 623 1 8079 1630
subst 7876 630 5 7877 8080
mp 1124 1630 8081
intro 8082
mp 7566 7857 8083
intro 8084
dne 8085
intro 8086
intro 8087
gen 8088
gen 8089
mp 6350 1630 8090
mp 7368 8091 1630
intro 8092
mp 7371 7564 8093
intro 8094
mp 7374 7538 8095
intro 8096
mp 7536 7537 8097
intro 8098
intro 8099
mp 7397 1630 1630
intro 8101
intro 8102
mp 7399 1630 8103
intro 8104
dne 8105
mp 7397 8100 8106
intro 8107
mp 7368 1630 1630
intro 8109
intro 8110
mp 7399 1630 8111
intro 8112
dne 8113
mp 7368 8108 8114
intro 8115
mp 7400 8116 1630
mp 7502 1630 8117
intro 8118
gen 8119
mp 7402 1630 8120
intro 8121
dne 8122
mp 7472 1630 8123
intro 8124
gen 8125
mp 7405 7445 8126
intro 8127
dne 8128
intro 8129
mp 790 1630 1630
intro 8131
intro 8132
mp 889 1630 8133
intro 8134
dne 8135
mp 790 8130 8136
intro 8137
mp 887 1630 1630
intro 8139
intro 8140
mp 889 1630 8141
intro 8142
dne 8143
mp 887 8138 8144
intro 8145
mp 890 1630 1630
intro 8147
intro 8148
mp 892 1630 8149
intro 8150
dne 8151
mp 890 8146 8152
intro 8153
mp 892 1630 7079
intro 8155
dne 8156
mp 307 8154 8157
intro 8158
mp 893 8159 1630
mp 7380 1630 8160
intro 8161
gen 8162
mp 895 1630 8163
intro 8164
dne 8165
mp 7353 1630 8166
intro 8167
gen 8168
mp 898 1630 8169
intro 8170
dne 8171
intro 8172
gen 8173
gen 8174
gen 8175
mp 942 7326 8176
intro 8177
* 410 630
s 8179
= 7 8180
imp 8181 89
all 8182
imp 8183 89
* 1 8180
+ 8185 5
= 801 8186
imp 8187 89
all 8188
imp 8189 89
imp 8190 89
imp 8184 8191
imp 8192 89
imp 8193 89
all 8194
imp 843 89
all 8196
imp 8197 89
= 1367 319
imp 8199 89
all 8200
imp 8201 89
imp 8202 89
imp 317 8203
imp 8204 89
imp 8205 89
all 8206
imp 8207 89
all 8208
spec 447 623 1630
spec 8209 327 8210
spec 8198 5 8211
= 179 8180
imp 8213 89
all 8214
imp 8215 89
+ 8185 17
= 801 8217
imp 8218 89
all 8219
imp 8220 89
imp 8221 89
imp 8216 8222
imp 8223 89
* 672 801
s 8225
= 7 8226
imp 8227 89
all 8228
imp 8229 89
* 1 8226
+ 8231 5
= 834 8232
imp 8233 89
all 8234
imp 8235 89
imp 8236 89
imp 8230 8237
imp 8238 89
* 672 623
s 8240
= 179 8241
imp 8242 89
all 8243
imp 8244 89
* 1 8241
+ 8246 17
= 630 8247
imp 8248 89
all 8249
imp 8250 89
imp 8251 89
imp 8245 8252
imp 8253 89
= 7 8241
imp 8255 89
all 8256
imp 8257 89
+ 8246 5
= 630 8259
imp 8260 89
all 8261
imp 8262 89
imp 8263 89
imp 8258 8264
imp 8265 89
imp 8266 114
imp 8254 8267
* 674 630
s 8269
= 179 8270
imp 8271 89
all 8272
imp 8273 89
* 1 8270
+ 8275 17
= 801 8276
imp 8277 89
all 8278
imp 8279 89
imp 8280 89
imp 8274 8281
imp 8282 89
= 7 8270
imp 8284 89
all 8285
imp 8286 89
+ 8275 5
= 801 8288
imp 8289 89
all 8290
imp 8291 89
imp 8292 89
imp 8287 8293
imp 8294 89
imp 8295 114
imp 8283 8296
all 8297
* 410 801
s 8299
= 179 8300
imp 8301 89
all 8302
imp 8303 89
* 1 8300
+ 8305 17
= 834 8306
imp 8307 89
all 8308
imp 8309 89
imp 8310 89
imp 8304 8311
imp 8312 89
= 7 8300
imp 8314 89
all 8315
imp 8316 89
+ 8305 5
= 834 8318
imp 8319 89
all 8320
imp 8321 89
imp 8322 89
imp 8317 8323
imp 8324 89
imp 8325 114
imp 8313 8326
all 8327
all 8328
= 1367 573
imp 8330 89
all 8331
imp 8332 89
imp 8333 89
imp 571 8334
imp 8335 89
= 1367 728
imp 8337 89
all 8338
imp 8339 89
imp 8340 89
imp 727 8341
imp 8342 89
imp 8343 114
imp 8336 8344
all 8345
all 8346
all 8347
spec 741 327 1630
spec 8348 137 8349
spec 8329 17 8350
spec 8298 1 8351
spec 8268 5 8352
= 776 137
imp 8354 89
all 8355
imp 8356 89
= 673 327
imp 8358 89
all 8359
imp 8360 89
imp 8239 8266
imp 8361 8362
imp 794 7700
all 8364
spec 8365 17 1630
spec 8363 1 8366
mp 8357 8367 1630
mp 8193 8368 1630
mp 6787 8353 8369
mp 6970 8370 1630
subst 8239 1 5 8371 1630
mp 8224 1630 8372
intro 8373
gen 8374
mp 8195 8212 8375
intro 8376
dne 8377
intro 8378
intro 8379
intro 8380
gen 8381
gen 8382
gen 8383
gen 8384
gen 8385
gen 8386
gen 8387
mp 868 8178 8388
intro 8389
imp 475 255
imp 230 8391
all 8392
+ 327 17
+ 8394 1
= 8395 5
imp 8396 89
all 8397
imp 8398 89
imp 8399 89
imp 8393 8400
imp 8401 89
imp 8402 89
imp 230 8403
imp 8404 89
imp 8405 89
all 8406
+ 623 122
+ 8408 1
= 8409 5
imp 8410 89
all 8411
imp 8412 89
imp 8413 89
imp 398 8414
imp 8415 89
imp 8416 89
imp 230 8417
imp 8418 89
imp 8419 89
all 8420
imp 8421 89
spec 408 123 1630
spec 8422 5 8423
imp 843 326
imp 1021 8425
all 8426
all 8427
imp 8428 89
imp 1091 8429
imp 8430 89
imp 8431 89
all 8432
imp 8433 89
imp 8434 89
all 8435
imp 8436 89
imp 810 761
imp 794 8438
all 8439
all 8440
imp 8441 89
all 8442
= 2748 5
imp 8444 89
all 8445
imp 8446 89
= 8 327
imp 8448 89
all 8449
imp 8450 89
imp 8451 255
imp 230 8452
all 8453
= 3899 5
imp 8455 89
all 8456
imp 8457 89
imp 843 761
imp 1021 8459
all 8460
all 8461
imp 8462 89
all 8463
imp 8464 89
imp 8458 8465
imp 8454 8466
imp 230 8467
= 4678 5
imp 8469 89
all 8470
imp 8471 89
imp 7699 761
imp 622 8473
all 8474
all 8475
imp 8476 89
all 8477
imp 8478 89
imp 8472 8479
imp 398 8480
imp 230 8481
all 8482
= 1433 632
imp 8484 89
all 8485
imp 8486 89
imp 8487 89
imp 629 8488
imp 8489 89
imp 8490 761
imp 622 8491
all 8492
all 8493
imp 8494 89
all 8495
imp 8496 89
imp 6833 8497
imp 398 8498
imp 230 8499
all 8500
all 8501
spec 774 137 1630
spec 8502 122 8503
spec 8483 17 8504
spec 8468 1 8505
mp 230 8506 1630
mp 8393 8507 1630
= 2748 8394
imp 8509 89
all 8510
imp 8511 89
= 3899 8408
imp 8513 89
all 8514
imp 8515 89
imp 8413 8458
imp 8516 8517
= 4678 17
imp 8519 89
all 8520
imp 8521 89
imp 118 8472
imp 8522 8523
all 8524
spec 135 137 1630
spec 8525 1745 8526
spec 8518 1 8527
= 1745 1745
spec 8510 5 1630
refl 1745
law 8531
mp 8529 8530 8532
intro 8533
mp 8512 8528 8534
mp 8399 8535 1630
mp 8447 8508 8536
= 1366 1195
imp 8538 89
all 8539
imp 8540 89
+ 1200 327
= 17 8542
imp 8543 89
all 8544
imp 8545 89
imp 8546 89
imp 8541 8547
imp 8548 89
imp 7699 326
imp 1190 8550
all 8551
all 8552
imp 8553 89
imp 8549 8554
imp 8555 89
imp 8556 89
all 8557
imp 8558 89
imp 8559 89
all 8560
imp 8561 89
= 673 1488
imp 8563 89
all 8564
imp 8565 89
+ 1493 137
= 5 8567
imp 8568 89
all 8569
imp 8570 89
imp 8571 89
imp 8566 8572
imp 8573 89
= 137 7386
imp 8575 89
all 8576
imp 8577 89
imp 8578 89
imp 7384 8579
imp 8580 89
= 122 7386
imp 8582 89
all 8583
imp 8584 89
imp 8585 89
imp 7384 8586
imp 8587 89
imp 8581 8588
imp 1021 8589
all 8590
all 8591
imp 8592 89
imp 8574 8593
imp 8594 89
imp 8595 89
all 8596
imp 8451 527
imp 230 8598
all 8599
= 8 623
imp 8601 89
all 8602
imp 8603 89
imp 8604 608
imp 230 8605
all 8606
* 900 137
s 8608
= 179 8609
imp 8610 89
all 8611
imp 8612 89
* 1 8609
+ 8614 17
= 5 8615
imp 8616 89
all 8617
imp 8618 89
imp 8619 89
imp 8613 8620
imp 8621 89
= 327 632
imp 8623 89
all 8624
imp 8625 89
imp 8626 89
imp 629 8627
imp 8628 89
imp 8629 646
imp 1190 8630
all 8631
all 8632
imp 8633 89
imp 8622 8634
imp 8635 89
imp 8636 89
all 8637
imp 8638 89
imp 395 8639
imp 8607 8640
imp 604 8641
imp 395 479
imp 230 8643
all 8644
= 5 6963
imp 8646 89
all 8647
imp 8648 89
imp 8649 89
imp 6962 8650
imp 8651 89
= 623 803
imp 8653 89
all 8654
imp 8655 89
imp 8656 89
imp 800 8657
imp 8658 89
= 122 803
imp 8660 89
all 8661
imp 8662 89
imp 8663 89
imp 800 8664
imp 8665 89
imp 8659 8666
imp 622 8667
all 8668
all 8669
imp 8670 89
imp 8652 8671
imp 8672 89
imp 8673 89
all 8674
imp 8675 89
imp 475 8676
imp 8645 8677
imp 471 8678
all 8679
spec 662 1 1630
spec 661 5 8681
spec 8680 122 8682
spec 8642 17 8683
mp 372 8684 1630
mp 8600 8685 1630
= 8409 17
imp 8687 89
all 8688
imp 8689 89
= 123 8408
imp 8691 89
all 8692
imp 8693 89
+ 630 137
= 138 8695
imp 8696 89
all 8697
imp 8698 89
+ 8695 1
= 8700 5
imp 8701 89
all 8702
imp 8703 89
imp 8704 746
imp 8699 8705
= 2748 17
imp 8707 89
all 8708
imp 8709 89
imp 118 8447
imp 8710 8711
all 8712
spec 135 17 1630
spec 8713 8394 8714
spec 8706 5 8715
+ 17 327
= 8717 8394
spec 8692 327 1630
spec 4187 327 4188
mp 8718 8719 8720
intro 8721
mp 8694 8716 8722
mp 8690 8723 1630
mp 127 8686 8724
= 1803 4544
imp 8726 89
all 8727
imp 8728 89
+ 4549 623
= 17 8730
imp 8731 89
all 8732
imp 8733 89
imp 8734 89
imp 8729 8735
imp 8736 89
imp 7722 326
imp 4523 8738
all 8739
all 8740
imp 8741 89
imp 8737 8742
imp 8743 89
imp 8744 89
all 8745
imp 8746 89
imp 8747 89
all 8748
imp 8749 89
spec 8748 1 1630
imp 843 8588
imp 1021 8752
all 8753
all 8754
imp 8755 89
imp 8574 8756
imp 8757 89
spec 8557 17 1630
mp 8574 1630 1630
= 327 7631
imp 8761 89
all 8762
imp 8763 89
imp 8764 89
imp 7629 8765
imp 8766 89
= 137 7631
imp 8768 89
all 8769
imp 8770 89
imp 8771 89
imp 7629 8772
imp 8773 89
imp 8767 8774
imp 3752 8775
= 327 803
imp 8777 89
all 8778
imp 8779 89
imp 8780 89
imp 800 8781
imp 8782 89
imp 8659 8783
imp 4523 8784
all 8785
spec 8786 5 1630
spec 8776 1 8787
mp 1021 8788 1630
* 410 834
s 8790
= 7 8791
imp 8792 89
all 8793
imp 8794 89
* 1 8791
+ 8796 5
= 1367 8797
imp 8798 89
all 8799
imp 8800 89
imp 8801 89
imp 8795 8802
imp 8803 89
imp 8804 8767
imp 3752 8805
imp 7722 8659
imp 4523 8807
all 8808
spec 8809 5 1630
spec 8806 1 8810
mp 1021 8811 1630
mp 843 8812 1630
mp 8581 8789 8813
intro 8814
intro 8815
gen 8816
gen 8817
mp 8755 8760 8818
intro 8819
mp 8758 8759 8820
intro 8821
mp 8559 8751 8822
intro 8823
intro 8824
mp 8592 1630 1630
intro 8826
intro 8827
mp 8594 1630 8828
intro 8829
dne 8830
mp 8592 8825 8831
intro 8832
intro 8760
intro 8834
mp 8594 1630 8835
intro 8836
dne 8837
mp 8574 8833 8838
intro 8839
mp 8595 8840 1630
mp 8750 1630 8841
intro 8842
gen 8843
mp 8597 8725 8844
intro 8845
dne 8846
mp 8562 1630 8847
intro 8848
gen 8849
mp 8443 8537 8850
intro 8851
dne 8852
intro 8853
mp 8399 1630 1630
intro 8855
intro 8856
mp 8401 1630 8857
intro 8858
dne 8859
mp 8399 8854 8860
intro 8861
mp 8393 1630 1630
intro 8863
intro 8864
mp 8401 1630 8865
intro 8866
dne 8867
mp 8393 8862 8868
intro 8869
mp 8402 1630 1630
intro 8871
intro 8872
mp 8404 1630 8873
intro 8874
dne 8875
mp 8402 8870 8876
intro 8877
mp 230 1630 1630
intro 8879
intro 8880
mp 8404 1630 8881
intro 8882
dne 8883
mp 230 8878 8884
intro 8885
mp 8405 8886 1630
mp 8437 1630 8887
intro 8888
gen 8889
mp 8407 8424 8890
intro 8891
dne 8892
gen 8893
gen 8894
gen 8895
gen 8896
mp 827 8390 8897
intro 8898
= 179 137
imp 8900 89
all 8901
imp 8902 89
imp 810 8588
imp 8903 8904
all 8905
all 8906
imp 8907 89
all 8908
imp 8909 89
imp 395 8910
all 8911
= 25 17
imp 8913 89
all 8914
imp 8915 89
spec 8911 5 1630
spec 102 5 1630
mp 8916 8917 8918
intro 8919
= 179 672
imp 8921 89
all 8922
imp 8923 89
imp 8924 8904
all 8925
all 8926
imp 8927 89
all 8928
imp 8929 89
imp 534 8930
imp 8911 8931
all 8932
= 2 17
imp 8934 89
all 8935
imp 8936 89
imp 311 762
all 8938
all 8939
imp 8940 89
all 8941
imp 8942 89
imp 8937 8943
ind 8911
= 0 319
imp 8946 89
all 8947
imp 8948 89
imp 8949 89
imp 317 8950
imp 8951 89
imp 7393 8952
imp 311 8953
all 8954
all 8955
spec 8941 0 1630
= 179 17
imp 8958 89
all 8959
imp 8960 89
spec 191 5 1630
= 776 0
imp 8963 89
all 8964
imp 8965 89
imp 107 6837
imp 8966 8967
spec 6850 0 6851
spec 8968 5 8969
mp 311 8970 1630
spec 107 5 1630
mp 8937 8971 8972
mp 8961 8962 8973
intro 8974
dne 8975
intro 8976
intro 8977
gen 8978
gen 8979
mp 8956 8957 8980
intro 8981
intro 8982
mp 8944 8945 8983
mp 395 1630 1630
= 179 674
imp 8986 89
all 8987
imp 8988 89
imp 843 646
imp 8989 8990
all 8991
all 8992
imp 8993 89
all 8994
imp 8995 89
imp 7638 89
all 8997
imp 810 89
all 8999
imp 9000 89
= 834 319
imp 9002 89
all 9003
imp 9004 89
imp 9005 89
imp 317 9006
imp 9007 89
imp 9008 89
all 9009
imp 9010 89
all 9011
spec 447 327 1630
spec 9012 137 9013
spec 9001 5 9014
imp 7699 8666
imp 904 9016
all 9017
all 9018
imp 9019 89
all 9020
imp 9021 89
* 672 327
s 9023
= 179 9024
imp 9025 89
all 9026
imp 9027 89
* 1 9024
+ 9029 17
= 5 9030
imp 9031 89
all 9032
imp 9033 89
imp 9034 89
imp 9028 9035
imp 9036 89
imp 8783 8666
imp 794 9038
all 9039
all 9040
imp 9041 89
imp 9037 9042
imp 9043 89
imp 9044 89
all 9045
imp 8451 4037
imp 230 9047
all 9048
= 179 1388
imp 9050 89
all 9051
imp 9052 89
+ 1393 17
= 5 9054
imp 9055 89
all 9056
imp 9057 89
imp 9058 89
imp 9053 9059
imp 9060 89
= 623 836
imp 9062 89
all 9063
imp 9064 89
imp 9065 89
imp 833 9066
imp 9067 89
= 122 836
imp 9069 89
all 9070
imp 9071 89
imp 9072 89
imp 833 9073
imp 9074 89
imp 9068 9075
imp 1021 9076
all 9077
all 9078
imp 9079 89
imp 9061 9080
imp 9081 89
imp 9082 89
all 9083
imp 9084 89
imp 8451 9085
imp 9049 9086
imp 1286 9087
= 59 630
imp 9089 89
all 9090
imp 9091 89
imp 395 9092
imp 230 9093
all 9094
= 5 8217
imp 9096 89
all 9097
imp 9098 89
imp 9099 89
imp 8216 9100
imp 9101 89
= 630 7692
imp 9103 89
all 9104
imp 9105 89
imp 9106 89
imp 7690 9107
imp 9108 89
= 122 7692
imp 9110 89
all 9111
imp 9112 89
imp 9113 89
imp 7690 9114
imp 9115 89
imp 9109 9116
imp 622 9117
all 9118
all 9119
imp 9120 89
imp 9102 9121
imp 9122 89
imp 9123 89
all 9124
imp 9125 89
imp 8604 9126
imp 9095 9127
imp 3344 9128
all 9129
= 801 632
imp 9131 89
all 9132
imp 9133 89
imp 9134 89
imp 629 9135
imp 9136 89
imp 9137 646
imp 622 9138
all 9139
all 9140
imp 9141 89
imp 618 9142
imp 9143 89
imp 9144 89
all 9145
imp 9146 89
imp 395 9147
imp 611 9148
imp 604 9149
all 9150
all 9151
spec 662 5 1630
spec 9152 122 9153
spec 9130 17 9154
spec 9088 1 9155
mp 471 9156 1630
= 8 630
imp 9158 89
all 9159
imp 9160 89
imp 9161 4037
imp 230 9162
spec 9163 1 1630
mp 230 9164 1630
= 138 623
imp 9166 89
all 9167
imp 9168 89
= 25 327
imp 9170 89
all 9171
imp 9172 89
imp 8447 118
imp 9173 9174
spec 135 1 1630
spec 134 122 9176
spec 9175 327 9177
mp 475 9178 1630
mp 9169 9179 1630
mp 8604 9165 9180
intro 9181
intro 9182
gen 9183
mp 482 9157 9184
= 4678 137
imp 9186 89
all 9187
imp 9188 89
imp 6833 118
imp 7839 9190
spec 134 623 9176
spec 9191 122 9192
* 672 630
s 9194
= 7 9195
imp 9196 89
all 9197
imp 9198 89
* 1 9195
+ 9200 5
= 801 9201
imp 9202 89
all 9203
imp 9204 89
imp 9205 89
imp 9199 9206
imp 9207 89
= 8 801
imp 9209 89
all 9210
imp 9211 89
imp 9208 9212
= 8 834
imp 9214 89
all 9215
imp 9216 89
imp 843 9217
all 9218
= 8 1367
imp 9220 89
all 9221
imp 9222 89
imp 8205 9223
all 9224
all 9225
spec 667 623 1630
spec 9226 327 9227
spec 9219 17 9228
spec 9213 1 9229
mp 7638 9230 1630
mp 9161 9193 9231
mp 9189 9232 1630
mp 475 9185 9233
imp 7722 9075
imp 2566 9235
all 9236
all 9237
imp 9238 89
all 9239
imp 9240 89
spec 9239 1 1630
= 5 327
imp 9243 89
= 623 8318
imp 9245 89
all 9246
imp 9247 89
imp 9248 89
imp 8317 9249
imp 9250 89
= 137 8318
imp 9252 89
all 9253
imp 9254 89
imp 9255 89
imp 8317 9256
imp 9257 89
imp 9251 9258
imp 3492 9259
= 327 7692
imp 9261 89
all 9262
imp 9263 89
imp 9264 89
imp 7690 9265
imp 9266 89
imp 9109 9267
imp 1190 9268
all 9269
spec 9270 5 1630
spec 9260 1 9271
mp 794 9272 1630
* 410 1367
s 9274
= 7 9275
imp 9276 89
all 9277
imp 9278 89
* 1 9275
+ 9280 5
= 1433 9281
imp 9282 89
all 9283
imp 9284 89
imp 9285 89
imp 9279 9286
imp 9287 89
imp 9288 9251
imp 3492 9289
imp 7746 9109
imp 1190 9291
all 9292
spec 9293 5 1630
spec 9290 1 9294
mp 794 9295 1630
mp 7699 9296 1630
mp 8783 9273 9297
intro 9298
= 25 623
imp 9300 89
all 9301
imp 9302 89
spec 7842 327 7843
spec 7849 327 7850
mp 904 9305 1630
mp 9303 9304 9306
mp 9244 9307 1630
mp 794 9299 9308
mp 8666 1630 9309
intro 9310
* 6 801
s 9312
= 179 9313
imp 9314 89
all 9315
imp 9316 89
* 1 9313
+ 9318 17
= 137 9319
imp 9320 89
all 9321
imp 9322 89
imp 9323 89
imp 9317 9324
imp 9325 89
subst 3456 5 327 1630 4962
* 900 834
s 9328
= 7 9329
imp 9330 89
all 9331
imp 9332 89
* 1 9329
+ 9334 5
= 1367 9335
imp 9336 89
all 9337
imp 9338 89
imp 9339 89
imp 9333 9340
imp 9341 89
* 1866 801
s 9343
= 7 9344
imp 9345 89
all 9346
imp 9347 89
* 1 9344
+ 9349 5
= 137 9350
imp 9351 89
all 9352
imp 9353 89
imp 9354 89
imp 9348 9355
imp 9356 89
= 673 9329
imp 9358 89
all 9359
imp 9360 89
+ 9334 137
= 1367 9362
imp 9363 89
all 9364
imp 9365 89
imp 9366 89
imp 9361 9367
imp 9368 89
* 1866 1367
s 9370
= 1366 9371
imp 9372 89
all 9373
imp 9374 89
* 1 9371
+ 9376 327
= 1433 9377
imp 9378 89
all 9379
imp 9380 89
imp 9381 89
imp 9375 9382
imp 9383 89
= 7 9371
imp 9385 89
all 9386
imp 9387 89
+ 9376 5
= 1433 9389
imp 9390 89
all 9391
imp 9392 89
imp 9393 89
imp 9388 9394
imp 9395 89
imp 9396 4181
imp 9384 9397
* 1804 1433
s 9399
= 179 9400
imp 9401 89
all 9402
imp 9403 89
* 1 9400
+ 9405 17
= 1448 9406
imp 9407 89
all 9408
imp 9409 89
imp 9410 89
imp 9404 9411
imp 9412 89
= 7 9400
imp 9414 89
all 9415
imp 9416 89
+ 9405 5
= 1448 9418
imp 9419 89
all 9420
imp 9421 89
imp 9422 89
imp 9417 9423
imp 9424 89
imp 9425 114
imp 9413 9426
all 9427
* 410 1448
s 9429
= 179 9430
imp 9431 89
all 9432
imp 9433 89
* 1 9430
+ 9435 17
= 1561 9436
imp 9437 89
all 9438
imp 9439 89
imp 9440 89
imp 9434 9441
imp 9442 89
= 7 9430
imp 9444 89
all 9445
imp 9446 89
+ 9435 5
= 1561 9448
imp 9449 89
all 9450
imp 9451 89
imp 9452 89
imp 9447 9453
imp 9454 89
imp 9455 114
imp 9443 9456
all 9457
all 9458
= 2049 573
imp 9460 89
all 9461
imp 9462 89
imp 9463 89
imp 571 9464
imp 9465 89
= 2049 728
imp 9467 89
all 9468
imp 9469 89
imp 9470 89
imp 727 9471
imp 9472 89
imp 9473 114
imp 9466 9474
all 9475
all 9476
all 9477
spec 741 834 1630
spec 9478 801 9479
spec 9459 327 9480
spec 9428 122 9481
spec 9398 1 9482
mp 9369 9483 1630
mp 9342 9484 1630
subst 9357 122 1 9485 1630
intro 9486
* 6 1367
s 9488
= 179 9489
imp 9490 89
all 9491
imp 9492 89
* 1 9489
+ 9494 17
= 1433 9495
imp 9496 89
all 9497
imp 9498 89
imp 9499 89
imp 9493 9500
imp 9501 89
= 1 623
refl 327
law 9504
subst 9503 327 5 9327 9505
subst 9502 5 327 9506 1630
mp 9342 9487 9507
subst 9326 327 5 9327 9508
mp 8666 1630 9509
intro 9510
mp 9244 9311 9511
intro 9512
dne 9513
intro 9514
intro 9515
gen 9516
gen 9517
mp 9019 9242 9518
intro 9519
intro 9520
mp 9041 1630 1630
intro 9522
intro 9523
mp 9043 1630 9524
intro 9525
dne 9526
mp 9041 9521 9527
intro 9528
mp 9037 1630 1630
intro 9530
intro 9531
mp 9043 1630 9532
intro 9533
dne 9534
mp 9037 9529 9535
intro 9536
mp 9044 9537 1630
mp 9241 1630 9538
intro 9539
gen 9540
mp 9046 9234 9541
intro 9542
dne 9543
mp 9022 1630 9544
intro 9545
gen 9546
mp 8998 9015 9547
intro 9548
dne 9549
mp 8996 1630 9550
intro 9551
gen 9552
mp 8909 8985 9553
intro 9554
dne 9555
intro 9556
= 25 178
imp 9558 89
all 9559
imp 9560 89
imp 196 118
imp 9561 9562
spec 134 203 9176
spec 9563 17 9564
spec 112 1 1630
mp 112 9565 9566
mp 534 9567 1630
mp 395 9557 9568
intro 9569
intro 9570
gen 9571
mp 8933 8984 9572
mp 8912 8920 9573
intro 9574
intro 9575
intro 9576
gen 9577
gen 9578
gen 9579
gen 9580
mp 775 8899 9581
intro 9582
+ 581 5
= 9584 327
imp 9585 89
all 9586
imp 9587 89
imp 9588 89
imp 727 9589
imp 9590 89
+ 581 17
= 9592 327
imp 9593 89
all 9594
imp 9595 89
imp 9596 89
imp 571 9597
imp 9598 89
= 776 9024
imp 9600 89
all 9601
imp 9602 89
* 9024 1
+ 9604 122
= 9605 623
imp 9606 89
all 9607
imp 9608 89
imp 9609 89
imp 9603 9610
imp 9611 89
= 7 9024
imp 9613 89
all 9614
imp 9615 89
+ 9604 5
= 9617 623
imp 9618 89
all 9619
imp 9620 89
imp 9621 89
imp 9616 9622
imp 9623 89
imp 9624 6324
imp 9612 9625
* 1388 1
+ 9627 17
= 9628 630
imp 9629 89
all 9630
imp 9631 89
imp 9632 89
imp 9053 9633
imp 9634 89
= 7 1388
imp 9636 89
all 9637
imp 9638 89
+ 9627 5
= 9640 630
imp 9641 89
all 9642
imp 9643 89
imp 9644 89
imp 9639 9645
imp 9646 89
imp 9647 114
imp 9635 9648
all 9649
= 698 801
imp 9651 89
all 9652
imp 9653 89
imp 9654 89
imp 697 9655
imp 9656 89
= 416 801
imp 9658 89
all 9659
imp 9660 89
imp 9661 89
imp 414 9662
imp 9663 89
imp 9664 114
imp 9657 9665
all 9666
all 9667
spec 717 137 1630
spec 9668 312 9669
spec 9650 5 9670
spec 9626 1 9671
+ 9029 5
= 623 9673
imp 9674 89
all 9675
imp 9676 89
imp 9677 89
imp 9616 9678
imp 9679 89
imp 9680 9624
* 625 1
+ 9682 5
= 9683 630
imp 9684 89
all 9685
imp 9686 89
imp 9687 89
imp 629 9688
imp 9689 89
imp 639 9690
all 9691
= 801 319
imp 9693 89
all 9694
imp 9695 89
imp 9696 89
imp 317 9697
imp 9698 89
= 430 801
imp 9700 89
all 9701
imp 9702 89
imp 9703 89
imp 317 9704
imp 9705 89
imp 9699 9706
all 9707
all 9708
spec 722 137 1630
spec 9709 122 9710
spec 9692 17 9711
spec 9681 5 9712
mp 580 9713 1630
mp 9599 9672 9714
spec 9681 1 9712
mp 735 9716 1630
mp 9591 9715 9717
intro 9718
intro 9719
gen 9720
gen 9721
gen 9722
gen 9723
gen 9724
mp 742 9583 9725
intro 9726
mp 317 1630 1630
intro 9728
intro 9729
mp 325 1630 9730
intro 9731
dne 9732
mp 317 1630 9733
mp 323 1630 1630
intro 9735
intro 9736
mp 325 1630 9737
intro 9738
dne 9739
spec 9594 1 1630
* 539 5
+ 9742 17
= 9743 1
refl 137
law 9745
subst 4038 137 319 1630 9746
= 9743 42
= 581 572
spec 66 313 1630
spec 9749 1 9750
refl 430
law 9752
subst 9748 429 318 9751 9753
subst 9744 319 137 9747 9754
mp 431 9741 9755
intro 9756
mp 9596 1630 9757
intro 9758
gen 9759
mp 322 9740 9760
intro 9761
dne 9762
mp 434 9734 9763
intro 9764
intro 9765
gen 9766
gen 9767
gen 9768
gen 9769
mp 723 9727 9770
intro 9771
imp 684 89
all 9773
+ 679 17
= 680 9775
+ 1 137
= 9777 4186
= 137 122
imp 9778 9779
= 5968 13
= 327 5
imp 9781 9782
all 9783
spec 46 122 1630
spec 9784 17 9785
spec 9780 679 9786
+ 6644 137
= 9788 1
= 623 1
* 674 1
+ 9791 122
+ 6644 122
= 9792 9793
imp 395 6324
imp 131 9795
spec 224 5 1630
spec 9796 1 9797
= 776 674
imp 9799 89
all 9800
imp 9801 89
= 673 900
imp 9803 89
all 9804
imp 9805 89
+ 1041 122
= 9807 623
+ 9791 137
= 9809 623
imp 9810 214
imp 9808 9811
imp 9806 9812
= 1366 1866
imp 9814 89
all 9815
imp 9816 89
+ 1194 137
= 9818 630
* 900 1
+ 9820 327
= 9821 630
imp 9822 214
imp 9819 9823
imp 9817 9824
all 9825
= 1803 1804
imp 9827 89
all 9828
imp 9829 89
+ 4543 327
= 9831 801
* 1866 1
+ 9833 17
= 9834 801
imp 9835 214
imp 9832 9836
imp 9830 9837
all 9838
all 9839
= 673 1881
imp 9841 89
all 9842
imp 9843 89
+ 2184 122
= 9845 834
* 1804 1
+ 9847 17
= 9848 834
imp 9849 214
imp 9846 9850
imp 9844 9851
all 9852
all 9853
all 9854
= 680 1367
= 683 1367
imp 9857 214
imp 9856 9858
imp 678 9859
all 9860
all 9861
all 9862
all 9863
spec 692 327 1630
spec 9864 137 9865
spec 9855 17 9866
spec 9840 122 9867
spec 9826 1 9868
spec 9813 5 9869
mp 9802 9870 1630
mp 684 9871 1630
mp 681 9872 1630
mp 118 9798 9873
= 1366 900
imp 9875 89
all 9876
imp 9877 89
= 9788 623
= 9792 623
imp 9880 395
imp 9879 9881
imp 9878 9882
= 1803 1866
imp 9884 89
all 9885
imp 9886 89
+ 1194 327
= 9888 630
+ 9820 137
= 9890 630
imp 9891 214
imp 9889 9892
imp 9887 9893
all 9894
= 2823 1804
imp 9896 89
all 9897
imp 9898 89
+ 4543 623
= 9900 801
imp 9901 9836
imp 9899 9902
all 9903
all 9904
spec 9855 122 9866
spec 9905 17 9906
spec 9895 5 9907
spec 9883 1 9908
mp 678 9909 1630
mp 681 9910 1630
mp 684 9911 1630
mp 214 9874 9912
subst 3456 5 1 9913 4962
subst 1669 1 5 9914 4833
refl 9775
law 9916
subst 9794 5 1 9915 9917
= 1 9807
refl 683
law 9920
subst 9919 683 327 1630 9921
subst 9790 683 9775 9918 9922
subst 9789 327 9775 9923 1630
mp 9776 9787 9924
mp 6518 1630 9925
intro 9926
gen 9927
mp 9774 1630 9928
intro 9929
dne 9930
mp 37 1630 9931
intro 9932
gen 9933
mp 701 1630 9934
intro 9935
dne 9936
intro 9937
mp 709 1630 1630
intro 9939
intro 9940
mp 711 1630 9941
intro 9942
dne 9943
mp 709 9938 9944
intro 9945
mp 414 1630 1630
intro 9947
intro 9948
mp 711 1630 9949
intro 9950
dne 9951
mp 414 9946 9952
intro 9953
mp 712 9954 1630
intro 9955
mp 702 1630 1630
intro 9957
intro 9958
mp 704 1630 9959
intro 9960
dne 9961
mp 702 9956 9962
intro 9963
mp 697 1630 1630
intro 9965
intro 9966
mp 704 1630 9967
intro 9968
dne 9969
mp 697 9964 9970
intro 9971
mp 705 9972 1630
intro 9973
intro 9974
gen 9975
gen 9976
gen 9977
gen 9978
mp 718 9772 9979
intro 9980
s 9788
+ 9982 1
= 9983 9788
imp 9984 89
all 9985
imp 9986 89
spec 191 680 1630
+ 9807 1
= 9989 9788
imp 9990 89
all 9991
imp 9992 89
= 9983 9807
imp 9994 89
all 9995
imp 9996 89
+ 2419 327
s 9998
+ 9999 1
* 900 17
+ 10001 137
= 10000 10002
imp 10003 89
all 10004
imp 10005 89
+ 10002 1
= 10007 5
imp 10008 89
all 10009
imp 10010 89
= 10000 5
imp 10012 89
all 10013
imp 10014 89
imp 10011 10015
imp 10006 10016
* 1866 137
+ 10018 623
s 10019
+ 10020 1
= 10021 17
imp 10022 89
all 10023
imp 10024 89
= 10021 5
imp 10026 89
all 10027
imp 10028 89
imp 118 10029
imp 10025 10030
all 10031
s 680
spec 135 10033 1630
spec 10032 683 10034
spec 10017 680 10035
+ 6644 674
+ 10037 1
= 10038 9807
imp 10039 89
all 10040
imp 10041 89
= 9983 10037
imp 10043 89
all 10044
imp 10045 89
+ 2419 900
= 10000 10047
imp 10048 89
all 10049
imp 10050 89
+ 10047 1
= 10052 5
imp 10053 89
all 10054
imp 10055 89
imp 10056 10015
imp 10051 10057
+ 679 672
spec 10032 10059 10034
spec 10058 683 10060
+ 6644 672
+ 10062 1
= 10063 10037
imp 10064 89
all 10065
imp 10066 89
= 9983 10062
imp 10068 89
all 10069
imp 10070 89
+ 2419 674
= 10000 10072
imp 10073 89
all 10074
imp 10075 89
+ 10072 1
= 10077 5
imp 10078 89
all 10079
imp 10080 89
imp 10081 10015
imp 10076 10082
+ 679 410
spec 10032 10084 10034
spec 10083 10059 10085
= 10033 10084
= 9982 1
imp 10088 10015
spec 120 10033 1630
spec 10089 10084 10090
= 1 10062
addS 679 122
law 10093
refl 10084
law 10095
subst 10092 10084 10033 10094 10096
mp 10087 10091 10097
mp 10071 10086 10098
+ 6644 1
= 10100 6644
imp 10101 89
all 10102
imp 10103 89
+ 2419 1
= 10105 2419
imp 10106 89
all 10107
imp 10108 89
= 1366 5
imp 10110 89
all 10111
imp 10112 89
+ 2419 5
= 10077 10114
imp 10115 89
all 10116
imp 10117 89
imp 10113 10118
imp 10109 10119
+ 10018 1
= 10121 10018
imp 10122 89
all 10123
imp 10124 89
+ 10018 17
+ 10126 1
+ 10018 5
= 10127 10128
imp 10129 89
all 10130
imp 10131 89
imp 118 10132
imp 10125 10133
all 10134
+ 8018 1
= 10136 122
imp 10137 89
all 10138
imp 10139 89
+ 8018 17
+ 10141 1
= 10142 145
imp 10143 89
all 10144
imp 10145 89
imp 118 10146
imp 10140 10147
all 10148
all 10149
spec 154 679 1630
spec 10150 679 10151
spec 10135 410 10152
spec 10120 672 10153
spec 102 679 1630
mp 10104 10154 10155
mp 678 10156 1630
mp 10067 10099 10157
mp 10046 10061 10158
+ 1041 1
= 10160 9807
imp 10161 89
all 10162
imp 10163 89
= 10038 1041
imp 10165 89
all 10166
imp 10167 89
= 10052 10001
imp 10169 89
all 10170
imp 10171 89
+ 10001 1
= 10173 5
imp 10174 89
all 10175
imp 10176 89
imp 10177 10056
imp 10172 10178
+ 10018 1866
+ 10180 1
= 10181 17
imp 10182 89
all 10183
imp 10184 89
= 10181 5
imp 10186 89
all 10187
imp 10188 89
imp 118 10189
imp 10185 10190
all 10191
spec 135 10059 1630
spec 10192 682 10193
spec 10179 683 10194
* 674 178
+ 10196 1
= 10197 1041
imp 10198 89
all 10199
imp 10200 89
= 10038 10196
imp 10202 89
all 10203
imp 10204 89
* 900 410
= 10052 10206
imp 10207 89
all 10208
imp 10209 89
+ 10206 1
= 10211 5
imp 10212 89
all 10213
imp 10214 89
imp 10215 10056
imp 10210 10216
* 672 6
spec 10192 10218 10193
spec 10217 682 10219
= 10059 10218
= 10037 1
imp 10222 10056
spec 120 10059 1630
spec 10223 10218 10224
= 1 10196
mulS 672 5
law 10227
refl 10218
law 10229
subst 10226 10218 10059 10228 10230
mp 10221 10225 10231
mp 10205 10220 10232
= 10211 1194
imp 10234 89
all 10235
imp 10236 89
imp 6837 10237
imp 7007 10238
= 2823 1866
imp 10240 89
all 10241
imp 10242 89
* 1866 17
+ 10244 1
= 10245 4543
imp 10246 89
all 10247
imp 10248 89
imp 118 10249
imp 10243 10250
all 10251
= 7917 122
imp 10253 89
all 10254
imp 10255 89
* 1804 17
+ 10257 1
= 10258 158
imp 10259 89
all 10260
imp 10261 89
imp 118 10262
imp 10256 10263
all 10264
all 10265
spec 167 672 1630
spec 10266 672 10267
spec 10252 6 10268
spec 10239 1 10269
mp 7003 10270 7038
mp 196 10271 1630
mp 10201 10233 10272
mp 10168 10195 10273
= 683 683
spec 10162 17 1630
mp 10275 10276 9921
intro 10277
mp 10164 10274 10278
mp 10042 10159 10279
mp 9997 10036 10280
= 683 680
= 9807 1
imp 10283 10011
spec 120 683 1630
spec 10284 680 10285
= 1 9788
refl 680
law 10288
subst 10287 680 327 1630 10289
subst 10283 327 680 10290 1630
mp 10282 10286 10291
mp 9993 10281 10292
mp 9987 9988 10293
intro 10294
imp 214 89
spec 670 1 1630
spec 669 5 10297
mp 10296 10298 1630
mp 196 10295 10299
intro 10300
dne 10301
intro 10302
intro 10303
intro 10304
gen 10305
gen 10306
gen 10307
gen 10308
gen 10309
gen 10310
mp 693 9981 10311
intro 10312
imp 1669 89
spec 220 1 1630
spec 219 5 10315
imp 399 395
spec 216 5 1630
spec 10317 1 10318
mp 210 10319 1630
mp 214 10316 10320
imp 6324 131
spec 120 5 1630
spec 10322 1 10323
subst 1669 1 5 1630 4833
mp 114 10324 10325
mp 118 1630 10326
intro 10327
mp 10314 10321 10328
intro 10329
gen 10330
gen 10331
mp 671 10313 10332
intro 10333
+ 5 318
= 10335 137
spec 9171 318 1630
* 5 539
+ 17 10338
= 10339 1
= 25 42
spec 15 5 1630
spec 10341 318 10342
subst 10340 319 137 9747 10343
mp 10336 10337 10344
intro 10345
mp 9173 1630 10346
intro 10347
gen 10348
mp 322 9740 10349
intro 10350
dne 10351
intro 10352
gen 10353
gen 10354
gen 10355
gen 10356
mp 668 10334 10357
intro 10358
= 7 137
imp 10360 89
all 10361
imp 10362 89
* 6 327
s 10364
* 10365 1
* 9024 17
s 10367
= 10366 10368
imp 10369 89
all 10370
imp 10371 89
imp 10363 10372
all 10373
imp 10374 89
all 10375
imp 214 479
imp 230 10377
all 10378
* 6 623
s 10380
* 10381 1
* 7625 17
s 10383
= 10382 10384
imp 10385 89
all 10386
imp 10387 89
imp 534 10388
all 10389
imp 10390 89
all 10391
imp 10392 89
imp 10379 10393
imp 471 10394
spec 553 17 1630
spec 10395 5 10396
mp 604 10397 1630
mp 611 10398 1630
+ 9029 122
= 5 10400
imp 10401 89
all 10402
imp 10403 89
imp 10404 89
imp 9603 10405
imp 10406 89
imp 810 8666
imp 794 10408
all 10409
all 10410
imp 10411 89
imp 10407 10412
imp 10413 89
imp 10414 89
all 10415
imp 10416 89
s 9742
* 538 327
+ 10419 17
* 10418 10420
+ 327 10421
= 10422 573
imp 10423 89
all 10424
imp 10425 89
imp 10426 89
imp 571 10427
imp 10428 89
* 1388 122
s 10430
* 1387 630
+ 10432 137
* 10431 10433
+ 630 10434
= 10435 632
imp 10436 89
all 10437
imp 10438 89
imp 10439 89
imp 629 10440
imp 10441 89
imp 639 10442
imp 622 10443
all 10444
all 10445
imp 10446 89
imp 10429 10447
imp 10448 89
s 429
* 312 137
+ 10451 5
* 10450 10452
+ 137 10453
spec 10415 10454 1630
= 25 538
imp 10456 89
all 10457
imp 10458 89
imp 131 7848
spec 185 5 1630
spec 10460 312 10461
= 138 538
imp 10463 89
all 10464
imp 10465 89
= 25 137
imp 10467 89
all 10468
imp 10469 89
= 123 327
imp 10471 89
all 10472
imp 10473 89
imp 8447 131
imp 10474 10475
= 138 17
imp 10477 89
all 10478
imp 10479 89
imp 118 746
imp 10480 10481
all 10482
spec 135 5 1630
spec 10483 122 10484
spec 10476 312 10485
mp 10470 10486 1630
+ 2741 1
= 10488 538
imp 10489 89
all 10490
imp 10491 89
= 138 2741
imp 10493 89
all 10494
imp 10495 89
= 2748 2743
imp 10497 89
all 10498
imp 10499 89
+ 2743 1
= 10501 5
imp 10502 89
all 10503
imp 10504 89
imp 10505 8447
imp 10500 10506
= 3899 17
imp 10508 89
all 10509
imp 10510 89
imp 118 8458
imp 10511 10512
all 10513
spec 135 122 1630
spec 10514 1339 10515
spec 10507 312 10516
= 122 1339
imp 4181 8447
spec 120 122 1630
spec 10519 1339 10520
= 1 2741
spec 56 122 1630
refl 1339
law 10524
subst 10522 1339 122 10523 10525
mp 10518 10521 10526
mp 10496 10517 10527
= 138 137
imp 10529 89
all 10530
imp 10531 89
= 226 410
imp 10533 89
all 10534
imp 10535 89
= 226 672
imp 10537 89
all 10538
imp 10539 89
= 10501 679
imp 10541 89
all 10542
imp 10543 89
imp 8447 10544
imp 10540 10545
= 226 674
imp 10547 89
all 10548
imp 10549 89
+ 6730 1
= 10551 1041
imp 10552 89
all 10553
imp 10554 89
imp 118 10555
imp 10550 10556
all 10557
= 10551 158
imp 10559 89
all 10560
imp 10561 89
imp 118 10562
imp 604 10563
all 10564
all 10565
spec 167 51 1630
spec 10566 178 10567
spec 10558 122 10568
spec 10546 122 10569
spec 367 17 1630
mp 10536 10570 10571
spec 102 122 1630
mp 10532 10572 10573
mp 10492 10528 10574
mp 10466 10487 10575
mp 10459 10462 10576
mp 571 1630 10577
* 1 10452
+ 10579 137
* 10580 313
+ 10581 5
= 10454 10582
spec 10424 10580 1630
s 581
* 10585 10420
+ 327 10586
* 1 10420
+ 10588 327
* 10589 539
+ 10590 17
= 10587 10591
s 9604
* 9023 623
+ 10594 5
* 10593 10595
+ 623 10596
* 1 10595
+ 10598 623
* 10599 9024
+ 10600 5
= 10597 10601
all 10602
s 9627
* 1387 17
+ 10605 5
* 10604 10606
+ 17 10607
* 1 10606
+ 10609 17
* 10610 1388
+ 10611 5
= 10608 10612
all 10613
all 10614
spec 566 312 1630
spec 10615 137 10616
spec 10603 5 10617
spec 10592 1 10618
mp 10583 10584 10619
intro 10620
mp 10426 10578 10621
intro 10622
mp 10429 1630 10623
= 9682 10434
imp 10625 89
all 10626
imp 10627 89
* 8180 1
= 10629 5
imp 10630 89
all 10631
imp 10632 89
+ 801 5
= 10634 8217
imp 10635 89
all 10636
imp 10637 89
imp 10638 89
imp 8216 10639
imp 10640 89
imp 10633 10641
imp 8224 10642
+ 10594 122
* 10368 10644
= 179 8226
imp 10646 89
all 10647
imp 10648 89
+ 8231 17
= 834 10650
imp 10651 89
all 10652
imp 10653 89
imp 10654 89
imp 10649 10655
imp 10656 89
* 8226 1
= 10658 5
imp 10659 89
all 10660
imp 10661 89
+ 834 5
= 10663 10650
imp 10664 89
all 10665
imp 10666 89
imp 10667 89
imp 10649 10668
imp 10669 89
imp 10662 10670
imp 10657 10671
all 10672
= 179 8791
imp 10674 89
all 10675
imp 10676 89
+ 8796 17
= 1367 10678
imp 10679 89
all 10680
imp 10681 89
imp 10682 89
imp 10677 10683
imp 10684 89
* 8791 1
= 10686 5
imp 10687 89
all 10688
imp 10689 89
+ 1367 5
= 10691 10678
imp 10692 89
all 10693
imp 10694 89
imp 10695 89
imp 10677 10696
imp 10697 89
imp 10690 10698
imp 10685 10699
all 10700
all 10701
= 1433 573
imp 10703 89
all 10704
imp 10705 89
imp 10706 89
imp 571 10707
imp 10708 89
+ 1433 5
= 10710 573
imp 10711 89
all 10712
imp 10713 89
imp 10714 89
imp 571 10715
imp 10716 89
imp 585 10717
imp 10709 10718
all 10719
all 10720
all 10721
spec 599 623 1630
spec 10722 327 10723
spec 10702 5 10724
spec 10673 1 10725
spec 10643 10645 10726
mp 639 10727 1630
= 9682 10431
imp 10729 89
all 10730
imp 10731 89
* 900 630
s 10733
* 10734 137
s 10735
= 10629 10736
imp 10737 89
all 10738
imp 10739 89
* 10736 5
= 10629 10741
imp 10742 89
all 10743
imp 10744 89
imp 10740 10745
= 10658 17
imp 10747 89
all 10748
imp 10749 89
= 10658 69
imp 10751 89
all 10752
imp 10753 89
imp 10750 10754
all 10755
spec 387 10365 1630
spec 10756 10368 10757
spec 10746 10644 10758
= 7 623
imp 10760 89
all 10761
imp 10762 89
* 6 630
s 10764
* 10765 1
= 10766 10736
imp 10767 89
all 10768
imp 10769 89
imp 10763 10770
spec 10771 5 1630
mp 622 10772 1630
mp 10732 10759 10773
mp 10628 10728 10774
intro 10775
intro 10776
gen 10777
gen 10778
mp 10446 10624 10779
intro 10780
mp 10449 10455 10781
intro 10782
mp 10417 1630 10783
intro 10784
gen 10785
mp 10376 10399 10786
intro 10787
dne 10788
intro 10789
intro 10790
intro 10791
gen 10792
gen 10793
gen 10794
gen 10795
mp 663 10359 10796
intro 10797
mp 571 1630 1630
intro 10799
intro 10800
mp 579 1630 10801
intro 10802
dne 10803
mp 571 1630 10804
mp 577 1630 1630
intro 10806
intro 10807
mp 579 1630 10808
intro 10809
dne 10810
+ 623 17
= 10812 10400
imp 10813 89
all 10814
imp 10815 89
= 9604 17
imp 10817 89
all 10818
+ 630 122
+ 1393 137
= 10820 10821
imp 10822 89
all 10823
imp 10824 89
* 8 9024
+ 10826 122
= 10812 10827
spec 10823 8 1630
* 18 1388
+ 10830 137
= 4186 10831
* 5 9024
+ 10833 122
= 1 630
refl 623
law 10836
subst 10835 623 10834 1630 10837
* 17 1388
+ 10839 137
+ 10840 1
= 10841 10831
* 1388 5
= 1 10843
refl 9604
law 10845
subst 10844 9604 17 1630 10846
subst 3712 17 9604 10847 6528
+ 10840 10843
= 10849 1
* 137 327
* 1 10851
* 5 10851
+ 328 122
+ 10853 10854
+ 5 10855
+ 2772 10856
+ 10852 10857
+ 1 10858
= 1 10831
= 10831 1
+ 10853 328
+ 5 10862
+ 2772 10863
+ 10852 10864
+ 1 10865
+ 10866 122
* 327 623
* 5 10868
* 17 10868
+ 10870 6519
+ 17 10871
+ 948 10872
+ 10869 10873
+ 5 10874
+ 10875 137
= 10876 1
+ 10865 122
+ 1 10878
+ 10874 137
+ 5 10880
= 10881 8
= 10880 1
+ 10864 122
+ 10852 10884
+ 10873 137
+ 10869 10886
+ 10869 1
= 10887 10888
= 10886 1
+ 10863 122
+ 2772 10891
+ 10872 137
+ 948 10893
+ 948 1
= 10894 10895
= 10893 1
+ 10862 122
+ 5 10898
+ 10871 137
+ 17 10900
= 10901 25
+ 10871 1
+ 6519 1
+ 10870 10904
= 10903 10905
* 623 630
* 122 10907
+ 10908 5
+ 10909 1
+ 10908 8
= 10910 10911
all 10912
spec 23 10853 1630
spec 10913 328 10914
spec 10906 122 10915
refl 10899
law 10917
subst 10902 10898 10855 10916 10918
+ 10872 1
+ 17 10903
= 10920 10921
+ 122 8
= 169 10923
all 10924
spec 23 5 1630
spec 10925 10862 10926
spec 10922 122 10927
subst 10897 10899 10856 10919 10928
refl 10892
law 10930
subst 10896 10891 10856 10929 10931
+ 10873 1
+ 948 10920
= 10933 10934
* 17 630
+ 10936 5
+ 10937 1
+ 10936 8
= 10938 10939
all 10940
spec 23 2772 1630
spec 10941 10863 10942
spec 10935 122 10943
subst 10890 10892 10857 10932 10944
refl 10885
law 10946
subst 10889 10884 10857 10945 10947
+ 10874 1
+ 10869 10933
= 10949 10950
* 17 10907
+ 10952 5
+ 10953 1
+ 10952 8
= 10954 10955
all 10956
spec 23 10852 1630
spec 10957 10864 10958
spec 10951 122 10959
subst 10883 10885 10858 10948 10960
refl 10879
law 10962
subst 10882 10878 10858 10961 10963
+ 10875 1
+ 5 10949
= 10965 10966
spec 23 1 1630
spec 22 10865 10968
spec 10967 122 10969
subst 10877 10879 10859 10964 10970
= 10831 9777
= 10830 1
+ 10851 327
+ 51 10974
* 13 10975
+ 5 17
+ 10868 623
+ 51 10978
* 10977 10979
= 10980 1
+ 10852 2772
+ 1 10982
+ 10983 10863
+ 10869 948
+ 5 10985
+ 10986 10872
= 10987 1
+ 10982 10863
+ 1 10989
+ 10985 10872
+ 5 10991
= 10992 8
+ 10985 1
+ 10869 10895
= 10994 10995
spec 10957 2772 10958
spec 10996 10863 10997
refl 10990
law 10999
subst 10993 10989 10865 10998 11000
+ 10986 1
+ 5 10994
= 11002 11003
spec 22 10982 10968
spec 11004 10863 11005
subst 10988 10990 10866 11001 11006
* 1 10975
* 5 10975
+ 11008 11009
* 5 10979
* 17 10979
+ 11011 11012
= 11013 1
+ 10983 11009
+ 10986 11012
= 11016 11002
= 11012 1
* 5 51
* 5 10974
+ 11019 11020
* 17 51
* 17 10978
+ 11022 11023
= 11024 1
+ 5 11020
+ 17 11023
= 11027 25
+ 10868 1
* 17 11029
+ 10870 70
= 11030 11031
* 122 8
+ 158 273
= 11033 11034
all 11035
spec 74 5 1630
spec 11036 10851 11037
spec 11032 327 11038
refl 11026
law 11040
subst 11028 11020 10862 11039 11041
+ 1 11023
= 11024 11043
refl 11021
law 11045
subst 11044 11019 5 5692 11046
subst 11025 11026 10863 11042 11047
* 17 226
+ 11022 70
= 11049 11050
spec 11036 51 11037
spec 11051 10974 11052
subst 11018 11021 10863 11048 11053
refl 11015
law 11055
subst 11017 11009 10863 11054 11056
+ 1 11012
= 11013 11058
= 11011 1
* 1 10974
+ 52 11061
* 5 10978
+ 11019 11063
= 11064 1
+ 1 11061
+ 5 11063
= 11067 8
* 5 11029
+ 10869 59
= 11069 11070
spec 74 1 1630
spec 73 10851 11072
spec 11071 327 11073
refl 11066
law 11075
subst 11068 11061 10982 11074 11076
+ 1 11063
= 11064 11078
spec 53 1 1630
refl 11062
law 11081
subst 11079 52 1 11080 11082
subst 11065 11066 10983 11077 11083
* 5 226
+ 11019 59
= 11085 11086
spec 73 51 11072
spec 11087 10974 11088
subst 11060 11062 10983 11084 11089
refl 11010
law 11091
subst 11059 11008 10983 11090 11092
subst 11014 11015 10984 11057 11093
* 10977 1
+ 59 70
= 11095 11096
spec 80 1 1630
spec 79 5 11098
spec 11097 10975 11099
subst 10981 11010 10984 11094 11100
subst 10981 10984 10866 11007 11101
* 13 9024
* 10977 1388
= 11104 11095
= 1388 1
+ 10974 51
+ 10978 51
= 11108 1
+ 51 327
+ 10851 11110
+ 10868 226
+ 51 11029
= 11112 11113
+ 10907 8
+ 10907 1
+ 5 11116
= 11115 11117
all 11118
spec 34 10851 1630
spec 11119 51 11120
spec 11114 327 11121
+ 10851 6009
+ 623 51
+ 10868 11124
= 11125 11029
+ 1 623
= 3899 11127
spec 15 327 1630
spec 11128 51 11129
refl 11123
law 11131
subst 11126 6009 11110 11130 11132
+ 10978 1
+ 10868 3899
= 11134 11135
+ 10907 5
+ 11137 1
= 11138 11115
all 11139
spec 23 10851 1630
spec 11140 327 11141
spec 11136 51 11142
subst 11109 11123 11111 11133 11143
subst 11109 11111 10975 11122 11144
s 10974
= 1 11108
+ 10974 0
s 11148
+ 10978 0
s 11150
= 11151 203
add0 10974
law 11153
refl 11149
law 11155
subst 11152 11148 10974 11154 11156
addS 10974 0
law 11158
subst 11109 11149 11146 11157 11159
refl 11107
law 11161
subst 11147 11107 11146 11160 11162
= 1388 203
= 1387 1
* 5995 327
* 11110 623
= 11167 1
+ 327 10851
spec 11128 10851 11129
+ 2743 10851
* 51 623
+ 11172 10868
+ 1 10868
= 11173 11174
spec 56 327 1630
refl 11171
law 11177
subst 11175 2743 327 11176 11178
* 11110 1
+ 55 2801
= 11180 11181
spec 2767 137 2768
spec 11182 327 11183
subst 11168 11171 11169 11179 11184
subst 11168 11169 10974 11170 11185
= 1387 5761
= 674 1
= 1 6009
= 6009 1
+ 137 0
s 11191
= 5603 203
add0 137
law 11194
refl 11192
law 11196
subst 11193 11191 137 11195 11197
addS 137 0
law 11199
subst 11190 11192 672 11198 11200
refl 6007
law 11202
subst 11189 6007 672 11201 11203
subst 11188 6007 5995 6012 11204
refl 9023
law 11206
subst 11187 672 5995 11205 11207
subst 11165 11166 10974 11186 11208
refl 9024
law 11210
subst 11164 9023 10974 11209 11211
subst 11106 11146 11107 11163 11212
subst 11106 11107 10975 11145 11213
refl 11103
law 11215
subst 11105 9024 10975 11214 11216
= 10830 1393
spec 10341 1 10342
refl 10826
law 11220
subst 11218 8 13 11219 11221
subst 10973 11103 10976 11217 11222
subst 10973 10976 10866 11102 11223
refl 10827
law 11225
subst 10972 10826 10866 11224 11226
subst 10861 10867 10859 10971 11227
subst 10860 10827 10859 11228 11226
+ 10856 10983
+ 6519 137
+ 10870 11231
+ 17 11232
+ 11233 10986
= 11234 1
+ 2772 10855
+ 10852 11236
+ 1 11237
+ 5 11238
+ 948 11232
+ 10869 11240
+ 5 11241
+ 17 11242
= 11243 1
+ 5 11237
+ 1 11245
+ 17 11241
+ 5 11247
= 11248 8
= 11247 1
+ 5 11236
+ 10852 11251
+ 17 11240
+ 10869 11253
= 11254 10888
+ 17 10895
+ 948 25
= 11256 11257
+ 5 123
= 10923 11259
all 11260
spec 34 5 1630
spec 11261 2772 11262
spec 11258 10855 11263
refl 11252
law 11265
subst 11255 11251 10857 11264 11266
+ 17 10888
+ 10869 25
= 11268 11269
spec 11261 10852 11262
spec 11270 11236 11271
subst 11250 11252 10858 11267 11272
refl 11246
law 11274
subst 11249 11245 10858 11273 11275
spec 11261 1 11262
spec 32 11237 11277
subst 11244 11246 10859 11276 11278
+ 10855 10983
+ 5 11280
+ 11232 10986
+ 17 11282
= 11283 25
= 11282 1
+ 2772 10854
+ 10852 11286
+ 1 11287
+ 10853 11288
+ 948 11231
+ 10869 11290
+ 5 11291
+ 10870 11292
= 11293 1
+ 10853 11287
+ 1 11295
+ 10870 11291
+ 5 11297
= 11298 8
= 11297 1
+ 10853 11286
+ 10852 11301
+ 10870 11290
+ 10869 11303
= 11304 10888
+ 10870 10895
+ 10870 1
+ 948 11307
= 11306 11308
+ 10908 1
+ 5 11310
= 10911 11311
all 11312
spec 34 10853 1630
spec 11313 2772 11314
spec 11309 10854 11315
refl 11302
law 11317
subst 11305 11301 11236 11316 11318
+ 10870 10888
+ 10869 11307
= 11320 11321
spec 11313 10852 11314
spec 11322 11286 11323
subst 11300 11302 11237 11319 11324
refl 11296
law 11326
subst 11299 11295 11237 11325 11327
+ 10870 8
+ 5 11307
= 11329 11330
spec 11313 1 11314
spec 11331 11287 11332
subst 11294 11296 11238 11328 11333
+ 10854 10983
+ 10853 11335
+ 11231 10986
+ 10870 11337
= 11338 11307
= 11337 1
+ 2772 122
+ 10852 11341
+ 1 11342
+ 328 11343
+ 948 137
+ 10869 11345
+ 5 11346
+ 6519 11347
= 11348 1
+ 328 11342
+ 1 11350
+ 6519 11346
+ 5 11352
= 11353 8
= 11352 1
+ 328 11341
+ 10852 11356
+ 6519 11345
+ 10869 11358
= 11359 10888
+ 6519 10895
+ 948 10904
= 11361 11362
+ 7280 8
+ 7280 1
+ 5 11365
= 11364 11366
all 11367
spec 34 328 1630
spec 11368 2772 11369
spec 11363 122 11370
refl 11357
law 11372
subst 11360 11356 11286 11371 11373
+ 6519 10888
+ 10869 10904
= 11375 11376
spec 11368 10852 11369
spec 11377 11341 11378
subst 11355 11357 11287 11374 11379
refl 11351
law 11381
subst 11354 11350 11287 11380 11382
+ 6519 8
+ 5 10904
= 11384 11385
spec 11368 1 11369
spec 11386 11342 11387
subst 11349 11351 11288 11383 11388
+ 122 10983
+ 328 11390
+ 137 10986
+ 6519 11392
= 11393 10904
= 11392 1
+ 122 10982
+ 1 11396
+ 137 10985
+ 5 11398
= 11399 8
= 11398 1
+ 122 2772
+ 10852 11402
+ 137 948
+ 10869 11404
= 11405 10888
= 138 9777
spec 15 122 1630
spec 11407 2772 11408
refl 11403
law 11410
subst 11406 11402 11341 11409 11411
+ 137 10888
+ 10869 138
= 11413 11414
+ 327 8
+ 5 2748
= 11416 11417
all 11418
spec 34 122 1630
spec 11419 10852 11420
spec 11415 2772 11421
subst 11401 11403 11342 11412 11422
refl 11397
law 11424
subst 11400 11396 11342 11423 11425
spec 11419 1 11420
spec 6002 10982 11427
subst 11395 11397 11343 11426 11428
refl 11391
law 11430
subst 11394 11390 11343 11429 11431
+ 11231 1
+ 6519 138
= 11433 11434
+ 7280 5
+ 11436 1
= 11437 11364
all 11438
spec 23 328 1630
spec 11439 122 11440
spec 11435 10983 11441
subst 11340 11391 11344 11432 11442
subst 11340 11344 11288 11389 11443
refl 11336
law 11445
subst 11339 11335 11288 11444 11446
+ 11232 1
+ 10870 11433
= 11448 11449
spec 10913 10854 10914
spec 11450 10983 11451
subst 11285 11336 11289 11447 11452
subst 11285 11289 11238 11334 11453
refl 11281
law 11455
subst 11284 11280 11238 11454 11456
+ 11233 1
+ 17 11448
= 11458 11459
spec 10925 10855 10926
spec 11460 10983 11461
subst 11235 11281 11239 11457 11462
subst 11235 11239 10859 11279 11463
+ 10856 9604
+ 11233 10843
= 11466 11458
= 10843 1
* 10975 1
* 10979 5
= 11470 1
* 10974 1
+ 55 11472
* 10978 5
+ 293 11474
= 11475 1
+ 1 11472
+ 5 11474
= 11478 8
= 11474 1
* 10851 1
+ 11481 2801
* 10868 5
+ 11483 2805
= 11484 1
+ 10852 2801
+ 10869 2805
= 11487 10888
= 2806 5761
spec 66 327 1630
spec 11489 1 11490
refl 11486
law 11492
subst 11488 2801 2772 11491 11493
+ 1 2805
= 11484 11495
= 11483 1
* 137 2772
* 327 948
= 11499 1
* 4905 327
* 328 1
* 5 2801
= 11502 11503
spec 85 137 5892
spec 11504 327 11505
* 3888 327
* 5906 623
= 11508 5761
= 2801 2772
spec 66 137 1630
spec 11510 1 11511
refl 11507
law 11513
subst 11509 3888 4905 11512 11514
= 1 11508
* 2805 1
* 623 59
= 11517 11518
all 11519
spec 86 137 1630
spec 11520 1 11521
spec 5909 327 11522
subst 11516 11507 11498 11523 11514
subst 11500 11507 11501 11515 11524
subst 11500 11501 10852 11506 11525
* 137 2801
* 327 2805
= 11528 2801
refl 11527
law 11530
subst 11529 2801 2772 11491 11531
* 10868 1
* 327 2806
= 11533 11534
spec 11520 327 11521
spec 11535 1 11536
subst 11497 11527 11498 11532 11537
subst 11497 11498 10852 11526 11538
refl 11482
law 11540
subst 11496 11481 10852 11539 11541
subst 11485 11486 10982 11494 11542
* 10978 1
+ 11533 2806
= 11544 11545
* 11137 1
* 10907 1
+ 11548 59
= 11547 11549
all 11550
spec 80 10851 1630
spec 11551 327 11552
spec 11546 1 11553
subst 11480 11482 10982 11543 11554
refl 11477
law 11556
subst 11479 11472 10982 11555 11557
+ 1 11474
= 11475 11559
refl 11473
law 11561
subst 11560 55 1 4993 11562
subst 11476 11477 10983 11558 11563
* 10979 1
+ 55 11544
= 11565 11566
spec 2767 10974 2768
spec 11567 1 11568
subst 11471 11473 10983 11564 11569
= 10843 64
subst 11571 9024 10975 11214 10846
subst 11468 11469 10983 11570 11572
refl 11465
law 11574
subst 11467 9604 10983 11573 11575
+ 1 10843
= 10849 11577
= 10840 1
= 10840 9777
= 10839 1
= 10839 70
refl 10833
law 11583
subst 11582 9024 10975 11214 11584
subst 11581 11009 10863 11054 11585
refl 10834
law 11587
subst 11580 10833 10863 11586 11588
subst 11579 10891 10856 10929 11589
+ 10834 9604
refl 11591
law 11592
subst 11578 10834 10856 11590 11593
subst 10850 11465 11230 11576 11594
subst 10850 11230 10859 11464 11595
subst 10850 10859 10827 11229 11596
subst 10842 9604 17 10848 11597
subst 10832 10834 623 10838 11598
mp 10828 10829 11599
intro 11600
mp 10825 1630 11601
intro 11602
gen 11603
mp 10819 1630 11604
intro 11605
dne 11606
mp 10816 1630 11607
intro 11608
gen 11609
mp 576 10811 11610
intro 11611
dne 11612
mp 590 10805 11613
intro 11614
intro 11615
intro 11616
gen 11617
gen 11618
gen 11619
gen 11620
gen 11621
mp 600 10798 11622
intro 11623
+ 5599 17
* 777 11625
+ 122 11626
= 11627 1
* 5 122
* 1 11629
* 17 122
* 1 11631
* 17 1303
* 1 11633
+ 17 11631
+ 5 11635
+ 11634 11636
+ 11632 11637
+ 11630 11638
+ 64 11639
* 5 11625
+ 11641 122
* 11642 672
+ 11643 17
= 1 11644
= 11644 1
+ 11634 11635
+ 11632 11647
+ 11630 11648
+ 64 11649
+ 11650 5
* 5 17
* 5 7419
* 5 4476
* 137 137
* 122 11655
* 5 11656
+ 122 4476
+ 11657 11658
+ 11654 11659
+ 11653 11660
+ 11652 11661
+ 11662 17
= 11663 1
+ 11649 5
+ 64 11665
+ 11661 17
+ 11652 11667
+ 11652 1
= 11668 11669
= 11667 1
+ 11648 5
+ 11630 11672
+ 11660 17
+ 11653 11674
+ 11653 1
= 11675 11676
= 11674 1
+ 11647 5
+ 11632 11679
+ 11659 17
+ 11654 11681
+ 11654 1
= 11682 11683
= 11681 1
+ 11635 5
+ 11634 11686
+ 11658 17
+ 11657 11688
+ 11657 1
= 11689 11690
= 11688 1
+ 5 11631
+ 17 11693
+ 122 25
+ 17 123
= 11695 11696
spec 6003 5 6004
spec 11697 11631 11698
+ 11631 5
+ 17 11700
+ 4476 17
+ 122 11702
= 11703 123
+ 4476 1
+ 1 4476
= 11705 11706
spec 15 11631 1630
spec 11707 5 11708
refl 11701
law 11710
subst 11704 11700 11693 11709 11711
+ 11658 1
+ 122 11705
= 11713 11714
spec 6021 11631 6022
spec 11715 5 11716
subst 11692 11701 11694 11712 11717
subst 11692 11694 11636 11699 11718
refl 11687
law 11720
subst 11691 11686 11636 11719 11721
+ 11659 1
+ 11657 11713
= 11723 11724
* 327 327
* 137 11726
* 17 11727
+ 11728 5
+ 11729 1
+ 11728 8
= 11730 11731
all 11732
spec 23 11634 1630
spec 11733 11635 11734
spec 11725 5 11735
subst 11685 11687 11637 11722 11736
refl 11680
law 11738
subst 11684 11679 11637 11737 11739
+ 11660 1
+ 11654 11723
= 11741 11742
* 17 10851
+ 11744 5
+ 11745 1
+ 11744 8
= 11746 11747
all 11748
spec 23 11632 1630
spec 11749 11647 11750
spec 11743 5 11751
subst 11678 11680 11638 11740 11752
refl 11673
law 11754
subst 11677 11672 11638 11753 11755
+ 11661 1
+ 11653 11741
= 11757 11758
* 17 908
+ 11760 5
+ 11761 1
+ 11760 8
= 11762 11763
all 11764
spec 23 11630 1630
spec 11765 11648 11766
spec 11759 5 11767
subst 11671 11673 11639 11756 11768
refl 11666
law 11770
subst 11670 11665 11639 11769 11771
+ 11662 1
+ 11652 11757
= 11773 11774
+ 11700 1
+ 11631 8
= 11776 11777
all 11778
spec 23 64 1630
spec 11779 11649 11780
spec 11775 5 11781
subst 11664 11666 11640 11772 11782
= 11644 42
= 11643 1
+ 11632 17
+ 64 11786
* 11787 5962
+ 11654 122
+ 11652 11789
* 11790 5995
= 11791 1
+ 64 11630
+ 11793 11648
+ 11652 11653
+ 11795 1
+ 11652 11676
= 11796 11797
spec 11779 11630 11780
spec 11798 11648 11799
* 64 5962
* 11786 5962
+ 11801 11802
* 11652 5995
* 11789 5995
+ 11804 11805
= 11806 1
+ 11793 11802
+ 11795 11805
= 11809 11796
= 11805 1
+ 11632 11634
+ 11812 11635
+ 11654 11657
+ 11814 1
+ 11654 11690
= 11815 11816
spec 11749 11634 11750
spec 11817 11635 11818
* 11632 5962
* 17 5962
+ 11820 11821
* 11654 5995
* 122 5995
+ 11823 11824
= 11825 1
+ 11812 11821
+ 11814 11824
= 11828 11815
= 11824 1
+ 11022 11631
* 122 51
+ 11832 4476
= 11833 11706
spec 53 17 1630
refl 11831
law 11836
subst 11834 11022 17 11835 11837
* 122 226
+ 11832 273
= 11839 11840
* 137 8
+ 5148 3888
= 11842 11843
all 11844
spec 74 17 1630
spec 11845 51 11846
spec 11841 122 11847
subst 11830 11831 11635 11838 11848
refl 11827
law 11850
subst 11829 11821 11635 11849 11851
+ 1 11824
= 11825 11853
= 11823 1
* 11632 51
* 11632 122
+ 11856 11857
* 11654 51
* 11654 137
+ 11859 11860
= 11861 1
+ 11632 11857
+ 11654 11860
= 11864 11683
= 11860 1
* 11631 122
* 1 11867
* 4476 137
* 5 11869
= 11870 59
* 4476 1
* 122 3888
= 11872 11873
all 5905
spec 86 17 1630
spec 11875 122 11876
spec 11874 122 11877
refl 11868
law 11879
subst 11871 11867 11633 11878 11880
* 11654 1
* 5 11872
= 11882 11883
spec 85 11631 5892
spec 11884 122 11885
subst 11866 11868 11634 11881 11886
refl 11863
law 11888
subst 11865 11857 11634 11887 11889
+ 1 11860
= 11861 11891
spec 53 11632 1630
refl 11858
law 11894
subst 11892 11856 11632 11893 11895
subst 11862 11863 11812 11890 11896
* 11654 226
+ 11859 11882
= 11898 11899
* 11744 8
* 11744 5
* 11744 1
+ 11902 11903
= 11901 11904
all 11905
spec 74 11632 1630
spec 11906 51 11907
spec 11900 122 11908
subst 11855 11858 11812 11897 11909
refl 11822
law 11911
subst 11854 11820 11812 11910 11912
subst 11826 11827 11813 11852 11913
* 11789 1
+ 11882 273
= 11915 11916
* 11745 1
+ 11903 59
= 11918 11919
all 11920
spec 80 11632 1630
spec 11921 17 11922
spec 11917 5962 11923
subst 11811 11822 11813 11914 11924
subst 11811 11813 11648 11819 11925
refl 11808
law 11927
subst 11810 11802 11648 11926 11928
+ 1 11805
= 11806 11930
= 11804 1
* 64 51
* 64 122
+ 11933 11934
* 11652 51
* 11652 137
+ 11936 11937
= 11938 1
+ 64 11934
+ 11652 11937
= 11941 11669
* 11652 1
* 5 70
= 11943 11944
spec 85 5 5892
spec 11945 122 11946
refl 11940
law 11948
subst 11942 11934 11630 11947 11949
+ 1 11937
= 11938 11951
spec 53 64 1630
refl 11935
law 11954
subst 11952 11933 64 11953 11955
subst 11939 11940 11793 11950 11956
* 11652 226
+ 11936 11943
= 11958 11959
* 11631 8
* 11631 5
* 11631 1
+ 11962 11963
= 11961 11964
all 11965
spec 74 64 1630
spec 11966 51 11967
spec 11960 122 11968
subst 11932 11935 11793 11957 11969
refl 11803
law 11971
subst 11931 11801 11793 11970 11972
subst 11807 11808 11794 11929 11973
* 11790 1
+ 11943 11915
= 11975 11976
* 11700 1
+ 11963 59
= 11978 11979
all 11980
spec 80 64 1630
spec 11981 11786 11982
spec 11977 5962 11983
subst 11792 11803 11794 11974 11984
subst 11792 11794 11650 11800 11985
* 11787 410
* 11790 672
= 11988 11975
= 672 1
spec 11407 51 11408
= 1 6007
= 6007 1
= 11192 203
add0 122
law 11995
refl 4193
law 11997
subst 11994 4192 122 11996 11998
addS 122 0
law 12000
subst 11993 4193 410 11999 12001
refl 1732
law 12003
subst 11992 1732 410 12002 12004
subst 11990 1732 5962 11991 12005
refl 11987
law 12007
subst 11989 410 5962 12006 12008
* 1 672
= 11643 12010
= 11642 1
+ 64 11632
+ 12013 17
+ 11652 11654
+ 12015 1
+ 11652 11683
= 12016 12017
spec 11779 11632 11780
spec 12018 17 12019
= 11642 4186
= 11641 1
* 1 11693
* 5 25
+ 11652 59
= 12024 12025
spec 73 5 11072
spec 12026 11631 12027
= 11641 59
= 11625 1
= 11625 42
spec 5896 17 5897
refl 556
law 12033
subst 12031 460 11631 12032 12034
subst 12030 11700 11693 11709 12035
refl 559
law 12037
subst 12029 556 11693 12036 12038
subst 12022 12023 12013 12028 12039
refl 560
law 12041
subst 12021 559 12013 12040 12042
subst 12012 12014 11787 12020 12043
refl 561
law 12045
subst 12011 560 11787 12044 12046
subst 11785 11987 11788 12009 12047
subst 11785 11788 11650 11986 12048
refl 562
law 12050
subst 11784 561 11650 12049 12051
subst 11646 11651 11640 11783 12052
subst 11645 562 11640 12053 12051
+ 11634 11693
+ 11632 12055
+ 11630 12056
+ 64 12057
+ 17 12058
+ 17 4476
+ 11657 12060
+ 11654 12061
+ 11653 12062
+ 11652 12063
+ 122 12064
= 12065 1
+ 17 12057
+ 64 12067
+ 122 12063
+ 11652 12069
= 12070 11669
= 12069 1
+ 17 12056
+ 11630 12073
+ 122 12062
+ 11653 12075
= 12076 11676
= 12075 1
+ 17 12055
+ 11632 12079
+ 122 12061
+ 11654 12081
= 12082 11683
= 12081 1
+ 11634 11694
+ 122 12060
+ 11657 12086
= 12087 11690
refl 12085
law 12089
subst 12088 11694 11636 11699 12090
+ 122 11690
+ 11657 123
= 12092 12093
spec 6003 11634 6004
spec 12094 11693 12095
subst 12084 12085 11637 12091 12096
refl 12080
law 12098
subst 12083 12079 11637 12097 12099
+ 122 11683
+ 11654 123
= 12101 12102
spec 6003 11632 6004
spec 12103 12055 12104
subst 12078 12080 11638 12100 12105
refl 12074
law 12107
subst 12077 12073 11638 12106 12108
+ 122 11676
+ 11653 123
= 12110 12111
spec 6003 11630 6004
spec 12112 12056 12113
subst 12072 12074 11639 12109 12114
refl 12068
law 12116
subst 12071 12067 11639 12115 12117
+ 122 11669
+ 11652 123
= 12119 12120
spec 6003 64 6004
spec 12121 12057 12122
subst 12066 12068 11640 12118 12123
= 11627 123
= 11626 1
+ 1 1068
+ 51 12127
* 12128 11693
+ 5 5888
+ 51 12130
* 12131 12060
= 12132 1
+ 11630 11812
+ 64 12134
+ 11693 12135
+ 11653 11814
+ 11652 12137
+ 12060 12138
= 12139 1
+ 11634 11631
+ 11632 12141
+ 11630 12142
+ 64 12143
+ 5 12144
+ 11657 4476
+ 11654 12146
+ 11653 12147
+ 11652 12148
+ 17 12149
= 12150 1
+ 5 12143
+ 64 12152
+ 17 12148
+ 11652 12154
= 12155 11669
= 12154 1
+ 5 12142
+ 11630 12158
+ 17 12147
+ 11653 12160
= 12161 11676
= 12160 1
+ 5 12141
+ 11632 12164
+ 17 12146
+ 11654 12166
= 12167 11683
+ 17 11690
+ 11657 25
= 12169 12170
spec 11261 11634 11262
spec 12171 11631 12172
refl 12165
law 12174
subst 12168 12164 12055 12173 12175
+ 17 11683
+ 11654 25
= 12177 12178
spec 11261 11632 11262
spec 12179 12141 12180
subst 12163 12165 12056 12176 12181
refl 12159
law 12183
subst 12162 12158 12056 12182 12184
+ 17 11676
+ 11653 25
= 12186 12187
spec 11261 11630 11262
spec 12188 12142 12189
subst 12157 12159 12057 12185 12190
refl 12153
law 12192
subst 12156 12152 12057 12191 12193
+ 17 11669
+ 11652 25
= 12195 12196
spec 11261 64 11262
spec 12197 12143 12198
subst 12151 12153 12058 12194 12199
+ 11631 12135
+ 5 12201
+ 4476 12138
+ 17 12203
= 12204 25
= 12203 1
+ 11631 12134
+ 64 12207
+ 4476 12137
+ 11652 12209
= 12210 11669
= 12209 1
+ 11631 11812
+ 11630 12213
+ 4476 11814
+ 11653 12215
= 12216 11676
= 12215 1
+ 11631 11634
+ 11632 12219
+ 4476 11657
+ 11654 12221
= 12222 11683
spec 11707 11634 11708
refl 12220
law 12225
subst 12223 12219 12141 12224 12226
+ 4476 11683
+ 11654 11705
= 12228 12229
+ 10851 8
+ 10851 1
+ 5 12232
= 12231 12233
all 12234
spec 34 11631 1630
spec 12235 11632 12236
spec 12230 11634 12237
subst 12218 12220 12142 12227 12238
refl 12214
law 12240
subst 12217 12213 12142 12239 12241
+ 4476 11676
+ 11653 11705
= 12243 12244
spec 12235 11630 12236
spec 12245 11812 12246
subst 12212 12214 12143 12242 12247
refl 12208
law 12249
subst 12211 12207 12143 12248 12250
+ 4476 11669
+ 11652 11705
= 12252 12253
spec 12235 64 12236
spec 12254 12134 12255
subst 12206 12208 12144 12251 12256
refl 12202
law 12258
subst 12205 12201 12144 12257 12259
+ 12060 1
+ 17 11705
= 12261 12262
spec 10925 11631 10926
spec 12263 12135 12264
subst 12140 12202 12145 12260 12265
subst 12140 12145 12058 12200 12266
* 51 11693
* 12127 11693
+ 12268 12269
* 51 12060
* 12130 12060
+ 12271 12272
= 12273 1
+ 11693 12269
+ 12060 12272
= 12276 12261
= 12272 1
+ 11630 11634
+ 12013 12279
+ 11653 11657
+ 12015 12281
= 12282 1
+ 11632 12279
+ 64 12284
+ 11654 12281
+ 11652 12286
= 12287 11669
+ 11654 11676
+ 11653 11683
= 12289 12290
+ 11744 1
+ 5 12292
= 11747 12293
all 12294
spec 34 11632 1630
spec 12295 11630 12296
spec 12291 11634 12297
refl 12285
law 12299
subst 12288 12284 12134 12298 12300
spec 12018 12279 12019
subst 12283 12285 12135 12301 12302
* 1068 11693
+ 12023 12304
* 5 12060
* 5888 12060
+ 12306 12307
= 12308 1
+ 12013 12304
+ 12015 12307
= 12311 12016
= 12307 1
* 1068 5
* 1068 11631
+ 12314 12315
* 5888 17
* 5888 4476
+ 12317 12318
= 12319 1
+ 11630 12315
+ 11653 12318
= 12322 11676
= 12318 1
* 122 11631
* 1 12325
* 137 4476
* 5 12327
= 12328 59
= 12327 1
* 460 122
* 5599 137
= 12332 4905
refl 12331
law 12334
subst 12333 460 11631 12032 12335
= 1 12332
* 5599 1
* 137 273
= 12338 12339
spec 5910 17 5911
spec 12340 122 12341
subst 12337 12331 12325 12342 12335
subst 12330 12331 11867 12336 12343
subst 12330 11867 11633 11878 12344
refl 12326
law 12346
subst 12329 12325 11633 12345 12347
spec 5891 11631 5893
subst 12324 12326 11634 12348 12349
refl 12321
law 12351
subst 12323 12315 11634 12350 12352
+ 1 12318
= 12319 12354
= 12317 1
* 1 158
* 5 156
= 12358 59
spec 5896 5 5897
refl 12357
law 12361
subst 12359 158 11629 12360 12362
spec 5891 5 5893
subst 12356 12357 11630 12363 12364
refl 12316
law 12366
subst 12355 12314 11630 12365 12367
subst 12320 12321 12279 12353 12368
* 5888 25
+ 12317 5889
= 12370 12371
* 17 327
* 12373 8
* 12373 5
* 12373 1
+ 12375 12376
= 12374 12377
all 12378
spec 74 1068 1630
spec 12379 5 12380
spec 12372 11631 12381
subst 12313 12316 12279 12369 12382
refl 12310
law 12384
subst 12312 12304 12279 12383 12385
+ 1 12307
= 12308 12387
refl 12305
law 12389
subst 12388 12023 12013 12028 12390
subst 12309 12310 12280 12386 12391
* 12130 1
+ 59 5889
= 12393 12394
spec 79 1068 11098
spec 12395 11693 12396
subst 12278 12305 12280 12392 12397
subst 12278 12280 12135 12303 12398
refl 12275
law 12400
subst 12277 12269 12135 12399 12401
+ 1 12272
= 12273 12403
= 12271 1
* 51 11631
+ 293 12406
* 51 4476
+ 6730 12408
= 12409 1
+ 5 12406
+ 17 12408
= 12412 25
spec 56 11631 1630
refl 12411
law 12415
subst 12413 12406 11631 12414 12416
+ 1 12408
= 12409 12418
spec 56 5 1630
refl 12407
law 12421
subst 12419 293 5 12420 12422
subst 12410 12411 11693 12417 12423
* 51 25
+ 6730 55
= 12425 12426
spec 4386 5 4387
spec 12427 11631 12428
subst 12405 12407 11693 12424 12429
refl 12270
law 12431
subst 12404 12268 11693 12430 12432
subst 12274 12275 12136 12402 12433
* 12131 1
+ 55 12393
= 12435 12436
spec 2767 12127 2768
spec 12437 11693 12438
subst 12133 12270 12136 12434 12439
subst 12133 12136 12058 12267 12440
* 12128 556
* 12131 11625
= 12443 12435
refl 12442
law 12445
subst 12444 556 11693 12036 12446
* 1 11625
= 11626 12448
= 777 1
+ 12127 51
+ 12130 51
= 12452 1
+ 51 1068
+ 1 12454
+ 5 226
= 12456 3118
spec 34 1 1630
spec 33 51 12458
spec 12457 1068 12459
+ 1068 51
+ 1 12461
+ 5888 51
+ 5 12463
= 12464 8
+ 5888 1
+ 1 5888
= 12466 12467
spec 15 1068 1630
spec 12468 51 12469
refl 12462
law 12471
subst 12465 12461 12454 12470 12472
+ 12130 1
+ 5 12466
= 12474 12475
spec 22 1068 10968
spec 12476 51 12477
subst 12453 12462 12455 12473 12478
subst 12453 12455 12128 12460 12479
s 12127
= 1 12452
+ 12127 0
s 12483
+ 12130 0
s 12485
= 12486 203
add0 12127
law 12488
refl 12484
law 12490
subst 12487 12483 12127 12489 12491
addS 12127 0
law 12493
subst 12453 12484 12481 12492 12494
refl 12451
law 12496
subst 12482 12451 12481 12495 12497
= 777 203
= 679 1
* 5962 1
* 5995 5
= 12502 1
+ 55 273
+ 293 5148
= 12505 1
+ 1 273
+ 5 5148
= 12508 8
refl 12507
law 12510
subst 12509 273 1068 5898 12511
+ 1 5148
= 12505 12513
refl 12504
law 12515
subst 12514 55 1 4993 12516
subst 12506 12507 12127 12512 12517
* 5995 1
+ 55 3888
= 12519 12520
spec 2767 122 2768
spec 12521 1 12522
subst 12503 12504 12127 12518 12523
= 679 64
refl 415
law 12526
subst 12525 410 5962 12006 12527
subst 12500 12501 12127 12524 12528
refl 555
law 12530
subst 12499 415 12127 12529 12531
subst 12450 12481 12451 12498 12532
subst 12450 12451 12128 12480 12533
refl 557
law 12535
subst 12449 555 12128 12534 12536
subst 12126 12442 12129 12447 12537
subst 12126 12129 12058 12441 12538
refl 558
law 12540
subst 12125 557 12058 12539 12541
subst 11628 12059 11640 12124 12542
subst 11628 11640 562 12054 12543
gen 12544
gen 12545
gen 12546
gen 12547
mp 567 11624 12548
intro 12549
imp 534 10372
all 12551
imp 12552 89
all 12553
imp 12554 89
imp 214 12555
all 12556
spec 12556 1 1630
spec 102 1 1630
mp 102 12558 12559
intro 12560
imp 414 10372
all 12562
imp 12563 89
all 12564
imp 12565 89
imp 490 12566
imp 12556 12567
all 12568
= 7 0
imp 12570 89
all 12571
imp 12572 89
imp 12573 545
all 12574
imp 12575 89
all 12576
imp 12577 89
imp 107 12578
ind 12556
* 6 122
s 12581
* 12582 1
* 313 0
s 12584
= 12583 12585
imp 12586 89
all 12587
imp 12588 89
imp 12573 12589
all 12590
spec 12576 0 1630
spec 191 1 1630
imp 107 196
imp 311 12594
= 776 17
imp 12596 89
all 12597
imp 12598 89
imp 118 6837
imp 12599 12600
all 12601
spec 135 203 1630
spec 12602 0 12603
spec 12595 1 12604
mp 12573 12605 1630
spec 107 1 1630
mp 107 12606 12607
mp 190 12593 12608
intro 12609
dne 12610
intro 12611
gen 12612
mp 12591 12592 12613
intro 12614
intro 12615
mp 12579 12580 12616
spec 9563 5 9564
mp 112 12618 9566
mp 490 12619 1630
mp 214 1630 12620
= 7 672
imp 12622 89
all 12623
imp 12624 89
* 1388 17
s 12626
= 10382 12627
imp 12628 89
all 12629
imp 12630 89
imp 12625 12631
all 12632
imp 12633 89
all 12634
imp 12635 89
* 495 5
= 12637 10593
imp 12638 89
all 12639
imp 12640 89
imp 12641 89
all 12642
= 123 122
imp 12644 89
all 12645
imp 12646 89
* 625 5
= 12648 10604
imp 12649 89
all 12650
imp 12651 89
imp 12652 89
all 12653
imp 12654 89
imp 10363 12655
imp 10532 12656
imp 9049 12657
imp 1286 12658
imp 8604 9092
imp 230 12660
all 12661
* 796 5
s 10629
= 12663 12664
imp 12665 89
all 12666
imp 12667 89
imp 12668 89
all 12669
imp 12670 89
imp 490 12671
imp 9173 12672
imp 12662 12673
imp 3344 12674
all 12675
= 59 801
imp 12677 89
all 12678
imp 12679 89
imp 475 12680
imp 230 12681
all 12682
* 829 5
* 8300 1
s 12685
= 12684 12686
imp 12687 89
all 12688
imp 12689 89
imp 12690 89
all 12691
imp 12692 89
imp 490 12693
imp 486 12694
imp 12683 12695
imp 3488 12696
all 12697
all 12698
spec 511 122 1630
spec 12699 17 12700
spec 12676 17 12701
spec 12659 5 12702
mp 471 12703 1630
mp 482 12704 1630
spec 102 17 1630
mp 12647 12705 12706
mp 851 12707 1630
= 7 674
imp 12709 89
all 12710
imp 12711 89
* 10734 17
s 12713
= 10766 12714
imp 12715 89
all 12716
imp 12717 89
imp 12712 12718
all 12719
imp 12720 89
all 12721
imp 12722 89
= 7 900
imp 12724 89
all 12725
imp 12726 89
* 9313 1
* 9344 17
s 12729
= 12728 12730
imp 12731 89
all 12732
imp 12733 89
imp 12727 12734
all 12735
imp 12736 89
all 12737
imp 12738 89
* 137 12714
+ 12740 17
* 10734 12741
s 12742
= 10766 12743
imp 12744 89
all 12745
imp 12746 89
imp 12712 12747
all 12748
* 17 10593
+ 12750 1
spec 12737 12751 1630
* 829 1
= 12753 5
imp 12754 89
all 12755
imp 12756 89
s 10843
* 10431 12758
* 122 12758
+ 12760 5
* 1388 12761
s 12762
= 1 12743
* 10734 1
s 12765
* 137 12766
+ 12767 1
* 10734 12768
s 12769
* 10736 12766
= 12770 12771
* 9344 1
s 12773
* 5 12774
+ 12775 1
* 9344 12776
s 12777
* 9344 5
s 12779
* 12780 12774
= 12778 12781
all 12782
spec 522 1388 1630
spec 12783 122 12784
spec 12772 5 12785
refl 12763
law 12787
subst 12764 12763 12759 12786 12788
imp 3877 89
* 10736 12714
= 10766 12791
imp 12792 89
all 12793
imp 12794 89
* 9344 327
s 12796
= 12753 12797
imp 12798 89
all 12799
imp 12800 89
* 12797 5
= 12753 12802
imp 12803 89
all 12804
imp 12805 89
imp 12801 12806
= 10686 17
imp 12808 89
all 12809
imp 12810 89
= 10686 69
imp 12812 89
all 12813
imp 12814 89
imp 12811 12815
all 12816
* 203 623
s 12818
spec 387 12819 1630
spec 12817 10431 12820
spec 12807 12758 12821
= 12728 12797
imp 12823 89
all 12824
imp 12825 89
imp 10763 12826
spec 12827 1 1630
spec 219 137 10315
spec 390 1 1630
spec 389 137 12830
mp 12712 12831 1630
mp 8451 12829 12832
mp 12790 12833 1630
mp 1338 12828 12834
mp 10770 12822 12835
mp 12795 1630 12836
intro 12837
* 9344 122
s 12839
* 12797 12840
= 12728 12841
imp 12842 89
all 12843
imp 12844 89
subst 1669 1 137 1630 4833
* 900 801
s 12847
* 12848 1
= 12849 5
imp 12850 89
all 12851
imp 12852 89
* 12758 10431
= 1 12791
* 10736 1
* 1 10736
= 12856 12857
spec 66 10431 1630
spec 12858 12758 12859
refl 12759
law 12861
subst 12855 12759 12854 12860 12862
* 8270 1
= 12864 12714
imp 12865 89
all 12866
imp 12867 89
= 12849 12840
imp 12869 89
all 12870
imp 12871 89
* 12840 5
= 12849 12873
imp 12874 89
all 12875
imp 12876 89
imp 12872 12877
* 1866 834
s 12879
* 12880 1
= 12881 17
imp 12882 89
all 12883
imp 12884 89
= 12881 69
imp 12886 89
all 12887
imp 12888 89
imp 12885 12889
all 12890
spec 387 8241 1630
spec 12891 12758 12892
spec 12878 10431 12893
* 8241 17
= 12895 12758
spec 12866 17 1630
mp 12896 12897 1630
intro 12898
mp 12868 12894 12899
subst 12853 12854 12759 12863 12900
subst 12845 137 1 12846 12901
mp 12795 1630 12902
intro 12903
mp 12790 12838 12904
intro 12905
dne 12906
subst 12757 12759 12763 12789 12907
intro 12908
gen 12909
mp 12749 12752 12910
intro 12911
mp 12739 1630 12912
intro 12913
gen 12914
mp 12640 1630 12915
intro 12916
dne 12917
mp 12723 1630 12918
intro 12919
gen 12920
mp 12643 12708 12921
intro 12922
dne 12923
mp 12636 1630 12924
intro 12925
gen 12926
mp 12554 12621 12927
intro 12928
dne 12929
intro 12930
intro 12931
gen 12932
mp 12569 12617 12933
mp 12557 12561 12934
intro 12935
intro 12936
gen 12937
gen 12938
mp 554 12550 12939
intro 12940
s 158
* 17 12942
+ 12943 5
* 122 12944
s 12945
= 12946 1
* 5 1622
* 1 12948
+ 7250 11652
+ 12949 12950
+ 51 12951
s 460
* 12953 12942
= 1 12954
= 12954 1
+ 51 11652
+ 51 7250
* 12957 12958
+ 51 11631
+ 51 11629
* 12960 12961
= 12962 1
+ 12949 11652
+ 12958 12964
* 5 11633
+ 12966 11631
+ 12961 12967
= 12968 1
+ 7250 12964
+ 51 12970
+ 11629 12967
+ 51 12972
= 12973 226
+ 12966 1
+ 11629 12975
+ 11629 1
+ 12966 12977
= 12976 12978
+ 7419 8
+ 7419 1
+ 5 12981
= 12980 12982
all 12983
spec 34 7250 1630
spec 12984 12949 12985
spec 12979 11652 12986
refl 12971
law 12988
subst 12974 12970 12951 12987 12989
+ 12961 1
+ 51 12977
= 12991 12992
spec 3120 7250 3121
spec 12993 12964 12994
subst 12969 12971 12952 12990 12995
* 51 12958
* 11652 12958
+ 12997 12998
* 51 12961
* 11631 12961
+ 13000 13001
= 13002 1
+ 12958 12998
+ 12961 13001
= 13005 12991
= 13001 1
+ 11652 12949
+ 11631 1
+ 1 11631
= 13009 13010
spec 15 11652 1630
spec 13011 12949 13012
* 11652 7250
+ 11936 13014
* 11631 51
* 11631 11629
+ 13016 13017
= 13018 1
+ 11652 13014
+ 11631 13017
= 13021 13009
= 13017 1
* 1 1622
* 5 13024
* 5 1303
* 17 13026
= 13027 1
* 64 1622
spec 11945 1622 11946
* 59 1622
* 69 1303
* 1 1303
= 13032 13033
= 70 7250
spec 66 5 1630
spec 13035 1 13036
refl 13031
law 13038
subst 13034 59 64 13037 13039
= 1 13032
* 158 1
* 122 59
= 13042 13043
all 13044
spec 86 5 1630
spec 13045 1 13046
spec 84 1622 13047
subst 13041 13031 13025 13048 13039
subst 13028 13031 13029 13040 13049
subst 13028 13029 12949 13030 13050
* 17 7250
* 5 13052
* 122 11629
* 17 13054
= 13055 70
= 13054 1
* 7250 17
* 11629 1
* 5 273
= 13059 13060
spec 85 17 5892
spec 13061 17 13062
* 70 17
* 158 122
= 13065 1068
= 273 1068
spec 66 17 1630
spec 13067 1 13068
refl 13064
law 13070
subst 13066 70 7250 13069 13071
= 1 13065
spec 11875 1 11876
spec 13044 17 13074
subst 13073 13064 13052 13075 13071
subst 13057 13064 13058 13072 13076
subst 13057 13058 13024 13063 13077
refl 13053
law 13079
subst 13056 13052 13024 13078 13080
* 17 273
= 11963 13082
spec 13045 17 13046
spec 13083 7250 13084
subst 13023 13053 13025 13081 13085
subst 13023 13025 12949 13051 13086
refl 13020
law 13088
subst 13022 13014 12949 13087 13089
+ 1 13017
= 13018 13091
spec 53 11652 1630
refl 13015
law 13094
subst 13092 11936 11652 13093 13095
subst 13019 13020 13008 13090 13096
* 11631 226
+ 13016 11963
= 13098 13099
* 4476 8
* 4476 5
+ 13102 11872
= 13101 13103
all 13104
spec 74 11652 1630
spec 13105 51 13106
spec 13100 7250 13107
subst 13007 13015 13008 13097 13108
subst 13007 13008 12964 13013 13109
refl 13004
law 13111
subst 13006 12998 12964 13110 13112
+ 1 13001
= 13002 13114
= 13000 1
* 51 7250
+ 4365 13117
* 51 11629
+ 4365 13119
= 13120 1
+ 51 13117
+ 51 13119
= 13123 226
spec 56 7250 1630
refl 13122
law 13126
subst 13124 13117 7250 13125 13127
+ 1 13119
= 13120 13129
refl 13118
law 13131
subst 13130 4365 51 4370 13132
subst 13121 13122 12958 13128 13133
spec 4382 7250 4388
subst 13116 13118 12958 13134 13135
refl 12999
law 13137
subst 13115 12997 12958 13136 13138
subst 13003 13004 12965 13113 13139
* 12960 1
+ 55 11963
= 13141 13142
spec 2767 11652 2768
spec 13143 12958 13144
subst 12963 12999 12965 13140 13145
subst 12963 12965 12952 12996 13146
* 12957 513
* 12960 12942
= 13149 13141
= 12942 1
+ 7250 51
+ 1 11629
= 12977 13153
spec 15 7250 1630
spec 13154 51 13155
s 7250
+ 11629 51
= 1 13158
= 13158 1
+ 7250 0
s 13161
+ 11629 0
s 13163
= 13164 203
add0 7250
law 13166
refl 13162
law 13168
subst 13165 13161 7250 13167 13169
addS 7250 0
law 13171
subst 13160 13162 13157 13170 13172
refl 13152
law 13174
subst 13159 13152 13157 13173 13175
= 12942 203
refl 513
law 13178
subst 13177 70 7250 13069 13179
subst 13151 13157 13152 13176 13180
subst 13151 13152 12958 13156 13181
refl 13148
law 13183
subst 13150 513 12958 13182 13184
* 1 12942
= 12954 13186
= 12953 1
+ 11652 51
spec 13011 51 13012
s 11652
+ 11631 51
= 1 13192
= 13192 1
+ 11652 0
s 13195
+ 11631 0
s 13197
= 13198 203
add0 11652
law 13200
refl 13196
law 13202
subst 13199 13195 11652 13201 13203
addS 11652 0
law 13205
subst 13194 13196 13191 13204 13206
refl 13189
law 13208
subst 13193 13189 13191 13207 13209
= 12953 203
spec 13067 5 13068
refl 518
law 13213
subst 13211 69 11652 13212 13214
subst 13188 13191 13189 13210 13215
subst 13188 13189 12957 13190 13216
refl 519
law 13218
subst 13187 518 12957 13217 13219
subst 12956 13148 12959 13185 13220
subst 12956 12959 12952 13147 13221
subst 12955 519 12952 13222 13219
+ 12951 51
+ 11629 11631
+ 12966 13225
+ 13226 51
= 13227 1
+ 51 12950
+ 12949 13229
+ 12966 226
+ 51 12975
= 13231 13232
* 17 11656
+ 13234 8
+ 13234 1
+ 5 13236
= 13235 13237
all 13238
spec 34 12949 1630
spec 13239 51 13240
spec 13233 12950 13241
+ 12950 51
+ 12949 13243
+ 13225 51
+ 12966 13245
= 13246 12975
= 13245 1
+ 7250 12957
+ 11629 226
= 13250 12992
spec 12984 51 12985
spec 13251 11652 13252
+ 7250 13189
+ 11629 13192
= 13255 12977
refl 13254
law 13257
subst 13256 13189 12957 13190 13258
+ 13225 1
+ 11629 13009
= 13260 13261
+ 7419 5
+ 13263 1
= 13264 12980
all 13265
spec 23 7250 1630
spec 13266 11652 13267
spec 13262 51 13268
subst 13248 13254 13249 13259 13269
subst 13248 13249 13229 13253 13270
refl 13244
law 13272
subst 13247 13243 13229 13271 13273
+ 13226 1
+ 12966 13260
= 13275 13276
+ 13234 5
+ 13278 1
= 13279 13235
all 13280
spec 23 12949 1630
spec 13281 12950 13282
spec 13277 51 13283
subst 13228 13244 13230 13274 13284
subst 13228 13230 12952 13242 13285
s 12951
= 1 13227
+ 12951 0
s 13289
+ 13226 0
s 13291
= 13292 203
add0 12951
law 13294
refl 13290
law 13296
subst 13293 13289 12951 13295 13297
addS 12951 0
law 13299
subst 13228 13290 13287 13298 13300
refl 13224
law 13302
subst 13288 13224 13287 13301 13303
= 12946 203
= 12945 1
* 1 11652
+ 13307 5
+ 1 13308
* 17 13309
* 5 11631
+ 13311 17
+ 5 13312
* 122 13313
= 13314 1
* 17 13308
+ 70 13316
* 122 13312
+ 158 13318
= 13319 1
+ 7250 13316
+ 11629 13318
= 13322 12977
= 13318 1
* 17 13307
+ 13325 69
* 122 13311
+ 13327 460
= 13328 1
+ 12949 69
+ 12966 460
= 13331 12975
refl 13330
law 13333
subst 13332 69 11652 13212 13334
+ 1 460
= 13328 13336
= 13327 1
* 17 11652
* 1 13339
* 5 12325
= 13341 59
= 12325 1
* 11652 17
spec 13083 17 13084
* 69 17
= 12331 1068
refl 13346
law 13348
subst 13347 69 11652 13212 13349
= 1 12331
* 460 1
* 122 70
= 13352 13353
spec 11875 5 11876
spec 13354 17 13355
subst 13351 13346 13339 13356 13349
subst 13343 13346 13344 13350 13357
subst 13343 13344 12948 13345 13358
refl 13340
law 13360
subst 13342 13339 12948 13359 13361
* 7250 11652
spec 13061 11652 13062
* 70 11652
* 158 11631
= 13366 11632
refl 13365
law 13368
subst 13367 70 7250 13069 13369
= 1 13366
spec 13044 11652 13074
subst 13371 13365 13325 13372 13369
subst 13338 13365 13363 13370 13373
subst 13338 13363 13340 13364 13374
subst 13338 13340 12949 13362 13375
refl 13326
law 13377
subst 13337 13325 12949 13376 13378
subst 13329 13330 12964 13335 13379
+ 13311 1
* 122 13381
+ 13327 273
= 13382 13383
spec 11845 13307 11846
spec 13384 5 13385
subst 13324 13326 12964 13380 13386
refl 13321
law 13388
subst 13323 13316 12964 13387 13389
+ 1 13318
= 13319 13391
refl 13317
law 13393
subst 13392 70 7250 13069 13394
subst 13320 13321 12970 13390 13395
spec 11845 1 11846
spec 11035 13308 13397
subst 13315 13317 12970 13396 13398
subst 13315 12970 12951 12987 13399
= 12945 273
= 12944 1
+ 13308 1
+ 13312 5
= 13404 1
+ 13307 13
+ 13311 8
+ 5 13381
= 13407 13408
* 17 4476
+ 13410 8
+ 13410 1
+ 5 13412
= 13411 13413
all 13414
spec 34 13307 1630
spec 13415 1 13416
spec 13409 5 13417
+ 13307 8
+ 13311 18
= 13420 13381
refl 13419
law 13422
subst 13421 8 13 11219 13423
+ 13312 1
+ 13311 25
= 13425 13426
+ 13410 5
+ 13428 1
= 13429 13411
all 13430
spec 23 13307 1630
spec 13431 5 13432
spec 13427 1 13433
subst 13405 13419 13406 13424 13434
subst 13405 13406 13309 13418 13435
= 12944 13
= 12943 1
* 5 12958
* 17 12961
= 13440 1
+ 5 13307
spec 10341 13307 10342
* 5 7250
+ 11019 13444
* 17 11629
+ 11022 13446
= 13447 1
+ 5 13444
+ 17 13446
= 13450 25
= 13446 1
* 64 17
spec 11945 17 11946
* 59 17
* 69 122
= 13456 1068
refl 13455
law 13458
subst 13457 59 64 13037 13459
= 1 13456
spec 84 17 13047
subst 13461 13455 13444 13462 13459
subst 13452 13455 13453 13460 13463
subst 13452 13453 13307 13454 13464
refl 13449
law 13466
subst 13451 13444 13307 13465 13467
+ 1 13446
= 13447 13469
refl 13445
law 13471
subst 13470 11019 5 5692 13472
subst 13448 13449 13442 13468 13473
spec 11051 7250 11052
subst 13441 13445 13442 13474 13475
subst 13441 13442 13308 13443 13476
= 12943 70
refl 514
law 13479
subst 13478 513 12958 13182 13480
subst 13438 13439 13308 13477 13481
refl 515
law 13483
subst 13437 514 13308 13482 13484
subst 13402 13403 13309 13436 13485
refl 516
law 13487
subst 13401 515 13309 13486 13488
subst 13306 13310 12951 13400 13489
refl 517
law 13491
subst 13305 516 12951 13490 13492
subst 12947 13287 13224 13304 13493
subst 12947 13224 12952 13286 13494
subst 12947 12952 519 13223 13495
gen 13496
gen 13497
gen 13498
mp 523 12941 13499
intro 13500
* 7625 5
* 8241 1
s 13503
= 13502 13504
imp 13505 89
all 13506
imp 13507 89
imp 13508 89
all 13509
imp 13510 89
= 58 327
imp 13512 89
all 13513
spec 9048 203 1630
spec 367 1 1630
mp 367 13515 13516
= 123 137
imp 13518 89
all 13519
imp 13520 89
imp 746 196
imp 8903 13522
spec 12602 17 12603
spec 13523 122 13524
+ 203 5
= 13526 17
spec 532 5 1630
+ 6 17
= 13529 1
+ 51 13
+ 178 5
= 1 13532
= 13532 1
+ 4183 5
= 13535 1
+ 51 18
= 13537 226
refl 3118
law 13539
subst 13538 8 13 11219 13540
+ 4183 1
+ 51 25
= 13542 13543
spec 3120 5 3121
spec 13544 1 13545
subst 13536 3118 13531 13541 13546
= 13532 13
= 178 1
+ 5 51
spec 10341 51 10342
= 1 1773
= 1773 1
+ 5 0
s 13554
= 4191 203
add0 5
law 13557
refl 13555
law 13559
subst 13556 13554 5 13558 13560
addS 5 0
law 13562
subst 13553 13555 6 13561 13563
refl 13550
law 13565
subst 13552 13550 6 13564 13566
subst 13549 13550 2763 13551 13567
refl 7
law 13569
subst 13548 6 2763 13568 13570
subst 13534 3117 13531 13547 13571
subst 13533 7 13531 13572 13570
+ 226 5
spec 3120 1 3121
spec 3119 5 13575
= 13529 42
= 6 1
spec 15 1 1630
spec 14 51 13579
= 1 13550
= 13550 1
s 1716
= 13555 203
add0 1
law 13585
refl 13583
law 13587
subst 13584 1716 1 13586 13588
addS 1 0
law 13590
subst 13582 13583 203 13589 13591
refl 4155
law 13593
subst 13581 4155 203 13592 13594
subst 13578 4155 226 13580 13595
refl 13526
law 13597
subst 13577 203 226 13596 13598
subst 13530 13574 13531 13576 13599
subst 13530 13531 7 13573 13600
subst 13530 7 17 1630 13601
mp 13527 13528 13602
intro 13603
mp 534 13525 13604
mp 13521 13605 1630
mp 10363 13517 13606
* 9195 5
s 12864
= 13608 13609
imp 13610 89
all 13611
imp 13612 89
imp 13613 89
all 13614
imp 13615 89
* 7625 1
* 7624 7624
* 7624 13618
s 13619
= 13617 13620
imp 13621 89
all 13622
= 226 7624
imp 13624 89
all 13625
imp 13626 89
spec 458 491 1630
= 226 679
imp 13629 89
all 13630
imp 13631 89
imp 230 13632
imp 10540 13633
spec 379 178 1630
spec 13634 327 13635
mp 10536 13636 10571
mp 3344 13637 1630
mp 13627 13628 13638
* 1373 5
s 12849
= 13640 13641
imp 13642 89
all 13643
imp 13644 89
imp 13645 89
all 13646
imp 13647 89
* 672 17
* 672 9194
* 13649 13650
+ 13651 5
* 9195 13652
= 13653 13609
imp 13654 89
all 13655
imp 13656 89
* 410 7624
* 5232 13658
+ 13659 1
spec 13646 13660 1630
* 7625 13660
* 8241 13659
s 13663
= 13662 13664
spec 13655 13659 1630
= 13653 1
* 7625 13659
+ 13668 13617
* 9195 13651
+ 13670 13608
= 13671 1
+ 13668 13620
* 9194 9194
* 9194 13674
s 13675
+ 13670 13676
= 13677 1
* 624 13659
s 13679
+ 13668 13680
* 8179 13651
s 13682
+ 13670 13683
= 13684 1
+ 7625 624
* 13686 13659
s 13687
+ 9195 8179
* 13689 13651
s 13690
* 1 13651
s 13692
= 13691 13693
= 1 8270
= 8270 1
+ 410 178
* 13697 623
s 13698
+ 672 410
* 13700 630
s 13701
= 13702 1
+ 7624 624
s 13704
= 1 13689
+ 9195 1
+ 9194 1
s 13708
= 13707 13709
spec 11 7624 1630
spec 13710 624 13711
refl 13686
law 13713
subst 13706 13686 13705 13712 13714
= 13702 203
* 13700 1
+ 682 415
= 13717 13718
+ 674 5
* 13720 1
+ 9791 59
= 13721 13722
all 13723
spec 80 410 1630
spec 13724 178 13725
spec 13719 623 13726
refl 13699
law 13728
subst 13716 13698 13704 13727 13729
subst 13703 13705 13686 13715 13730
s 5784
= 8270 13732
+ 410 17
s 13734
= 1 13700
addS 410 17
law 13737
refl 13697
law 13739
subst 13736 13697 13735 13738 13740
= 674 203
+ 672 122
= 1 13743
refl 13734
law 13745
subst 13744 13734 137 1630 13746
refl 672
law 13748
subst 13742 137 13734 13747 13749
subst 11188 13735 13697 13741 13750
refl 8241
law 13752
subst 13733 672 13697 13751 13753
subst 13696 13699 13686 13731 13754
subst 13695 8241 13686 13755 13753
refl 13688
law 13757
subst 13694 13686 8241 13756 13758
+ 13668 13679
s 13760
+ 13670 13682
s 13762
= 13763 203
= 1 13690
* 13689 1
* 9195 1
* 8179 1
+ 13767 13768
= 13766 13769
+ 1373 5
* 13771 1
* 1373 1
+ 13773 59
= 13772 13774
all 13775
spec 80 7625 1630
spec 13776 624 13777
spec 13770 13659 13778
refl 13687
law 13780
subst 13765 13687 13760 13779 13781
refl 13761
law 13783
subst 13764 13760 13687 13782 13784
addS 13668 13679
law 13786
subst 13685 13761 13688 13785 13787
subst 13685 13688 13664 13759 13788
+ 13670 203
= 13677 13790
= 1 13682
= 13682 1
* 178 5232
* 623 13658
* 13794 13795
* 630 13650
* 1 13797
= 13798 13675
* 410 13649
= 1 13800
= 13800 1
* 178 5
* 410 13803
* 410 17
* 672 13805
= 13806 682
refl 13804
law 13808
subst 13807 13803 623 1630 13809
+ 13311 11629
+ 11652 13811
+ 5 13812
= 1 13806
= 13806 1
+ 5 11652
* 5962 13816
* 5995 11635
= 13818 1
+ 13816 13811
+ 11635 1
+ 17 13009
= 13821 13822
spec 10925 11652 10926
spec 13823 13811 13824
* 51 13816
* 122 13816
+ 13826 13827
* 51 11635
* 137 11635
+ 13829 13830
= 13831 1
+ 13816 13827
+ 11635 13830
= 13834 13821
= 13830 1
+ 11629 13311
+ 1 7419
= 12981 13838
spec 15 11629 1630
spec 13839 13311 13840
* 122 11652
+ 158 13842
* 137 11631
+ 156 13844
= 13845 1
+ 11629 13842
+ 7419 13844
= 13848 12981
= 13844 1
* 5 460
* 17 5599
= 13852 70
refl 13851
law 13854
subst 13853 460 11631 12032 13855
* 11629 17
* 7419 1
* 17 3888
= 13858 13859
spec 13045 122 13046
spec 13860 17 13861
* 158 17
* 156 122
= 13864 1068
refl 13863
law 13866
subst 13865 158 11629 12360 13867
= 1 13864
* 156 1
* 137 70
= 13870 13871
spec 5910 5 5911
spec 13872 17 13873
subst 13869 13863 13842 13874 13867
subst 13850 13863 13857 13868 13875
subst 13850 13857 13851 13862 13876
subst 13850 13851 13311 13856 13877
refl 13847
law 13879
subst 13849 13842 13311 13878 13880
+ 1 13844
= 13845 13882
refl 13843
law 13884
subst 13883 158 11629 12360 13885
subst 13846 13847 13837 13881 13886
* 137 25
+ 156 3888
= 13888 13889
* 327 8
+ 5906 2801
= 13891 13892
all 13893
spec 74 122 1630
spec 13894 5 13895
spec 13890 11652 13896
subst 13836 13843 13837 13887 13897
subst 13836 13837 13811 13841 13898
refl 13833
law 13900
subst 13835 13827 13811 13899 13901
+ 1 13830
= 13831 13903
= 13829 1
* 51 11652
+ 293 13906
+ 6730 12406
= 13908 1
+ 5 13906
+ 17 12406
= 13911 25
spec 56 11652 1630
refl 13910
law 13914
subst 13912 13906 11652 13913 13915
+ 1 12406
= 13908 13917
refl 13907
law 13919
subst 13918 293 5 12420 13920
subst 13909 13910 13816 13916 13921
spec 12427 11652 12428
subst 13905 13907 13816 13922 13923
refl 13828
law 13925
subst 13904 13826 13816 13924 13926
subst 13832 13833 13820 13902 13927
spec 12521 13816 12522
subst 13819 13828 13820 13928 13929
subst 13819 13820 13813 13825 13930
* 5962 13803
* 5995 13805
= 13933 12519
= 13805 1
* 4183 5
* 5962 17
= 13937 1
+ 293 69
+ 6730 460
= 13940 1
+ 5 69
+ 17 460
= 13943 25
refl 13942
law 13945
subst 13944 69 11652 13212 13946
= 13940 13336
refl 13939
law 13949
subst 13948 293 5 12420 13950
subst 13941 13942 13816 13947 13951
= 12501 12504
spec 2767 17 2768
spec 13953 5 13954
subst 13938 13939 13816 13952 13955
= 13805 7250
refl 13803
law 13958
subst 13957 178 4183 4204 13959
subst 13935 13936 13816 13956 13960
refl 13932
law 13962
subst 13934 13803 13816 13961 13963
* 1 13805
= 13806 13965
subst 13966 410 5962 12006 13809
subst 13815 13932 13817 13964 13967
subst 13815 13817 13813 13931 13968
subst 13814 13804 13813 13969 13809
+ 5 11629
* 4183 13971
+ 17 7419
* 5962 13973
= 13974 1
+ 11652 13311
+ 13971 13976
+ 11631 13410
+ 13973 13978
= 13979 1
+ 11629 13976
+ 5 13981
+ 7419 13978
+ 17 13983
= 13984 25
= 13983 1
+ 11652 13837
+ 7419 13410
+ 11631 13988
= 13989 13009
refl 13987
law 13991
subst 13990 13837 13811 13841 13992
+ 7419 13009
+ 11631 12981
= 13994 13995
+ 908 8
+ 908 1
+ 5 13998
= 13997 13999
all 14000
spec 34 11629 1630
spec 14001 11652 14002
spec 13996 13311 14003
subst 13986 13987 13812 13993 14004
refl 13982
law 14006
subst 13985 13981 13812 14005 14007
+ 13973 1
+ 17 12981
= 14009 14010
spec 10925 11629 10926
spec 14011 13976 14012
subst 13980 13982 13813 14008 14013
* 51 13971
* 17 13971
+ 14015 14016
* 51 13973
* 122 13973
+ 14018 14019
= 14020 1
+ 13971 14016
+ 13973 14019
= 14023 14009
= 14019 1
+ 69 13446
* 122 7419
+ 460 14027
= 14028 1
+ 11652 13446
+ 11631 14027
= 14031 13009
= 14027 1
* 11652 122
spec 13083 122 13084
* 460 137
= 14036 4905
refl 13456
law 14038
subst 14037 69 11652 13212 14039
= 1 14036
spec 13354 122 13355
subst 14041 13456 13446 14042 14039
subst 14033 13456 14034 14040 14043
subst 14033 14034 13311 14035 14044
refl 14030
law 14046
subst 14032 13446 13311 14045 14047
+ 1 14027
= 14028 14049
refl 14026
law 14051
subst 14050 69 11652 13212 14052
subst 14029 14030 13976 14048 14053
* 122 25
+ 460 273
= 14055 14056
spec 11845 5 11846
spec 14057 11629 14058
subst 14025 14026 13976 14054 14059
refl 14022
law 14061
subst 14024 14016 13976 14060 14062
+ 1 14019
= 14020 14064
= 14018 1
+ 293 13119
* 51 7419
+ 6730 14068
= 14069 1
+ 5 13119
+ 17 14068
= 14072 25
spec 56 11629 1630
refl 14071
law 14075
subst 14073 13119 11629 14074 14076
+ 1 14068
= 14069 14078
refl 14067
law 14080
subst 14079 293 5 12420 14081
subst 14070 14071 13971 14077 14082
spec 12427 11629 12428
subst 14066 14067 13971 14083 14084
refl 14017
law 14086
subst 14065 14015 13971 14085 14087
subst 14021 14022 13977 14063 14088
spec 13953 13971 13954
subst 13975 14017 13977 14089 14090
subst 13975 13977 13813 14014 14091
* 4183 5232
* 5962 13649
= 14094 12501
= 13649 1
* 5962 5
* 5995 17
= 14098 1
+ 293 158
+ 6730 156
= 14101 1
+ 5 158
+ 17 156
= 14104 25
refl 14103
law 14106
subst 14105 158 11629 12360 14107
+ 1 156
= 14101 14109
refl 14100
law 14111
subst 14110 293 5 12420 14112
subst 14102 14103 13971 14108 14113
spec 12521 5 12522
subst 14099 14100 13971 14114 14115
= 13649 7250
refl 5232
law 14118
subst 14117 410 5962 12006 14119
subst 14096 14097 13971 14116 14120
refl 14093
law 14122
subst 14095 5232 13971 14121 14123
* 1 13649
= 13800 14125
refl 13794
law 14127
subst 14126 178 4183 4204 14128
subst 13802 14093 13972 14124 14129
subst 13802 13972 13813 14092 14130
subst 13802 13813 13804 13970 14131
subst 13802 13804 7624 13810 14132
subst 13801 13794 7624 14133 14128
* 9194 1
= 14135 13675
= 1 13797
= 13797 1
* 623 410
* 14139 7624
* 630 672
* 14141 9194
* 1 9194
= 14142 14143
= 3493 5784
spec 66 623 1630
spec 14145 410 14146
refl 14140
law 14148
subst 14144 14139 7624 14147 14149
= 1 14142
* 14141 1
* 630 682
= 14152 14153
* 801 5
* 14155 1
* 801 59
= 14156 14157
all 14158
spec 86 623 1630
spec 14159 410 14160
spec 14154 7624 14161
subst 14151 14140 13795 14162 14149
subst 14138 14140 13618 14150 14163
refl 13795
law 14165
subst 14137 13795 13618 14164 14166
refl 13619
law 14168
subst 14136 13618 13795 14167 14169
subst 13799 7624 13794 14134 14170
* 13649 1
* 8179 14172
* 13800 3493
= 14173 14174
* 8225 59
* 679 3753
= 14176 14177
all 14178
* 6644 59
* 1041 70
= 14180 14181
all 14182
all 14183
spec 466 178 1630
spec 14184 623 14185
spec 14179 5232 14186
spec 14175 13658 14187
subst 13793 13796 13619 14171 14188
refl 13679
law 14190
subst 13792 13679 13619 14189 14191
refl 13673
law 14193
subst 13791 13619 13679 14192 14194
subst 13678 13681 13664 13789 14195
+ 13670 1
= 13671 14197
refl 13669
law 14199
subst 14198 13617 13620 1630 14200
subst 13672 13673 13664 14196 14201
+ 13651 1
* 9195 14203
+ 13670 13767
= 14204 14205
* 1373 8
+ 13640 13773
= 14207 14208
all 14209
spec 74 7625 1630
spec 14210 13659 14211
spec 14206 1 14212
subst 13667 13669 13664 14202 14213
mp 13665 13666 14214
intro 14215
mp 13657 13661 14216
intro 14217
mp 13648 1630 14218
intro 14219
gen 14220
mp 13623 13639 14221
intro 14222
dne 14223
mp 13616 1630 14224
intro 14225
gen 14226
mp 13514 13607 14227
intro 14228
dne 14229
mp 13511 1630 14230
intro 14231
gen 14232
mp 489 1630 14233
intro 14234
dne 14235
intro 14236
intro 14237
intro 14238
intro 14239
gen 14240
gen 14241
gen 14242
gen 14243
mp 512 13501 14244
intro 14245
* 5599 69
= 14247 1
* 122 83
* 122 69
* 137 14250
= 14251 1
* 122 11944
* 156 158
= 1 14254
spec 13872 70 13873
refl 462
law 14257
subst 14255 462 14253 14256 14258
= 14251 3888
= 14250 1
* 17 158
= 1 14262
= 14262 1
= 14262 70
refl 11944
law 14266
subst 14265 70 7250 13069 14267
subst 14264 13444 13307 13465 14268
subst 14263 11944 13307 14269 14267
* 17 64
= 13842 1
* 1 69
= 13851 59
refl 14273
law 14275
subst 14274 69 11652 13212 14276
* 7250 5
spec 13061 5 13062
* 70 5
= 13863 7250
refl 14280
law 14282
subst 14281 70 7250 13069 14283
= 1 13863
spec 13044 5 13074
subst 14285 14280 14271 14286 14283
subst 14272 14280 14278 14284 14287
subst 14272 14278 14273 14279 14288
subst 14272 14273 13307 14277 14289
= 14250 273
refl 83
law 14292
subst 14291 59 64 13037 14293
subst 14261 14271 13307 14290 14294
subst 14261 13307 11944 14270 14295
refl 14249
law 14297
subst 14260 83 11944 14296 14298
subst 14252 14253 462 14259 14299
spec 12340 59 12341
subst 14248 14249 462 14300 14301
gen 14302
gen 14303
gen 14304
gen 14305
mp 467 14246 14306
intro 14307
spec 449 1 1630
mp 230 14309 1630
* 178 1
* 17 1622
s 14312
= 14311 14313
imp 14314 89
all 14315
imp 14316 89
s 59
* 6 14318
= 14319 453
spec 14315 14318 1630
s 64
* 203 14322
* 1 1
* 1 14324
s 14325
= 14323 14326
subst 3456 5 203 1630 4962
* 6 5
s 14329
* 7861 14330
= 14331 1
+ 14324 14325
+ 14324 14333
+ 14324 14334
+ 1 14335
+ 1 14336
+ 1 14337
+ 51 14338
+ 51 14339
* 203 203
* 203 14341
s 14342
* 6 6
* 6 14344
s 14345
= 1 14346
= 14346 1
+ 14339 51
+ 451 452
+ 451 14350
+ 451 14351
+ 5 14352
+ 5 14353
+ 5 14354
+ 51 14355
+ 14356 51
= 14357 1
+ 14338 51
+ 51 14359
+ 14355 51
+ 51 14361
= 14362 226
= 14361 1
+ 51 14337
+ 1 14365
spec 12457 14337 12459
+ 14337 51
+ 1 14368
+ 14354 51
+ 5 14370
= 14371 8
= 14370 1
+ 51 14336
+ 1 14374
spec 12457 14336 12459
+ 14336 51
+ 1 14377
+ 14353 51
+ 5 14379
= 14380 8
= 14379 1
+ 51 14335
+ 1 14383
spec 12457 14335 12459
+ 14335 51
+ 1 14386
+ 14352 51
+ 5 14388
= 14389 8
= 14388 1
+ 51 14334
+ 14324 14392
+ 451 226
+ 451 1
+ 51 14395
= 14394 14396
+ 1622 8
+ 1622 1
+ 5 14399
= 14398 14400
all 14401
spec 34 14324 1630
spec 14402 51 14403
spec 14397 14334 14404
+ 14334 51
+ 14324 14406
+ 14351 51
+ 451 14408
= 14409 14395
= 14408 1
+ 51 14333
+ 14324 14412
spec 14397 14333 14404
+ 14333 51
+ 14324 14415
+ 14350 51
+ 451 14417
= 14418 14395
= 14417 1
+ 51 14325
+ 14324 14421
spec 14397 14325 14404
+ 14325 51
+ 14324 14424
+ 452 51
+ 451 14426
= 14427 14395
+ 452 1
+ 1 452
= 14429 14430
spec 15 14325 1630
spec 14431 51 14432
refl 14425
law 14434
subst 14428 14424 14421 14433 14435
+ 14350 1
+ 451 14429
= 14437 14438
+ 1622 5
+ 14440 1
= 14441 14398
all 14442
spec 23 14324 1630
spec 14443 14325 14444
spec 14439 51 14445
subst 14420 14425 14422 14436 14446
subst 14420 14422 14412 14423 14447
refl 14416
law 14449
subst 14419 14415 14412 14448 14450
+ 14351 1
+ 451 14437
= 14452 14453
spec 14443 14333 14444
spec 14454 51 14455
subst 14411 14416 14413 14451 14456
subst 14411 14413 14392 14414 14457
refl 14407
law 14459
subst 14410 14406 14392 14458 14460
+ 14352 1
+ 451 14452
= 14462 14463
spec 14443 14334 14444
spec 14464 51 14465
subst 14391 14407 14393 14461 14466
subst 14391 14393 14383 14405 14467
refl 14387
law 14469
subst 14390 14386 14383 14468 14470
+ 14353 1
+ 5 14462
= 14472 14473
spec 22 14335 10968
spec 14474 51 14475
subst 14382 14387 14384 14471 14476
subst 14382 14384 14374 14385 14477
refl 14378
law 14479
subst 14381 14377 14374 14478 14480
+ 14354 1
+ 5 14472
= 14482 14483
spec 22 14336 10968
spec 14484 51 14485
subst 14373 14378 14375 14481 14486
subst 14373 14375 14365 14376 14487
refl 14369
law 14489
subst 14372 14368 14365 14488 14490
+ 14355 1
+ 5 14482
= 14492 14493
spec 22 14337 10968
spec 14494 51 14495
subst 14364 14369 14366 14491 14496
subst 14364 14366 14339 14367 14497
refl 14360
law 14499
subst 14363 14359 14339 14498 14500
+ 14356 1
+ 51 14492
= 14502 14503
spec 3120 14338 3121
spec 14504 51 14505
subst 14358 14360 14340 14501 14506
s 14339
= 1 14357
+ 14339 0
s 14510
+ 14356 0
s 14512
= 14513 203
add0 14339
law 14515
refl 14511
law 14517
subst 14514 14510 14339 14516 14518
addS 14339 0
law 14520
subst 14358 14511 14508 14519 14521
refl 14349
law 14523
subst 14509 14349 14508 14522 14524
= 14346 203
= 14345 1
+ 1 14324
+ 1 14528
+ 51 14529
* 226 14530
+ 5 451
+ 5 14532
+ 51 14533
* 2763 14534
= 14535 1
+ 1 14334
+ 14530 14537
+ 5 14351
+ 14534 14539
= 14540 1
+ 14529 14537
+ 51 14542
+ 14533 14539
+ 51 14544
= 14545 226
= 14544 1
+ 14528 14537
+ 1 14548
+ 14532 14539
+ 5 14550
= 14551 8
= 14550 1
+ 14324 14537
+ 1 14554
+ 451 14539
+ 5 14556
= 14557 8
+ 451 8
+ 5 14395
= 14559 14560
spec 14402 1 14403
spec 14561 14334 14562
refl 14555
law 14564
subst 14558 14554 14336 14563 14565
+ 14532 1
= 14567 14560
spec 22 14324 10968
spec 14568 14537 14569
subst 14553 14555 14337 14566 14570
refl 14549
law 14572
subst 14552 14548 14337 14571 14573
+ 14533 1
+ 5 14567
= 14575 14576
spec 22 14528 10968
spec 14577 14537 14578
subst 14547 14549 14338 14574 14579
refl 14543
law 14581
subst 14546 14542 14338 14580 14582
+ 14534 1
+ 51 14575
= 14584 14585
spec 3120 14529 3121
spec 14586 14537 14587
subst 14541 14543 14339 14583 14588
* 51 14530
* 1 14530
+ 14590 14591
* 51 14534
* 5 14534
+ 14593 14594
= 14595 1
+ 14530 14591
+ 14534 14594
= 14598 14584
= 14594 1
* 1 14529
+ 52 14601
* 5 14533
+ 11019 14603
= 14604 1
+ 1 14601
+ 5 14603
= 14607 8
= 14603 1
* 1 14528
+ 14324 14610
* 5 14532
+ 451 14612
= 14613 14395
* 5 8
+ 451 59
= 14615 14616
spec 73 1 11072
spec 14617 14324 14618
refl 14611
law 14620
subst 14614 14610 14333 14619 14621
spec 14617 14528 14618
subst 14609 14611 14334 14622 14623
refl 14606
law 14625
subst 14608 14601 14334 14624 14626
+ 1 14603
= 14604 14628
refl 14602
law 14630
subst 14629 52 1 11080 14631
subst 14605 14606 14537 14627 14632
spec 11087 14529 11088
subst 14600 14602 14537 14633 14634
refl 14597
law 14636
subst 14599 14591 14537 14635 14637
+ 1 14594
= 14595 14639
= 14593 1
* 51 14529
+ 4365 14642
* 51 14533
+ 4365 14644
= 14645 1
+ 51 14642
+ 51 14644
= 14648 226
= 14644 1
* 51 14528
+ 55 14651
* 51 14532
+ 293 14653
= 14654 1
+ 1 14651
+ 5 14653
= 14657 8
= 14653 1
* 51 14324
+ 55 14660
* 51 451
+ 293 14662
= 14663 1
+ 1 14660
+ 5 14662
= 14666 8
spec 56 14324 1630
refl 14665
law 14669
subst 14667 14660 14324 14668 14670
+ 1 14662
= 14663 14672
refl 14661
law 14674
subst 14673 55 1 4993 14675
subst 14664 14665 14528 14671 14676
spec 4386 1 4387
spec 4385 14324 14678
subst 14659 14661 14528 14677 14679
refl 14656
law 14681
subst 14658 14651 14528 14680 14682
+ 1 14653
= 14654 14684
refl 14652
law 14686
subst 14685 55 1 4993 14687
subst 14655 14656 14529 14683 14688
spec 4385 14528 14678
subst 14650 14652 14529 14689 14690
refl 14647
law 14692
subst 14649 14642 14529 14691 14693
+ 1 14644
= 14645 14695
refl 14643
law 14697
subst 14696 4365 51 4370 14698
subst 14646 14647 14530 14694 14699
spec 4382 14529 4388
subst 14641 14643 14530 14700 14701
refl 14592
law 14703
subst 14640 14590 14530 14702 14704
subst 14596 14597 14538 14638 14705
spec 2767 1 2768
spec 2766 14530 14707
subst 14536 14592 14538 14706 14708
subst 14536 14538 14339 14589 14709
* 226 14341
* 2763 14344
= 14712 2764
= 14344 1
* 226 226
* 2763 2763
= 14716 1
+ 226 14528
spec 3119 14528 13575
* 1 226
+ 4380 14720
* 51 2763
* 5 2763
+ 14722 14723
= 14724 1
+ 226 14720
+ 2763 14723
= 14727 3117
= 14723 1
+ 52 14324
+ 11019 451
+ 1 451
= 14731 14732
refl 14730
law 14734
subst 14733 52 1 11080 14735
spec 11087 1 11088
subst 14729 14730 14528 14736 14737
refl 14726
law 14739
subst 14728 14720 14528 14738 14740
+ 1 14723
= 14724 14742
= 14722 1
+ 4365 293
= 14745 1
+ 51 55
+ 51 293
= 14748 226
refl 14747
law 14750
subst 14749 55 1 4993 14751
+ 1 293
= 14745 14753
refl 4381
law 14755
subst 14754 4365 51 4370 14756
subst 14746 14747 226 14752 14757
spec 4382 1 4388
subst 14744 4381 226 14758 14759
refl 14721
law 14761
subst 14743 4380 226 14760 14762
subst 14725 14726 14718 14741 14763
spec 2766 226 14707
subst 14717 14721 14718 14764 14765
subst 14717 14718 14530 14719 14766
* 226 203
* 2763 6
= 14769 2764
refl 14768
law 14771
subst 14770 203 226 13596 14772
* 1 6
= 14344 14774
refl 14341
law 14776
subst 14775 203 226 13596 14777
subst 14714 14768 14715 14773 14778
subst 14714 14715 14530 14767 14779
refl 14711
law 14781
subst 14713 14341 14530 14780 14782
* 1 14344
= 14345 14784
refl 14342
law 14786
subst 14785 203 226 13596 14787
subst 14527 14711 14531 14783 14788
subst 14527 14531 14339 14710 14789
refl 14343
law 14791
subst 14526 14342 14339 14790 14792
subst 14348 14508 14349 14525 14793
subst 14348 14349 14340 14507 14794
subst 14347 14343 14340 14795 14792
+ 51 14528
* 3115 14797
+ 51 2763
+ 51 14532
* 14799 14800
= 14801 1
+ 1 14537
+ 51 14803
+ 14797 14804
+ 5 14539
+ 51 14806
+ 14800 14807
= 14808 1
+ 14528 14804
+ 51 14810
+ 14532 14807
+ 51 14812
= 14813 226
= 14812 1
+ 14324 14804
+ 1 14816
+ 451 14807
+ 5 14818
= 14819 8
= 14818 1
+ 14324 14803
+ 51 14822
+ 451 14806
+ 51 14824
= 14825 226
= 14824 1
spec 14561 14537 14562
subst 14827 14555 14337 14566 14828
refl 14823
law 14830
subst 14826 14822 14337 14829 14831
spec 14397 14803 14404
subst 14821 14823 14365 14832 14833
refl 14817
law 14835
subst 14820 14816 14365 14834 14836
spec 14568 14804 14569
subst 14815 14817 14366 14837 14838
subst 14815 14366 14339 14367 14839
refl 14811
law 14841
subst 14814 14810 14339 14840 14842
+ 14800 1
+ 51 14567
= 14844 14845
spec 3120 14528 3121
spec 14846 14804 14847
subst 14809 14811 14340 14843 14848
* 51 14797
* 226 14797
+ 14850 14851
* 51 14800
* 2763 14800
+ 14853 14854
= 14855 1
+ 14797 14851
+ 14800 14854
= 14858 14844
= 14854 1
+ 1 14333
+ 14797 14861
+ 5 14350
+ 14800 14863
= 14864 1
+ 14528 14861
+ 51 14866
+ 14532 14863
+ 51 14868
= 14869 226
= 14868 1
+ 14324 14861
+ 1 14872
+ 451 14863
+ 5 14874
= 14875 8
spec 14561 14333 14562
refl 14873
law 14878
subst 14876 14872 14537 14877 14879
spec 14568 14861 14569
subst 14871 14873 14803 14880 14881
refl 14867
law 14883
subst 14870 14866 14803 14882 14884
spec 14846 14861 14847
subst 14865 14867 14804 14885 14886
* 1 14797
+ 14850 14888
* 5 14800
+ 14853 14890
= 14891 1
+ 14797 14888
+ 14800 14890
= 14894 14844
= 14890 1
+ 52 14610
+ 11019 14612
= 14898 1
+ 1 14610
+ 5 14612
= 14901 8
refl 14900
law 14903
subst 14902 14610 14333 14619 14904
+ 1 14612
= 14898 14906
refl 14897
law 14908
subst 14907 52 1 11080 14909
subst 14899 14900 14861 14905 14910
spec 11087 14528 11088
subst 14896 14897 14861 14911 14912
refl 14893
law 14914
subst 14895 14888 14861 14913 14915
+ 1 14890
= 14891 14917
= 14853 1
+ 4365 14651
+ 4365 14653
= 14921 1
+ 51 14651
+ 51 14653
= 14924 226
refl 14923
law 14926
subst 14925 14651 14528 14680 14927
= 14921 14684
refl 14920
law 14930
subst 14929 4365 51 4370 14931
subst 14922 14923 14797 14928 14932
spec 4382 14528 4388
subst 14919 14920 14797 14933 14934
refl 14889
law 14936
subst 14918 14850 14797 14935 14937
subst 14892 14893 14862 14916 14938
spec 2766 14797 14707
subst 14860 14889 14862 14939 14940
subst 14860 14862 14804 14887 14941
refl 14857
law 14943
subst 14859 14851 14804 14942 14944
+ 1 14854
= 14855 14946
refl 14852
law 14948
subst 14947 14850 14797 14935 14949
subst 14856 14857 14805 14945 14950
* 14799 1
+ 55 2764
= 14952 14953
spec 2767 226 2768
spec 14954 14797 14955
subst 14802 14852 14805 14951 14956
subst 14802 14805 14340 14849 14957
* 203 1
s 14959
* 3115 14960
* 14799 14330
= 14962 14952
= 14330 1
+ 14528 51
+ 14532 51
= 14966 1
+ 51 14324
+ 1 14968
spec 12457 14324 12459
+ 14324 51
+ 1 14971
+ 451 51
+ 5 14973
= 14974 8
= 14395 14732
spec 15 14324 1630
spec 14976 51 14977
refl 14972
law 14979
subst 14975 14971 14968 14978 14980
spec 14568 51 14569
subst 14967 14972 14969 14981 14982
subst 14967 14969 14797 14970 14983
s 14528
= 1 14966
+ 14528 0
s 14987
+ 14532 0
s 14989
= 14990 203
add0 14528
law 14992
refl 14988
law 14994
subst 14991 14987 14528 14993 14995
addS 14528 0
law 14997
subst 14967 14988 14985 14996 14998
refl 14965
law 15000
subst 14986 14965 14985 14999 15001
= 14330 203
= 14329 1
* 226 1
* 2763 5
= 15006 1
+ 55 14324
+ 293 451
= 15009 14732
refl 15008
law 15011
subst 15010 55 1 4993 15012
spec 2766 1 14707
subst 15007 15008 14528 15013 15014
= 14329 64
refl 14959
law 15017
subst 15016 203 226 13596 15018
subst 15004 15005 14528 15015 15019
refl 14960
law 15021
subst 15003 14959 14528 15020 15022
subst 14964 14985 14965 15002 15023
subst 14964 14965 14797 14984 15024
refl 14961
law 15026
subst 14963 14960 14797 15025 15027
* 1 14330
= 14331 15029
s 203
= 7861 1
+ 226 51
+ 2763 51
= 15034 1
+ 51 4155
+ 51 13550
= 15037 226
refl 15036
law 15039
subst 15038 4155 226 13580 15040
spec 3119 51 13575
subst 15035 15036 3115 15041 15042
s 226
= 1 15034
+ 226 0
s 15046
+ 2763 0
s 15048
= 15049 203
add0 226
law 15051
refl 15047
law 15053
subst 15050 15046 226 15052 15054
addS 226 0
law 15056
subst 15035 15047 15044 15055 15057
refl 15033
law 15059
subst 15045 15033 15044 15058 15060
= 7861 203
refl 15031
law 15063
subst 15062 203 226 13596 15064
subst 15032 15044 15033 15061 15065
subst 15032 15033 3115 15043 15066
* 15031 14960
refl 15068
law 15069
subst 15030 15031 3115 15067 15070
subst 14332 14961 14798 15028 15071
subst 14332 14798 14340 14958 15072
subst 14332 14340 14343 14796 15073
subst 14327 203 5 14328 15074
mp 14320 14321 15075
intro 15076
mp 14317 1630 15077
intro 15078
gen 15079
mp 206 14310 15080
intro 15081
dne 15082
intro 15083
gen 15084
mp 459 14308 15085
intro 15086
spec 208 1 1630
mp 230 4808 1630
mp 4804 15089 4834
intro 15090
mp 202 15088 15091
intro 15092
gen 15093
mp 450 15087 15094
intro 15095
imp 437 89
all 15097
= 9584 17
imp 15099 89
all 15100
imp 15101 89
imp 15102 89
imp 727 15103
imp 15104 89
imp 15105 89
all 15106
imp 15107 89
* 203 5
spec 427 15109 1630
spec 15108 17 15110
imp 735 89
all 15112
imp 15113 89
spec 15112 1 1630
imp 9591 735
* 492 1
+ 15117 5
= 15118 623
imp 15119 89
all 15120
imp 15121 89
imp 15122 89
imp 7384 15123
imp 15124 89
imp 15125 7393
all 15126
= 430 630
imp 15128 89
all 15129
imp 15130 89
imp 15131 89
imp 317 15132
imp 15133 89
= 630 319
imp 15135 89
all 15136
imp 15137 89
imp 15138 89
imp 317 15139
imp 15140 89
imp 15134 15141
all 15142
all 15143
spec 441 122 1630
spec 15144 17 15145
spec 15127 5 15146
spec 15116 1 15147
mp 437 15148 1630
mp 326 15115 15149
intro 15150
mp 15114 1630 15151
intro 15152
gen 15153
mp 15098 15111 15154
intro 15155
dne 15156
gen 15157
gen 15158
gen 15159
mp 448 15096 15160
intro 15161
mp 436 1630 9730
intro 15163
dne 15164
mp 317 1630 15165
mp 434 1630 1630
intro 15167
intro 15168
mp 436 1630 15169
intro 15170
dne 15171
spec 575 1 1630
= 327 1
= 1 9743
subst 15175 430 137 1630 9753
subst 15174 430 319 9754 15176
mp 320 15173 15177
intro 15178
mp 577 1630 15179
intro 15180
gen 15181
mp 433 15172 15182
intro 15183
dne 15184
mp 323 15166 15185
intro 15186
intro 15187
gen 15188
gen 15189
gen 15190
gen 15191
mp 442 15162 15192
intro 15193
= 416 178
imp 15195 89
all 15196
imp 15197 89
imp 15198 89
imp 414 15199
imp 15200 89
imp 15201 89
all 15202
imp 15203 89
imp 426 15204
all 15205
= 7 178
imp 15207 89
all 15208
imp 15209 89
+ 14311 5
= 15211 0
imp 15212 89
all 15213
imp 15214 89
imp 15215 89
imp 15210 15216
imp 15217 89
imp 15218 89
all 15219
imp 15220 89
ind 426
+ 58 0
= 15223 0
imp 15224 89
all 15225
imp 15226 89
imp 15227 89
imp 367 15228
imp 15229 89
spec 15219 0 1630
mp 367 1630 13516
* 203 0
+ 15233 0
= 15234 0
spec 15225 0 1630
* 6 0
+ 15237 0
= 15238 1
mul0 203
law 15240
add0 15233
law 15242
subst 15239 15233 0 15241 15243
mp 15235 15236 15244
intro 15245
mp 15227 15232 15246
intro 15247
mp 15230 15231 15248
intro 15249
mp 15221 15222 15250
+ 682 5
= 15252 410
imp 15253 89
all 15254
imp 15255 89
imp 15256 89
imp 12625 15257
imp 15258 89
imp 15259 89
all 15260
imp 15261 89
mp 420 1630 1630
intro 15263
intro 15264
mp 422 1630 15265
intro 15266
dne 15267
+ 9791 5
= 15269 672
imp 15270 89
all 15271
imp 15272 89
imp 15273 89
imp 12712 15274
imp 15275 89
imp 15276 89
all 15277
imp 15278 89
= 6 410
imp 15280 89
= 7582 672
imp 15282 89
all 15283
imp 15284 89
+ 682 178
= 15286 410
imp 15287 89
all 15288
imp 15289 89
imp 15290 89
imp 15285 15291
imp 15292 89
spec 15277 6 1630
imp 13549 89
= 7587 5
imp 15296 89
all 15297
imp 15298 89
imp 15295 15299
imp 6837 15300
spec 220 6 1630
spec 15301 410 15302
mp 8924 15303 1630
mp 15281 15304 1630
mp 15285 1630 15305
+ 415 6
= 15307 178
spec 15288 1 1630
+ 679 178
= 15310 1
s 416
s 9775
= 15313 203
refl 15312
law 15315
subst 15314 416 17 1630 15316
addS 415 5
law 15318
subst 15311 15312 178 15317 15319
mp 15308 15309 15320
intro 15321
mp 15290 15306 15322
intro 15323
mp 15293 15294 15324
intro 15325
mp 15279 1630 15326
intro 15327
+ 682 0
= 15329 410
imp 15330 89
all 15331
imp 15332 89
imp 15333 89
imp 10540 15334
imp 15335 89
spec 15277 0 1630
spec 367 122 1630
mp 10540 1630 15338
* 410 203
+ 15340 0
= 15341 178
spec 15331 203 1630
+ 10218 0
= 15344 1
+ 415 410
= 10059 1
+ 64 1
+ 64 178
= 15348 15349
= 1 672
= 1 178
refl 6
law 15353
subst 15352 6 410 1630 15354
refl 410
law 15356
subst 15351 410 6 15355 15357
+ 58 6
refl 15359
law 15360
subst 15350 6 410 15358 15361
subst 15347 15307 178 15320 15362
mulS 410 1
law 15364
add0 15340
law 15366
subst 15345 15340 15346 15365 15367
subst 15345 15346 178 15363 15368
mp 15342 15343 15369
intro 15370
mp 15333 15339 15371
intro 15372
mp 15336 15337 15373
intro 15374
mp 15279 1630 15375
intro 15376
mp 15281 15328 15377
intro 15378
dne 15379
mp 15279 1630 15380
intro 15381
gen 15382
mp 419 15268 15383
intro 15384
dne 15385
intro 15386
mp 422 1630 9949
intro 15388
dne 15389
mp 414 15387 15390
mp 15262 1630 15391
intro 15392
gen 15393
mp 425 1630 15394
intro 15395
dne 15396
intro 15397
gen 15398
mp 15206 15251 15399
gen 15400
mp 428 15194 15401
intro 15402
= 8 410
imp 15404 89
all 15405
imp 15406 89
imp 15407 255
imp 230 15408
all 15409
imp 15410 399
imp 15411 89
imp 15412 89
imp 230 15413
imp 15414 89
imp 15415 89
all 15416
imp 15417 89
imp 407 15418
all 15419
imp 270 255
imp 230 15421
all 15422
imp 15423 210
imp 15424 89
imp 15425 89
imp 230 15426
imp 15427 89
imp 15428 89
all 15429
imp 15430 89
ind 407
= 59 178
imp 15433 89
all 15434
imp 15435 89
imp 270 15436
imp 230 15437
all 15438
imp 112 89
imp 15439 15440
imp 15441 89
imp 15442 89
imp 367 15443
imp 15444 89
spec 15429 203 1630
= 226 0
imp 15447 89
all 15448
imp 15449 89
spec 191 0 1630
imp 118 230
imp 372 15452
all 15453
spec 135 51 1630
spec 15454 1 15455
spec 15453 0 15456
mp 230 15457 1630
mp 270 15458 1630
mp 15450 15451 15459
intro 15460
dne 15461
intro 15462
intro 15463
gen 15464
mp 15439 1630 15465
mp 112 15466 9566
intro 15467
mp 15442 15232 15468
intro 15469
mp 15445 15446 15470
intro 15471
mp 15431 15432 15472
= 8 672
imp 15474 89
all 15475
imp 15476 89
imp 15477 255
imp 230 15478
all 15479
imp 746 89
imp 15480 15481
imp 15482 89
imp 15483 89
imp 230 15484
imp 15485 89
imp 15486 89
all 15487
imp 15488 89
* 5 178
= 226 15490
imp 15491 89
all 15492
imp 15493 89
* 17 410
= 59 15495
imp 15496 89
all 15497
imp 15498 89
imp 15407 15499
imp 230 15500
all 15501
= 123 15490
imp 15503 89
all 15504
imp 15505 89
imp 15506 89
imp 15502 15507
imp 15508 89
imp 15509 89
imp 15494 15510
imp 15511 89
spec 15487 14774 1630
= 226 178
imp 15514 89
all 15515
imp 15516 89
spec 378 6 4964
mp 230 15518 1630
spec 367 5 1630
mp 15517 15519 15520
mp 15494 1630 15521
imp 15352 89
= 70 122
imp 15524 89
all 15525
imp 15526 89
= 70 158
imp 15528 89
all 15529
imp 15530 89
imp 15527 15531
spec 387 1 1630
spec 386 5 15533
spec 15532 178 15534
imp 475 527
imp 230 15536
spec 15537 1 1630
mp 230 15538 1630
spec 389 17 12830
spec 219 178 10315
mp 15407 15541 1630
mp 15523 15542 1630
mp 414 15540 15543
mp 395 15539 15544
mp 255 15535 15545
mp 15499 1630 15546
intro 15547
= 64 15490
spec 15497 5 1630
= 7250 15495
subst 1669 1 178 1630 4833
* 1 410
= 415 15553
spec 66 178 1630
spec 15554 5 15555
subst 15551 178 1 15552 15556
mp 15549 15550 15557
intro 15558
mp 15499 1630 15559
intro 15560
mp 15523 15548 15561
intro 15562
dne 15563
intro 15564
intro 15565
gen 15566
mp 15502 1630 15567
= 8 15490
imp 15569 89
all 15570
imp 15571 89
spec 8713 1 8714
spec 10482 14774 15573
mp 131 15574 1630
spec 236 1 1630
spec 235 6 15576
mp 15517 15577 15520
mp 15572 15575 15578
mp 15506 15568 15579
intro 15580
mp 15509 15522 15581
intro 15582
mp 15512 15513 15583
intro 15584
intro 15585
mp 131 1630 1630
intro 15587
intro 15588
mp 400 1630 15589
intro 15590
dne 15591
mp 131 15586 15592
intro 15593
mp 398 1630 1630
intro 15595
intro 15596
mp 400 1630 15597
intro 15598
dne 15599
mp 398 15594 15600
intro 15601
mp 401 1630 1630
intro 15603
intro 15604
mp 403 1630 15605
intro 15606
dne 15607
mp 401 15602 15608
intro 15609
mp 403 1630 8881
intro 15611
dne 15612
mp 230 15610 15613
intro 15614
mp 404 15615 1630
mp 15489 1630 15616
intro 15617
gen 15618
mp 406 1630 15619
intro 15620
dne 15621
intro 15622
gen 15623
mp 15420 15473 15624
gen 15625
mp 409 15403 15626
intro 15627
+ 1773 1
= 15629 13550
imp 15630 89
all 15631
imp 15632 89
= 6019 18
imp 15634 89
all 15635
imp 15636 89
imp 15637 10480
all 15638
spec 176 5 1630
spec 15639 1 15640
spec 174 51 15641
= 179 13550
imp 15643 89
all 15644
imp 15645 89
= 15629 178
imp 15647 89
all 15648
imp 15649 89
+ 1732 1
= 15651 410
imp 15652 89
all 15653
imp 15654 89
= 15651 5
imp 15656 89
all 15657
imp 15658 89
imp 6837 15659
imp 15655 15660
+ 6007 1
= 15662 17
imp 15663 89
all 15664
imp 15665 89
= 15662 5
imp 15667 89
all 15668
imp 15669 89
imp 118 15670
imp 15666 15671
all 15672
spec 135 13550 1630
spec 15673 6 15674
spec 15661 4155 15675
= 13550 6
imp 13553 15659
spec 120 13550 1630
spec 15678 6 15679
subst 15352 6 2763 13568 15354
subst 13553 2763 6 15681 13551
mp 15677 15680 15682
mp 15650 15676 15683
= 7 13550
imp 15685 89
all 15686
imp 15687 89
= 776 178
imp 15689 89
all 15690
imp 15691 89
imp 196 6837
imp 15692 15693
spec 6850 203 6851
spec 15694 4155 15695
mp 183 15696 1630
= 203 4155
imp 13578 196
spec 120 203 1630
spec 15699 4155 15700
subst 13581 4155 226 13580 13594
subst 13578 226 4155 15702 13596
mp 15698 15701 15703
mp 15688 15697 15704
mp 15646 15684 15705
mp 15633 15642 15706
intro 15707
gen 15708
gen 15709
mp 391 15628 15710
intro 15711
= 3888 460
imp 15713 89
all 15714
imp 15715 89
* 122 64
= 15717 69
spec 15714 64 1630
* 137 11652
= 15720 1
* 273 5
* 5148 17
= 15723 7250
refl 15722
law 15725
subst 15724 273 17 1630 15726
= 1 15723
spec 5905 5 5912
subst 15728 15722 15717 15729 15726
subst 15721 15722 69 15727 15730
mp 15718 15719 15731
intro 15732
mp 15716 1630 15733
intro 15734
gen 15735
mp 276 1630 15736
intro 15737
dne 15738
intro 15739
gen 15740
gen 15741
gen 15742
mp 388 15712 15743
intro 15744
+ 4365 1
= 15746 69
imp 15747 89
all 15748
imp 15749 89
= 226 4365
imp 15751 89
all 15752
imp 15753 89
= 15746 5
imp 15755 89
all 15756
imp 15757 89
imp 15758 230
imp 15754 15759
spec 15454 4365 15455
spec 15760 59 15761
= 51 4365
imp 1683 230
spec 120 51 1630
spec 15764 4365 15765
= 1 4365
refl 4365
law 15768
subst 15767 4365 51 4370 15769
mp 15763 15766 15770
mp 15754 15762 15771
= 15746 158
imp 15773 89
all 15774
imp 15775 89
imp 230 15776
imp 604 15777
= 10551 5148
imp 15779 89
all 15780
imp 15781 89
imp 118 15782
imp 471 15783
all 15784
spec 10566 5 10567
spec 15785 51 15786
spec 15778 1 15787
mp 372 15788 1630
mp 230 15789 1630
mp 15750 15772 15790
intro 15791
intro 15792
gen 15793
gen 15794
mp 380 15745 15795
intro 15796
spec 2030 1 2031
mp 107 15798 12607
gen 15799
mp 368 15797 15800
intro 15801
= 51 300
imp 15803 89
all 15804
imp 15805 89
imp 15806 89
imp 298 15807
imp 15808 89
= 51 319
imp 15810 89
all 15811
imp 15812 89
imp 15813 89
imp 317 15814
imp 15815 89
s 5888
+ 15817 1
= 15818 333
imp 15819 89
all 15820
imp 15821 89
+ 338 5888
= 51 15823
imp 15824 89
all 15825
imp 15826 89
imp 15827 89
imp 15822 15828
imp 15829 89
imp 15816 15830
imp 311 15831
all 15832
all 15833
imp 15809 89
imp 15834 15835
imp 15836 89
imp 15837 89
imp 15809 15838
imp 15839 89
imp 15840 89
all 15841
imp 15842 89
spec 360 51 1630
s 4365
= 292 15845
imp 15846 89
all 15847
imp 15848 89
* 1 15845
+ 15850 51
= 51 15851
imp 15852 89
all 15853
imp 15854 89
imp 15855 89
imp 15849 15856
imp 15857 89
* 178 51
s 15859
= 7 15860
imp 15861 89
all 15862
imp 15863 89
* 1 15860
+ 15865 5
= 51 15866
imp 15867 89
all 15868
imp 15869 89
imp 15870 89
imp 15864 15871
imp 15872 89
s 11629
+ 15874 1
* 331 51
s 15876
= 15875 15877
imp 15878 89
all 15879
imp 15880 89
* 1 15877
+ 15882 11629
= 51 15883
imp 15884 89
all 15885
imp 15886 89
imp 15887 89
imp 15881 15888
imp 15889 89
imp 15873 15890
imp 311 15891
all 15892
all 15893
imp 15858 89
imp 15894 15895
imp 15896 89
imp 15897 89
imp 15858 15898
imp 15899 89
spec 15841 51 1630
= 1688 15845
spec 15847 0 1630
= 1 15845
= 15845 1
= 15845 203
refl 15845
law 15907
subst 15906 4365 51 4370 15908
subst 15905 291 1692 1709 15909
subst 15904 15845 1692 15910 15908
subst 1691 1692 15845 15911 1721
mp 15902 15903 15912
intro 15913
mp 15849 1630 15914
* 0 15845
+ 15916 51
= 51 15917
spec 15853 0 1630
= 1 15917
= 15917 1
+ 0 51
spec 3 51 1630
= 15917 4155
= 15916 1
* 0 1692
spec 49 1692 1630
= 15916 48
refl 15916
law 15929
subst 15928 15845 1692 15910 15930
subst 15925 15926 0 15927 15931
refl 15917
law 15933
subst 15924 15916 0 15932 15934
subst 15921 15922 51 15923 15935
subst 15920 15917 51 15936 15934
mp 15918 15919 15937
intro 15938
mp 15855 15915 15939
intro 15940
mp 15858 1630 15941
mp 15894 1630 8980
mp 15858 15943 15941
intro 15944
mp 15897 15942 15945
intro 15946
mp 15900 15901 15947
intro 15948
mp 15843 15844 15949
intro 15950
gen 15951
mp 363 15802 15952
intro 15953
= 3888 17
imp 15955 89
all 15956
imp 15957 89
+ 122 17
= 3888 15959
imp 15960 89
all 15961
= 2801 122
imp 15963 89
all 15964
imp 15965 89
+ 137 122
+ 15967 1
= 15968 137
imp 15969 89
all 15970
imp 15971 89
= 2806 5
imp 15973 89
all 15974
imp 15975 89
subst 3712 17 0 1630 6528
spec 97 137 1630
subst 15976 0 17 15977 15978
intro 15979
= 123 0
imp 15981 89
all 15982
imp 15983 89
spec 271 17 1630
+ 122 137
+ 15986 1
+ 0 137
= 15987 15988
imp 15989 89
all 15990
imp 15991 89
+ 0 5
= 6019 15993
imp 15994 89
all 15995
imp 15996 89
= 138 0
imp 15998 89
all 15999
imp 16000 89
imp 15997 16001
+ 586 1
= 16003 18
imp 16004 89
all 16005
imp 16006 89
imp 16007 8710
all 16008
spec 176 17 1630
spec 16009 0 16010
spec 16002 122 16011
= 15968 15988
imp 16013 89
all 16014
imp 16015 89
= 15987 15967
imp 16017 89
all 16018
imp 16019 89
+ 137 327
+ 16021 1
+ 327 137
= 16022 16023
imp 16024 89
all 16025
imp 16026 89
+ 16023 1
= 16028 5
imp 16029 89
all 16030
imp 16031 89
= 16022 5
imp 16033 89
all 16034
imp 16035 89
imp 16032 16036
imp 16027 16037
+ 0 122
+ 327 623
+ 16040 1
= 16041 17
imp 16042 89
all 16043
imp 16044 89
= 16041 5
imp 16046 89
all 16047
imp 16048 89
imp 118 16049
imp 16045 16050
all 16051
+ 17 122
spec 135 16053 1630
spec 16052 15959 16054
spec 16038 16039 16055
= 16053 15959
= 15986 1
imp 16058 16036
spec 120 16053 1630
spec 16059 15959 16060
= 1 15967
spec 11407 17 11408
refl 15959
law 16064
subst 16062 15959 16053 16063 16065
mp 16057 16061 16066
mp 16020 16056 16067
= 138 15988
imp 16069 89
all 16070
imp 16071 89
= 16028 327
imp 16073 89
all 16074
imp 16075 89
imp 8447 16032
imp 16076 16077
+ 623 327
+ 16079 1
= 16080 17
imp 16081 89
all 16082
imp 16083 89
= 16080 5
imp 16085 89
all 16086
imp 16087 89
imp 118 16088
imp 16084 16089
all 16090
spec 135 15959 1630
spec 16091 122 16092
spec 16078 16039 16093
mp 15972 16094 1630
= 122 16039
spec 10519 16039 10520
= 1 15988
spec 3 122 1630
refl 16039
law 16100
subst 16098 16039 122 16099 16101
mp 16096 16097 16102
mp 16072 16095 16103
mp 16016 16068 16104
mp 15992 16012 16105
mp 15984 15985 16106
mp 3478 15980 16107
intro 16108
+ 5906 1
= 16110 137
imp 16111 89
all 16112
imp 16113 89
= 15968 5906
imp 16115 89
all 16116
imp 16117 89
* 623 17
= 16028 16119
imp 16120 89
all 16121
imp 16122 89
+ 16119 1
= 16124 5
imp 16125 89
all 16126
imp 16127 89
imp 16128 16032
imp 16123 16129
spec 16091 3888 16092
spec 16130 122 16131
= 15959 3888
= 15967 1
imp 16134 16032
spec 120 15959 1630
spec 16135 3888 16136
= 1 5906
refl 3888
law 16139
subst 16138 3888 15959 1630 16140
mp 16133 16137 16141
mp 16118 16132 16142
* 327 17
+ 16144 1
= 16145 137
imp 16146 89
all 16147
imp 16148 89
= 16110 16144
imp 16150 89
all 16151
imp 16152 89
= 16124 5067
imp 16154 89
all 16155
imp 16156 89
+ 5067 1
= 16158 5
imp 16159 89
all 16160
imp 16161 89
imp 16162 16128
imp 16157 16163
+ 5267 1
= 16165 17
imp 16166 89
all 16167
imp 16168 89
= 16165 5
imp 16170 89
all 16171
imp 16172 89
imp 118 16173
imp 16169 16174
all 16175
spec 135 3888 1630
spec 16176 5148 16177
spec 16164 122 16178
= 2748 327
imp 16180 89
all 16181
imp 16182 89
= 3899 623
imp 16184 89
all 16185
imp 16186 89
= 16124 2805
imp 16188 89
all 16189
imp 16190 89
imp 118 16191
imp 16187 16192
= 4678 630
imp 16194 89
all 16195
imp 16196 89
* 630 17
+ 16198 1
* 630 5
= 16199 16200
imp 16201 89
all 16202
imp 16203 89
imp 118 16204
imp 16197 16205
all 16206
= 6829 122
imp 16208 89
all 16209
imp 16210 89
* 801 17
+ 16212 1
= 16213 158
imp 16214 89
all 16215
imp 16216 89
imp 118 16217
imp 16211 16218
all 16219
all 16220
spec 167 137 1630
spec 16221 137 16222
spec 16207 1 16223
spec 16193 5 16224
spec 102 137 1630
mp 16183 16225 16226
mp 214 16227 10320
mp 16153 16179 16228
= 5148 122
= 16144 1
imp 16231 16162
spec 120 5148 1630
spec 16232 122 16233
mp 16230 16234 1630
mp 16149 16229 16235
mp 16114 16143 16236
mp 15972 16109 16237
mp 15966 1630 16238
intro 16239
= 2806 137
imp 16241 89
all 16242
imp 16243 89
spec 16242 1 1630
+ 137 2801
= 16246 15967
= 11495 9777
= 2805 137
imp 16248 16249
+ 1 16198
= 16251 13
= 16198 5
imp 16252 16253
all 16254
spec 46 2801 1630
spec 16255 122 16256
spec 16250 137 16257
+ 327 2805
= 16259 1
+ 16144 2801
+ 5067 2805
= 16262 1
* 327 25
* 623 145
= 16265 1
= 16265 2806
refl 16264
law 16268
subst 16267 25 5 1630 16269
subst 16266 5906 15967 1630 16270
= 1 16265
* 623 123
+ 5067 2806
= 16273 16274
* 630 8
+ 16200 3493
= 16276 16277
all 16278
spec 74 327 1630
spec 16279 17 16280
spec 16275 1 16281
subst 16272 16264 16261 16282 16269
subst 16263 16264 15967 16271 16283
= 16259 11495
= 1 5067
refl 16144
law 16287
subst 16286 16144 137 1630 16288
refl 16246
law 16290
subst 16285 137 16144 16289 16291
subst 16260 16261 15967 16284 16292
mp 16247 16258 16293
mp 15963 16245 16294
intro 16295
mp 16244 1630 16296
intro 16297
gen 16298
mp 117 1630 16299
intro 16300
dne 16301
mp 15966 1630 16302
intro 16303
mp 210 16240 16304
intro 16305
dne 16306
mp 15966 1630 16307
intro 16308
gen 16309
mp 15962 1630 16310
intro 16311
dne 16312
mp 15958 1630 16313
intro 16314
gen 16315
mp 276 1630 16316
intro 16317
dne 16318
intro 16319
intro 16320
gen 16321
gen 16322
gen 16323
mp 290 15954 16324
intro 16325
spec 224 1 1630
spec 223 0 16327
mp 270 16328 1630
mp 107 16329 12607
intro 16330
gen 16331
mp 272 16326 16332
intro 16333
spec 258 1 1630
spec 257 51 16335
mp 263 16336 1630
spec 92 1 1630
mp 92 16337 16338
intro 16339
gen 16340
mp 266 16334 16341
intro 16342
imp 3450 89
mp 241 4515 1630
mp 202 16345 1630
mp 118 9798 16346
spec 244 1 1630
spec 243 5 16348
mp 255 16349 1630
mp 16344 16350 1630
mp 214 16347 16351
mp 114 1630 16352
intro 16353
subst 3456 5 0 1630 4962
subst 114 0 5 16355 1630
intro 16356
= 48 17
imp 16358 89
all 16359
imp 16360 89
spec 250 5 1630
subst 527 1 0 1630 1630
mp 16361 16362 16363
mp 3450 16357 16364
subst 1669 1 5 16365 4833
mp 114 1630 16366
intro 16367
mp 202 16354 16368
intro 16369
dne 16370
mp 114 1630 16371
intro 16372
subst 6324 0 1 4834 1630
intro 16374
spec 250 1 1630
subst 255 5 0 1630 1630
mp 249 16376 16377
mp 201 16375 16378
mp 114 1630 16379
intro 16380
mp 16344 16373 16381
intro 16382
dne 16383
intro 16384
intro 16385
gen 16386
gen 16387
mp 259 16343 16388
intro 16389
spec 49 1 1630
* 0 5
= 1 16392
refl 48
law 16394
subst 16393 48 5 1630 16395
subst 6324 48 0 16391 16396
mp 3450 1630 16397
intro 16398
gen 16399
mp 248 1630 16400
intro 16401
dne 16402
intro 16403
gen 16404
mp 251 16390 16405
intro 16406
+ 158 1
= 16408 17
imp 16409 89
all 16410
imp 16411 89
= 123 158
imp 16413 89
all 16414
imp 16415 89
= 138 156
imp 16417 89
all 16418
imp 16419 89
= 157 5
imp 16421 89
all 16422
imp 16423 89
imp 16424 746
imp 16420 16425
spec 8713 70 8714
spec 16426 5 16427
= 138 5148
imp 16429 89
all 16430
imp 16431 89
imp 230 16432
spec 236 17 1630
spec 16433 1 16434
imp 4805 230
imp 107 16436
spec 220 0 1630
spec 16437 1 16438
mp 107 16439 12607
refl 0
law 16441
subst 201 0 1 1630 16442
mp 201 1630 16443
intro 16444
mp 4805 16440 16445
mp 230 16435 16446
mp 16416 16428 16447
= 158 1
imp 16449 16424
spec 120 70 1630
spec 16450 5 16451
mp 238 16452 1630
mp 16412 16448 16453
intro 16454
* 17 0
mul0 17
law 16457
= 158 273
refl 70
law 16460
subst 16459 1 0 1630 16461
subst 16449 16456 0 16458 16462
= 1 158
subst 16464 70 5 1630 16461
subst 6324 70 0 16463 16465
mp 3450 1630 16466
intro 16467
mp 202 16455 16468
mp 127 1630 16469
intro 16470
gen 16471
mp 240 1630 16472
intro 16473
dne 16474
intro 16475
intro 16476
gen 16477
gen 16478
mp 245 16407 16479
intro 16480
+ 11022 1
= 16482 69
imp 16483 89
all 16484
imp 16485 89
= 25 11022
imp 16487 89
all 16488
imp 16489 89
= 123 11832
imp 16491 89
all 16492
imp 16493 89
+ 11832 1
= 16495 5
imp 16496 89
all 16497
imp 16498 89
imp 16499 131
imp 16494 16500
spec 10483 11019 10484
spec 16501 59 16502
= 5 11019
spec 10322 11019 10323
= 1 11022
refl 11019
law 16507
subst 16506 11019 5 5692 16508
mp 16504 16505 16509
mp 16490 16503 16510
= 16495 158
imp 16512 89
all 16513
imp 16514 89
imp 230 16515
imp 12647 16516
= 157 5148
imp 16518 89
all 16519
imp 16520 89
imp 118 16521
imp 10532 16522
all 16523
= 2748 122
imp 16525 89
all 16526
imp 16527 89
= 16145 158
imp 16529 89
all 16530
imp 16531 89
imp 118 16532
imp 16528 16533
all 16534
all 16535
spec 167 5 1630
spec 16536 5 16537
spec 16524 51 16538
spec 16517 1 16539
mp 8916 16540 8918
mp 230 16541 1630
mp 16486 16511 16542
intro 16543
gen 16544
gen 16545
mp 237 16481 16546
intro 16547
spec 6850 1 6851
spec 12601 5 16549
spec 7842 1 7843
mp 118 16551 1630
mp 197 16552 1630
mp 196 16550 16553
mp 214 16554 1630
mp 8961 8962 16555
intro 16556
dne 16557
intro 16558
intro 16559
gen 16560
gen 16561
mp 225 16548 16562
intro 16563
mp 202 15088 1630
= 673 122
imp 16566 89
all 16567
imp 16568 89
spec 16567 1 1630
+ 672 5
= 16571 1
= 1 143
refl 145
law 16574
subst 16573 145 17 1630 16575
subst 3712 17 145 16576 6528
= 16571 138
+ 51 4186
+ 122 203
+ 137 6
= 1 16581
= 16581 1
+ 137 2763
= 16584 1
+ 51 1745
= 16586 226
spec 11407 1 11408
refl 5998
law 16589
subst 16587 123 4186 16588 16590
+ 137 226
+ 51 138
= 16592 16593
spec 11419 51 11420
spec 16594 1 16595
subst 16585 5998 16579 16591 16596
= 16581 138
refl 16580
law 16599
subst 16598 203 226 13596 16600
subst 16583 5997 16579 16597 16601
subst 16582 16580 16579 16602 16600
+ 5962 1
+ 5995 5
= 16605 1
+ 5995 1
= 16607 16593
spec 3120 122 3121
spec 16608 1 16609
subst 16606 5998 16579 16591 16610
= 16571 13
refl 776
law 16613
subst 16612 410 5962 12006 16614
subst 16572 16604 16579 16611 16615
subst 16572 16579 16580 16603 16616
subst 16578 203 5 14328 16617
subst 16572 145 17 16577 16618
mp 12596 16570 16619
intro 16620
mp 16569 1630 16621
intro 16622
gen 16623
mp 206 16565 16624
intro 16625
dne 16626
mp 12599 1630 16627
intro 16628
= 122 123
subst 16630 0 1 4834 5727
subst 7130 25 5 1630 16631
mp 37 1630 16632
intro 16633
dne 16634
mp 12599 1630 16635
intro 16636
mp 202 16629 16637
intro 16638
dne 16639
mp 12599 1630 16640
intro 16641
gen 16642
mp 117 1630 16643
intro 16644
dne 16645
intro 16646
intro 16647
gen 16648
gen 16649
mp 221 16564 16650
intro 16651
imp 196 89
= 8 178
imp 16654 89
all 16655
imp 16656 89
imp 16653 16657
all 16658
imp 216 16659
all 16660
imp 107 89
imp 16662 270
all 16663
ind 216
mp 107 1630 12607
intro 16666
dne 16667
intro 16668
gen 16669
mp 16664 16665 16670
= 25 410
imp 16672 89
all 16673
imp 16674 89
spec 185 1 1630
spec 184 17 16676
imp 15481 475
spec 16678 1 1630
= 673 6
imp 16680 89
all 16681
imp 16682 89
imp 746 16683
spec 185 17 1630
spec 16684 1 16685
mp 131 16686 1630
subst 6847 203 5 14328 16687
mp 12599 1630 16688
intro 16689
mp 399 16679 16690
mp 395 16677 16691
subst 15477 203 5 14328 16692
mp 16675 1630 16693
intro 16694
gen 16695
mp 206 16565 16696
intro 16697
dne 16698
mp 16657 1630 16699
intro 16700
spec 107 6 1630
subst 15407 0 1 4834 16702
mp 16657 1630 16703
intro 16704
mp 202 16701 16705
intro 16706
dne 16707
intro 16708
gen 16709
intro 16710
gen 16711
mp 16661 16671 16712
mp 217 16652 16713
intro 16714
= 203 0
imp 16716 89
= 6 203
imp 16718 89
all 16719
imp 16720 89
imp 16717 16721
imp 208 16722
all 16723
= 0 0
imp 16725 89
= 0 203
imp 16727 89
all 16728
imp 16729 89
imp 16726 16730
ind 208
mp 16725 1630 16442
intro 16733
dne 16734
intro 16735
mp 16731 16732 16736
= 203 203
spec 16719 1 1630
refl 203
law 16740
mp 16738 16739 16741
intro 16742
intro 16743
intro 16744
gen 16745
mp 16724 16737 16746
mp 209 16715 16747
intro 16748
mp 196 16550 1630
spec 120 1 1630
spec 119 5 16751
subst 3456 5 1 1630 4962
mp 1669 16752 16753
mp 214 16750 16754
mp 8961 8962 16755
intro 16756
intro 16757
gen 16758
gen 16759
mp 200 16749 16760
intro 16761
nz 1
law 16763
+ 5 203
= 16765 13554
+ 1 6
= 16767 1716
= 6 0
imp 16768 16769
+ 1 178
= 16771 13
= 178 5
imp 16772 16773
all 16774
spec 46 203 1630
spec 16775 0 16776
spec 16770 5 16777
+ 17 6
= 16779 1
= 1 4190
refl 13554
law 16782
subst 16781 13554 5 13558 16783
subst 13534 5 13554 16784 1630
+ 17 2763
= 16786 1
+ 17 226
= 16788 13543
spec 11261 51 11262
spec 16789 1 16790
subst 16787 3118 13531 13541 16791
= 16779 25
refl 16765
law 16794
subst 16793 203 226 13596 16795
subst 16780 12456 13531 16792 16796
subst 16780 13531 7 13573 16797
subst 16780 7 13554 16785 16798
mp 16766 16778 16799
mp 16716 16764 16800
mp 89 1630 16801
intro 16802
gen 16803
mp 189 1630 16804
intro 16805
dne 16806
intro 16807
gen 16808
mp 192 16762 16809
intro 16810
spec 15690 1 1630
+ 410 5
= 16813 203
= 1 145
refl 25
law 16816
subst 16815 25 5 1630 16817
subst 3456 5 25 16818 4962
= 16813 1
+ 51 42
s 25
s 145
= 1 16823
= 16823 1
+ 42 51
+ 5 122
+ 16827 51
= 16828 1
+ 1 4183
spec 12457 17 12459
+ 1 1773
+ 5 1732
= 16833 8
refl 16832
law 16835
subst 16834 1773 4183 4189 16836
+ 16827 1
= 16838 11259
spec 22 17 10968
spec 16839 51 16840
subst 16829 16832 16830 16837 16841
subst 16829 16830 16821 16831 16842
s 42
= 1 16828
+ 42 0
s 16846
+ 16827 0
s 16848
= 16849 203
add0 42
law 16851
refl 16847
law 16853
subst 16850 16846 42 16852 16854
addS 42 0
law 16856
subst 16829 16847 16844 16855 16857
refl 16826
law 16859
subst 16845 16826 16844 16858 16860
= 16823 203
spec 4187 1 4188
refl 16822
law 16864
subst 16862 25 42 16863 16865
subst 16825 16844 16826 16861 16866
subst 16825 16826 16821 16843 16867
subst 16824 16822 16821 16868 16865
+ 5962 5
= 16870 1
+ 51 145
= 16872 226
refl 13543
law 16874
subst 16873 25 42 16863 16875
= 16604 5998
spec 3120 17 3121
spec 16877 1 16878
subst 16871 13543 16821 16876 16879
= 16813 13
refl 179
law 16882
subst 16881 178 4183 4204 16883
subst 16820 13542 16821 16880 16884
subst 16820 16821 16822 16869 16885
subst 16814 25 5 16819 16886
mp 180 16812 16887
intro 16888
mp 15692 1630 16889
intro 16890
gen 16891
mp 117 1630 16892
intro 16893
dne 16894
intro 16895
gen 16896
gen 16897
mp 186 16811 16898
intro 16899
spec 140 1 1630
+ 123 5
= 16902 18
= 6019 123
= 1745 122
imp 16904 16905
= 8395 8
= 8394 5
imp 16907 16908
all 16909
spec 40 123 1630
spec 16910 17 16911
spec 16906 5 16912
+ 1745 17
= 16914 1
+ 1 16827
+ 143 5
= 1 16917
= 16917 1
+ 5956 5
= 16920 1
+ 5 4186
spec 32 122 11277
+ 17 1745
= 16924 25
refl 11259
law 16926
subst 16925 123 4186 16588 16927
+ 5956 1
+ 17 138
= 16929 16930
spec 10925 122 10926
spec 16931 1 16932
subst 16921 11259 16922 16928 16933
subst 16921 16922 16916 16923 16934
= 16917 13
spec 11407 5 11408
refl 169
law 16938
subst 16936 145 16827 16937 16939
subst 16919 16838 16916 16935 16940
subst 16918 169 16916 16941 16939
+ 4186 5
+ 5 137
+ 16944 17
= 16945 1
+ 1 145
+ 5 143
= 16948 8
refl 16947
law 16950
subst 16949 145 16827 16937 16951
+ 16944 1
= 16953 6001
spec 22 122 10968
spec 16954 5 16955
subst 16946 16947 16916 16952 16956
= 16914 42
refl 16902
law 16959
subst 16958 123 4186 16588 16960
subst 16915 16943 16916 16957 16961
subst 16915 16916 169 16942 16962
subst 16915 169 18 1630 16963
mp 16903 16913 16964
mp 124 16901 16965
intro 16966
mp 142 1630 16967
intro 16968
gen 16969
mp 172 1630 16970
intro 16971
dne 16972
intro 16973
gen 16974
gen 16975
gen 16976
mp 177 16900 16977
intro 16978
+ 1148 1
= 16980 156
imp 16981 89
all 16982
imp 16983 89
+ 5806 1
= 16985 1148
imp 16986 89
all 16987
imp 16988 89
+ 11629 3888
+ 1148 16990
= 16991 156
spec 16987 16990 1630
+ 7419 64
+ 5806 16994
= 16995 1068
= 1 10812
refl 586
law 16998
subst 16997 586 137 1630 16999
subst 4038 137 586 17000 9746
* 10812 5
+ 7419 17002
+ 5806 17003
* 10812 1
= 17004 17005
= 1 1745
refl 123
law 17008
subst 17007 123 17 1630 17009
subst 3712 17 123 17010 6528
= 17004 1
+ 11629 908
+ 2772 17013
+ 64 17014
* 586 123
* 10812 1745
= 1 17017
= 17017 1
+ 5 327
* 17020 4186
+ 17 623
* 17022 16944
= 17023 1
+ 64 11629
+ 2772 908
+ 17025 17026
+ 11652 7419
+ 948 7327
+ 17028 17029
= 17030 1
+ 11629 17026
+ 64 17032
+ 7419 17029
+ 11652 17034
= 17035 11669
+ 7419 10895
+ 948 12981
= 17037 17038
spec 14001 2772 14002
spec 17039 908 17040
refl 17033
law 17042
subst 17036 17032 17014 17041 17043
+ 17028 1
+ 11652 12981
= 17045 17046
spec 11779 11629 11780
spec 17047 17026 17048
subst 17031 17033 17015 17044 17049
* 5 4186
* 327 4186
+ 17051 17052
* 17 16944
* 623 16944
+ 17054 17055
= 17056 1
+ 17025 17052
+ 17028 17055
= 17059 17045
= 17055 1
+ 2801 1148
+ 2805 5806
= 17063 1
+ 2772 1148
+ 948 5806
= 17066 10895
spec 11489 122 11490
refl 17065
law 17069
subst 17067 1148 908 17068 17070
+ 1 5806
= 17063 17072
refl 17062
law 17074
subst 17073 2801 2772 11491 17075
subst 17064 17065 17026 17071 17076
spec 16279 1 16280
spec 2808 122 17078
subst 17061 17062 17026 17077 17079
refl 17058
law 17081
subst 17060 17052 17026 17080 17082
+ 1 17055
= 17056 17084
= 17054 1
+ 59 11629
+ 69 7419
= 17088 13838
refl 17087
law 17090
subst 17089 59 64 13037 17091
spec 11036 1 11037
spec 72 122 17093
subst 17086 17087 17025 17092 17094
refl 17053
law 17096
subst 17085 17051 17025 17095 17097
subst 17057 17058 17027 17083 17098
* 17022 1
+ 70 2806
= 17100 17101
* 145 1
+ 273 59
= 17103 17104
all 17105
spec 80 5 1630
spec 17106 327 17107
spec 17102 4186 17108
subst 17024 17053 17027 17099 17109
subst 17024 17027 17015 17050 17110
* 17020 123
* 17022 1745
= 17113 17100
refl 17112
law 17115
subst 17114 123 4186 16588 17116
* 1 1745
= 17017 17118
spec 11128 5 11129
refl 17016
law 17121
subst 17119 586 17020 17120 17122
subst 17019 17112 17021 17117 17123
subst 17019 17021 17015 17111 17124
subst 17018 17016 17015 17125 17122
+ 2772 11629
+ 64 17127
+ 908 17128
+ 948 7419
+ 11652 17130
+ 7327 17131
= 17132 1
+ 908 17127
+ 64 17134
+ 7327 17130
+ 11652 17136
= 17137 11669
= 17136 1
+ 908 11629
+ 2772 17140
+ 7327 7419
+ 948 17142
= 17143 10895
+ 7327 1
+ 1 7327
= 17145 17146
spec 15 908 1630
spec 17147 11629 17148
refl 17141
law 17150
subst 17144 17140 17013 17149 17151
+ 7327 10895
+ 948 17145
= 17153 17154
+ 7354 8
+ 7354 1
+ 5 17157
= 17156 17158
all 17159
spec 34 908 1630
spec 17160 2772 17161
spec 17155 11629 17162
subst 17139 17141 17014 17152 17163
refl 17135
law 17165
subst 17138 17134 17014 17164 17166
+ 7327 11669
+ 11652 17145
= 17168 17169
spec 17160 64 17161
spec 17170 17127 17171
subst 17133 17135 17015 17167 17172
* 586 1
+ 11629 17174
+ 908 17175
+ 7327 17003
= 17177 17145
= 17003 1
+ 64 2772
+ 11629 17180
+ 11652 948
+ 7419 17182
= 17183 1
+ 11629 2772
+ 64 17185
+ 7419 948
+ 11652 17187
= 17188 11669
spec 13839 2772 13840
refl 17186
law 17191
subst 17189 17185 17127 17190 17192
+ 7419 11669
= 17194 17046
spec 14001 64 14002
spec 17195 2772 17196
subst 17184 17186 17128 17193 17197
= 17003 12981
= 17002 1
* 17020 1
* 17022 5
= 17202 1
+ 59 2801
+ 69 2805
= 17205 1
+ 64 2801
+ 11652 2805
= 17208 11669
refl 17207
law 17210
subst 17209 2801 2772 11491 17211
= 17205 11495
refl 17204
law 17214
subst 17213 59 64 13037 17215
subst 17206 17207 17180 17212 17216
spec 17102 1 17108
subst 17203 17204 17180 17217 17218
= 17002 64
refl 17174
law 17221
subst 17220 586 17020 17120 17222
subst 17200 17201 17180 17219 17223
refl 17175
law 17225
subst 17199 17174 17180 17224 17226
subst 17179 17181 17128 17198 17227
refl 17176
law 17229
subst 17178 17175 17128 17228 17230
+ 1 17003
= 17004 17232
+ 1148 17175
refl 17234
law 17235
subst 17233 1148 908 17068 17236
subst 17012 17176 17129 17231 17237
subst 17012 17129 17015 17173 17238
subst 17012 17015 17016 17126 17239
subst 17006 123 17 17011 17240
subst 16996 586 137 17001 17241
mp 16992 16993 17242
intro 17243
mp 16989 1630 17244
intro 17245
gen 17246
mp 126 1630 17247
intro 17248
dne 17249
mp 16984 1630 17250
intro 17251
gen 17252
mp 141 1630 17253
intro 17254
dne 17255
intro 17256
intro 17257
gen 17258
gen 17259
gen 17260
gen 17261
mp 168 16979 17262
intro 17263
+ 5953 1
= 17265 143
imp 17266 89
all 17267
imp 17268 89
+ 1151 1
= 17270 5953
imp 17271 89
all 17272
imp 17273 89
+ 5953 8
= 17275 143
spec 17272 8 1630
+ 1151 18
= 17278 4186
+ 10812 1
= 17278 17280
= 17278 1
+ 5 5992
+ 1 17283
+ 586 123
+ 10812 1745
= 1 17286
= 17286 1
+ 17020 4186
+ 17022 16944
= 17290 1
+ 1 5992
+ 5 17292
spec 32 5992 11277
+ 327 4186
+ 5 17295
+ 623 16944
+ 17 17297
= 17298 25
= 17297 1
+ 1 5953
+ 5 1151
= 17302 8
spec 11128 122 11129
refl 17301
law 17305
subst 17303 5953 5992 17304 17306
+ 630 8
+ 5 4678
= 17308 17309
all 17310
spec 34 327 1630
spec 17311 1 17312
spec 5979 122 17313
subst 17300 17301 17292 17307 17314
refl 17296
law 17316
subst 17299 17295 17292 17315 17317
+ 17022 1
+ 17 3899
= 17319 17320
spec 10925 327 10926
spec 17321 4186 17322
subst 17291 17296 17293 17318 17323
subst 17291 17293 17284 17294 17324
+ 17020 123
+ 17022 1745
= 17327 17319
refl 17326
law 17329
subst 17328 123 4186 16588 17330
+ 1 1745
= 17286 17332
refl 17285
law 17334
subst 17333 586 17020 17120 17335
subst 17288 17326 17289 17331 17336
subst 17288 17289 17284 17325 17337
subst 17287 17285 17284 17338 17335
+ 5992 13
+ 137 623
+ 17341 10977
= 17342 1
+ 1 17020
+ 122 17344
+ 5 17022
+ 137 17346
= 17347 1
+ 122 17020
+ 1 17349
+ 137 17022
+ 5 17351
= 17352 8
+ 137 25
= 17354 16930
spec 11419 5 11420
spec 17355 327 17356
refl 17350
law 17358
subst 17353 17349 17283 17357 17359
spec 6002 17020 11427
subst 17348 17350 17284 17360 17361
+ 327 13
+ 122 17363
+ 623 10977
+ 137 17365
= 17366 138
= 17365 1
+ 1 586
+ 5 10812
= 17370 8
refl 17369
law 17372
subst 17371 586 17020 17120 17373
spec 5979 5 17313
subst 17368 17369 17344 17374 17375
refl 17364
law 17377
subst 17367 17363 17344 17376 17378
+ 17341 1
+ 137 3899
= 17380 17381
= 16003 11416
all 17383
spec 23 122 1630
spec 17384 327 17385
spec 17382 13 17386
subst 17343 17364 17345 17379 17387
subst 17343 17345 17284 17362 17388
+ 5992 8
+ 17341 18
= 17391 17380
refl 17390
law 17393
subst 17392 8 13 11219 17394
+ 1 18
= 17278 17396
refl 17275
law 17398
subst 17397 5953 5992 17304 17399
subst 17282 17390 17340 17395 17400
subst 17282 17340 17284 17389 17401
subst 17282 17284 17285 17339 17402
subst 17281 123 17 17011 17403
subst 17279 586 137 17001 17404
mp 17276 17277 17405
intro 17406
mp 17274 1630 17407
intro 17408
gen 17409
mp 126 1630 17410
intro 17411
dne 17412
mp 17269 1630 17413
intro 17414
gen 17415
mp 141 1630 17416
intro 17417
dne 17418
intro 17419
intro 17420
gen 17421
gen 17422
gen 17423
gen 17424
mp 155 17264 17425
intro 17426
= 6000 17
spec 16526 8 1630
+ 327 18
= 17430 1
= 17430 13
= 1 8394
subst 17433 1745 122 1630 8532
refl 122
law 17435
subst 3877 122 1745 17434 17436
+ 1 16944
+ 8394 5
= 1 17439
= 17439 1
+ 8717 5
= 17442 1
+ 5 9777
spec 32 137 11277
+ 17 586
= 17446 25
spec 5969 1 5970
refl 6001
law 17449
subst 17447 138 9777 17448 17450
+ 8717 1
+ 17 2748
= 17452 17453
spec 10925 137 10926
spec 17454 1 17455
subst 17443 6001 17444 17451 17456
subst 17443 17444 17438 17445 17457
= 17439 13
spec 5969 5 5970
refl 6019
law 17461
subst 17459 1745 16944 17460 17462
subst 17441 16953 17438 17458 17463
subst 17440 6019 17438 17464 17462
+ 137 13
+ 327 10977
= 17467 1
+ 5 8394
= 17469 8
refl 17332
law 17471
subst 17470 1745 16944 17460 17472
spec 5980 1 5981
spec 11418 5 17474
subst 17468 17332 17438 17473 17475
= 17430 2748
refl 6000
law 17478
subst 17477 8 13 11219 17479
subst 17431 17466 17438 17476 17480
subst 17431 17438 6019 17465 17481
subst 17432 1745 122 17437 17482
subst 17431 123 17 17011 17483
mp 17428 17429 17484
intro 17485
mp 16528 1630 17486
intro 17487
gen 17488
mp 126 1630 17489
intro 17490
dne 17491
mp 10480 1630 17492
intro 17493
gen 17494
mp 126 1630 17495
intro 17496
dne 17497
intro 17498
intro 17499
gen 17500
gen 17501
gen 17502
mp 136 17427 17503
intro 17504
= 13554 1
spec 116 0 1630
= 4190 1
subst 17508 5 1 1630 13558
mp 17506 17507 17509
intro 17510
intro 17511
gen 17512
gen 17513
mp 121 17505 17514
intro 17515
= 4155 203
spec 110 51 1630
= 1 6
subst 17519 203 226 13596 16741
subst 13582 226 203 17520 13580
mp 17517 17518 17521
intro 17522
gen 17523
mp 113 17516 17524
intro 17525
spec 105 1 1630
spec 3 1 1630
mp 3 17527 17528
intro 17529
gen 17530
mp 108 17526 17531
intro 17532
= 1716 1
spec 100 0 1630
mp 17534 17535 13586
intro 17536
gen 17537
mp 103 17533 17538
intro 17539
* 1 0
= 17541 0
spec 95 0 1630
mul0 1
law 17544
mp 17542 17543 17545
intro 17546
gen 17547
mp 98 17540 17548
intro 17549
spec 90 1 1630
mp 56 17551 4993
intro 17552
gen 17553
mp 93 17550 17554
intro 17555
* 69 203
* 5 203
* 17 17558
= 17557 17559
imp 84 17560
all 17561
* 59 0
* 5 17541
= 17563 17564
ind 84
* 69 0
= 17567 1
* 5 0
= 16456 70
= 1 17569
refl 17541
law 17572
subst 17571 17541 0 17545 17573
refl 17569
law 17575
subst 17570 0 17541 17574 17576
= 1 16456
mul0 5
law 17579
subst 17578 17569 0 17580 17576
subst 4804 17569 17564 17577 17581
mul0 59
law 17583
subst 17568 0 17564 17582 17584
mp 17565 17566 17585
* 460 6
= 17587 1
+ 82 69
* 460 5
+ 17590 460
= 17591 1
+ 83 69
+ 14250 460
= 17594 1
+ 59 5
* 17 17596
+ 69 17
* 122 17598
= 17599 273
* 17 6
= 1 17601
mulS 5 1
law 17603
refl 17558
law 17605
subst 17602 17558 17596 17604 17606
refl 17597
law 17608
subst 17600 17596 17558 17607 17609
= 1 17599
+ 69 1
* 122 17612
+ 14250 273
= 17613 17614
spec 11845 59 11846
spec 17615 5 17616
subst 17611 17597 17593 17617 17609
subst 17595 17597 17559 17610 17618
= 17591 13336
refl 17589
law 17621
subst 17620 82 83 1630 17622
subst 17592 17593 17559 17619 17623
mulS 69 1
law 17625
subst 17588 17589 17559 17624 17626
intro 17627
gen 17628
mp 17562 17586 17629
gen 17630
gen 17631
mp 87 17556 17632
intro 17633
* 15959 5
= 17635 1
* 1 18
* 5 15959
= 17638 1
+ 7250 64
+ 11629 11652
= 17641 1
+ 70 64
+ 158 11652
= 17644 16408
spec 66 1 1630
spec 65 5 17646
refl 17643
law 17648
subst 17645 64 59 17647 17649
+ 1 11652
= 17641 17651
spec 65 17 17646
refl 17640
law 17654
subst 17652 7250 70 17653 17655
subst 17642 17643 77 17650 17656
* 5 123
+ 11629 59
= 17658 17659
spec 73 17 11072
spec 17660 5 17661
subst 17639 17640 77 17657 17662
* 15959 1
* 1 15959
= 17664 17665
spec 66 18 1630
spec 17666 1 17667
subst 17636 17637 77 17663 17668
gen 17669
gen 17670
gen 17671
mp 81 17634 17672
intro 17673
* 17 16765
* 17 203
+ 69 17676
= 17675 17677
imp 72 17678
all 17679
* 5 1716
+ 59 17569
= 17681 17682
ind 72
* 17 13554
= 17685 1
= 69 1
+ 59 0
+ 69 0
= 17689 17612
refl 17688
law 17691
subst 17690 0 17569 17581 17692
= 1 17689
add0 59
law 17695
subst 17694 17688 59 17696 17692
subst 17687 17688 17682 17693 17697
= 17685 70
refl 17681
law 17700
subst 17699 1716 1 13586 17701
subst 17686 59 17682 17698 17702
mp 17683 17684 17703
* 122 16779
= 17705 1
* 17 9
s 18
* 122 17708
= 17709 1
+ 68 17
* 122 18
+ 17712 122
= 17713 1
+ 71 17
+ 460 158
+ 17716 122
= 17717 1
+ 70 17
+ 69 17719
+ 158 122
+ 460 17721
+ 460 1
= 17722 17723
* 122 6
= 1 17725
mulS 17 1
law 17727
refl 17676
law 17729
subst 17726 17676 17719 17728 17730
refl 17720
law 17732
subst 17724 17719 17676 17731 17733
+ 17716 1
+ 460 16408
= 17735 17736
+ 5599 5
+ 17738 1
+ 5599 8
= 17739 17740
all 17741
spec 23 69 1630
spec 17742 70 17743
spec 17737 17 17744
subst 17718 17720 17677 17734 17745
= 17713 4186
refl 17711
law 17748
subst 17747 68 71 1630 17749
subst 17714 17715 17677 17746 17750
mulS 17 8
law 17752
subst 17710 17711 17677 17751 17753
= 17705 273
addS 5 1
law 17756
refl 17675
law 17758
subst 17755 16765 9 17757 17759
subst 17706 17707 17677 17754 17760
intro 17761
gen 17762
mp 17680 17704 17763
gen 17764
gen 17765
mp 75 17674 17766
intro 17767
= 17558 15109
imp 65 17769
all 17770
= 17541 48
ind 65
= 17569 1
subst 16393 48 0 16391 16395
subst 17774 0 48 17775 17545
mp 17772 17773 17776
= 17601 1
= 17598 1
+ 64 5
* 6 17
= 1 17781
spec 62 1 1630
spec 61 5 17783
refl 15109
law 17785
subst 17782 15109 17780 17784 17786
= 17598 42
refl 17596
law 17789
subst 17788 59 64 1630 17790
subst 17779 17780 15109 17787 17791
subst 17778 17596 15109 17792 17604
intro 17793
gen 17794
mp 17771 17777 17795
gen 17796
mp 67 17768 17797
intro 17798
* 6 203
+ 17558 203
= 17800 17801
imp 61 17802
all 17803
+ 17541 0
= 15233 17805
ind 61
= 15237 1
+ 17569 0
= 1 17809
add0 17541
law 17811
refl 17805
law 17813
subst 17810 17805 17541 17812 17814
subst 4804 17541 17805 17815 17574
subst 17808 0 17805 17816 15241
mp 17806 17807 17817
* 178 6
= 17819 1
+ 13803 178
= 17821 1
+ 60 6
+ 69 5
+ 17824 178
= 17825 1
+ 60 5
s 17827
+ 17824 17
s 17829
= 17830 1
+ 17596 1
s 17832
+ 17598 5
s 17834
= 17835 1
+ 17596 203
+ 17598 6
= 17838 16767
refl 17837
law 17840
subst 17839 17596 17558 17607 17841
= 1 17838
addS 17596 1
law 17844
subst 17843 17837 17833 17845 17841
subst 17836 17837 17801 17842 17846
= 17830 203
+ 17824 1
+ 17612 5
= 17849 17850
+ 556 1
+ 17723 5
= 17852 17853
all 17854
spec 29 59 1630
spec 17855 1 17856
spec 17851 5 17857
refl 17828
law 17859
subst 17848 17827 17832 17858 17860
subst 17831 17833 17801 17847 17861
addS 60 5
law 17863
subst 17826 17828 17801 17862 17864
= 17821 16771
subst 17866 58 60 1630 15361
subst 17822 17823 17801 17865 17867
mulS 6 1
law 17869
subst 17820 15359 17801 17868 17870
intro 17871
gen 17872
mp 17804 17818 17873
gen 17874
mp 63 17799 17875
intro 17876
* 51 203
= 17878 203
imp 56 17879
all 17880
* 51 0
= 17882 0
ind 56
mul0 51
law 17885
mp 17883 17884 17886
* 51 6
= 17888 1
+ 55 51
+ 293 51
= 17891 1
+ 55 0
s 17893
+ 293 0
s 17895
= 17896 1
s 55
= 294 203
refl 17898
law 17900
subst 17899 55 1 1630 17901
= 17896 203
add0 55
law 17904
refl 17894
law 17906
subst 17903 17893 55 17905 17907
subst 17897 17898 203 17902 17908
addS 55 0
law 17910
subst 17892 17894 203 17909 17911
mulS 51 1
law 17913
subst 17889 17890 203 17912 17914
intro 17915
gen 17916
mp 17881 17887 17917
mp 57 17877 17918
intro 17919
= 11019 1
+ 17541 1
+ 17569 5
= 17923 1
= 17923 13
refl 17922
law 17926
subst 17925 17541 0 17545 17927
subst 17924 2 1 17528 17928
mulS 1 0
law 17930
subst 17921 17922 1 17929 17931
gen 17932
mp 54 17920 17933
intro 17934
* 0 203
= 17936 0
imp 49 17937
all 17938
* 0 0
= 17940 0
ind 49
mul0 0
law 17943
mp 17941 17942 17944
* 0 6
= 17946 1
+ 48 0
+ 16392 0
= 17949 1
add0 48
law 17951
subst 17950 48 0 1630 17952
mulS 0 1
law 17954
subst 17947 17948 0 17953 17955
intro 17956
gen 17957
mp 17939 17945 17958
mp 50 17935 17959
intro 17960
= 123 25
imp 17962 6518
= 138 8
= 137 5
imp 17964 17965
all 17966
spec 40 17 1630
spec 17967 5 17968
spec 17963 1 17969
= 145 1
= 16827 1
spec 14 5 13579
subst 17972 13 8 17973 1630
subst 17971 42 8 17974 16863
mp 36 17970 17975
intro 17976
gen 17977
gen 17978
gen 17979
mp 47 17961 17980
intro 17981
+ 17 203
= 17983 16765
imp 17984 37
imp 38 17985
all 17986
= 13554 1716
imp 17988 114
ind 38
subst 17508 1716 1 13586 1630
subst 6324 13554 1 17991 16784
intro 17992
mp 17989 17990 17993
= 16822 9
inj 25 8
law 17996
+ 122 6
= 17998 1
subst 17999 16765 9 17757 1630
= 1 17998
addS 17 1
law 18002
refl 17983
law 18004
subst 18001 17983 16822 18003 18005
subst 16825 17983 9 18000 18006
mp 17995 17997 18007
mp 36 1630 18008
intro 18009
intro 18010
gen 18011
mp 17987 17994 18012
gen 18013
gen 18014
mp 41 17982 18015
intro 18016
+ 122 18
= 18018 1
+ 15959 5
= 18020 1
+ 10977 1
+ 16053 1
= 18023 11696
spec 10925 17 10926
spec 18024 1 18025
= 18020 13
spec 4187 5 4188
refl 19
law 18029
subst 18027 18 10977 18028 18030
subst 18021 18022 31 18026 18031
= 1 18020
+ 15959 1
= 18034 11695
spec 6021 5 6022
spec 18035 1 18036
subst 18033 19 20 18037 18030
subst 18019 19 31 18032 18038
gen 18039
gen 18040
gen 18041
mp 35 18017 18042
intro 18043
+ 17 13
+ 145 17
= 1 18046
spec 6021 1 6022
spec 10924 5 18048
refl 26
law 18050
subst 18047 26 18045 18049 18051
= 18018 123
refl 20
law 18054
subst 18053 8 13 11219 18055
subst 18019 18045 26 18052 18056
subst 18021 20 26 18057 18037
gen 18058
gen 18059
gen 18060
mp 30 18044 18061
intro 18062
+ 18 203
+ 17 16765
= 18064 18065
imp 21 18066
all 18067
+ 8 0
+ 5 1716
= 18069 18070
ind 21
+ 18 0
= 18073 1
= 18 25
= 1 13554
refl 1716
law 18077
subst 18076 1716 1 13586 18078
refl 8
law 18080
subst 18075 1 1716 18079 18081
add0 8
law 18083
subst 18074 8 18070 18082 18084
mp 18071 18072 18085
+ 15959 6
= 18087 1
s 19
s 18020
= 18090 1
s 20
s 18018
= 18093 1
+ 17 9
+ 122 17708
= 18096 123
= 1 16779
subst 18098 16765 9 17757 16795
refl 18095
law 18100
subst 18097 9 16765 18099 18101
= 1 18096
addS 17 8
law 18104
subst 18103 18095 18092 18105 18101
subst 18094 18095 18065 18102 18106
= 18090 203
refl 18089
law 18109
subst 18108 19 20 1630 18110
subst 18091 18092 18065 18107 18111
addS 18 1
law 18113
subst 18088 18089 18065 18112 18114
intro 18115
gen 18116
mp 18068 18086 18117
gen 18118
gen 18119
mp 24 18063 18120
intro 18121
= 16765 13526
imp 14 18123
all 18124
= 1716 2
ind 14
= 1 15993
refl 2
law 18129
subst 18128 2 1 17528 18130
subst 17506 1 2 18131 13586
mp 18126 18127 18132
= 17708 1
s 13
= 1 13529
spec 11 1 1630
spec 10 5 18137
subst 18136 13526 18135 18138 13598
= 17708 203
refl 9
law 18141
subst 18140 8 13 1630 18142
subst 18134 18135 13526 18139 18143
subst 16780 9 13526 18144 17757
intro 18145
gen 18146
mp 18125 18133 18147
gen 18148
mp 16 18122 18149
intro 18150
+ 6 203
s 16765
= 18152 18153
imp 10 18154
all 18155
+ 203 0
= 18157 13583
ind 10
+ 6 0
= 18160 1
subst 16718 1 1716 18079 16741
add0 203
law 18163
subst 18161 203 13583 18162 18164
mp 18158 18159 18165
+ 178 6
= 18167 1
s 7
s 13532
= 18170 1
s 9
s 17708
= 18173 203
refl 18172
law 18175
subst 18174 9 16765 18099 18176
= 18170 203
refl 18169
law 18179
subst 18178 7 9 1630 18180
subst 18171 18172 18153 18177 18181
addS 6 1
law 18183
subst 18168 18169 18153 18182 18184
intro 18185
gen 18186
mp 18156 18166 18187
gen 18188
mp 12 18151 18189
intro 18190
+ 0 203
= 18192 203
imp 3 18193
all 18194
+ 0 0
= 18196 0
ind 3
add0 0
law 18199
mp 18197 18198 18200
+ 0 6
= 18202 1
s 2
s 15993
= 18205 203
refl 18204
law 18207
subst 18206 2 1 1630 18208
addS 0 1
law 18210
subst 18203 18204 203 18209 18211
intro 18212
gen 18213
mp 18195 18201 18214
mp 4 18191 18215"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0)))) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n0 * n5) = n1) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((n1 = 0) → (n5 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n1) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n1) → False)) → False) → (((∀ n8 : Nat, ((((n1 * n8) + n5) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + n5)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((((((n1 = 0) → (n10 = ((n9 * n9) + n2))) → ((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n1) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n1) → False)) → False) → (((∀ n11 : Nat, ((((n1 * n11) + n10) = ((n9 * n9) + n2)) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n9) + n14) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n14 : Nat, ((n5 = ((n14 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n14 : Nat, ((n5 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n13)) → False)) → False) → False)) → False) → ((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n0) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, ((((((Nat.succ (Nat.succ 0)) * n10) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11)) + (n0 * n14)) = (n12 + (n0 * n15))) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, ((((n10 + ((Nat.succ (Nat.succ 0)) * n11)) + (n0 * n14)) = (n13 + (n0 * n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n8))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n9) + n14) = ((Nat.succ (Nat.succ 0)) * n4)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n14 : Nat, ((n5 = ((n14 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n14 : Nat, ((n5 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n13)) → False)) → False) → False)) → False) → ((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n0) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, ((((((Nat.succ (Nat.succ 0)) * n10) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11)) + (n0 * n14)) = (n12 + (n0 * n15))) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, ((((n10 + ((Nat.succ (Nat.succ 0)) * n11)) + (n0 * n14)) = (n13 + (n0 * n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n8))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → False)) → False))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n1)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n8) + n13) = n3) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n9)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n10)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n12)) → False)) → False) → False)) → False) → ((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n0) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, ((((((Nat.succ (Nat.succ 0)) * n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) + (n0 * n13)) = (n11 + (n0 * n14))) → False)) → False) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, ((((n9 + ((Nat.succ (Nat.succ 0)) * n10)) + (n0 * n13)) = (n12 + (n0 * n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n3) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n3) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n8) + n13) = n2) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n9)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n10)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n12)) → False)) → False) → False)) → False) → ((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n0) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, ((((((Nat.succ (Nat.succ 0)) * n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) + (n0 * n13)) = (n11 + (n0 * n14))) → False)) → False) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, ((((n9 + ((Nat.succ (Nat.succ 0)) * n10)) + (n0 * n13)) = (n12 + (n0 * n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n2) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n9) + n14) = n4) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n14 : Nat, ((n5 = ((n14 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n14 : Nat, ((n5 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n13)) → False)) → False) → False)) → False) → ((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n0) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, ((((((Nat.succ (Nat.succ 0)) * n10) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11)) + (n0 * n14)) = (n12 + (n0 * n15))) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, ((((n10 + ((Nat.succ (Nat.succ 0)) * n11)) + (n0 * n14)) = (n13 + (n0 * n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ n4) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n4) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n7) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n7) * n4))) → False)) → False) → (((∀ n12 : Nat, ((n3 = ((n12 * (Nat.succ ((Nat.succ n7) * n4))) + n8)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n7) * n6))) + n9)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n4))) → False)) → False) → (((∀ n12 : Nat, ((n3 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n4))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n0) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, ((((((Nat.succ (Nat.succ 0)) * n8) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9)) + (n0 * n12)) = (n10 + (n0 * n13))) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, ((((n8 + ((Nat.succ (Nat.succ 0)) * n9)) + (n0 * n12)) = (n11 + (n0 * n13))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n2) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)))) → ((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (n0 * n0)) → False)) → False))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n1) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ (Nat.succ n0))) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n7))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n3 + (Nat.succ 0)) = n2) → ((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n3) → False)) → False) → (((Nat.succ (Nat.succ 0)) + n4) = n3)) → ((((∀ n6 : Nat, (((n3 + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (n4 = 0)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((n3 = 0) → (n6 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n3) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n3) → False)) → False) → (((∀ n9 : Nat, ((((n3 * n9) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + n6)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((((((n3 = 0) → (n11 = ((n10 * n10) + n4))) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n3) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n3) → False)) → False) → (((∀ n12 : Nat, ((((n3 * n12) + n11) = ((n10 * n10) + n4)) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n5) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n5) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n5)))) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (n5 * n5)) → False)) → False))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0))))) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n5) = n0)) → ((∃ n5 : Nat, ((n0 * n5) = n1)) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) → ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) → (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n5 : Nat, ((n1 + n5) = (Nat.succ (Nat.succ 0)))) → (n2 = 0))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((((n1 = 0) → (n5 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n1)) → ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n1)) ∧ (∃ n8 : Nat, (((n1 * n8) + n5) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) ∧ (((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + n5)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (∃ n10 : Nat, ((((n1 = 0) → (n10 = ((n9 * n9) + n2))) ∧ ((∃ n11 : Nat, (((Nat.succ 0) + n11) = n1)) → ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n1)) ∧ (∃ n11 : Nat, (((n1 * n11) + n10) = ((n9 * n9) + n2)))))) ∧ ((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + 0)))))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n9) + n14) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4))) → (((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n14 : Nat, (n5 = ((n14 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n14 : Nat, (n5 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n13)))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) ∧ (∃ n14 : Nat, (((Nat.succ n13) + n14) = n0))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n10) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11)) + (n0 * n14)) = (n12 + (n0 * n15))))) ∧ (∃ n14 : Nat, (∃ n15 : Nat, (((n10 + ((Nat.succ (Nat.succ 0)) * n11)) + (n0 * n14)) = (n13 + (n0 * n15))))))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n6))) + (Nat.succ 0))))) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n8))) + 0)))))))))))) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n9) + n14) = ((Nat.succ (Nat.succ 0)) * n4))) → (((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n14 : Nat, (n5 = ((n14 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n14 : Nat, (n5 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n13)))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) ∧ (∃ n14 : Nat, (((Nat.succ n13) + n14) = n0))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n10) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11)) + (n0 * n14)) = (n12 + (n0 * n15))))) ∧ (∃ n14 : Nat, (∃ n15 : Nat, (((n10 + ((Nat.succ (Nat.succ 0)) * n11)) + (n0 * n14)) = (n13 + (n0 * n15))))))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n6))) + (Nat.succ 0))))) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n8))) + 0)))))))))))) → False)))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n1))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n3)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n8) + n13) = n3)) → (((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n9)))) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n10)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n12)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) ∧ (∃ n13 : Nat, (((Nat.succ n12) + n13) = n0))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((((Nat.succ (Nat.succ 0)) * n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) + (n0 * n13)) = (n11 + (n0 * n14))))) ∧ (∃ n13 : Nat, (∃ n14 : Nat, (((n9 + ((Nat.succ (Nat.succ 0)) * n10)) + (n0 * n13)) = (n12 + (n0 * n14))))))))))))))))) ∧ (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n3) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n3) * n5))) + (Nat.succ 0))))) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + 0)))))))))))) → (((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n8) + n13) = n2)) → (((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n9)))) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n10)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n12)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) ∧ (∃ n13 : Nat, (((Nat.succ n12) + n13) = n0))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((((Nat.succ (Nat.succ 0)) * n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) + (n0 * n13)) = (n11 + (n0 * n14))))) ∧ (∃ n13 : Nat, (∃ n14 : Nat, (((n9 + ((Nat.succ (Nat.succ 0)) * n10)) + (n0 * n13)) = (n12 + (n0 * n14))))))))))))))))) ∧ (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n2) * n5))) + (Nat.succ 0))))) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + 0)))))))))))) → False) → (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n4)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n3)) → ((∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n9) + n14) = n4)) → (((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n14 : Nat, (n5 = ((n14 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n14 : Nat, (n5 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n13)))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) ∧ (∃ n14 : Nat, (((Nat.succ n13) + n14) = n0))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n10) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11)) + (n0 * n14)) = (n12 + (n0 * n15))))) ∧ (∃ n14 : Nat, (∃ n15 : Nat, (((n10 + ((Nat.succ (Nat.succ 0)) * n11)) + (n0 * n14)) = (n13 + (n0 * n15))))))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ n4) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n4) * n6))) + (Nat.succ 0))))) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + 0)))))))))))) → False))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n7) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n7) * n4)))) ∧ (∃ n12 : Nat, (n3 = ((n12 * (Nat.succ ((Nat.succ n7) * n4))) + n8)))) → (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n7) * n6))) + n9)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n4)))) ∧ (∃ n12 : Nat, (n3 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n4))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) ∧ (∃ n12 : Nat, (((Nat.succ n11) + n12) = n0))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((((Nat.succ (Nat.succ 0)) * n8) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9)) + (n0 * n12)) = (n10 + (n0 * n13))))) ∧ (∃ n12 : Nat, (∃ n13 : Nat, (((n8 + ((Nat.succ (Nat.succ 0)) * n9)) + (n0 * n12)) = (n11 + (n0 * n13))))))))))))))))) ∧ (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n2) * n4))) + (Nat.succ 0))))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + 0)))))))))))) → False)))) → (∃ n2 : Nat, (((Nat.succ n1) + n2) = (n0 * n0))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n1) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n1)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ (Nat.succ n0)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n7))) + n2)))))))) → (((n3 + (Nat.succ 0)) = n2) → ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n3)) → (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ ((∃ n6 : Nat, ((n3 + n6) = (Nat.succ (Nat.succ 0)))) → (n4 = 0))) → ((∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, ((((n3 = 0) → (n6 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = n3)) → ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n3)) ∧ (∃ n9 : Nat, (((n3 * n9) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + n6)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → (∃ n11 : Nat, ((((n3 = 0) → (n11 = ((n10 * n10) + n4))) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n3)) → ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n3)) ∧ (∃ n12 : Nat, (((n3 * n12) + n11) = ((n10 * n10) + n4)))))) ∧ ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + 0)))))))))) → (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n5)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n5)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n5))))) → ((∃ n6 : Nat, ((n5 * n6) = n3)) → (∃ n6 : Nat, (((Nat.succ n2) + n6) = (n5 * n5))))))))))))))))))) :=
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
