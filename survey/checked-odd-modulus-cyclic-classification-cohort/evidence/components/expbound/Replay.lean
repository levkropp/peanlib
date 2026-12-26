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
* 1 5
s 11
= 4 12
imp 13 7
all 14
imp 15 7
v n2
* 3 12
+ 18 1
= 17 19
imp 20 7
all 21
imp 22 7
imp 23 7
imp 16 24
imp 25 7
s 17
+ 27 3
v n6
= 28 29
imp 30 7
all 31
imp 32 7
s 5
+ 34 3
v n3
* 27 36
s 37
= 35 38
imp 39 7
all 40
imp 41 7
v n4
* 3 38
+ 44 5
= 43 45
imp 46 7
all 47
imp 48 7
imp 49 7
imp 42 50
imp 51 7
v n7
* 5 53
s 54
+ 55 3
s 27
* 57 36
s 58
= 56 59
imp 60 7
all 61
imp 62 7
* 3 59
+ 64 54
= 43 65
imp 66 7
all 67
imp 68 7
imp 69 7
imp 63 70
imp 71 7
imp 52 72
imp 33 73
all 74
all 75
s 36
+ 77 3
s 43
* 79 5
s 80
= 78 81
imp 82 7
all 83
imp 84 7
* 3 81
+ 86 36
= 17 87
imp 88 7
all 89
imp 90 7
imp 91 7
imp 85 92
imp 93 7
imp 94 7
imp 76 95
imp 96 7
imp 97 7
imp 26 98
imp 99 7
imp 100 7
all 101
imp 102 7
imp 103 7
all 104
imp 105 7
+ 17 3
= 107 5
imp 108 7
all 109
imp 110 7
imp 106 111
all 112
all 113
imp 10 114
all 115"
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
= 8 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 2 5
imp 88 83
all 89
imp 90 83
all 91
= 8 6
imp 93 83
all 94
imp 95 83
all 96
= 5 1
= 25 5
imp 99 83
all 100
imp 101 83
imp 98 102
all 103
all 104
v n3
+ 106 1
= 107 17
imp 108 83
all 109
imp 110 83
= 107 5
imp 112 83
all 113
imp 114 83
imp 102 115
imp 111 116
all 117
all 118
all 119
v n4
+ 121 1
= 122 106
imp 123 83
all 124
imp 125 83
+ 121 17
+ 127 1
+ 106 5
= 128 129
imp 130 83
all 131
imp 132 83
imp 102 133
imp 126 134
all 135
all 136
all 137
all 138
* 121 17
+ 140 1
* 106 5
= 141 142
imp 143 83
all 144
imp 145 83
imp 102 146
imp 126 147
all 148
all 149
all 150
all 151
s 17
+ 153 1
= 154 6
imp 155 83
all 156
imp 157 83
imp 102 158
all 159
all 160
= 7 5
imp 162 83
all 163
imp 164 83
imp 165 83
all 166
= 1 0
imp 168 83
s 1
= 5 170
imp 171 83
all 172
imp 173 83
imp 169 174
all 175
imp 102 83
= 8 17
imp 178 83
all 179
imp 180 83
imp 177 181
all 182
all 183
imp 98 83
= 154 5
imp 186 83
all 187
imp 188 83
imp 185 189
imp 102 190
all 191
all 192
imp 181 98
imp 102 194
all 195
all 196
+ 51 1
= 198 6
imp 199 83
all 200
imp 201 83
all 202
s 106
= 7 204
imp 205 83
all 206
imp 207 83
* 204 1
+ 209 5
= 210 17
imp 211 83
all 212
imp 213 83
imp 214 83
imp 208 215
imp 216 83
imp 217 83
all 218
imp 219 83
all 220
all 221
* 153 106
s 223
= 7 224
imp 225 83
all 226
imp 227 83
* 224 1
+ 229 5
= 230 121
imp 231 83
all 232
imp 233 83
imp 234 83
imp 228 235
imp 236 83
* 1 224
+ 238 5
= 121 239
imp 240 83
all 241
imp 242 83
imp 243 83
imp 228 244
imp 245 83
imp 237 246
all 247
all 248
all 249
all 250
imp 246 83
all 252
imp 253 83
all 254
all 255
all 256
= 7 17
imp 258 83
all 259
imp 260 83
imp 177 261
all 262
all 263
s 121
+ 265 1
v n5
s 267
= 266 268
imp 269 83
all 270
imp 271 83
* 265 5
+ 273 106
= 274 267
* 265 1
+ 276 17
= 277 267
imp 278 181
imp 275 279
imp 272 280
all 281
all 282
all 283
all 284
all 285
all 286
= 154 204
imp 288 83
all 289
imp 290 83
+ 209 17
= 292 121
imp 293 83
all 294
imp 295 83
imp 296 83
imp 291 297
imp 298 83
= 210 121
imp 300 83
all 301
imp 302 83
imp 303 83
imp 208 304
imp 305 83
imp 306 98
imp 299 307
all 308
all 309
all 310
all 311
imp 246 237
all 313
all 314
all 315
all 316
* 204 121
s 318
= 154 319
imp 320 83
all 321
imp 322 83
* 1 319
+ 324 17
= 267 325
imp 326 83
all 327
imp 328 83
imp 329 83
imp 323 330
imp 331 83
= 7 319
imp 333 83
all 334
imp 335 83
+ 324 5
= 267 337
imp 338 83
all 339
imp 340 83
imp 341 83
imp 336 342
imp 343 83
imp 344 98
imp 332 345
all 346
all 347
all 348
all 349
all 350
s 51
+ 352 1
* 51 5
s 354
= 353 355
imp 356 83
all 357
imp 358 83
* 1 355
+ 360 51
= 17 361
imp 362 83
all 363
imp 364 83
imp 365 83
imp 359 366
imp 367 83
v n6
s 369
= 154 370
imp 371 83
all 372
imp 373 83
v n7
* 5 375
s 376
+ 377 1
s 153
* 379 106
s 380
= 378 381
imp 382 83
all 383
imp 384 83
* 1 381
+ 386 376
= 121 387
imp 388 83
all 389
imp 390 83
imp 391 83
imp 385 392
imp 393 83
imp 246 394
imp 374 395
all 396
all 397
+ 204 1
s 265
* 400 5
s 401
= 399 402
imp 403 83
all 404
imp 405 83
* 1 402
+ 407 106
= 17 408
imp 409 83
all 410
imp 411 83
imp 412 83
imp 406 413
imp 414 83
imp 415 83
imp 398 416
imp 417 83
imp 418 83
imp 368 419
imp 420 83
imp 421 83
all 422
imp 423 83
imp 424 83
all 425
imp 426 83
= 154 375
imp 428 83
all 429
imp 430 83
v n8
* 5 432
s 433
+ 434 1
= 435 381
imp 436 83
all 437
imp 438 83
+ 386 433
= 121 440
imp 441 83
all 442
imp 443 83
imp 444 83
imp 439 445
imp 446 83
imp 246 447
imp 431 448
all 449
all 450
* 268 5
s 452
= 399 453
imp 454 83
all 455
imp 456 83
* 1 453
+ 458 106
= 17 459
imp 460 83
all 461
imp 462 83
imp 463 83
imp 457 464
imp 465 83
imp 466 83
imp 451 467
imp 468 83
imp 469 83
imp 368 470
imp 471 83
imp 472 83
all 473
imp 474 83
imp 475 83
all 476
imp 477 83
* 1 106
= 5 479
imp 480 83
imp 478 481
imp 482 83
imp 483 83
all 484
imp 485 83
imp 427 486
all 487
all 488
all 489
= 154 0
imp 491 83
all 492
imp 493 83
* 5 369
s 495
+ 496 1
= 497 381
imp 498 83
all 499
imp 500 83
+ 386 495
= 121 502
imp 503 83
all 504
imp 505 83
imp 506 83
imp 501 507
imp 508 83
imp 246 509
imp 494 510
all 511
all 512
= 399 355
imp 514 83
all 515
imp 516 83
+ 360 106
= 17 518
imp 519 83
all 520
imp 521 83
imp 522 83
imp 517 523
imp 524 83
imp 525 83
imp 513 526
imp 527 83
imp 528 83
imp 368 529
imp 530 83
imp 531 83
all 532
imp 533 83
imp 534 83
all 535
imp 536 83
= 1 51
imp 537 538
all 539
all 540
= 198 17
imp 542 83
all 543
imp 544 83
= 198 5
imp 546 83
all 547
imp 548 83
= 198 69
imp 550 83
all 551
imp 552 83
imp 549 553
imp 545 554
all 555
all 556
= 154 369
imp 558 83
all 559
imp 560 83
imp 561 395
all 562
all 563
s 273
= 399 565
imp 566 83
all 567
imp 568 83
* 1 565
+ 570 106
= 17 571
imp 572 83
all 573
imp 574 83
imp 575 83
imp 569 576
imp 577 83
imp 578 83
imp 564 579
imp 580 83
imp 581 83
imp 368 582
imp 583 83
imp 584 83
all 585
imp 586 83
imp 587 83
all 588
imp 589 83
imp 590 549
all 591
all 592
imp 549 593
all 594
= 353 5
imp 596 83
all 597
imp 598 83
imp 590 102
all 600
all 601
imp 599 602
all 603
hyp
intro 605
imp 427 189
all 607
imp 601 608
all 609
imp 537 91
all 611
ind 601
spec 91 1 605
intro 614
gen 615
mp 612 613 616
s 375
= 154 618
imp 619 83
all 620
imp 621 83
imp 622 448
all 623
all 624
s 268
* 626 5
s 627
= 399 628
imp 629 83
all 630
imp 631 83
* 1 628
+ 633 106
= 17 634
imp 635 83
all 636
imp 637 83
imp 638 83
imp 632 639
imp 640 83
imp 641 83
imp 625 642
imp 643 83
imp 644 83
imp 368 645
imp 646 83
imp 647 83
all 648
imp 649 83
imp 650 83
all 651
imp 652 83
= 154 432
imp 654 83
all 655
imp 656 83
v n9
* 5 658
s 659
+ 660 1
= 661 381
imp 662 83
all 663
imp 664 83
+ 386 659
= 121 666
imp 667 83
all 668
imp 669 83
imp 670 83
imp 665 671
imp 672 83
imp 246 673
imp 657 674
all 675
all 676
* 370 5
s 678
= 399 679
imp 680 83
all 681
imp 682 83
* 1 679
+ 684 106
= 17 685
imp 686 83
all 687
imp 688 83
imp 689 83
imp 683 690
imp 691 83
imp 692 83
imp 677 693
imp 694 83
imp 695 83
imp 368 696
imp 697 83
imp 698 83
all 699
imp 700 83
imp 701 83
all 702
imp 703 83
* 1 121
= 5 705
imp 706 83
imp 704 707
imp 708 83
imp 709 83
all 710
imp 711 83
imp 653 712
imp 374 674
all 714
all 715
imp 716 416
imp 717 83
imp 718 83
imp 368 719
imp 720 83
imp 721 83
all 722
imp 723 83
imp 724 83
all 725
imp 726 83
v n10
* 5 728
s 729
+ 730 1
= 731 381
imp 732 83
all 733
imp 734 83
+ 386 729
= 121 736
imp 737 83
all 738
imp 739 83
imp 740 83
imp 735 741
imp 742 83
imp 246 743
imp 431 744
all 745
all 746
imp 747 467
imp 748 83
imp 749 83
imp 368 750
imp 751 83
imp 752 83
all 753
imp 754 83
imp 755 83
all 756
imp 757 83
* 1 267
= 5 759
imp 760 83
imp 758 761
imp 762 83
imp 763 83
all 764
imp 765 83
imp 727 766
all 767
spec 489 17 605
spec 768 5 769
spec 713 1 770
mp 427 771 605
= 399 17
imp 773 83
all 774
imp 775 83
= 266 5
imp 777 83
all 778
imp 779 83
= 1 17
refl 5
law 782
subst 781 5 479 605 783
* 5 121
= 7 785
imp 786 83
all 787
imp 788 83
= 399 6
imp 790 83
all 791
imp 792 83
= 266 153
imp 794 83
all 795
imp 796 83
imp 189 780
imp 797 798
+ 268 1
= 800 17
imp 801 83
all 802
imp 803 83
= 800 5
imp 805 83
all 806
imp 807 83
imp 102 808
imp 804 809
all 810
spec 119 153 605
spec 811 170 812
spec 799 479 813
= 122 5
imp 815 83
all 816
imp 817 83
= 266 6
imp 819 83
all 820
imp 821 83
imp 818 822
spec 160 17 605
spec 823 1 824
imp 704 818
spec 826 1 605
mp 478 827 605
mp 115 825 828
mp 793 814 829
* 5 352
+ 831 1
= 832 785
imp 833 83
all 834
imp 835 83
= 7 831
imp 837 83
all 838
imp 839 83
* 17 352
= 154 841
imp 842 83
all 843
imp 844 83
+ 841 1
= 846 5
imp 847 83
all 848
imp 849 83
imp 850 189
imp 845 851
= 399 5
imp 853 83
all 854
imp 855 83
imp 102 856
imp 776 857
all 858
* 1 352
spec 119 170 605
spec 859 860 861
spec 852 479 862
+ 1 1
= 1 831
= 831 1
+ 51 51
* 1 867
* 5 867
= 869 1
+ 52 52
* 5 51
+ 872 872
= 873 1
+ 1 52
+ 5 872
= 876 8
spec 53 1 605
refl 875
law 879
subst 877 52 1 878 880
+ 1 872
= 873 882
refl 871
law 884
subst 883 52 1 878 885
subst 874 875 864 881 886
* 5 198
+ 872 59
= 888 889
spec 74 1 605
spec 73 51 891
spec 890 51 892
subst 870 871 864 887 893
= 831 59
= 1 867
= 867 1
+ 51 0
s 898
= 899 170
add0 51
law 901
refl 899
law 903
subst 900 898 51 902 904
addS 51 0
law 906
subst 897 899 352 905 907
refl 867
law 909
subst 896 867 352 908 910
refl 860
law 912
subst 895 352 867 911 913
subst 866 868 864 894 914
subst 865 860 864 915 913
+ 17 17
= 8 917
imp 918 83
all 919
imp 920 83
+ 1 51
+ 5 51
= 923 1
= 1 6
= 6 1
spec 15 1 605
spec 14 51 927
= 1 923
+ 1 0
s 930
+ 5 0
s 932
= 933 170
add0 1
law 935
refl 931
law 937
subst 934 930 1 936 938
addS 1 0
law 940
subst 924 931 170 939 941
refl 922
law 943
subst 929 922 170 942 944
subst 926 922 198 928 945
refl 170
law 947
subst 925 170 198 946 948
subst 924 198 170 949 928
= 25 17
imp 951 83
all 952
imp 953 83
+ 17 51
+ 955 1
= 956 18
imp 957 83
all 958
imp 959 83
imp 549 960
imp 954 961
= 107 106
imp 963 83
all 964
imp 965 83
+ 106 17
+ 967 1
= 968 129
imp 969 83
all 970
imp 971 83
imp 102 972
imp 966 973
all 974
spec 138 1 605
spec 137 1 976
spec 975 51 977
spec 962 1 978
spec 86 1 605
mp 86 979 980
imp 704 549
imp 561 744
all 983
all 984
imp 985 579
imp 986 83
imp 987 83
imp 368 988
imp 989 83
imp 990 83
all 991
imp 992 83
imp 993 83
all 994
imp 995 83
imp 996 549
all 997
= 198 121
imp 999 83
all 1000
imp 1001 83
spec 594 106 605
= 353 121
imp 1004 83
all 1005
imp 1006 83
= 198 352
imp 1008 83
all 1009
imp 1010 83
imp 599 549
imp 1011 1012
imp 102 549
imp 545 1014
all 1015
spec 119 51 605
spec 1016 352 1017
spec 1013 106 1018
= 867 352
spec 1009 51 605
= 1 352
refl 352
law 1023
subst 1022 352 867 911 1024
mp 1020 1021 1025
intro 1026
mp 1011 1019 1027
mp 1007 1028 605
mp 1002 1003 1029
spec 998 17 1030
spec 982 1 1031
mp 478 1032 605
mp 549 981 1033
subst 921 922 170 950 1034
subst 189 864 860 916 1035
mp 840 863 1036
= 846 69
imp 1038 83
all 1039
imp 1040 83
imp 599 1041
imp 954 1042
* 106 17
+ 1044 1
= 1045 142
imp 1046 83
all 1047
imp 1048 83
imp 102 1049
imp 966 1050
all 1051
spec 151 1 605
spec 150 1 1053
spec 1052 352 1054
spec 1043 106 1055
mp 86 1056 980
mp 1007 1057 605
mp 836 1037 1058
mp 789 830 1059
subst 780 479 5 784 1060
intro 1061
mp 480 605 605
intro 1063
intro 1064
mp 482 605 1065
intro 1066
dne 1067
mp 480 1062 1068
intro 1069
mp 478 605 605
intro 1071
intro 1072
mp 482 605 1073
intro 1074
dne 1075
mp 478 1070 1076
intro 1077
mp 483 1078 605
mp 776 605 1079
intro 1080
gen 1081
mp 485 772 1082
intro 1083
dne 1084
intro 1085
gen 1086
intro 1087
gen 1088
mp 610 617 1089
intro 1090
gen 1091
mp 604 606 1092
intro 1093
imp 427 549
all 1095
imp 592 1096
all 1097
imp 537 549
all 1099
ind 592
= 1 5
imp 494 395
all 1103
all 1104
imp 1105 526
imp 1106 83
imp 1107 83
imp 368 1108
imp 1109 83
imp 1110 83
all 1111
imp 1112 83
imp 1113 83
all 1114
imp 1115 83
imp 1116 538
spec 540 5 605
spec 1117 1 1118
mp 537 1119 605
refl 1
law 1121
subst 1102 1 51 1120 1122
spec 86 51 605
subst 549 51 1 1123 1124
intro 1125
gen 1126
mp 1100 1101 1127
subst 781 5 479 1068 783
spec 556 1 605
spec 555 106 1130
spec 982 1 605
mp 478 1132 1076
mp 549 1131 1133
mp 1002 1134 605
subst 549 479 5 1129 1135
mp 545 605 1136
intro 1137
gen 1138
mp 485 772 1139
intro 1140
dne 1141
intro 1142
gen 1143
intro 1144
gen 1145
mp 1098 1128 1146
intro 1147
gen 1148
mp 595 1094 1149
intro 1150
* 51 51
+ 1152 1
= 1153 69
imp 1154 83
all 1155
imp 1156 83
= 198 1152
imp 1158 83
all 1159
imp 1160 83
= 1153 5
imp 1162 83
all 1163
imp 1164 83
imp 1165 549
imp 1161 1166
spec 1016 1152 1017
spec 1167 59 1168
= 51 1152
= 51 1
imp 1171 549
spec 104 51 605
spec 1172 1152 1173
= 1 1152
spec 56 51 605
refl 1152
law 1177
subst 1175 1152 51 1176 1178
mp 1170 1174 1179
mp 1161 1169 1180
= 198 106
imp 1182 83
all 1183
imp 1184 83
= 1153 142
imp 1186 83
all 1187
imp 1188 83
imp 549 1189
imp 1185 1190
* 51 17
+ 1192 1
* 121 5
= 1193 1194
imp 1195 83
all 1196
imp 1197 83
imp 102 1198
imp 1002 1199
all 1200
= 1193 142
imp 1202 83
all 1203
imp 1204 83
imp 102 1205
imp 1185 1206
all 1207
all 1208
spec 151 51 605
spec 1209 5 1210
spec 1201 51 1211
spec 1191 1 1212
mp 545 1213 605
mp 549 1214 605
mp 1157 1181 1215
intro 1216
intro 1217
gen 1218
gen 1219
mp 557 1151 1220
intro 1221
= 5 51
= 17 51
s 1192
= 266 1225
imp 1226 83
all 1227
imp 1228 83
* 1 1225
+ 1230 121
= 106 1231
imp 1232 83
all 1233
imp 1234 83
imp 1235 83
imp 1229 1236
imp 1237 83
= 7 1225
imp 1239 83
all 1240
imp 1241 83
+ 1230 5
= 106 1243
imp 1244 83
all 1245
imp 1246 83
imp 1247 83
imp 1242 1248
imp 1249 83
= 106 1
imp 1250 1251
imp 1238 1252
* 51 106
s 1254
= 154 1255
imp 1256 83
all 1257
imp 1258 83
* 1 1255
+ 1260 17
= 121 1261
imp 1262 83
all 1263
imp 1264 83
imp 1265 83
imp 1259 1266
imp 1267 83
= 7 1255
imp 1269 83
all 1270
imp 1271 83
+ 1260 5
= 121 1273
imp 1274 83
all 1275
imp 1276 83
imp 1277 83
imp 1272 1278
imp 1279 83
imp 1280 98
imp 1268 1281
all 1282
= 369 325
imp 1284 83
all 1285
imp 1286 83
imp 1287 83
imp 323 1288
imp 1289 83
= 369 337
imp 1291 83
all 1292
imp 1293 83
imp 1294 83
imp 336 1295
imp 1296 83
imp 1297 98
imp 1290 1298
all 1299
all 1300
all 1301
spec 350 5 605
spec 1302 1 1303
spec 348 0 1304
spec 1283 17 1305
spec 1253 51 1306
mp 525 1307 605
mp 368 1308 605
intro 1309
mp 525 605 605
intro 1311
intro 1312
mp 527 605 1313
intro 1314
dne 1315
mp 525 1310 1316
intro 1317
mp 513 605 605
intro 1319
intro 1320
mp 527 605 1321
intro 1322
dne 1323
mp 513 1318 1324
intro 1325
mp 528 605 605
intro 1327
intro 1328
mp 530 605 1329
intro 1330
dne 1331
mp 528 1326 1332
intro 1333
mp 368 605 605
intro 1335
intro 1336
mp 530 605 1337
intro 1338
dne 1339
mp 368 1334 1340
intro 1341
mp 531 1342 605
mp 1224 605 1343
intro 1344
gen 1345
mp 533 605 1346
intro 1347
dne 1348
mp 1223 605 1349
intro 1350
gen 1351
mp 536 605 1352
intro 1353
dne 1354
intro 1355
gen 1356
gen 1357
mp 541 1222 1358
intro 1359
= 17 705
imp 1361 83
imp 704 1362
imp 1363 83
imp 1364 83
all 1365
imp 1366 83
= 154 658
imp 1368 83
all 1369
imp 1370 83
imp 1371 744
all 1372
all 1373
* 618 5
s 1375
= 399 1376
imp 1377 83
all 1378
imp 1379 83
* 1 1376
+ 1381 106
= 17 1382
imp 1383 83
all 1384
imp 1385 83
imp 1386 83
imp 1380 1387
imp 1388 83
imp 1389 83
imp 1374 1390
imp 1391 83
imp 1392 83
imp 368 1393
imp 1394 83
imp 1395 83
all 1396
imp 1397 83
imp 1398 83
all 1399
imp 1400 83
= 106 759
imp 1402 83
imp 1401 1403
imp 1404 83
imp 1405 83
all 1406
imp 1407 83
* 268 17
s 1409
= 7 1410
imp 1411 83
all 1412
imp 1413 83
* 1 1410
+ 1415 5
= 106 1416
imp 1417 83
all 1418
imp 1419 83
imp 1420 83
imp 1414 1421
imp 1422 83
imp 1423 83
all 1424
= 267 239
imp 1426 83
all 1427
imp 1428 83
imp 1429 83
imp 228 1430
imp 1431 83
imp 1432 83
all 1433
imp 1434 83
all 1435
spec 256 5 605
spec 1436 1 1437
spec 254 106 1438
= 154 728
imp 1440 83
all 1441
imp 1442 83
v n11
* 5 1444
s 1445
+ 1446 1
= 1447 381
imp 1448 83
all 1449
imp 1450 83
+ 386 1445
= 121 1452
imp 1453 83
all 1454
imp 1455 83
imp 1456 83
imp 1451 1457
imp 1458 83
imp 246 1459
imp 1443 1460
all 1461
all 1462
s 432
* 1464 5
s 1465
= 399 1466
imp 1467 83
all 1468
imp 1469 83
* 1 1466
+ 1471 106
= 17 1472
imp 1473 83
all 1474
imp 1475 83
imp 1476 83
imp 1470 1477
imp 1478 83
imp 1479 83
imp 1463 1480
imp 1481 83
imp 1482 83
imp 368 1483
imp 1484 83
imp 1485 83
all 1486
imp 1487 83
imp 1488 83
all 1489
imp 1490 83
* 1 369
= 121 1492
imp 1493 83
imp 1491 1494
imp 1495 83
imp 1496 83
all 1497
imp 1498 83
spec 1497 1 605
= 121 361
imp 1501 83
all 1502
imp 1503 83
imp 1504 83
imp 359 1505
imp 1506 83
= 369 239
imp 1508 83
all 1509
imp 1510 83
imp 1511 83
imp 228 1512
imp 1513 83
= 369 666
imp 1515 83
all 1516
imp 1517 83
imp 1518 83
imp 665 1519
imp 1520 83
imp 1514 1521
imp 657 1522
all 1523
all 1524
= 154 679
imp 1526 83
all 1527
imp 1528 83
+ 684 17
= 121 1530
imp 1531 83
all 1532
imp 1533 83
imp 1534 83
imp 1529 1535
imp 1536 83
imp 1537 83
imp 1525 1538
imp 1539 83
imp 1540 83
imp 1507 1541
imp 1542 83
imp 1543 83
all 1544
imp 1545 83
spec 1399 17 605
= 353 1225
imp 1548 83
all 1549
imp 1550 83
+ 1230 51
= 106 1552
imp 1553 83
all 1554
imp 1555 83
imp 1556 83
imp 1551 1557
imp 1558 83
* 153 121
s 1560
= 7 1561
imp 1562 83
all 1563
imp 1564 83
* 1 1561
+ 1566 5
= 267 1567
imp 1568 83
all 1569
imp 1570 83
imp 1571 83
imp 1565 1572
imp 1573 83
* 379 121
s 1575
= 435 1576
imp 1577 83
all 1578
imp 1579 83
* 1 1576
+ 1581 433
= 267 1582
imp 1583 83
all 1584
imp 1585 83
imp 1586 83
imp 1580 1587
imp 1588 83
imp 1574 1589
imp 431 1590
all 1591
all 1592
imp 1593 1424
imp 1594 83
imp 1595 83
imp 1559 1596
imp 1597 83
spec 1544 5 605
mp 1559 605 605
= 399 1464
imp 1601 83
all 1602
imp 1603 83
* 204 267
s 1605
= 7 1606
imp 1607 83
all 1608
imp 1609 83
* 1 1606
+ 1611 5
= 369 1612
imp 1613 83
all 1614
imp 1615 83
imp 1616 83
imp 1610 1617
imp 1618 83
s 204
* 1620 267
s 1621
= 661 1622
imp 1623 83
all 1624
imp 1625 83
* 1 1622
+ 1627 659
= 369 1628
imp 1629 83
all 1630
imp 1631 83
imp 1632 83
imp 1626 1633
imp 1634 83
imp 1619 1635
imp 1604 1636
s 658
= 154 1638
imp 1639 83
all 1640
imp 1641 83
* 153 369
s 1643
= 7 1644
imp 1645 83
all 1646
imp 1647 83
* 1 1644
+ 1649 5
= 375 1650
imp 1651 83
all 1652
imp 1653 83
imp 1654 83
imp 1648 1655
imp 1656 83
* 379 369
s 1658
= 731 1659
imp 1660 83
all 1661
imp 1662 83
* 1 1659
+ 1664 729
= 375 1665
imp 1666 83
all 1667
imp 1668 83
imp 1669 83
imp 1663 1670
imp 1671 83
imp 1657 1672
imp 1642 1673
all 1674
spec 1675 5 605
spec 1637 1 1676
+ 375 1
= 1678 618
imp 1679 83
all 1680
imp 1681 83
= 399 432
imp 1683 83
all 1684
imp 1685 83
+ 432 1
= 1687 5
imp 1688 83
all 1689
imp 1690 83
imp 1691 856
imp 1686 1692
= 266 17
imp 1694 83
all 1695
imp 1696 83
imp 102 780
imp 1697 1698
all 1699
spec 119 6 605
spec 1700 369 1701
spec 1693 370 1702
mp 431 1703 605
spec 96 369 605
mp 1682 1704 1705
mp 622 1677 1706
mp 1574 1707 605
intro 1708
intro 1709
gen 1710
gen 1711
mp 1593 605 1712
mp 1423 1713 605
intro 1714
mp 1595 1600 1715
intro 1716
mp 1598 1599 1717
intro 1718
mp 1546 1547 1719
intro 1720
mp 1401 605 1721
* 626 17
s 1723
= 497 1724
imp 1725 83
all 1726
imp 1727 83
* 1 1724
+ 1729 495
= 106 1730
imp 1731 83
all 1732
imp 1733 83
imp 1734 83
imp 1728 1735
imp 1736 83
= 266 1724
imp 1738 83
all 1739
imp 1740 83
+ 1729 121
= 106 1742
imp 1743 83
all 1744
imp 1745 83
imp 1746 83
imp 1741 1747
imp 1748 83
s 370
* 1750 106
s 1751
= 800 1752
imp 1753 83
all 1754
imp 1755 83
* 1 1752
+ 1757 267
= 121 1758
imp 1759 83
all 1760
imp 1761 83
imp 1762 83
imp 1756 1763
imp 1764 83
= 7 1752
imp 1766 83
all 1767
imp 1768 83
+ 1757 5
= 121 1770
imp 1771 83
all 1772
imp 1773 83
imp 1774 83
imp 1769 1775
imp 1776 83
= 121 1
imp 1777 1778
imp 1765 1779
s 618
* 1781 121
s 1782
= 154 1783
imp 1784 83
all 1785
imp 1786 83
* 1 1783
+ 1788 17
= 267 1789
imp 1790 83
all 1791
imp 1792 83
imp 1793 83
imp 1787 1794
imp 1795 83
= 7 1783
imp 1797 83
all 1798
imp 1799 83
+ 1788 5
= 267 1801
imp 1802 83
all 1803
imp 1804 83
imp 1805 83
imp 1800 1806
imp 1807 83
imp 1808 98
imp 1796 1809
all 1810
= 154 1606
imp 1812 83
all 1813
imp 1814 83
+ 1611 17
= 369 1816
imp 1817 83
all 1818
imp 1819 83
imp 1820 83
imp 1815 1821
imp 1822 83
imp 1619 98
imp 1823 1824
all 1825
all 1826
= 375 325
imp 1828 83
all 1829
imp 1830 83
imp 1831 83
imp 323 1832
imp 1833 83
= 375 337
imp 1835 83
all 1836
imp 1837 83
imp 1838 83
imp 336 1839
imp 1840 83
imp 1841 98
imp 1834 1842
all 1843
all 1844
all 1845
spec 350 17 605
spec 1846 5 1847
spec 1827 265 1848
spec 1811 106 1849
spec 1780 759 1850
mp 1749 1851 605
= 800 268
imp 1853 83
all 1854
imp 1855 83
+ 370 1
= 1857 370
imp 1858 83
all 1859
imp 1860 83
* 370 106
s 1862
= 7 1863
imp 1864 83
all 1865
imp 1866 83
* 1 1863
+ 1868 5
= 121 1869
imp 1870 83
all 1871
imp 1872 83
imp 1873 83
imp 1867 1874
imp 1875 83
= 378 1752
imp 1877 83
all 1878
imp 1879 83
+ 1757 376
= 121 1881
imp 1882 83
all 1883
imp 1884 83
imp 1885 83
imp 1880 1886
imp 1887 83
imp 1876 1888
imp 1861 1889
imp 622 1590
all 1891
spec 1892 121 605
spec 1890 1 1893
spec 86 265 605
mp 1856 1894 1895
mp 1423 1896 605
mp 1737 1852 1897
mp 1402 1722 1898
intro 1899
mp 1405 1500 1900
intro 1901
mp 1499 605 1902
intro 1903
gen 1904
mp 1425 1439 1905
intro 1906
dne 1907
intro 1908
mp 415 605 605
intro 1910
intro 1911
mp 417 605 1912
intro 1913
dne 1914
mp 415 1909 1915
intro 1916
mp 398 605 605
intro 1918
intro 1919
mp 417 605 1920
intro 1921
dne 1922
mp 398 1917 1923
intro 1924
mp 418 605 605
intro 1926
intro 1927
mp 420 605 1928
intro 1929
dne 1930
mp 418 1925 1931
intro 1932
mp 420 605 1337
intro 1934
dne 1935
mp 368 1933 1936
intro 1937
mp 421 1938 605
mp 1408 605 1939
intro 1940
gen 1941
mp 423 605 1942
intro 1943
dne 1944
mp 1367 605 1945
intro 1946
gen 1947
mp 426 605 1948
intro 1949
dne 1950
intro 1951
gen 1952
gen 1953
gen 1954
mp 490 1360 1955
intro 1956
* 319 1
+ 1958 5
= 1959 267
imp 1960 83
all 1961
imp 1962 83
imp 1963 83
imp 336 1964
imp 1965 83
+ 1958 17
= 1967 267
imp 1968 83
all 1969
imp 1970 83
imp 1971 83
imp 323 1972
imp 1973 83
* 265 267
s 1975
= 399 1976
imp 1977 83
all 1978
imp 1979 83
* 1976 1
+ 1981 106
= 1982 369
imp 1983 83
all 1984
imp 1985 83
imp 1986 83
imp 1980 1987
imp 1988 83
= 7 1976
imp 1990 83
all 1991
imp 1992 83
+ 1981 5
= 1994 369
imp 1995 83
all 1996
imp 1997 83
imp 1998 83
imp 1993 1999
imp 2000 83
= 17 1
imp 2001 2002
imp 1989 2003
* 268 369
s 2005
= 154 2006
imp 2007 83
all 2008
imp 2009 83
* 2006 1
+ 2011 17
= 2012 375
imp 2013 83
all 2014
imp 2015 83
imp 2016 83
imp 2010 2017
imp 2018 83
= 7 2006
imp 2020 83
all 2021
imp 2022 83
+ 2011 5
= 2024 375
imp 2025 83
all 2026
imp 2027 83
imp 2028 83
imp 2023 2029
imp 2030 83
imp 2031 98
imp 2019 2032
all 2033
= 292 432
imp 2035 83
all 2036
imp 2037 83
imp 2038 83
imp 291 2039
imp 2040 83
= 210 432
imp 2042 83
all 2043
imp 2044 83
imp 2045 83
imp 208 2046
imp 2047 83
imp 2048 98
imp 2041 2049
all 2050
all 2051
spec 311 121 605
spec 2052 223 2053
spec 2034 5 2054
spec 2004 1 2055
* 1 1976
+ 2057 5
= 369 2058
imp 2059 83
all 2060
imp 2061 83
imp 2062 83
imp 1993 2063
imp 2064 83
imp 2065 2001
* 1644 1
+ 2067 5
= 2068 375
imp 2069 83
all 2070
imp 2071 83
imp 2072 83
imp 1648 2073
imp 2074 83
imp 1657 2075
all 2076
= 432 239
imp 2078 83
all 2079
imp 2080 83
imp 2081 83
imp 228 2082
imp 2083 83
= 230 432
imp 2085 83
all 2086
imp 2087 83
imp 2088 83
imp 228 2089
imp 2090 83
imp 2084 2091
all 2092
all 2093
spec 316 121 605
spec 2094 106 2095
spec 2077 17 2096
spec 2066 5 2097
mp 332 2098 605
mp 1974 2056 2099
spec 2066 1 2097
mp 344 2101 605
mp 1966 2100 2102
intro 2103
intro 2104
gen 2105
gen 2106
gen 2107
gen 2108
gen 2109
mp 351 1957 2110
intro 2111
mp 228 605 605
intro 2113
intro 2114
mp 245 605 2115
intro 2116
dne 2117
mp 228 605 2118
mp 243 605 605
intro 2120
intro 2121
mp 245 605 2122
intro 2123
dne 2124
spec 1969 1 605
* 319 5
+ 2127 17
= 2128 1
= 1 267
refl 121
law 2131
subst 2130 121 239 605 2132
= 2128 42
= 1958 324
spec 66 224 605
spec 2135 1 2136
refl 230
law 2138
subst 2134 229 238 2137 2139
subst 2129 239 121 2133 2140
mp 231 2126 2141
intro 2142
mp 1971 605 2143
intro 2144
gen 2145
mp 242 2125 2146
intro 2147
dne 2148
mp 234 2119 2149
intro 2150
intro 2151
gen 2152
gen 2153
gen 2154
gen 2155
mp 317 2112 2156
intro 2157
imp 278 83
all 2159
= 106 17
+ 273 17
= 274 2162
+ 1 121
+ 1 106
= 2164 2165
= 121 106
imp 2166 2167
+ 1 267
= 2169 13
= 267 5
imp 2170 2171
all 2172
spec 46 106 605
spec 2173 17 2174
spec 2168 273 2175
+ 1409 121
= 2177 1
= 369 1
* 268 1
+ 2180 106
+ 1409 106
= 2181 2182
= 8 106
imp 2184 83
all 2185
imp 2186 83
imp 2187 2002
imp 115 2188
spec 196 5 605
spec 2189 1 2190
= 399 268
imp 2192 83
all 2193
imp 2194 83
= 266 370
imp 2196 83
all 2197
imp 2198 83
+ 452 106
= 2200 369
+ 2180 121
= 2202 369
imp 2203 181
imp 2201 2204
imp 2199 2205
= 800 618
imp 2207 83
all 2208
imp 2209 83
+ 678 121
= 2211 375
* 370 1
+ 2213 267
= 2214 375
imp 2215 181
imp 2212 2216
imp 2210 2217
all 2218
= 1857 1464
imp 2220 83
all 2221
imp 2222 83
+ 1375 267
= 2224 432
* 618 1
+ 2226 17
= 2227 432
imp 2228 181
imp 2225 2229
imp 2223 2230
all 2231
all 2232
= 266 1638
imp 2234 83
all 2235
imp 2236 83
+ 1465 106
= 2238 658
* 1464 1
+ 2240 17
= 2241 658
imp 2242 181
imp 2239 2243
imp 2237 2244
all 2245
all 2246
all 2247
= 274 728
= 277 728
imp 2250 181
imp 2249 2251
imp 272 2252
all 2253
all 2254
all 2255
all 2256
spec 286 267 605
spec 2257 121 2258
spec 2248 17 2259
spec 2233 106 2260
spec 2219 1 2261
spec 2206 5 2262
mp 2195 2263 605
mp 278 2264 605
mp 275 2265 605
mp 102 2191 2266
= 800 370
imp 2268 83
all 2269
imp 2270 83
= 2177 369
= 2181 369
imp 2273 2187
imp 2272 2274
imp 2271 2275
= 1857 618
imp 2277 83
all 2278
imp 2279 83
+ 678 267
= 2281 375
+ 2213 121
= 2283 375
imp 2284 181
imp 2282 2285
imp 2280 2286
all 2287
+ 618 1
= 2289 1464
imp 2290 83
all 2291
imp 2292 83
+ 1375 369
= 2294 432
imp 2295 2229
imp 2293 2296
all 2297
all 2298
spec 2248 106 2259
spec 2299 17 2300
spec 2288 5 2301
spec 2276 1 2302
mp 272 2303 605
mp 275 2304 605
mp 278 2305 605
mp 181 2267 2306
subst 781 5 1 2307 783
subst 1102 1 5 2308 1122
refl 2162
law 2310
subst 2183 5 1 2309 2311
= 1 2200
refl 277
law 2314
subst 2313 277 267 605 2315
subst 2179 277 2162 2312 2316
subst 2178 267 2162 2317 605
mp 2163 2176 2318
mp 2161 605 2319
intro 2320
gen 2321
mp 2160 605 2322
intro 2323
dne 2324
mp 37 605 2325
intro 2326
gen 2327
mp 295 605 2328
intro 2329
dne 2330
intro 2331
mp 303 605 605
intro 2333
intro 2334
mp 305 605 2335
intro 2336
dne 2337
mp 303 2332 2338
intro 2339
mp 208 605 605
intro 2341
intro 2342
mp 305 605 2343
intro 2344
dne 2345
mp 208 2340 2346
intro 2347
mp 306 2348 605
intro 2349
mp 296 605 605
intro 2351
intro 2352
mp 298 605 2353
intro 2354
dne 2355
mp 296 2350 2356
intro 2357
mp 291 605 605
intro 2359
intro 2360
mp 298 605 2361
intro 2362
dne 2363
mp 291 2358 2364
intro 2365
mp 299 2366 605
intro 2367
intro 2368
gen 2369
gen 2370
gen 2371
gen 2372
mp 312 2158 2373
intro 2374
s 2177
+ 2376 1
= 2377 2177
imp 2378 83
all 2379
imp 2380 83
spec 166 274 605
+ 2200 1
= 2383 2177
imp 2384 83
all 2385
imp 2386 83
= 2377 2200
imp 2388 83
all 2389
imp 2390 83
+ 1862 267
s 2392
+ 2393 1
* 370 17
+ 2395 121
= 2394 2396
imp 2397 83
all 2398
imp 2399 83
+ 2396 1
= 2401 5
imp 2402 83
all 2403
imp 2404 83
= 2394 5
imp 2406 83
all 2407
imp 2408 83
imp 2405 2409
imp 2400 2410
* 618 121
+ 2412 369
s 2413
+ 2414 1
= 2415 17
imp 2416 83
all 2417
imp 2418 83
= 2415 5
imp 2420 83
all 2421
imp 2422 83
imp 102 2423
imp 2419 2424
all 2425
s 274
spec 119 2427 605
spec 2426 277 2428
spec 2411 274 2429
+ 1409 268
+ 2431 1
= 2432 2200
imp 2433 83
all 2434
imp 2435 83
= 2377 2431
imp 2437 83
all 2438
imp 2439 83
+ 1862 370
= 2394 2441
imp 2442 83
all 2443
imp 2444 83
+ 2441 1
= 2446 5
imp 2447 83
all 2448
imp 2449 83
imp 2450 2409
imp 2445 2451
+ 273 265
spec 2426 2453 2428
spec 2452 277 2454
+ 1409 265
+ 2456 1
= 2457 2431
imp 2458 83
all 2459
imp 2460 83
= 2377 2456
imp 2462 83
all 2463
imp 2464 83
+ 1862 268
= 2394 2466
imp 2467 83
all 2468
imp 2469 83
+ 2466 1
= 2471 5
imp 2472 83
all 2473
imp 2474 83
imp 2475 2409
imp 2470 2476
+ 273 204
spec 2426 2478 2428
spec 2477 2453 2479
= 2427 2478
= 2376 1
imp 2482 2409
spec 104 2427 605
spec 2483 2478 2484
= 1 2456
addS 273 106
law 2487
refl 2478
law 2489
subst 2486 2478 2427 2488 2490
mp 2481 2485 2491
mp 2465 2480 2492
+ 1409 1
= 2494 1409
imp 2495 83
all 2496
imp 2497 83
+ 1862 1
= 2499 1862
imp 2500 83
all 2501
imp 2502 83
+ 1862 5
= 2471 2504
imp 2505 83
all 2506
imp 2507 83
imp 808 2508
imp 2503 2509
+ 2412 1
= 2511 2412
imp 2512 83
all 2513
imp 2514 83
+ 2412 17
+ 2516 1
+ 2412 5
= 2517 2518
imp 2519 83
all 2520
imp 2521 83
imp 102 2522
imp 2515 2523
all 2524
* 1464 267
+ 2526 1
= 2527 106
imp 2528 83
all 2529
imp 2530 83
+ 2526 17
+ 2532 1
= 2533 129
imp 2534 83
all 2535
imp 2536 83
imp 102 2537
imp 2531 2538
all 2539
all 2540
spec 138 273 605
spec 2541 273 2542
spec 2525 204 2543
spec 2510 265 2544
spec 86 273 605
mp 2498 2545 2546
mp 272 2547 605
mp 2461 2493 2548
mp 2440 2455 2549
+ 452 1
= 2551 2200
imp 2552 83
all 2553
imp 2554 83
= 2432 452
imp 2556 83
all 2557
imp 2558 83
= 2446 2395
imp 2560 83
all 2561
imp 2562 83
+ 2395 1
= 2564 5
imp 2565 83
all 2566
imp 2567 83
imp 2568 2450
imp 2563 2569
+ 2412 618
+ 2571 1
= 2572 17
imp 2573 83
all 2574
imp 2575 83
= 2572 5
imp 2577 83
all 2578
imp 2579 83
imp 102 2580
imp 2576 2581
all 2582
spec 119 2453 605
spec 2583 276 2584
spec 2570 277 2585
* 268 153
+ 2587 1
= 2588 452
imp 2589 83
all 2590
imp 2591 83
= 2432 2587
imp 2593 83
all 2594
imp 2595 83
* 370 204
= 2446 2597
imp 2598 83
all 2599
imp 2600 83
+ 2597 1
= 2602 5
imp 2603 83
all 2604
imp 2605 83
imp 2606 2450
imp 2601 2607
* 265 6
spec 2583 2609 2584
spec 2608 276 2610
= 2453 2609
= 2431 1
imp 2613 2450
spec 104 2453 605
spec 2614 2609 2615
= 1 2587
mulS 265 5
law 2618
refl 2609
law 2620
subst 2617 2609 2453 2619 2621
mp 2612 2616 2622
mp 2596 2611 2623
= 2602 678
imp 2625 83
all 2626
imp 2627 83
imp 856 2628
imp 1861 2629
= 2289 618
imp 2631 83
all 2632
imp 2633 83
* 618 17
+ 2635 1
= 2636 1375
imp 2637 83
all 2638
imp 2639 83
imp 102 2640
imp 2634 2641
all 2642
+ 1464 1
= 2644 106
imp 2645 83
all 2646
imp 2647 83
* 1464 17
+ 2649 1
= 2650 142
imp 2651 83
all 2652
imp 2653 83
imp 102 2654
imp 2648 2655
all 2656
all 2657
spec 151 265 605
spec 2658 265 2659
spec 2643 6 2660
spec 2630 1 2661
mp 1856 2662 1895
mp 189 2663 605
mp 2592 2624 2664
mp 2559 2586 2665
= 277 277
spec 2553 17 605
mp 2667 2668 2315
intro 2669
mp 2555 2666 2670
mp 2436 2550 2671
mp 2391 2430 2672
= 277 274
= 2200 1
imp 2675 2405
spec 104 277 605
spec 2676 274 2677
= 1 2177
refl 274
law 2680
subst 2679 274 267 605 2681
subst 2675 267 274 2682 605
mp 2674 2678 2683
mp 2387 2673 2684
mp 2381 2382 2685
intro 2686
imp 181 83
spec 263 1 605
spec 262 5 2689
mp 2688 2690 605
mp 189 2687 2691
intro 2692
dne 2693
intro 2694
intro 2695
intro 2696
gen 2697
gen 2698
gen 2699
gen 2700
gen 2701
gen 2702
mp 287 2375 2703
intro 2704
imp 1102 83
spec 192 1 605
spec 191 5 2707
imp 115 83
imp 2709 2187
spec 183 5 605
spec 2710 1 2711
mp 177 2712 605
mp 181 2708 2713
imp 2002 115
spec 104 5 605
spec 2715 1 2716
subst 1102 1 5 605 1122
mp 98 2717 2718
mp 102 605 2719
intro 2720
mp 2706 2714 2721
intro 2722
gen 2723
gen 2724
mp 264 2705 2725
intro 2726
imp 237 83
all 2728
= 1959 17
imp 2730 83
all 2731
imp 2732 83
imp 2733 83
imp 336 2734
imp 2735 83
imp 2736 83
all 2737
imp 2738 83
* 170 5
spec 221 2740 605
spec 2739 17 2741
imp 344 83
all 2743
imp 2744 83
spec 2743 1 605
imp 1966 344
* 153 267
s 2748
= 7 2749
imp 2750 83
all 2751
imp 2752 83
* 2749 1
+ 2754 5
= 2755 369
imp 2756 83
all 2757
imp 2758 83
imp 2759 83
imp 2753 2760
imp 2761 83
* 1 2749
+ 2763 5
= 369 2764
imp 2765 83
all 2766
imp 2767 83
imp 2768 83
imp 2753 2769
imp 2770 83
imp 2762 2771
all 2772
= 230 375
imp 2774 83
all 2775
imp 2776 83
imp 2777 83
imp 228 2778
imp 2779 83
= 375 239
imp 2781 83
all 2782
imp 2783 83
imp 2784 83
imp 228 2785
imp 2786 83
imp 2780 2787
all 2788
all 2789
spec 250 106 605
spec 2790 17 2791
spec 2773 5 2792
spec 2747 1 2793
mp 237 2794 605
mp 246 2746 2795
intro 2796
mp 2745 605 2797
intro 2798
gen 2799
mp 2729 2742 2800
intro 2801
dne 2802
gen 2803
gen 2804
gen 2805
mp 257 2727 2806
intro 2807
mp 236 605 2115
intro 2809
dne 2810
mp 228 605 2811
mp 234 605 605
intro 2813
intro 2814
mp 236 605 2815
intro 2816
dne 2817
spec 327 1 605
= 267 1
= 1 2128
subst 2821 230 121 605 2139
subst 2820 230 239 2140 2822
mp 240 2819 2823
intro 2824
mp 329 605 2825
intro 2826
gen 2827
mp 233 2818 2828
intro 2829
dne 2830
mp 243 2812 2831
intro 2832
intro 2833
gen 2834
gen 2835
gen 2836
gen 2837
mp 251 2808 2838
intro 2839
= 210 153
imp 2841 83
all 2842
imp 2843 83
imp 2844 83
imp 208 2845
imp 2846 83
imp 2847 83
all 2848
imp 2849 83
imp 220 2850
all 2851
= 7 153
imp 2853 83
all 2854
imp 2855 83
* 153 1
+ 2857 5
= 2858 0
imp 2859 83
all 2860
imp 2861 83
imp 2862 83
imp 2856 2863
imp 2864 83
imp 2865 83
all 2866
imp 2867 83
ind 220
+ 58 0
= 2870 0
imp 2871 83
all 2872
imp 2873 83
imp 2874 83
imp 202 2875
imp 2876 83
spec 2866 0 605
spec 202 1 605
mp 202 605 2879
* 170 0
+ 2881 0
= 2882 0
spec 2872 0 605
* 6 0
+ 2885 0
= 2886 1
mul0 170
law 2888
add0 2881
law 2890
subst 2887 2881 0 2889 2891
mp 2883 2884 2892
intro 2893
mp 2874 2880 2894
intro 2895
mp 2877 2878 2896
intro 2897
mp 2868 2869 2898
= 7 265
imp 2900 83
all 2901
imp 2902 83
+ 276 5
= 2904 204
imp 2905 83
all 2906
imp 2907 83
imp 2908 83
imp 2903 2909
imp 2910 83
imp 2911 83
all 2912
imp 2913 83
mp 214 605 605
intro 2915
intro 2916
mp 216 605 2917
intro 2918
dne 2919
= 7 268
imp 2921 83
all 2922
imp 2923 83
+ 2180 5
= 2925 265
imp 2926 83
all 2927
imp 2928 83
imp 2929 83
imp 2924 2930
imp 2931 83
imp 2932 83
all 2933
imp 2934 83
= 6 204
imp 2936 83
+ 379 1
= 2938 265
imp 2939 83
all 2940
imp 2941 83
+ 276 153
= 2943 204
imp 2944 83
all 2945
imp 2946 83
imp 2947 83
imp 2942 2948
imp 2949 83
spec 2933 6 605
= 154 265
imp 2952 83
all 2953
imp 2954 83
= 153 1
imp 2956 83
+ 1620 1
= 2958 5
imp 2959 83
all 2960
imp 2961 83
imp 2957 2962
imp 856 2963
spec 192 6 605
spec 2964 204 2965
mp 2955 2966 605
mp 2937 2967 605
mp 2942 605 2968
+ 209 6
= 2970 153
spec 2945 1 605
+ 273 153
= 2973 1
s 210
s 2162
= 2976 170
refl 2975
law 2978
subst 2977 210 17 605 2979
addS 209 5
law 2981
subst 2974 2975 153 2980 2982
mp 2971 2972 2983
intro 2984
mp 2947 2969 2985
intro 2986
mp 2950 2951 2987
intro 2988
mp 2935 605 2989
intro 2990
= 198 265
imp 2992 83
all 2993
imp 2994 83
+ 276 0
= 2996 204
imp 2997 83
all 2998
imp 2999 83
imp 3000 83
imp 2995 3001
imp 3002 83
spec 2933 0 605
spec 202 106 605
mp 2995 605 3005
* 204 170
+ 3007 0
= 3008 153
spec 2998 170 605
+ 2609 0
= 3011 1
+ 209 204
= 2453 1
+ 64 1
+ 64 153
= 3015 3016
= 1 265
= 1 153
refl 6
law 3020
subst 3019 6 204 605 3021
refl 204
law 3023
subst 3018 204 6 3022 3024
+ 58 6
refl 3026
law 3027
subst 3017 6 204 3025 3028
subst 3014 2970 153 2983 3029
mulS 204 1
law 3031
add0 3007
law 3033
subst 3012 3007 3013 3032 3034
subst 3012 3013 153 3030 3035
mp 3009 3010 3036
intro 3037
mp 3000 3006 3038
intro 3039
mp 3003 3004 3040
intro 3041
mp 2935 605 3042
intro 3043
mp 2937 2991 3044
intro 3045
dne 3046
mp 2935 605 3047
intro 3048
gen 3049
mp 213 2920 3050
intro 3051
dne 3052
intro 3053
mp 216 605 2343
intro 3055
dne 3056
mp 208 3054 3057
mp 2914 605 3058
intro 3059
gen 3060
mp 219 605 3061
intro 3062
dne 3063
intro 3064
gen 3065
mp 2852 2899 3066
gen 3067
mp 222 2840 3068
intro 3069
imp 91 202
spec 160 0 605
spec 3071 1 3072
mp 91 3073 614
gen 3074
mp 203 3070 3075
intro 3076
= 154 17
imp 3078 83
all 3079
imp 3080 83
spec 166 5 605
spec 1700 1 1701
spec 858 5 3083
imp 2002 83
imp 3085 856
imp 115 3086
spec 192 5 605
spec 3087 1 3088
mp 102 3089 605
mp 185 3090 605
mp 189 3084 3091
mp 181 3092 605
mp 3081 3082 3093
intro 3094
dne 3095
intro 3096
intro 3097
gen 3098
gen 3099
mp 197 3077 3100
intro 3101
spec 175 1 605
mp 169 3103 605
= 266 106
imp 3105 83
all 3106
imp 3107 83
spec 3106 1 605
+ 265 5
= 3110 1
= 1 106
= 1 127
refl 129
law 3114
subst 3113 129 17 605 3115
refl 17
law 3117
subst 3112 17 129 3116 3118
= 3110 122
subst 781 5 170 605 783
+ 51 2165
+ 106 170
+ 121 6
= 1 3124
= 3124 1
+ 106 198
+ 51 5
+ 121 3128
= 3129 1
+ 51 107
+ 121 5
+ 51 3132
= 3133 198
= 122 2164
spec 15 106 605
spec 3135 1 3136
refl 3131
law 3138
subst 3134 107 2165 3137 3139
+ 121 198
+ 51 122
= 3141 3142
+ 267 8
+ 267 1
+ 5 3145
= 3144 3146
all 3147
spec 34 106 605
spec 3148 51 3149
spec 3143 1 3150
subst 3130 3131 3122 3140 3151
= 3124 122
refl 3123
law 3154
subst 3153 170 198 946 3155
subst 3126 3127 3122 3152 3156
subst 3125 3123 3122 3157 3155
+ 51 106
+ 3159 1
+ 51 121
+ 3161 5
= 3162 1
+ 3161 1
= 3164 3142
+ 3128 1
+ 51 8
= 3166 3167
all 3168
spec 23 51 605
spec 3169 106 3170
spec 3165 1 3171
subst 3163 3131 3122 3140 3172
= 3110 13
= 265 1
+ 106 51
spec 3135 51 3136
+ 121 51
= 1 3178
= 3178 1
+ 106 0
s 3181
+ 121 0
s 3183
= 3184 170
add0 106
law 3186
refl 3182
law 3188
subst 3185 3181 106 3187 3189
addS 106 0
law 3191
subst 3180 3182 204 3190 3192
refl 3176
law 3194
subst 3179 3176 204 3193 3195
subst 3175 3176 3159 3177 3196
refl 399
law 3198
subst 3174 204 3159 3197 3199
subst 3111 3160 3122 3173 3200
subst 3111 3122 3123 3158 3201
subst 3120 170 5 3121 3202
subst 3111 129 17 3119 3203
mp 773 3109 3204
intro 3205
mp 3108 605 3206
intro 3207
gen 3208
mp 173 3104 3209
intro 3210
dne 3211
mp 776 605 3212
intro 3213
= 106 107
subst 1102 1 0 605 1122
= 1 3181
+ 17 0
add0 17
law 3219
refl 3218
law 3221
subst 3217 3218 17 3220 3222
subst 3215 0 1 3216 3223
subst 1251 25 5 605 3224
mp 37 605 3225
intro 3226
dne 3227
mp 776 605 3228
intro 3229
mp 169 3214 3230
intro 3231
dne 3232
mp 776 605 3233
intro 3234
gen 3235
mp 101 605 3236
intro 3237
dne 3238
intro 3239
intro 3240
gen 3241
gen 3242
mp 193 3102 3243
intro 3244
imp 189 83
= 8 153
imp 3247 83
all 3248
imp 3249 83
imp 3246 3250
all 3251
imp 183 3252
all 3253
imp 91 83
= 8 0
imp 3256 83
all 3257
imp 3258 83
imp 3255 3259
all 3260
ind 183
mp 91 605 614
intro 3263
dne 3264
intro 3265
gen 3266
mp 3261 3262 3267
= 25 204
imp 3269 83
all 3270
imp 3271 83
= 8 265
imp 3273 83
all 3274
imp 3275 83
spec 160 1 605
spec 159 17 3277
imp 818 83
= 8 121
imp 3280 83
all 3281
imp 3282 83
imp 3279 3283
spec 3284 1 605
mp 115 825 605
subst 780 170 5 3121 3286
mp 776 605 3287
intro 3288
mp 2709 3285 3289
mp 2187 3278 3290
subst 3276 170 5 3121 3291
mp 3272 605 3292
intro 3293
gen 3294
mp 173 3104 3295
intro 3296
dne 3297
mp 3250 605 3298
intro 3299
= 8 204
imp 3301 83
all 3302
imp 3303 83
spec 91 6 605
subst 3304 0 1 3216 3305
mp 3250 605 3306
intro 3307
mp 169 3300 3308
intro 3309
dne 3310
intro 3311
gen 3312
intro 3313
gen 3314
mp 3254 3268 3315
mp 184 3245 3316
intro 3317
= 170 0
imp 3319 83
= 6 170
imp 3321 83
all 3322
imp 3323 83
imp 3320 3324
imp 175 3325
all 3326
= 0 0
imp 3328 83
= 0 170
imp 3330 83
all 3331
imp 3332 83
imp 3329 3333
ind 175
refl 0
law 3336
mp 3328 605 3337
intro 3338
dne 3339
intro 3340
mp 3334 3335 3341
= 170 170
spec 3322 1 605
mp 3343 3344 948
intro 3345
intro 3346
intro 3347
gen 3348
mp 3327 3342 3349
mp 176 3318 3350
intro 3351
nz 1
law 3353
+ 5 170
= 3355 932
+ 1 6
= 3357 930
= 6 0
imp 3358 3359
+ 1 153
= 3361 13
= 153 5
imp 3362 3363
all 3364
spec 46 170 605
spec 3365 0 3366
spec 3360 5 3367
+ 17 6
= 3369 1
+ 153 5
= 3371 1
= 1 3218
add0 5
law 3374
refl 932
law 3376
subst 3373 932 5 3375 3377
subst 3372 5 932 3378 605
+ 51 13
= 1 3371
+ 51 17
+ 3382 5
= 3383 1
+ 51 18
= 3385 198
= 25 42
spec 15 5 605
spec 3387 1 3388
refl 3167
law 3390
subst 3386 8 13 3389 3391
+ 3382 1
+ 51 25
= 3393 3394
spec 3169 5 3170
spec 3395 1 3396
subst 3384 3167 3380 3392 3397
= 3371 13
spec 3387 51 3388
= 1 955
= 955 1
s 3218
= 3403 170
refl 933
law 3405
subst 3404 932 5 3375 3406
addS 5 0
law 3408
subst 3402 933 6 3407 3409
refl 923
law 3411
subst 3401 923 6 3410 3412
subst 2956 923 3128 3400 3413
refl 7
law 3415
subst 3399 6 3128 3414 3416
subst 3372 3166 3380 3398 3417
subst 3381 7 3380 3418 3416
+ 5 198
+ 17 3128
= 3421 1
+ 17 198
= 3423 3394
+ 106 8
+ 5 107
= 3425 3426
all 3427
spec 34 5 605
spec 3428 51 3429
spec 3424 1 3430
subst 3422 3167 3380 3392 3431
= 3369 25
refl 3355
law 3434
subst 3433 170 198 946 3435
subst 3370 3420 3380 3432 3436
subst 3370 3380 7 3419 3437
subst 3370 7 932 3379 3438
mp 3356 3368 3439
mp 3319 3354 3440
mp 83 605 3441
intro 3442
gen 3443
mp 164 605 3444
intro 3445
dne 3446
intro 3447
gen 3448
mp 167 3352 3449
intro 3450
= 399 153
imp 3452 83
all 3453
imp 3454 83
spec 3453 1 605
+ 204 5
= 3457 170
= 1 129
refl 25
law 3460
subst 3459 25 5 605 3461
subst 781 5 25 3462 783
= 3457 1
+ 51 42
s 25
s 129
= 1 3467
= 3467 1
+ 42 51
+ 5 106
+ 3471 51
= 3472 1
+ 1 3382
= 3420 3167
spec 34 1 605
spec 33 51 3476
spec 3475 17 3477
+ 1 955
+ 5 3176
= 3480 8
= 107 2165
spec 15 17 605
spec 3482 51 3483
refl 3479
law 3485
subst 3481 955 3382 3484 3486
+ 3471 1
= 3488 3426
spec 23 1 605
spec 22 17 3490
spec 3489 51 3491
subst 3473 3479 3474 3487 3492
subst 3473 3474 3465 3478 3493
s 42
= 1 3472
+ 42 0
s 3497
+ 3471 0
s 3499
= 3500 170
add0 42
law 3502
refl 3498
law 3504
subst 3501 3497 42 3503 3505
addS 42 0
law 3507
subst 3473 3498 3495 3506 3508
refl 3470
law 3510
subst 3496 3470 3495 3509 3511
= 3467 170
spec 3482 1 3483
refl 3466
law 3515
subst 3513 25 42 3514 3516
subst 3469 3495 3470 3512 3517
subst 3469 3470 3465 3494 3518
subst 3468 3466 3465 3519 3516
+ 3159 5
= 3521 1
+ 51 129
= 3523 198
refl 3394
law 3525
subst 3524 25 42 3514 3526
= 3160 3131
spec 3169 17 3170
spec 3528 1 3529
subst 3522 3394 3465 3527 3530
= 3457 13
= 204 1
= 1 3176
= 3176 1
= 3182 170
refl 3403
law 3537
subst 3536 3218 17 3220 3538
addS 17 0
law 3540
subst 3535 3403 153 3539 3541
refl 955
law 3543
subst 3534 955 153 3542 3544
subst 3533 955 3382 3484 3545
refl 154
law 3547
subst 3532 153 3382 3546 3548
subst 3464 3393 3465 3531 3549
subst 3464 3465 3466 3520 3550
subst 3458 25 5 3463 3551
mp 155 3456 3552
intro 3553
mp 3455 605 3554
intro 3555
gen 3556
mp 101 605 3557
intro 3558
dne 3559
intro 3560
gen 3561
gen 3562
mp 161 3451 3563
intro 3564
* 267 106
+ 3566 1
= 3567 140
imp 3568 83
all 3569
imp 3570 83
* 369 121
+ 3572 1
= 3573 3566
imp 3574 83
all 3575
imp 3576 83
* 5 106
* 121 1
+ 3578 3579
+ 3566 3580
= 3581 140
spec 3575 3580 605
* 17 121
+ 3584 64
+ 3572 3585
= 3586 479
+ 267 5
+ 369 17
= 1 3589
refl 3588
law 3591
subst 3590 3588 121 605 3592
subst 2130 121 3588 3593 2132
* 3589 5
+ 3584 3595
+ 3572 3596
* 3589 1
= 3597 3598
= 1 3132
refl 107
law 3601
subst 3600 107 17 605 3602
subst 3112 17 107 3603 3118
= 3597 1
* 106 267
+ 3578 3606
+ 759 3607
+ 64 3608
* 3588 107
* 3589 3132
= 1 3611
= 3611 1
+ 5 267
* 3614 2165
+ 17 369
+ 5 121
* 3616 3617
= 3618 1
+ 64 3578
+ 759 3606
+ 3620 3621
* 5 17
+ 3623 3584
* 121 369
+ 495 3625
+ 3624 3626
= 3627 1
+ 3578 3621
+ 64 3629
+ 3584 3626
+ 3623 3631
+ 3623 1
= 3632 3633
+ 495 1
+ 3584 3635
+ 3584 1
+ 495 3637
= 3636 3638
+ 3606 8
+ 3606 1
+ 5 3641
= 3640 3642
all 3643
spec 34 3578 605
spec 3644 759 3645
spec 3639 3606 3646
refl 3630
law 3648
subst 3634 3629 3608 3647 3649
+ 3624 1
+ 3623 3637
= 3651 3652
* 17 106
+ 3654 5
+ 3655 1
+ 3654 8
= 3656 3657
all 3658
spec 23 64 605
spec 3659 3578 3660
spec 3653 3621 3661
subst 3628 3630 3609 3650 3662
* 5 2165
* 267 2165
+ 3664 3665
* 17 3617
* 369 3617
+ 3667 3668
= 3669 1
+ 3620 3665
+ 3624 3668
= 3672 3651
= 3668 1
* 267 1
+ 3675 3566
* 369 5
+ 3677 3572
= 3678 1
+ 759 3566
+ 495 3572
= 3681 3635
* 369 1
= 3683 1492
spec 66 267 605
spec 3684 106 3685
refl 3680
law 3687
subst 3682 3566 3606 3686 3688
+ 1 3572
= 3678 3690
spec 3684 1 3685
refl 3676
law 3693
subst 3691 3675 759 3692 3694
subst 3679 3680 3621 3689 3695
* 369 8
+ 3677 3683
= 3697 3698
* 375 8
* 375 5
* 375 1
+ 3701 3702
= 3700 3703
all 3704
spec 74 267 605
spec 3705 1 3706
spec 3699 106 3707
subst 3674 3676 3621 3696 3708
refl 3671
law 3710
subst 3673 3665 3621 3709 3711
+ 1 3668
= 3669 3713
= 3667 1
+ 59 3578
+ 69 3584
+ 1 3584
= 3717 3718
* 1 17
= 70 3720
spec 66 5 605
spec 3721 1 3722
refl 3716
law 3724
subst 3719 59 64 3723 3725
* 106 8
* 106 1
+ 142 3728
= 3727 3729
all 3730
spec 74 5 605
spec 3731 1 3732
spec 72 106 3733
subst 3715 3716 3620 3726 3734
refl 3666
law 3736
subst 3714 3664 3620 3735 3737
subst 3670 3671 3622 3712 3738
* 3616 1
+ 70 3683
= 3740 3741
* 129 1
+ 3728 59
= 3743 3744
all 3745
spec 80 5 605
spec 3746 267 3747
spec 3742 2165 3748
subst 3619 3666 3622 3739 3749
subst 3619 3622 3609 3663 3750
* 3614 107
* 3616 3132
= 3753 3740
refl 3752
law 3755
subst 3754 107 2165 3137 3756
* 1 3132
= 3611 3758
+ 369 1
+ 1 369
= 3760 3761
spec 15 267 605
spec 3762 5 3763
refl 3610
law 3765
subst 3759 3588 3614 3764 3766
subst 3613 3752 3615 3757 3767
subst 3613 3615 3609 3751 3768
subst 3612 3610 3609 3769 3766
+ 759 3578
+ 64 3771
+ 3606 3772
+ 495 3584
+ 3623 3774
+ 3625 3775
= 3776 1
+ 3606 3771
+ 64 3778
+ 3625 3774
+ 3623 3780
= 3781 3633
= 3780 1
+ 3606 3578
+ 759 3784
+ 3625 3584
+ 495 3786
= 3787 3635
+ 3625 1
+ 1 3625
= 3789 3790
spec 15 3606 605
spec 3791 3578 3792
refl 3785
law 3794
subst 3788 3784 3607 3793 3795
+ 3625 3635
+ 495 3789
= 3797 3798
* 267 375
+ 3800 8
+ 3800 1
+ 5 3802
= 3801 3803
all 3804
spec 34 3606 605
spec 3805 759 3806
spec 3799 3578 3807
subst 3783 3785 3608 3796 3808
refl 3779
law 3810
subst 3782 3778 3608 3809 3811
+ 3625 3633
+ 3623 3789
= 3813 3814
spec 3805 64 3806
spec 3815 3771 3816
subst 3777 3779 3609 3812 3817
* 3588 1
+ 3578 3819
+ 3606 3820
+ 3625 3596
= 3822 3789
= 3596 1
+ 64 759
+ 3578 3825
+ 3623 495
+ 3584 3827
= 3828 1
+ 3578 759
+ 64 3830
+ 3584 495
+ 3623 3832
= 3833 3633
= 3637 3718
spec 15 3578 605
spec 3835 759 3836
refl 3831
law 3838
subst 3834 3830 3771 3837 3839
+ 3584 3633
= 3841 3652
spec 3644 64 3645
spec 3842 759 3843
subst 3829 3831 3772 3840 3844
= 3596 3637
= 3595 1
* 3614 1
* 3616 5
= 3849 1
+ 59 3675
+ 69 3677
= 3852 1
+ 64 3675
+ 3623 3677
= 3855 3633
refl 3854
law 3857
subst 3856 3675 759 3692 3858
+ 1 3677
= 3852 3860
refl 3851
law 3862
subst 3861 59 64 3723 3863
subst 3853 3854 3825 3859 3864
spec 3742 1 3748
subst 3850 3851 3825 3865 3866
= 3595 64
refl 3819
law 3869
subst 3868 3588 3614 3764 3870
subst 3847 3848 3825 3867 3871
refl 3820
law 3873
subst 3846 3819 3825 3872 3874
subst 3824 3826 3772 3845 3875
refl 3821
law 3877
subst 3823 3820 3772 3876 3878
+ 1 3596
= 3597 3880
+ 3566 3820
refl 3882
law 3883
subst 3881 3566 3606 3686 3884
subst 3605 3821 3773 3879 3885
subst 3605 3773 3609 3818 3886
subst 3605 3609 3610 3770 3887
subst 3599 107 17 3604 3888
subst 3587 3588 121 3594 3889
mp 3582 3583 3890
intro 3891
mp 3577 605 3892
intro 3893
gen 3894
mp 110 605 3895
intro 3896
dne 3897
mp 3571 605 3898
intro 3899
gen 3900
mp 125 605 3901
intro 3902
dne 3903
intro 3904
intro 3905
gen 3906
gen 3907
gen 3908
gen 3909
mp 152 3565 3910
intro 3911
+ 267 106
+ 3913 1
= 3914 127
imp 3915 83
all 3916
imp 3917 83
+ 369 121
+ 3919 1
= 3920 3913
imp 3921 83
all 3922
imp 3923 83
+ 3913 8
= 3925 127
spec 3922 8 605
+ 3919 18
= 3928 2165
+ 3589 1
= 3928 3930
= 3928 1
+ 106 267
+ 5 3933
+ 1 3934
+ 3588 107
+ 3589 3132
= 1 3937
= 3937 1
+ 3614 2165
+ 3616 3617
= 3941 1
+ 1 3933
+ 5 3943
spec 3428 1 3429
spec 32 3933 3945
+ 267 2165
+ 5 3947
+ 369 3617
+ 17 3949
= 3950 25
= 3949 1
+ 1 3913
+ 5 3919
= 3954 8
spec 3762 106 3763
refl 3953
law 3957
subst 3955 3913 3933 3956 3958
+ 369 8
+ 5 3760
= 3960 3961
+ 375 8
+ 5 1678
= 3963 3964
all 3965
spec 34 267 605
spec 3966 1 3967
spec 3962 106 3968
subst 3952 3953 3943 3959 3969
refl 3948
law 3971
subst 3951 3947 3943 3970 3972
+ 3616 1
+ 17 3760
= 3974 3975
+ 129 1
= 3977 3425
all 3978
spec 23 5 605
spec 3979 267 3980
spec 3976 2165 3981
subst 3942 3948 3944 3973 3982
subst 3942 3944 3935 3946 3983
+ 3614 107
+ 3616 3132
= 3986 3974
refl 3985
law 3988
subst 3987 107 2165 3137 3989
+ 1 3132
= 3937 3991
refl 3936
law 3993
subst 3992 3588 3614 3764 3994
subst 3939 3985 3940 3990 3995
subst 3939 3940 3935 3984 3996
subst 3938 3936 3935 3997 3994
+ 3933 13
+ 121 369
+ 5 17
+ 4000 4001
= 4002 1
+ 1 3614
+ 106 4004
+ 5 3616
+ 121 4006
= 4007 1
+ 106 3614
+ 1 4009
+ 121 3616
+ 5 4011
= 4012 8
+ 121 25
+ 17 122
= 4014 4015
spec 3148 5 3149
spec 4016 267 4017
refl 4010
law 4019
subst 4013 4009 3934 4018 4020
+ 121 8
+ 5 122
= 4022 4023
spec 3148 1 3149
spec 4024 3614 4025
subst 4008 4010 3935 4021 4026
+ 267 13
+ 106 4028
+ 369 4001
+ 121 4030
= 4031 122
= 4030 1
+ 1 3588
+ 5 3589
= 4035 8
refl 4034
law 4037
subst 4036 3588 3614 3764 4038
spec 3962 5 3968
subst 4033 4034 4004 4039 4040
refl 4029
law 4042
subst 4032 4028 4004 4041 4043
+ 4000 1
+ 121 3760
= 4045 4046
+ 3588 1
= 4048 3144
all 4049
spec 23 106 605
spec 4050 267 4051
spec 4047 13 4052
subst 4003 4029 4005 4044 4053
subst 4003 4005 3935 4027 4054
+ 3933 8
+ 4000 18
= 4057 4045
refl 4056
law 4059
subst 4058 8 13 3389 4060
+ 1 18
= 3928 4062
refl 3925
law 4064
subst 4063 3913 3933 3956 4065
subst 3932 4056 3999 4061 4066
subst 3932 3999 3935 4055 4067
subst 3932 3935 3936 3998 4068
subst 3931 107 17 3604 4069
subst 3929 3588 121 3594 4070
mp 3926 3927 4071
intro 4072
mp 3924 605 4073
intro 4074
gen 4075
mp 110 605 4076
intro 4077
dne 4078
mp 3918 605 4079
intro 4080
gen 4081
mp 125 605 4082
intro 4083
dne 4084
intro 4085
intro 4086
gen 4087
gen 4088
gen 4089
gen 4090
mp 139 3912 4091
intro 4092
= 122 17
imp 4094 83
all 4095
imp 4096 83
= 3145 106
imp 4098 83
all 4099
imp 4100 83
= 4022 17
spec 4099 8 605
+ 267 18
= 4104 1
= 4104 13
= 1 121
+ 267 17
= 1 4108
refl 3132
law 4110
subst 4109 3132 106 605 4111
refl 106
law 4113
subst 4107 106 3132 4112 4114
+ 1 3617
+ 3132 1
+ 4108 5
= 1 4118
= 4118 1
+ 3617 1
+ 17 267
+ 4122 5
= 4123 1
+ 5 2164
spec 32 121 3945
+ 17 3588
= 4127 25
= 3145 2169
spec 15 121 605
spec 4129 1 4130
refl 4023
law 4132
subst 4128 122 2164 4131 4133
+ 4122 1
+ 17 3145
= 4135 4136
spec 3979 121 3980
spec 4137 1 4138
subst 4124 4023 4125 4134 4139
subst 4124 4125 4116 4126 4140
= 4118 13
spec 4129 5 4130
refl 4117
law 4144
subst 4142 3132 3617 4143 4145
subst 4120 4121 4116 4141 4146
subst 4119 4117 4116 4147 4145
+ 121 13
+ 267 4001
= 4150 1
+ 5 4108
= 4152 8
refl 3991
law 4154
subst 4153 3132 3617 4143 4155
all 3962
spec 34 121 605
spec 4157 1 4158
spec 3147 5 4159
subst 4151 3991 4116 4156 4160
= 4104 3145
refl 4022
law 4163
subst 4162 8 13 3389 4164
subst 4105 4149 4116 4161 4165
subst 4105 4116 4117 4148 4166
subst 4106 3132 106 4115 4167
subst 4105 107 17 3604 4168
mp 4102 4103 4169
intro 4170
mp 4101 605 4171
intro 4172
gen 4173
mp 110 605 4174
intro 4175
dne 4176
mp 4097 605 4177
intro 4178
gen 4179
mp 110 605 4180
intro 4181
dne 4182
intro 4183
intro 4184
gen 4185
gen 4186
gen 4187
mp 120 4093 4188
intro 4189
= 932 1
spec 100 0 605
= 3218 1
subst 4193 5 1 605 3375
mp 4191 4192 4194
intro 4195
intro 4196
gen 4197
gen 4198
mp 105 4190 4199
intro 4200
= 922 170
spec 94 51 605
mp 4202 4203 950
intro 4204
gen 4205
mp 97 4201 4206
intro 4207
spec 89 1 605
spec 3 1 605
mp 3 4209 4210
intro 4211
gen 4212
mp 92 4208 4213
intro 4214
= 930 1
spec 84 0 605
mp 4216 4217 936
intro 4218
gen 4219
mp 87 4215 4220
intro 4221
* 967 5
= 4223 1
* 1 18
* 5 967
= 4226 1
+ 3720 64
+ 3578 3623
= 4229 1
+ 70 64
+ 142 3623
+ 142 1
= 4232 4233
spec 66 1 605
spec 65 5 4235
refl 4231
law 4237
subst 4234 64 59 4236 4238
+ 1 3623
= 4229 4240
spec 65 17 4235
refl 4228
law 4243
subst 4241 3720 70 4242 4244
subst 4230 4231 77 4239 4245
* 5 107
+ 3578 59
= 4247 4248
spec 73 17 891
spec 4249 5 4250
subst 4227 4228 77 4246 4251
* 967 1
* 1 967
= 4253 4254
spec 66 18 605
spec 4255 1 4256
subst 4224 4225 77 4252 4257
gen 4258
gen 4259
gen 4260
mp 81 4222 4261
intro 4262
* 17 3355
* 17 170
+ 69 4265
= 4264 4266
imp 72 4267
all 4268
* 5 930
* 5 0
+ 59 4271
= 4270 4272
ind 72
* 17 932
= 4275 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 4279 4280
* 17 0
= 1 4282
mul0 5
law 4284
refl 4271
law 4286
subst 4283 4271 0 4285 4287
refl 4278
law 4289
subst 4281 0 4271 4288 4290
= 1 4279
add0 59
law 4293
subst 4292 4278 59 4294 4290
subst 4277 4278 4272 4291 4295
= 4275 70
refl 4270
law 4298
subst 4297 930 1 936 4299
subst 4276 59 4272 4296 4300
mp 4273 4274 4301
* 106 3369
= 4303 1
* 17 9
s 18
* 106 4306
= 4307 1
+ 68 17
* 106 18
+ 4310 106
= 4311 1
+ 71 17
+ 1044 142
+ 4314 106
= 4315 1
+ 70 17
+ 69 4317
+ 142 106
+ 1044 4319
= 4320 1045
* 106 6
= 1 4322
mulS 17 1
law 4324
refl 4265
law 4326
subst 4323 4265 4317 4325 4327
refl 4318
law 4329
subst 4321 4317 4265 4328 4330
+ 4314 1
+ 1044 4233
= 4332 4333
* 121 106
+ 4335 5
+ 4336 1
+ 4335 8
= 4337 4338
all 4339
spec 23 69 605
spec 4340 70 4341
spec 4334 17 4342
subst 4316 4318 4266 4331 4343
= 4311 2165
refl 4309
law 4346
subst 4345 68 71 605 4347
subst 4312 4313 4266 4344 4348
mulS 17 8
law 4350
subst 4308 4309 4266 4349 4351
= 4303 3728
addS 5 1
law 4354
refl 4264
law 4356
subst 4353 3355 9 4355 4357
subst 4304 4305 4266 4352 4358
intro 4359
gen 4360
mp 4269 4302 4361
gen 4362
gen 4363
mp 75 4263 4364
intro 4365
* 5 170
= 4367 2740
imp 65 4368
all 4369
* 1 0
= 4371 48
ind 65
= 4271 1
* 0 5
= 1 4375
spec 49 1 605
refl 48
law 4378
subst 4376 48 0 4377 4379
mul0 1
law 4381
subst 4374 0 48 4380 4382
mp 4372 4373 4383
* 17 6
= 4385 1
+ 59 5
+ 69 17
= 4388 1
+ 64 5
* 6 17
= 1 4391
spec 62 1 605
spec 61 5 4393
refl 2740
law 4395
subst 4392 2740 4390 4394 4396
= 4388 42
refl 4387
law 4399
subst 4398 59 64 605 4400
subst 4389 4390 2740 4397 4401
mulS 5 1
law 4403
subst 4386 4387 2740 4402 4404
intro 4405
gen 4406
mp 4370 4384 4407
gen 4408
mp 67 4366 4409
intro 4410
* 6 170
+ 4367 170
= 4412 4413
imp 61 4414
all 4415
+ 4371 0
= 2881 4417
ind 61
= 2885 1
= 0 1
+ 4271 0
= 1 4422
add0 4371
law 4424
refl 4417
law 4426
subst 4423 4417 4371 4425 4427
= 1 4271
refl 4371
law 4430
subst 4429 4371 0 4382 4431
subst 4421 4371 4417 4428 4432
subst 4420 0 4417 4433 2889
mp 4418 4419 4434
* 153 6
= 4436 1
* 153 5
+ 4438 153
= 4439 1
+ 60 6
+ 69 5
+ 4442 153
= 4443 1
+ 60 5
s 4445
+ 4442 17
s 4447
= 4448 1
+ 4387 1
s 4450
+ 4388 5
s 4452
= 4453 1
+ 4387 170
+ 4388 6
= 4456 3357
= 1 4385
refl 4367
law 4459
subst 4458 4367 4387 4404 4460
refl 4455
law 4462
subst 4457 4387 4367 4461 4463
= 1 4456
addS 4387 1
law 4466
subst 4465 4455 4451 4467 4463
subst 4454 4455 4413 4464 4468
= 4448 170
+ 4442 1
+ 4280 5
= 4471 4472
+ 1044 5
+ 4474 1
+ 1045 5
= 4475 4476
all 4477
spec 29 59 605
spec 4478 1 4479
spec 4473 5 4480
refl 4446
law 4482
subst 4470 4445 4450 4481 4483
subst 4449 4451 4413 4469 4484
addS 60 5
law 4486
subst 4444 4446 4413 4485 4487
= 4439 3361
subst 4489 58 60 605 3028
subst 4440 4441 4413 4488 4490
mulS 6 1
law 4492
subst 4437 3026 4413 4491 4493
intro 4494
gen 4495
mp 4416 4435 4496
gen 4497
mp 63 4411 4498
intro 4499
* 51 170
= 4501 170
imp 56 4502
all 4503
* 51 0
= 4505 0
ind 56
mul0 51
law 4508
mp 4506 4507 4509
* 51 6
= 4511 1
+ 55 51
+ 354 51
= 4514 1
+ 55 0
s 4516
+ 354 0
s 4518
= 4519 1
s 55
= 355 170
refl 4521
law 4523
subst 4522 55 1 605 4524
= 4519 170
add0 55
law 4527
refl 4517
law 4529
subst 4526 4516 55 4528 4530
subst 4520 4521 170 4525 4531
addS 55 0
law 4533
subst 4515 4517 170 4532 4534
mulS 51 1
law 4536
subst 4512 4513 170 4535 4537
intro 4538
gen 4539
mp 4504 4510 4540
mp 57 4500 4541
intro 4542
= 872 1
+ 4371 1
+ 4271 5
= 4546 1
= 4546 13
refl 4545
law 4549
subst 4548 4371 0 4382 4550
subst 4547 2 1 4210 4551
mulS 1 0
law 4553
subst 4544 4545 1 4552 4554
gen 4555
mp 54 4543 4556
intro 4557
* 0 170
= 4559 0
imp 49 4560
all 4561
* 0 0
= 4563 0
ind 49
mul0 0
law 4566
mp 4564 4565 4567
* 0 6
= 4569 1
+ 48 0
+ 4375 0
= 4572 1
add0 48
law 4574
subst 4573 48 0 605 4575
mulS 0 1
law 4577
subst 4570 4571 0 4576 4578
intro 4579
gen 4580
mp 4562 4568 4581
mp 50 4558 4582
intro 4583
= 107 25
imp 4585 2161
= 122 8
= 121 5
imp 4587 4588
all 4589
spec 40 17 605
spec 4590 5 4591
spec 4586 1 4592
= 129 1
= 3471 1
spec 14 5 927
subst 4595 13 8 4596 605
subst 4594 42 8 4597 3514
mp 36 4593 4598
intro 4599
gen 4600
gen 4601
gen 4602
mp 47 4584 4603
intro 4604
+ 17 170
= 4606 3355
imp 4607 37
imp 38 4608
all 4609
= 932 930
imp 4611 98
ind 38
subst 4193 930 1 936 605
subst 2002 932 1 4614 3378
intro 4615
mp 4612 4613 4616
= 3466 9
inj 25 8
law 4619
+ 106 6
= 4621 1
subst 4622 3355 9 4355 605
= 1 4621
addS 17 1
law 4625
refl 4606
law 4627
subst 4624 4606 3466 4626 4628
subst 3469 4606 9 4623 4629
mp 4618 4620 4630
mp 36 605 4631
intro 4632
intro 4633
gen 4634
mp 4610 4617 4635
gen 4636
gen 4637
mp 41 4605 4638
intro 4639
+ 106 18
= 4641 1
+ 967 5
= 4643 1
+ 4001 1
+ 17 106
+ 4646 1
+ 17 107
= 4647 4648
spec 3979 17 3980
spec 4649 1 4650
= 4643 13
spec 3482 5 3483
refl 19
law 4654
subst 4652 18 4001 4653 4655
subst 4644 4645 31 4651 4656
= 1 4643
+ 106 25
= 968 4659
= 4117 4022
all 4661
spec 23 17 605
spec 4662 5 4663
spec 4660 1 4664
subst 4658 19 20 4665 4655
subst 4642 19 31 4657 4666
gen 4667
gen 4668
gen 4669
mp 35 4640 4670
intro 4671
+ 17 13
+ 129 17
= 1 4674
spec 4662 1 4663
spec 3978 5 4676
refl 26
law 4678
subst 4675 26 4673 4677 4679
= 4641 107
refl 20
law 4682
subst 4681 8 13 3389 4683
subst 4642 4673 26 4680 4684
subst 4644 20 26 4685 4665
gen 4686
gen 4687
gen 4688
mp 30 4672 4689
intro 4690
+ 18 170
+ 17 3355
= 4692 4693
imp 21 4694
all 4695
+ 8 0
+ 5 930
= 4697 4698
ind 21
+ 18 0
= 4701 1
= 18 25
= 1 932
refl 930
law 4705
subst 4704 930 1 936 4706
refl 8
law 4708
subst 4703 1 930 4707 4709
add0 8
law 4711
subst 4702 8 4698 4710 4712
mp 4699 4700 4713
+ 967 6
= 4715 1
s 19
s 4643
= 4718 1
s 20
s 4641
= 4721 1
+ 17 9
+ 106 4306
= 4724 107
= 1 3369
subst 4726 3355 9 4355 3435
refl 4723
law 4728
subst 4725 9 3355 4727 4729
= 1 4724
addS 17 8
law 4732
subst 4731 4723 4720 4733 4729
subst 4722 4723 4693 4730 4734
= 4718 170
refl 4717
law 4737
subst 4736 19 20 605 4738
subst 4719 4720 4693 4735 4739
addS 18 1
law 4741
subst 4716 4717 4693 4740 4742
intro 4743
gen 4744
mp 4696 4714 4745
gen 4746
gen 4747
mp 24 4691 4748
intro 4749
+ 170 5
= 3355 4751
imp 14 4752
all 4753
= 930 2
ind 14
+ 0 5
= 1 4757
refl 2
law 4759
subst 4758 2 1 4210 4760
subst 4191 1 2 4761 936
mp 4755 4756 4762
= 4306 1
s 13
+ 6 17
= 1 4766
spec 11 1 605
spec 10 5 4768
refl 4751
law 4770
subst 4767 4751 4765 4769 4771
= 4306 170
refl 9
law 4774
subst 4773 8 13 605 4775
subst 4764 4765 4751 4772 4776
subst 3370 9 4751 4777 4355
intro 4778
gen 4779
mp 4754 4763 4780
gen 4781
mp 16 4750 4782
intro 4783
+ 6 170
s 3355
= 4785 4786
imp 10 4787
all 4788
+ 170 0
= 4790 931
ind 10
+ 6 0
= 4793 1
subst 3321 1 930 4707 948
add0 170
law 4796
subst 4794 170 931 4795 4797
mp 4791 4792 4798
+ 153 6
= 4800 1
s 7
s 3371
= 4803 1
s 9
s 4306
= 4806 170
refl 4805
law 4808
subst 4807 9 3355 4727 4809
= 4803 170
refl 4802
law 4812
subst 4811 7 9 605 4813
subst 4804 4805 4786 4810 4814
addS 6 1
law 4816
subst 4801 4802 4786 4815 4817
intro 4818
gen 4819
mp 4789 4799 4820
gen 4821
mp 12 4784 4822
intro 4823
+ 0 170
= 4825 170
imp 3 4826
all 4827
+ 0 0
= 4829 0
ind 3
add0 0
law 4832
mp 4830 4831 4833
+ 0 6
= 4835 1
s 2
s 4757
= 4838 170
refl 4837
law 4840
subst 4839 2 1 605 4841
addS 0 1
law 4843
subst 4836 4837 170 4842 4844
intro 4845
gen 4846
mp 4828 4834 4847
mp 4 4824 4848"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) → (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (∃ n3 : Nat, ((n1 + n3) = n2))))))) :=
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
