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
v n4
s 5
= 4 6
bot
imp 7 8
all 9
imp 10 8
v n1
* 12 3
v n5
s 14
= 13 15
imp 16 8
all 17
imp 18 8
= 3 1
imp 20 8
= 3 6
imp 21 22
imp 19 23
all 24
imp 25 8
imp 11 26
imp 27 8
s 2
+ 29 3
= 30 6
imp 31 8
all 32
imp 33 8
* 1 12
s 35
= 4 36
imp 37 8
all 38
imp 39 8
v n2
* 3 36
+ 42 1
= 41 43
imp 44 8
all 45
imp 46 8
imp 47 8
imp 40 48
imp 49 8
s 41
+ 51 3
v n7
= 52 53
imp 54 8
all 55
imp 56 8
s 12
+ 58 3
v n3
* 51 60
s 61
= 59 62
imp 63 8
all 64
imp 65 8
* 3 62
+ 67 12
= 5 68
imp 69 8
all 70
imp 71 8
imp 72 8
imp 66 73
imp 74 8
v n8
s 76
* 12 77
s 78
+ 79 3
s 51
* 81 60
s 82
= 80 83
imp 84 8
all 85
imp 86 8
* 3 83
+ 88 78
= 5 89
imp 90 8
all 91
imp 92 8
imp 93 8
imp 87 94
imp 95 8
imp 75 96
imp 57 97
all 98
all 99
+ 6 3
* 15 12
s 102
= 101 103
imp 104 8
all 105
imp 106 8
* 3 103
+ 108 5
= 41 109
imp 110 8
all 111
imp 112 8
imp 113 8
imp 107 114
imp 115 8
imp 116 8
imp 100 117
imp 118 8
imp 119 8
imp 50 120
imp 121 8
imp 122 8
all 123
imp 124 8
imp 125 8
all 126
imp 127 8
s 53
= 52 129
imp 130 8
all 131
imp 132 8
imp 133 97
all 134
all 135
s 60
+ 137 3
s 15
* 139 12
s 140
= 138 141
imp 142 8
all 143
imp 144 8
* 3 141
+ 146 60
= 41 147
imp 148 8
all 149
imp 150 8
imp 151 8
imp 145 152
imp 153 8
imp 154 8
imp 136 155
imp 156 8
imp 157 8
imp 50 158
imp 159 8
imp 160 8
all 161
imp 162 8
imp 163 8
all 164
imp 165 8
+ 1 3
* 60 14
= 167 168
imp 169 8
all 170
imp 171 8
v n6
= 52 173
imp 174 8
all 175
imp 176 8
* 12 53
s 178
+ 179 3
= 180 83
imp 181 8
all 182
imp 183 8
+ 88 178
= 5 185
imp 186 8
all 187
imp 188 8
imp 189 8
imp 184 190
imp 191 8
imp 75 192
imp 177 193
all 194
all 195
* 6 12
s 197
= 138 198
imp 199 8
all 200
imp 201 8
* 3 198
+ 203 60
= 41 204
imp 205 8
all 206
imp 207 8
imp 208 8
imp 202 209
imp 210 8
imp 211 8
imp 196 212
imp 213 8
imp 214 8
imp 50 215
imp 216 8
imp 217 8
all 218
imp 219 8
imp 220 8
all 221
imp 222 8
* 14 12
+ 41 224
* 14 3
+ 1 226
= 225 227
imp 228 8
all 229
imp 230 8
imp 231 8
all 232
imp 233 8
imp 234 8
imp 223 235
imp 236 8
imp 237 8
all 238
imp 239 8
* 5 173
* 241 3
= 242 12
imp 243 8
all 244
imp 245 8
imp 240 246
imp 246 240
imp 248 8
imp 247 249
imp 250 8
all 251
imp 252 8
imp 172 253
imp 254 8
imp 255 8
all 256
imp 257 8
imp 166 258
imp 128 259
imp 34 260
imp 28 261
all 262
all 263
all 264
all 265
= 167 5
imp 267 8
all 268
imp 269 8
= 167 36
imp 271 8
all 272
imp 273 8
+ 42 0
= 41 275
imp 276 8
all 277
imp 278 8
imp 279 8
imp 274 280
imp 281 8
= 52 76
imp 283 8
all 284
imp 285 8
v n9
= 13 287
imp 288 8
all 289
imp 290 8
= 13 60
imp 292 8
all 293
imp 294 8
imp 295 20
imp 291 296
all 297
s 58
+ 299 3
= 300 83
imp 301 8
all 302
imp 303 8
+ 88 58
= 5 305
imp 306 8
all 307
imp 308 8
imp 309 8
imp 304 310
imp 311 8
imp 298 312
imp 298 8
= 59 83
imp 315 8
all 316
imp 317 8
+ 88 12
= 5 319
imp 320 8
all 321
imp 322 8
imp 323 8
imp 318 324
imp 325 8
imp 314 326
imp 327 8
imp 313 328
imp 329 8
imp 75 330
imp 286 331
all 332
all 333
s 173
* 335 12
s 336
= 101 337
imp 338 8
all 339
imp 340 8
* 3 337
+ 342 5
= 41 343
imp 344 8
all 345
imp 346 8
imp 347 8
imp 341 348
imp 349 8
imp 350 8
imp 334 351
imp 352 8
imp 353 8
imp 282 354
imp 355 8
imp 356 8
all 357
imp 358 8
imp 359 8
all 360
imp 361 8
= 167 41
imp 363 8
all 364
imp 365 8
* 12 287
s 367
+ 368 3
= 369 83
imp 370 8
all 371
imp 372 8
+ 88 367
= 5 374
imp 375 8
all 376
imp 377 8
imp 378 8
imp 373 379
imp 380 8
imp 75 381
imp 177 382
all 383
all 384
imp 385 212
imp 386 8
imp 387 8
imp 50 388
imp 389 8
imp 390 8
all 391
imp 392 8
imp 393 8
all 394
imp 395 8
* 53 12
+ 41 397
* 53 3
+ 1 399
= 398 400
imp 401 8
all 402
imp 403 8
imp 404 8
all 405
imp 406 8
imp 407 8
imp 396 408
imp 409 8
imp 410 8
all 411
imp 412 8
* 60 3
= 414 12
imp 415 8
all 416
imp 417 8
imp 413 418
imp 418 413
imp 420 8
imp 419 421
imp 422 8
all 423
imp 424 8
imp 366 425
imp 426 8
= 59 5
imp 428 8
all 429
imp 430 8
= 13 14
imp 432 8
all 433
imp 434 8
= 13 41
imp 436 8
all 437
imp 438 8
imp 439 20
imp 435 440
all 441
= 52 5
imp 443 8
all 444
imp 445 8
+ 5 399
= 398 447
imp 448 8
all 449
imp 450 8
imp 451 8
all 452
imp 453 8
imp 454 8
imp 396 455
imp 456 8
imp 457 8
imp 446 458
imp 459 8
imp 460 8
all 461
imp 462 8
imp 463 8
all 464
imp 465 8
imp 442 466
imp 431 467
imp 427 468
imp 362 469
imp 270 470
all 471
all 472
all 473
all 474
= 4 58
imp 476 8
all 477
imp 478 8
= 13 51
imp 480 8
all 481
imp 482 8
= 3 58
imp 21 484
imp 483 485
all 486
imp 487 8
imp 479 488
imp 489 8
= 52 14
imp 491 8
all 492
imp 493 8
= 13 173
imp 495 8
all 496
imp 497 8
imp 498 296
all 499
imp 500 312
imp 500 8
imp 502 326
imp 503 8
imp 501 504
imp 505 8
imp 75 506
imp 494 507
all 508
all 509
s 241
+ 511 3
* 137 12
s 513
= 512 514
imp 515 8
all 516
imp 517 8
* 3 514
+ 519 241
= 41 520
imp 521 8
all 522
imp 523 8
imp 524 8
imp 518 525
imp 526 8
imp 527 8
imp 510 528
imp 529 8
imp 530 8
imp 282 531
imp 532 8
imp 533 8
all 534
imp 535 8
imp 536 8
all 537
imp 538 8
imp 166 539
imp 128 540
all 541
all 542
all 543
imp 490 544
all 545
imp 286 382
all 547
all 548
= 138 337
imp 550 8
all 551
imp 552 8
+ 342 60
= 41 554
imp 555 8
all 556
imp 557 8
imp 558 8
imp 553 559
imp 560 8
imp 561 8
imp 549 562
imp 563 8
imp 564 8
imp 50 565
imp 566 8
imp 567 8
all 568
imp 569 8
imp 570 8
all 571
imp 572 8
imp 573 408
imp 574 8
imp 575 8
all 576
imp 577 8
+ 41 3
= 579 60
imp 580 8
all 581
imp 582 8
* 12 76
s 584
+ 585 3
= 586 83
imp 587 8
all 588
imp 589 8
+ 88 584
= 5 591
imp 592 8
all 593
imp 594 8
imp 595 8
imp 590 596
imp 597 8
imp 75 598
imp 177 599
all 600
all 601
imp 602 212
imp 603 8
imp 604 8
imp 50 605
imp 606 8
imp 607 8
all 608
imp 609 8
imp 610 8
all 611
imp 612 8
imp 498 440
all 614
imp 613 615
imp 583 616
imp 578 617
all 618
all 619
all 620
all 621
all 622
= 4 137
imp 624 8
all 625
imp 626 8
= 13 6
imp 628 8
all 629
imp 630 8
= 3 137
imp 21 632
imp 631 633
all 634
imp 635 8
imp 627 636
imp 637 8
= 30 137
imp 639 8
all 640
imp 641 8
* 12 129
s 643
+ 644 3
= 645 83
imp 646 8
all 647
imp 648 8
+ 88 643
= 5 650
imp 651 8
all 652
imp 653 8
imp 654 8
imp 649 655
imp 656 8
imp 75 657
imp 177 658
all 659
all 660
imp 661 212
imp 662 8
imp 663 8
imp 50 664
imp 665 8
imp 666 8
all 667
imp 668 8
imp 669 8
all 670
imp 671 8
= 52 60
imp 673 8
all 674
imp 675 8
= 59 60
imp 677 8
all 678
imp 679 8
* 60 41
* 5 12
+ 681 682
* 5 3
+ 1 684
= 683 685
imp 686 8
all 687
imp 688 8
imp 689 8
all 690
imp 691 8
imp 692 8
imp 680 693
imp 694 8
imp 695 8
imp 676 696
imp 697 8
= 59 14
imp 699 8
all 700
imp 701 8
* 173 12
+ 681 703
* 173 3
+ 1 705
= 704 706
imp 707 8
all 708
imp 709 8
imp 710 8
all 711
imp 712 8
imp 713 8
imp 702 714
imp 715 8
imp 716 8
imp 494 717
imp 718 8
v n10
* 12 720
s 721
+ 722 3
= 723 83
imp 724 8
all 725
imp 726 8
+ 88 721
= 5 728
imp 729 8
all 730
imp 731 8
imp 732 8
imp 727 733
imp 734 8
imp 75 735
imp 177 736
all 737
all 738
imp 739 212
imp 740 8
imp 741 8
imp 50 742
imp 743 8
imp 744 8
all 745
imp 746 8
imp 747 8
all 748
imp 749 8
* 76 12
+ 41 751
* 76 3
+ 14 753
= 752 754
imp 755 8
all 756
imp 757 8
imp 758 8
all 759
imp 760 8
imp 761 8
imp 750 762
imp 763 8
imp 764 8
imp 57 765
imp 766 8
imp 767 8
all 768
imp 769 8
imp 770 8
all 771
imp 772 8
imp 719 773
all 774
all 775
imp 776 8
imp 698 777
imp 778 8
imp 779 8
all 780
imp 781 8
imp 782 8
all 783
imp 784 8
imp 672 785
imp 642 786
imp 638 787
all 788
all 789
all 790
imp 623 791
imp 546 792
imp 475 793
imp 266 794"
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
s 51
+ 231 1
* 51 5
s 233
= 232 234
imp 235 89
all 236
imp 237 89
* 1 234
+ 239 51
= 17 240
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 184 0
imp 248 89
all 249
imp 250 89
* 183 127
s 252
= 7 253
imp 254 89
all 255
imp 256 89
* 1 253
+ 258 5
= 142 259
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
v n5
* 5 267
s 268
+ 269 1
s 183
* 271 127
s 272
= 270 273
imp 274 89
all 275
imp 276 89
* 1 273
+ 278 268
= 142 279
imp 280 89
all 281
imp 282 89
imp 283 89
imp 277 284
imp 285 89
imp 266 286
imp 251 287
all 288
all 289
imp 247 89
imp 290 291
imp 292 89
imp 293 89
imp 247 294
imp 295 89
imp 296 89
all 297
imp 298 89
imp 299 89
all 300
imp 301 89
all 302
+ 51 1
= 304 6
imp 305 89
all 306
imp 307 89
all 308
= 304 17
imp 310 89
all 311
imp 312 89
= 304 5
imp 314 89
all 315
imp 316 89
= 304 69
imp 318 89
all 319
imp 320 89
imp 317 321
imp 313 322
all 323
all 324
* 127 1
= 326 17
imp 327 89
all 328
imp 329 89
= 326 69
imp 331 89
all 332
imp 333 89
imp 330 334
all 335
all 336
all 337
imp 188 123
all 339
all 340
= 25 69
imp 342 89
all 343
imp 344 89
imp 317 345
all 346
all 347
= 8 127
imp 349 89
all 350
imp 351 89
= 59 17
imp 353 89
all 354
imp 355 89
imp 352 356
imp 317 357
all 358
imp 136 89
imp 359 360
imp 361 89
imp 362 89
imp 317 363
imp 364 89
imp 365 89
all 366
imp 367 89
all 368
all 369
s 127
= 7 371
imp 372 89
all 373
imp 374 89
* 371 1
+ 376 5
= 377 17
imp 378 89
all 379
imp 380 89
imp 381 89
imp 375 382
imp 383 89
imp 384 89
all 385
imp 386 89
all 387
all 388
* 253 1
+ 390 5
= 391 142
imp 392 89
all 393
imp 394 89
imp 395 89
imp 257 396
imp 397 89
imp 398 266
all 399
all 400
all 401
all 402
imp 266 89
all 404
imp 405 89
all 406
all 407
all 408
imp 317 212
all 410
* 5 5
* 5 412
s 413
= 58 414
imp 415 89
all 416
imp 417 89
imp 317 418
all 419
* 127 17
* 421 59
* 163 70
= 422 423
all 424
all 425
all 426
all 427
= 304 142
imp 429 89
all 430
imp 431 89
= 8 142
imp 433 89
all 434
imp 435 89
= 59 267
imp 437 89
all 438
imp 439 89
imp 436 440
imp 317 441
all 442
= 25 127
imp 444 89
all 445
imp 446 89
= 7 17
imp 448 89
all 449
imp 450 89
* 183 267
s 452
* 453 5
* 371 267
s 455
* 456 1
s 457
= 454 458
imp 459 89
all 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 451 465
imp 447 466
imp 443 467
imp 432 468
all 469
all 470
all 471
all 472
s 70
* 5 474
+ 475 1
* 17 476
s 477
s 69
* 479 474
= 478 480
all 481
all 482
all 483
= 59 127
imp 485 89
all 486
imp 487 89
imp 219 488
imp 317 489
all 490
= 7 127
imp 492 89
all 493
imp 494 89
* 6 142
s 496
* 497 1
* 371 142
s 499
* 500 17
s 501
= 498 502
imp 503 89
all 504
imp 505 89
imp 495 506
all 507
imp 508 89
all 509
imp 510 89
imp 491 511
imp 313 512
all 513
all 514
s 376
+ 421 5
* 516 517
+ 17 518
* 1 517
+ 520 17
* 521 371
+ 522 5
= 519 523
all 524
all 525
all 526
all 527
= 184 500
imp 529 89
all 530
imp 531 89
* 1 500
+ 533 17
= 267 534
imp 535 89
all 536
imp 537 89
imp 538 89
imp 532 539
imp 540 89
* 500 1
= 542 5
imp 543 89
all 544
imp 545 89
+ 267 5
= 547 534
imp 548 89
all 549
imp 550 89
imp 551 89
imp 532 552
imp 553 89
imp 546 554
imp 541 555
all 556
all 557
all 558
all 559
all 560
= 304 127
imp 562 89
all 563
imp 564 89
= 59 142
imp 566 89
all 567
imp 568 89
imp 352 569
imp 317 570
all 571
= 5 534
imp 573 89
all 574
imp 575 89
imp 576 89
imp 532 577
imp 578 89
= 184 267
imp 580 89
all 581
imp 582 89
v n6
* 183 584
s 585
= 7 586
imp 587 89
all 588
imp 589 89
v n7
* 1 586
+ 592 5
= 591 593
imp 594 89
all 595
imp 596 89
imp 597 89
imp 590 598
imp 599 89
= 127 593
imp 601 89
all 602
imp 603 89
imp 604 89
imp 590 605
imp 606 89
imp 600 607
imp 583 608
all 609
all 610
imp 611 89
imp 579 612
imp 613 89
imp 614 89
all 615
imp 616 89
imp 352 617
imp 572 618
imp 565 619
all 620
all 621
all 622
all 623
imp 266 436
all 625
all 626
all 627
all 628
imp 215 451
all 630
all 631
s 142
+ 633 1
s 267
= 634 635
imp 636 89
all 637
imp 638 89
* 633 5
+ 640 127
= 641 267
* 633 1
+ 643 17
= 644 267
imp 645 219
imp 642 646
imp 639 647
all 648
all 649
all 650
all 651
all 652
all 653
= 184 371
imp 655 89
all 656
imp 657 89
+ 376 17
= 659 142
imp 660 89
all 661
imp 662 89
imp 663 89
imp 658 664
imp 665 89
= 377 142
imp 667 89
all 668
imp 669 89
imp 670 89
imp 375 671
imp 672 89
imp 673 119
imp 666 674
all 675
all 676
all 677
all 678
imp 266 398
all 680
all 681
all 682
all 683
= 7 500
imp 685 89
all 686
imp 687 89
+ 533 5
= 267 689
imp 690 89
all 691
imp 692 89
imp 693 89
imp 688 694
imp 695 89
imp 696 119
imp 541 697
all 698
all 699
all 700
all 701
all 702
= 143 5
imp 704 89
all 705
imp 706 89
* 183 142
s 708
= 7 709
imp 710 89
all 711
imp 712 89
* 1 709
+ 714 5
= 127 715
imp 716 89
all 717
imp 718 89
imp 719 89
imp 713 720
imp 721 89
imp 600 722
imp 583 723
all 724
all 725
imp 726 89
all 727
imp 728 89
imp 707 729
imp 359 730
imp 317 731
all 732
all 733
all 734
all 735
+ 371 1
s 640
= 737 738
imp 739 89
all 740
imp 741 89
* 1 738
+ 743 127
= 17 744
imp 745 89
all 746
imp 747 89
imp 748 89
imp 742 749
imp 750 89
= 184 584
imp 752 89
all 753
imp 754 89
* 183 591
s 756
= 7 757
imp 758 89
all 759
imp 760 89
v n8
* 1 757
+ 763 5
= 762 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 761 769
imp 770 89
imp 771 266
imp 755 772
all 773
all 774
imp 775 89
imp 751 776
imp 777 89
imp 778 89
all 779
imp 780 89
imp 781 89
all 782
imp 783 89
all 784
all 785
all 786
all 787
* 183 762
s 789
= 7 790
imp 791 89
all 792
imp 793 89
v n9
* 1 790
+ 796 5
= 795 797
imp 798 89
all 799
imp 800 89
imp 801 89
imp 794 802
imp 803 89
imp 804 600
imp 583 805
all 806
all 807
= 184 127
imp 809 89
all 810
imp 811 89
= 267 715
imp 813 89
all 814
imp 815 89
imp 816 89
imp 713 817
imp 818 89
imp 819 600
imp 812 820
imp 808 821
all 822
all 823
all 824
all 825
all 826
all 827
all 828
* 5 591
s 830
+ 831 1
= 832 273
imp 833 89
all 834
imp 835 89
+ 278 830
= 142 837
imp 838 89
all 839
imp 840 89
imp 841 89
imp 836 842
imp 843 89
imp 266 844
imp 755 845
all 846
all 847
imp 751 89
imp 848 849
imp 850 89
imp 851 89
imp 247 852
imp 853 89
imp 854 89
all 855
imp 856 89
imp 857 89
all 858
imp 859 89
s 584
= 184 861
imp 862 89
all 863
imp 864 89
imp 865 845
all 866
all 867
* 127 267
s 869
+ 870 1
s 633
* 872 5
s 873
= 871 874
imp 875 89
all 876
imp 877 89
* 1 874
+ 879 869
= 17 880
imp 881 89
all 882
imp 883 89
imp 884 89
imp 878 885
imp 886 89
imp 887 89
imp 868 888
imp 889 89
imp 890 89
imp 247 891
imp 892 89
imp 893 89
all 894
imp 895 89
imp 896 89
all 897
imp 898 89
imp 860 899
all 900
all 901
all 902
imp 860 89
all 904
imp 905 89
all 906
all 907
= 232 633
imp 909 89
all 910
imp 911 89
= 59 635
imp 913 89
all 914
imp 915 89
= 1 51
imp 917 89
= 1 633
imp 918 919
imp 916 920
all 921
imp 922 89
imp 912 923
imp 924 89
s 231
+ 926 1
= 927 633
imp 928 89
all 929
imp 930 89
= 184 591
imp 932 89
all 933
imp 934 89
s 762
* 5 936
s 937
+ 938 1
= 939 273
imp 940 89
all 941
imp 942 89
+ 278 937
= 142 944
imp 945 89
all 946
imp 947 89
imp 948 89
imp 943 949
imp 950 89
imp 266 951
imp 935 952
all 953
all 954
* 635 5
s 956
= 634 957
imp 958 89
all 959
imp 960 89
* 1 957
+ 962 142
= 17 963
imp 964 89
all 965
imp 966 89
imp 967 89
imp 961 968
imp 969 89
imp 970 89
imp 955 971
imp 972 89
imp 973 89
imp 247 974
imp 975 89
imp 976 89
all 977
imp 978 89
imp 979 89
all 980
imp 981 89
s 591
= 184 983
imp 984 89
all 985
imp 986 89
imp 987 952
all 988
all 989
s 635
* 991 5
s 992
= 737 993
imp 994 89
all 995
imp 996 89
* 1 993
+ 998 127
= 17 999
imp 1000 89
all 1001
imp 1002 89
imp 1003 89
imp 997 1004
imp 1005 89
imp 1006 89
imp 990 1007
imp 1008 89
imp 1009 89
imp 247 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
all 1016
imp 1017 89
= 304 869
imp 1019 89
all 1020
imp 1021 89
* 267 5
+ 17 1023
* 267 1
+ 51 1025
= 1024 1026
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
all 1031
imp 1032 89
imp 1033 89
imp 860 1034
imp 1035 89
imp 1036 89
all 1037
imp 1038 89
* 142 584
* 1040 1
= 1041 5
imp 1042 89
all 1043
imp 1044 89
imp 1039 1045
imp 1045 1039
imp 1047 89
imp 1046 1048
imp 1049 89
all 1050
imp 1051 89
imp 1022 1052
imp 1053 89
imp 1054 89
all 1055
imp 1056 89
imp 1018 1057
imp 982 1058
imp 931 1059
imp 925 1060
all 1061
all 1062
all 1063
all 1064
= 304 234
imp 1066 89
all 1067
imp 1068 89
+ 239 0
= 17 1070
imp 1071 89
all 1072
imp 1073 89
imp 1074 89
imp 1069 1075
imp 1076 89
= 184 762
imp 1078 89
all 1079
imp 1080 89
= 59 795
imp 1082 89
all 1083
imp 1084 89
imp 488 917
imp 1085 1086
all 1087
s 6
+ 1089 1
= 1090 273
imp 1091 89
all 1092
imp 1093 89
+ 278 6
= 142 1095
imp 1096 89
all 1097
imp 1098 89
imp 1099 89
imp 1094 1100
imp 1101 89
imp 1088 1102
imp 1088 89
= 7 273
imp 1105 89
all 1106
imp 1107 89
+ 278 5
= 142 1109
imp 1110 89
all 1111
imp 1112 89
imp 1113 89
imp 1108 1114
imp 1115 89
imp 1104 1116
imp 1117 89
imp 1103 1118
imp 1119 89
imp 266 1120
imp 1081 1121
all 1122
all 1123
* 861 5
s 1125
= 634 1126
imp 1127 89
all 1128
imp 1129 89
* 1 1126
+ 1131 142
= 17 1132
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
imp 1130 1137
imp 1138 89
imp 1139 89
imp 1124 1140
imp 1141 89
imp 1142 89
imp 1077 1143
imp 1144 89
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
* 5 795
s 1152
+ 1153 1
= 1154 273
imp 1155 89
all 1156
imp 1157 89
+ 278 1152
= 142 1159
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
imp 1158 1164
imp 1165 89
imp 266 1166
imp 755 1167
all 1168
all 1169
imp 1170 849
imp 1171 89
imp 1172 89
imp 247 1173
imp 1174 89
imp 1175 89
all 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
* 591 5
+ 17 1182
* 591 1
+ 51 1184
= 1183 1185
imp 1186 89
all 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
imp 1181 1193
imp 1194 89
imp 1195 89
all 1196
imp 1197 89
= 326 5
imp 1199 89
all 1200
imp 1201 89
imp 1198 1202
imp 1202 1198
imp 1204 89
imp 1203 1205
imp 1206 89
all 1207
imp 1208 89
imp 313 1209
imp 1210 89
= 7 142
imp 1212 89
all 1213
imp 1214 89
imp 356 917
imp 440 1216
all 1217
= 184 142
imp 1219 89
all 1220
imp 1221 89
+ 142 1184
= 1183 1223
imp 1224 89
all 1225
imp 1226 89
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
imp 1181 1231
imp 1232 89
imp 1233 89
imp 1222 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1218 1242
imp 1215 1243
imp 1211 1244
imp 1151 1245
imp 432 1246
all 1247
all 1248
all 1249
all 1250
= 232 6
imp 1252 89
all 1253
imp 1254 89
= 59 183
imp 1256 89
all 1257
imp 1258 89
= 1 6
imp 918 1260
imp 1259 1261
all 1262
imp 1263 89
imp 1255 1264
imp 1265 89
= 59 584
imp 1267 89
all 1268
imp 1269 89
imp 1270 1086
all 1271
imp 1272 1102
imp 1272 89
imp 1274 1116
imp 1275 89
imp 1273 1276
imp 1277 89
imp 266 1278
imp 583 1279
all 1280
all 1281
s 1040
+ 1283 1
* 371 5
s 1285
= 1284 1286
imp 1287 89
all 1288
imp 1289 89
* 1 1286
+ 1291 1040
= 17 1292
imp 1293 89
all 1294
imp 1295 89
imp 1296 89
imp 1290 1297
imp 1298 89
imp 1299 89
imp 1282 1300
imp 1301 89
imp 1302 89
imp 1077 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
imp 1308 89
all 1309
imp 1310 89
imp 1018 1311
imp 982 1312
all 1313
all 1314
all 1315
imp 1266 1316
all 1317
imp 1081 1167
all 1319
all 1320
= 737 1126
imp 1322 89
all 1323
imp 1324 89
+ 1131 127
= 17 1326
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
imp 1325 1331
imp 1332 89
imp 1333 89
imp 1321 1334
imp 1335 89
imp 1336 89
imp 247 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1345 1193
imp 1346 89
imp 1347 89
all 1348
imp 1349 89
* 5 762
s 1351
+ 1352 1
= 1353 273
imp 1354 89
all 1355
imp 1356 89
+ 278 1351
= 142 1358
imp 1359 89
all 1360
imp 1361 89
imp 1362 89
imp 1357 1363
imp 1364 89
imp 266 1365
imp 755 1366
all 1367
all 1368
imp 1369 849
imp 1370 89
imp 1371 89
imp 247 1372
imp 1373 89
imp 1374 89
all 1375
imp 1376 89
imp 1377 89
all 1378
imp 1379 89
imp 1270 1216
all 1381
imp 1380 1382
imp 447 1383
imp 1350 1384
all 1385
all 1386
all 1387
all 1388
all 1389
imp 1390 1061
imp 1318 1391
imp 1251 1392
imp 1065 1393
all 1394
all 1395
all 1396
all 1397
+ 69 1
= 1399 127
imp 1400 89
imp 495 1401
imp 1402 89
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
all 1407
imp 1408 89
imp 317 1409
all 1410
all 1411
= 17 0
= 1 127
imp 1413 1414
+ 326 5
= 1416 142
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
imp 495 1421
imp 1422 89
imp 565 1423
imp 1424 89
imp 1415 1425
imp 1426 89
imp 1403 1427
all 1428
all 1429
all 1430
all 1431
= 5 0
= 1 17
imp 1433 1434
+ 70 5
= 1436 127
imp 1437 89
all 1438
imp 1439 89
imp 1440 89
imp 451 1441
imp 1442 89
imp 313 1443
imp 1444 89
imp 1435 1445
imp 1446 89
imp 1447 89
all 1448
imp 1449 89
all 1450
all 1451
= 70 5
imp 1453 89
all 1454
imp 1455 89
imp 207 123
imp 1456 1457
all 1458
all 1459
= 48 5
imp 1461 89
all 1462
imp 1463 89
imp 1464 206
all 1465
imp 356 119
imp 1456 1467
all 1468
all 1469
= 70 142
imp 1471 89
all 1472
imp 1473 89
= 70 127
imp 1475 89
all 1476
imp 1477 89
imp 569 488
imp 440 1479
all 1480
imp 1481 89
imp 1478 1482
imp 1483 89
imp 1484 89
imp 1474 1485
imp 1486 89
imp 569 356
imp 440 1488
all 1489
imp 1490 89
imp 488 1491
imp 1492 89
imp 1493 89
imp 569 1494
imp 1495 89
imp 1496 119
imp 1487 1497
all 1498
all 1499
all 1500
all 1501
= 8 0
imp 1503 89
all 1504
imp 1505 89
imp 1506 206
all 1507
imp 356 356
imp 102 1509
all 1510
imp 1511 89
imp 92 1512
imp 1513 89
imp 1514 89
imp 102 1515
imp 1516 89
all 1517
= 326 18
imp 1519 89
all 1520
imp 1521 89
imp 1522 1202
imp 330 1523
all 1524
all 1525
all 1526
imp 1522 330
imp 1202 1528
all 1529
all 1530
all 1531
+ 17 163
+ 0 326
= 1533 1534
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
imp 1541 1456
all 1542
all 1543
+ 142 1023
+ 127 1025
= 1545 1546
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
+ 127 1023
+ 17 1025
= 1554 1555
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
= 1545 1555
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
imp 1562 1569
imp 1553 1570
all 1571
all 1572
all 1573
all 1574
* 142 5
+ 127 1576
* 142 1
+ 17 1578
= 1577 1579
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
+ 17 1576
+ 127 1578
= 1587 1588
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
imp 1586 1595
all 1596
all 1597
all 1598
= 1578 127
imp 1600 89
all 1601
imp 1602 89
imp 1586 1562
imp 1603 1604
all 1605
all 1606
all 1607
all 1608
imp 1456 1541
all 1610
all 1611
imp 440 356
imp 569 1613
all 1614
imp 1615 89
imp 569 1616
imp 1617 89
imp 1618 89
imp 488 1619
imp 1620 89
imp 488 1613
all 1622
imp 1623 89
imp 569 1624
imp 1625 89
imp 1626 89
imp 356 1627
imp 1628 89
imp 1621 1629
imp 1553 1630
all 1631
all 1632
all 1633
all 1634
imp 1413 1433
+ 421 1
= 1637 142
imp 1638 89
imp 1215 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
imp 565 1644
imp 1645 89
imp 1636 1646
imp 1647 89
imp 1403 1648
all 1649
all 1650
all 1651
all 1652
imp 1433 206
imp 313 1406
imp 1655 89
imp 1654 1656
imp 1657 89
imp 1658 89
all 1659
imp 1660 89
all 1661
all 1662
= 737 267
imp 1664 89
all 1665
imp 1666 89
* 142 127
+ 1668 17
= 1669 267
imp 1670 89
imp 1667 1671
imp 1672 89
= 7 267
imp 1674 89
all 1675
imp 1676 89
+ 1576 1
= 1678 267
imp 1679 89
imp 1677 1680
imp 1681 89
= 127 5
= 17 1
imp 1684 89
imp 1683 1685
imp 1686 89
imp 1682 1687
imp 1673 1688
all 1689
all 1690
all 1691
all 1692
all 1693
all 1694
imp 1427 1403
imp 1648 1696
imp 565 1697
all 1698
all 1699
all 1700
all 1701
imp 1427 1400
imp 1648 1703
all 1704
all 1705
all 1706
all 1707
+ 142 326
= 1533 1709
imp 1710 89
all 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1447 1716
all 1717
all 1718
all 1719
imp 488 356
imp 569 1721
all 1722
imp 1723 89
imp 356 1724
imp 1725 89
imp 1726 89
imp 488 1727
imp 1728 89
imp 488 1488
all 1730
imp 1731 89
imp 488 1732
imp 1733 89
imp 1734 89
imp 356 1735
imp 1736 89
imp 1729 1737
all 1738
all 1739
all 1740
* 762 267
+ 1742 142
= 1743 591
* 762 17
+ 1668 1745
* 762 1
+ 1576 1747
+ 1748 584
= 1746 1749
* 762 1024
* 591 127
+ 1751 1752
* 267 127
+ 1 1754
* 762 1755
+ 1756 1182
+ 1757 584
= 1753 1758
imp 1750 1759
imp 1744 1760
all 1761
all 1762
all 1763
all 1764
all 1765
all 1766
all 1767
all 1768
all 1769
= 128 142
imp 1771 89
all 1772
imp 1773 89
* 584 127
* 267 17
+ 1775 1776
* 584 5
+ 1778 1025
+ 1779 142
= 1777 1780
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
all 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1729 1793
imp 1774 1794
all 1795
all 1796
all 1797
all 1798
all 1794
all 1800
all 1801
+ 1776 1576
= 1803 1588
imp 1804 89
all 1805
imp 1806 89
imp 1807 89
all 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
imp 313 1813
imp 1729 1814
all 1815
all 1816
all 1817
* 17 142
+ 1819 1023
* 17 127
+ 1821 1025
= 1820 1822
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
all 1827
imp 1828 89
imp 1553 1829
all 1830
all 1831
all 1832
all 1833
+ 161 1023
+ 421 1025
= 1835 1836
imp 1837 89
all 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
imp 1553 1843
all 1844
all 1845
all 1846
all 1847
* 584 17
+ 1849 1023
= 1850 1546
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
imp 1215 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
imp 565 1863
imp 1456 1864
imp 1487 1865
all 1866
all 1867
all 1868
all 1869
imp 119 1456
all 1871
all 1872
imp 569 917
imp 488 1874
all 1875
imp 356 1874
all 1877
imp 1876 1878
imp 1586 1879
all 1880
all 1881
all 1882
imp 488 1216
all 1884
imp 356 1086
all 1886
imp 1885 1887
all 1888
all 1889
imp 1390 1385
imp 1318 1891
imp 1251 1892
imp 1065 1893
all 1894
all 1895
all 1896
all 1897
all 1898
* 5 584
s 1900
+ 1901 1
= 1902 273
imp 1903 89
all 1904
imp 1905 89
+ 278 1900
= 142 1907
imp 1908 89
all 1909
imp 1910 89
imp 1911 89
imp 1906 1912
imp 1913 89
imp 266 1914
imp 251 1915
all 1916
all 1917
= 737 234
imp 1919 89
all 1920
imp 1921 89
+ 239 127
= 17 1923
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
imp 1922 1928
imp 1929 89
imp 1930 89
imp 1918 1931
imp 1932 89
imp 1933 89
imp 247 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
all 1940
imp 1941 89
imp 1942 917
all 1943
all 1944
= 737 874
imp 1946 89
all 1947
imp 1948 89
+ 879 127
= 17 1950
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
imp 1949 1955
imp 1956 89
imp 1957 89
imp 868 1958
imp 1959 89
imp 1960 89
imp 247 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 935 1366
all 1970
all 1971
= 737 957
imp 1973 89
all 1974
imp 1975 89
+ 962 127
= 17 1977
imp 1978 89
all 1979
imp 1980 89
imp 1981 89
imp 1976 1982
imp 1983 89
imp 1984 89
imp 1972 1985
imp 1986 89
imp 1987 89
imp 247 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
* 1 127
= 5 1997
imp 1998 89
imp 1996 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 1969 2004
all 2005
all 2006
all 2007
imp 860 317
all 2009
all 2010
imp 317 2011
all 2012
= 184 51
imp 2014 89
all 2015
imp 2016 89
imp 2017 287
all 2018
all 2019
* 231 5
s 2021
= 737 2022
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
imp 2020 2036
imp 2037 89
imp 2038 89
imp 247 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
all 2047
imp 1390 1247
imp 1318 2049
imp 1251 2050
imp 1065 2051
all 2052
all 2053
all 2054
all 2055
imp 1390 1317
imp 1318 2057
imp 1251 2058
imp 1065 2059
all 2060
= 59 51
imp 2062 89
all 2063
imp 2064 89
imp 2065 917
all 2066
* 127 142
+ 2068 69
+ 51 70
= 2069 2070
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
imp 2077 1885
all 2078
all 2079
all 2080
= 59 591
imp 2082 89
all 2083
imp 2084 89
imp 2085 1086
all 2086
imp 2087 1102
imp 2087 89
imp 2089 1116
imp 2090 89
imp 2088 2091
imp 2092 89
imp 266 2093
imp 251 2094
all 2095
all 2096
imp 2097 1931
imp 2098 89
imp 2099 89
imp 1077 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
all 2106
imp 2107 89
imp 2108 206
all 2109
all 2110
= 59 762
imp 2112 89
all 2113
imp 2114 89
imp 2115 1086
all 2116
imp 2117 1102
imp 2117 89
imp 2119 1116
imp 2120 89
imp 2118 2121
imp 2122 89
imp 266 2123
imp 865 2124
all 2125
all 2126
imp 2127 1958
imp 2128 89
imp 2129 89
imp 1077 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
all 2136
imp 2137 89
imp 935 1121
all 2139
all 2140
imp 2141 1985
imp 2142 89
imp 2143 89
imp 1077 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
imp 440 1874
all 2153
imp 2154 209
imp 2154 89
imp 2156 119
imp 2157 89
imp 2155 2158
imp 2159 89
imp 2160 89
imp 2152 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
imp 2138 2166
all 2167
all 2168
all 2169
imp 2141 971
imp 2171 89
imp 2172 89
imp 1077 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
imp 2152 119
imp 2181 2182
all 2183
all 2184
all 2185
all 2186
imp 251 1279
all 2188
all 2189
imp 1077 89
imp 2190 2191
imp 2192 89
imp 2193 89
imp 1077 2194
imp 2195 89
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
all 2200
imp 2201 89
all 2202
imp 755 2124
all 2204
all 2205
imp 2206 849
imp 2207 89
imp 2208 89
imp 1077 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 569 1086
all 2218
imp 2219 89
imp 2220 2138
imp 2217 2221
all 2222
all 2223
all 2224
s 371
+ 2226 1
= 2227 874
imp 2228 89
all 2229
imp 2230 89
+ 879 371
= 17 2232
imp 2233 89
all 2234
imp 2235 89
imp 2236 89
imp 2231 2237
imp 2238 89
imp 2239 89
imp 2127 2240
imp 2241 89
imp 2242 89
imp 1077 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
all 2249
imp 2250 89
imp 2219 2251
imp 2217 2252
all 2253
all 2254
all 2255
imp 2217 89
all 2257
imp 2258 89
all 2259
all 2260
imp 987 1121
all 2262
all 2263
imp 2264 1007
imp 2265 89
imp 2266 89
imp 1077 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
imp 2154 1260
= 1 5
imp 2156 2277
imp 2278 89
imp 2276 2279
imp 2280 89
imp 2275 2281
imp 2181 2282
all 2283
all 2284
all 2285
all 2286
+ 762 584
= 184 2288
imp 2289 89
all 2290
imp 2291 89
v n10
= 59 2293
imp 2294 89
all 2295
imp 2296 89
imp 2297 1086
all 2298
imp 2299 1102
imp 2299 89
imp 2301 1116
imp 2302 89
imp 2300 2303
imp 2304 89
imp 266 2305
imp 2292 2306
all 2307
all 2308
+ 584 142
s 2310
* 2311 5
s 2312
= 737 2313
imp 2314 89
all 2315
imp 2316 89
* 1 2313
+ 2318 127
= 17 2319
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
imp 2317 2324
imp 2325 89
imp 2326 89
imp 2309 2327
imp 2328 89
imp 2329 89
imp 1077 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
+ 127 17
= 8 2339
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
imp 136 2344
imp 2345 89
imp 2338 2346
all 2347
all 2348
imp 2217 2349
all 2350
all 2351
all 2352
imp 2217 219
all 2354
all 2355
all 2356
imp 755 2094
all 2358
all 2359
imp 2360 849
imp 2361 89
imp 2362 89
imp 1077 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
imp 2371 219
all 2372
all 2373
+ 17 326
= 1533 2375
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
all 2380
imp 2381 89
all 2382
all 2383
+ 267 1778
* 584 1
+ 142 2386
= 2385 2387
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
+ 127 1778
+ 17 2386
= 2395 2396
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
+ 1754 1778
+ 161 2386
= 2404 2405
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 2403 2412
imp 2394 2413
all 2414
all 2415
all 2416
all 2417
all 2418
imp 935 1167
all 2420
all 2421
imp 2422 971
imp 2423 89
imp 2424 89
imp 247 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
+ 127 1182
+ 17 1184
= 2434 2435
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
imp 1996 2442
imp 2433 2443
all 2444
all 2445
all 2446
imp 1586 2447
all 2448
all 2449
all 2450
+ 421 1576
+ 51 1578
= 2452 2453
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
imp 495 2461
imp 2462 89
imp 2463 89
imp 812 2464
imp 2465 89
+ 421 1778
+ 51 2386
= 2467 2468
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
imp 1677 2476
imp 2477 89
imp 2478 89
imp 583 2479
imp 2480 89
* 5 2293
s 2482
+ 2483 1
= 2484 273
imp 2485 89
all 2486
imp 2487 89
+ 278 2482
= 142 2489
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
imp 2488 2494
imp 2495 89
imp 266 2496
imp 755 2497
all 2498
all 2499
imp 2500 849
imp 2501 89
imp 2502 89
imp 247 2503
imp 2504 89
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
* 762 5
+ 17 2512
+ 267 1747
= 2513 2514
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
imp 2511 2522
imp 2523 89
imp 2524 89
imp 935 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
imp 2530 89
all 2531
imp 2532 89
imp 2481 2533
all 2534
all 2535
imp 2536 89
imp 2466 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
all 2543
imp 2544 89
imp 1018 2545
imp 982 2546
imp 931 2547
imp 925 2548
imp 1390 2549
imp 1318 2550
imp 1251 2551
imp 1065 2552
all 2553
all 2554
all 2555
all 2556
+ 127 233
+ 17 55
= 2558 2559
imp 2560 89
all 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
all 2566
all 2567
= 7 51
imp 2569 89
all 2570
imp 2571 89
+ 421 233
+ 51 55
= 2573 2574
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
imp 2572 2582
imp 2583 89
imp 2584 89
imp 2017 2585
imp 2586 89
+ 17 233
+ 267 55
= 2588 2589
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
imp 2511 2597
imp 2598 89
imp 2599 89
imp 2017 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
imp 2587 2608
all 2609
all 2610
imp 2611 89
imp 2587 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
= 232 371
imp 2621 89
all 2622
imp 2623 89
= 59 633
imp 2625 89
all 2626
imp 2627 89
= 1 371
imp 918 2629
imp 2628 2630
all 2631
imp 2632 89
imp 2624 2633
imp 2634 89
= 927 371
imp 2636 89
all 2637
imp 2638 89
* 5 983
s 2640
+ 2641 1
= 2642 273
imp 2643 89
all 2644
imp 2645 89
+ 278 2640
= 142 2647
imp 2648 89
all 2649
imp 2650 89
imp 2651 89
imp 2646 2652
imp 2653 89
imp 266 2654
imp 755 2655
all 2656
all 2657
imp 2658 849
imp 2659 89
imp 2660 89
imp 247 2661
imp 2662 89
imp 2663 89
all 2664
imp 2665 89
imp 2666 89
all 2667
imp 2668 89
imp 2669 2545
imp 2639 2670
imp 2635 2671
imp 1390 2672
imp 1318 2673
imp 1251 2674
imp 1065 2675
all 2676
all 2677
all 2678
imp 955 1985
imp 2680 89
imp 2681 89
imp 247 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
imp 2690 2545
imp 931 2691
imp 925 2692
imp 1390 2693
imp 1318 2694
imp 1251 2695
imp 1065 2696
= 232 635
imp 2698 89
all 2699
imp 2700 89
= 59 861
imp 2702 89
all 2703
imp 2704 89
= 1 635
imp 918 2706
imp 2705 2707
all 2708
imp 2709 89
imp 2701 2710
imp 2711 89
= 927 635
imp 2713 89
all 2714
imp 2715 89
s 795
* 5 2717
s 2718
+ 2719 1
= 2720 273
imp 2721 89
all 2722
imp 2723 89
+ 278 2718
= 142 2725
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
imp 2724 2730
imp 2731 89
imp 266 2732
imp 755 2733
all 2734
all 2735
imp 2736 849
imp 2737 89
imp 2738 89
imp 247 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
imp 2747 2545
imp 2716 2748
imp 2712 2749
imp 1390 2750
imp 1318 2751
imp 1251 2752
imp 1065 2753
all 2754
hyp
spec 2678 17 2756
spec 2755 5 2757
spec 2697 1 2758
mp 1065 2759 2756
mp 1251 2760 2756
mp 1318 2761 2756
mp 1390 2762 2756
gen 2763
gen 2764
gen 2765
intro 2766
intro 2767
intro 2768
intro 2769
intro 2770
imp 1433 89
= 17 208
imp 2773 89
all 2774
spec 213 5 2756
mp 2772 2776 2756
+ 421 1023
= 2778 1026
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
imp 1215 2786
imp 2787 89
imp 2788 89
imp 1222 2789
imp 2790 89
= 7 584
imp 2792 89
all 2793
imp 2794 89
+ 421 1182
= 2796 1185
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
imp 2795 2804
imp 2805 89
imp 2806 89
imp 755 2807
imp 2808 89
* 795 5
+ 17 2810
* 795 1
+ 267 2812
= 2811 2813
imp 2814 89
all 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
imp 2511 2821
imp 2822 89
imp 2823 89
imp 1081 2824
imp 2825 89
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 2809 2832
all 2833
all 2834
imp 2835 89
imp 2791 2836
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 2747 89
all 2845
s 2293
* 5 2847
s 2848
+ 2849 1
= 2850 273
imp 2851 89
all 2852
imp 2853 89
+ 278 2848
= 142 2855
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
imp 2854 2860
imp 2861 89
imp 266 2862
imp 755 2863
all 2864
all 2865
imp 2866 849
imp 2867 89
imp 2868 89
imp 247 2869
imp 2870 89
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
all 2875
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
spec 907 371 2756
spec 2880 1 2881
= 7 591
imp 2883 89
all 2884
imp 2885 89
+ 421 2512
+ 51 1747
= 2887 2888
imp 2889 89
all 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
imp 2886 2896
imp 2897 89
imp 2898 89
imp 935 2899
imp 2900 89
= 184 795
imp 2902 89
all 2903
imp 2904 89
* 2293 5
+ 17 2906
* 2293 1
+ 267 2908
= 2907 2909
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
imp 2511 2917
imp 2918 89
imp 2919 89
imp 2905 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
imp 2901 2928
all 2929
all 2930
imp 2931 89
imp 2481 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
refl 17
law 2941
imp 865 2733
all 2943
all 2944
+ 635 1
= 2946 874
imp 2947 89
all 2948
imp 2949 89
+ 879 267
= 17 2951
imp 2952 89
all 2953
imp 2954 89
imp 2955 89
imp 2950 2956
imp 2957 89
imp 2958 89
imp 2945 2959
imp 2960 89
imp 2961 89
imp 247 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
= 232 861
imp 2971 89
all 2972
imp 2973 89
= 59 983
imp 2975 89
all 2976
imp 2977 89
= 1 861
imp 918 2979
imp 2978 2980
all 2981
imp 2982 89
imp 2974 2983
imp 2984 89
= 927 861
imp 2986 89
all 2987
imp 2988 89
imp 935 2863
all 2990
all 2991
imp 2992 971
imp 2993 89
imp 2994 89
imp 247 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
imp 987 2863
all 3004
all 3005
imp 3006 1007
imp 3007 89
imp 3008 89
imp 247 3009
imp 3010 89
imp 3011 89
all 3012
imp 3013 89
imp 3014 89
all 3015
imp 3016 89
imp 3017 2545
imp 3003 3018
imp 2989 3019
imp 2985 3020
imp 1390 3021
imp 1318 3022
imp 1251 3023
imp 1065 3024
= 232 983
imp 3026 89
all 3027
imp 3028 89
= 59 936
imp 3030 89
all 3031
imp 3032 89
= 1 983
imp 918 3034
imp 3033 3035
all 3036
imp 3037 89
imp 3029 3038
imp 3039 89
= 927 983
imp 3041 89
all 3042
imp 3043 89
v n11
s 3045
* 5 3046
s 3047
+ 3048 1
= 3049 273
imp 3050 89
all 3051
imp 3052 89
+ 278 3047
= 142 3054
imp 3055 89
all 3056
imp 3057 89
imp 3058 89
imp 3053 3059
imp 3060 89
imp 266 3061
imp 1081 3062
all 3063
all 3064
imp 3065 1140
imp 3066 89
imp 3067 89
imp 247 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
= 184 936
imp 3077 89
all 3078
imp 3079 89
imp 3080 3062
all 3081
all 3082
s 861
* 3084 5
s 3085
= 737 3086
imp 3087 89
all 3088
imp 3089 89
* 1 3086
+ 3091 127
= 17 3092
imp 3093 89
all 3094
imp 3095 89
imp 3096 89
imp 3090 3097
imp 3098 89
imp 3099 89
imp 3083 3100
imp 3101 89
imp 3102 89
imp 247 3103
imp 3104 89
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
all 3109
imp 3110 89
imp 3111 2545
imp 3076 3112
imp 3044 3113
imp 3040 3114
imp 1390 3115
imp 1318 3116
imp 1251 3117
imp 1065 3118
all 3119
= 232 936
imp 3121 89
all 3122
imp 3123 89
= 59 2717
imp 3125 89
all 3126
imp 3127 89
= 1 936
imp 918 3129
imp 3128 3130
all 3131
imp 3132 89
imp 3124 3133
imp 3134 89
= 927 936
imp 3136 89
all 3137
imp 3138 89
v n12
s 3140
* 5 3141
s 3142
+ 3143 1
= 3144 273
imp 3145 89
all 3146
imp 3147 89
+ 278 3142
= 142 3149
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
imp 3148 3154
imp 3155 89
imp 266 3156
imp 935 3157
all 3158
all 3159
imp 3160 971
imp 3161 89
imp 3162 89
imp 247 3163
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
imp 987 3157
all 3172
all 3173
imp 3174 1007
imp 3175 89
imp 3176 89
imp 247 3177
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
all 3183
imp 3184 89
imp 3185 2545
imp 3171 3186
imp 3139 3187
imp 3135 3188
imp 1390 3189
imp 1318 3190
imp 1251 3191
imp 1065 3192
all 3193
all 3194
spec 2556 142 2756
spec 3195 5 3196
spec 3120 1 3197
spec 3025 17 3198
mp 1065 3199 2756
mp 1251 3200 2756
mp 1318 3201 2756
mp 1390 3202 2756
mp 2712 3203 2756
mp 2716 3204 2756
mp 2747 3205 2756
imp 583 2863
all 3207
all 3208
+ 861 1
= 3210 1286
imp 3211 89
all 3212
imp 3213 89
+ 1291 584
= 17 3215
imp 3216 89
all 3217
imp 3218 89
imp 3219 89
imp 3214 3220
imp 3221 89
imp 3222 89
imp 3209 3223
imp 3224 89
imp 3225 89
imp 247 3226
imp 3227 89
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
all 3232
imp 3233 89
subst 3234 127 6 2756 2756
mp 2970 3206 3235
subst 2545 17 17 2942 3236
mp 2940 2756 3237
intro 3238
gen 3239
mp 2846 2882 3240
intro 3241
dne 3242
mp 2844 2756 3243
intro 3244
gen 3245
mp 2775 2777 3246
intro 3247
dne 3248
mp 2545 2756 3249
intro 3250
imp 251 2655
all 3252
all 3253
imp 3254 1931
imp 3255 89
imp 3256 89
imp 247 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
imp 251 952
all 3266
all 3267
imp 3268 1931
imp 3269 89
imp 3270 89
imp 247 3271
imp 3272 89
imp 3273 89
all 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 3279 917
spec 1944 183 2756
spec 3280 1 3281
imp 583 952
all 3283
all 3284
= 634 1286
imp 3286 89
all 3287
imp 3288 89
+ 1291 142
= 17 3290
imp 3291 89
all 3292
imp 3293 89
imp 3294 89
imp 3289 3295
imp 3296 89
imp 3297 89
imp 3285 3298
imp 3299 89
imp 3300 89
imp 247 3301
imp 3302 89
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
all 3307
imp 3308 89
subst 3309 5 0 2756 2756
mp 3265 3282 3310
refl 1
law 3312
subst 2277 1 51 3311 3313
subst 2545 51 1 3314 2756
mp 2545 2756 3315
intro 3316
mp 2772 3251 3317
intro 3318
dne 3319
intro 3320
intro 3321
intro 3322
intro 3323
intro 3324
intro 3325
intro 3326
gen 3327
gen 3328
gen 3329
mp 2679 2771 3330
intro 3331
= 304 51
imp 3333 89
all 3334
imp 3335 89
* 0 17
+ 3337 233
= 3338 2574
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
imp 3345 89
imp 2572 3346
imp 3347 89
imp 3348 89
imp 3336 3349
imp 3350 89
* 5 0
s 3352
+ 3353 1
= 3354 273
imp 3355 89
all 3356
imp 3357 89
+ 278 3352
= 142 3359
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
imp 3358 3364
imp 3365 89
imp 266 3366
imp 755 3367
all 3368
all 3369
imp 3370 849
imp 3371 89
imp 3372 89
imp 247 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 3381 2597
imp 3382 89
imp 3383 89
imp 2017 3384
imp 3385 89
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 2587 3392
all 3393
all 3394
imp 3395 89
imp 3351 3396
imp 3397 89
imp 3398 89
all 3399
imp 3400 89
spec 2618 0 2756
* 0 0
+ 3403 233
= 3404 2574
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
imp 3336 3412
imp 3413 89
imp 3414 89
imp 3336 3415
imp 3416 89
imp 3417 3396
imp 3418 89
spec 3399 0 2756
spec 308 0 2756
mp 3336 2756 3421
= 3404 2559
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
all 3427
imp 3428 89
spec 2567 3403 2756
spec 3429 51 3430
mp 3411 3422 3431
intro 3432
mp 3414 3422 3433
intro 3434
mp 3417 2756 3435
imp 251 3367
all 3437
all 3438
imp 3439 1931
imp 3440 89
imp 3441 89
imp 247 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
+ 142 55
= 2588 3451
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
imp 3450 3459
imp 3460 89
imp 3461 89
imp 3336 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
spec 3390 0 2756
imp 3439 291
imp 3469 89
imp 3470 89
imp 247 3471
imp 3472 89
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
all 3477
imp 3478 89
+ 51 233
+ 127 55
= 3480 3481
imp 3482 89
all 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
imp 3479 3489
imp 3490 89
imp 3491 89
imp 3336 3492
imp 3493 89
spec 3465 51 2756
spec 302 0 2756
mp 3479 2756 3496
= 3480 2559
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
spec 2567 51 2756
spec 3504 5 3505
mp 3488 3497 3506
intro 3507
mp 3491 3422 3508
intro 3509
mp 3494 3495 3510
intro 3511
mp 3467 3468 3512
intro 3513
intro 3514
gen 3515
gen 3516
mp 3395 3436 3517
intro 3518
mp 3419 3420 3519
intro 3520
mp 3401 3402 3521
intro 3522
mp 2620 3332 3523
intro 3524
+ 5 55
= 2588 3526
imp 3527 89
all 3528
imp 3529 89
spec 2564 1 2756
+ 1 233
= 3526 3532
spec 3528 5 2756
= 2588 1
* 51 17
+ 5 3536
= 1 3537
= 3537 8
spec 56 5 2756
refl 3532
law 3541
subst 3539 233 5 3540 3542
subst 3538 3532 13 3543 3542
= 25 42
spec 15 5 2756
spec 3545 1 3546
= 2588 25
spec 56 1 2756
refl 3526
law 3550
subst 3548 55 1 3549 3551
subst 3535 8 13 3547 3552
subst 3535 13 3532 3544 3553
mp 3533 3534 3554
intro 3555
mp 3530 3531 3556
intro 3557
gen 3558
gen 3559
mp 2568 3525 3560
intro 3561
imp 1081 2733
all 3563
all 3564
= 2946 1126
imp 3566 89
all 3567
imp 3568 89
+ 1131 267
= 17 3570
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
imp 3569 3575
imp 3576 89
imp 3577 89
imp 3565 3578
imp 3579 89
imp 3580 89
imp 247 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
imp 3080 2733
all 3590
all 3591
imp 3592 3100
imp 3593 89
imp 3594 89
imp 247 3595
imp 3596 89
imp 3597 89
all 3598
imp 3599 89
imp 3600 89
all 3601
imp 3602 89
= 304 1040
imp 3604 89
all 3605
imp 3606 89
* 267 591
* 3608 1
= 3609 5
imp 3610 89
all 3611
imp 3612 89
imp 1039 3613
imp 3613 1039
imp 3615 89
imp 3614 3616
imp 3617 89
all 3618
imp 3619 89
imp 3607 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
imp 3603 3625
imp 3589 3626
imp 2716 3627
imp 2712 3628
imp 1390 3629
imp 1318 3630
imp 1251 3631
imp 1065 3632
imp 2905 2863
all 3634
all 3635
* 983 5
s 3637
= 634 3638
imp 3639 89
all 3640
imp 3641 89
* 1 3638
+ 3643 142
= 17 3644
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
imp 3642 3649
imp 3650 89
imp 3651 89
imp 3636 3652
imp 3653 89
imp 3654 89
imp 247 3655
imp 3656 89
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
= 184 2717
imp 3664 89
all 3665
imp 3666 89
imp 3667 2863
all 3668
all 3669
s 983
* 3671 5
s 3672
= 737 3673
imp 3674 89
all 3675
imp 3676 89
* 1 3673
+ 3678 127
= 17 3679
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
imp 3677 3684
imp 3685 89
imp 3686 89
imp 3670 3687
imp 3688 89
imp 3689 89
imp 247 3690
imp 3691 89
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
* 127 591
= 304 3699
imp 3700 89
all 3701
imp 3702 89
* 142 762
* 3704 1
= 3705 5
imp 3706 89
all 3707
imp 3708 89
imp 1039 3709
imp 3709 1039
imp 3711 89
imp 3710 3712
imp 3713 89
all 3714
imp 3715 89
imp 3703 3716
imp 3717 89
imp 3718 89
all 3719
imp 3720 89
imp 3698 3721
imp 3663 3722
imp 2989 3723
imp 2985 3724
imp 1390 3725
imp 1318 3726
imp 1251 3727
imp 1065 3728
all 3729
imp 935 3062
all 3731
all 3732
imp 3733 971
imp 3734 89
imp 3735 89
imp 247 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
imp 987 3062
all 3745
all 3746
imp 3747 1007
imp 3748 89
imp 3749 89
imp 247 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
* 127 762
= 304 3759
imp 3760 89
all 3761
imp 3762 89
* 142 795
* 3764 1
= 3765 5
imp 3766 89
all 3767
imp 3768 89
imp 1039 3769
imp 3769 1039
imp 3771 89
imp 3770 3772
imp 3773 89
all 3774
imp 3775 89
imp 3763 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
imp 3758 3781
imp 3744 3782
imp 3044 3783
imp 3040 3784
imp 1390 3785
imp 1318 3786
imp 1251 3787
imp 1065 3788
all 3789
all 3790
spec 1397 127 2756
spec 3791 17 3792
spec 3730 5 3793
spec 3633 1 3794
mp 1065 3795 2756
mp 1251 3796 2756
mp 1318 3797 2756
mp 1390 3798 2756
mp 925 3799 2756
mp 931 3800 2756
mp 982 3801 2756
mp 1018 3802 2756
imp 1413 2277
= 1416 17
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
imp 495 3809
imp 3810 89
imp 565 3811
imp 3812 89
imp 3804 3813
imp 3814 89
imp 3815 89
all 3816
spec 1451 1 2756
spec 1450 5 3818
all 2789
= 55 51
imp 3821 89
all 3822
imp 3823 89
= 55 127
imp 3825 89
all 3826
imp 3827 89
imp 569 2065
imp 356 3829
all 3830
imp 3831 89
imp 3828 3832
imp 3833 89
imp 3834 89
imp 97 3835
imp 3836 89
= 55 17
imp 3838 89
all 3839
imp 3840 89
= 55 142
imp 3842 89
all 3843
imp 3844 89
imp 440 2065
imp 488 3846
all 3847
imp 3848 89
imp 3845 3849
imp 3850 89
imp 3851 89
imp 3841 3852
imp 3853 89
+ 161 1778
+ 127 2386
= 3855 3856
imp 3857 89
all 3858
imp 3859 89
imp 3860 89
all 3861
imp 3862 89
imp 3863 89
imp 1677 3864
imp 3865 89
imp 3866 89
all 3867
imp 3868 89
imp 432 3869
imp 97 3870
imp 3854 3871
= 70 267
imp 3873 89
all 3874
imp 3875 89
imp 1270 488
imp 569 3877
all 3878
imp 3879 89
imp 3876 3880
imp 3881 89
imp 3882 89
imp 1478 3883
imp 3884 89
= 304 267
imp 3886 89
all 3887
imp 3888 89
+ 1776 1182
+ 127 1184
= 3890 3891
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
imp 2795 3899
imp 3900 89
imp 3901 89
all 3902
imp 3903 89
imp 3889 3904
imp 1456 3905
imp 3885 3906
all 3907
spec 1869 1 2756
spec 1868 17 3909
spec 3908 51 3910
spec 3872 51 3911
spec 97 1 2756
mp 97 2756 3913
spec 97 17 2756
mp 3828 2756 3915
spec 1872 1 2756
spec 1871 51 3917
imp 440 917
imp 488 3919
imp 569 3919
all 3921
= 2385 2396
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
imp 1270 917
imp 440 3930
all 3931
imp 356 3930
all 3933
imp 3932 3934
imp 3929 3935
imp 2085 917
imp 488 3937
all 3938
imp 356 3937
all 3940
imp 3939 3941
imp 2442 3942
all 3943
spec 1882 127 2756
spec 3944 17 3945
spec 3936 5 3946
+ 142 1025
= 1554 3948
imp 3949 89
all 3950
imp 3951 89
imp 3952 89
all 3953
imp 3954 89
+ 142 1778
= 3956 2396
imp 3957 89
all 3958
imp 3959 89
imp 3960 89
all 3961
imp 3962 89
+ 17 1778
= 3964 2387
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
imp 3963 3971
= 1183 3891
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
all 3977
imp 3978 89
imp 2442 3979
all 3980
spec 1598 127 2756
spec 3981 5 3982
spec 3972 17 3983
= 127 0
= 5 17
imp 3985 3986
+ 1578 17
= 3988 127
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
imp 1222 3993
imp 3994 89
imp 432 3995
imp 3996 89
imp 3987 3997
imp 3998 89
= 142 0
imp 4000 1414
+ 1025 5
= 4002 142
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
imp 1677 4007
imp 4008 89
imp 3889 4009
imp 4010 89
imp 4001 4011
imp 4012 89
+ 267 2386
= 3964 4014
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
all 4019
imp 4020 89
imp 4013 4021
= 1 142
imp 1433 4023
= 1436 267
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
imp 451 4029
imp 4030 89
imp 313 4031
imp 4032 89
imp 4024 4033
imp 4034 89
+ 584 326
= 1533 4036
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
imp 4035 4043
all 4044
spec 1719 17 2756
spec 4045 127 4046
spec 4022 5 4047
mp 3999 4048 2756
mp 3955 3984 4049
mp 1553 3947 4050
imp 1382 3934
spec 1889 127 2756
spec 4052 17 4053
imp 2017 845
all 4055
all 4056
= 2946 2022
imp 4058 89
all 4059
imp 4060 89
+ 2027 267
= 17 4062
imp 4063 89
all 4064
imp 4065 89
imp 4066 89
imp 4061 4067
imp 4068 89
imp 4069 89
imp 4057 4070
imp 4071 89
imp 4072 89
imp 247 4073
imp 4074 89
imp 4075 89
all 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
= 304 3608
imp 4082 89
all 4083
imp 4084 89
* 2293 3140
= 184 4086
imp 4087 89
all 4088
imp 4089 89
imp 4090 1366
all 4091
all 4092
* 762 2293
s 4094
* 4095 5
s 4096
= 737 4097
imp 4098 89
all 4099
imp 4100 89
* 1 4097
+ 4102 127
= 17 4103
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
imp 4101 4108
imp 4109 89
imp 4110 89
imp 4093 4111
imp 4112 89
imp 4113 89
imp 247 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
= 3964 2468
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
imp 4122 4130
imp 4131 89
imp 4132 89
all 4133
imp 4134 89
v n13
* 3045 4136
= 184 4137
imp 4138 89
all 4139
imp 4140 89
imp 4141 1167
all 4142
all 4143
* 795 3045
s 4145
* 4146 5
s 4147
= 737 4148
imp 4149 89
all 4150
imp 4151 89
* 1 4148
+ 4153 127
= 17 4154
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
imp 4152 4159
imp 4160 89
imp 4161 89
imp 4144 4162
imp 4163 89
imp 4164 89
imp 247 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 4173 1193
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
* 584 762
= 304 4179
imp 4180 89
all 4181
imp 4182 89
imp 2017 1366
all 4184
all 4185
imp 4186 2036
imp 4187 89
imp 4188 89
imp 247 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
imp 4197 1382
imp 4183 4198
imp 4178 4199
imp 1390 4200
imp 1318 4201
imp 1251 4202
imp 1065 4203
v n14
* 3140 4205
= 184 4206
imp 4207 89
all 4208
imp 4209 89
imp 4210 2497
all 4211
all 4212
s 4086
* 4214 5
s 4215
= 737 4216
imp 4217 89
all 4218
imp 4219 89
* 1 4216
+ 4221 127
= 17 4222
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
imp 4220 4227
imp 4228 89
imp 4229 89
imp 4213 4230
imp 4231 89
imp 4232 89
imp 247 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
= 2513 2888
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
imp 4241 4249
imp 4250 89
imp 4251 89
all 4252
imp 4253 89
* 591 795
= 25 4255
imp 4256 89
all 4257
imp 4258 89
imp 2085 1216
all 4260
imp 1181 4261
imp 4259 4262
imp 4254 4263
imp 1390 4264
imp 1318 4265
imp 1251 4266
imp 1065 4267
all 4268
* 5 3045
s 4270
+ 4271 1
= 4272 273
imp 4273 89
all 4274
imp 4275 89
+ 278 4270
= 142 4277
imp 4278 89
all 4279
imp 4280 89
imp 4281 89
imp 4276 4282
imp 4283 89
imp 266 4284
imp 1081 4285
all 4286
all 4287
imp 4288 1334
imp 4289 89
imp 4290 89
imp 247 4291
imp 4292 89
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
all 4297
imp 4298 89
+ 51 2812
= 2811 4300
imp 4301 89
all 4302
imp 4303 89
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
imp 4299 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 2115 1216
all 4314
imp 2511 4315
imp 447 4316
imp 4313 4317
imp 1390 4318
imp 1318 4319
imp 1251 4320
imp 1065 4321
all 4322
all 4323
+ 51 2908
= 2907 4325
imp 4326 89
all 4327
imp 4328 89
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
imp 1345 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
imp 1085 1216
all 4339
imp 1380 4340
imp 447 4341
imp 4338 4342
imp 1390 4343
imp 1318 4344
imp 1251 4345
imp 1065 4346
all 4347
all 4348
all 4349
spec 1898 127 2756
spec 4350 17 4351
spec 4324 1040 4352
spec 4269 51 4353
spec 4204 17 4354
mp 1065 4355 2756
mp 1251 4356 2756
mp 1318 4357 2756
mp 1390 4358 2756
= 3609 3608
imp 4360 89
all 4361
imp 4362 89
imp 4135 4363
imp 4363 4135
imp 4365 89
imp 4364 4366
* 4179 1
= 4368 5
imp 4369 89
all 4370
imp 4371 89
imp 1198 4372
imp 4372 1198
imp 4374 89
imp 4373 4375
imp 4376 89
all 4377
imp 4378 89
imp 4085 4379
mp 4378 2756 2756
intro 4381
intro 4382
mp 4380 2756 4383
intro 4384
dne 4385
spec 4377 1040 4386
mp 4365 2756 2756
intro 4388
intro 4389
mp 4367 4387 4390
intro 4391
dne 4392
spec 92 1040 2756
mp 4363 4393 4394
mp 4135 4359 4395
= 304 591
imp 4397 89
all 4398
imp 4399 89
= 304 584
imp 4401 89
all 4402
imp 4403 89
= 304 1778
imp 4405 89
all 4406
imp 4407 89
imp 317 4408
imp 4404 4409
spec 324 142 2756
spec 4410 584 4411
= 184 2293
imp 4413 89
all 4414
imp 4415 89
imp 4416 3062
all 4417
all 4418
+ 983 1
* 936 5
s 4421
= 4420 4422
imp 4423 89
all 4424
imp 4425 89
* 1 4422
+ 4427 591
= 17 4428
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
imp 4426 4433
imp 4434 89
imp 4435 89
imp 4419 4436
imp 4437 89
imp 4438 89
imp 247 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
all 4445
imp 4446 89
= 184 3045
imp 4448 89
all 4449
imp 4450 89
imp 4451 3157
all 4452
all 4453
* 2717 5
s 4455
= 737 4456
imp 4457 89
all 4458
imp 4459 89
* 1 4456
+ 4461 127
= 17 4462
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
imp 4460 4467
imp 4468 89
imp 4469 89
imp 4454 4470
imp 4471 89
imp 4472 89
imp 247 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
imp 4481 317
s 4136
* 5 4483
s 4484
+ 4485 1
= 4486 273
imp 4487 89
all 4488
imp 4489 89
+ 278 4484
= 142 4491
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
imp 4490 4496
imp 4497 89
imp 266 4498
imp 755 4499
all 4500
all 4501
imp 4502 849
imp 4503 89
imp 4504 89
imp 247 4505
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
all 4511
imp 4512 89
imp 4513 317
all 4514
= 304 983
imp 4516 89
all 4517
imp 4518 89
spec 2012 861 2756
= 304 231
imp 4521 89
all 4522
imp 4523 89
= 232 5
imp 4525 89
all 4526
imp 4527 89
imp 4528 317
imp 4524 4529
imp 123 317
imp 313 4531
all 4532
spec 140 51 2756
spec 4533 231 4534
spec 4530 861 4535
spec 117 51 2756
mp 4524 4536 4537
mp 3029 2756 2756
intro 4539
intro 4540
mp 3039 2756 4541
intro 4542
dne 4543
mp 3029 4538 4544
mp 4519 4520 4545
spec 4515 267 4546
spec 4482 142 4547
mp 4447 4548 2756
mp 3889 4412 4549
imp 1255 317
spec 340 51 2756
spec 4551 584 4552
mp 3029 4553 4544
mp 4400 4550 4554
mp 4085 4396 4555
spec 2047 17 2756
mp 4081 4556 4557
mp 2154 4054 4558
mp 3922 4051 4559
spec 3920 1 4560
mp 356 4561 2756
mp 569 4562 2756
mp 917 3918 4563
intro 4564
intro 4565
gen 4566
mp 3831 3916 4567
intro 4568
mp 3834 3914 4569
intro 4570
mp 3837 3912 4571
spec 92 51 2756
mp 3824 4572 4573
= 2946 3673
imp 4575 89
all 4576
imp 4577 89
+ 3678 267
= 17 4579
imp 4580 89
all 4581
imp 4582 89
imp 4583 89
imp 4578 4584
imp 4585 89
imp 4586 89
imp 3670 4587
imp 4588 89
imp 4589 89
imp 247 4590
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
= 184 2847
imp 4599 89
all 4600
imp 4601 89
imp 4602 3062
all 4603
all 4604
s 936
* 4606 5
s 4607
= 737 4608
imp 4609 89
all 4610
imp 4611 89
* 1 4608
+ 4613 127
= 17 4614
imp 4615 89
all 4616
imp 4617 89
imp 4618 89
imp 4612 4619
imp 4620 89
imp 4621 89
imp 4605 4622
imp 4623 89
imp 4624 89
imp 247 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 4633 317
imp 755 3157
all 4635
all 4636
imp 4637 849
imp 4638 89
imp 4639 89
imp 247 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
all 4646
imp 4647 89
imp 4648 317
all 4649
= 304 861
imp 4651 89
all 4652
imp 4653 89
spec 2012 635 2756
spec 4530 635 4535
mp 4524 4656 4537
mp 2974 2756 2756
intro 4658
intro 4659
mp 2984 2756 4660
intro 4661
dne 4662
mp 2974 4657 4663
mp 4654 4655 4664
spec 4650 633 4665
spec 4634 17 4666
mp 4598 4667 2756
mp 565 4574 4668
= 7 762
imp 4670 89
all 4671
imp 4672 89
+ 421 2810
= 4674 4300
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
all 4679
imp 4680 89
imp 4681 89
imp 4673 4682
imp 4683 89
imp 4684 89
imp 1081 4685
imp 4686 89
* 3045 5
+ 17 4688
* 3045 1
+ 267 4690
= 4689 4691
imp 4692 89
all 4693
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
imp 2511 4699
imp 4700 89
imp 4701 89
imp 4416 4702
imp 4703 89
imp 4704 89
all 4705
imp 4706 89
imp 4707 89
all 4708
imp 4709 89
imp 4687 4710
all 4711
all 4712
imp 4713 89
imp 2809 4714
imp 4715 89
imp 4716 89
all 4717
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
= 3855 2468
imp 4723 89
all 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
imp 1677 4730
imp 4731 89
imp 4732 89
imp 1667 4733
imp 4734 89
imp 755 4285
all 4736
all 4737
imp 4738 849
imp 4739 89
imp 4740 89
imp 247 4741
imp 4742 89
imp 4743 89
all 4744
imp 4745 89
imp 4746 89
all 4747
imp 4748 89
imp 4749 2917
imp 4750 89
imp 4751 89
imp 2905 4752
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
imp 4757 89
all 4758
imp 4759 89
imp 2901 4760
all 4761
all 4762
imp 4763 89
imp 4735 4764
imp 4765 89
imp 4766 89
all 4767
imp 4768 89
spec 4720 5 2756
spec 4767 1 2756
mp 3996 2756 2756
intro 4772
intro 4773
mp 3998 2756 4774
intro 4775
dne 4776
= 3210 4608
imp 4778 89
all 4779
imp 4780 89
+ 4613 584
= 17 4782
imp 4783 89
all 4784
imp 4785 89
imp 4786 89
imp 4781 4787
imp 4788 89
imp 4789 89
imp 4605 4790
imp 4791 89
imp 4792 89
imp 247 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
= 184 3046
imp 4802 89
all 4803
imp 4804 89
imp 4805 3157
all 4806
all 4807
s 2717
* 4809 5
s 4810
= 737 4811
imp 4812 89
all 4813
imp 4814 89
* 1 4811
+ 4816 127
= 17 4817
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
imp 4815 4822
imp 4823 89
imp 4824 89
imp 4808 4825
imp 4826 89
imp 4827 89
imp 247 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
imp 4836 317
spec 4515 635 4546
spec 4837 127 4838
mp 4801 4839 2756
mp 432 4777 4840
mp 1222 2756 2756
intro 4842
intro 4843
mp 3994 4841 4844
intro 4845
dne 4846
mp 1222 2756 4847
mp 1215 2756 2756
mp 2785 4849 2756
intro 4850
mp 2788 4848 4851
intro 4852
mp 2791 2756 4853
= 184 4145
imp 4855 89
all 4856
imp 4857 89
imp 4749 2821
imp 4859 89
imp 4860 89
imp 4858 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
imp 4866 89
all 4867
= 304 4255
imp 4869 89
all 4870
imp 4871 89
imp 4749 4308
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
* 4094 1
= 4878 5
imp 4879 89
all 4880
imp 4881 89
imp 4877 4882
imp 4882 4877
imp 4884 89
imp 4883 4885
imp 4886 89
all 4887
imp 4888 89
imp 4872 4889
imp 4890 89
= 59 3045
imp 4892 89
all 4893
imp 4894 89
imp 4895 1086
all 4896
imp 4897 1102
imp 4897 89
imp 4899 1116
imp 4900 89
imp 4898 4901
imp 4902 89
imp 266 4903
imp 4416 4904
all 4905
all 4906
+ 4146 1
= 4908 4422
imp 4909 89
all 4910
imp 4911 89
+ 4427 4145
= 17 4913
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
imp 4912 4918
imp 4919 89
imp 4920 89
imp 4907 4921
imp 4922 89
imp 4923 89
imp 1077 4924
imp 4925 89
imp 4926 89
all 4927
imp 4928 89
imp 4929 89
all 4930
imp 4931 89
= 59 3140
imp 4933 89
all 4934
imp 4935 89
imp 4936 1086
all 4937
imp 4938 1102
imp 4938 89
imp 4940 1116
imp 4941 89
imp 4939 4942
imp 4943 89
imp 266 4944
imp 4451 4945
all 4946
all 4947
+ 4214 1
= 4949 4456
imp 4950 89
all 4951
imp 4952 89
+ 4461 4086
= 17 4954
imp 4955 89
all 4956
imp 4957 89
imp 4958 89
imp 4953 4959
imp 4960 89
imp 4961 89
imp 4948 4962
imp 4963 89
imp 4964 89
imp 1077 4965
imp 4966 89
imp 4967 89
all 4968
imp 4969 89
imp 4970 89
all 4971
imp 4972 89
= 304 4094
imp 4974 89
all 4975
imp 4976 89
* 5 3140
s 4978
+ 4979 1
= 4980 273
imp 4981 89
all 4982
imp 4983 89
+ 278 4978
= 142 4985
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
imp 4984 4990
imp 4991 89
imp 266 4992
imp 755 4993
all 4994
all 4995
imp 4996 849
imp 4997 89
imp 4998 89
imp 247 4999
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
imp 5007 4333
imp 5008 89
imp 5009 89
all 5010
imp 5011 89
* 4145 1
= 5013 5
imp 5014 89
all 5015
imp 5016 89
imp 5012 5017
imp 5017 5012
imp 5019 89
imp 5018 5020
imp 5021 89
all 5022
imp 5023 89
imp 4977 5024
imp 5025 89
+ 142 2908
= 2907 5027
imp 5028 89
all 5029
imp 5030 89
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
imp 5007 5035
imp 5036 89
imp 5037 89
imp 4090 5038
imp 5039 89
imp 5040 89
all 5041
imp 5042 89
imp 5043 89
all 5044
imp 5045 89
imp 4315 5046
imp 2886 5047
imp 5026 5048
imp 4973 5049
imp 4400 5050
imp 1390 5051
imp 1318 5052
imp 1251 5053
imp 1065 5054
= 304 762
imp 5056 89
all 5057
imp 5058 89
= 184 3140
imp 5060 89
all 5061
imp 5062 89
= 59 4136
imp 5064 89
all 5065
imp 5066 89
imp 5067 1086
all 5068
imp 5069 1102
imp 5069 89
imp 5071 1116
imp 5072 89
imp 5070 5073
imp 5074 89
imp 266 5075
imp 5063 5076
all 5077
all 5078
* 2847 5
s 5080
= 634 5081
imp 5082 89
all 5083
imp 5084 89
* 1 5081
+ 5086 142
= 17 5087
imp 5088 89
all 5089
imp 5090 89
imp 5091 89
imp 5085 5092
imp 5093 89
imp 5094 89
imp 5079 5095
imp 5096 89
imp 5097 89
imp 1077 5098
imp 5099 89
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
all 5104
imp 5105 89
* 5 4136
s 5107
+ 5108 1
= 5109 273
imp 5110 89
all 5111
imp 5112 89
+ 278 5107
= 142 5114
imp 5115 89
all 5116
imp 5117 89
imp 5118 89
imp 5113 5119
imp 5120 89
imp 266 5121
imp 755 5122
all 5123
all 5124
imp 5125 849
imp 5126 89
imp 5127 89
imp 247 5128
imp 5129 89
imp 5130 89
all 5131
imp 5132 89
imp 5133 89
all 5134
imp 5135 89
+ 51 4690
= 4689 5137
imp 5138 89
all 5139
imp 5140 89
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
imp 5136 5145
imp 5146 89
imp 5147 89
all 5148
imp 5149 89
imp 5150 1202
imp 1202 5150
imp 5152 89
imp 5151 5153
imp 5154 89
all 5155
imp 5156 89
imp 313 5157
imp 5158 89
+ 142 4690
= 4689 5160
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
imp 5167 89
imp 5136 5168
imp 5169 89
imp 5170 89
imp 1222 5171
imp 5172 89
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
imp 4340 5179
imp 4673 5180
imp 5159 5181
imp 5106 5182
imp 5059 5183
imp 1390 5184
imp 1318 5185
imp 1251 5186
imp 1065 5187
all 5188
= 304 795
imp 5190 89
all 5191
imp 5192 89
= 184 4136
imp 5194 89
all 5195
imp 5196 89
= 59 4205
imp 5198 89
all 5199
imp 5200 89
imp 5201 1086
all 5202
imp 5203 1102
imp 5203 89
imp 5205 1116
imp 5206 89
imp 5204 5207
imp 5208 89
imp 266 5209
imp 5197 5210
all 5211
all 5212
* 3046 5
s 5214
= 634 5215
imp 5216 89
all 5217
imp 5218 89
* 1 5215
+ 5220 142
= 17 5221
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
imp 5219 5226
imp 5227 89
imp 5228 89
imp 5213 5229
imp 5230 89
imp 5231 89
imp 1077 5232
imp 5233 89
imp 5234 89
all 5235
imp 5236 89
imp 5237 89
all 5238
imp 5239 89
* 3140 5
+ 17 5241
* 3140 1
+ 51 5243
= 5242 5244
imp 5245 89
all 5246
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
imp 5251 89
imp 1181 5252
imp 5253 89
imp 5254 89
all 5255
imp 5256 89
imp 5257 1202
imp 1202 5257
imp 5259 89
imp 5258 5260
imp 5261 89
all 5262
imp 5263 89
imp 313 5264
imp 5265 89
= 7 795
imp 5267 89
all 5268
imp 5269 89
imp 2297 1216
all 5271
+ 142 5243
= 5242 5273
imp 5274 89
all 5275
imp 5276 89
imp 5277 89
all 5278
imp 5279 89
imp 5280 89
imp 1181 5281
imp 5282 89
imp 5283 89
imp 1222 5284
imp 5285 89
imp 5286 89
all 5287
imp 5288 89
imp 5289 89
all 5290
imp 5291 89
imp 5272 5292
imp 5270 5293
imp 5266 5294
imp 5240 5295
imp 5193 5296
imp 1390 5297
imp 1318 5298
imp 1251 5299
imp 1065 5300
all 5301
all 5302
spec 2055 267 2756
spec 5303 142 5304
spec 5189 4179 5305
spec 5055 5 5306
mp 1065 5307 2756
mp 1251 5308 2756
mp 1318 5309 2756
mp 1390 5310 2756
= 184 3141
imp 5312 89
all 5313
imp 5314 89
imp 5315 4499
all 5316
all 5317
+ 936 1
s 2847
* 5320 5
s 5321
= 5319 5322
imp 5323 89
all 5324
imp 5325 89
* 1 5322
+ 5327 762
= 17 5328
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
imp 5326 5333
imp 5334 89
imp 5335 89
imp 5318 5336
imp 5337 89
imp 5338 89
imp 247 5339
imp 5340 89
imp 5341 89
all 5342
imp 5343 89
imp 5344 89
all 5345
imp 5346 89
= 184 4483
imp 5348 89
all 5349
imp 5350 89
s 4205
* 5 5352
s 5353
+ 5354 1
= 5355 273
imp 5356 89
all 5357
imp 5358 89
+ 278 5353
= 142 5360
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
imp 5359 5365
imp 5366 89
imp 266 5367
imp 5351 5368
all 5369
all 5370
s 3046
* 5372 5
s 5373
= 737 5374
imp 5375 89
all 5376
imp 5377 89
* 1 5374
+ 5379 127
= 17 5380
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
imp 5378 5385
imp 5386 89
imp 5387 89
imp 5371 5388
imp 5389 89
imp 5390 89
imp 247 5391
imp 5392 89
imp 5393 89
all 5394
imp 5395 89
imp 5396 89
all 5397
imp 5398 89
imp 5399 317
v n15
s 5401
* 5 5402
s 5403
+ 5404 1
= 5405 273
imp 5406 89
all 5407
imp 5408 89
+ 278 5403
= 142 5410
imp 5411 89
all 5412
imp 5413 89
imp 5414 89
imp 5409 5415
imp 5416 89
imp 266 5417
imp 755 5418
all 5419
all 5420
imp 5421 849
imp 5422 89
imp 5423 89
imp 247 5424
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
imp 5432 317
all 5433
= 304 2717
imp 5435 89
all 5436
imp 5437 89
spec 2012 936 2756
= 232 2717
imp 5440 89
all 5441
imp 5442 89
spec 4530 936 4535
mp 4524 5444 4537
= 59 2847
imp 5446 89
all 5447
imp 5448 89
= 1 2717
imp 918 5450
imp 5449 5451
all 5452
imp 5453 89
imp 5443 5454
mp 5443 2756 2756
intro 5456
intro 5457
mp 5455 2756 5458
intro 5459
dne 5460
mp 5443 5445 5461
mp 5438 5439 5462
spec 5434 983 5463
spec 5400 267 5464
mp 5347 5465 2756
mp 4404 5311 5466
imp 5063 4499
all 5468
all 5469
+ 2717 1
= 5471 5081
imp 5472 89
all 5473
imp 5474 89
+ 5086 795
= 17 5476
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
imp 5475 5481
imp 5482 89
imp 5483 89
imp 5470 5484
imp 5485 89
imp 5486 89
imp 247 5487
imp 5488 89
imp 5489 89
all 5490
imp 5491 89
imp 5492 89
all 5493
imp 5494 89
imp 5197 5368
all 5496
all 5497
+ 2847 1
= 5499 5215
imp 5500 89
all 5501
imp 5502 89
+ 5220 2293
= 17 5504
imp 5505 89
all 5506
imp 5507 89
imp 5508 89
imp 5503 5509
imp 5510 89
imp 5511 89
imp 5498 5512
imp 5513 89
imp 5514 89
imp 247 5515
imp 5516 89
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
= 4949 1286
imp 5524 89
all 5525
imp 5526 89
+ 1291 4086
= 17 5528
imp 5529 89
all 5530
imp 5531 89
imp 5532 89
imp 5527 5533
imp 5534 89
imp 5535 89
imp 1282 5536
imp 5537 89
imp 5538 89
imp 1077 5539
imp 5540 89
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
all 5545
imp 5546 89
imp 5399 5547
imp 5523 5548
= 184 4205
imp 5550 89
all 5551
imp 5552 89
imp 5553 5418
all 5554
all 5555
* 3141 5
s 5557
= 634 5558
imp 5559 89
all 5560
imp 5561 89
* 1 5558
+ 5563 142
= 17 5564
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
imp 5562 5569
imp 5570 89
imp 5571 89
imp 5556 5572
imp 5573 89
imp 5574 89
imp 247 5575
imp 5576 89
imp 5577 89
all 5578
imp 5579 89
imp 5580 89
all 5581
imp 5582 89
= 184 5352
imp 5584 89
all 5585
imp 5586 89
imp 5587 5418
all 5588
all 5589
s 3141
* 5591 5
s 5592
= 737 5593
imp 5594 89
all 5595
imp 5596 89
* 1 5593
+ 5598 127
= 17 5599
imp 5600 89
all 5601
imp 5602 89
imp 5603 89
imp 5597 5604
imp 5605 89
imp 5606 89
imp 5590 5607
imp 5608 89
imp 5609 89
imp 247 5610
imp 5611 89
imp 5612 89
all 5613
imp 5614 89
imp 5615 89
all 5616
imp 5617 89
* 142 4136
s 5619
+ 5620 1
= 5621 1286
imp 5622 89
all 5623
imp 5624 89
+ 1291 5619
= 17 5626
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
imp 5625 5631
imp 5632 89
imp 5633 89
imp 1282 5634
imp 5635 89
imp 5636 89
imp 1077 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
imp 5642 89
all 5643
imp 5644 89
imp 5618 5645
imp 5583 5646
all 5647
v n16
s 5649
* 5 5650
s 5651
+ 5652 1
= 5653 273
imp 5654 89
all 5655
imp 5656 89
+ 278 5651
= 142 5658
imp 5659 89
all 5660
imp 5661 89
imp 5662 89
imp 5657 5663
imp 5664 89
imp 266 5665
imp 935 5666
all 5667
all 5668
imp 5669 971
imp 5670 89
imp 5671 89
imp 247 5672
imp 5673 89
imp 5674 89
all 5675
imp 5676 89
imp 5677 89
all 5678
imp 5679 89
imp 987 5666
all 5681
all 5682
imp 5683 1007
imp 5684 89
imp 5685 89
imp 247 5686
imp 5687 89
imp 5688 89
all 5689
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
* 142 4205
s 5695
+ 5696 1
= 5697 1286
imp 5698 89
all 5699
imp 5700 89
+ 1291 5695
= 17 5702
imp 5703 89
all 5704
imp 5705 89
imp 5706 89
imp 5701 5707
imp 5708 89
imp 5709 89
imp 1282 5710
imp 5711 89
imp 5712 89
imp 1077 5713
imp 5714 89
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
all 5719
imp 5720 89
imp 5694 5721
imp 5680 5722
all 5723
all 5724
imp 5455 89
spec 2060 762 2756
mp 1065 5727 2756
mp 1251 5728 2756
mp 1318 5729 2756
mp 1390 5730 2756
mp 5726 5731 2756
spec 5725 591 5732
spec 5648 584 5733
spec 5549 267 5734
mp 5495 5735 2756
mp 5347 5736 2756
mp 4932 5467 5737
mp 4891 5738 2756
mp 755 2756 2756
intro 5740
intro 5741
mp 2808 2756 5742
intro 5743
dne 5744
mp 755 5739 5745
imp 569 1216
all 5747
imp 5748 1878
spec 1889 5 2756
spec 5749 267 5750
+ 1668 69
= 5752 2070
imp 5753 89
all 5754
imp 5755 89
imp 5756 89
all 5757
imp 5758 89
imp 5759 5748
spec 2080 1 2756
spec 2079 5 5761
spec 5760 267 5762
mp 2806 2756 2756
intro 5764
intro 5765
mp 2808 2756 5766
intro 5767
dne 5768
mp 2803 2756 2756
intro 5770
intro 5771
mp 2805 5769 5772
intro 5773
dne 5774
mp 2803 5763 5775
mp 3939 5751 5776
mp 2087 5746 5777
+ 584 2908
= 2907 5779
imp 5780 89
all 5781
imp 5782 89
imp 5783 89
all 5784
imp 5785 89
imp 5786 89
imp 4749 5787
imp 5788 89
imp 5789 89
imp 2905 5790
imp 5791 89
imp 5792 89
all 5793
imp 5794 89
imp 5795 89
all 5796
imp 5797 89
+ 591 4690
= 4689 5799
imp 5800 89
all 5801
imp 5802 89
imp 5803 89
all 5804
imp 5805 89
imp 5806 89
imp 5007 5807
imp 5808 89
imp 5809 89
imp 4416 5810
imp 5811 89
imp 5812 89
all 5813
imp 5814 89
imp 5815 89
all 5816
imp 5817 89
imp 935 4285
all 5819
all 5820
imp 5821 1985
imp 5822 89
imp 5823 89
imp 247 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
all 5833
imp 5007 89
all 5835
imp 5836 89
spec 907 267 2756
spec 5837 5 5838
+ 762 5243
= 5242 5840
imp 5841 89
all 5842
imp 5843 89
imp 5844 89
all 5845
imp 5846 89
imp 5847 89
imp 5136 5848
imp 5849 89
imp 5850 89
imp 4451 5851
imp 5852 89
imp 5853 89
all 5854
imp 5855 89
imp 5856 89
all 5857
imp 5858 89
= 634 2293
imp 5860 89
all 5861
imp 5862 89
imp 1081 4993
all 5864
all 5865
imp 5866 1334
imp 5867 89
imp 5868 89
imp 247 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
all 5875
imp 5876 89
imp 5877 5807
imp 5878 89
imp 5879 89
imp 5863 5880
imp 5881 89
imp 5882 89
all 5883
imp 5884 89
spec 5857 17 2756
= 737 795
imp 5887 89
all 5888
imp 5889 89
imp 5832 5787
imp 5891 89
imp 5892 89
imp 5890 5893
imp 5894 89
spec 5883 1 2756
+ 4086 1
= 5897 795
imp 5898 89
all 5899
imp 5900 89
= 737 4086
imp 5902 89
all 5903
imp 5904 89
= 634 4137
imp 5906 89
all 5907
imp 5908 89
+ 4137 1
= 5910 5
imp 5911 89
all 5912
imp 5913 89
= 634 5
imp 5915 89
all 5916
imp 5917 89
imp 5914 5918
imp 5909 5919
= 2946 17
imp 5921 89
all 5922
imp 5923 89
= 2946 5
imp 5925 89
all 5926
imp 5927 89
imp 123 5928
imp 5924 5929
all 5930
spec 140 183 2756
spec 5931 4145 5932
spec 5920 762 5933
mp 5905 5934 2756
s 4206
+ 5936 1
= 5937 5215
imp 5938 89
all 5939
imp 5940 89
+ 5220 4206
= 17 5942
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
imp 5941 5947
imp 5948 89
imp 5949 89
imp 5213 5950
imp 5951 89
imp 5952 89
imp 1077 5953
imp 5954 89
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
all 5959
imp 5960 89
= 59 5401
imp 5962 89
all 5963
imp 5964 89
imp 5965 1086
all 5966
imp 5967 1102
imp 5967 89
imp 5969 1116
imp 5970 89
imp 5968 5971
imp 5972 89
imp 266 5973
imp 5553 5974
all 5975
all 5976
= 737 5558
imp 5978 89
all 5979
imp 5980 89
+ 5563 127
= 17 5982
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
imp 5981 5987
imp 5988 89
imp 5989 89
imp 5977 5990
imp 5991 89
imp 5992 89
imp 1077 5993
imp 5994 89
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
all 5999
imp 6000 89
= 8 2293
imp 6002 89
all 6003
imp 6004 89
imp 6001 6005
spec 2373 762 2756
spec 6006 4145 6007
= 184 5402
imp 6009 89
all 6010
imp 6011 89
imp 6012 5666
all 6013
all 6014
+ 3046 1
s 4483
* 6017 5
s 6018
= 6016 6019
imp 6020 89
all 6021
imp 6022 89
* 1 6019
+ 6024 3045
= 17 6025
imp 6026 89
all 6027
imp 6028 89
imp 6029 89
imp 6023 6030
imp 6031 89
imp 6032 89
imp 6015 6033
imp 6034 89
imp 6035 89
imp 247 6036
imp 6037 89
imp 6038 89
all 6039
imp 6040 89
imp 6041 89
all 6042
imp 6043 89
= 184 5401
imp 6045 89
all 6046
imp 6047 89
imp 6048 5666
all 6049
all 6050
+ 3141 1
* 4483 5
s 6053
= 6052 6054
imp 6055 89
all 6056
imp 6057 89
* 1 6054
+ 6059 3140
= 17 6060
imp 6061 89
all 6062
imp 6063 89
imp 6064 89
imp 6058 6065
imp 6066 89
imp 6067 89
imp 6051 6068
imp 6069 89
imp 6070 89
imp 247 6071
imp 6072 89
imp 6073 89
all 6074
imp 6075 89
imp 6076 89
all 6077
imp 6078 89
= 184 5649
imp 6080 89
all 6081
imp 6082 89
v n17
s 6084
* 5 6085
s 6086
+ 6087 1
= 6088 273
imp 6089 89
all 6090
imp 6091 89
+ 278 6086
= 142 6093
imp 6094 89
all 6095
imp 6096 89
imp 6097 89
imp 6092 6098
imp 6099 89
imp 266 6100
imp 6083 6101
all 6102
all 6103
+ 4483 1
* 5352 5
s 6106
= 6105 6107
imp 6108 89
all 6109
imp 6110 89
* 1 6107
+ 6112 4136
= 17 6113
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
imp 6111 6118
imp 6119 89
imp 6120 89
imp 6104 6121
imp 6122 89
imp 6123 89
imp 247 6124
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
= 184 5650
imp 6133 89
all 6134
imp 6135 89
imp 6136 6101
all 6137
all 6138
s 5352
* 6140 5
s 6141
= 737 6142
imp 6143 89
all 6144
imp 6145 89
* 1 6142
+ 6147 127
= 17 6148
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
imp 6146 6153
imp 6154 89
imp 6155 89
imp 6139 6156
imp 6157 89
imp 6158 89
imp 247 6159
imp 6160 89
imp 6161 89
all 6162
imp 6163 89
imp 6164 89
all 6165
imp 6166 89
* 4136 5401
s 6168
+ 6169 1
= 6170 1286
imp 6171 89
all 6172
imp 6173 89
+ 1291 6168
= 17 6175
imp 6176 89
all 6177
imp 6178 89
imp 6179 89
imp 6174 6180
imp 6181 89
imp 6182 89
imp 1282 6183
imp 6184 89
imp 6185 89
imp 1077 6186
imp 6187 89
imp 6188 89
all 6189
imp 6190 89
imp 6191 89
all 6192
imp 6193 89
imp 6167 6194
imp 6132 6195
= 184 6084
imp 6197 89
all 6198
imp 6199 89
v n18
s 6201
* 5 6202
s 6203
+ 6204 1
= 6205 273
imp 6206 89
all 6207
imp 6208 89
+ 278 6203
= 142 6210
imp 6211 89
all 6212
imp 6213 89
imp 6214 89
imp 6209 6215
imp 6216 89
imp 266 6217
imp 6200 6218
all 6219
all 6220
* 5402 5
s 6222
= 634 6223
imp 6224 89
all 6225
imp 6226 89
* 1 6223
+ 6228 142
= 17 6229
imp 6230 89
all 6231
imp 6232 89
imp 6233 89
imp 6227 6234
imp 6235 89
imp 6236 89
imp 6221 6237
imp 6238 89
imp 6239 89
imp 247 6240
imp 6241 89
imp 6242 89
all 6243
imp 6244 89
imp 6245 89
all 6246
imp 6247 89
= 184 6085
imp 6249 89
all 6250
imp 6251 89
imp 6252 6218
all 6253
all 6254
s 5402
* 6256 5
s 6257
= 737 6258
imp 6259 89
all 6260
imp 6261 89
* 1 6258
+ 6263 127
= 17 6264
imp 6265 89
all 6266
imp 6267 89
imp 6268 89
imp 6262 6269
imp 6270 89
imp 6271 89
imp 6255 6272
imp 6273 89
imp 6274 89
imp 247 6275
imp 6276 89
imp 6277 89
all 6278
imp 6279 89
imp 6280 89
all 6281
imp 6282 89
* 142 5649
s 6284
+ 6285 1
= 6286 1286
imp 6287 89
all 6288
imp 6289 89
+ 1291 6284
= 17 6291
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
imp 6290 6296
imp 6297 89
imp 6298 89
imp 1282 6299
imp 6300 89
imp 6301 89
imp 1077 6302
imp 6303 89
imp 6304 89
all 6305
imp 6306 89
imp 6307 89
all 6308
imp 6309 89
imp 6283 6310
imp 6248 6311
all 6312
v n19
s 6314
* 5 6315
s 6316
+ 6317 1
= 6318 273
imp 6319 89
all 6320
imp 6321 89
+ 278 6316
= 142 6323
imp 6324 89
all 6325
imp 6326 89
imp 6327 89
imp 6322 6328
imp 6329 89
imp 266 6330
imp 935 6331
all 6332
all 6333
imp 6334 971
imp 6335 89
imp 6336 89
imp 247 6337
imp 6338 89
imp 6339 89
all 6340
imp 6341 89
imp 6342 89
all 6343
imp 6344 89
imp 987 6331
all 6346
all 6347
imp 6348 1007
imp 6349 89
imp 6350 89
imp 247 6351
imp 6352 89
imp 6353 89
all 6354
imp 6355 89
imp 6356 89
all 6357
imp 6358 89
* 142 6084
s 6360
+ 6361 1
= 6362 1286
imp 6363 89
all 6364
imp 6365 89
+ 1291 6360
= 17 6367
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
imp 6366 6372
imp 6373 89
imp 6374 89
imp 1282 6375
imp 6376 89
imp 6377 89
imp 1077 6378
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
imp 6383 89
all 6384
imp 6385 89
imp 6359 6386
imp 6345 6387
all 6388
all 6389
= 232 3141
imp 6391 89
all 6392
imp 6393 89
= 59 4483
imp 6395 89
all 6396
imp 6397 89
= 1 3141
imp 918 6399
imp 6398 6400
all 6401
imp 6402 89
imp 6394 6403
imp 6404 89
spec 2060 3045 2756
mp 1065 6406 2756
mp 1251 6407 2756
mp 1318 6408 2756
mp 1390 6409 2756
mp 6405 6410 2756
spec 6390 2293 6411
spec 6313 795 6412
spec 6196 762 6413
mp 6079 6414 2756
mp 6044 6415 2756
mp 5961 6008 6416
mp 5901 5935 6417
mp 5890 2756 6418
mp 5832 2756 2756
+ 127 2906
= 6421 5779
imp 6422 89
all 6423
imp 6424 89
imp 6425 89
all 6426
imp 6427 89
+ 127 2908
= 2907 6429
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
all 6434
imp 6435 89
+ 127 4688
= 6437 5160
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
all 6442
imp 6443 89
+ 142 4688
+ 17 4690
= 6445 6446
imp 6447 89
all 6448
imp 6449 89
imp 6450 89
all 6451
imp 6452 89
= 6437 6446
imp 6454 89
all 6455
imp 6456 89
imp 6457 89
all 6458
imp 6459 89
imp 6453 6460
imp 6444 6461
+ 142 5241
+ 127 5243
= 6463 6464
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
+ 127 5241
+ 17 5243
= 6472 6473
imp 6474 89
all 6475
imp 6476 89
imp 6477 89
all 6478
imp 6479 89
= 6463 6473
imp 6481 89
all 6482
imp 6483 89
imp 6484 89
all 6485
imp 6486 89
imp 6480 6487
imp 6471 6488
all 6489
* 4136 5
+ 142 6491
* 4136 1
+ 127 6493
= 6492 6494
imp 6495 89
all 6496
imp 6497 89
imp 6498 89
all 6499
imp 6500 89
+ 127 6491
+ 17 6493
= 6502 6503
imp 6504 89
all 6505
imp 6506 89
imp 6507 89
all 6508
imp 6509 89
= 6492 6503
imp 6511 89
all 6512
imp 6513 89
imp 6514 89
all 6515
imp 6516 89
imp 6510 6517
imp 6501 6518
all 6519
all 6520
spec 1574 762 2756
spec 6521 1 6522
spec 6490 5 6523
spec 6462 142 6524
imp 935 4993
all 6526
all 6527
imp 6528 971
imp 6529 89
imp 6530 89
imp 247 6531
imp 6532 89
imp 6533 89
all 6534
imp 6535 89
imp 6536 89
all 6537
imp 6538 89
imp 5866 1140
imp 6540 89
imp 6541 89
imp 247 6542
imp 6543 89
imp 6544 89
all 6545
imp 6546 89
imp 6547 89
all 6548
imp 6549 89
imp 1081 5122
all 6551
all 6552
imp 6553 1334
imp 6554 89
imp 6555 89
imp 247 6556
imp 6557 89
imp 6558 89
all 6559
imp 6560 89
imp 6561 89
all 6562
imp 6563 89
imp 6564 6460
imp 6550 6565
imp 2905 5122
all 6567
all 6568
imp 6569 3652
imp 6570 89
imp 6571 89
imp 247 6572
imp 6573 89
imp 6574 89
all 6575
imp 6576 89
imp 6577 89
all 6578
imp 6579 89
* 5 4205
s 6581
+ 6582 1
= 6583 273
imp 6584 89
all 6585
imp 6586 89
+ 278 6581
= 142 6588
imp 6589 89
all 6590
imp 6591 89
imp 6592 89
imp 6587 6593
imp 6594 89
imp 266 6595
imp 2905 6596
all 6597
all 6598
= 737 3638
imp 6600 89
all 6601
imp 6602 89
+ 3643 127
= 17 6604
imp 6605 89
all 6606
imp 6607 89
imp 6608 89
imp 6603 6609
imp 6610 89
imp 6611 89
imp 6599 6612
imp 6613 89
imp 6614 89
imp 247 6615
imp 6616 89
imp 6617 89
all 6618
imp 6619 89
imp 6620 89
all 6621
imp 6622 89
imp 6623 6480
imp 6580 6624
all 6625
imp 935 6596
all 6627
all 6628
imp 6629 971
imp 6630 89
imp 6631 89
imp 247 6632
imp 6633 89
imp 6634 89
all 6635
imp 6636 89
imp 6637 89
all 6638
imp 6639 89
* 5 5401
s 6641
+ 6642 1
= 6643 273
imp 6644 89
all 6645
imp 6646 89
+ 278 6641
= 142 6648
imp 6649 89
all 6650
imp 6651 89
imp 6652 89
imp 6647 6653
imp 6654 89
imp 266 6655
imp 935 6656
all 6657
all 6658
imp 6659 1985
imp 6660 89
imp 6661 89
imp 247 6662
imp 6663 89
imp 6664 89
all 6665
imp 6666 89
imp 6667 89
all 6668
imp 6669 89
imp 6670 6510
imp 6640 6671
all 6672
all 6673
+ 762 2906
+ 795 2908
= 6675 6676
imp 6677 89
all 6678
imp 6679 89
imp 6680 89
all 6681
imp 6682 89
+ 795 4688
= 6684 6446
imp 6685 89
all 6686
imp 6687 89
imp 6688 89
all 6689
imp 6690 89
imp 6659 971
imp 6692 89
imp 6693 89
imp 247 6694
imp 6695 89
imp 6696 89
all 6697
imp 6698 89
imp 6699 89
all 6700
imp 6701 89
* 4205 5
+ 127 6703
* 4205 1
+ 17 6705
= 6704 6706
imp 6707 89
all 6708
imp 6709 89
imp 6710 89
all 6711
imp 6712 89
imp 1996 6713
imp 6702 6714
all 6715
all 6716
all 6717
imp 6691 6718
* 5401 5
+ 127 6720
* 5401 1
+ 17 6722
= 6721 6723
imp 6724 89
all 6725
imp 6726 89
imp 6727 89
all 6728
imp 6729 89
imp 1996 6730
imp 2433 6731
all 6732
all 6733
all 6734
imp 6480 6735
all 6736
spec 2450 762 2756
spec 6737 584 6738
spec 6719 591 6739
= 762 0
= 584 591
imp 6741 6742
= 4420 795
imp 6744 89
all 6745
imp 6746 89
+ 2812 591
= 6748 762
imp 6749 89
all 6750
imp 6751 89
imp 6752 89
imp 6747 6753
imp 6754 89
imp 5193 6755
imp 6756 89
imp 6743 6757
imp 6758 89
= 795 0
= 1 762
imp 6760 6761
= 304 2293
imp 6763 89
all 6764
imp 6765 89
= 7 2293
imp 6767 89
all 6768
imp 6769 89
+ 2908 5
= 6771 795
imp 6772 89
all 6773
imp 6774 89
imp 6775 89
imp 6770 6776
imp 6777 89
imp 6766 6778
imp 6779 89
imp 6762 6780
imp 6781 89
+ 2293 4690
= 4689 6783
imp 6784 89
all 6785
imp 6786 89
imp 6787 89
all 6788
imp 6789 89
imp 6782 6790
= 1 795
imp 1433 6792
= 1436 2293
imp 6794 89
all 6795
imp 6796 89
imp 6797 89
imp 451 6798
imp 6799 89
imp 313 6800
imp 6801 89
imp 6793 6802
imp 6803 89
+ 3045 326
= 1533 6805
imp 6806 89
all 6807
imp 6808 89
imp 6809 89
all 6810
imp 6811 89
imp 6804 6812
all 6813
spec 1719 591 2756
spec 6814 762 6815
spec 6791 584 6816
mp 6759 6817 2756
mp 6683 6740 6818
spec 6674 17 6819
spec 6626 1 6820
spec 6566 5 6821
mp 5832 6822 2756
mp 6539 6823 2756
mp 6436 6525 6824
mp 6428 6825 2756
mp 5786 6420 6826
intro 6827
mp 5892 6419 6828
intro 6829
mp 5895 5896 6830
intro 6831
mp 5885 5886 6832
intro 6833
mp 5859 2756 6834
intro 6835
gen 6836
mp 5834 5839 6837
intro 6838
dne 6839
intro 6840
mp 2820 2756 2756
intro 6842
intro 6843
mp 4859 2756 6844
intro 6845
dne 6846
mp 2820 6841 6847
intro 6848
mp 4749 2756 2756
intro 6850
intro 6851
mp 4859 2756 6852
intro 6853
dne 6854
mp 4749 6849 6855
intro 6856
mp 4860 2756 2756
intro 6858
intro 6859
mp 4862 2756 6860
intro 6861
dne 6862
mp 4860 6857 6863
intro 6864
mp 4858 2756 2756
intro 6866
intro 6867
mp 4862 2756 6868
intro 6869
dne 6870
mp 4858 6865 6871
intro 6872
mp 4863 6873 2756
mp 5818 2756 6874
intro 6875
gen 6876
mp 4865 2756 6877
intro 6878
dne 6879
mp 5798 2756 6880
intro 6881
gen 6882
mp 4868 5778 6883
intro 6884
dne 6885
intro 6886
gen 6887
gen 6888
mp 2835 4854 6889
intro 6890
mp 2838 4771 6891
intro 6892
mp 4769 4770 6893
intro 6894
intro 6895
mp 2785 2756 2756
intro 6897
intro 6898
mp 2787 2756 6899
intro 6900
dne 6901
mp 2785 6896 6902
intro 6903
intro 4849
intro 6905
mp 2787 2756 6906
intro 6907
dne 6908
mp 1215 6904 6909
intro 6910
mp 2788 6911 2756
mp 4722 2756 6912
intro 6913
gen 6914
mp 3820 4669 6915
intro 6916
dne 6917
mp 2940 2756 6918
intro 6919
gen 6920
mp 3817 3819 6921
intro 6922
dne 6923
mp 2844 2756 6924
intro 6925
gen 6926
mp 1056 3803 6927
intro 6928
dne 6929
intro 6930
intro 6931
intro 6932
intro 6933
intro 6934
intro 6935
intro 6936
intro 6937
gen 6938
gen 6939
gen 6940
gen 6941
mp 2557 3562 6942
intro 6943
imp 987 1167
all 6945
all 6946
= 634 993
imp 6948 89
all 6949
imp 6950 89
+ 998 142
= 17 6952
imp 6953 89
all 6954
imp 6955 89
imp 6956 89
imp 6951 6957
imp 6958 89
imp 6959 89
imp 6947 6960
imp 6961 89
imp 6962 89
imp 247 6963
imp 6964 89
imp 6965 89
all 6966
imp 6967 89
imp 6968 89
all 6969
imp 6970 89
imp 987 1366
all 6972
all 6973
imp 6974 1007
imp 6975 89
imp 6976 89
imp 247 6977
imp 6978 89
imp 6979 89
all 6980
imp 6981 89
imp 6982 89
all 6983
imp 6984 89
imp 6985 2442
imp 6971 6986
all 6987
all 6988
imp 2446 6989
all 6990
imp 251 1366
all 6992
all 6993
= 634 234
imp 6995 89
all 6996
imp 6997 89
+ 239 142
= 17 6999
imp 7000 89
all 7001
imp 7002 89
imp 7003 89
imp 6998 7004
imp 7005 89
imp 7006 89
imp 6994 7007
imp 7008 89
imp 7009 89
imp 247 7010
imp 7011 89
imp 7012 89
all 7013
imp 7014 89
imp 7015 89
all 7016
imp 7017 89
imp 251 845
all 7019
all 7020
imp 7021 1931
imp 7022 89
imp 7023 89
imp 247 7024
imp 7025 89
imp 7026 89
all 7027
imp 7028 89
imp 7029 89
all 7030
imp 7031 89
imp 7032 2403
imp 7018 7033
all 7034
all 7035
ind 2446
+ 142 1182
= 7038 2435
imp 7039 89
all 7040
imp 7041 89
imp 7042 89
all 7043
imp 7044 89
imp 6994 1931
imp 7046 89
imp 7047 89
imp 247 7048
imp 7049 89
imp 7050 89
all 7051
imp 7052 89
imp 7053 89
all 7054
imp 7055 89
imp 7056 917
spec 1944 17 2756
spec 7057 1 7058
mp 7032 7059 2756
subst 2277 1 51 7060 3313
imp 251 1167
all 7062
all 7063
imp 7064 1931
imp 7065 89
imp 7066 89
imp 247 7067
imp 7068 89
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
all 7073
imp 7074 89
imp 7075 917
spec 1944 127 2756
spec 7076 5 7077
mp 7018 7078 2756
refl 5
law 7080
subst 1434 5 51 7079 7081
= 1183 2435
imp 7083 89
all 7084
imp 7085 89
imp 7086 89
all 7087
imp 7088 89
spec 2383 142 2756
spec 7089 51 7090
subst 1192 51 5 7082 7091
subst 7045 51 1 7061 7092
intro 7093
intro 7094
gen 7095
gen 7096
mp 7036 7037 7097
imp 1081 2497
all 7099
all 7100
imp 7101 1334
imp 7102 89
imp 7103 89
imp 247 7104
imp 7105 89
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
all 7110
imp 7111 89
* 1 267
= 17 7113
imp 7114 89
imp 7112 7115
imp 7116 89
imp 7117 89
all 7118
imp 3080 2497
all 7120
all 7121
imp 7122 3100
imp 7123 89
imp 7124 89
imp 247 7125
imp 7126 89
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
all 7131
imp 7132 89
imp 2905 4285
all 7134
all 7135
imp 7136 6612
imp 7137 89
imp 7138 89
imp 247 7139
imp 7140 89
imp 7141 89
all 7142
imp 7143 89
imp 7144 89
all 7145
imp 7146 89
* 1 584
= 5 7148
imp 7149 89
imp 7147 7150
imp 7151 89
imp 7152 89
all 7153
imp 7154 89
imp 7133 7155
imp 865 4285
all 7157
all 7158
imp 7159 1958
imp 7160 89
imp 7161 89
imp 247 7162
imp 7163 89
imp 7164 89
all 7165
imp 7166 89
imp 7167 89
all 7168
imp 7169 89
imp 6528 1985
imp 7171 89
imp 7172 89
imp 247 7173
imp 7174 89
imp 7175 89
all 7176
imp 7177 89
imp 7178 89
all 7179
imp 7180 89
* 1 591
= 5 7182
imp 7183 89
imp 7181 7184
imp 7185 89
imp 7186 89
all 7187
imp 7188 89
imp 7170 7189
all 7190
spec 2007 142 2756
spec 7191 17 7192
spec 7156 5 7193
mp 6971 7194 2756
+ 142 2512
+ 127 1747
= 7196 7197
imp 7198 89
all 7199
imp 7200 89
imp 7201 89
all 7202
imp 7203 89
imp 2905 2497
all 7205
all 7206
imp 7207 6612
imp 7208 89
imp 7209 89
imp 247 7210
imp 7211 89
imp 7212 89
all 7213
imp 7214 89
imp 7215 89
all 7216
imp 7217 89
imp 7218 7115
imp 7219 89
imp 7220 89
all 7221
imp 3080 1167
all 7223
all 7224
= 634 3086
imp 7226 89
all 7227
imp 7228 89
+ 3091 142
= 17 7230
imp 7231 89
all 7232
imp 7233 89
imp 7234 89
imp 7229 7235
imp 7236 89
imp 7237 89
imp 7225 7238
imp 7239 89
imp 7240 89
imp 247 7241
imp 7242 89
imp 7243 89
all 7244
imp 7245 89
imp 7246 89
all 7247
imp 7248 89
imp 3667 2497
all 7250
all 7251
imp 7252 3687
imp 7253 89
imp 7254 89
imp 247 7255
imp 7256 89
imp 7257 89
all 7258
imp 7259 89
imp 7260 89
all 7261
imp 7262 89
imp 4416 4285
all 7264
all 7265
= 737 4422
imp 7267 89
all 7268
imp 7269 89
+ 4427 127
= 17 7271
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
imp 7270 7276
imp 7277 89
imp 7278 89
imp 7266 7279
imp 7280 89
imp 7281 89
imp 247 7282
imp 7283 89
imp 7284 89
all 7285
imp 7286 89
imp 7287 89
all 7288
imp 7289 89
imp 7290 7150
imp 7291 89
imp 7292 89
all 7293
imp 7294 89
imp 7263 7295
spec 7191 127 7192
spec 7296 5 7297
mp 7249 7298 2756
+ 267 2810
+ 142 2812
= 7300 7301
imp 7302 89
all 7303
imp 7304 89
imp 7305 89
all 7306
imp 7307 89
+ 584 2906
+ 17 2908
= 7309 7310
imp 7311 89
all 7312
imp 7313 89
imp 7314 89
all 7315
imp 7316 89
subst 1414 17 7113 2756 2942
+ 3759 2908
= 2907 7319
imp 7320 89
all 7321
imp 7322 89
imp 7323 89
all 7324
imp 7325 89
refl 127
law 7327
subst 4023 127 1900 2756 7328
+ 762 2810
+ 591 2812
= 7330 7331
imp 7332 89
all 7333
imp 7334 89
imp 7335 89
all 7336
imp 7337 89
+ 127 2810
+ 17 2812
= 7339 7340
imp 7341 89
all 7342
imp 7343 89
imp 7344 89
all 7345
imp 7346 89
+ 142 2906
= 7348 6429
imp 7349 89
all 7350
imp 7351 89
imp 7352 89
all 7353
imp 7354 89
+ 795 2906
= 7356 7310
imp 7357 89
all 7358
imp 7359 89
imp 7360 89
all 7361
imp 7362 89
+ 3764 2906
+ 421 2908
= 7364 7365
imp 7366 89
all 7367
imp 7368 89
imp 7369 89
all 7370
imp 7371 89
imp 7363 7372
imp 7355 7373
+ 267 4688
= 7375 5160
imp 7376 89
all 7377
imp 7378 89
imp 7379 89
all 7380
imp 7381 89
+ 1754 4688
+ 161 4690
= 7383 7384
imp 7385 89
all 7386
imp 7387 89
imp 7388 89
all 7389
imp 7390 89
imp 6460 7391
imp 7382 7392
all 7393
+ 584 5241
= 7395 5273
imp 7396 89
all 7397
imp 7398 89
imp 7399 89
all 7400
imp 7401 89
+ 1775 5241
+ 161 5243
= 7403 7404
imp 7405 89
all 7406
imp 7407 89
imp 7408 89
all 7409
imp 7410 89
imp 6480 7411
imp 7402 7412
all 7413
all 7414
+ 267 6491
+ 142 6493
= 7416 7417
imp 7418 89
all 7419
imp 7420 89
imp 7421 89
all 7422
imp 7423 89
+ 1754 6491
+ 161 6493
= 7425 7426
imp 7427 89
all 7428
imp 7429 89
imp 7430 89
all 7431
imp 7432 89
imp 6510 7433
imp 7424 7434
all 7435
all 7436
all 7437
spec 2418 591 2756
spec 7438 5 7439
spec 7415 1 7440
spec 7394 584 7441
spec 7374 267 7442
imp 7136 3652
imp 7444 89
imp 7445 89
imp 247 7446
imp 7447 89
imp 7448 89
all 7449
imp 7450 89
imp 7451 89
all 7452
imp 7453 89
imp 4416 4993
all 7455
all 7456
= 2946 4422
imp 7458 89
all 7459
imp 7460 89
+ 4427 267
= 17 7462
imp 7463 89
all 7464
imp 7465 89
imp 7466 89
imp 7461 7467
imp 7468 89
imp 7469 89
imp 7457 7470
imp 7471 89
imp 7472 89
imp 247 7473
imp 7474 89
imp 7475 89
all 7476
imp 7477 89
imp 7478 89
all 7479
imp 7480 89
= 7348 7310
imp 7482 89
all 7483
imp 7484 89
imp 7485 89
all 7486
imp 7487 89
imp 7290 7488
imp 7481 7489
imp 4451 5122
all 7491
all 7492
= 634 4456
imp 7494 89
all 7495
imp 7496 89
+ 4461 142
= 17 7498
imp 7499 89
all 7500
imp 7501 89
imp 7502 89
imp 7497 7503
imp 7504 89
imp 7505 89
imp 7493 7506
imp 7507 89
imp 7508 89
imp 247 7509
imp 7510 89
imp 7511 89
all 7512
imp 7513 89
imp 7514 89
all 7515
imp 7516 89
imp 4451 4993
all 7518
all 7519
imp 7520 4470
imp 7521 89
imp 7522 89
imp 247 7523
imp 7524 89
imp 7525 89
all 7526
imp 7527 89
imp 7528 89
all 7529
imp 7530 89
imp 7531 6460
imp 7517 7532
all 7533
spec 7534 5 2756
spec 7490 1 7535
mp 7454 7536 2756
mp 7218 7537 2756
mp 7347 7443 7538
mp 7338 7539 2756
subst 7326 1900 127 7329 7540
subst 7317 7113 17 7318 7541
intro 7542
mp 7114 2756 2756
intro 7544
intro 7545
mp 7219 2756 7546
intro 7547
dne 7548
mp 7114 7543 7549
intro 7550
mp 7218 2756 2756
intro 7552
intro 7553
mp 7219 2756 7554
intro 7555
dne 7556
mp 7218 7551 7557
intro 7558
mp 7220 7559 2756
mp 7308 2756 7560
intro 7561
gen 7562
mp 7222 7299 7563
intro 7564
dne 7565
intro 7566
mp 7116 2756 7546
intro 7568
dne 7569
mp 7114 7567 7570
intro 7571
mp 7112 2756 2756
intro 7573
intro 7574
mp 7116 2756 7575
intro 7576
dne 7577
mp 7112 7572 7578
intro 7579
mp 7117 7580 2756
mp 7204 2756 7581
intro 7582
gen 7583
mp 7119 7195 7584
intro 7585
dne 7586
intro 7587
intro 7588
gen 7589
gen 7590
intro 7591
gen 7592
mp 6991 7098 7593
intro 7594
gen 7595
gen 7596
gen 7597
mp 2451 6944 7598
intro 7599
+ 1668 1778
= 7601 2405
imp 7602 89
all 7603
imp 7604 89
imp 7605 89
all 7606
imp 7607 89
+ 1668 2386
= 2404 7609
imp 7610 89
all 7611
imp 7612 89
imp 7613 89
all 7614
imp 7615 89
* 584 142
+ 7617 1182
* 267 142
+ 7619 1184
= 7618 7620
imp 7621 89
all 7622
imp 7623 89
imp 7624 89
all 7625
imp 7626 89
+ 7619 1182
= 7628 2435
imp 7629 89
all 7630
imp 7631 89
imp 7632 89
all 7633
imp 7634 89
= 7618 2435
imp 7636 89
all 7637
imp 7638 89
imp 7639 89
all 7640
imp 7641 89
imp 7635 7642
imp 7627 7643
* 591 267
+ 7645 2512
= 7646 7197
imp 7647 89
all 7648
imp 7649 89
imp 7650 89
all 7651
imp 7652 89
+ 127 2512
+ 17 1747
= 7654 7655
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
all 7660
imp 7661 89
= 7646 7655
imp 7663 89
all 7664
imp 7665 89
imp 7666 89
all 7667
imp 7668 89
imp 7662 7669
imp 7653 7670
all 7671
+ 142 2810
+ 127 2812
= 7673 7674
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
all 7679
imp 7680 89
= 7673 7340
imp 7682 89
all 7683
imp 7684 89
imp 7685 89
all 7686
imp 7687 89
imp 7347 7688
imp 7681 7689
all 7690
all 7691
spec 1574 142 2756
spec 7692 163 7693
spec 7672 69 7694
spec 7644 70 7695
+ 584 1182
+ 267 1184
= 7697 7698
imp 7699 89
all 7700
imp 7701 89
imp 7702 89
all 7703
imp 7704 89
+ 1849 1182
+ 1776 1184
= 7706 7707
imp 7708 89
all 7709
imp 7710 89
imp 7711 89
all 7712
imp 7713 89
imp 7705 7714
+ 591 2512
= 7716 7197
imp 7717 89
all 7718
imp 7719 89
imp 7720 89
all 7721
imp 7722 89
* 591 17
+ 7724 2512
+ 421 1747
= 7725 7726
imp 7727 89
all 7728
imp 7729 89
imp 7730 89
all 7731
imp 7732 89
imp 7723 7733
all 7734
+ 161 2810
+ 421 2812
= 7736 7737
imp 7738 89
all 7739
imp 7740 89
imp 7741 89
all 7742
imp 7743 89
imp 7681 7744
all 7745
all 7746
spec 1847 142 2756
spec 7747 127 7748
spec 7735 17 7749
spec 7715 5 7750
mp 2394 7751 2756
mp 7616 7696 7752
= 7038 3891
imp 7754 89
all 7755
imp 7756 89
imp 7757 89
all 7758
imp 7759 89
+ 1819 1182
+ 1821 1184
= 7761 7762
imp 7763 89
all 7764
imp 7765 89
imp 7766 89
all 7767
imp 7768 89
imp 7760 7769
+ 267 2512
= 7771 7197
imp 7772 89
all 7773
imp 7774 89
imp 7775 89
all 7776
imp 7777 89
* 17 267
+ 7779 2512
+ 1821 1747
= 7780 7781
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
all 7786
imp 7787 89
imp 7778 7788
all 7789
+ 1819 2810
+ 1821 2812
= 7791 7792
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
all 7797
imp 7798 89
imp 7681 7799
all 7800
all 7801
spec 1833 142 2756
spec 7802 5 7803
spec 7790 1 7804
spec 7770 17 7805
mp 2403 7806 2756
mp 7608 7753 7807
intro 7808
intro 7809
gen 7810
gen 7811
gen 7812
gen 7813
gen 7814
mp 2419 7600 7815
intro 7816
* 17 0
+ 5 7818
+ 5 70
= 7819 7820
imp 7821 89
all 7822
imp 7823 89
spec 2380 0 2756
+ 1 3352
= 7826 7826
spec 7822 0 2756
refl 7826
law 7829
mp 7827 7828 7830
intro 7831
mp 7824 7825 7832
intro 7833
gen 7834
gen 7835
mp 2384 7817 7836
intro 7837
imp 935 2124
all 7839
all 7840
imp 7841 1985
imp 7842 89
imp 7843 89
imp 1077 7844
imp 7845 89
imp 7846 89
all 7847
imp 7848 89
imp 7849 89
all 7850
imp 7851 89
imp 7852 352
imp 755 1121
all 7854
all 7855
imp 7856 849
imp 7857 89
imp 7858 89
imp 1077 7859
imp 7860 89
imp 7861 89
all 7862
imp 7863 89
imp 7864 89
all 7865
imp 7866 89
imp 7867 219
all 7868
spec 2356 5 2756
spec 7869 5 7870
spec 7853 1 7871
mp 2371 7872 2756
intro 7873
gen 7874
gen 7875
mp 2374 7838 7876
intro 7877
= 25 17
imp 7879 89
all 7880
imp 7881 89
imp 123 123
imp 7882 7883
spec 140 1 2756
spec 139 1 7885
spec 7884 5 7886
= 1 1
spec 125 1 2756
spec 124 1 7889
mp 7888 7890 3313
mp 107 7887 7891
+ 0 17
+ 7893 1
= 7894 17
imp 7895 89
all 7896
imp 7897 89
= 8 7893
imp 7899 89
all 7900
imp 7901 89
+ 0 127
= 25 7903
imp 7904 89
all 7905
imp 7906 89
+ 7903 1
= 7908 5
imp 7909 89
all 7910
imp 7911 89
imp 7912 123
imp 7907 7913
+ 0 5
spec 139 7915 7885
spec 7914 5 7916
imp 7902 89
imp 112 7918
+ 0 584
= 184 7920
imp 7921 89
all 7922
imp 7923 89
imp 7924 2124
all 7925
all 7926
+ 0 142
s 7928
* 7929 5
s 7930
= 737 7931
imp 7932 89
all 7933
imp 7934 89
* 1 7931
+ 7936 127
= 17 7937
imp 7938 89
all 7939
imp 7940 89
imp 7941 89
imp 7935 7942
imp 7943 89
imp 7944 89
imp 7927 7945
imp 7946 89
imp 7947 89
imp 1077 7948
imp 7949 89
imp 7950 89
all 7951
imp 7952 89
imp 7953 89
all 7954
imp 7955 89
+ 0 591
= 184 7957
imp 7958 89
all 7959
imp 7960 89
imp 7961 1121
all 7962
all 7963
+ 0 267
s 7965
* 7966 5
s 7967
= 737 7968
imp 7969 89
all 7970
imp 7971 89
* 1 7968
+ 7973 127
= 17 7974
imp 7975 89
all 7976
imp 7977 89
imp 7978 89
imp 7972 7979
imp 7980 89
imp 7981 89
imp 7964 7982
imp 7983 89
imp 7984 89
imp 1077 7985
imp 7986 89
imp 7987 89
all 7988
imp 7989 89
imp 7990 89
all 7991
imp 7992 89
= 8 7903
imp 7994 89
all 7995
imp 7996 89
imp 7997 89
imp 112 7998
imp 7999 89
imp 7993 8000
imp 7924 2306
all 8002
all 8003
imp 8004 7945
imp 8005 89
imp 8006 89
imp 1077 8007
imp 8008 89
imp 8009 89
all 8010
imp 8011 89
imp 8012 89
all 8013
imp 8014 89
imp 7919 89
imp 8015 8016
all 8017
imp 251 2124
all 8019
all 8020
imp 8021 2191
imp 8022 89
imp 8023 89
imp 1077 8024
imp 8025 89
imp 8026 89
all 8027
imp 8028 89
imp 8029 89
all 8030
imp 8031 89
imp 251 1121
all 8033
all 8034
imp 8035 1931
imp 8036 89
imp 8037 89
imp 1077 8038
imp 8039 89
imp 8040 89
all 8041
imp 8042 89
imp 8043 89
all 8044
imp 8045 89
imp 7924 4904
all 8047
all 8048
imp 8049 7945
imp 8050 89
imp 8051 89
imp 1077 8052
imp 8053 89
imp 8054 89
all 8055
imp 8056 89
imp 8057 89
all 8058
imp 8059 89
imp 8060 2346
all 8061
all 8062
imp 8046 8063
imp 755 2306
all 8065
all 8066
imp 8067 849
imp 8068 89
imp 8069 89
imp 1077 8070
imp 8071 89
imp 8072 89
all 8073
imp 8074 89
imp 8075 89
all 8076
imp 8077 89
imp 2292 4945
all 8079
all 8080
imp 8081 2327
imp 8082 89
imp 8083 89
imp 1077 8084
imp 8085 89
imp 8086 89
all 8087
imp 8088 89
imp 8089 89
all 8090
imp 8091 89
imp 8092 2346
all 8093
all 8094
imp 8078 8095
all 8096
spec 2352 17 2756
spec 8097 0 8098
spec 8064 0 8099
spec 2202 17 2756
mp 8032 8100 8101
spec 8018 5 8102
spec 8001 1 8103
imp 583 1121
all 8105
all 8106
imp 8107 3298
imp 8108 89
imp 8109 89
imp 1077 8110
imp 8111 89
imp 8112 89
all 8113
imp 8114 89
imp 8115 89
all 8116
imp 8117 89
= 1 7893
spec 3 5 2756
refl 7915
law 8121
subst 8119 7915 5 8120 8122
subst 8118 5 7915 8123 2756
mp 7956 8104 8124
mp 7902 2756 2756
intro 8126
intro 8127
mp 7919 8125 8128
intro 8129
dne 8130
mp 7902 7917 8131
= 7915 5
= 7893 1
imp 8134 7912
spec 125 7915 2756
spec 8135 5 8136
mp 8133 8137 8120
mp 7898 8132 8138
mp 219 7892 8139
intro 8140
gen 8141
gen 8142
gen 8143
mp 2357 7878 8144
intro 8145
+ 762 861
= 184 8147
imp 8148 89
all 8149
imp 8150 89
imp 8151 2306
all 8152
all 8153
+ 584 633
s 8155
* 8156 5
s 8157
= 737 8158
imp 8159 89
all 8160
imp 8161 89
* 1 8158
+ 8163 127
= 17 8164
imp 8165 89
all 8166
imp 8167 89
imp 8168 89
imp 8162 8169
imp 8170 89
imp 8171 89
imp 8154 8172
imp 8173 89
imp 8174 89
imp 1077 8175
imp 8176 89
imp 8177 89
all 8178
imp 8179 89
imp 8180 89
all 8181
imp 8182 89
+ 127 183
= 8 8184
imp 8185 89
all 8186
imp 8187 89
imp 8188 89
imp 136 8189
imp 8190 89
imp 8183 8191
all 8192
imp 2348 8193
all 8194
+ 591 0
= 184 8196
imp 8197 89
all 8198
imp 8199 89
imp 8200 1121
all 8201
all 8202
+ 267 0
s 8204
* 8205 5
s 8206
= 737 8207
imp 8208 89
all 8209
imp 8210 89
* 1 8207
+ 8212 127
= 17 8213
imp 8214 89
all 8215
imp 8216 89
imp 8217 89
imp 8211 8218
imp 8219 89
imp 8220 89
imp 8203 8221
imp 8222 89
imp 8223 89
imp 1077 8224
imp 8225 89
imp 8226 89
all 8227
imp 8228 89
imp 8229 89
all 8230
imp 8231 89
+ 17 0
= 8 8233
imp 8234 89
all 8235
imp 8236 89
imp 8237 89
imp 123 8238
imp 8239 89
imp 8232 8240
all 8241
ind 2348
imp 1684 136
spec 125 5 2756
spec 8244 1 8245
imp 1081 2306
all 8247
all 8248
imp 8249 3578
imp 8250 89
imp 8251 89
imp 1077 8252
imp 8253 89
imp 8254 89
all 8255
imp 8256 89
imp 8257 89
all 8258
imp 8259 89
imp 8249 1334
imp 8261 89
imp 8262 89
imp 1077 8263
imp 8264 89
imp 8265 89
all 8266
imp 8267 89
imp 8268 89
all 8269
imp 8270 89
imp 8271 1684
imp 8260 8272
imp 2905 4904
all 8274
all 8275
imp 8276 3652
imp 8277 89
imp 8278 89
imp 1077 8279
imp 8280 89
imp 8281 89
all 8282
imp 8283 89
imp 8284 89
all 8285
imp 8286 89
imp 8276 6612
imp 8288 89
imp 8289 89
imp 1077 8290
imp 8291 89
imp 8292 89
all 8293
imp 8294 89
imp 8295 89
all 8296
imp 8297 89
imp 8298 119
imp 8287 8299
all 8300
imp 935 4945
all 8302
all 8303
imp 8304 971
imp 8305 89
imp 8306 89
imp 1077 8307
imp 8308 89
imp 8309 89
all 8310
imp 8311 89
imp 8312 89
all 8313
imp 8314 89
imp 8304 1985
imp 8316 89
imp 8317 89
imp 1077 8318
imp 8319 89
imp 8320 89
all 8321
imp 8322 89
imp 8323 89
all 8324
imp 8325 89
imp 8326 119
imp 8315 8327
all 8328
all 8329
spec 2186 127 2756
spec 8330 17 8331
spec 8301 5 8332
spec 8273 1 8333
mp 2181 8334 2756
imp 583 2306
all 8336
all 8337
imp 8338 3298
imp 8339 89
imp 8340 89
imp 1077 8341
imp 8342 89
imp 8343 89
all 8344
imp 8345 89
imp 8346 89
all 8347
imp 8348 89
add0 17
law 8350
subst 8349 8233 17 8351 2756
mp 2152 8335 8352
mp 119 8246 8353
mp 123 2756 8354
+ 5 0
= 1 8356
spec 124 8356 7889
= 1 8233
add0 5
law 8360
refl 8356
law 8362
subst 8359 8356 5 8361 8363
subst 1434 5 1 8353 7081
subst 119 5 8356 8364 8365
mp 8357 8358 8366
mp 8237 8355 8367
intro 8368
intro 8369
gen 8370
mp 8242 8243 8371
+ 795 591
= 184 8373
imp 8374 89
all 8375
imp 8376 89
imp 8377 4904
all 8378
all 8379
+ 591 267
s 8381
* 8382 5
s 8383
= 737 8384
imp 8385 89
all 8386
imp 8387 89
* 1 8384
+ 8389 127
= 17 8390
imp 8391 89
all 8392
imp 8393 89
imp 8394 89
imp 8388 8395
imp 8396 89
imp 8397 89
imp 8380 8398
imp 8399 89
imp 8400 89
imp 1077 8401
imp 8402 89
imp 8403 89
all 8404
imp 8405 89
imp 8406 89
all 8407
imp 8408 89
imp 8409 89
all 8410
imp 755 4945
all 8412
all 8413
imp 8414 849
imp 8415 89
imp 8416 89
imp 1077 8417
imp 8418 89
imp 8419 89
all 8420
imp 8421 89
imp 8422 89
all 8423
imp 8424 89
imp 8425 89
all 8426
imp 8427 89
spec 2260 142 2756
spec 8428 150 8429
= 143 17
imp 8431 89
all 8432
imp 8433 89
+ 142 371
= 25 8435
imp 8436 89
all 8437
imp 8438 89
imp 8439 89
imp 8434 8440
imp 8441 89
+ 142 127
= 8 8443
imp 8444 89
all 8445
imp 8446 89
imp 8447 89
imp 707 8448
imp 8449 89
= 59 2310
imp 8451 89
all 8452
imp 8453 89
imp 8454 917
imp 2085 8455
all 8456
imp 8457 89
+ 267 1
= 8459 5
imp 8460 89
all 8461
imp 8462 89
+ 267 633
= 8 8464
imp 8465 89
all 8466
imp 8467 89
imp 8468 89
imp 8463 8469
imp 8470 89
imp 8457 209
imp 8458 119
imp 8473 89
imp 8472 8474
s 8373
= 184 8476
imp 8477 89
all 8478
imp 8479 89
imp 8480 4904
all 8481
all 8482
s 8382
* 8484 5
s 8485
= 634 8486
imp 8487 89
all 8488
imp 8489 89
* 1 8486
+ 8491 142
= 17 8492
imp 8493 89
all 8494
imp 8495 89
imp 8496 89
imp 8490 8497
imp 8498 89
imp 8499 89
imp 8483 8500
imp 8501 89
imp 8502 89
imp 1077 8503
imp 8504 89
imp 8505 89
all 8506
imp 8507 89
imp 8508 89
all 8509
imp 8510 89
+ 2293 762
= 184 8512
imp 8513 89
all 8514
imp 8515 89
imp 8516 4945
all 8517
all 8518
s 2288
* 8520 5
s 8521
= 634 8522
imp 8523 89
all 8524
imp 8525 89
* 1 8522
+ 8527 142
= 17 8528
imp 8529 89
all 8530
imp 8531 89
imp 8532 89
imp 8526 8533
imp 8534 89
imp 8535 89
imp 8519 8536
imp 8537 89
imp 8538 89
imp 1077 8539
imp 8540 89
imp 8541 89
all 8542
imp 8543 89
imp 8544 89
all 8545
imp 8546 89
s 8512
= 184 8548
imp 8549 89
all 8550
imp 8551 89
imp 8552 4945
all 8553
all 8554
s 8520
* 8556 5
s 8557
= 737 8558
imp 8559 89
all 8560
imp 8561 89
* 1 8558
+ 8563 127
= 17 8564
imp 8565 89
all 8566
imp 8567 89
imp 8568 89
imp 8562 8569
imp 8570 89
imp 8571 89
imp 8555 8572
imp 8573 89
imp 8574 89
imp 1077 8575
imp 8576 89
imp 8577 89
all 8578
imp 8579 89
imp 8580 89
all 8581
imp 8582 89
= 59 8381
imp 8584 89
all 8585
imp 8586 89
imp 8587 917
imp 2115 8588
all 8589
imp 8590 1260
imp 8590 89
imp 8592 2277
imp 8593 89
imp 8591 8594
imp 8595 89
imp 8583 8596
imp 8547 8597
+ 3045 795
= 184 8599
imp 8600 89
all 8601
imp 8602 89
imp 8603 5076
all 8604
all 8605
* 8476 5
s 8607
= 634 8608
imp 8609 89
all 8610
imp 8611 89
* 1 8608
+ 8613 142
= 17 8614
imp 8615 89
all 8616
imp 8617 89
imp 8618 89
imp 8612 8619
imp 8620 89
imp 8621 89
imp 8606 8622
imp 8623 89
imp 8624 89
imp 1077 8625
imp 8626 89
imp 8627 89
all 8628
imp 8629 89
imp 8630 89
all 8631
imp 8632 89
s 8599
= 184 8634
imp 8635 89
all 8636
imp 8637 89
imp 8638 5076
all 8639
all 8640
s 8476
* 8642 5
s 8643
= 737 8644
imp 8645 89
all 8646
imp 8647 89
* 1 8644
+ 8649 127
= 17 8650
imp 8651 89
all 8652
imp 8653 89
imp 8654 89
imp 8648 8655
imp 8656 89
imp 8657 89
imp 8641 8658
imp 8659 89
imp 8660 89
imp 1077 8661
imp 8662 89
imp 8663 89
all 8664
imp 8665 89
imp 8666 89
all 8667
imp 8668 89
= 59 2288
imp 8670 89
all 8671
imp 8672 89
imp 8673 917
imp 1085 8674
all 8675
imp 8676 1260
imp 8676 89
imp 8678 2277
imp 8679 89
imp 8677 8680
imp 8681 89
imp 8669 8682
imp 8633 8683
all 8684
imp 935 5210
all 8686
all 8687
imp 8688 971
imp 8689 89
imp 8690 89
imp 1077 8691
imp 8692 89
imp 8693 89
all 8694
imp 8695 89
imp 8696 89
all 8697
imp 8698 89
imp 987 5210
all 8700
all 8701
imp 8702 1007
imp 8703 89
imp 8704 89
imp 1077 8705
imp 8706 89
imp 8707 89
all 8708
imp 8709 89
imp 8710 89
all 8711
imp 8712 89
imp 2297 1874
all 8714
imp 8715 1260
imp 8715 89
imp 8717 2277
imp 8718 89
imp 8716 8719
imp 8720 89
imp 8713 8721
imp 8699 8722
all 8723
all 8724
spec 2286 267 2756
spec 8725 148 8726
spec 8685 1 8727
spec 8598 5 8728
mp 8409 8729 2756
imp 583 4945
all 8731
all 8732
= 2946 1286
imp 8734 89
all 8735
imp 8736 89
+ 1291 267
= 17 8738
imp 8739 89
all 8740
imp 8741 89
imp 8742 89
imp 8737 8743
imp 8744 89
imp 8745 89
imp 8733 8746
imp 8747 89
imp 8748 89
imp 1077 8749
imp 8750 89
imp 8751 89
all 8752
imp 8753 89
imp 8754 89
all 8755
imp 8756 89
+ 142 183
s 148
+ 267 371
= 8760 1
+ 17 142
+ 51 8762
+ 267 127
s 8764
= 1 8765
= 8765 1
+ 8762 51
+ 127 267
+ 8769 51
= 8770 1
+ 51 142
+ 17 8772
+ 127 304
+ 51 128
= 8774 8775
+ 142 8
+ 5 143
= 8777 8778
all 8779
spec 34 17 2756
spec 8780 51 8781
spec 8776 142 8782
+ 142 51
+ 17 8784
+ 267 51
+ 127 8786
= 8787 128
+ 1 267
= 8459 8789
spec 15 142 2756
spec 8790 51 8791
refl 8785
law 8793
subst 8788 8784 8772 8792 8794
+ 8769 1
+ 127 8459
= 8796 8797
+ 142 5
+ 8799 1
= 8800 8777
all 8801
spec 23 17 2756
spec 8802 142 8803
spec 8798 51 8804
subst 8771 8785 8773 8795 8805
subst 8771 8773 8763 8783 8806
s 8762
= 1 8770
+ 8762 0
s 8810
+ 8769 0
s 8812
= 8813 208
add0 8762
law 8815
refl 8811
law 8817
subst 8814 8810 8762 8816 8818
addS 8762 0
law 8820
subst 8771 8811 8808 8819 8821
refl 8768
law 8823
subst 8809 8768 8808 8822 8824
= 8765 208
spec 8790 17 8791
refl 8759
law 8828
subst 8826 148 8762 8827 8829
subst 8767 8808 8768 8825 8830
subst 8767 8768 8763 8807 8831
subst 8766 8759 8763 8832 8829
+ 51 17
+ 142 8834
+ 51 127
+ 267 8836
= 8837 1
+ 51 148
+ 51 8764
= 8840 304
refl 8839
law 8842
subst 8841 148 8762 8827 8843
+ 267 304
+ 51 8459
= 8845 8846
+ 584 8
+ 584 1
+ 5 8849
= 8848 8850
all 8851
spec 34 142 2756
spec 8852 51 8853
spec 8847 17 8854
subst 8838 8839 8763 8844 8855
= 8760 8459
= 371 1
+ 17 51
+ 1 127
= 128 8860
spec 15 17 2756
spec 8861 51 8862
+ 127 51
= 1 8864
= 8864 1
s 8233
+ 127 0
s 8868
= 8869 208
refl 8867
law 8871
subst 8870 8233 17 8351 8872
addS 17 0
law 8874
subst 8866 8867 183 8873 8875
refl 8859
law 8877
subst 8865 8859 183 8876 8878
subst 8858 8859 8834 8863 8879
refl 8758
law 8881
subst 8857 183 8834 8880 8882
subst 8761 8835 8763 8856 8883
subst 8761 8763 8759 8833 8884
subst 8757 8758 8759 8885 2756
mp 8511 8730 8886
mp 8473 2756 2756
intro 8888
intro 8889
mp 8475 8887 8890
intro 8891
dne 8892
mp 8458 8893 2756
subst 1434 5 1 8894 7081
= 8 8435
imp 8896 89
all 8897
imp 8898 89
mp 707 2756 2756
+ 8443 1
= 8901 8435
imp 8902 89
all 8903
imp 8904 89
+ 267 142
= 25 8906
imp 8907 89
all 8908
imp 8909 89
+ 8906 1
= 8911 5
imp 8912 89
all 8913
imp 8914 89
imp 8915 123
imp 8910 8916
spec 139 2339 7885
spec 8917 8184 8918
mp 8447 8919 2756
= 128 371
imp 8921 89
all 8922
imp 8923 89
= 143 142
imp 8925 89
all 8926
imp 8927 89
= 8459 267
imp 8929 89
all 8930
imp 8931 89
= 8911 547
imp 8933 89
all 8934
imp 8935 89
imp 707 8936
imp 8932 8937
= 8849 584
imp 8939 89
all 8940
imp 8941 89
+ 584 17
+ 8943 1
+ 584 5
= 8944 8945
imp 8946 89
all 8947
imp 8948 89
imp 123 8949
imp 8942 8950
all 8951
+ 591 1
= 8953 127
imp 8954 89
all 8955
imp 8956 89
+ 591 17
+ 8958 1
= 8959 150
imp 8960 89
all 8961
imp 8962 89
imp 123 8963
imp 8957 8964
all 8965
all 8966
spec 159 127 2756
spec 8967 127 8968
spec 8952 17 8969
spec 8938 183 8970
spec 107 127 2756
mp 8928 8971 8972
spec 117 17 2756
mp 8924 8973 8974
mp 8905 8920 8975
mp 8899 8900 8976
intro 8977
subst 8471 1 5 8895 8978
mp 8442 2756 8979
intro 8980
mp 8472 2756 2756
intro 8982
intro 8983
mp 8475 8887 8984
intro 8985
dne 8986
mp 8457 8987 2756
subst 1434 5 208 8988 7081
= 7 8435
imp 8990 89
all 8991
imp 8992 89
= 143 6
imp 8994 89
all 8995
imp 8996 89
= 8459 17
imp 8998 89
all 8999
imp 9000 89
imp 123 8463
imp 9001 9002
= 8849 17
imp 9004 89
all 9005
imp 9006 89
= 8849 5
imp 9008 89
all 9009
imp 9010 89
imp 123 9011
imp 9007 9012
all 9013
spec 140 127 2756
spec 9014 1 9015
spec 9003 208 9016
mp 707 9017 2756
spec 117 1 2756
mp 117 9018 9019
mp 8997 2756 9020
= 7 6
imp 9022 89
all 9023
imp 9024 89
= 184 183
imp 9026 89
all 9027
imp 9028 89
imp 201 201
imp 9029 9030
= 737 17
imp 9032 89
all 9033
imp 9034 89
= 737 5
imp 9036 89
all 9037
imp 9038 89
imp 123 9039
imp 9035 9040
all 9041
spec 140 208 2756
spec 9042 208 9043
spec 9031 8184 9044
= 208 208
= 6 1
imp 9047 201
spec 125 208 2756
spec 9048 208 9049
refl 208
law 9051
mp 9046 9050 9052
mp 9025 9045 9053
s 8443
+ 9055 1
= 9056 8435
imp 9057 89
all 9058
imp 9059 89
= 7 9055
imp 9061 89
all 9062
imp 9063 89
s 8906
= 184 9065
imp 9066 89
all 9067
imp 9068 89
+ 9065 1
= 9070 5
imp 9071 89
all 9072
imp 9073 89
imp 9074 201
imp 9069 9075
s 2339
spec 9042 9077 9043
spec 9076 8184 9078
spec 190 1 2756
spec 189 2339 9080
mp 8447 9081 2756
mp 9064 9079 9082
= 9077 8184
= 9055 1
imp 9085 9074
spec 125 9077 2756
spec 9086 8184 9087
+ 17 127
+ 51 9089
= 1 8435
= 8435 1
+ 127 8834
+ 142 8836
= 9094 1
+ 51 2339
+ 51 8443
= 9097 304
+ 1 142
= 143 9099
spec 15 127 2756
spec 9100 17 9101
refl 9096
law 9103
subst 9098 2339 9089 9102 9104
+ 142 304
+ 51 143
= 9106 9107
+ 267 8
+ 5 8459
= 9109 9110
all 9111
spec 34 127 2756
spec 9112 51 9113
spec 9108 17 9114
subst 9095 9096 9090 9105 9115
= 8435 143
refl 8184
law 9118
subst 9117 183 8834 8880 9119
subst 9092 9093 9090 9116 9120
subst 9091 8184 9090 9121 9119
+ 9089 51
+ 127 142
+ 9124 51
= 9125 1
+ 17 8836
spec 8776 127 8782
+ 17 8864
+ 127 8784
= 9130 128
spec 9100 51 9101
refl 9129
law 9133
subst 9131 8864 8836 9132 9134
+ 9124 1
+ 127 143
= 9136 9137
spec 8802 127 8803
spec 9138 51 9139
subst 9126 9129 9127 9135 9140
subst 9126 9127 9090 9128 9141
s 9089
= 1 9125
+ 9089 0
s 9145
+ 9124 0
s 9147
= 9148 208
add0 9089
law 9150
refl 9146
law 9152
subst 9149 9145 9089 9151 9153
addS 9089 0
law 9155
subst 9126 9146 9143 9154 9156
refl 9123
law 9158
subst 9144 9123 9143 9157 9159
= 9055 208
refl 9077
law 9162
subst 9161 2339 9089 9102 9163
subst 9085 9143 9123 9160 9164
subst 9085 9123 9090 9142 9165
subst 9085 9090 8184 9122 9166
mp 9084 9088 9167
mp 9060 9083 9168
mp 8993 9054 9169
mp 8993 9021 9170
intro 9171
subst 8471 208 5 8989 9172
mp 8442 2756 9173
intro 9174
mp 8458 8981 9175
intro 9176
dne 9177
intro 9178
mp 8447 2756 2756
intro 9180
intro 9181
mp 8449 2756 9182
intro 9183
dne 9184
mp 8447 9179 9185
intro 9186
intro 8900
intro 9188
mp 8449 2756 9189
intro 9190
dne 9191
mp 707 9187 9192
intro 9193
= 737 8522
imp 9195 89
all 9196
imp 9197 89
+ 8527 127
= 17 9199
imp 9200 89
all 9201
imp 9202 89
imp 9203 89
imp 9198 9204
imp 9205 89
imp 9206 89
imp 8519 9207
imp 9208 89
imp 9209 89
imp 1077 9210
imp 9211 89
imp 9212 89
all 9213
imp 9214 89
imp 9215 89
all 9216
imp 9217 89
= 8 8906
imp 9219 89
all 9220
imp 9221 89
imp 9222 89
imp 8463 9223
imp 9224 89
imp 9218 9225
spec 9226 1 2756
mp 8409 9227 2756
mp 8450 9194 9228
mp 8442 2756 9229
intro 9230
gen 9231
mp 8411 8430 9232
intro 9233
dne 9234
intro 9235
gen 9236
intro 9237
gen 9238
mp 8195 8372 9239
intro 9240
gen 9241
gen 9242
gen 9243
mp 2353 8146 9244
intro 9245
+ 872 1
= 9247 993
imp 9248 89
all 9249
imp 9250 89
+ 998 633
= 17 9252
imp 9253 89
all 9254
imp 9255 89
imp 9256 89
imp 9251 9257
imp 9258 89
imp 9259 89
imp 2264 9260
imp 9261 89
imp 9262 89
imp 1077 9263
imp 9264 89
imp 9265 89
all 9266
imp 9267 89
imp 9268 89
all 9269
imp 9270 89
imp 3080 2306
all 9272
all 9273
imp 9274 7238
imp 9275 89
imp 9276 89
imp 1077 9277
imp 9278 89
imp 9279 89
all 9280
imp 9281 89
imp 9282 89
all 9283
imp 9284 89
imp 9274 3100
imp 9286 89
imp 9287 89
imp 1077 9288
imp 9289 89
imp 9290 89
all 9291
imp 9292 89
imp 9293 89
all 9294
imp 9295 89
imp 9296 119
imp 9285 9297
imp 3667 4904
all 9299
all 9300
= 634 3673
imp 9302 89
all 9303
imp 9304 89
+ 3678 142
= 17 9306
imp 9307 89
all 9308
imp 9309 89
imp 9310 89
imp 9305 9311
imp 9312 89
imp 9313 89
imp 9301 9314
imp 9315 89
imp 9316 89
imp 1077 9317
imp 9318 89
imp 9319 89
all 9320
imp 9321 89
imp 9322 89
all 9323
imp 9324 89
imp 9301 3687
imp 9326 89
imp 9327 89
imp 1077 9328
imp 9329 89
imp 9330 89
all 9331
imp 9332 89
imp 9333 89
all 9334
imp 9335 89
imp 9336 119
imp 9325 9337
all 9338
spec 8330 183 8331
spec 9339 1 9340
spec 9298 6 9341
mp 2275 9342 2756
imp 1270 3919
all 9344
= 2227 3086
imp 9346 89
all 9347
imp 9348 89
+ 3091 371
= 17 9350
imp 9351 89
all 9352
imp 9353 89
imp 9354 89
imp 9349 9355
imp 9356 89
imp 9357 89
imp 9274 9358
imp 9359 89
imp 9360 89
imp 1077 9361
imp 9362 89
imp 9363 89
all 9364
imp 9365 89
imp 9366 89
all 9367
imp 9368 89
imp 9345 9369
imp 8271 9370
imp 755 4904
all 9372
all 9373
imp 9374 849
imp 9375 89
imp 9376 89
imp 1077 9377
imp 9378 89
imp 9379 89
all 9380
imp 9381 89
imp 9382 89
all 9383
imp 9384 89
imp 865 4904
all 9386
all 9387
imp 9388 2240
imp 9389 89
imp 9390 89
imp 1077 9391
imp 9392 89
imp 9393 89
all 9394
imp 9395 89
imp 9396 89
all 9397
imp 9398 89
imp 2087 9399
imp 9385 9400
all 9401
spec 2255 127 2756
spec 9402 17 9403
spec 9371 5 9404
mp 2181 9405 2756
mp 2154 9406 2756
mp 9271 9343 9407
intro 9408
mp 2276 2756 9409
imp 2264 6960
imp 9411 89
imp 9412 89
imp 1077 9413
imp 9414 89
imp 9415 89
all 9416
imp 9417 89
imp 9418 89
all 9419
imp 9420 89
spec 9298 5 9341
mp 2275 9422 2756
imp 9345 89
imp 9424 9296
imp 8271 9425
imp 9388 1958
imp 9427 89
imp 9428 89
imp 1077 9429
imp 9430 89
imp 9431 89
all 9432
imp 9433 89
imp 9434 89
all 9435
imp 9436 89
imp 2089 9437
imp 9385 9438
all 9439
spec 2224 127 2756
spec 9440 17 9441
spec 9426 5 9442
mp 2181 9443 2756
mp 2156 9444 2756
mp 9421 9423 9445
intro 9446
mp 2278 9410 9447
intro 9448
intro 9449
intro 9450
gen 9451
gen 9452
gen 9453
gen 9454
mp 2287 9246 9455
intro 9456
imp 2138 89
all 9458
imp 9459 89
imp 2259 9460
all 9461
imp 2108 89
all 9463
imp 9464 89
ind 2259
spec 9463 0 2756
spec 2202 1 2756
mp 2202 9467 9468
intro 9469
mp 9465 9466 9470
imp 2275 89
all 9472
imp 9473 89
spec 9472 1 2756
imp 2156 2275
imp 2152 9476
imp 865 2306
all 9478
all 9479
imp 9480 1958
imp 9481 89
imp 9482 89
imp 1077 9483
imp 9484 89
imp 9485 89
all 9486
imp 9487 89
imp 9488 89
all 9489
imp 9490 89
imp 1274 9491
imp 8078 9492
all 9493
spec 2224 17 2756
spec 9494 5 9495
spec 9477 1 9496
mp 2217 9497 2756
mp 2220 9498 2756
mp 2138 9475 9499
intro 9500
mp 9474 2756 9501
intro 9502
spec 9472 208 2756
= 2227 993
imp 9505 89
all 9506
imp 9507 89
+ 998 371
= 17 9509
imp 9510 89
all 9511
imp 9512 89
imp 9513 89
imp 9508 9514
imp 9515 89
imp 9516 89
imp 2264 9517
imp 9518 89
imp 9519 89
imp 1077 9520
imp 9521 89
imp 9522 89
all 9523
imp 9524 89
imp 9525 89
all 9526
imp 9527 89
imp 2154 9528
imp 2152 9529
imp 9480 2240
imp 9531 89
imp 9532 89
imp 1077 9533
imp 9534 89
imp 9535 89
all 9536
imp 9537 89
imp 9538 89
all 9539
imp 9540 89
imp 1272 9541
imp 8078 9542
all 9543
spec 2255 17 2756
spec 9544 5 9545
spec 9530 1 9546
mp 2217 9547 2756
mp 2219 9548 2756
mp 2251 9504 9549
intro 9550
mp 9474 2756 9551
intro 9552
mp 2220 9503 9553
intro 9554
dne 9555
mp 9474 2756 9556
intro 9557
gen 9558
mp 2258 2756 9559
intro 9560
dne 9561
intro 9562
gen 9563
mp 9462 9471 9564
gen 9565
mp 2261 9457 9566
intro 9567
+ 991 1
= 9569 3086
imp 9570 89
all 9571
imp 9572 89
+ 3091 635
= 17 9574
imp 9575 89
all 9576
imp 9577 89
imp 9578 89
imp 9573 9579
imp 9580 89
imp 9581 89
imp 9274 9582
imp 9583 89
imp 9584 89
imp 1077 9585
imp 9586 89
imp 9587 89
all 9588
imp 9589 89
imp 9590 89
all 9591
imp 9592 89
= 7 453
imp 9594 89
all 9595
imp 9596 89
* 1 453
+ 9598 5
= 584 9599
imp 9600 89
all 9601
imp 9602 89
imp 9603 89
imp 9597 9604
imp 9605 89
imp 9606 266
imp 3080 9607
all 9608
all 9609
imp 9610 89
imp 9581 9611
imp 9612 89
imp 9613 89
all 9614
imp 9615 89
imp 9616 89
all 9617
imp 600 266
imp 3667 9619
all 9620
all 9621
imp 9622 89
imp 3686 9623
imp 9624 89
imp 9625 89
all 9626
imp 9627 89
imp 9628 89
all 9629
imp 9630 89
= 795 764
imp 9632 89
all 9633
imp 9634 89
imp 9635 89
imp 761 9636
imp 9637 89
imp 9638 266
imp 755 9639
all 9640
all 9641
imp 9642 89
imp 751 9643
imp 9644 89
imp 9645 89
all 9646
imp 9647 89
imp 9648 89
all 9649
imp 9650 89
all 9651
all 9652
spec 787 5 2756
spec 9653 1 9654
spec 785 371 9655
spec 9631 183 9656
+ 3084 1
= 9658 3673
imp 9659 89
all 9660
imp 9661 89
+ 3678 861
= 17 9663
imp 9664 89
all 9665
imp 9666 89
imp 9667 89
imp 9662 9668
imp 9669 89
imp 9670 89
imp 9301 9671
imp 9672 89
imp 9673 89
imp 1077 9674
imp 9675 89
imp 9676 89
all 9677
imp 9678 89
imp 9679 89
all 9680
imp 9681 89
imp 4602 4945
all 9683
all 9684
+ 3671 1
= 9686 4608
imp 9687 89
all 9688
imp 9689 89
+ 4613 983
= 17 9691
imp 9692 89
all 9693
imp 9694 89
imp 9695 89
imp 9690 9696
imp 9697 89
imp 9698 89
imp 9685 9699
imp 9700 89
imp 9701 89
imp 1077 9702
imp 9703 89
imp 9704 89
all 9705
imp 9706 89
imp 9707 89
all 9708
imp 9709 89
imp 2115 3937
all 9711
imp 9712 9581
imp 9712 89
= 2946 3086
imp 9715 89
all 9716
imp 9717 89
+ 3091 267
= 17 9719
imp 9720 89
all 9721
imp 9722 89
imp 9723 89
imp 9718 9724
imp 9725 89
imp 9714 9726
imp 9727 89
imp 9713 9728
imp 9729 89
= 127 1070
imp 9731 89
all 9732
imp 9733 89
imp 9734 89
imp 1069 9735
imp 9736 89
= 267 259
imp 9738 89
all 9739
imp 9740 89
imp 9741 89
imp 257 9742
imp 9743 89
= 267 1095
imp 9745 89
all 9746
imp 9747 89
imp 9748 89
imp 1094 9749
imp 9750 89
imp 4897 9751
= 267 1109
imp 9753 89
all 9754
imp 9755 89
imp 9756 89
imp 1108 9757
imp 9758 89
imp 4899 9759
imp 9760 89
imp 9752 9761
imp 9762 89
imp 9744 9763
imp 3667 9764
all 9765
all 9766
= 127 9663
imp 9768 89
all 9769
imp 9770 89
imp 9771 89
imp 9662 9772
imp 9773 89
imp 9774 89
imp 9767 9775
imp 9776 89
imp 9777 89
imp 9737 9778
imp 9779 89
imp 9780 89
all 9781
imp 9782 89
spec 9708 5 2756
spec 9781 1 2756
* 51 127
s 9786
= 304 9787
imp 9788 89
all 9789
imp 9790 89
* 1 9787
+ 9792 0
= 142 9793
imp 9794 89
all 9795
imp 9796 89
imp 9797 89
imp 9791 9798
imp 9799 89
* 51 142
s 9801
= 7 9802
imp 9803 89
all 9804
imp 9805 89
* 1 9802
+ 9807 5
= 267 9808
imp 9809 89
all 9810
imp 9811 89
imp 9812 89
imp 9806 9813
imp 9814 89
s 3536
= 7 9816
imp 9817 89
all 9818
imp 9819 89
* 1 9816
+ 9821 5
= 127 9822
imp 9823 89
all 9824
imp 9825 89
imp 9826 89
imp 9820 9827
imp 9828 89
imp 9815 9829
imp 4519 9830
spec 9609 0 2756
spec 9831 0 9832
spec 308 267 2756
mp 4654 9833 9834
mp 9800 9835 2756
mp 1077 2756 9836
= 5 591
imp 9838 89
* 271 267
s 9840
= 1090 9841
imp 9842 89
all 9843
imp 9844 89
* 1 9841
+ 9846 6
= 584 9847
imp 9848 89
all 9849
imp 9850 89
imp 9851 89
imp 9845 9852
imp 9853 89
+ 271 1
= 9855 936
imp 9856 89
all 9857
imp 9858 89
= 2227 2717
imp 9860 89
all 9861
imp 9862 89
* 2226 584
s 9864
= 7 9865
imp 9866 89
all 9867
imp 9868 89
* 1 9865
+ 9870 5
= 591 9871
imp 9872 89
all 9873
imp 9874 89
imp 9875 89
imp 9869 9876
imp 9877 89
* 2226 142
s 9879
= 7 9880
imp 9881 89
all 9882
imp 9883 89
* 1 9880
+ 9885 5
= 267 9886
imp 9887 89
all 9888
imp 9889 89
imp 9890 89
imp 9884 9891
imp 9892 89
imp 9878 9893
imp 9863 9894
imp 771 9606
imp 4602 9896
all 9897
spec 9898 6 2756
spec 9895 208 9899
= 2227 6
imp 9901 89
all 9902
imp 9903 89
imp 9039 9904
spec 190 6 2756
spec 9905 591 9906
mp 1081 9907 2756
mp 9859 9900 9908
imp 2299 9854
= 7 9841
imp 9911 89
all 9912
imp 9913 89
+ 9846 5
= 584 9915
imp 9916 89
all 9917
imp 9918 89
imp 9919 89
imp 9914 9920
imp 9921 89
imp 2301 9922
imp 9923 89
imp 9910 9924
* 371 584
s 9926
= 7 9927
imp 9928 89
all 9929
imp 9930 89
* 1 9927
+ 9932 5
= 591 9933
imp 9934 89
all 9935
imp 9936 89
imp 9937 89
imp 9931 9938
imp 9939 89
imp 4895 1874
all 9941
= 1090 9865
imp 9943 89
all 9944
imp 9945 89
+ 9870 6
= 591 9947
imp 9948 89
all 9949
imp 9950 89
imp 9951 89
imp 9946 9952
imp 9953 89
imp 9942 9954
imp 9942 89
imp 9956 9878
imp 9957 89
imp 9955 9958
imp 9959 89
imp 9940 9960
imp 5890 9961
* 271 591
s 9963
= 1090 9964
imp 9965 89
all 9966
imp 9967 89
* 1 9964
+ 9969 6
= 762 9970
imp 9971 89
all 9972
imp 9973 89
imp 9974 89
imp 9968 9975
imp 9976 89
imp 4938 9977
= 7 9964
imp 9979 89
all 9980
imp 9981 89
+ 9969 5
= 762 9983
imp 9984 89
all 9985
imp 9986 89
imp 9987 89
imp 9982 9988
imp 9989 89
imp 4940 9990
imp 9991 89
imp 9978 9992
imp 9993 89
imp 771 9994
imp 4416 9995
all 9996
spec 9997 5 2756
spec 9962 1 9998
mp 1081 9999 2756
all 9898
imp 4805 805
all 10002
all 10003
= 737 2717
imp 10005 89
all 10006
imp 10007 89
imp 696 9940
imp 10008 10009
imp 10004 10010
* 183 795
s 10012
= 7 10013
imp 10014 89
all 10015
imp 10016 89
* 1 10013
+ 10018 5
= 2293 10019
imp 10020 89
all 10021
imp 10022 89
imp 10023 89
imp 10017 10024
imp 10025 89
imp 10026 771
imp 5315 10027
all 10028
all 10029
imp 9606 771
imp 4602 10031
imp 10030 10032
all 10033
* 183 2293
s 10035
= 7 10036
imp 10037 89
all 10038
imp 10039 89
* 1 10036
+ 10041 5
= 3045 10042
imp 10043 89
all 10044
imp 10045 89
imp 10046 89
imp 10040 10047
imp 10048 89
imp 10049 804
imp 583 10050
all 10051
all 10052
imp 600 804
imp 812 10054
imp 10053 10055
all 10056
all 10057
* 183 3045
s 10059
= 7 10060
imp 10061 89
all 10062
imp 10063 89
* 1 10060
+ 10065 5
= 3140 10066
imp 10067 89
all 10068
imp 10069 89
imp 10070 89
imp 10064 10071
imp 10072 89
= 2293 593
imp 10074 89
all 10075
imp 10076 89
imp 10077 89
imp 590 10078
imp 10079 89
imp 10073 10080
imp 583 10081
all 10082
all 10083
= 762 715
imp 10085 89
all 10086
imp 10087 89
imp 10088 89
imp 713 10089
imp 10090 89
imp 10091 10026
imp 812 10092
imp 10084 10093
all 10094
all 10095
all 10096
* 183 3140
s 10098
= 7 10099
imp 10100 89
all 10101
imp 10102 89
* 1 10099
+ 10104 5
= 4136 10105
imp 10106 89
all 10107
imp 10108 89
imp 10109 89
imp 10103 10110
imp 10111 89
imp 10112 600
imp 583 10113
all 10114
all 10115
imp 819 10049
imp 812 10117
imp 10116 10118
all 10119
all 10120
all 10121
all 10122
= 4205 797
imp 10124 89
all 10125
imp 10126 89
imp 10127 89
imp 794 10128
imp 10129 89
imp 10130 600
imp 583 10131
all 10132
all 10133
= 3140 593
imp 10135 89
all 10136
imp 10137 89
imp 10138 89
imp 590 10139
imp 10140 89
imp 819 10141
imp 812 10142
imp 10134 10143
all 10144
all 10145
all 10146
all 10147
all 10148
spec 828 267 2756
spec 10149 142 10150
spec 10123 127 10151
spec 10097 17 10152
spec 10058 983 10153
spec 10034 5 10154
spec 10011 1 10155
mp 10001 10156 2756
mp 3080 10157 2756
mp 266 10158 2756
mp 9606 10000 10159
mp 9910 2756 2756
intro 10161
intro 10162
mp 9925 10160 10163
intro 10164
dne 10165
mp 2299 10166 2756
mp 9854 9909 10167
intro 10168
mp 2300 2756 10169
spec 9895 1 9899
mp 9859 10171 9908
mp 9923 2756 2756
intro 10173
intro 10174
mp 9925 10160 10175
intro 10176
dne 10177
mp 2301 10178 2756
mp 9922 10172 10179
intro 10180
mp 2302 10170 10181
intro 10182
intro 10183
= 25 762
imp 10185 89
all 10186
imp 10187 89
imp 1685 9039
imp 136 10189
spec 225 5 2756
spec 10190 591 10191
= 737 6
imp 10193 89
all 10194
imp 10195 89
imp 10196 136
spec 340 5 2756
spec 10197 591 10198
mp 3080 10199 2756
mp 10188 10192 10200
mp 9839 10201 2756
mp 1081 10184 10202
mp 2305 2756 10203
intro 10204
imp 4895 1216
all 10206
* 1089 142
s 10208
= 9855 10209
imp 10210 89
all 10211
imp 10212 89
* 1 10209
+ 10214 183
= 267 10215
imp 10216 89
all 10217
imp 10218 89
imp 10219 89
imp 10213 10220
imp 10221 89
imp 10207 10222
imp 10207 89
= 184 10209
imp 10225 89
all 10226
imp 10227 89
+ 10214 17
= 267 10229
imp 10230 89
all 10231
imp 10232 89
imp 10233 89
imp 10228 10234
imp 10235 89
imp 10224 10236
imp 10237 89
imp 10223 10238
imp 10239 89
subst 1434 5 591 2756 7081
imp 2297 917
imp 4895 10242
all 10243
* 4809 142
s 10245
= 1090 10246
imp 10247 89
all 10248
imp 10249 89
* 1 10246
+ 10251 6
= 267 10252
imp 10253 89
all 10254
imp 10255 89
imp 10256 89
imp 10250 10257
imp 10258 89
imp 10244 10259
imp 10244 89
= 7 10246
imp 10262 89
all 10263
imp 10264 89
+ 10251 5
= 267 10266
imp 10267 89
all 10268
imp 10269 89
imp 10270 89
imp 10265 10271
imp 10272 89
imp 10261 10273
imp 10274 89
imp 10260 10275
imp 10276 89
* 936 127
s 10278
= 7 10279
imp 10280 89
all 10281
imp 10282 89
* 1 10279
+ 10284 5
= 142 10285
imp 10286 89
all 10287
imp 10288 89
imp 10289 89
imp 10283 10290
imp 10291 89
= 4420 10279
imp 10293 89
all 10294
imp 10295 89
+ 10284 591
= 142 10297
imp 10298 89
all 10299
imp 10300 89
imp 10301 89
imp 10296 10302
imp 10303 89
* 2717 142
s 10305
= 5319 10306
imp 10307 89
all 10308
imp 10309 89
* 1 10306
+ 10311 762
= 267 10312
imp 10313 89
all 10314
imp 10315 89
imp 10316 89
imp 10310 10317
imp 10318 89
= 7 10306
imp 10320 89
all 10321
imp 10322 89
+ 10311 5
= 267 10324
imp 10325 89
all 10326
imp 10327 89
imp 10328 89
imp 10323 10329
imp 10330 89
= 591 1
imp 10331 10332
imp 10319 10333
* 2847 267
s 10335
= 184 10336
imp 10337 89
all 10338
imp 10339 89
* 1 10336
+ 10341 17
= 584 10342
imp 10343 89
all 10344
imp 10345 89
imp 10346 89
imp 10340 10347
imp 10348 89
= 7 10336
imp 10350 89
all 10351
imp 10352 89
+ 10341 5
= 584 10354
imp 10355 89
all 10356
imp 10357 89
imp 10358 89
imp 10353 10359
imp 10360 89
imp 10361 119
imp 10349 10362
all 10363
= 184 9927
imp 10365 89
all 10366
imp 10367 89
+ 9932 17
= 591 10369
imp 10370 89
all 10371
imp 10372 89
imp 10373 89
imp 10368 10374
imp 10375 89
imp 9940 119
imp 10376 10377
all 10378
all 10379
= 762 534
imp 10381 89
all 10382
imp 10383 89
imp 10384 89
imp 532 10385
imp 10386 89
= 762 689
imp 10388 89
all 10389
imp 10390 89
imp 10391 89
imp 688 10392
imp 10393 89
imp 10394 119
imp 10387 10395
all 10396
all 10397
all 10398
spec 702 127 2756
spec 10399 17 10400
spec 10380 591 10401
spec 10364 584 10402
spec 10334 1 10403
* 936 267
s 10405
= 4420 10406
imp 10407 89
all 10408
imp 10409 89
* 1 10406
+ 10411 591
= 584 10412
imp 10413 89
all 10414
imp 10415 89
imp 10416 89
imp 10410 10417
imp 10418 89
= 5319 936
imp 10420 89
all 10421
imp 10422 89
= 5471 2717
imp 10424 89
all 10425
imp 10426 89
* 2717 584
s 10428
= 7 10429
imp 10430 89
all 10431
imp 10432 89
* 1 10429
+ 10434 5
= 591 10435
imp 10436 89
all 10437
imp 10438 89
imp 10439 89
imp 10433 10440
imp 10441 89
imp 10442 10331
imp 10427 10443
spec 9898 591 2756
spec 10444 584 10445
spec 107 983 2756
mp 10423 10446 10447
mp 10419 10448 2756
mp 10304 10404 10449
= 184 497
imp 10451 89
all 10452
imp 10453 89
* 1 497
+ 10455 17
= 267 10456
imp 10457 89
all 10458
imp 10459 89
imp 10460 89
imp 10454 10461
imp 10462 89
subst 10463 5 591 2756 2756
mp 10292 10450 10464
subst 10277 584 1 10465 2756
subst 10240 591 5 10241 10466
mp 2305 2756 10467
intro 10468
mp 9839 10205 10469
intro 10470
dne 10471
intro 10472
intro 10473
gen 10474
gen 10475
mp 9274 2756 10476
mp 9581 10477 2756
intro 10478
mp 9584 9837 10479
intro 10480
mp 9587 9785 10481
intro 10482
mp 9783 9784 10483
intro 10484
intro 10485
intro 2756
mp 9713 2756 10487
mp 9712 2756 2756
intro 10489
dne 10490
intro 10491
mp 9727 10488 10492
intro 10493
mp 9730 10486 10494
intro 10495
mp 9610 2756 2756
intro 10497
intro 10498
mp 9612 2756 10499
intro 10500
dne 10501
mp 9610 10496 10502
intro 10503
mp 9581 2756 2756
intro 10505
intro 10506
mp 9612 2756 10507
intro 10508
dne 10509
mp 9581 10504 10510
intro 10511
mp 9613 10512 2756
mp 9710 2756 10513
intro 10514
gen 10515
mp 9615 2756 10516
intro 10517
dne 10518
mp 9682 2756 10519
intro 10520
gen 10521
mp 9618 9657 10522
intro 10523
dne 10524
intro 10525
mp 751 2756 2756
intro 10527
intro 10528
mp 2207 2756 10529
intro 10530
dne 10531
mp 751 10526 10532
intro 10533
mp 2206 2756 2756
intro 10535
intro 10536
mp 2207 2756 10537
intro 10538
dne 10539
mp 2206 10534 10540
intro 10541
mp 2208 2756 2756
intro 10543
intro 10544
mp 2210 2756 10545
intro 10546
dne 10547
mp 2208 10542 10548
intro 10549
mp 1077 2756 2756
intro 10551
intro 10552
mp 2210 2756 10553
intro 10554
dne 10555
mp 1077 10550 10556
intro 10557
mp 2211 10558 2756
mp 9593 2756 10559
intro 10560
gen 10561
mp 2213 2756 10562
intro 10563
dne 10564
mp 9271 2756 10565
intro 10566
gen 10567
mp 2216 2756 10568
intro 10569
dne 10570
intro 10571
intro 10572
gen 10573
gen 10574
gen 10575
mp 2256 9568 10576
intro 10577
imp 9726 89
imp 9274 10579
imp 10580 89
imp 10581 89
imp 1077 10582
imp 10583 89
imp 10584 89
all 10585
imp 10586 89
imp 10587 89
all 10588
imp 10589 89
imp 9726 9611
imp 10591 89
imp 10592 89
all 10593
imp 10594 89
imp 10595 89
all 10596
spec 9631 17 9656
= 3210 3673
imp 10599 89
all 10600
imp 10601 89
+ 3678 584
= 17 10603
imp 10604 89
all 10605
imp 10606 89
imp 10607 89
imp 10602 10608
imp 10609 89
imp 10610 89
imp 9301 10611
imp 10612 89
imp 10613 89
imp 1077 10614
imp 10615 89
imp 10616 89
all 10617
imp 10618 89
imp 10619 89
all 10620
imp 10621 89
= 4420 4608
imp 10623 89
all 10624
imp 10625 89
+ 4613 591
= 17 10627
imp 10628 89
all 10629
imp 10630 89
imp 10631 89
imp 10626 10632
imp 10633 89
imp 10634 89
imp 9685 10635
imp 10636 89
imp 10637 89
imp 1077 10638
imp 10639 89
imp 10640 89
all 10641
imp 10642 89
imp 10643 89
all 10644
imp 10645 89
= 127 10603
imp 10647 89
all 10648
imp 10649 89
imp 10650 89
imp 10602 10651
imp 10652 89
imp 10653 89
imp 9767 10654
imp 10655 89
imp 10656 89
imp 9737 10657
imp 10658 89
imp 10659 89
all 10660
imp 10661 89
spec 10644 5 2756
spec 10660 1 2756
mp 9726 10477 2756
intro 10665
mp 10581 9837 10666
intro 10667
mp 10584 10664 10668
intro 10669
mp 10662 10663 10670
intro 10671
intro 10672
mp 9713 2756 10492
mp 9727 10674 10487
intro 10675
mp 9730 10673 10676
intro 10677
mp 10591 2756 10499
intro 10679
dne 10680
mp 9610 10678 10681
intro 10682
mp 9726 2756 2756
intro 10684
intro 10685
mp 10591 2756 10686
intro 10687
dne 10688
mp 9726 10683 10689
intro 10690
mp 10592 10691 2756
mp 10646 2756 10692
intro 10693
gen 10694
mp 10594 2756 10695
intro 10696
dne 10697
mp 10622 2756 10698
intro 10699
gen 10700
mp 10597 10598 10701
intro 10702
dne 10703
intro 10704
mp 751 10705 10532
intro 10706
mp 2206 10707 10540
intro 10708
mp 2208 10709 10548
intro 10710
mp 1077 10711 10556
intro 10712
mp 2211 10713 2756
mp 10590 2756 10714
intro 10715
gen 10716
mp 2213 2756 10717
intro 10718
dne 10719
mp 9421 2756 10720
intro 10721
gen 10722
mp 2216 2756 10723
intro 10724
dne 10725
intro 10726
intro 10727
gen 10728
gen 10729
gen 10730
mp 2225 10578 10731
intro 10732
= 0 1070
imp 10734 89
all 10735
imp 10736 89
imp 10737 89
imp 1069 10738
imp 10739 89
= 0 259
imp 10741 89
all 10742
imp 10743 89
imp 10744 89
imp 257 10745
imp 10746 89
imp 440 1086
all 10748
= 0 1095
imp 10750 89
all 10751
imp 10752 89
imp 10753 89
imp 1094 10754
imp 10755 89
imp 10749 10756
imp 10749 89
= 0 1109
imp 10759 89
all 10760
imp 10761 89
imp 10762 89
imp 1108 10763
imp 10764 89
imp 10758 10765
imp 10766 89
imp 10757 10767
imp 10768 89
imp 10747 10769
imp 251 10770
all 10771
all 10772
imp 10740 89
imp 10773 10774
imp 10775 89
imp 10776 89
imp 10740 10777
imp 10778 89
imp 10779 89
all 10780
imp 10781 89
spec 2200 0 2756
* 51 0
s 10784
= 304 10785
imp 10786 89
all 10787
imp 10788 89
* 1 10785
+ 10790 0
= 0 10791
imp 10792 89
all 10793
imp 10794 89
imp 10795 89
imp 10789 10796
imp 10797 89
* 183 0
s 10799
= 7 10800
imp 10801 89
all 10802
imp 10803 89
* 1 10800
+ 10805 5
= 0 10806
imp 10807 89
all 10808
imp 10809 89
imp 10810 89
imp 10804 10811
imp 10812 89
* 271 0
s 10814
= 1090 10815
imp 10816 89
all 10817
imp 10818 89
* 1 10815
+ 10820 6
= 0 10821
imp 10822 89
all 10823
imp 10824 89
imp 10825 89
imp 10819 10826
imp 10827 89
imp 2219 10828
= 7 10815
imp 10830 89
all 10831
imp 10832 89
+ 10820 5
= 0 10834
imp 10835 89
all 10836
imp 10837 89
imp 10838 89
imp 10833 10839
imp 10840 89
imp 2220 10841
imp 10842 89
imp 10829 10843
imp 10844 89
imp 10813 10845
imp 251 10846
all 10847
all 10848
imp 10798 89
imp 10849 10850
imp 10851 89
imp 10852 89
imp 10798 10853
imp 10854 89
spec 10780 0 2756
+ 51 0
= 10857 10785
spec 10787 0 2756
= 10857 1
= 1 10785
= 10785 208
mul0 51
law 10863
refl 10785
law 10865
subst 10862 10784 0 10864 10866
subst 10861 10785 51 10867 10866
add0 51
law 10869
subst 10860 51 10785 10868 10870
mp 10858 10859 10871
intro 10872
mp 10789 2756 10873
* 0 10785
+ 10875 0
= 0 10876
spec 10793 0 2756
= 1 10876
= 10876 1
+ 0 0
add0 0
law 10882
+ 1 0
= 10876 10884
= 10875 1
* 0 51
spec 49 51 2756
= 10875 48
refl 10875
law 10890
subst 10889 10785 51 10867 10891
subst 10886 10887 0 10888 10892
refl 10876
law 10894
subst 10885 10875 0 10893 10895
subst 10880 10881 0 10883 10896
subst 10879 10876 0 10897 10895
mp 10877 10878 10898
intro 10899
mp 10795 10874 10900
intro 10901
mp 10798 2756 10902
= 184 17
imp 10904 89
all 10905
imp 10906 89
spec 196 5 2756
= 2 17
imp 10909 89
all 10910
imp 10911 89
= 737 0
imp 10913 89
all 10914
imp 10915 89
imp 112 9039
imp 10916 10917
= 634 17
imp 10919 89
all 10920
imp 10921 89
imp 123 5918
imp 10922 10923
all 10924
spec 140 6 2756
spec 10925 0 10926
spec 10918 5 10927
mp 251 10928 2756
spec 112 5 2756
mp 10912 10929 10930
mp 10907 10908 10931
intro 10932
dne 10933
intro 10934
intro 10935
gen 10936
gen 10937
mp 10849 2756 10938
mp 10798 10939 10902
intro 10940
mp 10852 10903 10941
intro 10942
mp 10855 10856 10943
intro 10944
mp 10782 10783 10945
intro 10946
gen 10947
mp 2203 10733 10948
intro 10949
imp 2275 119
imp 9421 10951
all 10952
all 10953
imp 2185 10954
all 10955
imp 8021 7007
imp 10957 89
imp 10958 89
imp 1077 10959
imp 10960 89
imp 10961 89
all 10962
imp 10963 89
imp 10964 89
all 10965
imp 10966 89
imp 8021 1931
imp 10968 89
imp 10969 89
imp 1077 10970
imp 10971 89
imp 10972 89
all 10973
imp 10974 89
imp 10975 89
all 10976
imp 10977 89
imp 10978 119
imp 10967 10979
all 10980
all 10981
ind 2185
imp 8046 206
spec 2110 17 2756
spec 10984 1 10985
mp 10978 10986 2756
subst 2277 1 0 10987 3313
spec 10984 5 10985
mp 10967 10989 2756
subst 1684 0 1 10988 10990
intro 10991
intro 10992
gen 10993
gen 10994
mp 10982 10983 10995
imp 9345 2773
imp 9424 1684
imp 10998 89
imp 10997 10999
imp 11000 89
imp 11001 89
imp 8271 11002
imp 11003 89
imp 11004 89
all 11005
imp 2085 3930
all 11007
imp 11008 209
imp 11008 89
imp 11010 119
imp 11011 89
imp 11009 11012
imp 11013 89
imp 11014 89
imp 8298 11015
imp 11016 89
imp 11017 89
all 11018
imp 11019 89
imp 9296 11020
imp 2115 1874
all 11022
imp 11023 209
imp 11023 89
imp 11025 119
imp 11026 89
imp 11024 11027
imp 11028 89
imp 11029 89
imp 8326 11030
imp 11031 89
imp 11032 89
all 11033
imp 11034 89
imp 9437 11035
all 11036
spec 2169 127 2756
spec 11037 17 11038
spec 11021 5 11039
mp 9421 11040 2756
imp 11008 2773
imp 11010 1684
imp 11043 89
imp 11042 11044
imp 11045 89
imp 11046 89
imp 8298 11047
imp 11048 89
imp 11049 89
all 11050
imp 4416 4945
all 11052
all 11053
imp 11054 7279
imp 11055 89
imp 11056 89
imp 1077 11057
imp 11058 89
imp 11059 89
all 11060
imp 11061 89
imp 11062 89
all 11063
imp 11064 89
imp 9712 209
imp 9714 119
imp 11067 89
imp 11066 11068
imp 11069 89
imp 11070 89
imp 11065 11071
imp 11072 89
imp 11073 89
all 11074
imp 11075 89
imp 9336 11076
imp 865 4945
all 11078
all 11079
imp 11080 1958
imp 11081 89
imp 11082 89
imp 1077 11083
imp 11084 89
imp 11085 89
all 11086
imp 11087 89
imp 11088 89
all 11089
imp 11090 89
imp 935 5076
all 11092
all 11093
imp 11094 1985
imp 11095 89
imp 11096 89
imp 1077 11097
imp 11098 89
imp 11099 89
all 11100
imp 11101 89
imp 11102 89
all 11103
imp 11104 89
imp 1085 1874
all 11106
imp 11107 209
imp 11107 89
imp 11109 119
imp 11110 89
imp 11108 11111
imp 11112 89
imp 11113 89
imp 11105 11114
imp 11115 89
imp 11116 89
all 11117
imp 11118 89
imp 11091 11119
all 11120
spec 2169 142 2756
spec 11121 127 11122
spec 11077 5 11123
mp 9285 11124 2756
= 127 17
= 142 1
mp 11043 2756 2756
intro 11128
intro 11129
mp 11045 2756 11130
intro 11131
dne 11132
mp 11010 11133 2756
subst 1414 17 1 11134 2942
imp 11054 7470
imp 11136 89
imp 11137 89
imp 1077 11138
imp 11139 89
imp 11140 89
all 11141
imp 11142 89
imp 11143 89
all 11144
imp 11145 89
imp 11065 1684
imp 11146 11147
imp 4451 5076
all 11149
all 11150
imp 11151 7506
imp 11152 89
imp 11153 89
imp 1077 11154
imp 11155 89
imp 11156 89
all 11157
imp 11158 89
imp 11159 89
all 11160
imp 11161 89
imp 11151 4470
imp 11163 89
imp 11164 89
imp 1077 11165
imp 11166 89
imp 11167 89
all 11168
imp 11169 89
imp 11170 89
all 11171
imp 11172 89
imp 11173 119
imp 11162 11174
all 11175
spec 11176 5 2756
spec 11148 1 11177
mp 8287 11178 2756
mp 8298 11179 2756
subst 1684 1 17 11135 11180
= 127 6
imp 11008 11182
imp 11010 1683
imp 11184 89
imp 11183 11185
mp 11184 2756 2756
intro 11187
intro 11188
mp 11186 2756 11189
intro 11190
dne 11191
mp 11010 11192 2756
subst 11127 5 17 11181 11193
mp 11126 2756 11194
intro 11195
= 183 1
mp 11042 2756 2756
intro 11198
intro 11199
mp 11045 2756 11200
intro 11201
dne 11202
mp 11008 11203 2756
subst 1414 17 208 11204 2942
= 183 208
refl 6
law 11207
subst 11206 5 1 11180 11208
subst 11197 208 17 11205 11209
mp 11183 2756 2756
intro 11211
intro 11212
mp 11186 2756 11213
intro 11214
dne 11215
mp 11008 11216 2756
subst 11127 6 17 11210 11217
mp 11126 2756 11218
intro 11219
mp 11010 11196 11220
intro 11221
dne 11222
intro 11223
mp 11046 2756 2756
intro 11225
intro 11226
mp 11048 2756 11227
intro 11228
dne 11229
mp 11046 11224 11230
intro 11231
mp 8298 2756 2756
intro 11233
intro 11234
mp 11048 2756 11235
intro 11236
dne 11237
mp 8298 11232 11238
intro 11239
mp 11049 11240 2756
mp 11126 2756 11241
intro 11242
gen 11243
mp 11051 11125 11244
intro 11245
dne 11246
intro 11247
mp 11001 2756 2756
intro 11249
intro 11250
mp 11003 2756 11251
intro 11252
dne 11253
mp 11001 11248 11254
intro 11255
mp 8271 2756 2756
intro 11257
intro 11258
mp 11003 2756 11259
intro 11260
dne 11261
mp 8271 11256 11262
intro 11263
mp 11004 11264 2756
mp 37 2756 11265
intro 11266
gen 11267
mp 11006 11041 11268
intro 11269
dne 11270
intro 11271
intro 11272
gen 11273
gen 11274
intro 11275
gen 11276
mp 10956 10996 11277
gen 11278
mp 2187 10950 11279
intro 11280
imp 11006 89
= 127 208
imp 11008 11283
= 127 1
imp 11010 11285
imp 11286 89
imp 11284 11287
imp 11288 89
imp 11289 89
imp 8298 11290
imp 11291 89
imp 11292 89
all 11293
imp 11294 89
* 635 17
s 11296
= 7 11297
imp 11298 89
all 11299
imp 11300 89
* 1 11297
+ 11302 5
= 127 11303
imp 11304 89
all 11305
imp 11306 89
imp 11307 89
imp 11301 11308
imp 11309 89
imp 11310 89
all 11311
imp 9744 89
all 11313
imp 11314 89
all 11315
spec 408 5 2756
spec 11316 1 11317
spec 406 127 11318
= 142 208
imp 9712 11320
imp 9714 11127
imp 11322 89
imp 11321 11323
imp 11324 89
imp 11325 89
imp 11065 11326
imp 11327 89
imp 11328 89
all 11329
imp 11330 89
spec 11329 1 2756
= 142 1070
imp 11333 89
all 11334
imp 11335 89
imp 11336 89
imp 1069 11337
imp 11338 89
= 584 259
imp 11340 89
all 11341
imp 11342 89
imp 11343 89
imp 257 11344
imp 11345 89
= 584 1095
imp 11347 89
all 11348
imp 11349 89
imp 11350 89
imp 1094 11351
imp 11352 89
imp 2299 11353
= 584 1109
imp 11355 89
all 11356
imp 11357 89
imp 11358 89
imp 1108 11359
imp 11360 89
imp 2301 11361
imp 11362 89
imp 11354 11363
imp 11364 89
imp 11346 11365
imp 1081 11366
all 11367
all 11368
= 184 1126
imp 11370 89
all 11371
imp 11372 89
+ 1131 17
= 142 11374
imp 11375 89
all 11376
imp 11377 89
imp 11378 89
imp 11373 11379
imp 11380 89
imp 11381 89
imp 11369 11382
imp 11383 89
imp 11384 89
imp 11339 11385
imp 11386 89
imp 11387 89
all 11388
imp 11389 89
spec 8296 17 2756
= 304 9816
imp 11392 89
all 11393
imp 11394 89
+ 9821 0
= 127 11396
imp 11397 89
all 11398
imp 11399 89
imp 11400 89
imp 11395 11401
imp 11402 89
* 271 142
s 11404
= 1090 11405
imp 11406 89
all 11407
imp 11408 89
* 1 11405
+ 11410 6
= 267 11411
imp 11412 89
all 11413
imp 11414 89
imp 11415 89
imp 11409 11416
imp 11417 89
imp 1088 11418
= 7 11405
imp 11420 89
all 11421
imp 11422 89
+ 11410 5
= 267 11424
imp 11425 89
all 11426
imp 11427 89
imp 11428 89
imp 11423 11429
imp 11430 89
imp 1104 11431
imp 11432 89
imp 11419 11433
imp 11434 89
imp 819 11435
imp 935 11436
all 11437
all 11438
imp 11439 11311
imp 11440 89
imp 11441 89
imp 11403 11442
imp 11443 89
spec 11388 5 2756
mp 11403 2756 2756
= 737 936
imp 11447 89
all 11448
imp 11449 89
= 7 456
imp 11451 89
all 11452
imp 11453 89
* 1 456
+ 11455 5
= 584 11456
imp 11457 89
all 11458
imp 11459 89
imp 11460 89
imp 11454 11461
imp 11462 89
* 2226 267
s 11464
= 1090 11465
imp 11466 89
all 11467
imp 11468 89
* 1 11465
+ 11470 6
= 584 11471
imp 11472 89
all 11473
imp 11474 89
imp 11475 89
imp 11469 11476
imp 11477 89
imp 8715 11478
= 7 11465
imp 11480 89
all 11481
imp 11482 89
+ 11470 5
= 584 11484
imp 11485 89
all 11486
imp 11487 89
imp 11488 89
imp 11483 11489
imp 11490 89
imp 8717 11491
imp 11492 89
imp 11479 11493
imp 11494 89
imp 11463 11495
imp 11450 11496
* 271 584
s 11498
= 1090 11499
imp 11500 89
all 11501
imp 11502 89
* 1 11499
+ 11504 6
= 591 11505
imp 11506 89
all 11507
imp 11508 89
imp 11509 89
imp 11503 11510
imp 11511 89
imp 4897 11512
= 7 11499
imp 11514 89
all 11515
imp 11516 89
+ 11504 5
= 591 11518
imp 11519 89
all 11520
imp 11521 89
imp 11522 89
imp 11517 11523
imp 11524 89
imp 4899 11525
imp 11526 89
imp 11513 11527
imp 11528 89
imp 600 11529
imp 3667 11530
all 11531
spec 11532 5 2756
spec 11497 1 11533
= 8953 983
imp 11535 89
all 11536
imp 11537 89
= 737 762
imp 11539 89
all 11540
imp 11541 89
+ 762 1
= 11543 5
imp 11544 89
all 11545
imp 11546 89
imp 11547 9039
imp 11542 11548
spec 10925 584 10926
spec 11549 861 11550
mp 935 11551 2756
spec 117 584 2756
mp 11538 11552 11553
mp 987 11534 11554
mp 819 11555 2756
intro 11556
intro 11557
gen 11558
gen 11559
mp 11439 2756 11560
mp 11310 11561 2756
intro 11562
mp 11441 11446 11563
intro 11564
mp 11444 11445 11565
intro 11566
mp 11390 11391 11567
intro 11568
mp 8298 2756 11569
* 991 17
s 11571
= 1090 11572
imp 11573 89
all 11574
imp 11575 89
* 1 11572
+ 11577 6
= 127 11578
imp 11579 89
all 11580
imp 11581 89
imp 11582 89
imp 11576 11583
imp 11584 89
= 634 11572
imp 11586 89
all 11587
imp 11588 89
+ 11577 142
= 127 11590
imp 11591 89
all 11592
imp 11593 89
imp 11594 89
imp 11589 11595
imp 11596 89
* 3084 127
s 11598
= 2946 11599
imp 11600 89
all 11601
imp 11602 89
* 1 11599
+ 11604 267
= 142 11605
imp 11606 89
all 11607
imp 11608 89
imp 11609 89
imp 11603 11610
imp 11611 89
= 7 11599
imp 11613 89
all 11614
imp 11615 89
+ 11604 5
= 142 11617
imp 11618 89
all 11619
imp 11620 89
imp 11621 89
imp 11616 11622
imp 11623 89
imp 11624 11127
imp 11612 11625
* 3671 142
s 11627
= 184 11628
imp 11629 89
all 11630
imp 11631 89
* 1 11628
+ 11633 17
= 267 11634
imp 11635 89
all 11636
imp 11637 89
imp 11638 89
imp 11632 11639
imp 11640 89
= 7 11628
imp 11642 89
all 11643
imp 11644 89
+ 11633 5
= 267 11646
imp 11647 89
all 11648
imp 11649 89
imp 11650 89
imp 11645 11651
imp 11652 89
imp 11653 119
imp 11641 11654
all 11655
= 184 456
imp 11657 89
all 11658
imp 11659 89
+ 11455 17
= 584 11661
imp 11662 89
all 11663
imp 11664 89
imp 11665 89
imp 11660 11666
imp 11667 89
imp 11463 119
imp 11668 11669
all 11670
all 11671
= 591 534
imp 11673 89
all 11674
imp 11675 89
imp 11676 89
imp 532 11677
imp 11678 89
= 591 689
imp 11680 89
all 11681
imp 11682 89
imp 11683 89
imp 688 11684
imp 11685 89
imp 11686 119
imp 11679 11687
all 11688
all 11689
all 11690
spec 702 17 2756
spec 11691 5 11692
spec 11672 633 11693
spec 11656 127 11694
spec 11626 208 11695
mp 11597 11696 2756
imp 11008 11585
= 7 11572
imp 11699 89
all 11700
imp 11701 89
+ 11577 5
= 127 11703
imp 11704 89
all 11705
imp 11706 89
imp 11707 89
imp 11702 11708
imp 11709 89
imp 11010 11710
imp 11711 89
imp 11698 11712
= 2946 635
imp 11714 89
all 11715
imp 11716 89
= 3210 861
imp 11718 89
all 11719
imp 11720 89
* 861 127
s 11722
= 7 11723
imp 11724 89
all 11725
imp 11726 89
* 1 11723
+ 11728 5
= 142 11729
imp 11730 89
all 11731
imp 11732 89
imp 11733 89
imp 11727 11734
imp 11735 89
= 1090 11599
imp 11737 89
all 11738
imp 11739 89
+ 11604 6
= 142 11741
imp 11742 89
all 11743
imp 11744 89
imp 11745 89
imp 11740 11746
imp 11747 89
imp 9712 11748
imp 9714 11624
imp 11750 89
imp 11749 11751
imp 11752 89
imp 11736 11753
imp 11721 11754
imp 987 11436
all 11756
spec 11757 142 2756
spec 11755 1 11758
spec 107 633 2756
mp 11717 11759 11760
mp 11310 11761 2756
mp 11698 2756 2756
intro 11763
intro 11764
mp 11713 11762 11765
intro 11766
dne 11767
mp 11008 11768 2756
mp 11585 11697 11769
intro 11770
mp 11284 2756 11771
spec 11626 1 11695
mp 11597 11773 2756
mp 11711 2756 2756
intro 11775
intro 11776
mp 11713 11762 11777
intro 11778
dne 11779
mp 11010 11780 2756
mp 11710 11774 11781
intro 11782
mp 11286 11772 11783
intro 11784
mp 11289 11570 11785
intro 11786
mp 11292 11332 11787
intro 11788
mp 11331 2756 11789
intro 11790
gen 11791
mp 11312 11319 11792
intro 11793
dne 11794
intro 11795
mp 1957 2756 2756
intro 11797
intro 11798
mp 2128 2756 11799
intro 11800
dne 11801
mp 1957 11796 11802
intro 11803
mp 2127 2756 2756
intro 11805
intro 11806
mp 2128 2756 11807
intro 11808
dne 11809
mp 2127 11804 11810
intro 11811
mp 2129 2756 2756
intro 11813
intro 11814
mp 2131 2756 11815
intro 11816
dne 11817
mp 2129 11812 11818
intro 11819
mp 2131 2756 10553
intro 11821
dne 11822
mp 1077 11820 11823
intro 11824
mp 2132 11825 2756
mp 11295 2756 11826
intro 11827
gen 11828
mp 2134 2756 11829
intro 11830
dne 11831
mp 11282 2756 11832
intro 11833
gen 11834
mp 2137 2756 11835
intro 11836
dne 11837
intro 11838
gen 11839
gen 11840
gen 11841
mp 2170 11281 11842
intro 11843
= 634 9816
imp 11845 89
all 11846
imp 11847 89
+ 9821 142
= 127 11849
imp 11850 89
all 11851
imp 11852 89
imp 11853 89
imp 11848 11854
imp 11855 89
imp 9829 11285
imp 11856 11857
= 184 9787
imp 11859 89
all 11860
imp 11861 89
+ 9792 17
= 142 11863
imp 11864 89
all 11865
imp 11866 89
imp 11867 89
imp 11862 11868
imp 11869 89
= 7 9787
imp 11871 89
all 11872
imp 11873 89
+ 9792 5
= 142 11875
imp 11876 89
all 11877
imp 11878 89
imp 11879 89
imp 11874 11880
imp 11881 89
imp 11882 119
imp 11870 11883
all 11884
= 584 534
imp 11886 89
all 11887
imp 11888 89
imp 11889 89
imp 532 11890
imp 11891 89
= 584 689
imp 11893 89
all 11894
imp 11895 89
imp 11896 89
imp 688 11897
imp 11898 89
imp 11899 119
imp 11892 11900
all 11901
all 11902
all 11903
spec 702 5 2756
spec 11904 1 11905
spec 700 0 11906
spec 11885 17 11907
spec 11858 0 11908
mp 1930 11909 2756
mp 1077 11910 2756
intro 11911
mp 1930 2756 2756
intro 11913
intro 11914
mp 2098 2756 11915
intro 11916
dne 11917
mp 1930 11912 11918
intro 11919
mp 2097 2756 2756
intro 11921
intro 11922
mp 2098 2756 11923
intro 11924
dne 11925
mp 2097 11920 11926
intro 11927
mp 2099 2756 2756
intro 11929
intro 11930
mp 2101 2756 11931
intro 11932
dne 11933
mp 2099 11928 11934
intro 11935
mp 2101 2756 10553
intro 11937
dne 11938
mp 1077 11936 11939
intro 11940
mp 2102 11941 2756
mp 1413 2756 11942
intro 11943
gen 11944
mp 2104 2756 11945
intro 11946
dne 11947
mp 1433 2756 11948
intro 11949
gen 11950
mp 2107 2756 11951
intro 11952
dne 11953
intro 11954
gen 11955
gen 11956
mp 2111 11844 11957
intro 11958
spec 2066 1 2756
+ 51 69
+ 0 70
= 11961 11962
imp 11963 89
all 11964
imp 11965 89
imp 11966 89
all 11967
imp 11968 89
spec 1543 1 2756
spec 1542 51 11970
* 142 267
+ 11972 69
= 11973 11962
imp 11974 89
all 11975
imp 11976 89
imp 11977 89
all 11978
imp 11979 89
+ 11972 70
= 11961 11981
imp 11982 89
all 11983
imp 11984 89
imp 11985 89
all 11986
imp 11987 89
+ 51 163
* 267 584
+ 11990 326
= 11989 11991
imp 11992 89
all 11993
imp 11994 89
imp 11995 89
all 11996
imp 11997 89
+ 11990 163
= 11999 2375
imp 12000 89
all 12001
imp 12002 89
imp 12003 89
all 12004
imp 12005 89
= 11989 2375
imp 12007 89
all 12008
imp 12009 89
imp 12010 89
all 12011
imp 12012 89
imp 12006 12013
imp 11998 12014
+ 51 1576
= 12016 1588
imp 12017 89
all 12018
imp 12019 89
imp 12020 89
all 12021
imp 12022 89
= 12016 1579
imp 12024 89
all 12025
imp 12026 89
imp 12027 89
all 12028
imp 12029 89
imp 1586 12030
imp 12023 12031
all 12032
spec 1574 1 2756
spec 1573 51 12034
spec 12033 1821 12035
spec 12015 0 12036
= 11973 2070
imp 12038 89
all 12039
imp 12040 89
imp 12041 89
all 12042
imp 12043 89
= 1533 11991
imp 12045 89
all 12046
imp 12047 89
imp 12048 89
all 12049
imp 12050 89
imp 12006 12051
spec 1598 1 2756
spec 1597 1821 12053
spec 12052 51 12054
+ 11972 163
+ 51 326
= 12056 12057
imp 12058 89
all 12059
imp 12060 89
imp 12061 89
all 12062
imp 12063 89
+ 11990 1576
= 12065 1579
imp 12066 89
all 12067
imp 12068 89
imp 12069 89
all 12070
imp 12071 89
imp 12072 12006
imp 1478 12073
= 326 142
imp 12075 89
all 12076
imp 12077 89
imp 1562 1586
imp 12078 12079
all 12080
spec 1608 1 2756
spec 1607 5 12082
spec 12081 1821 12083
spec 12074 51 12084
mp 356 12085 2756
mp 12064 12086 2756
mp 12044 12055 12087
mp 11988 12037 12088
= 59 2068
imp 12090 89
all 12091
imp 12092 89
spec 1611 1 2756
spec 1610 1821 12094
= 70 1576
imp 12096 89
all 12097
imp 12098 89
imp 1474 12099
spec 337 1 2756
spec 336 17 12101
spec 12100 127 12102
mp 488 12103 2756
mp 12093 12095 12104
mp 11980 12089 12105
mp 11969 11971 12106
mp 2065 11960 12107
intro 12108
intro 12109
gen 12110
intro 12111
gen 12112
gen 12113
gen 12114
mp 2081 11959 12115
intro 12116
spec 1469 1 2756
spec 1468 51 12118
mp 2065 12119 2756
mp 97 12120 3913
intro 12121
gen 12122
mp 2067 12117 12123
intro 12124
spec 1317 1 2756
intro 12126
intro 12127
intro 12128
intro 12129
gen 12130
mp 2061 12125 12131
intro 12132
imp 2905 2306
all 12134
all 12135
= 2946 3638
imp 12137 89
all 12138
imp 12139 89
+ 3643 267
= 17 12141
imp 12142 89
all 12143
imp 12144 89
imp 12145 89
imp 12140 12146
imp 12147 89
imp 12148 89
imp 12136 12149
imp 12150 89
imp 12151 89
imp 1077 12152
imp 12153 89
imp 12154 89
all 12155
imp 12156 89
imp 12157 89
all 12158
imp 12159 89
imp 2511 4249
imp 12161 89
imp 12162 89
all 12163
imp 12164 89
= 1578 5
imp 12166 89
all 12167
imp 12168 89
imp 12165 12169
imp 12169 12165
imp 12171 89
imp 12170 12172
imp 12173 89
all 12174
imp 12175 89
imp 565 12176
imp 12177 89
+ 142 1747
= 2513 12179
imp 12180 89
all 12181
imp 12182 89
imp 12183 89
all 12184
imp 12185 89
imp 12186 89
imp 2511 12187
imp 12188 89
imp 12189 89
imp 583 12190
imp 12191 89
imp 12192 89
all 12193
imp 12194 89
imp 12195 89
all 12196
imp 12197 89
imp 1382 12198
imp 1677 12199
imp 12178 12200
imp 12160 12201
imp 3889 12202
= 634 4422
imp 12204 89
all 12205
imp 12206 89
+ 4427 142
= 17 12208
imp 12209 89
all 12210
imp 12211 89
imp 12212 89
imp 12207 12213
imp 12214 89
imp 12215 89
imp 4907 12216
imp 12217 89
imp 12218 89
imp 1077 12219
imp 12220 89
imp 12221 89
all 12222
imp 12223 89
imp 12224 89
all 12225
imp 12226 89
imp 4877 1202
imp 1202 4877
imp 12229 89
imp 12228 12230
imp 12231 89
all 12232
imp 12233 89
imp 313 12234
imp 12235 89
= 2811 7301
imp 12237 89
all 12238
imp 12239 89
imp 12240 89
all 12241
imp 12242 89
imp 12243 89
imp 4749 12244
imp 12245 89
imp 12246 89
imp 1222 12247
imp 12248 89
imp 12249 89
all 12250
imp 12251 89
imp 12252 89
all 12253
imp 12254 89
imp 4261 12255
imp 2795 12256
imp 12236 12257
imp 12227 12258
imp 4404 12259
all 12260
imp 4948 7506
imp 12262 89
imp 12263 89
imp 1077 12264
imp 12265 89
imp 12266 89
all 12267
imp 12268 89
imp 12269 89
all 12270
imp 12271 89
imp 1181 4333
imp 12273 89
imp 12274 89
all 12275
imp 12276 89
imp 12277 1202
imp 1202 12277
imp 12279 89
imp 12278 12280
imp 12281 89
all 12282
imp 12283 89
imp 313 12284
imp 12285 89
imp 1181 5035
imp 12287 89
imp 12288 89
imp 1222 12289
imp 12290 89
imp 12291 89
all 12292
imp 12293 89
imp 12294 89
all 12295
imp 12296 89
imp 4315 12297
imp 2886 12298
imp 12286 12299
imp 12272 12300
imp 4400 12301
all 12302
all 12303
spec 1250 127 2756
spec 12304 17 12305
spec 12261 5 12306
spec 12203 1 12307
intro 12308
intro 12309
intro 12310
intro 12311
gen 12312
gen 12313
gen 12314
gen 12315
mp 2056 12133 12316
intro 12317
imp 2017 1915
all 12319
all 12320
imp 12321 2036
imp 12322 89
imp 12323 89
imp 247 12324
imp 12325 89
imp 12326 89
all 12327
imp 12328 89
imp 12329 89
all 12330
imp 12331 89
s 2068
+ 12333 1
= 12334 2022
imp 12335 89
all 12336
imp 12337 89
+ 2027 2068
= 17 12339
imp 12340 89
all 12341
imp 12342 89
imp 12343 89
imp 12338 12344
imp 12345 89
imp 12346 89
imp 12321 12347
imp 12348 89
imp 12349 89
imp 247 12350
imp 12351 89
imp 12352 89
all 12353
imp 12354 89
imp 12355 89
all 12356
imp 12357 89
imp 1942 12358
spec 902 1 2756
spec 901 0 12360
spec 12359 51 12361
spec 302 1 2756
mp 302 12362 12363
subst 12332 55 1 3549 12364
gen 12365
mp 2048 12318 12366
intro 12367
imp 1969 317
all 12369
imp 2010 12370
all 12371
imp 1942 317
all 12373
ind 2010
imp 7032 917
spec 1944 5 2756
spec 12376 1 12377
mp 1942 12378 2756
subst 2277 1 51 12379 3313
spec 107 51 2756
subst 317 51 1 12380 12381
intro 12382
gen 12383
mp 12374 12375 12384
* 1 142
= 5 12386
imp 12387 89
imp 1345 12388
imp 12389 89
imp 12390 89
all 12391
imp 12392 89
imp 6985 12393
imp 865 1167
all 12395
all 12396
imp 12397 1958
imp 12398 89
imp 12399 89
imp 247 12400
imp 12401 89
imp 12402 89
all 12403
imp 12404 89
imp 12405 89
all 12406
imp 12407 89
imp 935 2497
all 12409
all 12410
imp 12411 1985
imp 12412 89
imp 12413 89
imp 247 12414
imp 12415 89
imp 12416 89
all 12417
imp 12418 89
imp 12419 89
all 12420
imp 12421 89
= 5 7113
imp 12423 89
imp 12422 12424
imp 12425 89
imp 12426 89
all 12427
imp 12428 89
imp 12408 12429
all 12430
spec 2007 17 2756
spec 12431 5 12432
spec 12394 1 12433
mp 1969 12434 2756
mp 1998 2756 2756
intro 12436
intro 12437
mp 2000 2756 12438
intro 12439
dne 12440
subst 1434 5 1997 12441 7081
spec 324 1 2756
spec 323 127 12443
imp 1345 317
spec 12445 1 2756
mp 1996 2756 2756
intro 12447
intro 12448
mp 2000 2756 12449
intro 12450
dne 12451
mp 1996 12446 12452
mp 317 12444 12453
mp 432 12454 2756
subst 317 1997 5 12442 12455
mp 313 2756 12456
intro 12457
gen 12458
mp 2003 12435 12459
intro 12460
dne 12461
intro 12462
gen 12463
intro 12464
gen 12465
mp 12372 12385 12466
intro 12467
gen 12468
mp 2013 12368 12469
intro 12470
= 17 12386
imp 12472 89
imp 1345 12473
imp 12474 89
imp 12475 89
all 12476
imp 12477 89
= 127 7113
imp 12479 89
imp 7218 12480
imp 12481 89
imp 12482 89
all 12483
imp 12484 89
= 142 7148
imp 12486 89
imp 7290 12487
imp 12488 89
imp 12489 89
all 12490
imp 12491 89
spec 12490 1 2756
= 142 240
imp 12494 89
all 12495
imp 12496 89
imp 12497 89
imp 238 12498
imp 12499 89
= 584 1159
imp 12501 89
all 12502
imp 12503 89
imp 12504 89
imp 1158 12505
imp 12506 89
imp 11346 12507
imp 1081 12508
all 12509
all 12510
imp 12511 11382
imp 12512 89
imp 12513 89
imp 12500 12514
imp 12515 89
imp 12516 89
all 12517
imp 12518 89
spec 7216 17 2756
= 232 9816
imp 12521 89
all 12522
imp 12523 89
+ 9821 51
= 127 12525
imp 12526 89
all 12527
imp 12528 89
imp 12529 89
imp 12524 12530
imp 12531 89
= 1353 11405
imp 12533 89
all 12534
imp 12535 89
+ 11410 1351
= 267 12537
imp 12538 89
all 12539
imp 12540 89
imp 12541 89
imp 12536 12542
imp 12543 89
imp 819 12544
imp 935 12545
all 12546
all 12547
imp 12548 11311
imp 12549 89
imp 12550 89
imp 12532 12551
imp 12552 89
spec 12517 5 2756
mp 12532 2756 2756
= 1154 11465
imp 12556 89
all 12557
imp 12558 89
+ 11470 1152
= 584 12560
imp 12561 89
all 12562
imp 12563 89
imp 12564 89
imp 12559 12565
imp 12566 89
imp 11463 12567
imp 11450 12568
= 2484 11499
imp 12570 89
all 12571
imp 12572 89
+ 11504 2482
= 591 12574
imp 12575 89
all 12576
imp 12577 89
imp 12578 89
imp 12573 12579
imp 12580 89
imp 600 12581
imp 3667 12582
all 12583
spec 12584 5 2756
spec 12569 1 12585
mp 987 12586 11554
mp 819 12587 2756
intro 12588
intro 12589
gen 12590
gen 12591
mp 12548 2756 12592
mp 11310 12593 2756
intro 12594
mp 12550 12555 12595
intro 12596
mp 12553 12554 12597
intro 12598
mp 12519 12520 12599
intro 12600
mp 7218 2756 12601
= 1902 11572
imp 12603 89
all 12604
imp 12605 89
+ 11577 1900
= 127 12607
imp 12608 89
all 12609
imp 12610 89
imp 12611 89
imp 12606 12612
imp 12613 89
spec 11626 7113 11695
mp 11597 12615 2756
= 832 11599
imp 12617 89
all 12618
imp 12619 89
+ 11604 830
= 142 12621
imp 12622 89
all 12623
imp 12624 89
imp 12625 89
imp 12620 12626
imp 12627 89
imp 11736 12628
imp 11721 12629
imp 987 12545
all 12631
spec 12632 142 2756
spec 12630 1 12633
mp 11717 12634 11760
mp 11310 12635 2756
mp 12614 12616 12636
mp 12479 12602 12637
intro 12638
mp 12482 12493 12639
intro 12640
mp 12492 2756 12641
intro 12642
gen 12643
mp 11312 11319 12644
intro 12645
dne 12646
intro 12647
mp 1959 2756 11799
intro 12649
dne 12650
mp 1957 12648 12651
intro 12652
mp 868 2756 2756
intro 12654
intro 12655
mp 1959 2756 12656
intro 12657
dne 12658
mp 868 12653 12659
intro 12660
mp 1960 2756 2756
intro 12662
intro 12663
mp 1962 2756 12664
intro 12665
dne 12666
mp 1960 12661 12667
intro 12668
mp 247 2756 2756
intro 12670
intro 12671
mp 1962 2756 12672
intro 12673
dne 12674
mp 247 12669 12675
intro 12676
mp 1963 12677 2756
mp 12485 2756 12678
intro 12679
gen 12680
mp 1965 2756 12681
intro 12682
dne 12683
mp 12478 2756 12684
intro 12685
gen 12686
mp 1968 2756 12687
intro 12688
dne 12689
intro 12690
gen 12691
gen 12692
gen 12693
mp 2008 12471 12694
intro 12695
= 5 51
= 17 51
spec 11858 51 11908
mp 1930 12699 2756
mp 247 12700 2756
intro 12701
mp 1932 2756 11915
intro 12703
dne 12704
mp 1930 12702 12705
intro 12706
mp 1918 2756 2756
intro 12708
intro 12709
mp 1932 2756 12710
intro 12711
dne 12712
mp 1918 12707 12713
intro 12714
mp 1933 2756 2756
intro 12716
intro 12717
mp 1935 2756 12718
intro 12719
dne 12720
mp 1933 12715 12721
intro 12722
mp 1935 2756 12672
intro 12724
dne 12725
mp 247 12723 12726
intro 12727
mp 1936 12728 2756
mp 12698 2756 12729
intro 12730
gen 12731
mp 1938 2756 12732
intro 12733
dne 12734
mp 12697 2756 12735
intro 12736
gen 12737
mp 1941 2756 12738
intro 12739
dne 12740
intro 12741
gen 12742
gen 12743
mp 1945 12696 12744
intro 12745
imp 7218 4249
imp 12747 89
imp 12748 89
all 12749
imp 12750 89
imp 2422 1985
imp 12752 89
imp 12753 89
imp 247 12754
imp 12755 89
imp 12756 89
all 12757
imp 12758 89
imp 12759 89
all 12760
imp 12761 89
imp 12762 4261
imp 1774 12763
imp 12751 12764
imp 7290 4308
imp 12766 89
imp 12767 89
all 12768
imp 12769 89
= 25 267
imp 12771 89
all 12772
imp 12773 89
imp 12774 4316
imp 12770 12775
all 12776
imp 5877 4333
imp 12778 89
imp 12779 89
all 12780
imp 12781 89
imp 4749 4340
imp 447 12783
imp 12782 12784
all 12785
all 12786
imp 1345 5145
imp 12788 89
imp 12789 89
all 12790
imp 12791 89
imp 1380 5272
imp 447 12793
imp 12792 12794
all 12795
all 12796
all 12797
spec 1389 142 2756
spec 12798 127 12799
spec 12787 17 12800
spec 12777 5 12801
spec 12765 1 12802
intro 12803
intro 12804
intro 12805
intro 12806
gen 12807
gen 12808
gen 12809
gen 12810
gen 12811
mp 1899 12746 12812
intro 12813
spec 2218 1 2756
mp 488 12815 2756
mp 356 12816 2756
intro 12817
intro 12818
gen 12819
intro 12820
gen 12821
gen 12822
mp 1890 12814 12823
intro 12824
spec 3921 1 2756
+ 142 69
= 12827 11962
imp 12828 89
all 12829
imp 12830 89
imp 12831 89
all 12832
imp 12833 89
spec 1542 17 11970
+ 127 69
= 12836 11962
imp 12837 89
all 12838
imp 12839 89
imp 12840 89
all 12841
imp 12842 89
+ 127 70
= 12827 12844
imp 12845 89
all 12846
imp 12847 89
imp 12848 89
all 12849
imp 12850 89
+ 267 163
= 12852 1709
imp 12853 89
all 12854
imp 12855 89
imp 12856 89
all 12857
imp 12858 89
+ 142 163
= 12860 2375
imp 12861 89
all 12862
imp 12863 89
imp 12864 89
all 12865
imp 12866 89
= 12852 2375
imp 12868 89
all 12869
imp 12870 89
imp 12871 89
all 12872
imp 12873 89
imp 12867 12874
imp 12859 12875
+ 584 1576
= 12877 1588
imp 12878 89
all 12879
imp 12880 89
imp 12881 89
all 12882
imp 12883 89
= 12877 1579
imp 12885 89
all 12886
imp 12887 89
imp 12888 89
all 12889
imp 12890 89
imp 1586 12891
imp 12884 12892
all 12893
spec 1573 17 12034
spec 12894 5 12895
spec 12876 0 12896
+ 142 70
= 12836 12898
imp 12899 89
all 12900
imp 12901 89
imp 12902 89
all 12903
imp 12904 89
imp 12867 1716
spec 1597 5 12053
spec 12906 17 12907
imp 3963 12867
imp 3876 12909
= 326 584
imp 12911 89
all 12912
imp 12913 89
imp 2442 1586
imp 12914 12915
all 12916
spec 1607 127 12082
spec 12917 5 12918
spec 12910 17 12919
mp 569 12920 2756
imp 3929 4021
spec 3981 17 3982
spec 12922 5 12923
mp 1553 12924 2756
mp 3955 12921 12925
mp 12905 12908 12926
mp 12851 12897 12927
spec 1610 5 12094
mp 356 12929 2756
mp 12843 12928 12930
mp 12834 12835 12931
mp 488 12826 12932
mp 569 12933 2756
intro 12934
intro 12935
gen 12936
intro 12937
intro 12938
gen 12939
gen 12940
gen 12941
mp 1883 12825 12942
intro 12943
spec 92 5 2756
subst 1202 5 1 2756 12945
intro 12946
gen 12947
gen 12948
mp 1873 12944 12949
intro 12950
+ 7724 1778
= 12952 2387
imp 12953 89
all 12954
imp 12955 89
imp 12956 89
all 12957
imp 12958 89
imp 12959 89
imp 1677 12960
imp 12961 89
imp 12962 89
all 12963
imp 12964 89
= 12952 4014
imp 12966 89
all 12967
imp 12968 89
imp 12969 89
all 12970
imp 12971 89
imp 12972 89
all 12973
= 326 267
imp 12975 89
all 12976
imp 12977 89
imp 440 569
imp 1270 12979
all 12980
imp 12981 89
imp 12078 12982
imp 12983 89
imp 12984 89
imp 12978 12985
imp 12986 89
imp 1270 356
imp 2085 12988
all 12989
imp 12990 89
imp 440 12991
imp 12992 89
imp 12993 89
imp 1270 12994
imp 12995 89
+ 1745 1182
= 12997 3891
imp 12998 89
all 12999
imp 13000 89
imp 13001 89
all 13002
imp 13003 89
imp 13004 89
all 13005
imp 13006 89
imp 3889 13007
imp 12996 13008
imp 2115 1721
all 13010
imp 13011 89
imp 356 13012
imp 13013 89
imp 13014 89
imp 2085 13015
imp 13016 89
* 795 17
+ 13018 1576
= 13019 1588
imp 13020 89
all 13021
imp 13022 89
imp 13023 89
all 13024
imp 13025 89
imp 13026 89
all 13027
imp 13028 89
imp 313 13029
imp 13017 13030
all 13031
spec 1817 142 2756
spec 13032 127 13033
spec 13009 17 13034
mp 12987 13035 2756
mp 432 13036 2756
= 12997 7698
imp 13038 89
all 13039
imp 13040 89
imp 13041 89
all 13042
imp 13043 89
imp 13044 89
imp 2795 13045
imp 13046 89
imp 13047 89
all 13048
imp 13049 89
= 267 0
* 5 17
= 1 13052
imp 13051 13053
+ 2386 5
= 13055 1821
imp 13056 89
all 13057
imp 13058 89
imp 13059 89
imp 2795 13060
imp 13061 89
imp 4404 13062
imp 13063 89
imp 13054 13064
imp 13065 89
imp 13066 89
all 13067
= 1 1821
imp 1433 13069
= 1436 2068
imp 13071 89
all 13072
imp 13073 89
imp 13074 89
imp 451 13075
imp 13076 89
imp 313 13077
imp 13078 89
imp 13070 13079
imp 13080 89
imp 13081 89
all 13082
imp 13083 89
spec 1451 64 2756
spec 13084 142 13085
+ 13018 2512
+ 584 1747
= 13087 13088
imp 13089 89
all 13090
imp 13091 89
imp 13092 89
all 13093
imp 13094 89
imp 13095 89
imp 2886 13096
imp 13097 89
imp 13098 89
all 13099
imp 13100 89
spec 13099 1 2756
mp 13063 2756 2756
intro 13103
intro 13104
mp 13065 2756 13105
intro 13106
dne 13107
mp 4404 13108 2756
mp 2795 2756 2756
intro 13110
intro 13111
mp 13061 13109 13112
intro 13113
dne 13114
mp 2795 2756 13115
* 762 2068
+ 13117 1182
= 13118 7698
imp 13119 89
all 13120
imp 13121 89
imp 13122 89
all 13123
imp 13124 89
+ 13117 1184
= 12997 13126
imp 13127 89
all 13128
imp 13129 89
imp 13130 89
all 13131
imp 13132 89
* 795 127
+ 13134 2512
* 795 11972
+ 13136 1747
= 13135 13137
imp 13138 89
all 13139
imp 13140 89
imp 13141 89
all 13142
imp 13143 89
+ 13136 2512
= 13145 7655
imp 13146 89
all 13147
imp 13148 89
imp 13149 89
all 13150
imp 13151 89
= 13135 7655
imp 13153 89
all 13154
imp 13155 89
imp 13156 89
all 13157
imp 13158 89
imp 13152 13159
imp 13144 13160
* 2293 142
+ 13162 2810
= 13163 7674
imp 13164 89
all 13165
imp 13166 89
imp 13167 89
all 13168
imp 13169 89
= 13163 7340
imp 13171 89
all 13172
imp 13173 89
imp 13174 89
all 13175
imp 13176 89
imp 7347 13177
imp 13170 13178
all 13179
* 584 13052
= 6421 7310
imp 13182 89
all 13183
imp 13184 89
imp 13185 89
all 13186
imp 13187 89
imp 13188 7488
imp 7355 13189
all 13190
all 13191
spec 1574 267 2756
spec 13192 2386 13193
spec 13180 13181 13194
spec 13161 127 13195
+ 2068 1184
= 1183 13197
imp 13198 89
all 13199
imp 13200 89
imp 13201 89
all 13202
imp 13203 89
+ 11972 1747
= 7654 13205
imp 13206 89
all 13207
imp 13208 89
imp 13209 89
all 13210
imp 13211 89
+ 1821 2512
* 17 11972
+ 13214 1747
= 13213 13215
imp 13216 89
all 13217
imp 13218 89
imp 13219 89
all 13220
imp 13221 89
imp 13212 13222
+ 1819 2906
+ 1821 2908
= 13224 13225
imp 13226 89
all 13227
imp 13228 89
imp 13229 89
all 13230
imp 13231 89
imp 7355 13232
all 13233
all 13234
spec 1833 267 2756
spec 13235 1 13236
spec 7801 13052 13237
spec 13223 584 13238
= 584 0
imp 13240 13069
+ 1184 5
= 13242 2068
imp 13243 89
all 13244
imp 13245 89
imp 13246 89
imp 2886 13247
imp 13248 89
imp 4400 13249
imp 13250 89
imp 13241 13251
imp 13252 89
= 2513 13205
imp 13254 89
all 13255
imp 13256 89
imp 13257 89
all 13258
imp 13259 89
imp 13253 13260
= 1 2068
imp 1433 13262
= 1436 11972
imp 13264 89
all 13265
imp 13266 89
imp 13267 89
imp 451 13268
imp 13269 89
imp 313 13270
imp 13271 89
imp 13263 13272
imp 13273 89
imp 13274 12051
all 13275
spec 1719 13052 2756
spec 13276 267 13277
spec 13261 1 13278
mp 13066 13279 2756
mp 13204 13239 13280
mp 13133 13196 13281
+ 7645 1747
= 2513 13283
imp 13284 89
all 13285
imp 13286 89
imp 13287 89
all 13288
imp 13289 89
* 1778 17
* 7724 127
= 13292 1
* 17 584
* 5 13294
* 591 1821
= 1 13296
= 13296 1
* 5 1849
* 17 1752
= 13300 70
= 1184 7182
spec 66 584 2756
spec 13302 17 13303
refl 13299
law 13305
subst 13301 1849 13294 13304 13306
* 1900 17
* 17 591
* 13309 1
* 17 1184
= 13310 13311
* 163 1
* 127 59
= 13313 13314
all 13315
spec 86 5 2756
spec 13316 584 13317
spec 13312 17 13318
= 13292 1997
spec 13302 5 13303
refl 13291
law 13322
subst 13320 1778 1900 13321 13323
= 1 13292
* 7724 1
* 591 70
= 13326 13327
* 2512 1
* 762 59
= 13329 13330
all 13331
spec 86 584 2756
spec 13332 5 13333
spec 13328 17 13334
subst 13325 13291 13181 13335 13323
subst 13298 13291 13308 13324 13336
subst 13298 13308 13299 13319 13337
subst 13298 13299 13295 13307 13338
refl 13181
law 13340
subst 13297 13181 13295 13339 13341
* 13309 127
= 13343 1
subst 13344 13299 13295 13307 13319
subst 13293 13308 13295 13345 13324
subst 13293 13295 13181 13342 13346
* 762 127
+ 13348 1182
+ 584 1184
= 13349 13350
imp 13351 89
all 13352
imp 13353 89
imp 13354 89
all 13355
imp 13356 89
* 795 142
+ 13358 2512
+ 591 1747
= 13359 13360
imp 13361 89
all 13362
imp 13363 89
imp 13364 89
all 13365
imp 13366 89
* 13358 17
+ 13368 2512
+ 7724 1747
= 13369 13370
imp 13371 89
all 13372
imp 13373 89
imp 13374 89
all 13375
imp 13376 89
imp 13367 13377
* 2293 267
+ 13379 2810
= 13380 7674
imp 13381 89
all 13382
imp 13383 89
imp 13384 89
all 13385
imp 13386 89
* 13379 17
+ 13388 2810
= 13389 7737
imp 13390 89
all 13391
imp 13392 89
imp 13393 89
all 13394
imp 13395 89
imp 13387 13396
all 13397
+ 161 2906
= 13399 7365
imp 13400 89
all 13401
imp 13402 89
imp 13403 89
all 13404
imp 13405 89
imp 7355 13406
all 13407
all 13408
spec 1847 267 2756
spec 13409 1778 13410
spec 13398 142 13411
spec 13378 17 13412
mp 13357 13413 2756
subst 13290 13291 13181 13347 13414
subst 13152 161 127 2756 13415
mp 13125 13282 13416
mp 13044 13116 13417
intro 13418
mp 13047 13102 13419
intro 13420
mp 13101 2756 13421
intro 13422
gen 13423
mp 13068 13086 13424
intro 13425
dne 13426
mp 13050 2756 13427
intro 13428
gen 13429
mp 12974 13037 13430
intro 13431
dne 13432
mp 12965 2756 13433
intro 13434
gen 13435
mp 1455 2756 13436
intro 13437
dne 13438
intro 13439
intro 13440
intro 13441
gen 13442
gen 13443
gen 13444
gen 13445
mp 1870 12951 13446
intro 13447
* 584 421
+ 1754 13449
= 13450 7609
imp 13451 89
all 13452
imp 13453 89
spec 7625 69 2756
* 267 69
+ 161 13456
* 267 70
+ 421 13458
= 13457 13459
spec 13452 70 2756
= 13450 1
* 1545 17
+ 267 1849
* 13464 127
= 13465 1
* 1546 17
* 3956 127
= 13468 1
* 1 7779
+ 13470 1821
* 584 163
+ 1668 13472
= 1 13473
= 13473 1
+ 1821 13470
+ 2068 1
+ 1 2068
= 13477 13478
spec 15 1821 2756
spec 13479 13470 13480
+ 1821 13458
+ 2068 13472
= 13483 13477
= 13472 1
* 1 17
* 267 13486
* 5 127
* 584 13488
= 13489 1
* 1 1776
* 5 1775
= 13492 59
= 2386 7148
spec 66 267 2756
spec 13494 17 13495
refl 13491
law 13497
subst 13493 1776 7779 13496 13498
* 7113 17
* 1900 1
* 5 2386
= 13501 13502
spec 86 1 2756
spec 85 267 13504
spec 13503 17 13505
* 1025 17
* 1778 127
= 13508 1997
spec 13494 1 13495
refl 13507
law 13511
subst 13509 1025 7113 13510 13512
= 1 13508
* 1778 1
* 584 59
= 13515 13516
* 1182 1
* 591 59
= 13518 13519
all 13520
spec 86 267 2756
spec 13521 1 13522
spec 13517 17 13523
subst 13514 13507 13487 13524 13512
subst 13490 13507 13500 13513 13525
subst 13490 13500 13491 13506 13526
subst 13490 13491 13470 13499 13527
= 13472 2386
= 326 1997
spec 66 17 2756
spec 13530 1 13531
refl 13458
law 13533
subst 13529 70 13486 13532 13534
subst 13485 13487 13470 13528 13535
refl 13482
law 13537
subst 13484 13458 13470 13536 13538
+ 1 13472
= 13473 13540
= 1578 12386
spec 66 127 2756
spec 13542 17 13543
refl 13459
law 13545
subst 13541 421 1821 13544 13546
subst 13475 13482 13476 13539 13547
subst 13475 13476 13471 13481 13548
subst 13474 13459 13471 13549 13546
+ 7113 127
* 13551 17
+ 1900 142
* 13553 127
= 13554 1
+ 13500 421
* 1900 127
+ 13557 1668
= 13558 1
+ 13470 421
* 127 584
* 5 13561
+ 13562 1668
+ 13562 1
= 13563 13564
refl 13560
law 13566
subst 13565 421 1821 13544 13567
+ 1 1668
= 13558 13569
= 13557 1
subst 13571 13491 13470 13499 13506
refl 13556
law 13573
subst 13570 13500 13470 13572 13574
subst 13559 13560 13471 13568 13575
* 13553 1
+ 13501 1578
= 13577 13578
+ 13309 5
* 13580 1
+ 13310 59
= 13581 13582
all 13583
spec 80 7113 2756
spec 13584 127 13585
spec 13579 17 13586
subst 13555 13556 13471 13576 13587
= 13468 1997
= 3956 1
+ 127 7113
spec 9100 7113 9101
= 3956 143
refl 1546
law 13594
subst 13593 1025 7113 13510 13595
subst 13590 13591 13551 13592 13596
refl 13467
law 13598
subst 13589 1546 13551 13597 13599
subst 13469 13552 13471 13588 13600
subst 13469 13471 13459 13550 13601
= 13465 1997
refl 13463
law 13604
subst 13603 1545 1546 2756 13605
subst 13466 13467 13459 13602 13606
* 5 7779
+ 13608 1819
= 1 13465
+ 268 142
* 13611 17
+ 13294 267
* 13613 127
= 13614 1
* 268 17
+ 13616 161
* 13294 127
+ 13618 1754
= 13619 1
+ 13608 161
* 17 13561
+ 13622 1754
+ 13622 1
= 13623 13624
= 1025 7113
spec 66 142 2756
spec 13626 17 13627
refl 13621
law 13629
subst 13625 161 1819 13628 13630
= 13619 1755
= 13618 1
* 5 1776
* 17 1775
= 13635 70
refl 13634
law 13637
subst 13636 1776 7779 13496 13638
* 13294 1
* 17 2386
= 13640 13641
spec 13316 267 13317
spec 13642 17 13643
subst 13633 13634 13608 13639 13644
refl 13617
law 13646
subst 13632 13616 13608 13645 13647
subst 13620 13621 13609 13631 13648
* 13613 1
+ 13640 1025
= 13650 13651
+ 3699 5
* 13653 1
* 3699 1
+ 13655 59
= 13654 13656
all 13657
spec 80 268 2756
spec 13658 142 13659
spec 13652 17 13660
subst 13615 13617 13609 13649 13661
= 13464 1
+ 142 268
spec 8790 268 8791
= 13464 8459
spec 13494 5 13495
refl 1545
law 13668
subst 13666 1023 268 13667 13669
subst 13663 13664 13611 13665 13670
subst 13603 1545 13611 13671 13605
subst 13466 13612 13609 13662 13672
subst 13610 13463 13609 13673 13605
+ 1819 13608
+ 869 1
+ 1 869
= 13676 13677
spec 15 1819 2756
spec 13678 13608 13679
+ 1819 13456
+ 869 13449
= 13682 13676
= 13449 1
* 267 13052
* 584 1821
= 13686 1
* 1023 17
* 1849 127
= 13689 1997
refl 13688
law 13691
subst 13690 1023 268 13667 13692
= 1 13689
* 1849 1
* 584 70
= 13695 13696
spec 13521 5 13522
spec 13697 17 13698
subst 13694 13688 13685 13699 13692
subst 13687 13688 13616 13693 13700
subst 13687 13616 13634 13644 13701
subst 13687 13634 13608 13639 13702
= 13449 2386
spec 13530 5 13531
refl 13456
law 13706
subst 13704 69 13052 13705 13707
subst 13684 13685 13608 13703 13708
refl 13681
law 13710
subst 13683 13456 13608 13709 13711
+ 1 13449
= 13450 13713
refl 13457
law 13715
subst 13714 161 1819 13628 13716
subst 13462 13681 13675 13712 13717
subst 13462 13675 13609 13680 13718
subst 13462 13609 13463 13674 13719
subst 13462 13463 13459 13607 13720
mp 13460 13461 13721
intro 13722
mp 13454 13455 13723
intro 13724
mp 7627 2756 13725
intro 13726
gen 13727
mp 1549 2756 13728
intro 13729
dne 13730
mp 7616 2756 13731
intro 13732
gen 13733
mp 1552 2756 13734
intro 13735
dne 13736
intro 13737
gen 13738
gen 13739
gen 13740
gen 13741
mp 1848 13448 13742
intro 13743
+ 869 1778
+ 2068 2386
= 13745 13746
imp 13747 89
all 13748
imp 13749 89
imp 13750 89
all 13751
imp 13752 89
+ 1040 1182
+ 11972 1184
= 13754 13755
imp 13756 89
all 13757
imp 13758 89
imp 13759 89
all 13760
imp 13761 89
= 13682 13746
imp 13763 89
all 13764
imp 13765 89
spec 13760 69 2756
= 13681 13482
spec 13764 70 2756
= 13682 1
* 17 1545
* 127 13464
= 13772 1
* 17 1546
* 127 3956
= 13775 1
= 1 13483
= 13483 1
subst 13778 13476 13471 13481 13539
subst 13777 13482 13471 13779 13538
* 17 13551
* 127 13553
= 13782 1
* 17 7113
+ 13784 1821
* 127 1900
+ 13786 2068
= 13787 13478
= 13786 1
* 13486 267
* 13488 1
* 5 326
= 13791 13792
spec 85 17 13504
spec 13793 267 13794
* 70 267
* 163 584
= 13797 7148
refl 13796
law 13799
subst 13798 70 13486 13532 13800
= 1 13797
* 1576 1
* 142 59
= 13803 13804
all 13805
spec 86 17 2756
spec 13806 1 13807
spec 13315 267 13808
subst 13802 13796 13784 13809 13800
subst 13789 13796 13790 13801 13810
subst 13789 13790 13470 13795 13811
refl 13785
law 13813
subst 13788 13784 13470 13812 13814
+ 1900 1
* 127 13816
+ 13786 326
= 13817 13818
* 142 8
+ 1576 1578
= 13820 13821
all 13822
spec 74 17 2756
spec 13823 7113 13824
spec 13819 127 13825
subst 13783 13785 13471 13815 13826
= 13775 326
refl 13774
law 13829
subst 13828 1546 13551 13597 13830
subst 13776 13781 13471 13827 13831
subst 13776 13471 13482 13780 13832
= 13772 326
refl 13771
law 13835
subst 13834 1545 1546 2756 13836
subst 13773 13774 13482 13833 13837
= 1 13772
* 17 13611
* 127 13613
= 13841 1
* 17 268
+ 13843 1819
* 127 13294
+ 13845 869
= 13846 13677
= 13845 1
* 13052 267
* 1821 1
* 17 326
= 13850 13851
spec 13316 17 13317
spec 13852 267 13853
* 69 267
* 421 584
= 13856 7148
refl 13855
law 13858
subst 13857 69 13052 13705 13859
= 1 13856
* 421 1
* 127 70
= 13862 13863
spec 13806 5 13807
spec 13864 267 13865
subst 13861 13855 13843 13866 13859
subst 13848 13855 13849 13860 13867
subst 13848 13849 13608 13854 13868
refl 13844
law 13870
subst 13847 13843 13608 13869 13871
+ 13294 1
* 127 13873
+ 13845 326
= 13874 13875
spec 13823 268 13824
spec 13876 142 13877
subst 13842 13844 13609 13872 13878
subst 13834 1545 13611 13671 13836
subst 13773 13840 13609 13879 13880
subst 13839 13771 13609 13881 13836
subst 13770 13675 13609 13680 13712
subst 13770 13609 13771 13882 13883
subst 13770 13771 13482 13838 13884
mp 13768 13769 13885
intro 13886
mp 13766 13767 13887
intro 13888
mp 13762 2756 13889
intro 13890
gen 13891
mp 1549 2756 13892
intro 13893
dne 13894
mp 13753 2756 13895
intro 13896
gen 13897
mp 1552 2756 13898
intro 13899
dne 13900
intro 13901
gen 13902
gen 13903
gen 13904
gen 13905
mp 1834 13744 13906
intro 13907
+ 1752 1849
+ 1182 2386
+ 13910 142
= 13909 13911
imp 13912 89
all 13913
imp 13914 89
imp 13915 89
all 13916
imp 13917 89
imp 13918 89
all 13919
imp 13920 89
imp 13921 89
all 13922
imp 13923 89
imp 1496 13924
imp 1270 1721
all 13926
imp 13927 89
imp 356 13928
imp 13929 89
imp 13930 89
imp 440 13931
imp 13932 89
+ 13348 1776
+ 2512 1025
+ 13935 142
= 13934 13936
imp 13937 89
all 13938
imp 13939 89
imp 13940 89
all 13941
imp 13942 89
imp 13943 89
all 13944
imp 13945 89
imp 13946 89
all 13947
imp 13948 89
imp 13933 13949
all 13950
spec 1801 17 2756
spec 13951 5 13952
spec 13925 1 13953
mp 1729 13954 2756
= 1850 3948
imp 13956 89
all 13957
imp 13958 89
imp 13959 89
all 13960
imp 13961 89
imp 13962 89
all 13963
imp 13964 89
imp 12974 89
= 12997 13350
imp 13967 89
all 13968
imp 13969 89
imp 13970 89
all 13971
imp 13972 89
imp 13973 89
all 13974
imp 13975 89
= 13087 13360
imp 13977 89
all 13978
imp 13979 89
imp 13980 89
all 13981
imp 13982 89
imp 13983 89
all 13984
imp 13985 89
= 584 208
imp 13987 89
all 13988
spec 410 267 2756
mp 4404 13990 2756
* 2293 17
+ 13992 2810
+ 762 2812
= 13993 13994
imp 13995 89
all 13996
imp 13997 89
imp 13998 89
all 13999
imp 14000 89
imp 14001 89
all 14002
imp 14003 89
+ 584 1819
* 795 14005
+ 14006 2512
= 14007 13360
imp 14008 89
all 14009
imp 14010 89
imp 14011 89
all 14012
imp 14013 89
+ 142 13486
spec 14002 14015 2756
+ 267 13488
* 762 14017
* 591 142
+ 14018 14019
= 14020 13350
imp 14021 89
all 14022
imp 14023 89
spec 14012 127 2756
* 591 14015
+ 14026 1775
+ 7724 5
* 584 14028
+ 267 14029
= 14027 14030
spec 14022 14028 2756
= 14020 1
+ 14019 1775
* 1184 17
+ 14034 14035
+ 1742 14019
* 2512 127
+ 14037 14038
= 14039 1
+ 12952 267
+ 14041 14035
+ 13348 13486
+ 14043 584
+ 14044 14038
+ 13348 17
* 1 14046
+ 584 14047
= 14045 14048
= 1 591
refl 584
law 14051
subst 14050 584 208 2756 14052
* 6 17
+ 13348 14054
+ 14055 584
+ 14056 14038
= 14057 1
* 1 13309
+ 13309 267
+ 5 14060
+ 14059 14061
+ 64 14062
* 208 14028
+ 267 14064
* 6 14046
+ 584 14066
= 1 14067
= 14067 1
+ 5 13309
+ 14059 14070
+ 64 14071
+ 267 14072
* 5 3759
+ 17 3759
+ 14074 14075
+ 13052 14076
+ 584 14077
= 14078 1
+ 267 14071
+ 64 14080
+ 584 14076
+ 13052 14082
+ 13052 1
= 14083 14084
= 14082 1
+ 267 14070
+ 14059 14087
+ 584 14075
+ 14074 14089
+ 14074 1
= 14090 14091
= 14089 1
+ 267 13309
+ 5 14094
+ 584 3759
+ 17 14096
= 14097 25
+ 1 584
= 8849 14099
spec 15 267 2756
spec 14100 13309 14101
refl 14095
law 14103
subst 14098 14094 14060 14102 14104
+ 584 25
+ 17 8849
= 14106 14107
+ 591 8
+ 5 8953
= 14109 14110
all 14111
spec 34 267 2756
spec 14112 5 14113
spec 14108 13309 14114
subst 14093 14095 14061 14105 14115
refl 14088
law 14117
subst 14092 14087 14061 14116 14118
+ 584 14091
+ 14074 8849
= 14120 14121
spec 14112 14059 14113
spec 14122 14070 14123
subst 14086 14088 14062 14119 14124
refl 14081
law 14126
subst 14085 14080 14062 14125 14127
+ 584 14084
+ 13052 8849
= 14129 14130
spec 14112 64 14113
spec 14131 14071 14132
subst 14079 14081 14063 14128 14133
= 14067 8849
= 14066 1
* 304 14070
+ 51 5
* 14138 14075
= 14139 1
+ 64 14059
+ 14070 14141
+ 13052 14074
+ 14075 14143
= 14144 1
+ 14059 13309
+ 64 14146
+ 5 14147
+ 14074 3759
+ 13052 14149
+ 17 14150
= 14151 1
+ 5 14146
+ 64 14153
+ 17 14149
+ 13052 14155
= 14156 14084
+ 17 14091
+ 14074 25
= 14158 14159
+ 127 8
+ 5 128
= 14161 14162
all 14163
spec 34 5 2756
spec 14164 14059 14165
spec 14160 13309 14166
refl 14154
law 14168
subst 14157 14153 14071 14167 14169
+ 17 14084
+ 13052 25
= 14171 14172
spec 14164 64 14165
spec 14173 14146 14174
subst 14152 14154 14072 14170 14175
+ 13309 14141
+ 5 14177
+ 3759 14143
+ 17 14179
= 14180 25
= 14179 1
+ 13309 14059
+ 64 14183
+ 3759 14074
+ 13052 14185
= 14186 14084
+ 3759 1
+ 1 3759
= 14188 14189
spec 15 13309 2756
spec 14190 14059 14191
refl 14184
law 14193
subst 14187 14183 14146 14192 14194
+ 3759 14084
+ 13052 14188
= 14196 14197
+ 3764 8
+ 3764 1
+ 5 14200
= 14199 14201
all 14202
spec 34 13309 2756
spec 14203 64 14204
spec 14198 14059 14205
subst 14182 14184 14147 14195 14206
refl 14178
law 14208
subst 14181 14177 14147 14207 14209
+ 14075 1
+ 17 14188
= 14211 14212
= 174 14161
all 14214
spec 23 5 2756
spec 14215 13309 14216
spec 14213 14141 14217
subst 14145 14178 14148 14210 14218
subst 14145 14148 14072 14176 14219
* 51 14070
* 1 14070
+ 14221 14222
* 51 14075
* 5 14075
+ 14224 14225
= 14226 1
+ 14070 14222
+ 14075 14225
= 14229 14211
* 5 25
+ 13052 59
= 14231 14232
spec 74 1 2756
spec 73 5 14234
spec 14233 13309 14235
refl 14228
law 14237
subst 14230 14222 14141 14236 14238
+ 1 14225
= 14226 14240
= 14224 1
* 51 13309
+ 233 14243
* 51 3759
+ 3536 14245
= 14246 1
+ 5 14243
+ 17 14245
= 14249 25
spec 56 13309 2756
refl 14248
law 14252
subst 14250 14243 13309 14251 14253
+ 1 14245
= 14246 14255
refl 14244
law 14257
subst 14256 233 5 3540 14258
subst 14247 14248 14070 14254 14259
* 51 25
+ 3536 55
= 14261 14262
* 51 8
+ 233 55
= 14264 14265
all 14266
spec 74 51 2756
spec 14267 5 14268
spec 14263 13309 14269
subst 14242 14244 14070 14260 14270
refl 14223
law 14272
subst 14241 14221 14070 14271 14273
subst 14227 14228 14142 14239 14274
* 14138 1
+ 55 59
= 14276 14277
all 14278
spec 80 51 2756
spec 14279 1 14280
spec 14278 14070 14281
subst 14140 14223 14142 14275 14282
subst 14140 14142 14072 14220 14283
* 304 14028
* 14138 14046
= 14286 14276
= 14046 1
spec 14190 5 14191
= 14046 42
* 1 762
= 1747 14291
spec 66 591 2756
spec 14292 17 14293
refl 14028
law 14295
subst 14290 7724 13309 14294 14296
subst 14288 13580 14070 14289 14297
refl 14285
law 14299
subst 14287 14028 14070 14298 14300
= 14066 14047
+ 1 51
spec 15 1 2756
spec 14 51 14304
+ 5 51
= 1 14306
= 14306 1
s 10884
s 8356
= 14310 208
add0 1
law 14312
refl 14309
law 14314
subst 14311 10884 1 14313 14315
addS 1 0
law 14317
subst 14308 14309 208 14316 14318
refl 14303
law 14320
subst 14307 14303 208 14319 14321
subst 9047 14303 304 14305 14322
refl 14064
law 14324
subst 14302 208 304 14323 14325
subst 14136 14285 14137 14301 14326
subst 14136 14137 14072 14284 14327
refl 14065
law 14329
subst 14135 14064 14072 14328 14330
subst 14069 14073 14063 14134 14331
subst 14068 14065 14063 14332 14330
+ 64 14061
+ 14334 14059
+ 3759 584
+ 17 14336
+ 13052 14337
+ 14338 14074
= 14339 1
+ 14061 14059
+ 64 14341
+ 14337 14074
+ 13052 14343
= 14344 14084
= 14343 1
+ 14059 14060
+ 5 14347
spec 14160 14060 14166
+ 14060 14059
+ 5 14350
+ 14336 14074
+ 17 14352
= 14353 25
= 14352 1
+ 14059 267
+ 13309 14356
+ 3759 14091
+ 14074 14188
= 14358 14359
spec 14203 14059 14204
spec 14360 267 14361
+ 267 14059
+ 13309 14363
+ 584 14074
+ 3759 14365
= 14366 14188
spec 14100 14059 14101
refl 14364
law 14369
subst 14367 14363 14356 14368 14370
+ 14336 1
+ 3759 8849
= 14372 14373
+ 3764 5
+ 14375 1
= 14376 14199
all 14377
spec 23 13309 2756
spec 14378 267 14379
spec 14374 14059 14380
subst 14355 14364 14357 14371 14381
subst 14355 14357 14347 14362 14382
refl 14351
law 14384
subst 14354 14350 14347 14383 14385
+ 14337 1
+ 17 14372
= 14387 14388
spec 14215 14060 14216
spec 14389 14059 14390
subst 14346 14351 14348 14386 14391
subst 14346 14348 14062 14349 14392
refl 14342
law 14394
subst 14345 14341 14062 14393 14395
+ 14338 1
+ 13052 14387
= 14397 14398
+ 1821 5
+ 14400 1
+ 1821 8
= 14401 14402
all 14403
spec 23 64 2756
spec 14404 14061 14405
spec 14399 14059 14406
subst 14340 14342 14063 14396 14407
+ 14334 14035
+ 14338 14038
= 14410 14397
= 14038 1
* 7182 17
* 1351 127
= 14414 1
* 1 7724
* 5 13348
= 14417 59
refl 14416
law 14419
subst 14418 7724 13309 14294 14420
* 1351 1
* 5 1747
= 14422 14423
spec 85 591 13504
spec 14424 17 14425
subst 14415 14416 14059 14421 14426
= 14038 1997
spec 14292 1 14293
refl 14035
law 14430
subst 14428 1184 7182 14429 14431
subst 14412 14413 14059 14427 14432
refl 14409
law 14434
subst 14411 14035 14059 14433 14435
+ 1 14038
= 14057 14437
* 208 5
+ 7724 14439
+ 14440 267
= 14056 1
+ 64 14070
+ 14443 267
+ 13052 14075
+ 14445 584
= 14446 1
+ 14070 267
+ 64 14448
+ 14075 584
+ 13052 14450
= 14451 14084
spec 14213 267 14217
refl 14449
law 14454
subst 14452 14448 14061 14453 14455
+ 14445 1
+ 13052 14211
= 14457 14458
spec 14404 14070 14405
spec 14459 267 14460
subst 14447 14449 14334 14456 14461
= 14056 14099
= 14055 1
+ 64 5
+ 13309 14465
+ 13052 17
+ 3759 14467
= 14468 1
+ 64 13580
+ 3759 17
+ 13052 14471
= 14472 14084
refl 14470
law 14474
subst 14473 13580 14070 14289 14475
spec 14198 5 14205
subst 14469 14470 14443 14476 14477
+ 13309 14439
+ 3759 14054
= 14480 14188
= 14054 1
* 304 5
* 14138 17
= 14484 1
+ 5 64
spec 3545 64 3546
+ 233 64
+ 3536 13052
+ 1 13052
= 14489 14490
refl 14488
law 14492
subst 14491 233 5 3540 14493
spec 14278 5 14281
subst 14485 14488 14486 14494 14495
subst 14485 14486 14465 14487 14496
= 14054 13486
refl 14439
law 14499
subst 14498 208 304 14323 14500
subst 14482 14483 14465 14497 14501
refl 14479
law 14503
subst 14481 14439 14465 14502 14504
+ 1 14054
= 14055 14506
refl 14440
law 14508
subst 14507 7724 13309 14294 14509
subst 14464 14479 14466 14505 14510
subst 14464 14466 14443 14478 14511
refl 14441
law 14513
subst 14463 14440 14443 14512 14514
subst 14442 14444 14334 14462 14515
+ 14441 14035
refl 14517
law 14518
subst 14438 14441 14334 14516 14519
subst 14058 14409 14335 14436 14520
subst 14058 14335 14063 14408 14521
subst 14058 14063 14065 14333 14522
subst 14049 208 584 14053 14523
= 14039 14437
refl 14036
law 14526
subst 14525 14034 14041 2756 14527
subst 14040 14042 14030 14524 14528
* 142 591
+ 13561 14530
+ 14059 14531
= 1 14039
+ 14531 14059
* 267 762
+ 14530 14535
+ 14536 14074
= 14537 1
+ 14059 14530
+ 13561 14539
+ 14530 14091
+ 14530 1
+ 14074 14542
= 14541 14543
+ 14535 8
+ 14535 1
+ 5 14546
= 14545 14547
all 14548
spec 34 13561 2756
spec 14549 14059 14550
spec 14544 14530 14551
+ 14530 14059
+ 13561 14553
+ 14535 14074
+ 14530 14555
= 14556 14542
+ 1 14535
= 14546 14558
spec 15 14530 2756
spec 14559 14059 14560
refl 14554
law 14562
subst 14557 14553 14539 14561 14563
+ 14536 1
+ 14530 14546
= 14565 14566
+ 14535 5
+ 14568 1
= 14569 14545
all 14570
spec 23 13561 2756
spec 14571 14530 14572
spec 14567 14059 14573
subst 14538 14554 14540 14564 14574
subst 14538 14540 14532 14552 14575
+ 14531 14035
+ 14536 14038
= 14578 14565
refl 14577
law 14580
subst 14579 14035 14059 14433 14581
= 14037 1
+ 14530 13561
spec 14559 13561 14560
+ 14530 1775
+ 14535 14019
= 14587 14546
spec 13302 127 13303
refl 14586
law 14590
subst 14588 1775 13561 14589 14591
+ 1 14019
= 14037 14593
spec 14292 142 14293
refl 14034
law 14596
subst 14594 14019 14530 14595 14597
subst 14583 14586 14584 14592 14598
subst 14583 14584 14531 14585 14599
subst 14525 14034 14531 14600 14527
subst 14040 14577 14534 14582 14601
subst 14040 14534 14532 14576 14602
subst 14533 14036 14532 14603 14527
+ 14539 13561
+ 14074 14535
+ 14606 14530
= 14607 1
+ 14059 14584
+ 14535 14530
+ 14074 14610
= 14611 14091
refl 14609
law 14613
subst 14612 14584 14531 14585 14614
+ 14606 1
+ 14074 14546
= 14616 14617
* 17 3764
+ 14619 5
+ 14620 1
+ 14619 8
= 14621 14622
all 14623
spec 23 14059 2756
spec 14624 14530 14625
spec 14618 13561 14626
subst 14608 14609 14532 14615 14627
+ 14539 1775
+ 14606 14019
= 14630 14616
refl 14629
law 14632
subst 14631 1775 13561 14589 14633
= 14020 14593
= 14018 1
+ 13486 142
* 591 14637
+ 13488 267
* 762 14639
= 14640 1
* 591 13486
+ 14642 14019
* 762 13488
+ 14644 1742
= 14645 1
+ 14059 14019
+ 14074 1742
= 14648 14091
refl 14647
law 14650
subst 14649 14019 14530 14595 14651
+ 1 1742
= 14645 14653
= 14644 1
= 1 14038
* 2810 1
* 795 59
= 14657 14658
all 14659
spec 86 591 2756
spec 14660 1 14661
spec 13331 17 14662
subst 14656 14035 14642 14663 14431
subst 14655 14035 14413 14432 14664
subst 14655 14413 14416 14426 14665
subst 14655 14416 14059 14421 14666
refl 14643
law 14668
subst 14654 14642 14059 14667 14669
subst 14646 14647 14539 14652 14670
+ 13488 1
* 762 14672
+ 14644 1747
= 14673 14674
* 795 8
+ 2810 2812
= 14676 14677
all 14678
spec 74 591 2756
spec 14679 13486 14680
spec 14675 142 14681
subst 14641 14643 14539 14671 14682
= 14018 1747
spec 8790 13486 8791
refl 14026
law 14686
subst 14684 14015 14637 14685 14687
subst 14636 14638 14539 14683 14688
refl 14027
law 14690
subst 14635 14026 14539 14689 14691
subst 14033 14629 14605 14634 14692
subst 14033 14605 14532 14628 14693
subst 14033 14532 14036 14604 14694
subst 14033 14036 14030 14529 14695
mp 14031 14032 14696
intro 14697
mp 14024 14025 14698
intro 14699
mp 14014 14016 14700
intro 14701
mp 14004 2756 14702
intro 14703
gen 14704
mp 13989 13991 14705
intro 14706
dne 14707
mp 13986 2756 14708
intro 14709
gen 14710
mp 1783 2756 14711
intro 14712
dne 14713
mp 13976 2756 14714
intro 14715
gen 14716
mp 1786 2756 14717
intro 14718
dne 14719
mp 13966 2756 14720
intro 14721
gen 14722
mp 1789 2756 14723
intro 14724
dne 14725
mp 13965 2756 14726
intro 14727
gen 14728
mp 1792 13955 14729
intro 14730
dne 14731
intro 14732
intro 14733
gen 14734
gen 14735
gen 14736
mp 1818 13908 14737
intro 14738
= 128 127
imp 14740 89
all 14741
imp 14742 89
imp 8928 13925
imp 8932 13950
all 14745
= 128 584
imp 14747 89
all 14748
imp 14749 89
imp 14750 1794
all 14751
all 14752
spec 1798 17 2756
spec 14753 17 14754
spec 14746 5 14755
spec 14744 1 14756
spec 107 17 2756
mp 14743 14757 14758
mp 1729 14759 2756
intro 14760
gen 14761
gen 14762
gen 14763
mp 1802 14739 14764
intro 14765
= 128 633
imp 14767 89
all 14768
imp 14769 89
imp 14770 1794
all 14771
all 14772
all 14773
imp 1798 14774
all 14775
= 128 0
imp 14777 89
all 14778
imp 14779 89
imp 14780 1794
all 14781
all 14782
all 14783
ind 1798
* 267 0
+ 14786 161
+ 1023 1578
+ 14788 127
= 14787 14789
imp 14790 89
all 14791
imp 14792 89
imp 14793 89
all 14794
imp 14795 89
imp 14796 89
all 14797
imp 14798 89
spec 1791 0 2756
* 142 0
* 127 51
+ 14801 14802
+ 1576 326
+ 14804 17
= 14803 14805
imp 14806 89
all 14807
imp 14808 89
imp 14809 89
all 14810
imp 14811 89
spec 14797 51 2756
* 127 0
* 17 51
+ 14814 14815
+ 14814 70
+ 14817 5
= 14816 14818
imp 14819 89
all 14820
imp 14821 89
spec 14810 0 2756
* 5 51
+ 7818 14824
+ 7818 3352
+ 14826 1
= 14825 14827
spec 14820 0 2756
+ 14814 7818
+ 14830 1
= 14816 14831
= 70 17
imp 14833 89
all 14834
imp 14835 89
imp 488 488
imp 569 14837
all 14838
imp 14839 89
imp 14836 14840
imp 14841 89
imp 14842 89
imp 1478 14843
imp 14844 89
imp 440 488
imp 1270 14846
all 14847
imp 14848 89
imp 1474 14849
imp 14850 89
imp 14851 89
imp 3876 14852
imp 14853 89
imp 1270 1613
all 14855
imp 14856 89
imp 569 14857
imp 14858 89
imp 14859 89
imp 440 14860
imp 14861 89
imp 14862 119
imp 14854 14863
all 14864
= 70 584
imp 14866 89
all 14867
imp 14868 89
imp 2085 1479
all 14870
imp 14871 89
imp 1478 14872
imp 14873 89
imp 14874 89
imp 14869 14875
imp 14876 89
imp 2085 1488
all 14878
imp 14879 89
imp 488 14880
imp 14881 89
imp 14882 89
imp 1270 14883
imp 14884 89
imp 14885 119
imp 14877 14886
all 14887
all 14888
spec 1501 17 2756
spec 14889 5 14890
spec 14865 1 14891
spec 1498 5 14892
mp 1729 14893 2756
= 326 127
imp 14895 89
all 14896
imp 14897 89
imp 569 569
imp 356 14899
all 14900
imp 14901 89
imp 14898 14902
imp 14903 89
imp 14904 89
imp 1202 14905
imp 14906 89
spec 1507 17 2756
mp 14780 14908 2756
subst 1414 17 0 14909 2942
spec 1517 5 2756
subst 14907 0 17 14910 14911
mp 14845 14894 14912
subst 2277 1 5 14913 3313
= 14816 1
+ 14826 5
+ 14830 17
= 1 14917
= 14917 1
= 14917 42
= 14830 1
+ 0 3352
+ 0 7818
= 14923 2
mul0 5
law 14925
refl 14922
law 14927
subst 14924 3352 0 14926 14928
+ 1 7818
= 14830 14930
mul0 17
law 14932
refl 14826
law 14934
subst 14931 7818 0 14933 14935
subst 14921 14922 10881 14929 14936
subst 14921 10881 0 10883 14937
refl 14916
law 14939
subst 14920 14826 0 14938 14940
subst 14919 7915 5 8120 14941
subst 14918 14916 5 14942 14940
+ 0 14824
+ 0 14815
= 14945 2
spec 53 5 2756
refl 14944
law 14948
subst 14946 14824 5 14947 14949
+ 1 14815
= 14816 14951
refl 14825
law 14953
subst 14952 7818 0 14933 14954
subst 14915 14944 7915 14950 14955
subst 14915 7915 5 8120 14956
subst 14915 5 14916 14943 14957
subst 14832 5 1 14914 14958
mp 14828 14829 14959
intro 14960
mp 14822 14823 14961
intro 14962
mp 14812 14813 14963
intro 14964
mp 14799 14800 14965
intro 14966
intro 14967
intro 14968
gen 14969
gen 14970
gen 14971
mp 14784 14785 14972
imp 1413 89
imp 3985 1434
+ 1578 5
= 14976 127
imp 14977 89
all 14978
imp 14979 89
imp 14980 89
imp 1215 14981
imp 14982 89
imp 432 14983
imp 14984 89
imp 14975 14985
imp 14986 89
imp 14987 89
all 14988
imp 1433 1414
= 1436 142
imp 14991 89
all 14992
imp 14993 89
imp 14994 89
imp 451 14995
imp 14996 89
imp 313 14997
imp 14998 89
imp 14990 14999
imp 15000 89
imp 15001 89
all 15002
imp 15003 89
spec 1451 5 2756
spec 15004 17 15005
+ 13910 267
= 13909 15007
imp 15008 89
all 15009
imp 15010 89
imp 15011 89
all 15012
imp 15013 89
imp 15014 89
all 15015
imp 15016 89
imp 15017 89
all 15018
imp 15019 89
+ 13348 7724
+ 2512 1184
+ 15022 584
= 15021 15023
imp 15024 89
all 15025
imp 15026 89
imp 15027 89
all 15028
imp 15029 89
imp 15030 89
all 15031
imp 15032 89
imp 15033 89
all 15034
imp 15035 89
imp 583 14978
imp 15037 89
+ 1754 1745
+ 1023 1747
+ 15040 584
= 15039 15041
imp 15042 89
all 15043
imp 15044 89
imp 15045 89
all 15046
imp 15047 89
imp 15048 89
all 15049
imp 15050 89
imp 15051 89
all 15052
imp 1270 569
imp 488 15054
all 15055
imp 15056 89
imp 12978 15057
imp 15058 89
imp 15059 89
imp 330 15060
imp 15061 89
= 25 584
imp 15063 89
all 15064
imp 15065 89
= 128 591
imp 15067 89
all 15068
imp 15069 89
imp 2085 356
imp 569 15071
all 15072
imp 15073 89
imp 1270 15074
imp 15075 89
imp 15076 89
imp 488 15077
imp 15078 89
+ 1775 13018
+ 1778 2812
+ 15081 142
= 15080 15082
imp 15083 89
all 15084
imp 15085 89
imp 15086 89
all 15087
imp 15088 89
imp 15089 89
all 15090
imp 15091 89
imp 15092 89
all 15093
imp 15094 89
imp 15079 15095
imp 15070 15096
= 143 762
imp 15098 89
all 15099
imp 15100 89
imp 440 1721
all 15102
imp 15103 89
imp 356 15104
imp 15105 89
imp 15106 89
imp 569 15107
imp 15108 89
+ 1752 1776
+ 1182 1025
+ 15111 142
= 15110 15112
imp 15113 89
all 15114
imp 15115 89
imp 15116 89
all 15117
imp 15118 89
imp 15119 89
all 15120
imp 15121 89
imp 15122 89
all 15123
imp 15124 89
imp 15109 15125
imp 15101 15126
all 15127
= 128 795
imp 15129 89
all 15130
imp 15131 89
imp 15132 1794
all 15133
all 15134
spec 15135 5 2756
spec 15128 142 15136
spec 15097 17 15137
spec 10197 267 10198
= 8459 861
imp 15140 89
all 15141
imp 15142 89
= 737 584
imp 15144 89
all 15145
imp 15146 89
imp 9011 9039
imp 15147 15148
spec 10925 142 10926
spec 15149 635 15150
mp 583 15151 2756
mp 15143 15152 2756
mp 865 15139 15153
mp 15066 15138 15154
imp 440 15054
all 15156
imp 15157 89
imp 12978 15158
imp 15159 89
imp 15160 89
imp 12078 15161
imp 15162 89
= 2385 3856
imp 15164 89
all 15165
imp 15166 89
imp 15167 89
all 15168
imp 15169 89
= 7697 1223
imp 15171 89
all 15172
imp 15173 89
imp 15174 89
all 15175
imp 15176 89
imp 1270 15071
all 15178
imp 15179 89
imp 1270 15180
imp 15181 89
imp 15182 89
imp 440 15183
imp 15184 89
imp 15185 15079
imp 15177 15186
imp 2115 356
imp 2085 15188
all 15189
imp 15190 89
imp 2085 15191
imp 15192 89
imp 15193 89
imp 1270 15194
imp 15195 89
imp 488 15188
all 15197
imp 15198 89
imp 2085 15199
imp 15200 89
imp 15201 89
imp 356 15202
imp 15203 89
imp 15196 15204
imp 7723 15205
all 15206
imp 1085 356
imp 569 15208
all 15209
imp 15210 89
imp 2115 15211
imp 15212 89
imp 15213 89
imp 488 15214
imp 15215 89
imp 488 15208
all 15217
imp 15218 89
imp 2115 15219
imp 15220 89
imp 15221 89
imp 356 15222
imp 15223 89
imp 15216 15224
imp 7681 15225
all 15226
all 15227
spec 1634 142 2756
spec 15228 127 15229
spec 15207 5 15230
spec 15187 17 15231
= 2395 4014
imp 15233 89
all 15234
imp 15235 89
imp 15236 89
all 15237
imp 15238 89
imp 7045 1230
= 2513 7197
imp 15241 89
all 15242
imp 15243 89
imp 15244 89
all 15245
imp 15246 89
imp 7662 15247
all 15248
spec 1598 142 2756
spec 15249 5 15250
spec 15240 127 15251
= 5 127
imp 4000 15253
+ 1025 17
= 15255 142
imp 15256 89
all 15257
imp 15258 89
imp 15259 89
imp 583 15260
imp 15261 89
imp 3889 15262
imp 15263 89
imp 15254 15264
imp 15265 89
imp 13051 4023
= 13055 267
imp 15268 89
all 15269
imp 15270 89
imp 15271 89
imp 2795 15272
imp 15273 89
imp 4404 15274
imp 15275 89
imp 15267 15276
imp 15277 89
= 1183 13350
imp 15279 89
all 15280
imp 15281 89
imp 15282 89
all 15283
imp 15284 89
imp 15278 15285
= 1 267
imp 1433 15287
= 1436 584
imp 15289 89
all 15290
imp 15291 89
imp 15292 89
imp 451 15293
imp 15294 89
imp 313 15295
imp 15296 89
imp 15288 15297
imp 15298 89
+ 591 326
= 1533 15300
imp 15301 89
all 15302
imp 15303 89
imp 15304 89
all 15305
imp 15306 89
imp 15299 15307
all 15308
spec 1719 127 2756
spec 15309 142 15310
spec 15286 5 15311
mp 15266 15312 2756
mp 15239 15252 15313
mp 15170 15232 15314
imp 12996 15185
imp 13017 15204
all 15317
spec 1740 142 2756
spec 15318 127 15319
spec 15316 17 15320
mp 12987 15321 2756
mp 15163 15315 15322
mp 15062 15155 15323
+ 13134 1745
+ 2810 1747
+ 15326 591
= 15325 15327
imp 15328 89
all 15329
imp 15330 89
imp 15331 89
all 15332
imp 15333 89
imp 15334 89
all 15335
imp 15336 89
imp 15337 89
all 15338
imp 15339 89
* 2293 127
+ 15341 13018
+ 2906 2812
+ 15343 762
= 15342 15344
imp 15345 89
all 15346
imp 15347 89
imp 15348 89
all 15349
imp 15350 89
imp 15351 89
all 15352
imp 15353 89
imp 15354 89
all 15355
imp 15356 89
* 3045 127
+ 15358 13992
+ 4688 2908
+ 15360 795
= 15359 15361
imp 15362 89
all 15363
imp 15364 89
imp 15365 89
all 15366
imp 15367 89
imp 15368 89
all 15369
imp 15370 89
imp 15371 89
all 15372
imp 15373 89
* 3140 127
* 3045 17
+ 15375 15376
+ 5241 4690
+ 15378 2293
= 15377 15379
imp 15380 89
all 15381
imp 15382 89
imp 15383 89
all 15384
imp 15385 89
imp 15386 89
all 15387
imp 15388 89
imp 15389 89
all 15390
imp 15391 89
+ 267 14019
* 3045 15393
+ 15394 13992
= 15395 15361
imp 15396 89
all 15397
imp 15398 89
imp 15399 89
all 15400
imp 15401 89
imp 15402 89
all 15403
imp 15404 89
spec 15390 1587 2756
+ 142 1775
* 2293 15407
* 795 267
+ 15408 15409
= 15410 15344
imp 15411 89
all 15412
imp 15413 89
imp 15414 89
all 15415
imp 15416 89
spec 15403 127 2756
+ 127 1776
* 795 15419
* 762 142
+ 15420 15421
+ 5 7619
* 795 15423
+ 15424 1747
+ 15425 591
= 15422 15426
imp 15427 89
all 15428
imp 15429 89
spec 15415 13569 2756
* 762 1587
+ 15432 1752
* 762 13569
+ 15434 1182
+ 15435 584
= 15433 15436
spec 15428 5 2756
+ 15421 267
= 15439 591
+ 15409 584
= 15441 762
+ 7617 13134
+ 1849 2812
+ 15444 591
= 15443 15445
+ 1 7619
* 795 15447
+ 15448 1745
+ 15449 591
= 15422 15450
imp 15446 15451
imp 15442 15452
* 2293 584
+ 15454 591
= 15455 795
+ 7645 13162
+ 1182 2908
+ 15458 762
= 15457 15459
* 2293 3956
+ 15461 15409
* 584 267
+ 1 15463
* 2293 15464
+ 15465 2810
+ 15466 762
= 15462 15467
imp 15460 15468
imp 15456 15469
all 15470
* 3045 591
+ 15472 762
= 15473 2293
* 762 584
+ 15475 15376
+ 2512 4690
+ 15477 795
= 15476 15478
* 3045 1183
+ 15480 15454
* 591 584
+ 1 15482
* 3045 15483
+ 15484 2906
+ 15485 795
= 15481 15486
imp 15479 15487
imp 15474 15488
all 15489
all 15490
* 3140 762
+ 15492 795
= 15493 3045
* 3140 17
+ 13134 15495
+ 2810 5243
+ 15497 2293
= 15496 15498
* 3140 2513
+ 15500 15358
+ 1 13348
* 3140 15502
+ 15503 4688
+ 15504 2293
= 15501 15505
imp 15499 15506
imp 15494 15507
all 15508
all 15509
all 15510
* 4136 795
+ 15512 142
= 15513 3140
* 4136 17
+ 1668 15515
+ 1576 6493
+ 15517 3045
= 15516 15518
* 4136 2811
+ 15520 15375
+ 1 13134
* 4136 15522
+ 15523 5241
+ 15524 3045
= 15521 15525
imp 15519 15526
imp 15514 15527
all 15528
all 15529
all 15530
all 15531
* 4205 267
+ 15533 142
= 15534 4136
* 4205 17
+ 1668 15536
+ 1576 6705
+ 15538 3140
= 15537 15539
* 4205 1024
* 4136 127
+ 15541 15542
* 4205 1755
+ 15544 6491
+ 15545 3140
= 15543 15546
imp 15540 15547
imp 15535 15548
all 15549
all 15550
all 15551
all 15552
all 15553
* 5401 267
+ 15555 142
= 15556 4205
* 5401 17
+ 1668 15558
+ 1576 6722
+ 15560 584
= 15559 15561
* 5401 1024
* 4205 127
+ 15563 15564
* 5401 1755
+ 15566 6703
+ 15567 584
= 15565 15568
imp 15562 15569
imp 15557 15570
all 15571
all 15572
all 15573
all 15574
all 15575
all 15576
* 5649 267
+ 15578 142
= 15579 591
* 5649 17
+ 1668 15581
* 5649 1
+ 1576 15583
+ 15584 584
= 15582 15585
* 5649 1024
+ 15587 1752
* 5649 1755
+ 15589 1182
+ 15590 584
= 15588 15591
imp 15586 15592
imp 15580 15593
all 15594
all 15595
all 15596
all 15597
all 15598
all 15599
all 15600
spec 1769 762 2756
spec 15601 591 15602
spec 15577 584 15603
spec 15554 142 15604
spec 15532 267 15605
spec 15511 127 15606
spec 15491 17 15607
spec 15471 5 15608
spec 15453 1 15609
mp 15440 15610 2756
mp 15042 15611 2756
mp 15437 15438 15612
intro 15613
mp 15430 15431 15614
intro 15615
mp 15417 15418 15616
intro 15617
mp 15405 15406 15618
intro 15619
mp 15392 2756 15620
intro 15621
gen 15622
mp 15044 2756 15623
intro 15624
dne 15625
mp 15374 2756 15626
intro 15627
gen 15628
mp 15047 2756 15629
intro 15630
dne 15631
mp 15357 2756 15632
intro 15633
gen 15634
mp 15050 2756 15635
intro 15636
dne 15637
mp 15340 2756 15638
intro 15639
gen 15640
mp 15053 15324 15641
intro 15642
dne 15643
intro 15644
mp 583 2756 2756
mp 14977 15646 2756
intro 15647
mp 15038 15645 15648
mp 15036 2756 15649
intro 15650
gen 15651
mp 14979 2756 15652
intro 15653
dne 15654
intro 15655
mp 14980 2756 2756
intro 15657
intro 15658
mp 14982 2756 15659
intro 15660
dne 15661
mp 14980 15656 15662
intro 15663
mp 14982 2756 6906
intro 15665
dne 15666
mp 1215 15664 15667
intro 15668
mp 14984 2756 2756
intro 15670
intro 15671
mp 14986 2756 15672
intro 15673
dne 15674
= 0 127
imp 15676 89
= 2 142
imp 15678 89
all 15679
imp 15680 89
= 0 1
imp 15682 89
imp 15683 317
imp 112 15684
spec 225 0 2756
spec 15685 127 15686
spec 112 127 2756
mp 15681 15687 15688
refl 0
law 15690
subst 206 0 127 2756 15691
mp 3985 2756 15692
intro 15693
mp 15677 15689 15694
mp 432 15675 15695
mp 14983 15669 15696
mp 15020 2756 15697
intro 15698
gen 15699
mp 14989 15006 15700
intro 15701
dne 15702
mp 1793 2756 15703
intro 15704
subst 1414 17 0 2756 2942
subst 14907 0 17 15706 14911
mp 14845 14894 15707
subst 2277 1 5 15708 3313
subst 14832 5 1 15709 14958
mp 14828 14829 15710
intro 15711
mp 14822 14823 15712
intro 15713
mp 14812 14813 15714
intro 15715
mp 14799 14800 15716
intro 15717
mp 1793 2756 15718
intro 15719
mp 14974 15705 15720
intro 15721
dne 15722
intro 15723
intro 15724
gen 15725
gen 15726
gen 15727
intro 15728
gen 15729
mp 14776 14973 15730
mp 1799 14766 15731
intro 15732
+ 127 1849
* 795 15734
+ 15735 12386
+ 5 7617
* 795 15737
+ 15738 13486
+ 15739 591
= 15736 15740
* 795 584
+ 15742 267
= 1 15743
refl 1743
law 15745
subst 15744 1743 591 2756 15746
refl 591
law 15748
subst 6761 591 1743 15747 15749
* 15743 142
+ 15735 15751
= 15752 1
* 1742 150
+ 1746 15754
* 1743 5
+ 1756 15756
+ 15757 584
+ 7619 13134
* 15742 148
+ 15759 15760
= 15761 1
+ 1749 15754
+ 1776 2810
+ 15764 591
+ 15765 15760
= 15766 1
* 5 142
* 5 14535
* 127 14535
+ 15770 584
+ 15769 15771
+ 15768 15772
+ 14291 15773
* 15743 17
+ 15738 15775
+ 15776 591
= 1 15777
= 15777 1
+ 15769 15770
+ 15768 15780
+ 14291 15781
+ 15782 584
* 584 795
* 17 15784
* 142 15784
+ 15785 15786
+ 7779 15787
+ 1152 15788
+ 15789 591
= 15790 1
+ 15781 584
+ 14291 15792
+ 15788 591
+ 1152 15794
+ 1152 1
= 15795 15796
= 15794 1
+ 15780 584
+ 15768 15799
+ 15787 591
+ 7779 15801
+ 7779 1
= 15802 15803
+ 15787 1
+ 15786 1
+ 15785 15806
= 15805 15807
* 591 2293
* 127 15809
+ 15810 5
+ 15811 1
+ 15810 8
= 15812 15813
all 15814
spec 23 15769 2756
spec 15815 15770 15816
spec 15808 584 15817
refl 15800
law 15819
subst 15804 15799 15772 15818 15820
+ 15788 1
+ 7779 15805
= 15822 15823
+ 13561 5
+ 15825 1
+ 13561 8
= 15826 15827
all 15828
spec 23 15768 2756
spec 15829 15780 15830
spec 15824 584 15831
subst 15798 15800 15773 15821 15832
refl 15793
law 15834
subst 15797 15792 15773 15833 15835
+ 15789 1
+ 1152 15822
= 15837 15838
* 17 2293
+ 15840 5
+ 15841 1
+ 15840 8
= 15842 15843
all 15844
spec 23 14291 2756
spec 15845 15781 15846
spec 15839 584 15847
subst 15791 15793 15774 15836 15848
+ 1 591
= 15777 15850
= 15776 1
+ 14291 15770
+ 15768 15769
+ 15853 15854
+ 1152 15786
+ 7779 15785
+ 15856 15857
= 15858 1
+ 15770 15854
+ 14291 15860
+ 15786 15857
+ 1152 15862
= 15863 15796
= 15862 1
+ 15770 15769
+ 15768 15866
+ 15786 15785
+ 7779 15868
= 15869 15803
+ 1 15786
= 15806 15871
spec 15 15770 2756
spec 15872 15769 15873
refl 15867
law 15875
subst 15870 15866 15780 15874 15876
+ 15786 15803
+ 7779 15806
= 15878 15879
* 267 15809
+ 15881 8
+ 15881 1
+ 5 15883
= 15882 15884
all 15885
spec 34 15770 2756
spec 15886 15768 15887
spec 15880 15769 15888
subst 15865 15867 15781 15877 15889
refl 15861
law 15891
subst 15864 15860 15781 15890 15892
+ 15856 1
+ 1152 15806
= 15894 15895
spec 15845 15770 15846
spec 15896 15854 15897
subst 15859 15861 15782 15893 15898
+ 15853 15756
+ 15856 15775
= 15901 15894
= 15775 1
+ 142 14535
* 15904 5
+ 267 15784
* 15906 17
= 15907 1
* 14535 5
+ 1576 15909
* 15784 17
+ 1776 15911
= 15912 1
+ 15768 15909
+ 7779 15911
= 15915 15803
= 15911 1
* 267 1351
* 17 795
* 584 15919
= 15920 1
* 268 762
spec 13642 762 13643
* 1023 762
* 1849 795
* 1 795
= 15925 15926
refl 15924
law 15928
subst 15927 1023 268 13667 15929
= 1 15925
spec 13697 762 13698
subst 15931 15924 15918 15932 15929
subst 15921 15924 15922 15930 15933
subst 15921 15922 15769 15923 15934
* 267 2512
* 584 13018
= 15937 2386
= 2812 15926
spec 66 762 2756
spec 15939 5 15940
refl 15936
law 15942
subst 15938 2512 1351 15941 15943
* 15784 1
* 584 2812
= 15945 15946
spec 13521 762 13522
spec 15947 5 15948
subst 15917 15936 15918 15944 15949
subst 15917 15918 15769 15935 15950
refl 15914
law 15952
subst 15916 15909 15769 15951 15953
+ 1 15911
= 15912 15955
spec 13626 5 13627
refl 15910
law 15958
subst 15956 1576 15768 15957 15959
subst 15913 15914 15854 15954 15960
* 15906 1
+ 1025 15945
= 15962 15963
* 8945 1
+ 2386 59
= 15965 15966
all 15967
spec 80 142 2756
spec 15968 14535 15969
spec 15964 5 15970
subst 15908 15910 15854 15961 15971
= 15775 13486
= 15743 1
+ 14535 142
+ 15784 1
+ 1 15784
= 15976 15977
spec 15 14535 2756
spec 15978 142 15979
= 15743 8789
spec 15939 267 15940
subst 15981 1742 14535 15982 15746
subst 15974 15975 15904 15980 15983
refl 15756
law 15985
subst 15973 1743 15904 15984 15986
subst 15903 15905 15854 15972 15987
refl 15900
law 15989
subst 15902 15756 15854 15988 15990
+ 1 15775
= 15776 15992
= 15738 1
* 762 13677
+ 5 1040
* 795 15996
= 15997 1
* 762 869
+ 1747 15999
* 795 1040
+ 2810 16001
= 16002 1
+ 14291 15999
+ 1152 16001
= 16005 15796
= 16001 1
* 127 1742
* 142 15742
= 16009 1578
refl 16008
law 16011
subst 16010 1742 14535 15982 16012
* 3759 267
* 142 2812
= 3765 16015
* 1023 1
* 267 59
= 16017 16018
all 16019
spec 86 127 2756
spec 16020 762 16021
spec 16016 267 16022
* 13348 267
* 13358 584
= 16025 7148
spec 15939 127 15940
refl 16024
law 16028
subst 16026 13348 3759 16027 16029
= 1 16025
* 13358 1
* 795 1578
= 16032 16033
* 2906 1
* 2293 59
= 16035 16036
all 16037
spec 86 762 2756
spec 16038 127 16039
spec 16034 267 16040
subst 16031 16024 15999 16041 16029
subst 16007 16024 16014 16030 16042
subst 16007 16014 16008 16023 16043
subst 16007 16008 15770 16013 16044
refl 16004
law 16046
subst 16006 15999 15770 16045 16047
+ 1 16001
= 16002 16049
spec 15939 1 15940
refl 16000
law 16052
subst 16050 1747 14291 16051 16053
subst 16003 16004 15853 16048 16054
* 2293 8
+ 2906 2908
= 16056 16057
all 16058
spec 74 762 2756
spec 16059 1 16060
spec 14678 869 16061
subst 15998 16000 15853 16055 16062
= 15738 2812
= 15737 8
spec 13494 127 13495
refl 1755
law 16067
subst 16065 1754 869 16066 16068
refl 1756
law 16070
subst 16064 1755 13677 16069 16071
subst 15994 15995 15853 16063 16072
refl 15757
law 16074
subst 15993 1756 15853 16073 16075
subst 15852 15900 15855 15991 16076
subst 15852 15855 15782 15899 16077
refl 15758
law 16079
subst 15851 15757 15782 16078 16080
subst 15779 15783 15774 15849 16081
subst 15778 15758 15774 16082 16080
+ 15768 584
+ 14291 16084
+ 16085 15780
+ 7779 591
+ 1152 16087
+ 16088 15787
= 16089 1
+ 16084 15780
+ 14291 16091
+ 16087 15787
+ 1152 16093
= 16094 15796
= 16093 1
+ 584 15780
+ 15768 16097
+ 591 15787
+ 7779 16099
= 16100 15803
= 16099 1
+ 584 15770
+ 15769 16103
+ 591 15786
+ 15785 16105
+ 15785 1
= 16106 16107
= 8953 15850
spec 15 584 2756
spec 16109 15770 16110
refl 16104
law 16112
subst 16108 16103 15771 16111 16113
+ 591 16107
+ 15785 8953
= 16115 16116
+ 762 8
+ 5 11543
= 16118 16119
all 16120
spec 34 584 2756
spec 16121 15769 16122
spec 16117 15770 16123
subst 16102 16104 15772 16114 16124
refl 16098
law 16126
subst 16101 16097 15772 16125 16127
+ 16087 1
+ 7779 8953
= 16129 16130
spec 15829 584 15830
spec 16131 15780 16132
subst 16096 16098 15773 16128 16133
refl 16092
law 16135
subst 16095 16091 15773 16134 16136
+ 16088 1
+ 1152 16129
= 16138 16139
spec 15845 16084 15846
spec 16140 15780 16141
subst 16090 16092 15774 16137 16142
+ 16085 15754
+ 16088 15760
= 16145 16138
= 15760 1
+ 5 127
* 14535 16148
* 15784 8762
= 16150 1
* 14535 127
+ 15909 16152
* 15784 142
+ 15911 16154
= 16155 1
+ 15769 16152
+ 15785 16154
= 16158 16107
= 16154 1
* 267 3759
* 584 3764
= 16162 1
* 869 762
* 142 2386
= 1041 16165
spec 16020 267 16021
spec 16166 762 16167
* 1754 762
* 7617 795
= 16170 15926
refl 16169
law 16172
subst 16171 1754 869 16066 16173
= 1 16170
* 7617 1
* 584 1578
= 16176 16177
spec 13521 127 13522
spec 16178 762 16179
subst 16175 16169 16161 16180 16173
subst 16163 16169 16164 16174 16181
subst 16163 16164 15770 16168 16182
* 267 13348
* 584 13358
= 16185 2386
refl 16184
law 16187
subst 16186 13348 3759 16027 16188
spec 15947 127 15948
subst 16160 16184 16161 16189 16190
subst 16160 16161 15770 16183 16191
refl 16157
law 16193
subst 16159 16152 15770 16192 16194
+ 1 16154
= 16155 16196
refl 16153
law 16198
subst 16197 15909 15769 15951 16199
subst 16156 16157 15780 16195 16200
* 15784 25
+ 15911 15945
= 16202 16203
* 15809 8
* 15809 5
* 15809 1
+ 16206 16207
= 16205 16208
all 16209
spec 74 14535 2756
spec 16210 5 16211
spec 16204 127 16212
subst 16151 16153 15780 16201 16213
* 14535 150
* 15784 148
= 16216 15945
spec 9100 5 9101
refl 16215
law 16219
subst 16217 150 16148 16218 16220
* 1 148
= 15760 16222
refl 15754
law 16224
subst 16223 1742 14535 15982 16225
subst 16147 16215 16149 16221 16226
subst 16147 16149 15780 16214 16227
refl 16144
law 16229
subst 16146 15754 15780 16228 16230
+ 1 15760
= 15766 16232
= 15765 1
+ 14291 15768
+ 16235 584
+ 1152 7779
+ 16237 1
+ 1152 15803
= 16238 16239
spec 15845 15768 15846
spec 16240 584 16241
= 15765 15850
= 15764 1
+ 15768 14291
+ 1 7779
= 15803 16246
spec 15 15768 2756
spec 16247 14291 16248
+ 15768 1747
+ 7779 2810
= 16251 15803
refl 16250
law 16253
subst 16252 1747 14291 16051 16254
+ 1 2810
= 15764 16256
refl 1748
law 16258
subst 16257 1576 15768 15957 16259
subst 16244 16250 16245 16255 16260
subst 16244 16245 16235 16249 16261
refl 1749
law 16263
subst 16243 1748 16235 16262 16264
subst 16234 16236 16085 16242 16265
refl 15763
law 16267
subst 16233 1749 16085 16266 16268
subst 15767 16144 16086 16231 16269
subst 15767 16086 15774 16143 16270
subst 15767 15774 15758 16083 16271
= 15761 16232
refl 15755
law 16274
subst 16273 1746 1749 2756 16275
subst 15762 15763 15758 16272 16276
* 17 762
+ 2068 15770
+ 16278 16279
+ 15769 16280
= 1 15761
+ 16278 2068
+ 16283 15780
* 127 795
+ 16285 11972
+ 16286 15787
= 16287 1
+ 15769 16279
+ 16278 16289
+ 16285 16107
+ 16285 1
+ 15785 16292
= 16291 16293
* 142 2293
+ 16295 8
+ 16295 1
+ 5 16297
= 16296 16298
all 16299
spec 34 16278 2756
spec 16300 15769 16301
spec 16294 16279 16302
+ 2068 15780
+ 16278 16304
+ 11972 15787
+ 16285 16306
= 16307 16292
+ 11972 16107
+ 11972 1
+ 15785 16310
= 16309 16311
+ 11990 8
+ 11990 1
+ 5 16314
= 16313 16315
all 16316
spec 34 2068 2756
spec 16317 15769 16318
spec 16312 15770 16319
refl 16305
law 16321
subst 16308 16304 16289 16320 16322
+ 16286 1
+ 16285 16310
= 16324 16325
+ 16295 5
+ 16327 1
= 16328 16296
all 16329
spec 23 16278 2756
spec 16330 2068 16331
spec 16326 15780 16332
subst 16288 16305 16290 16323 16333
subst 16288 16290 16281 16303 16334
+ 16283 15754
+ 16286 15760
= 16337 16324
refl 16336
law 16339
subst 16338 15754 15780 16228 16340
= 15759 1
+ 2068 16278
+ 1 11972
= 16310 16344
spec 15 2068 2756
spec 16345 16278 16346
+ 2068 1745
+ 11972 13134
= 16349 16310
spec 15939 17 15940
refl 16348
law 16352
subst 16350 1745 16278 16351 16353
= 15759 15522
spec 13626 127 13627
refl 1746
law 16357
subst 16355 1668 2068 16356 16358
subst 16342 16348 16343 16354 16359
subst 16342 16343 16283 16347 16360
subst 16273 1746 16283 16361 16275
subst 15762 16336 16284 16341 16362
subst 15762 16284 16281 16335 16363
subst 16282 15755 16281 16364 16275
+ 15769 16278
+ 16366 16279
+ 15785 16285
+ 16368 1
= 16369 16293
spec 15815 16278 15816
spec 16370 16279 16371
* 1743 127
+ 16366 16373
+ 16368 15751
= 16375 16369
= 15751 1
* 15904 127
* 15906 142
= 16379 1
+ 1668 16152
+ 7619 16154
= 16382 1
+ 2068 16152
+ 11972 16154
= 16385 16310
refl 16384
law 16387
subst 16386 16152 15770 16192 16388
= 16382 16196
refl 16381
law 16391
subst 16390 1668 2068 16356 16392
subst 16383 16384 16279 16389 16393
spec 15964 127 15970
subst 16380 16381 16279 16394 16395
= 15751 12386
refl 16373
law 16398
subst 16397 1743 15904 15984 16399
subst 16377 16378 16279 16396 16400
refl 16374
law 16402
subst 16376 16373 16279 16401 16403
+ 1 15751
= 15752 16405
= 15735 1
+ 268 17
* 762 16408
+ 13294 127
* 795 16410
= 16411 1
* 762 268
+ 16413 1745
* 795 13294
+ 16415 13134
= 16416 1
+ 15769 1745
+ 15785 13134
= 16419 16107
refl 16418
law 16421
subst 16420 1745 16278 16351 16422
= 16416 15522
= 16415 1
* 5 1742
* 17 15742
= 16427 70
refl 16426
law 16429
subst 16428 1742 14535 15982 16430
* 1351 267
* 15919 1
* 17 2812
= 16433 16434
spec 13316 762 13317
spec 16435 267 16436
* 2512 267
* 13018 584
= 16439 7148
refl 16438
law 16441
subst 16440 2512 1351 15941 16442
= 1 16439
* 13018 1
* 795 70
= 16445 16446
spec 16038 5 16039
spec 16447 267 16448
subst 16444 16438 16413 16449 16442
subst 16425 16438 16432 16443 16450
subst 16425 16432 16426 16437 16451
subst 16425 16426 15769 16431 16452
refl 16414
law 16454
subst 16424 16413 15769 16453 16455
subst 16417 16418 16366 16423 16456
* 795 13873
+ 16415 2812
= 16458 16459
spec 16059 268 16060
spec 16460 17 16461
subst 16412 16414 16366 16457 16462
= 15735 2812
= 15734 1
+ 17 268
spec 8861 268 8862
= 15734 128
refl 1024
law 16469
subst 16468 1023 268 13667 16470
subst 16465 16466 16408 16467 16471
refl 1751
law 16473
subst 16464 1024 16408 16472 16474
subst 16407 16409 16366 16463 16475
+ 1751 16373
refl 16477
law 16478
subst 16406 1751 16366 16476 16479
subst 15753 16374 16367 16404 16480
subst 15753 16367 16281 16372 16481
subst 15753 16281 15755 16365 16482
subst 15753 15755 15758 16277 16483
subst 15741 1743 591 15750 16484
intro 16485
intro 16486
gen 16487
gen 16488
gen 16489
gen 16490
gen 16491
gen 16492
gen 16493
gen 16494
gen 16495
mp 1770 15733 16496
intro 16497
mp 1726 2756 2756
intro 16499
intro 16500
mp 1728 2756 16501
intro 16502
dne 16503
mp 356 2756 2756
intro 16505
intro 16506
mp 1725 16504 16507
intro 16508
dne 16509
mp 356 2756 16510
mp 488 2756 2756
intro 16512
intro 16513
mp 1728 2756 16514
intro 16515
dne 16516
mp 488 2756 16517
mp 1484 2756 2756
intro 16519
intro 16520
mp 1486 2756 16521
intro 16522
dne 16523
mp 1481 2756 2756
intro 16525
intro 16526
mp 1483 16524 16527
intro 16528
dne 16529
spec 1480 1 16530
mp 569 16531 2756
mp 488 16532 2756
intro 16533
intro 16534
gen 16535
mp 1731 16518 16536
intro 16537
mp 1734 16511 16538
intro 16539
intro 16540
gen 16541
gen 16542
gen 16543
mp 1741 16498 16544
intro 16545
imp 1413 206
+ 163 1
= 16548 142
imp 16549 89
imp 1215 16550
imp 16551 89
imp 16552 89
all 16553
imp 16554 89
imp 565 16555
imp 16556 89
imp 16547 16557
imp 16558 89
imp 16559 89
all 16560
= 1399 267
imp 16562 89
imp 495 16563
imp 16564 89
imp 16565 89
all 16566
imp 16567 89
imp 313 16568
imp 16569 89
imp 1654 16570
imp 16571 89
imp 16572 89
all 16573
imp 16574 89
spec 1662 17 2756
spec 16575 5 16576
+ 267 1578
= 1577 16578
imp 16579 89
all 16580
imp 16581 89
imp 16582 89
all 16583
imp 16584 89
spec 16583 1 2756
+ 127 7818
= 7820 16587
spec 1711 0 2756
= 1533 1
+ 163 17
= 16591 1
+ 142 14814
= 1 16593
= 16593 1
add0 127
law 16596
= 16593 143
refl 16587
law 16599
subst 16598 7818 0 14933 16600
subst 16595 8868 127 16597 16601
subst 16594 16587 127 16602 16600
imp 1413 15253
+ 326 17
= 16605 142
imp 16606 89
all 16607
imp 16608 89
imp 16609 89
imp 812 16610
imp 16611 89
imp 565 16612
imp 16613 89
imp 16604 16614
imp 16615 89
imp 3985 1433
= 162 267
imp 16618 89
imp 1677 16619
imp 16620 89
imp 16621 89
all 16622
imp 16623 89
imp 432 16624
imp 16625 89
imp 16617 16626
imp 16627 89
imp 3985 4023
= 14976 267
imp 16630 89
all 16631
imp 16632 89
imp 16633 89
imp 1215 16634
imp 16635 89
imp 432 16636
imp 16637 89
imp 16629 16638
imp 16639 89
imp 16640 16549
imp 16628 16641
imp 4000 1433
+ 1776 1
= 16644 584
imp 16645 89
imp 2795 16646
imp 16647 89
imp 16648 89
all 16649
imp 16650 89
imp 3889 16651
imp 16652 89
imp 16643 16653
imp 16654 89
imp 4000 15287
= 4002 584
imp 16657 89
all 16658
imp 16659 89
imp 16660 89
imp 1677 16661
imp 16662 89
imp 3889 16663
imp 16664 89
imp 16656 16665
imp 16666 89
imp 16667 1679
imp 16655 16668
all 16669
= 1637 591
imp 16671 89
imp 1215 16672
imp 16673 89
imp 16674 89
all 16675
imp 16676 89
imp 565 16677
imp 16678 89
imp 1636 16679
imp 16680 89
= 1 584
imp 1413 16682
= 1416 591
imp 16684 89
all 16685
imp 16686 89
imp 16687 89
imp 495 16688
imp 16689 89
imp 565 16690
imp 16691 89
imp 16683 16692
imp 16693 89
= 1399 584
imp 16694 16695
imp 16681 16696
all 16697
all 16698
spec 1707 127 2756
spec 16699 17 16700
spec 16670 1 16701
spec 16642 5 16702
mp 16559 16703 2756
mp 16616 16704 2756
subst 16592 127 16587 16603 16705
+ 13486 5
= 1 16591
= 16591 42
refl 1436
law 16710
subst 16709 70 13486 13532 16711
subst 16708 1436 16707 16712 16711
+ 5 13486
spec 3545 13486 3546
= 1533 25
refl 7820
law 16717
subst 16716 70 13486 13532 16718
subst 16590 16714 16707 16715 16719
subst 16590 16707 1436 16713 16720
subst 16590 1436 16587 16706 16721
mp 16588 16589 16722
intro 16723
mp 1713 16586 16724
intro 16725
mp 16585 2756 16726
intro 16727
gen 16728
mp 16561 16577 16729
intro 16730
dne 16731
intro 16732
gen 16733
gen 16734
gen 16735
mp 1720 16546 16736
intro 16737
imp 3985 1413
+ 1668 1
= 16740 267
imp 16741 89
imp 1677 16742
imp 16743 89
imp 16744 89
all 16745
imp 16746 89
imp 432 16747
imp 16748 89
imp 16739 16749
imp 16750 89
imp 16640 1641
imp 16751 16752
imp 432 16753
imp 16667 1682
imp 16655 16755
imp 3889 16756
all 16757
imp 16695 89
imp 495 16759
imp 16760 89
imp 16694 16761
imp 16681 16762
imp 565 16763
all 16764
all 16765
spec 1701 127 2756
spec 16766 17 16767
spec 16758 5 16768
spec 16754 1 16769
= 0 17
imp 16771 89
= 2 127
imp 16773 89
all 16774
imp 16775 89
spec 15685 17 15686
spec 112 17 2756
mp 16776 16777 16778
subst 206 0 17 2756 15691
mp 1413 2756 16780
intro 16781
mp 16772 16779 16782
mp 565 16770 16783
mp 1648 16784 2756
mp 1427 16785 2756
mp 1400 2756 2756
intro 16787
intro 16788
mp 1402 16786 16789
intro 16790
dne 16791
mp 1400 2756 16792
intro 16793
= 517 1
mp 1415 2756 2756
intro 16796
intro 16797
mp 1426 2756 16798
intro 16799
dne 16800
mp 1413 16801 2756
spec 3 1 2756
= 517 13
= 421 1
* 0 5
spec 49 5 2756
= 421 13486
refl 69
law 16809
subst 16808 17 0 2756 16810
subst 16805 16806 0 16807 16811
refl 1399
law 16813
subst 16804 69 0 16812 16814
subst 16795 2 1 16803 16815
subst 16795 1 127 16802 16816
mp 1400 2756 16817
intro 16818
mp 14974 16794 16819
intro 16820
dne 16821
intro 16822
intro 16823
gen 16824
gen 16825
gen 16826
gen 16827
mp 1708 16738 16828
intro 16829
mp 1645 2756 2756
intro 16831
intro 16832
mp 1647 2756 16833
intro 16834
dne 16835
mp 565 16836 2756
= 517 142
imp 16838 89
imp 1222 16839
imp 16840 89
= 3988 267
imp 16842 89
all 16843
imp 16844 89
imp 16845 89
imp 1222 16846
imp 16847 89
imp 1667 16843
imp 16849 89
+ 7619 1
= 16851 584
imp 16852 89
imp 2795 16853
imp 16854 89
imp 3986 89
imp 11285 16856
+ 1668 5
= 16858 267
imp 16859 89
imp 583 16860
imp 16861 89
+ 7619 17
= 16863 584
imp 16864 89
imp 15147 16865
imp 16866 89
+ 1023 1
= 16868 584
imp 16869 89
imp 2795 16870
imp 16871 89
= 142 5
imp 16873 1685
imp 16874 89
imp 16872 16875
imp 16867 16876
= 634 591
imp 16878 89
all 16879
imp 16880 89
+ 15463 127
= 16882 591
imp 16883 89
imp 16881 16884
imp 16885 89
+ 1778 1
= 16887 591
imp 16888 89
imp 2886 16889
imp 16890 89
= 267 5
imp 11285 89
imp 16892 16893
imp 16894 89
imp 16891 16895
imp 16886 16896
all 16897
+ 15482 17
= 16899 762
imp 16900 89
imp 11542 16901
imp 16902 89
+ 1182 1
= 16904 762
imp 16905 89
imp 4673 16906
imp 16907 89
= 584 5
imp 16909 1685
imp 16910 89
imp 16908 16911
imp 16903 16912
all 16913
all 16914
= 14046 795
imp 16916 89
imp 5890 16917
imp 16918 89
+ 2512 1
= 16920 795
imp 16921 89
imp 5270 16922
imp 16923 89
imp 16924 1687
imp 16919 16925
all 16926
all 16927
all 16928
= 1669 2293
imp 16930 89
imp 1667 16931
imp 16932 89
= 1678 2293
imp 16934 89
imp 1677 16935
imp 16936 89
imp 16937 1687
imp 16933 16938
all 16939
all 16940
all 16941
all 16942
spec 1694 267 2756
spec 16943 142 16944
spec 16929 127 16945
spec 16915 5 16946
spec 16898 1 16947
spec 16877 17 16948
mp 16862 16949 2756
mp 16850 16950 2756
mp 3986 2756 2756
intro 16952
intro 16953
mp 16857 16951 16954
intro 16955
dne 16956
subst 16855 5 17 16957 2756
intro 16958
mp 1667 2756 2756
mp 16842 16960 2756
intro 16961
mp 16850 16959 16962
mp 1673 2756 16963
intro 16964
gen 16965
mp 16844 2756 16966
intro 16967
dne 16968
intro 16969
mp 16845 2756 2756
intro 16971
intro 16972
mp 16847 2756 16973
intro 16974
dne 16975
mp 16845 16970 16976
intro 16977
mp 16847 2756 4844
intro 16979
dne 16980
mp 1222 16978 16981
intro 16982
= 5 142
imp 3985 16984
imp 432 16848
imp 16986 89
imp 16985 16987
mp 16986 2756 2756
intro 16989
intro 16990
mp 16988 2756 16991
intro 16992
dne 16993
mp 432 16994 2756
mp 16848 16983 16995
intro 16996
mp 1638 2756 2756
intro 16998
intro 16999
mp 1640 2756 17000
intro 17001
dne 17002
mp 1638 16997 17003
intro 17004
mp 1640 2756 6906
intro 17006
dne 17007
mp 1215 17005 17008
intro 17009
mp 1641 17010 2756
mp 16841 2756 17011
intro 17012
gen 17013
mp 1643 16837 17014
intro 17015
dne 17016
intro 17017
intro 17018
intro 17019
gen 17020
gen 17021
gen 17022
gen 17023
mp 1702 16830 17024
intro 17025
= 267 208
imp 17027 89
all 17028
spec 410 142 2756
= 304 371
imp 17031 89
all 17032
imp 17033 89
= 304 633
imp 17035 89
all 17036
imp 17037 89
imp 5918 317
imp 17038 17039
spec 4533 183 4534
spec 17040 142 17041
imp 112 308
spec 190 0 2756
spec 17043 17 17044
mp 16776 17045 16778
mp 17034 17042 17046
intro 16960
intro 17048
mp 1672 2756 17049
intro 17050
dne 17051
mp 1667 17047 17052
mp 3889 17030 17053
= 142 17
imp 1683 89
imp 17055 17056
imp 17057 89
= 634 6
imp 17059 89
all 17060
imp 17061 89
* 208 142
+ 17063 127
= 17064 584
imp 17065 89
imp 17062 17066
imp 17067 89
* 208 17
+ 17069 5
= 17070 584
imp 17071 89
imp 188 17072
imp 17073 89
= 128 267
imp 17075 89
all 17076
imp 17077 89
= 8459 127
imp 17079 89
all 17080
imp 17081 89
= 8 584
imp 17083 89
all 17084
imp 17085 89
= 267 1
imp 17086 17087
imp 9011 17088
spec 229 142 2756
spec 17089 17 17090
= 737 183
imp 17092 89
all 17093
imp 17094 89
* 6 127
+ 17096 17
= 17097 591
+ 58 142
= 17099 591
imp 17100 436
imp 17098 17101
imp 17095 17102
= 634 371
imp 17104 89
all 17105
imp 17106 89
* 183 5
+ 17108 127
= 17109 762
* 183 1
+ 17111 267
= 17112 762
imp 17113 219
imp 17110 17114
imp 17107 17115
all 17116
= 2946 633
imp 17118 89
all 17119
imp 17120 89
+ 1285 142
= 17122 795
= 659 795
imp 17124 219
imp 17123 17125
imp 17121 17126
all 17127
all 17128
= 641 2293
= 644 2293
imp 17131 219
imp 17130 17132
imp 639 17133
all 17134
all 17135
all 17136
= 641 3045
= 644 3045
imp 17139 219
imp 17138 17140
imp 639 17141
all 17142
all 17143
all 17144
all 17145
spec 653 584 2756
spec 17146 1 17147
spec 17137 5 17148
spec 17129 127 17149
spec 17117 17 17150
spec 17103 142 17151
mp 188 17152 2756
mp 17071 17153 2756
mp 17065 17154 2756
mp 17082 17091 17155
= 2946 183
imp 17157 89
all 17158
imp 17159 89
* 6 267
+ 17161 142
= 17162 591
+ 58 17
= 17164 591
imp 17165 17086
imp 17163 17166
imp 17160 17167
= 3210 371
imp 17169 89
all 17170
imp 17171 89
+ 17108 267
= 17173 762
+ 17111 127
= 17175 762
imp 17176 219
imp 17174 17177
imp 17172 17178
all 17179
= 4420 633
imp 17181 89
all 17182
imp 17183 89
+ 1285 584
= 17185 795
imp 17186 17125
imp 17184 17187
all 17188
all 17189
spec 17137 127 17148
spec 17190 5 17191
spec 17180 142 17192
spec 17168 17 17193
mp 17062 17194 2756
mp 17065 17195 2756
mp 17071 17196 2756
mp 17078 17156 17197
mp 17055 2756 17198
+ 17063 5
= 17064 17200
= 9099 42
imp 17202 17055
= 8789 13
imp 17204 16892
all 17205
spec 46 127 2756
spec 17206 5 17207
spec 17203 17063 17208
= 17162 1
= 17097 17164
refl 142
law 17212
subst 15287 142 17 17198 17213
refl 17070
law 17215
subst 17211 17 142 17214 17216
= 1 17097
subst 17218 17070 584 2756 17216
subst 10332 17070 17200 17217 17219
subst 17210 584 17200 17220 2756
mp 17201 17209 17221
mp 1683 17199 17222
intro 17223
intro 17224
mp 17071 2756 2756
intro 17226
intro 17227
mp 17073 2756 17228
intro 17229
dne 17230
mp 17071 17225 17231
intro 17232
mp 188 2756 2756
intro 17234
intro 17235
mp 17073 2756 17236
intro 17237
dne 17238
mp 188 17233 17239
intro 17240
+ 1997 17
= 17242 591
imp 17243 89
imp 9039 17244
imp 17245 89
subst 17246 267 208 2756 2756
mp 17074 17241 17247
intro 17248
mp 17065 2756 2756
intro 17250
intro 17251
mp 17067 2756 17252
intro 17253
dne 17254
mp 17065 17249 17255
intro 17256
mp 17062 2756 2756
intro 17258
intro 17259
mp 17067 2756 17260
intro 17261
dne 17262
mp 17062 17257 17263
intro 17264
+ 7113 142
= 17266 591
imp 17267 89
imp 5928 17268
imp 17269 89
subst 17270 267 208 2756 2756
mp 17068 17265 17271
mp 17058 2756 17272
intro 17273
gen 17274
mp 17029 17054 17275
intro 17276
dne 17277
intro 17278
intro 17279
gen 17280
gen 17281
gen 17282
gen 17283
gen 17284
gen 17285
mp 1695 17026 17286
intro 17287
= 1399 142
imp 17289 89
imp 495 17290
imp 17291 89
imp 17292 89
all 17293
imp 17294 89
imp 17295 89
all 17296
imp 17297 89
imp 317 17298
spec 1411 5 2756
spec 17299 1 17300
spec 15685 1 15686
spec 112 1 2756
mp 112 17302 17303
subst 206 0 1 2756 15691
mp 206 2756 17305
intro 17306
mp 15683 17304 17307
mp 317 17301 17308
imp 16561 89
imp 3985 206
imp 1682 89
all 17312
imp 17313 89
imp 432 17314
imp 17315 89
imp 17311 17316
imp 17317 89
imp 17318 89
all 17319
imp 17320 89
spec 17319 5 2756
imp 1641 16751
imp 1682 16655
all 17324
imp 16761 16681
all 17326
all 17327
spec 1652 127 2756
spec 17328 17 17329
spec 17325 5 17330
spec 17323 1 17331
mp 1403 17332 2756
mp 1648 17322 17333
intro 17334
mp 17321 2756 17335
intro 17336
gen 17337
mp 1405 2756 17338
intro 17339
dne 17340
mp 17310 2756 17341
intro 17342
gen 17343
mp 1408 17309 17344
intro 17345
dne 17346
mp 1661 2756 17347
intro 17348
= 0 0
imp 206 17350
+ 3352 1
= 17352 17
imp 17353 89
imp 451 17354
imp 17355 89
imp 17356 89
all 17357
imp 17358 89
imp 317 17359
imp 17360 89
imp 17351 17361
imp 17362 89
spec 1659 0 2756
intro 15691
mp 17351 2756 17365
imp 317 15683
spec 204 0 2756
spec 17367 1 17368
mp 317 17369 2756
subst 2277 1 0 2756 3313
mp 15682 17370 17371
intro 17372
dne 17373
intro 17374
mp 17360 17366 17375
intro 17376
mp 17363 17364 17377
intro 17378
mp 1661 2756 17379
intro 17380
mp 207 17349 17381
intro 17382
dne 17383
gen 17384
gen 17385
mp 1663 17288 17386
intro 17387
spec 17367 17 17368
= 304 183
imp 17390 89
all 17391
imp 17392 89
imp 201 317
imp 17393 17394
spec 4533 208 4534
spec 17395 17 17396
spec 17043 1 17044
mp 112 17398 17303
mp 308 17397 17399
mp 495 2756 2756
intro 17401
intro 17402
mp 1402 2756 17403
intro 17404
dne 17405
mp 495 17400 17406
mp 565 17389 17407
mp 16771 17408 15706
intro 17409
dne 17410
intro 17411
mp 1636 2756 17412
spec 1642 1 2756
mp 1403 17414 2756
intro 17415
intro 17416
mp 1645 17413 17417
intro 17418
intro 17419
gen 17420
gen 17421
gen 17422
gen 17423
mp 1653 17388 17424
intro 17425
spec 1542 5 11970
+ 267 326
= 12860 17428
imp 17429 89
all 17430
imp 17431 89
imp 17432 89
all 17433
imp 17434 89
imp 12874 12867
imp 17435 17436
+ 267 1576
= 17438 1588
imp 17439 89
all 17440
imp 17441 89
imp 17442 89
all 17443
imp 17444 89
= 17438 1579
imp 17446 89
all 17447
imp 17448 89
imp 17449 89
all 17450
imp 17451 89
imp 1586 17452
imp 17445 17453
all 17454
spec 1573 5 12034
spec 17455 17 17456
spec 17437 0 17457
= 1533 17428
imp 17459 89
all 17460
imp 17461 89
imp 17462 89
all 17463
imp 17464 89
imp 12874 17465
spec 1597 17 12053
spec 17466 5 17467
imp 3929 12874
imp 3876 17469
spec 12917 17 12918
spec 17470 5 17471
mp 1618 2756 2756
intro 17473
intro 17474
mp 1620 2756 17475
intro 17476
dne 17477
mp 569 2756 2756
intro 17479
intro 17480
mp 1617 17478 17481
intro 17482
dne 17483
mp 569 17472 17484
mp 1553 17485 2756
mp 12851 17468 17486
mp 12905 17458 17487
spec 1610 17 12094
mp 1620 2756 16514
intro 17490
dne 17491
mp 488 17489 17492
mp 12834 17488 17493
mp 12843 17427 17494
mp 356 2756 17495
mp 569 2756 17484
imp 440 3877
all 17498
imp 17499 89
imp 3876 17500
imp 17501 89
imp 17502 89
imp 1474 17503
mp 17502 2756 2756
intro 17505
intro 17506
mp 17504 2756 17507
intro 17508
dne 17509
mp 17499 2756 2756
intro 17511
intro 17512
mp 17501 17510 17513
intro 17514
dne 17515
spec 17498 1 17516
+ 267 69
= 17518 11962
imp 17519 89
all 17520
imp 17521 89
imp 17522 89
all 17523
imp 17524 89
spec 1542 127 11970
= 17518 12898
imp 17527 89
all 17528
imp 17529 89
imp 17530 89
all 17531
imp 17532 89
+ 584 163
= 17534 17428
imp 17535 89
all 17536
imp 17537 89
imp 17538 89
all 17539
imp 17540 89
= 17534 2375
imp 17542 89
all 17543
imp 17544 89
imp 17545 89
all 17546
imp 17547 89
imp 12874 17548
imp 17541 17549
+ 591 1576
= 17551 1588
imp 17552 89
all 17553
imp 17554 89
imp 17555 89
all 17556
imp 17557 89
= 17551 1579
imp 17559 89
all 17560
imp 17561 89
imp 17562 89
all 17563
imp 17564 89
imp 1586 17565
imp 17558 17566
all 17567
spec 1573 127 12034
spec 17568 17 17569
spec 17550 0 17570
+ 267 70
= 12827 17572
imp 17573 89
all 17574
imp 17575 89
imp 17576 89
all 17577
imp 17578 89
spec 17466 127 17467
= 3956 4014
imp 17581 89
all 17582
imp 17583 89
imp 17584 89
all 17585
imp 17586 89
+ 267 1182
= 17588 2435
imp 17589 89
all 17590
imp 17591 89
imp 17592 89
all 17593
imp 17594 89
imp 17595 12874
imp 14869 17596
= 326 591
imp 17598 89
all 17599
imp 17600 89
imp 7662 1586
imp 17601 17602
all 17603
spec 1607 142 12082
spec 17604 17 17605
spec 17597 127 17606
mp 440 17607 2756
= 7697 2435
imp 17609 89
all 17610
imp 17611 89
imp 17612 89
all 17613
imp 17614 89
imp 17615 15285
spec 15249 127 15250
spec 17616 17 17617
mp 2394 17618 2756
mp 17587 17608 17619
mp 17579 17580 17620
mp 17533 17571 17621
mp 488 17489 2756
mp 12834 17622 17623
mp 17525 17526 17624
mp 569 17517 17625
mp 440 17626 2756
intro 17627
intro 17628
gen 17629
mp 1623 17497 17630
intro 17631
mp 1626 17496 17632
intro 17633
intro 17634
intro 17635
gen 17636
gen 17637
gen 17638
gen 17639
mp 1635 17426 17640
intro 17641
+ 0 1578
= 1577 17643
imp 17644 89
all 17645
imp 17646 89
imp 17647 89
all 17648
imp 17649 89
+ 17 14814
= 17651 1534
imp 17652 89
all 17653
imp 17654 89
spec 17648 0 2756
= 7819 11962
spec 17653 1 2756
= 17651 1
= 163 1
+ 0 163
= 1 17661
= 17661 1
+ 0 13486
spec 3 13486 2756
= 17661 2
refl 11962
law 17667
subst 17666 70 13486 13532 17668
subst 17663 17664 13486 17665 17669
subst 17662 11962 13486 17670 17668
subst 17660 13486 11962 17671 13532
= 1 163
refl 70
law 17674
subst 17673 70 5 2756 17675
subst 1684 70 11962 17672 17676
= 17651 25
refl 7819
law 17679
subst 17678 7818 0 14933 17680
subst 17659 8356 5 8361 17681
subst 17659 5 11962 17677 17682
mp 17657 17658 17683
intro 17684
mp 17655 17656 17685
intro 17686
mp 17650 2756 17687
intro 17688
gen 17689
mp 1455 2756 17690
intro 17691
dne 17692
intro 17693
gen 17694
gen 17695
mp 1612 17642 17696
intro 17697
= 3956 3856
imp 17699 89
all 17700
imp 17701 89
imp 17702 89
all 17703
imp 17704 89
= 17588 1223
imp 17706 89
all 17707
imp 17708 89
imp 17709 89
all 17710
imp 17711 89
+ 584 2512
= 17713 2514
imp 17714 89
all 17715
imp 17716 89
imp 17717 89
all 17718
imp 17719 89
* 591 421
+ 267 17721
= 17722 1223
imp 17723 89
all 17724
imp 17725 89
spec 17718 69 2756
* 584 69
+ 142 17728
+ 127 13696
= 17729 17730
spec 17724 70 2756
= 17722 1
* 1849 5
+ 142 17734
* 1752 17
+ 267 17736
= 17737 1
+ 127 13695
* 1752 5
+ 142 17740
= 17741 1
* 1 13294
+ 17743 127
* 591 163
+ 142 17745
= 1 17746
= 17746 1
+ 127 17743
spec 9100 17743 9101
= 17746 143
= 17745 1
* 584 13486
* 591 13488
= 17754 1
* 1 1849
* 5 1752
= 17757 59
refl 17756
law 17759
subst 17758 1849 13294 13304 17760
* 7148 17
* 830 1
* 5 1184
= 17763 17764
spec 85 584 13504
spec 17765 17 17766
* 2386 17
* 1182 127
= 17769 1997
spec 13302 1 13303
refl 17768
law 17772
subst 17770 2386 7148 17771 17773
= 1 17769
spec 13332 1 13333
spec 13520 17 17776
subst 17775 17768 17753 17777 17773
subst 17755 17768 17762 17774 17778
subst 17755 17762 17756 17767 17779
subst 17755 17756 17743 17761 17780
= 17745 1184
refl 13696
law 17783
subst 17782 70 13486 13532 17784
subst 17752 17753 17743 17781 17785
refl 17730
law 17787
subst 17751 13696 17743 17786 17788
subst 17748 17749 17744 17750 17789
subst 17747 17730 17744 17790 17788
= 17741 143
= 17740 1
* 3699 5
= 17794 1
* 17 7148
* 127 830
= 17797 1
* 13486 584
spec 13793 584 13794
* 70 584
* 163 591
= 17802 7182
refl 17801
law 17804
subst 17803 70 13486 13532 17805
= 1 17802
spec 13315 584 13808
subst 17807 17801 17796 17808 17805
subst 17798 17801 17799 17806 17809
subst 17798 17799 17743 17800 17810
* 127 1182
= 17812 326
refl 13641
law 17814
subst 17813 2386 7148 17771 17815
* 127 1184
= 13655 17817
spec 13806 584 13807
spec 17818 1 17819
subst 17795 13641 17796 17816 17820
subst 17795 17796 17743 17811 17821
= 17740 64
refl 13695
law 17824
subst 17823 1849 13294 13304 17825
subst 17793 13640 17743 17822 17826
refl 17739
law 17828
subst 17792 13695 17743 17827 17829
subst 17742 17749 17744 17750 17830
subst 17742 17744 17730 17791 17831
+ 142 64
= 3956 17833
= 1 1752
refl 1849
law 17836
subst 17835 1849 267 2756 17837
subst 17834 267 1849 17838 13595
subst 13590 17739 17730 17832 17839
subst 13663 1546 17730 17840 2756
+ 267 13486
= 17737 17842
refl 17735
law 17844
subst 17843 1849 267 2756 17845
subst 17738 1545 17730 17841 17846
+ 13295 142
= 1 17737
+ 142 13295
spec 8790 13295 8791
= 17737 8459
= 17736 1
* 13294 5
* 3699 17
= 17855 1
* 17 1900
* 127 13309
= 17858 1
* 13052 584
spec 13852 584 13853
* 69 584
* 421 591
= 17863 7182
refl 17862
law 17865
subst 17864 69 13052 13705 17866
= 1 17863
spec 13864 584 13865
subst 17868 17862 17857 17869 17866
subst 17859 17862 17860 17867 17870
subst 17859 17860 13295 17861 17871
* 17 1778
* 127 7724
= 17874 326
refl 17873
law 17876
subst 17875 1778 1900 13321 17877
spec 17818 5 17819
subst 17856 17873 17857 17878 17879
subst 17856 17857 13295 17872 17880
= 17736 13486
refl 17734
law 17883
subst 17882 1849 13294 13304 17884
subst 17853 17854 13295 17881 17885
subst 17852 17734 13295 17886 17845
subst 17738 17850 17848 17851 17887
subst 17849 17735 17848 17888 17845
= 17722 8459
= 17721 1
= 17721 1184
refl 17728
law 17893
subst 17892 69 13052 13705 17894
subst 17891 13181 13295 13339 17895
refl 17729
law 17897
subst 17890 17728 13295 17896 17898
subst 17733 17850 17848 17851 17899
subst 17733 17848 17735 17889 17900
subst 17733 17735 17730 17847 17901
mp 17731 17732 17902
intro 17903
mp 17726 17727 17904
intro 17905
mp 17720 2756 17906
intro 17907
gen 17908
mp 1549 2756 17909
intro 17910
dne 17911
mp 17712 2756 17912
intro 17913
gen 17914
mp 1552 2756 17915
intro 17916
dne 17917
mp 17705 2756 17918
intro 17919
gen 17920
mp 1602 2756 17921
intro 17922
dne 17923
intro 17924
intro 17925
gen 17926
gen 17927
gen 17928
gen 17929
mp 1609 17698 17930
intro 17931
spec 17585 1 2756
= 1579 1577
spec 3950 5 2756
+ 142 1776
= 1 17936
refl 1577
law 17938
subst 17937 1577 1579 2756 17939
mp 17934 17935 17940
intro 17941
mp 3952 17933 17942
intro 17943
mp 17587 2756 17944
intro 17945
gen 17946
mp 1582 2756 17947
intro 17948
dne 17949
mp 3955 2756 17950
intro 17951
gen 17952
mp 1585 2756 17953
intro 17954
dne 17955
intro 17956
gen 17957
gen 17958
gen 17959
mp 1599 17932 17960
intro 17961
= 7716 2514
imp 17963 89
all 17964
imp 17965 89
imp 17966 89
all 17967
imp 17968 89
+ 584 2812
= 7330 17970
imp 17971 89
all 17972
imp 17973 89
imp 17974 89
all 17975
imp 17976 89
* 762 148
+ 591 17978
= 17979 2514
imp 17980 89
all 17981
imp 17982 89
spec 17975 150 2756
* 591 150
+ 584 17985
* 591 25
+ 142 17987
= 17986 17988
spec 17981 25 2756
= 17979 1
+ 584 1752
+ 17992 1182
+ 591 15421
+ 17994 1745
= 17995 1
+ 267 7724
+ 17997 1182
+ 584 13348
+ 17999 1745
= 18000 1
+ 17588 7724
+ 584 1745
+ 18003 13348
= 18004 1
+ 1223 7724
+ 7771 13348
= 18007 1
+ 13309 142
+ 7182 18009
* 762 150
+ 267 18011
= 1 18012
= 18012 1
+ 7182 13309
+ 142 18015
+ 1351 3759
+ 267 18017
= 18018 1
+ 142 13309
+ 7182 18020
+ 267 3759
+ 1351 18022
+ 1351 1
= 18023 18024
spec 8790 13309 8791
refl 18021
law 18027
subst 18025 18020 18009 18026 18028
+ 267 18024
+ 1351 8459
= 18030 18031
spec 8852 7182 8853
spec 18032 13309 18033
subst 18019 18021 18010 18029 18034
= 18012 8459
= 18011 1
* 591 42
* 762 16148
= 18039 1
+ 1184 7724
+ 2512 13348
= 18042 1
+ 7182 7724
+ 1351 13348
= 18045 18024
refl 18044
law 18047
subst 18046 7724 13309 14294 18048
= 18042 15502
refl 18041
law 18051
subst 18050 1184 7182 14429 18052
subst 18043 18044 18015 18049 18053
* 762 8
+ 2512 1747
= 18055 18056
spec 14679 1 14680
spec 18057 17 18058
subst 18040 18041 18015 18054 18059
= 18011 1747
spec 8861 1 8862
refl 17987
law 18063
subst 18061 25 42 18062 18064
subst 18037 18038 18015 18060 18065
refl 17988
law 18067
subst 18036 17987 18015 18066 18068
subst 18014 18016 18010 18035 18069
subst 18013 17988 18010 18070 18068
+ 7182 142
+ 18072 13309
+ 1351 267
+ 18074 3759
= 18075 1
+ 18074 1
= 18077 18031
+ 15919 5
+ 18079 1
+ 15919 8
= 18080 18081
all 18082
spec 23 7182 2756
spec 18083 142 18084
spec 18078 13309 18085
subst 18076 18021 18010 18029 18086
+ 18072 7724
+ 18074 13348
= 18089 18077
refl 18088
law 18091
subst 18090 7724 13309 14294 18092
= 18007 15502
= 7771 1
+ 142 7182
spec 8790 7182 8791
= 7771 8459
refl 1223
law 18099
subst 18098 1184 7182 14429 18100
subst 18095 18096 18072 18097 18101
refl 18006
law 18103
subst 18094 1223 18072 18102 18104
subst 18008 18088 18073 18093 18105
subst 18008 18073 18010 18087 18106
subst 18008 18010 17988 18071 18107
= 18004 15502
refl 18002
law 18110
subst 18109 17588 1223 2756 18111
subst 18005 18006 17988 18108 18112
+ 830 14060
= 1 18004
+ 830 267
+ 18116 13309
+ 16278 584
+ 18118 3759
= 18119 1
+ 830 14094
+ 16278 14096
+ 16278 1
= 18122 18123
refl 18121
law 18125
subst 18124 14094 14060 14102 18126
+ 18118 1
+ 16278 8849
= 18128 18129
+ 16285 5
+ 18131 1
+ 16285 8
= 18132 18133
all 18134
spec 23 830 2756
spec 18135 267 18136
spec 18130 13309 18137
subst 18120 18121 18114 18127 18138
+ 18116 7724
+ 18118 13348
= 18141 18128
refl 18140
law 18143
subst 18142 7724 13309 14294 18144
= 18003 1
+ 267 830
spec 14100 830 14101
= 18003 8849
spec 14292 5 14293
refl 17588
law 18151
subst 18149 1182 830 18150 18152
subst 18146 18147 18116 18148 18153
subst 18109 17588 18116 18154 18111
subst 18005 18140 18117 18145 18155
subst 18005 18117 18114 18139 18156
subst 18115 18002 18114 18157 18111
+ 14060 830
+ 14336 16278
= 18160 1
+ 13309 18116
+ 3759 18123
+ 16278 14188
= 18163 18164
spec 14203 830 14204
spec 18165 267 18166
+ 13309 18147
+ 584 16278
+ 3759 18169
= 18170 14188
refl 18168
law 18172
subst 18171 18147 18116 18148 18173
spec 14374 830 14380
subst 18161 18168 18162 18174 18175
subst 18161 18162 18114 18167 18176
+ 14060 1182
+ 14336 1745
= 18179 14372
refl 18178
law 18181
subst 18180 1182 830 18150 18182
+ 1 1745
= 18000 18184
= 17999 1
= 17999 8849
refl 17997
law 18188
subst 18187 7724 13309 14294 18189
subst 18186 14094 14060 14102 18190
refl 17998
law 18192
subst 18185 17997 14060 18191 18193
subst 18001 18178 18159 18183 18194
subst 18001 18159 18114 18177 18195
subst 18001 18114 18002 18158 18196
subst 18001 18002 17988 18113 18197
= 17995 18184
refl 17993
law 18200
subst 18199 17992 17997 2756 18201
subst 17996 17998 17988 18198 18202
+ 3699 584
+ 830 18204
= 1 17995
+ 18204 830
+ 3704 591
+ 18208 16278
= 18209 1
+ 830 584
+ 3699 18211
+ 3704 18123
+ 3704 1
+ 16278 18214
= 18213 18215
* 267 795
+ 18217 8
+ 18217 1
+ 5 18219
= 18218 18220
all 18221
spec 34 3699 2756
spec 18222 830 18223
spec 18216 584 18224
+ 584 830
+ 3699 18226
+ 591 16278
+ 3704 18228
= 18229 18214
spec 16109 830 16110
refl 18227
law 18232
subst 18230 18226 18211 18231 18233
+ 18208 1
+ 3704 8953
= 18235 18236
+ 18217 5
+ 18238 1
= 18239 18218
all 18240
spec 23 3699 2756
spec 18241 584 18242
spec 18237 830 18243
subst 18210 18227 18212 18234 18244
subst 18210 18212 18205 18225 18245
+ 18204 1182
+ 18208 1745
= 18248 18235
refl 18247
law 18250
subst 18249 1182 830 18150 18251
= 17994 1
+ 584 3699
spec 16109 3699 16110
= 17994 8953
spec 14292 127 14293
refl 17992
law 18258
subst 18256 1752 3699 18257 18259
subst 18253 18254 18204 18255 18260
subst 18199 17992 18204 18261 18201
subst 17996 18247 18207 18252 18262
subst 17996 18207 18205 18246 18263
subst 18206 17993 18205 18264 18201
+ 830 3699
+ 584 18266
+ 16278 3704
+ 591 18268
= 18269 1
+ 830 18254
+ 591 3704
+ 16278 18272
= 18273 18123
refl 18271
law 18275
subst 18274 18254 18204 18255 18276
+ 591 18123
+ 16278 8953
= 18278 18279
spec 16121 830 16122
spec 18280 3699 18281
subst 18270 18271 18205 18277 18282
= 17979 8953
= 17978 1
* 591 16148
* 762 8762
= 18287 1
+ 1182 1752
+ 1745 15421
= 18290 1
+ 830 1752
+ 16278 15421
= 18293 18123
refl 18292
law 18295
subst 18294 1752 3699 18257 18296
+ 1 15421
= 18290 18298
refl 18289
law 18300
subst 18299 1182 830 18150 18301
subst 18291 18292 18266 18297 18302
* 762 25
+ 1745 1747
= 18304 18305
spec 14679 5 14680
spec 18306 127 18307
subst 18288 18289 18266 18303 18308
= 17978 1747
refl 17985
law 18311
subst 18310 150 16148 16218 18312
subst 18285 18286 18266 18309 18313
refl 17986
law 18315
subst 18284 17985 18266 18314 18316
subst 17991 18267 18205 18283 18317
subst 17991 18205 17993 18265 18318
subst 17991 17993 17988 18203 18319
mp 17989 17990 18320
intro 18321
mp 17983 17984 18322
intro 18323
mp 17977 2756 18324
intro 18325
gen 18326
mp 17708 2756 18327
intro 18328
dne 18329
mp 17969 2756 18330
intro 18331
gen 18332
mp 17711 2756 18333
intro 18334
dne 18335
mp 15177 2756 18336
intro 18337
gen 18338
mp 1549 2756 18339
intro 18340
dne 18341
mp 15170 2756 18342
intro 18343
gen 18344
mp 1552 2756 18345
intro 18346
dne 18347
intro 18348
intro 18349
gen 18350
gen 18351
gen 18352
gen 18353
mp 1575 17962 18354
intro 18355
+ 127 161
= 1578 18357
imp 18358 89
all 18359
imp 18360 89
= 1578 161
imp 18362 89
all 18363
imp 18364 89
= 1025 5
imp 18366 89
all 18367
imp 18368 89
= 1025 8799
imp 18370 89
all 18371
imp 18372 89
= 1025 142
imp 18374 89
all 18375
imp 18376 89
imp 18373 18377
imp 18369 18378
= 2386 5
imp 18380 89
all 18381
imp 18382 89
= 2386 18
imp 18384 89
all 18385
imp 18386 89
= 2386 17
imp 18388 89
all 18389
imp 18390 89
imp 18387 18391
imp 18383 18392
all 18393
spec 1531 127 2756
spec 18394 17 18395
spec 18379 163 18396
= 163 163
spec 18363 5 2756
refl 163
law 18400
mp 18398 18399 18401
intro 18402
mp 18365 18397 18403
= 326 1533
spec 18359 1 2756
= 1576 1
= 1 18357
refl 1533
law 18409
subst 18408 1533 1534 2756 18410
+ 0 1576
= 1 18412
= 18412 1
+ 0 1997
spec 3 1997 2756
= 18412 2
spec 13542 1 13543
refl 1534
law 18419
subst 18417 326 1997 18418 18420
subst 18414 18415 1997 18416 18421
subst 18413 1534 1997 18422 18420
subst 18407 1997 1534 18423 18418
subst 18407 1534 1533 18411 18424
mp 18405 18406 18425
intro 18426
mp 18361 18404 18427
mp 1603 2756 18428
intro 18429
gen 18430
mp 1537 2756 18431
intro 18432
dne 18433
mp 330 2756 18434
intro 18435
gen 18436
mp 1540 2756 18437
intro 18438
dne 18439
intro 18440
gen 18441
gen 18442
mp 1544 18356 18443
intro 18444
+ 5 17
= 326 18446
imp 18447 89
all 18448
imp 18449 89
= 1578 17
imp 18451 89
all 18452
imp 18453 89
= 1578 18
imp 18455 89
all 18456
imp 18457 89
imp 18458 12169
imp 18454 18459
= 1025 17
imp 18461 89
all 18462
imp 18463 89
= 1025 18
imp 18465 89
all 18466
imp 18467 89
imp 18468 18369
imp 18464 18469
all 18470
spec 1526 17 2756
spec 18471 1 18472
spec 18460 5 18473
mp 1202 18474 2756
subst 12169 8 13 3547 2756
mp 18450 18475 18476
intro 18477
intro 18478
gen 18479
gen 18480
gen 18481
mp 1532 18445 18482
intro 18483
= 1578 2339
imp 18485 89
all 18486
= 1025 127
imp 18488 89
all 18489
imp 18490 89
= 8901 142
imp 18492 89
all 18493
imp 18494 89
spec 102 142 2756
subst 18383 0 17 15706 18496
intro 18497
= 9136 7928
imp 18499 89
all 18500
imp 18501 89
= 8800 7915
imp 18503 89
all 18504
imp 18505 89
= 143 0
imp 18507 89
all 18508
imp 18509 89
imp 18506 18510
+ 547 1
= 18512 18
imp 18513 89
all 18514
imp 18515 89
imp 18516 9001
all 18517
spec 181 17 2756
spec 18518 0 18519
spec 18511 127 18520
= 8901 7928
imp 18522 89
all 18523
imp 18524 89
= 9136 8443
imp 18526 89
all 18527
imp 18528 89
+ 142 267
+ 18530 1
= 18531 8906
imp 18532 89
all 18533
imp 18534 89
= 18531 5
imp 18536 89
all 18537
imp 18538 89
imp 8915 18539
imp 18535 18540
+ 267 584
+ 18542 1
= 18543 17
imp 18544 89
all 18545
imp 18546 89
= 18543 5
imp 18548 89
all 18549
imp 18550 89
imp 123 18551
imp 18547 18552
all 18553
spec 140 9089 2756
spec 18554 2339 18555
spec 18541 7903 18556
= 9089 2339
= 9124 1
imp 18559 18539
spec 125 9089 2756
spec 18560 2339 18561
= 1 8443
refl 2339
law 18564
subst 18563 2339 9089 9102 18565
mp 18558 18562 18566
mp 18529 18557 18567
= 143 7928
imp 18569 89
all 18570
imp 18571 89
= 8911 267
imp 18573 89
all 18574
imp 18575 89
imp 8463 8915
imp 18576 18577
+ 584 267
+ 18579 1
= 18580 17
imp 18581 89
all 18582
imp 18583 89
= 18580 5
imp 18585 89
all 18586
imp 18587 89
imp 123 18588
imp 18584 18589
all 18590
spec 140 2339 2756
spec 18591 127 18592
spec 18578 7903 18593
mp 18495 18594 2756
= 127 7903
imp 11127 8463
spec 125 127 2756
spec 18597 7903 18598
= 1 7928
spec 3 127 2756
refl 7903
law 18602
subst 18600 7903 127 18601 18603
mp 18596 18599 18604
mp 18572 18595 18605
mp 18525 18568 18606
mp 18502 18521 18607
mp 14780 14908 18608
mp 1413 18498 18609
intro 18610
= 16868 142
imp 18612 89
all 18613
imp 18614 89
= 8901 1023
imp 18616 89
all 18617
imp 18618 89
= 8911 1849
imp 18620 89
all 18621
imp 18622 89
+ 1849 1
= 18624 5
imp 18625 89
all 18626
imp 18627 89
imp 18628 8915
imp 18623 18629
spec 18591 1578 18592
spec 18630 127 18631
= 2339 1578
= 8443 1
imp 18634 8915
spec 125 2339 2756
spec 18635 1578 18636
= 1 1023
refl 1578
law 18639
subst 18638 1578 2339 2756 18640
mp 18633 18637 18641
mp 18619 18632 18642
= 16644 142
imp 18644 89
all 18645
imp 18646 89
= 16868 1776
imp 18648 89
all 18649
imp 18650 89
= 18624 1775
imp 18652 89
all 18653
imp 18654 89
+ 1775 1
= 18656 5
imp 18657 89
all 18658
imp 18659 89
imp 18660 18628
imp 18655 18661
+ 1752 1
= 18663 17
imp 18664 89
all 18665
imp 18666 89
= 18663 5
imp 18668 89
all 18669
imp 18670 89
imp 123 18671
imp 18667 18672
all 18673
spec 140 1578 2756
spec 18674 1576 18675
spec 18662 127 18676
= 18624 1778
imp 18678 89
all 18679
imp 18680 89
imp 123 18681
imp 8942 18682
= 8953 591
imp 18684 89
all 18685
imp 18686 89
+ 7724 1
= 18688 1182
imp 18689 89
all 18690
imp 18691 89
imp 123 18692
imp 18687 18693
all 18694
= 11543 127
imp 18696 89
all 18697
imp 18698 89
+ 1745 1
= 18700 163
imp 18701 89
all 18702
imp 18703 89
imp 123 18704
imp 18699 18705
all 18706
all 18707
spec 172 142 2756
spec 18708 142 18709
spec 18695 1 18710
spec 18683 5 18711
spec 107 142 2756
mp 8932 18712 18713
imp 360 352
spec 221 5 2756
spec 18715 1 18716
mp 215 18717 2756
mp 219 18714 18718
mp 18651 18677 18719
= 1576 127
= 1776 1
imp 18722 18660
spec 125 1576 2756
spec 18723 127 18724
mp 18721 18725 2756
mp 18647 18720 18726
mp 18615 18643 18727
mp 18495 18611 18728
mp 18491 2756 18729
intro 18730
= 2386 142
imp 18732 89
all 18733
imp 18734 89
spec 18733 1 2756
= 3948 8443
+ 1 1778
= 18738 9099
= 1778 142
imp 18739 18740
+ 1 7724
= 18742 13
= 7724 5
imp 18743 18744
all 18745
spec 46 1025 2756
spec 18746 127 18747
spec 18741 142 18748
= 2385 1
+ 1776 1025
+ 1775 1778
= 18752 1
* 267 25
* 584 150
= 18755 1
= 18755 2386
refl 18754
law 18758
subst 18757 25 5 2756 18759
subst 18756 1023 8443 2756 18760
= 1 18755
* 584 128
+ 1775 2386
= 18763 18764
* 591 8
+ 1182 1184
= 18766 18767
all 18768
spec 74 267 2756
spec 18769 17 18770
spec 18765 1 18771
subst 18762 18754 18751 18772 18759
subst 18753 18754 8443 18761 18773
= 2385 18738
= 1 1775
refl 1776
law 18777
subst 18776 1776 142 2756 18778
refl 3948
law 18780
subst 18775 142 1776 18779 18781
subst 18750 18751 8443 18774 18782
mp 18737 18749 18783
mp 18488 18736 18784
intro 18785
mp 18735 2756 18786
intro 18787
gen 18788
mp 122 2756 18789
intro 18790
dne 18791
mp 18491 2756 18792
intro 18793
mp 215 18731 18794
intro 18795
dne 18796
mp 18491 2756 18797
intro 18798
gen 18799
mp 18487 2756 18800
intro 18801
dne 18802
mp 18454 2756 18803
intro 18804
gen 18805
mp 329 2756 18806
intro 18807
dne 18808
intro 18809
intro 18810
gen 18811
gen 18812
gen 18813
mp 1527 18484 18814
intro 18815
spec 102 1 2756
mp 102 2756 18817
spec 92 1 2756
mp 92 2756 18819
intro 10487
gen 18821
mp 1511 18820 18822
intro 18823
mp 1514 18818 18824
intro 18825
gen 18826
mp 1518 18816 18827
intro 18828
spec 229 1 2756
spec 228 0 18830
mp 1506 18831 2756
mp 112 18832 17303
intro 18833
gen 18834
mp 1508 18829 18835
intro 18836
imp 488 1684
imp 1202 18838
spec 1469 5 2756
spec 18839 1 18840
mp 1493 2756 2756
intro 18842
intro 18843
mp 1495 2756 18844
intro 18845
dne 18846
mp 1490 2756 2756
intro 18848
intro 18849
mp 1492 18847 18850
intro 18851
dne 18852
spec 1489 5 18853
mp 1474 2756 2756
intro 18855
intro 18856
mp 1486 2756 18857
intro 18858
dne 18859
mp 1474 18854 18860
mp 1478 2756 2756
intro 18862
intro 18863
mp 1483 16524 18864
intro 18865
dne 18866
mp 1478 18861 18867
mp 1456 18841 18868
mp 1495 2756 17481
intro 18870
dne 18871
mp 569 16531 18872
mp 1492 18847 16514
intro 18874
dne 18875
mp 488 18873 18876
mp 356 18869 18877
intro 18878
intro 18879
gen 18880
gen 18881
gen 18882
gen 18883
mp 1502 18837 18884
intro 18885
imp 352 1684
imp 136 18887
spec 229 5 2756
spec 18888 1 18889
imp 207 136
imp 1202 18891
spec 1459 5 2756
spec 18892 1 18893
mp 1456 18894 2756
mp 207 18895 2756
mp 123 18890 18896
spec 1459 1 2756
spec 1458 5 18898
mp 356 18899 2756
mp 2772 18900 2756
mp 219 18897 18901
mp 119 2756 18902
intro 18903
subst 1434 5 0 2756 7081
subst 119 0 5 18905 2756
intro 18906
= 48 17
imp 18908 89
all 18909
imp 18910 89
spec 1465 5 2756
subst 488 1 0 2756 2756
mp 18911 18912 18913
mp 1433 18907 18914
subst 2277 1 5 18915 3313
mp 119 2756 18916
intro 18917
mp 207 18904 18918
intro 18919
dne 18920
mp 119 2756 18921
intro 18922
subst 1684 0 1 17371 2756
intro 18924
spec 1465 1 2756
subst 356 5 0 2756 2756
mp 1464 18926 18927
mp 206 18925 18928
mp 119 2756 18929
intro 18930
mp 2772 18923 18931
intro 18932
dne 18933
intro 18934
intro 18935
gen 18936
gen 18937
mp 1470 18886 18938
intro 18939
spec 49 1 2756
= 1 16806
refl 48
law 18943
subst 18942 48 5 2756 18944
subst 1684 48 0 18941 18945
mp 1433 2756 18946
intro 18947
gen 18948
mp 1463 2756 18949
intro 18950
dne 18951
intro 18952
gen 18953
mp 1466 18940 18954
intro 18955
= 16548 17
imp 18957 89
all 18958
imp 18959 89
= 128 163
imp 18961 89
all 18962
imp 18963 89
= 143 161
imp 18965 89
all 18966
imp 18967 89
= 162 5
imp 18969 89
all 18970
imp 18971 89
imp 18972 707
imp 18968 18973
all 9003
spec 140 17 2756
spec 18975 70 18976
spec 18974 5 18977
= 143 1576
imp 18979 89
all 18980
imp 18981 89
imp 317 18982
spec 347 17 2756
spec 18983 1 18984
mp 317 18985 17308
mp 18964 18978 18986
imp 17660 18972
spec 125 70 2756
spec 18988 5 18989
mp 1453 18990 2756
mp 18960 18987 18991
intro 18992
= 163 326
subst 18994 1 0 2756 17675
subst 17660 7818 0 14933 18995
subst 1684 70 0 18996 17676
mp 1433 2756 18997
intro 18998
mp 207 18993 18999
mp 132 2756 19000
intro 19001
gen 19002
mp 1455 2756 19003
intro 19004
dne 19005
intro 19006
intro 19007
gen 19008
gen 19009
mp 1460 18956 19010
intro 19011
imp 1427 89
all 19013
imp 19014 89
imp 16640 89
all 19016
imp 19017 89
spec 19016 1 2756
imp 1641 16640
imp 1682 16667
all 19021
imp 16761 16694
all 19023
all 19024
spec 1431 127 2756
spec 19025 17 19026
spec 19022 5 19027
spec 19020 1 19028
mp 1403 19029 2756
mp 1427 19019 19030
intro 19031
mp 19018 2756 19032
intro 19033
gen 19034
mp 1405 2756 19035
intro 19036
dne 19037
mp 19015 2756 19038
intro 19039
gen 19040
mp 1408 17309 19041
intro 19042
dne 19043
mp 1450 2756 19044
intro 19045
= 5 5
imp 206 19047
+ 59 17
= 19049 17
imp 19050 89
all 19051
imp 19052 89
imp 19053 89
imp 201 19054
imp 19055 89
imp 317 19056
imp 19057 89
imp 19048 19058
imp 19059 89
spec 1448 5 2756
intro 7081
mp 19048 2756 19062
mp 19057 19063 17375
intro 19064
mp 19060 19061 19065
intro 19066
mp 1450 2756 19067
intro 19068
mp 207 19046 19069
intro 19070
dne 19071
gen 19072
gen 19073
mp 1452 19012 19074
intro 19075
mp 1415 2756 17412
mp 495 2756 17406
spec 1418 5 2756
mp 1402 2756 16789
intro 19080
dne 19081
mp 1400 19079 19082
intro 19083
mp 1420 19078 19084
intro 19085
intro 19086
mp 1424 19077 19087
intro 19088
intro 19089
gen 19090
gen 19091
gen 19092
gen 19093
mp 1432 19076 19094
intro 19095
spec 410 1 2756
mp 317 19097 2756
imp 16555 89
all 19099
imp 19100 89
imp 16568 89
all 19102
imp 19103 89
subst 1434 5 208 2756 7081
= 7 183
imp 19106 89
all 19107
imp 19108 89
+ 17111 5
= 19110 142
imp 19111 89
all 19112
imp 19113 89
imp 19114 89
imp 19109 19115
imp 19116 89
imp 19117 89
all 19118
spec 388 1 2756
spec 387 17 19120
= 7 633
imp 19122 89
all 19123
imp 19124 89
+ 1285 1
= 19126 267
imp 19127 89
imp 19125 19128
imp 19129 89
imp 19130 89
all 19131
imp 19132 89
imp 19133 89
all 19134
imp 19135 89
= 7 635
imp 19137 89
all 19138
imp 19139 89
+ 640 1
= 19141 584
imp 19142 89
imp 19140 19143
imp 19144 89
imp 19145 89
all 19146
imp 19147 89
imp 19148 89
all 19149
imp 19150 89
spec 19149 1 2756
imp 658 19112
imp 19153 89
spec 19131 5 2756
mp 658 2756 2756
mp 19111 19156 2756
intro 19157
mp 19154 19155 19158
intro 19159
mp 19133 19152 19160
intro 19161
mp 19151 2756 19162
intro 19163
gen 19164
mp 19113 2756 19165
intro 19166
dne 19167
intro 19168
mp 19114 2756 2756
intro 19170
intro 19171
mp 19116 2756 19172
intro 19173
dne 19174
mp 19114 19169 19175
intro 19176
mp 19109 2756 2756
intro 19178
intro 19179
mp 19116 2756 19180
intro 19181
dne 19182
mp 19109 19177 19183
intro 19184
mp 19117 19185 2756
mp 19136 2756 19186
intro 19187
gen 19188
mp 19119 19121 19189
intro 19190
dne 19191
subst 19104 208 5 19105 19192
mp 19101 2756 19193
intro 19194
gen 19195
mp 211 19098 19196
intro 19197
dne 19198
intro 19199
gen 19200
gen 19201
mp 1412 19096 19202
intro 19203
all 3725
all 3785
all 19206
spec 1064 127 2756
spec 19207 17 19208
spec 19205 5 19209
spec 3629 1 19210
intro 19211
intro 19212
intro 19213
intro 19214
gen 19215
gen 19216
gen 19217
gen 19218
mp 1398 19204 19219
intro 19220
imp 1969 89
all 19222
imp 19223 89
imp 906 19224
all 19225
imp 1942 89
all 19227
imp 19228 89
ind 906
spec 19227 51 2756
mp 302 19231 12363
intro 19232
mp 19229 19230 19233
imp 6985 89
all 19235
imp 19236 89
spec 19235 13486 2756
s 13561
+ 19239 1
= 19240 993
imp 19241 89
all 19242
imp 19243 89
+ 998 13561
= 17 19245
imp 19246 89
all 19247
imp 19248 89
imp 19249 89
imp 19244 19250
imp 19251 89
imp 19252 89
imp 6974 19253
imp 19254 89
imp 19255 89
imp 247 19256
imp 19257 89
imp 19258 89
all 19259
imp 19260 89
imp 19261 89
all 19262
imp 19263 89
imp 1996 19264
s 3699
+ 19266 1
= 19267 874
imp 19268 89
all 19269
imp 19270 89
+ 879 3699
= 17 19272
imp 19273 89
all 19274
imp 19275 89
imp 19276 89
imp 19271 19277
imp 19278 89
imp 19279 89
imp 12397 19280
imp 19281 89
imp 19282 89
imp 247 19283
imp 19284 89
imp 19285 89
all 19286
imp 19287 89
imp 19288 89
all 19289
imp 19290 89
imp 1181 19291
all 19292
spec 902 17 2756
spec 19293 5 19294
spec 19265 1 19295
mp 860 19296 2756
mp 899 19238 19297
intro 19298
mp 19237 2756 19299
intro 19300
gen 19301
mp 905 2756 19302
intro 19303
dne 19304
intro 19305
gen 19306
mp 19226 19234 19307
gen 19308
mp 908 19221 19309
intro 19310
= 1284 993
imp 19312 89
all 19313
imp 19314 89
+ 998 1040
= 17 19316
imp 19317 89
all 19318
imp 19319 89
imp 19320 89
imp 19315 19321
imp 19322 89
imp 19323 89
imp 6974 19324
imp 19325 89
imp 19326 89
imp 247 19327
imp 19328 89
imp 19329 89
all 19330
imp 19331 89
imp 19332 89
all 19333
imp 19334 89
s 3608
+ 19336 1
= 19337 3086
imp 19338 89
all 19339
imp 19340 89
+ 3091 3608
= 17 19342
imp 19343 89
all 19344
imp 19345 89
imp 19346 89
imp 19341 19347
imp 19348 89
imp 19349 89
imp 7225 19350
imp 19351 89
imp 19352 89
imp 247 19353
imp 19354 89
imp 19355 89
all 19356
imp 19357 89
imp 19358 89
all 19359
imp 19360 89
imp 19349 9611
imp 19362 89
imp 19363 89
all 19364
imp 19365 89
imp 19366 89
all 19367
spec 9631 1819 9656
s 4179
+ 19370 1
= 19371 3673
imp 19372 89
all 19373
imp 19374 89
+ 3678 4179
= 17 19376
imp 19377 89
all 19378
imp 19379 89
imp 19380 89
imp 19375 19381
imp 19382 89
imp 19383 89
imp 7252 19384
imp 19385 89
imp 19386 89
imp 247 19387
imp 19388 89
imp 19389 89
all 19390
imp 19391 89
imp 19392 89
all 19393
imp 19394 89
imp 4602 4285
all 19396
all 19397
s 4255
+ 19399 1
= 19400 4608
imp 19401 89
all 19402
imp 19403 89
+ 4613 4255
= 17 19405
imp 19406 89
all 19407
imp 19408 89
imp 19409 89
imp 19404 19410
imp 19411 89
imp 19412 89
imp 19398 19413
imp 19414 89
imp 19415 89
imp 247 19416
imp 19417 89
imp 19418 89
all 19419
imp 19420 89
imp 19421 89
all 19422
imp 19423 89
= 127 240
imp 19425 89
all 19426
imp 19427 89
imp 19428 89
imp 238 19429
imp 19430 89
= 267 2489
imp 19432 89
all 19433
imp 19434 89
imp 19435 89
imp 2488 19436
imp 19437 89
imp 9744 19438
imp 3667 19439
all 19440
all 19441
= 127 19376
imp 19443 89
all 19444
imp 19445 89
imp 19446 89
imp 19375 19447
imp 19448 89
imp 19449 89
imp 19442 19450
imp 19451 89
imp 19452 89
imp 19431 19453
imp 19454 89
imp 19455 89
all 19456
imp 19457 89
spec 19422 5 2756
spec 19456 1 2756
= 232 9787
imp 19461 89
all 19462
imp 19463 89
+ 9792 51
= 142 19465
imp 19466 89
all 19467
imp 19468 89
imp 19469 89
imp 19464 19470
imp 19471 89
spec 9831 51 9832
mp 4654 19473 9834
mp 19472 19474 2756
mp 247 2756 19475
= 1154 9841
imp 19477 89
all 19478
imp 19479 89
+ 9846 1152
= 584 19481
imp 19482 89
all 19483
imp 19484 89
imp 19485 89
imp 19480 19486
imp 19487 89
spec 9895 14291 9899
mp 9859 19489 9908
= 2484 9865
imp 19491 89
all 19492
imp 19493 89
+ 9870 2482
= 591 19495
imp 19496 89
all 19497
imp 19498 89
imp 19499 89
imp 19494 19500
imp 19501 89
imp 9940 19502
imp 5890 19503
= 4272 9964
imp 19505 89
all 19506
imp 19507 89
+ 9969 4270
= 762 19509
imp 19510 89
all 19511
imp 19512 89
imp 19513 89
imp 19508 19514
imp 19515 89
imp 771 19516
imp 4416 19517
all 19518
spec 19519 5 2756
spec 19504 1 19520
mp 1081 19521 2756
mp 9606 19522 10159
mp 19488 19490 19523
intro 19524
mp 1081 19525 10202
mp 1166 2756 19526
intro 19527
s 15840
+ 19529 1
= 19530 10209
imp 19531 89
all 19532
imp 19533 89
+ 10214 15840
= 267 19535
imp 19536 89
all 19537
imp 19538 89
imp 19539 89
imp 19534 19540
imp 19541 89
= 2484 10246
imp 19543 89
all 19544
imp 19545 89
+ 10251 2482
= 267 19547
imp 19548 89
all 19549
imp 19550 89
imp 19551 89
imp 19546 19552
imp 19553 89
subst 19554 584 1 10465 2756
subst 19542 591 5 10241 19555
mp 1166 2756 19556
intro 19557
mp 9839 19528 19558
intro 19559
dne 19560
intro 19561
intro 19562
gen 19563
gen 19564
mp 7225 2756 19565
mp 19349 19566 2756
intro 19567
mp 19352 19476 19568
intro 19569
mp 19355 19460 19570
intro 19571
mp 19458 19459 19572
intro 19573
intro 19574
mp 19362 2756 10499
intro 19576
dne 19577
mp 9610 19575 19578
intro 19579
mp 19349 2756 2756
intro 19581
intro 19582
mp 19362 2756 19583
intro 19584
dne 19585
mp 19349 19580 19586
intro 19587
mp 19363 19588 2756
mp 19424 2756 19589
intro 19590
gen 19591
mp 19365 2756 19592
intro 19593
dne 19594
mp 19395 2756 19595
intro 19596
gen 19597
mp 19368 19369 19598
intro 19599
dne 19600
intro 19601
mp 850 2756 10529
intro 19603
dne 19604
mp 751 19602 19605
intro 19606
mp 848 2756 2756
intro 19608
intro 19609
mp 850 2756 19610
intro 19611
dne 19612
mp 848 19607 19613
intro 19614
mp 851 2756 2756
intro 19616
intro 19617
mp 853 2756 19618
intro 19619
dne 19620
mp 851 19615 19621
intro 19622
mp 853 2756 12672
intro 19624
dne 19625
mp 247 19623 19626
intro 19627
mp 854 19628 2756
mp 19361 2756 19629
intro 19630
gen 19631
mp 856 2756 19632
intro 19633
dne 19634
mp 19335 2756 19635
intro 19636
gen 19637
mp 859 2756 19638
intro 19639
dne 19640
intro 19641
gen 19642
gen 19643
gen 19644
mp 903 19311 19645
intro 19646
* 371 591
s 19648
= 7 19649
imp 19650 89
all 19651
imp 19652 89
* 1 19649
+ 19654 5
= 762 19655
imp 19656 89
all 19657
imp 19658 89
imp 19659 89
imp 19653 19660
imp 19661 89
imp 19662 89
all 19663
imp 804 89
all 19665
imp 19666 89
= 2293 259
imp 19668 89
all 19669
imp 19670 89
imp 19671 89
imp 257 19672
imp 19673 89
imp 19674 89
all 19675
imp 19676 89
all 19677
spec 408 584 2756
spec 19678 267 19679
spec 19667 5 19680
= 184 19649
imp 19682 89
all 19683
imp 19684 89
+ 19654 17
= 762 19686
imp 19687 89
all 19688
imp 19689 89
imp 19690 89
imp 19685 19691
imp 19692 89
* 633 762
s 19694
= 7 19695
imp 19696 89
all 19697
imp 19698 89
* 1 19695
+ 19700 5
= 795 19701
imp 19702 89
all 19703
imp 19704 89
imp 19705 89
imp 19699 19706
imp 19707 89
* 633 584
s 19709
= 184 19710
imp 19711 89
all 19712
imp 19713 89
* 1 19710
+ 19715 17
= 591 19716
imp 19717 89
all 19718
imp 19719 89
imp 19720 89
imp 19714 19721
imp 19722 89
= 7 19710
imp 19724 89
all 19725
imp 19726 89
+ 19715 5
= 591 19728
imp 19729 89
all 19730
imp 19731 89
imp 19732 89
imp 19727 19733
imp 19734 89
imp 19735 119
imp 19723 19736
* 635 591
s 19738
= 184 19739
imp 19740 89
all 19741
imp 19742 89
* 1 19739
+ 19744 17
= 762 19745
imp 19746 89
all 19747
imp 19748 89
imp 19749 89
imp 19743 19750
imp 19751 89
= 7 19739
imp 19753 89
all 19754
imp 19755 89
+ 19744 5
= 762 19757
imp 19758 89
all 19759
imp 19760 89
imp 19761 89
imp 19756 19762
imp 19763 89
imp 19764 119
imp 19752 19765
all 19766
* 371 762
s 19768
= 184 19769
imp 19770 89
all 19771
imp 19772 89
* 1 19769
+ 19774 17
= 795 19775
imp 19776 89
all 19777
imp 19778 89
imp 19779 89
imp 19773 19780
imp 19781 89
= 7 19769
imp 19783 89
all 19784
imp 19785 89
+ 19774 5
= 795 19787
imp 19788 89
all 19789
imp 19790 89
imp 19791 89
imp 19786 19792
imp 19793 89
imp 19794 119
imp 19782 19795
all 19796
all 19797
= 2293 534
imp 19799 89
all 19800
imp 19801 89
imp 19802 89
imp 532 19803
imp 19804 89
= 2293 689
imp 19806 89
all 19807
imp 19808 89
imp 19809 89
imp 688 19810
imp 19811 89
imp 19812 119
imp 19805 19813
all 19814
all 19815
all 19816
spec 702 267 2756
spec 19817 142 19818
spec 19798 17 19819
spec 19767 1 19820
spec 19737 5 19821
= 737 142
imp 19823 89
all 19824
imp 19825 89
= 634 267
imp 19827 89
all 19828
imp 19829 89
imp 19708 19735
imp 19830 19831
imp 755 10027
all 19833
spec 19834 17 2756
spec 19832 1 19835
mp 19826 19836 2756
mp 19662 19837 2756
mp 11463 19822 19838
mp 11668 19839 2756
subst 19708 1 5 19840 2756
mp 19693 2756 19841
intro 19842
gen 19843
mp 19664 19681 19844
intro 19845
dne 19846
intro 19847
intro 19848
intro 19849
gen 19850
gen 19851
gen 19852
gen 19853
gen 19854
gen 19855
gen 19856
mp 829 19647 19857
intro 19858
imp 436 356
imp 317 19860
all 19861
+ 267 17
+ 19863 1
= 19864 5
imp 19865 89
all 19866
imp 19867 89
imp 19868 89
imp 19862 19869
imp 19870 89
imp 19871 89
imp 317 19872
imp 19873 89
imp 19874 89
all 19875
+ 584 127
+ 19877 1
= 19878 5
imp 19879 89
all 19880
imp 19881 89
imp 19882 89
imp 359 19883
imp 19884 89
imp 19885 89
imp 317 19886
imp 19887 89
imp 19888 89
all 19889
imp 19890 89
spec 369 128 2756
spec 19891 5 19892
imp 804 266
imp 935 19894
all 19895
all 19896
imp 19897 89
imp 970 19898
imp 19899 89
imp 19900 89
all 19901
imp 19902 89
imp 19903 89
all 19904
imp 19905 89
imp 771 722
imp 755 19907
all 19908
all 19909
imp 19910 89
all 19911
= 8 267
imp 19913 89
all 19914
imp 19915 89
imp 19916 356
imp 317 19917
all 19918
imp 804 722
imp 935 19920
all 19921
all 19922
imp 19923 89
all 19924
imp 19925 89
imp 9011 19926
imp 19919 19927
imp 317 19928
= 8953 5
imp 19930 89
all 19931
imp 19932 89
imp 10026 722
imp 583 19934
all 19935
all 19936
imp 19937 89
all 19938
imp 19939 89
imp 19933 19940
imp 359 19941
imp 317 19942
all 19943
= 3045 593
imp 19945 89
all 19946
imp 19947 89
imp 19948 89
imp 590 19949
imp 19950 89
imp 19951 722
imp 583 19952
all 19953
all 19954
imp 19955 89
all 19956
imp 19957 89
imp 11547 19958
imp 359 19959
imp 317 19960
all 19961
all 19962
spec 735 142 2756
spec 19963 127 19964
spec 19944 17 19965
spec 19929 1 19966
mp 317 19967 2756
mp 19862 19968 2756
= 8459 19863
imp 19970 89
all 19971
imp 19972 89
= 8849 19877
imp 19974 89
all 19975
imp 19976 89
imp 19882 9011
imp 19977 19978
= 8953 17
imp 19980 89
all 19981
imp 19982 89
imp 123 19933
imp 19983 19984
all 19985
spec 140 142 2756
spec 19986 8799 19987
spec 19979 1 19988
= 8799 8799
spec 19971 5 2756
refl 8799
law 19992
mp 19990 19991 19993
intro 19994
mp 19973 19989 19995
mp 19868 19996 2756
mp 8463 19969 19997
imp 10026 266
imp 1081 19999
all 20000
all 20001
imp 20002 89
imp 3577 20003
imp 20004 89
imp 20005 89
all 20006
imp 20007 89
imp 20008 89
all 20009
imp 20010 89
* 635 127
s 20012
= 634 20013
imp 20014 89
all 20015
imp 20016 89
* 1 20013
+ 20018 142
= 5 20019
imp 20020 89
all 20021
imp 20022 89
imp 20023 89
imp 20017 20024
imp 20025 89
= 142 9599
imp 20027 89
all 20028
imp 20029 89
imp 20030 89
imp 9597 20031
imp 20032 89
= 127 9599
imp 20034 89
all 20035
imp 20036 89
imp 20037 89
imp 9597 20038
imp 20039 89
imp 20033 20040
imp 935 20041
all 20042
all 20043
imp 20044 89
imp 20026 20045
imp 20046 89
imp 20047 89
all 20048
imp 19916 488
imp 317 20050
all 20051
imp 17086 569
imp 317 20053
all 20054
* 861 142
s 20056
= 184 20057
imp 20058 89
all 20059
imp 20060 89
* 1 20057
+ 20062 17
= 5 20063
imp 20064 89
all 20065
imp 20066 89
imp 20067 89
imp 20061 20068
imp 20069 89
= 267 593
imp 20071 89
all 20072
imp 20073 89
imp 20074 89
imp 590 20075
imp 20076 89
imp 20077 607
imp 1081 20078
all 20079
all 20080
imp 20081 89
imp 20070 20082
imp 20083 89
imp 20084 89
all 20085
imp 20086 89
imp 352 20087
imp 20055 20088
imp 565 20089
imp 352 440
imp 317 20091
all 20092
= 5 11661
imp 20094 89
all 20095
imp 20096 89
imp 20097 89
imp 11660 20098
imp 20099 89
= 584 764
imp 20101 89
all 20102
imp 20103 89
imp 20104 89
imp 761 20105
imp 20106 89
= 127 764
imp 20108 89
all 20109
imp 20110 89
imp 20111 89
imp 761 20112
imp 20113 89
imp 20107 20114
imp 583 20115
all 20116
all 20117
imp 20118 89
imp 20100 20119
imp 20120 89
imp 20121 89
all 20122
imp 20123 89
imp 436 20124
imp 20093 20125
imp 432 20126
all 20127
spec 623 1 2756
spec 622 5 20129
spec 20128 127 20130
spec 20090 17 20131
mp 313 20132 2756
mp 20052 20133 2756
= 19878 17
imp 20135 89
all 20136
imp 20137 89
= 128 19877
imp 20139 89
all 20140
imp 20141 89
+ 591 142
= 143 20143
imp 20144 89
all 20145
imp 20146 89
+ 20143 1
= 20148 5
imp 20149 89
all 20150
imp 20151 89
imp 20152 707
imp 20147 20153
spec 18975 19863 18976
spec 20154 5 20155
+ 17 267
= 20157 19863
spec 20140 267 2756
spec 8861 267 8862
mp 20158 20159 20160
intro 20161
mp 20142 20156 20162
mp 20138 20163 2756
mp 132 20134 20164
= 3210 3638
imp 20166 89
all 20167
imp 20168 89
+ 3643 584
= 17 20170
imp 20171 89
all 20172
imp 20173 89
imp 20174 89
imp 20169 20175
imp 20176 89
imp 10049 266
imp 2905 20178
all 20179
all 20180
imp 20181 89
imp 20177 20182
imp 20183 89
imp 20184 89
all 20185
imp 20186 89
imp 20187 89
all 20188
imp 20189 89
spec 20188 1 2756
imp 804 20040
imp 935 20192
all 20193
all 20194
imp 20195 89
imp 20026 20196
imp 20197 89
spec 20006 17 2756
mp 20026 2756 2756
= 267 9933
imp 20201 89
all 20202
imp 20203 89
imp 20204 89
imp 9931 20205
imp 20206 89
= 142 9933
imp 20208 89
all 20209
imp 20210 89
imp 20211 89
imp 9931 20212
imp 20213 89
imp 20207 20214
imp 11542 20215
= 267 764
imp 20217 89
all 20218
imp 20219 89
imp 20220 89
imp 761 20221
imp 20222 89
imp 20107 20223
imp 2905 20224
all 20225
spec 20226 5 2756
spec 20216 1 20227
mp 935 20228 2756
* 371 795
s 20230
= 7 20231
imp 20232 89
all 20233
imp 20234 89
* 1 20231
+ 20236 5
= 2293 20237
imp 20238 89
all 20239
imp 20240 89
imp 20241 89
imp 20235 20242
imp 20243 89
imp 20244 20207
imp 11542 20245
imp 10049 20107
imp 2905 20247
all 20248
spec 20249 5 2756
spec 20246 1 20250
mp 935 20251 2756
mp 804 20252 2756
mp 20033 20229 20253
intro 20254
intro 20255
gen 20256
gen 20257
mp 20195 20200 20258
intro 20259
mp 20198 20199 20260
intro 20261
mp 20008 20191 20262
intro 20263
intro 20264
mp 20044 2756 2756
intro 20266
intro 20267
mp 20046 2756 20268
intro 20269
dne 20270
mp 20044 20265 20271
intro 20272
intro 20200
intro 20274
mp 20046 2756 20275
intro 20276
dne 20277
mp 20026 20273 20278
intro 20279
mp 20047 20280 2756
mp 20190 2756 20281
intro 20282
gen 20283
mp 20049 20165 20284
intro 20285
dne 20286
mp 20011 2756 20287
intro 20288
gen 20289
mp 19912 19998 20290
intro 20291
dne 20292
intro 20293
mp 19868 2756 2756
intro 20295
intro 20296
mp 19870 2756 20297
intro 20298
dne 20299
mp 19868 20294 20300
intro 20301
mp 19862 2756 2756
intro 20303
intro 20304
mp 19870 2756 20305
intro 20306
dne 20307
mp 19862 20302 20308
intro 20309
mp 19871 2756 2756
intro 20311
intro 20312
mp 19873 2756 20313
intro 20314
dne 20315
mp 19871 20310 20316
intro 20317
mp 317 2756 2756
intro 20319
intro 20320
mp 19873 2756 20321
intro 20322
dne 20323
mp 317 20318 20324
intro 20325
mp 19874 20326 2756
mp 19906 2756 20327
intro 20328
gen 20329
mp 19876 19893 20330
intro 20331
dne 20332
gen 20333
gen 20334
gen 20335
gen 20336
mp 788 19859 20337
intro 20338
imp 771 20040
imp 1222 20340
all 20341
all 20342
imp 20343 89
all 20344
imp 20345 89
imp 352 20346
all 20347
spec 20347 5 2756
spec 107 5 2756
mp 7882 20349 20350
intro 20351
= 184 633
imp 20353 89
all 20354
imp 20355 89
imp 20356 20340
all 20357
all 20358
imp 20359 89
all 20360
imp 20361 89
imp 495 20362
imp 20347 20363
all 20364
imp 251 723
all 20366
all 20367
imp 20368 89
all 20369
imp 20370 89
imp 10912 20371
ind 20347
imp 9606 10747
imp 251 20374
all 20375
all 20376
spec 20369 0 2756
mp 20377 20378 10938
intro 20379
intro 20380
mp 20372 20373 20381
mp 352 2756 2756
= 184 635
imp 20384 89
all 20385
imp 20386 89
imp 804 607
imp 20387 20388
all 20389
all 20390
imp 20391 89
all 20392
imp 20393 89
imp 9940 89
all 20395
imp 771 89
all 20397
imp 20398 89
= 795 259
imp 20400 89
all 20401
imp 20402 89
imp 20403 89
imp 257 20404
imp 20405 89
imp 20406 89
all 20407
imp 20408 89
all 20409
spec 408 267 2756
spec 20410 142 20411
spec 20399 5 20412
imp 10026 20114
imp 865 20414
all 20415
all 20416
imp 20417 89
all 20418
imp 20419 89
* 633 267
s 20421
= 184 20422
imp 20423 89
all 20424
imp 20425 89
* 1 20422
+ 20427 17
= 5 20428
imp 20429 89
all 20430
imp 20431 89
imp 20432 89
imp 20426 20433
imp 20434 89
imp 20223 20114
imp 755 20436
all 20437
all 20438
imp 20439 89
imp 20435 20440
imp 20441 89
imp 20442 89
all 20443
imp 19916 1270
imp 317 20445
all 20446
* 635 584
s 20448
= 184 20449
imp 20450 89
all 20451
imp 20452 89
* 1 20449
+ 20454 17
= 5 20455
imp 20456 89
all 20457
imp 20458 89
imp 20459 89
imp 20453 20460
imp 20461 89
= 584 797
imp 20463 89
all 20464
imp 20465 89
imp 20466 89
imp 794 20467
imp 20468 89
= 127 797
imp 20470 89
all 20471
imp 20472 89
imp 20473 89
imp 794 20474
imp 20475 89
imp 20469 20476
imp 935 20477
all 20478
all 20479
imp 20480 89
imp 20462 20481
imp 20482 89
imp 20483 89
all 20484
imp 20485 89
imp 19916 20486
imp 20447 20487
imp 3889 20488
imp 352 2085
imp 317 20490
all 20491
= 5 19686
imp 20493 89
all 20494
imp 20495 89
imp 20496 89
imp 19685 20497
imp 20498 89
= 591 10019
imp 20500 89
all 20501
imp 20502 89
imp 20503 89
imp 10017 20504
imp 20505 89
= 127 10019
imp 20507 89
all 20508
imp 20509 89
imp 20510 89
imp 10017 20511
imp 20512 89
imp 20506 20513
imp 583 20514
all 20515
all 20516
imp 20517 89
imp 20499 20518
imp 20519 89
imp 20520 89
all 20521
imp 20522 89
imp 17086 20523
imp 20492 20524
imp 4404 20525
all 20526
= 762 593
imp 20528 89
all 20529
imp 20530 89
imp 20531 89
imp 590 20532
imp 20533 89
imp 20534 607
imp 583 20535
all 20536
all 20537
imp 20538 89
imp 579 20539
imp 20540 89
imp 20541 89
all 20542
imp 20543 89
imp 352 20544
imp 572 20545
imp 565 20546
all 20547
all 20548
spec 623 5 2756
spec 20549 127 20550
spec 20527 17 20551
spec 20489 1 20552
mp 432 20553 2756
= 8 591
imp 20555 89
all 20556
imp 20557 89
imp 20558 1270
imp 317 20559
spec 20560 1 2756
mp 317 20561 2756
= 143 584
imp 20563 89
all 20564
imp 20565 89
imp 8463 123
imp 12774 20567
spec 139 127 7885
spec 20568 267 20569
mp 436 20570 2756
mp 20566 20571 2756
mp 17086 20562 20572
intro 20573
intro 20574
gen 20575
mp 443 20554 20576
= 8953 142
imp 20578 89
all 20579
imp 20580 89
imp 11547 123
imp 10188 20582
spec 139 584 7885
spec 20583 127 20584
* 633 591
s 20586
= 7 20587
imp 20588 89
all 20589
imp 20590 89
* 1 20587
+ 20592 5
= 762 20593
imp 20594 89
all 20595
imp 20596 89
imp 20597 89
imp 20591 20598
imp 20599 89
= 8 762
imp 20601 89
all 20602
imp 20603 89
imp 20600 20604
= 8 795
imp 20606 89
all 20607
imp 20608 89
imp 804 20609
all 20610
imp 19674 6005
all 20612
all 20613
spec 628 584 2756
spec 20614 267 20615
spec 20611 17 20616
spec 20605 1 20617
mp 9940 20618 2756
mp 20558 20585 20619
mp 20581 20620 2756
mp 436 20577 20621
imp 10049 20476
imp 987 20623
all 20624
all 20625
imp 20626 89
all 20627
imp 20628 89
spec 20627 1 2756
= 5 267
imp 20631 89
= 737 591
imp 20633 89
all 20634
imp 20635 89
= 584 19787
imp 20637 89
all 20638
imp 20639 89
imp 20640 89
imp 19786 20641
imp 20642 89
= 142 19787
imp 20644 89
all 20645
imp 20646 89
imp 20647 89
imp 19786 20648
imp 20649 89
imp 20643 20650
imp 20636 20651
= 267 10019
imp 20653 89
all 20654
imp 20655 89
imp 20656 89
imp 10017 20657
imp 20658 89
imp 20506 20659
imp 1081 20660
all 20661
spec 20662 5 2756
spec 20652 1 20663
mp 755 20664 2756
* 371 2293
s 20666
= 7 20667
imp 20668 89
all 20669
imp 20670 89
* 1 20667
+ 20672 5
= 3045 20673
imp 20674 89
all 20675
imp 20676 89
imp 20677 89
imp 20671 20678
imp 20679 89
imp 20680 20643
imp 20636 20681
imp 10073 20506
imp 1081 20683
all 20684
spec 20685 5 2756
spec 20682 1 20686
mp 755 20687 2756
mp 10026 20688 2756
mp 20223 20665 20689
intro 20690
spec 10190 267 10191
mp 865 15139 2756
mp 15066 20692 20693
mp 20632 20694 2756
mp 755 20691 20695
mp 20114 2756 20696
intro 20697
* 6 762
s 20699
= 184 20700
imp 20701 89
all 20702
imp 20703 89
* 1 20700
+ 20705 17
= 142 20706
imp 20707 89
all 20708
imp 20709 89
imp 20710 89
imp 20704 20711
imp 20712 89
subst 1434 5 267 2756 7081
* 861 795
s 20715
= 7 20716
imp 20717 89
all 20718
imp 20719 89
* 1 20716
+ 20721 5
= 2293 20722
imp 20723 89
all 20724
imp 20725 89
imp 20726 89
imp 20720 20727
imp 20728 89
* 983 762
s 20730
= 7 20731
imp 20732 89
all 20733
imp 20734 89
* 1 20731
+ 20736 5
= 142 20737
imp 20738 89
all 20739
imp 20740 89
imp 20741 89
imp 20735 20742
imp 20743 89
= 634 20716
imp 20745 89
all 20746
imp 20747 89
+ 20721 142
= 2293 20749
imp 20750 89
all 20751
imp 20752 89
imp 20753 89
imp 20748 20754
imp 20755 89
* 983 2293
s 20757
= 2946 20758
imp 20759 89
all 20760
imp 20761 89
* 1 20758
+ 20763 267
= 3045 20764
imp 20765 89
all 20766
imp 20767 89
imp 20768 89
imp 20762 20769
imp 20770 89
= 7 20758
imp 20772 89
all 20773
imp 20774 89
+ 20763 5
= 3045 20776
imp 20777 89
all 20778
imp 20779 89
imp 20780 89
imp 20775 20781
imp 20782 89
imp 20783 11127
imp 20771 20784
* 936 3045
s 20786
= 184 20787
imp 20788 89
all 20789
imp 20790 89
* 1 20787
+ 20792 17
= 3140 20793
imp 20794 89
all 20795
imp 20796 89
imp 20797 89
imp 20791 20798
imp 20799 89
= 7 20787
imp 20801 89
all 20802
imp 20803 89
+ 20792 5
= 3140 20805
imp 20806 89
all 20807
imp 20808 89
imp 20809 89
imp 20804 20810
imp 20811 89
imp 20812 119
imp 20800 20813
all 20814
* 371 3140
s 20816
= 184 20817
imp 20818 89
all 20819
imp 20820 89
* 1 20817
+ 20822 17
= 4136 20823
imp 20824 89
all 20825
imp 20826 89
imp 20827 89
imp 20821 20828
imp 20829 89
= 7 20817
imp 20831 89
all 20832
imp 20833 89
+ 20822 5
= 4136 20835
imp 20836 89
all 20837
imp 20838 89
imp 20839 89
imp 20834 20840
imp 20841 89
imp 20842 119
imp 20830 20843
all 20844
all 20845
= 4205 534
imp 20847 89
all 20848
imp 20849 89
imp 20850 89
imp 532 20851
imp 20852 89
= 4205 689
imp 20854 89
all 20855
imp 20856 89
imp 20857 89
imp 688 20858
imp 20859 89
imp 20860 119
imp 20853 20861
all 20862
all 20863
all 20864
spec 702 795 2756
spec 20865 762 20866
spec 20846 267 20867
spec 20815 127 20868
spec 20785 1 20869
mp 20756 20870 2756
mp 20729 20871 2756
subst 20744 127 1 20872 2756
intro 20873
* 6 2293
s 20875
= 184 20876
imp 20877 89
all 20878
imp 20879 89
* 1 20876
+ 20881 17
= 3045 20882
imp 20883 89
all 20884
imp 20885 89
imp 20886 89
imp 20880 20887
imp 20888 89
refl 267
law 20890
subst 16682 267 5 20714 20891
subst 20889 5 267 20892 2756
mp 20729 20874 20893
subst 20713 267 5 20714 20894
mp 20114 2756 20895
intro 20896
mp 20632 20698 20897
intro 20898
dne 20899
intro 20900
intro 20901
gen 20902
gen 20903
mp 20417 20630 20904
intro 20905
intro 20906
mp 20439 2756 2756
intro 20908
intro 20909
mp 20441 2756 20910
intro 20911
dne 20912
mp 20439 20907 20913
intro 20914
mp 20435 2756 2756
intro 20916
intro 20917
mp 20441 2756 20918
intro 20919
dne 20920
mp 20435 20915 20921
intro 20922
mp 20442 20923 2756
mp 20629 2756 20924
intro 20925
gen 20926
mp 20444 20622 20927
intro 20928
dne 20929
mp 20420 2756 20930
intro 20931
gen 20932
mp 20396 20413 20933
intro 20934
dne 20935
mp 20394 2756 20936
intro 20937
gen 20938
mp 20345 20383 20939
intro 20940
dne 20941
intro 20942
= 25 183
imp 20944 89
all 20945
imp 20946 89
imp 201 123
imp 20947 20948
spec 139 208 7885
spec 20949 17 20950
mp 117 20951 9019
mp 495 20952 2756
mp 352 20943 20953
intro 20954
intro 20955
gen 20956
mp 20365 20382 20957
mp 20348 20352 20958
intro 20959
intro 20960
intro 20961
gen 20962
gen 20963
gen 20964
gen 20965
mp 736 20339 20966
intro 20967
+ 542 5
= 20969 267
imp 20970 89
all 20971
imp 20972 89
imp 20973 89
imp 688 20974
imp 20975 89
+ 542 17
= 20977 267
imp 20978 89
all 20979
imp 20980 89
imp 20981 89
imp 532 20982
imp 20983 89
= 737 20422
imp 20985 89
all 20986
imp 20987 89
* 20422 1
+ 20989 127
= 20990 584
imp 20991 89
all 20992
imp 20993 89
imp 20994 89
imp 20988 20995
imp 20996 89
= 7 20422
imp 20998 89
all 20999
imp 21000 89
+ 20989 5
= 21002 584
imp 21003 89
all 21004
imp 21005 89
imp 21006 89
imp 21001 21007
imp 21008 89
imp 21009 1684
imp 20997 21010
* 20449 1
+ 21012 17
= 21013 591
imp 21014 89
all 21015
imp 21016 89
imp 21017 89
imp 20453 21018
imp 21019 89
= 7 20449
imp 21021 89
all 21022
imp 21023 89
+ 21012 5
= 21025 591
imp 21026 89
all 21027
imp 21028 89
imp 21029 89
imp 21024 21030
imp 21031 89
imp 21032 119
imp 21020 21033
all 21034
= 659 762
imp 21036 89
all 21037
imp 21038 89
imp 21039 89
imp 658 21040
imp 21041 89
= 377 762
imp 21043 89
all 21044
imp 21045 89
imp 21046 89
imp 375 21047
imp 21048 89
imp 21049 119
imp 21042 21050
all 21051
all 21052
spec 678 142 2756
spec 21053 252 21054
spec 21035 5 21055
spec 21011 1 21056
+ 20427 5
= 584 21058
imp 21059 89
all 21060
imp 21061 89
imp 21062 89
imp 21001 21063
imp 21064 89
imp 21065 21009
* 586 1
+ 21067 5
= 21068 591
imp 21069 89
all 21070
imp 21071 89
imp 21072 89
imp 590 21073
imp 21074 89
imp 600 21075
all 21076
= 762 259
imp 21078 89
all 21079
imp 21080 89
imp 21081 89
imp 257 21082
imp 21083 89
= 391 762
imp 21085 89
all 21086
imp 21087 89
imp 21088 89
imp 257 21089
imp 21090 89
imp 21084 21091
all 21092
all 21093
spec 683 142 2756
spec 21094 127 21095
spec 21077 17 21096
spec 21066 5 21097
mp 541 21098 2756
mp 20984 21057 21099
spec 21066 1 21097
mp 696 21101 2756
mp 20976 21100 21102
intro 21103
intro 21104
gen 21105
gen 21106
gen 21107
gen 21108
gen 21109
mp 703 20968 21110
intro 21111
mp 257 2756 2756
intro 21113
intro 21114
mp 265 2756 21115
intro 21116
dne 21117
mp 257 2756 21118
mp 263 2756 2756
intro 21120
intro 21121
mp 265 2756 21122
intro 21123
dne 21124
spec 20979 1 2756
* 500 5
+ 21127 17
= 21128 1
subst 15287 142 259 2756 17213
= 21128 42
= 542 533
spec 66 253 2756
spec 21132 1 21133
refl 391
law 21135
subst 21131 390 258 21134 21136
subst 21129 259 142 21130 21137
mp 392 21126 21138
intro 21139
mp 20981 2756 21140
intro 21141
gen 21142
mp 262 21125 21143
intro 21144
dne 21145
mp 395 21119 21146
intro 21147
intro 21148
gen 21149
gen 21150
gen 21151
gen 21152
mp 684 21112 21153
intro 21154
imp 645 89
all 21156
+ 640 17
= 641 21158
= 9099 8860
= 142 127
imp 21160 21161
spec 17206 17 17207
spec 21162 640 21163
+ 11296 142
= 21165 1
= 584 1
* 635 1
+ 21168 127
+ 11296 127
= 21169 21170
= 737 635
imp 21172 89
all 21173
imp 21174 89
= 634 861
imp 21176 89
all 21177
imp 21178 89
+ 956 127
= 21180 584
+ 21168 142
= 21182 584
imp 21183 219
imp 21181 21184
imp 21179 21185
= 2946 983
imp 21187 89
all 21188
imp 21189 89
+ 1125 142
= 21191 591
* 861 1
+ 21193 267
= 21194 591
imp 21195 219
imp 21192 21196
imp 21190 21197
all 21198
= 3210 936
imp 21200 89
all 21201
imp 21202 89
+ 3637 267
= 21204 762
* 983 1
+ 21206 17
= 21207 762
imp 21208 219
imp 21205 21209
imp 21203 21210
all 21211
all 21212
= 634 2717
imp 21214 89
all 21215
imp 21216 89
+ 4421 127
= 21218 795
* 936 1
+ 21220 17
= 21221 795
imp 21222 219
imp 21219 21223
imp 21217 21224
all 21225
all 21226
all 21227
all 17137
spec 653 267 2756
spec 21229 142 21230
spec 21228 17 21231
spec 21213 127 21232
spec 21199 1 21233
spec 21186 5 21234
mp 21175 21235 2756
mp 645 21236 2756
mp 642 21237 2756
mp 123 18890 21238
= 2946 861
imp 21240 89
all 21241
imp 21242 89
= 21165 584
= 21169 584
imp 21245 352
imp 21244 21246
imp 21243 21247
= 3210 983
imp 21249 89
all 21250
imp 21251 89
+ 1125 267
= 21253 591
+ 21193 142
= 21255 591
imp 21256 219
imp 21254 21257
imp 21252 21258
all 21259
= 4420 936
imp 21261 89
all 21262
imp 21263 89
+ 3637 584
= 21265 762
imp 21266 21209
imp 21264 21267
all 21268
all 21269
spec 21228 127 21231
spec 21270 17 21271
spec 21260 5 21272
spec 21248 1 21273
mp 639 21274 2756
mp 642 21275 2756
mp 645 21276 2756
mp 219 21239 21277
subst 1434 5 1 21278 7081
subst 2277 1 5 21279 3313
refl 21158
law 21281
subst 21171 5 1 21280 21282
= 1 21180
refl 644
law 21285
subst 21284 644 267 2756 21286
subst 21167 644 21158 21283 21287
subst 21166 267 21158 21288 2756
mp 21159 21164 21289
mp 11126 2756 21290
intro 21291
gen 21292
mp 21157 2756 21293
intro 21294
dne 21295
mp 37 2756 21296
intro 21297
gen 21298
mp 662 2756 21299
intro 21300
dne 21301
intro 21302
mp 670 2756 2756
intro 21304
intro 21305
mp 672 2756 21306
intro 21307
dne 21308
mp 670 21303 21309
intro 21310
mp 375 2756 2756
intro 21312
intro 21313
mp 672 2756 21314
intro 21315
dne 21316
mp 375 21311 21317
intro 21318
mp 673 21319 2756
intro 21320
mp 663 2756 2756
intro 21322
intro 21323
mp 665 2756 21324
intro 21325
dne 21326
mp 663 21321 21327
intro 21328
intro 19156
intro 21330
mp 665 2756 21331
intro 21332
dne 21333
mp 658 21329 21334
intro 21335
mp 666 21336 2756
intro 21337
intro 21338
gen 21339
gen 21340
gen 21341
gen 21342
mp 679 21155 21343
intro 21344
s 21165
+ 21346 1
= 21347 21165
imp 21348 89
all 21349
imp 21350 89
spec 196 641 2756
+ 21180 1
= 21353 21165
imp 21354 89
all 21355
imp 21356 89
= 21347 21180
imp 21358 89
all 21359
imp 21360 89
+ 11722 267
s 21362
+ 21363 1
* 861 17
+ 21365 142
= 21364 21366
imp 21367 89
all 21368
imp 21369 89
+ 21366 1
= 21371 5
imp 21372 89
all 21373
imp 21374 89
= 21364 5
imp 21376 89
all 21377
imp 21378 89
imp 21375 21379
imp 21370 21380
* 983 142
+ 21382 584
s 21383
+ 21384 1
= 21385 17
imp 21386 89
all 21387
imp 21388 89
= 21385 5
imp 21390 89
all 21391
imp 21392 89
imp 123 21393
imp 21389 21394
all 21395
s 641
spec 140 21397 2756
spec 21396 644 21398
spec 21381 641 21399
+ 11296 635
+ 21401 1
= 21402 21180
imp 21403 89
all 21404
imp 21405 89
= 21347 21401
imp 21407 89
all 21408
imp 21409 89
+ 11722 861
= 21364 21411
imp 21412 89
all 21413
imp 21414 89
+ 21411 1
= 21416 5
imp 21417 89
all 21418
imp 21419 89
imp 21420 21379
imp 21415 21421
+ 640 633
spec 21396 21423 21398
spec 21422 644 21424
+ 11296 633
+ 21426 1
= 21427 21401
imp 21428 89
all 21429
imp 21430 89
= 21347 21426
imp 21432 89
all 21433
imp 21434 89
+ 11722 635
= 21364 21436
imp 21437 89
all 21438
imp 21439 89
+ 21436 1
= 21441 5
imp 21442 89
all 21443
imp 21444 89
imp 21445 21379
imp 21440 21446
+ 640 371
spec 21396 21448 21398
spec 21447 21423 21449
= 21397 21448
= 21346 1
imp 21452 21379
spec 125 21397 2756
spec 21453 21448 21454
= 1 21426
addS 640 127
law 21457
refl 21448
law 21459
subst 21456 21448 21397 21458 21460
mp 21451 21455 21461
mp 21435 21450 21462
+ 11296 1
= 21464 11296
imp 21465 89
all 21466
imp 21467 89
+ 11722 1
= 21469 11722
imp 21470 89
all 21471
imp 21472 89
+ 11722 5
= 21441 21474
imp 21475 89
all 21476
imp 21477 89
imp 5928 21478
imp 21473 21479
+ 21382 1
= 21481 21382
imp 21482 89
all 21483
imp 21484 89
+ 21382 17
+ 21486 1
+ 21382 5
= 21487 21488
imp 21489 89
all 21490
imp 21491 89
imp 123 21492
imp 21485 21493
all 21494
+ 10405 1
= 21496 127
imp 21497 89
all 21498
imp 21499 89
+ 10405 17
+ 21501 1
= 21502 150
imp 21503 89
all 21504
imp 21505 89
imp 123 21506
imp 21500 21507
all 21508
all 21509
spec 159 640 2756
spec 21510 640 21511
spec 21495 371 21512
spec 21480 633 21513
spec 107 640 2756
mp 21468 21514 21515
mp 639 21516 2756
mp 21431 21463 21517
mp 21410 21425 21518
+ 956 1
= 21520 21180
imp 21521 89
all 21522
imp 21523 89
= 21402 956
imp 21525 89
all 21526
imp 21527 89
= 21416 21365
imp 21529 89
all 21530
imp 21531 89
+ 21365 1
= 21533 5
imp 21534 89
all 21535
imp 21536 89
imp 21537 21420
imp 21532 21538
+ 21382 983
+ 21540 1
= 21541 17
imp 21542 89
all 21543
imp 21544 89
= 21541 5
imp 21546 89
all 21547
imp 21548 89
imp 123 21549
imp 21545 21550
all 21551
spec 140 21423 2756
spec 21552 643 21553
spec 21539 644 21554
* 635 183
+ 21556 1
= 21557 956
imp 21558 89
all 21559
imp 21560 89
= 21402 21556
imp 21562 89
all 21563
imp 21564 89
* 861 371
= 21416 21566
imp 21567 89
all 21568
imp 21569 89
+ 21566 1
= 21571 5
imp 21572 89
all 21573
imp 21574 89
imp 21575 21420
imp 21570 21576
* 633 6
spec 21552 21578 21553
spec 21577 643 21579
= 21423 21578
= 21401 1
imp 21582 21420
spec 125 21423 2756
spec 21583 21578 21584
= 1 21556
mulS 633 5
law 21587
refl 21578
law 21589
subst 21586 21578 21423 21588 21590
mp 21581 21585 21591
mp 21565 21580 21592
= 21571 1125
imp 21594 89
all 21595
imp 21596 89
imp 9039 21597
imp 11721 21598
= 4420 983
imp 21600 89
all 21601
imp 21602 89
* 983 17
+ 21604 1
= 21605 3637
imp 21606 89
all 21607
imp 21608 89
imp 123 21609
imp 21603 21610
all 21611
= 5319 127
imp 21613 89
all 21614
imp 21615 89
* 936 17
+ 21617 1
= 21618 163
imp 21619 89
all 21620
imp 21621 89
imp 123 21622
imp 21616 21623
all 21624
all 21625
spec 172 633 2756
spec 21626 633 21627
spec 21612 6 21628
spec 21599 1 21629
mp 11717 21630 11760
mp 201 21631 2756
mp 21561 21593 21632
mp 21528 21555 21633
= 644 644
spec 21522 17 2756
mp 21635 21636 21286
intro 21637
mp 21524 21634 21638
mp 21406 21519 21639
mp 21361 21400 21640
= 644 641
= 21180 1
imp 21643 21375
spec 125 644 2756
spec 21644 641 21645
= 1 21165
refl 641
law 21648
subst 21647 641 267 2756 21649
subst 21643 267 641 21650 2756
mp 21642 21646 21651
mp 21357 21641 21652
mp 21351 21352 21653
intro 21654
imp 219 89
spec 631 1 2756
spec 630 5 21657
mp 21656 21658 2756
mp 201 21655 21659
intro 21660
dne 21661
intro 21662
intro 21663
intro 21664
gen 21665
gen 21666
gen 21667
gen 21668
gen 21669
gen 21670
mp 654 21345 21671
intro 21672
imp 2277 89
spec 225 1 2756
spec 224 5 21675
mp 219 21676 18718
subst 2277 1 5 2756 3313
mp 119 8246 21678
mp 123 2756 21679
intro 21680
mp 21674 21677 21681
intro 21682
gen 21683
gen 21684
mp 632 21673 21685
intro 21686
+ 5 258
= 21688 142
spec 12772 258 2756
* 5 500
+ 17 21691
= 21692 1
spec 3545 258 3546
subst 21693 259 142 21130 21694
mp 21689 21690 21695
intro 21696
mp 12774 2756 21697
intro 21698
gen 21699
mp 262 21125 21700
intro 21701
dne 21702
intro 21703
gen 21704
gen 21705
gen 21706
gen 21707
mp 629 21687 21708
intro 21709
s 17161
* 21711 1
* 20422 17
s 21713
= 21712 21714
imp 21715 89
all 21716
imp 21717 89
imp 1215 21718
all 21719
imp 21720 89
all 21721
imp 219 440
imp 317 21723
all 21724
* 6 584
s 21726
* 21727 1
* 9927 17
s 21729
= 21728 21730
imp 21731 89
all 21732
imp 21733 89
imp 495 21734
all 21735
imp 21736 89
all 21737
imp 21738 89
imp 21725 21739
imp 432 21740
spec 514 17 2756
spec 21741 5 21742
mp 565 21743 2756
mp 572 21744 2756
+ 20427 127
= 5 21746
imp 21747 89
all 21748
imp 21749 89
imp 21750 89
imp 20988 21751
imp 21752 89
imp 771 20114
imp 755 21754
all 21755
all 21756
imp 21757 89
imp 21753 21758
imp 21759 89
imp 21760 89
all 21761
imp 21762 89
s 21127
* 499 267
+ 21765 17
* 21764 21766
+ 267 21767
= 21768 534
imp 21769 89
all 21770
imp 21771 89
imp 21772 89
imp 532 21773
imp 21774 89
* 20449 127
s 21776
* 20448 591
+ 21778 142
* 21777 21779
+ 591 21780
= 21781 593
imp 21782 89
all 21783
imp 21784 89
imp 21785 89
imp 590 21786
imp 21787 89
imp 600 21788
imp 583 21789
all 21790
all 21791
imp 21792 89
imp 21775 21793
imp 21794 89
s 390
* 252 142
+ 21797 5
* 21796 21798
+ 142 21799
spec 21761 21800 2756
= 25 499
imp 21802 89
all 21803
imp 21804 89
imp 136 10196
spec 190 5 2756
spec 21806 252 21807
= 143 499
imp 21809 89
all 21810
imp 21811 89
= 25 142
imp 21813 89
all 21814
imp 21815 89
imp 8463 136
imp 17078 21817
imp 123 707
imp 8434 21819
all 21820
spec 140 5 2756
spec 21821 127 21822
spec 21818 252 21823
mp 21816 21824 2756
+ 9801 1
= 21826 499
imp 21827 89
all 21828
imp 21829 89
= 143 9801
imp 21831 89
all 21832
imp 21833 89
* 51 267
= 8459 21835
imp 21836 89
all 21837
imp 21838 89
+ 21835 1
= 21840 5
imp 21841 89
all 21842
imp 21843 89
imp 21844 8463
imp 21839 21845
spec 9014 9786 9015
spec 21846 252 21847
= 127 9786
spec 18597 9786 18598
= 1 9801
spec 56 127 2756
refl 9786
law 21853
subst 21851 9786 127 21852 21854
mp 21849 21850 21855
mp 21834 21848 21856
= 21840 640
imp 21858 89
all 21859
imp 21860 89
imp 8463 21861
imp 17038 21862
= 304 635
imp 21864 89
all 21865
imp 21866 89
+ 3536 1
= 21868 956
imp 21869 89
all 21870
imp 21871 89
imp 123 21872
imp 21867 21873
all 21874
= 21868 163
imp 21876 89
all 21877
imp 21878 89
imp 123 21879
imp 565 21880
all 21881
all 21882
spec 172 51 2756
spec 21883 183 21884
spec 21875 127 21885
spec 21863 127 21886
spec 308 17 2756
mp 17034 21887 21888
mp 8928 21889 8972
mp 21830 21857 21890
mp 21812 21825 21891
mp 21805 21808 21892
mp 532 2756 21893
* 1 21798
+ 21895 142
* 21896 253
+ 21897 5
= 21800 21898
spec 21770 21896 2756
s 542
* 21901 21766
+ 267 21902
* 1 21766
+ 21904 267
* 21905 500
+ 21906 17
= 21903 21907
s 20989
* 20421 584
+ 21910 5
* 21909 21911
+ 584 21912
* 1 21911
+ 21914 584
* 21915 20422
+ 21916 5
= 21913 21917
all 21918
s 21012
* 20448 17
+ 21921 5
* 21920 21922
+ 17 21923
* 1 21922
+ 21925 17
* 21926 20449
+ 21927 5
= 21924 21928
all 21929
all 21930
spec 527 252 2756
spec 21931 142 21932
spec 21919 5 21933
spec 21908 1 21934
mp 21899 21900 21935
intro 21936
mp 21772 21894 21937
intro 21938
mp 21775 2756 21939
= 21067 21780
imp 21941 89
all 21942
imp 21943 89
* 19649 1
= 21945 5
imp 21946 89
all 21947
imp 21948 89
+ 762 5
= 21950 19686
imp 21951 89
all 21952
imp 21953 89
imp 21954 89
imp 19685 21955
imp 21956 89
imp 21949 21957
imp 19693 21958
+ 21910 127
* 21714 21960
= 184 19695
imp 21962 89
all 21963
imp 21964 89
+ 19700 17
= 795 21966
imp 21967 89
all 21968
imp 21969 89
imp 21970 89
imp 21965 21971
imp 21972 89
* 19695 1
= 21974 5
imp 21975 89
all 21976
imp 21977 89
+ 795 5
= 21979 21966
imp 21980 89
all 21981
imp 21982 89
imp 21983 89
imp 21965 21984
imp 21985 89
imp 21978 21986
imp 21973 21987
all 21988
= 184 20231
imp 21990 89
all 21991
imp 21992 89
+ 20236 17
= 2293 21994
imp 21995 89
all 21996
imp 21997 89
imp 21998 89
imp 21993 21999
imp 22000 89
* 20231 1
= 22002 5
imp 22003 89
all 22004
imp 22005 89
+ 2293 5
= 22007 21994
imp 22008 89
all 22009
imp 22010 89
imp 22011 89
imp 21993 22012
imp 22013 89
imp 22006 22014
imp 22001 22015
all 22016
all 22017
= 3045 534
imp 22019 89
all 22020
imp 22021 89
imp 22022 89
imp 532 22023
imp 22024 89
+ 3045 5
= 22026 534
imp 22027 89
all 22028
imp 22029 89
imp 22030 89
imp 532 22031
imp 22032 89
imp 546 22033
imp 22025 22034
all 22035
all 22036
all 22037
spec 560 584 2756
spec 22038 267 22039
spec 22018 5 22040
spec 21989 1 22041
spec 21959 21961 22042
mp 600 22043 2756
= 21067 21777
imp 22045 89
all 22046
imp 22047 89
* 861 591
s 22049
* 22050 142
s 22051
= 21945 22052
imp 22053 89
all 22054
imp 22055 89
* 22052 5
= 21945 22057
imp 22058 89
all 22059
imp 22060 89
imp 22056 22061
= 21974 17
imp 22063 89
all 22064
imp 22065 89
= 21974 69
imp 22067 89
all 22068
imp 22069 89
imp 22066 22070
all 22071
spec 337 21711 2756
spec 22072 21714 22073
spec 22062 21960 22074
* 6 591
s 22076
* 22077 1
= 22078 22052
imp 22079 89
all 22080
imp 22081 89
imp 2795 22082
spec 22083 5 2756
mp 583 22084 2756
mp 22048 22075 22085
mp 21944 22044 22086
intro 22087
intro 22088
gen 22089
gen 22090
mp 21792 21940 22091
intro 22092
mp 21795 21801 22093
intro 22094
mp 21763 2756 22095
intro 22096
gen 22097
mp 21722 21745 22098
intro 22099
dne 22100
intro 22101
intro 22102
intro 22103
gen 22104
gen 22105
gen 22106
gen 22107
mp 624 21710 22108
intro 22109
mp 532 2756 2756
intro 22111
intro 22112
mp 540 2756 22113
intro 22114
dne 22115
mp 532 2756 22116
mp 538 2756 2756
intro 22118
intro 22119
mp 540 2756 22120
intro 22121
dne 22122
= 8943 21746
imp 22124 89
all 22125
imp 22126 89
= 20989 17
imp 22128 89
all 22129
+ 591 127
+ 20454 142
= 22131 22132
imp 22133 89
all 22134
imp 22135 89
* 8 20422
+ 22137 127
= 8943 22138
spec 22134 8 2756
* 18 20449
+ 22141 142
= 8860 22142
* 5 20422
+ 22144 127
subst 14050 584 22145 2756 14052
* 17 20449
+ 22147 142
+ 22148 1
= 22149 22142
* 20449 5
= 1 22151
refl 20989
law 22153
subst 22152 20989 17 2756 22154
subst 1414 17 20989 22155 2942
+ 22148 22151
= 22157 1
* 1 11972
* 5 11972
+ 268 127
+ 22160 22161
+ 5 22162
+ 7113 22163
+ 22159 22164
+ 1 22165
= 1 22142
= 22142 1
+ 22160 268
+ 5 22169
+ 7113 22170
+ 22159 22171
+ 1 22172
+ 22173 127
* 5 11990
* 17 11990
+ 22176 13294
+ 17 22177
+ 1900 22178
+ 22175 22179
+ 5 22180
+ 22181 142
= 22182 1
+ 22172 127
+ 1 22184
+ 22180 142
+ 5 22186
= 22187 8
= 22186 1
+ 22171 127
+ 22159 22190
+ 22179 142
+ 22175 22192
+ 22175 1
= 22193 22194
= 22192 1
+ 22170 127
+ 7113 22197
+ 22178 142
+ 1900 22199
= 22200 13816
= 22199 1
+ 22169 127
+ 5 22203
+ 22177 142
+ 17 22205
= 22206 25
+ 22177 1
+ 22176 13873
= 22208 22209
* 584 591
* 127 22211
+ 22212 5
+ 22213 1
+ 22212 8
= 22214 22215
all 22216
spec 23 22160 2756
spec 22217 268 22218
spec 22210 127 22219
refl 22204
law 22221
subst 22207 22203 22162 22220 22222
+ 22178 1
+ 17 22208
= 22224 22225
spec 14215 22169 14216
spec 22226 127 22227
subst 22202 22204 22163 22223 22228
refl 22198
law 22230
subst 22201 22197 22163 22229 22231
+ 22179 1
+ 1900 22224
= 22233 22234
+ 13580 1
+ 13309 8
= 22236 22237
all 22238
spec 23 7113 2756
spec 22239 22170 22240
spec 22235 127 22241
subst 22196 22198 22164 22232 22242
refl 22191
law 22244
subst 22195 22190 22164 22243 22245
+ 22180 1
+ 22175 22233
= 22247 22248
* 17 22211
+ 22250 5
+ 22251 1
+ 22250 8
= 22252 22253
all 22254
spec 23 22159 2756
spec 22255 22171 22256
spec 22249 127 22257
subst 22189 22191 22165 22246 22258
refl 22185
law 22260
subst 22188 22184 22165 22259 22261
+ 22181 1
+ 5 22247
= 22263 22264
spec 23 1 2756
spec 22 22172 22266
spec 22265 127 22267
subst 22183 22185 22166 22262 22268
= 22142 9099
= 22141 1
+ 11972 267
+ 51 22272
* 13 22273
+ 11990 584
+ 51 22275
* 18446 22276
= 22277 1
+ 22159 7113
+ 1 22279
+ 22280 22170
+ 22175 1900
+ 5 22282
+ 22283 22178
= 22284 1
+ 22279 22170
+ 1 22286
+ 22282 22178
+ 5 22288
= 22289 8
+ 22282 1
+ 22175 13816
= 22291 22292
spec 22255 7113 22256
spec 22293 22170 22294
refl 22287
law 22296
subst 22290 22286 22172 22295 22297
+ 22283 1
+ 5 22291
= 22299 22300
spec 22 22279 22266
spec 22301 22170 22302
subst 22285 22287 22173 22298 22303
* 1 22273
* 5 22273
+ 22305 22306
* 5 22276
* 17 22276
+ 22308 22309
= 22310 1
+ 22280 22306
+ 22283 22309
= 22313 22299
= 22309 1
* 5 22272
+ 14824 22316
* 17 22275
+ 14815 22318
= 22319 1
+ 5 22316
+ 17 22318
= 22322 25
* 17 16314
+ 22176 70
= 22324 22325
* 127 8
+ 163 326
= 22327 22328
all 22329
spec 74 5 2756
spec 22330 11972 22331
spec 22326 267 22332
refl 22321
law 22334
subst 22323 22316 22169 22333 22335
+ 1 22318
= 22319 22337
refl 22317
law 22339
subst 22338 14824 5 14947 22340
subst 22320 22321 22170 22336 22341
* 17 304
+ 14815 70
= 22343 22344
spec 22330 51 22331
spec 22345 22272 22346
subst 22315 22317 22170 22342 22347
refl 22312
law 22349
subst 22314 22306 22170 22348 22350
+ 1 22309
= 22310 22352
= 22308 1
* 1 22272
+ 52 22355
* 5 22275
+ 14824 22357
= 22358 1
+ 1 22355
+ 5 22357
= 22361 8
* 5 16314
+ 22175 59
= 22363 22364
spec 73 11972 14234
spec 22365 267 22366
refl 22360
law 22368
subst 22362 22355 22279 22367 22369
+ 1 22357
= 22358 22371
spec 53 1 2756
refl 22356
law 22374
subst 22372 52 1 22373 22375
subst 22359 22360 22280 22370 22376
* 5 304
+ 14824 59
= 22378 22379
spec 73 51 14234
spec 22380 22272 22381
subst 22354 22356 22280 22377 22382
refl 22307
law 22384
subst 22353 22305 22280 22383 22385
subst 22311 22312 22281 22351 22386
* 18446 1
+ 59 70
= 22388 22389
spec 80 1 2756
spec 79 5 22391
spec 22390 22273 22392
subst 22278 22307 22281 22387 22393
subst 22278 22281 22173 22304 22394
* 13 20422
* 18446 20449
= 22397 22388
= 20449 1
+ 22272 51
+ 22275 51
= 22401 1
+ 51 267
+ 11972 22403
+ 11990 304
+ 51 16314
= 22405 22406
+ 22211 8
+ 22211 1
+ 5 22409
= 22408 22410
all 22411
spec 34 11972 2756
spec 22412 51 22413
spec 22407 267 22414
+ 11972 8786
+ 584 51
+ 11990 22417
= 22418 16314
spec 14100 51 14101
refl 22416
law 22421
subst 22419 8786 22403 22420 22422
+ 22275 1
+ 11990 8849
= 22424 22425
+ 22211 5
+ 22427 1
= 22428 22408
all 22429
spec 23 11972 2756
spec 22430 267 22431
spec 22426 51 22432
subst 22402 22416 22404 22423 22433
subst 22402 22404 22273 22415 22434
s 22272
= 1 22401
+ 22272 0
s 22438
+ 22275 0
s 22440
= 22441 208
add0 22272
law 22443
refl 22439
law 22445
subst 22442 22438 22272 22444 22446
addS 22272 0
law 22448
subst 22402 22439 22436 22447 22449
refl 22400
law 22451
subst 22437 22400 22436 22450 22452
= 20449 208
= 20448 1
* 8772 267
* 22403 584
= 22457 1
+ 267 11972
spec 14100 11972 14101
+ 21835 11972
* 51 584
+ 22462 11990
+ 1 11990
= 22463 22464
spec 56 267 2756
refl 22461
law 22467
subst 22465 21835 267 22466 22468
* 22403 1
+ 55 1025
= 22470 22471
spec 14279 142 14280
spec 22472 267 22473
subst 22458 22461 22459 22469 22474
subst 22458 22459 22272 22460 22475
= 20448 7148
= 635 1
= 1 8786
= 8786 1
+ 142 0
s 22481
= 8205 208
add0 142
law 22484
refl 22482
law 22486
subst 22483 22481 142 22485 22487
addS 142 0
law 22489
subst 22480 22482 633 22488 22490
refl 8784
law 22492
subst 22479 8784 633 22491 22493
subst 22478 8784 8772 8792 22494
refl 20421
law 22496
subst 22477 633 8772 22495 22497
subst 22455 22456 22272 22476 22498
refl 20422
law 22500
subst 22454 20421 22272 22499 22501
subst 22399 22436 22400 22453 22502
subst 22399 22400 22273 22435 22503
refl 22396
law 22505
subst 22398 20422 22273 22504 22506
= 22141 20454
refl 22137
law 22509
subst 22508 8 13 3547 22510
subst 22271 22396 22274 22507 22511
subst 22271 22274 22173 22395 22512
refl 22138
law 22514
subst 22270 22137 22173 22513 22515
subst 22168 22174 22166 22269 22516
subst 22167 22138 22166 22517 22515
+ 22163 22280
+ 13294 142
+ 22176 22520
+ 17 22521
+ 22522 22283
= 22523 1
+ 7113 22162
+ 22159 22525
+ 1 22526
+ 5 22527
+ 1900 22521
+ 22175 22529
+ 5 22530
+ 17 22531
= 22532 1
+ 5 22526
+ 1 22534
+ 17 22530
+ 5 22536
= 22537 8
= 22536 1
+ 5 22525
+ 22159 22540
+ 17 22529
+ 22175 22542
= 22543 22194
+ 17 13816
+ 1900 25
= 22545 22546
spec 14164 7113 14165
spec 22547 22162 22548
refl 22541
law 22550
subst 22544 22540 22164 22549 22551
+ 17 22194
+ 22175 25
= 22553 22554
spec 14164 22159 14165
spec 22555 22525 22556
subst 22539 22541 22165 22552 22557
refl 22535
law 22559
subst 22538 22534 22165 22558 22560
spec 14164 1 14165
spec 32 22526 22562
subst 22533 22535 22166 22561 22563
+ 22162 22280
+ 5 22565
+ 22521 22283
+ 17 22567
= 22568 25
= 22567 1
+ 7113 22161
+ 22159 22571
+ 1 22572
+ 22160 22573
+ 1900 22520
+ 22175 22575
+ 5 22576
+ 22176 22577
= 22578 1
+ 22160 22572
+ 1 22580
+ 22176 22576
+ 5 22582
= 22583 8
= 22582 1
+ 22160 22571
+ 22159 22586
+ 22176 22575
+ 22175 22588
= 22589 22194
+ 22176 13816
+ 22176 1
+ 1900 22592
= 22591 22593
+ 22212 1
+ 5 22595
= 22215 22596
all 22597
spec 34 22160 2756
spec 22598 7113 22599
spec 22594 22161 22600
refl 22587
law 22602
subst 22590 22586 22525 22601 22603
+ 22176 22194
+ 22175 22592
= 22605 22606
spec 22598 22159 22599
spec 22607 22571 22608
subst 22585 22587 22526 22604 22609
refl 22581
law 22611
subst 22584 22580 22526 22610 22612
+ 22176 8
+ 5 22592
= 22614 22615
spec 22598 1 22599
spec 22616 22572 22617
subst 22579 22581 22527 22613 22618
+ 22161 22280
+ 22160 22620
+ 22520 22283
+ 22176 22622
= 22623 22592
= 22622 1
+ 22159 13551
+ 1 22626
+ 268 22627
+ 22175 13553
+ 5 22629
+ 13294 22630
= 22631 1
+ 268 22626
+ 1 22633
+ 13294 22629
+ 5 22635
= 22636 8
= 22635 1
+ 268 13551
+ 22159 22639
+ 13294 13553
+ 22175 22641
= 22642 22194
+ 13294 13816
+ 1900 13873
= 22644 22645
+ 3699 8
+ 3699 1
+ 5 22648
= 22647 22649
all 22650
spec 34 268 2756
spec 22651 7113 22652
spec 22646 127 22653
refl 22640
law 22655
subst 22643 22639 22571 22654 22656
+ 13294 22194
+ 22175 13873
= 22658 22659
spec 22651 22159 22652
spec 22660 13551 22661
subst 22638 22640 22572 22657 22662
refl 22634
law 22664
subst 22637 22633 22572 22663 22665
+ 13294 8
+ 5 13873
= 22667 22668
spec 22651 1 22652
spec 22669 22626 22670
subst 22632 22634 22573 22666 22671
+ 127 22280
+ 268 22673
+ 142 22283
+ 13294 22675
= 22676 13873
= 22675 1
+ 127 22279
+ 1 22679
+ 142 22282
+ 5 22681
= 22682 8
= 22681 1
+ 22159 13591
+ 142 1900
+ 22175 22686
= 22687 22194
refl 22685
law 22689
subst 22688 13591 13551 13592 22690
+ 142 22194
+ 22175 143
= 22692 22693
spec 9112 22159 9113
spec 22694 7113 22695
subst 22684 22685 22626 22691 22696
refl 22680
law 22698
subst 22683 22679 22626 22697 22699
spec 9112 1 9113
spec 8779 22279 22701
subst 22678 22680 22627 22700 22702
refl 22674
law 22704
subst 22677 22673 22627 22703 22705
+ 22520 1
+ 13294 143
= 22707 22708
+ 13653 1
= 22710 22647
all 22711
spec 23 268 2756
spec 22712 127 22713
spec 22709 22280 22714
subst 22625 22674 22628 22706 22715
subst 22625 22628 22573 22672 22716
refl 22621
law 22718
subst 22624 22620 22573 22717 22719
+ 22521 1
+ 22176 22707
= 22721 22722
spec 22217 22161 22218
spec 22723 22280 22724
subst 22570 22621 22574 22720 22725
subst 22570 22574 22527 22619 22726
refl 22566
law 22728
subst 22569 22565 22527 22727 22729
+ 22522 1
+ 17 22721
= 22731 22732
spec 14215 22162 14216
spec 22733 22280 22734
subst 22524 22566 22528 22730 22735
subst 22524 22528 22166 22564 22736
+ 22163 20989
+ 22522 22151
= 22739 22731
= 22151 1
* 22273 1
* 22276 5
= 22743 1
* 22272 1
+ 55 22745
* 22275 5
+ 233 22747
= 22748 1
+ 1 22745
+ 5 22747
= 22751 8
= 22747 1
* 11972 1
+ 22754 1025
* 11990 5
+ 22756 1778
= 22757 1
+ 22159 1025
+ 22175 1778
= 22760 22194
refl 22759
law 22762
subst 22761 1025 7113 13510 22763
= 22757 18738
= 22756 1
* 142 7113
* 267 1900
= 22768 1
* 12386 267
* 268 1
* 5 1025
= 22771 22772
spec 85 142 13504
spec 22773 267 22774
* 1578 267
* 1023 584
= 22777 7148
spec 13626 1 13627
refl 22776
law 22780
subst 22778 1578 12386 22779 22781
= 1 22777
all 13517
spec 86 142 2756
spec 22784 1 22785
spec 16019 267 22786
subst 22783 22776 22767 22787 22781
subst 22769 22776 22770 22782 22788
subst 22769 22770 22159 22775 22789
* 142 1025
* 267 1778
= 22792 1025
refl 22791
law 22794
subst 22793 1025 7113 13510 22795
* 11990 1
* 267 2386
= 22797 22798
spec 22784 267 22785
spec 22799 1 22800
subst 22766 22791 22767 22796 22801
subst 22766 22767 22159 22790 22802
refl 22755
law 22804
subst 22765 22754 22159 22803 22805
subst 22758 22759 22279 22764 22806
* 22275 1
+ 22797 2386
= 22808 22809
* 22427 1
* 22211 1
+ 22812 59
= 22811 22813
all 22814
spec 80 11972 2756
spec 22815 267 22816
spec 22810 1 22817
subst 22753 22755 22279 22807 22818
refl 22750
law 22820
subst 22752 22745 22279 22819 22821
+ 1 22747
= 22748 22823
refl 22746
law 22825
subst 22824 55 1 3549 22826
subst 22749 22750 22280 22822 22827
* 22276 1
+ 55 22808
= 22829 22830
spec 14279 22272 14280
spec 22831 1 22832
subst 22744 22746 22280 22828 22833
= 22151 64
subst 22835 20422 22273 22504 22154
subst 22741 22742 22280 22834 22836
refl 22738
law 22838
subst 22740 20989 22280 22837 22839
+ 1 22151
= 22157 22841
= 22148 1
= 22148 9099
= 22147 1
= 22147 70
refl 22144
law 22847
subst 22846 20422 22273 22504 22848
subst 22845 22306 22170 22348 22849
refl 22145
law 22851
subst 22844 22144 22170 22850 22852
subst 22843 22197 22163 22229 22853
+ 22145 20989
refl 22855
law 22856
subst 22842 22145 22163 22854 22857
subst 22158 22738 22519 22840 22858
subst 22158 22519 22166 22737 22859
subst 22158 22166 22138 22518 22860
subst 22150 20989 17 22156 22861
subst 22143 22145 584 22146 22862
mp 22139 22140 22863
intro 22864
mp 22136 2756 22865
intro 22866
gen 22867
mp 22130 2756 22868
intro 22869
dne 22870
mp 22127 2756 22871
intro 22872
gen 22873
mp 537 22123 22874
intro 22875
dne 22876
mp 551 22117 22877
intro 22878
intro 22879
intro 22880
gen 22881
gen 22882
gen 22883
gen 22884
gen 22885
mp 561 22110 22886
intro 22887
* 738 1669
+ 127 22889
= 22890 1
* 1 13488
* 1 1821
* 127 127
* 17 22894
* 1 22895
+ 17 1821
+ 5 22897
+ 22896 22898
+ 22893 22899
+ 22892 22900
+ 64 22901
* 5 1669
+ 22903 127
* 22904 633
+ 22905 17
= 1 22906
= 22906 1
+ 22896 22897
+ 22893 22909
+ 22892 22910
+ 64 22911
+ 22912 5
* 5 1819
* 5 2068
* 142 142
* 127 22916
* 5 22917
+ 127 2068
+ 22918 22919
+ 22915 22920
+ 22914 22921
+ 13052 22922
+ 22923 17
= 22924 1
+ 22911 5
+ 64 22926
+ 22922 17
+ 13052 22928
= 22929 14084
= 22928 1
+ 22910 5
+ 22892 22932
+ 22921 17
+ 22914 22934
+ 22914 1
= 22935 22936
= 22934 1
+ 22909 5
+ 22893 22939
+ 22920 17
+ 22915 22941
+ 22915 1
= 22942 22943
= 22941 1
+ 22897 5
+ 22896 22946
+ 22919 17
+ 22918 22948
+ 22918 1
= 22949 22950
= 22948 1
+ 5 1821
+ 17 22953
+ 127 25
+ 17 128
= 22955 22956
spec 8780 5 8781
spec 22957 1821 22958
+ 17 14400
+ 2068 17
+ 127 22961
= 22962 128
spec 13479 5 13480
refl 22960
law 22965
subst 22963 14400 22953 22964 22966
+ 22919 1
+ 127 13477
= 22968 22969
spec 8802 1821 8803
spec 22970 5 22971
subst 22952 22960 22954 22967 22972
subst 22952 22954 22898 22959 22973
refl 22947
law 22975
subst 22951 22946 22898 22974 22976
+ 22920 1
+ 22918 22968
= 22978 22979
* 267 267
* 142 22981
* 17 22982
+ 22983 5
+ 22984 1
+ 22983 8
= 22985 22986
all 22987
spec 23 22896 2756
spec 22988 22897 22989
spec 22980 5 22990
subst 22945 22947 22899 22977 22991
refl 22940
law 22993
subst 22944 22939 22899 22992 22994
+ 22921 1
+ 22915 22978
= 22996 22997
+ 13214 5
+ 22999 1
+ 13214 8
= 23000 23001
all 23002
spec 23 22893 2756
spec 23003 22909 23004
spec 22998 5 23005
subst 22938 22940 22900 22995 23006
refl 22933
law 23008
subst 22937 22932 22900 23007 23009
+ 22922 1
+ 22914 22996
= 23011 23012
* 17 869
+ 23014 5
+ 23015 1
+ 23014 8
= 23016 23017
all 23018
spec 23 22892 2756
spec 23019 22910 23020
spec 23013 5 23021
subst 22931 22933 22901 23010 23022
refl 22927
law 23024
subst 22930 22926 22901 23023 23025
+ 22923 1
+ 13052 23011
= 23027 23028
spec 14404 22911 14405
spec 23029 5 23030
subst 22925 22927 22902 23026 23031
= 22906 42
= 22905 1
+ 22893 17
+ 64 23035
* 23036 8836
+ 22915 127
+ 13052 23038
* 23039 8772
= 23040 1
+ 64 22892
+ 23042 22910
+ 13052 22914
+ 23044 1
+ 13052 22936
= 23045 23046
spec 14404 22892 14405
spec 23047 22910 23048
* 64 8836
* 23035 8836
+ 23050 23051
* 13052 8772
* 23038 8772
+ 23053 23054
= 23055 1
+ 23042 23051
+ 23044 23054
= 23058 23045
= 23054 1
+ 22893 22896
+ 23061 22897
+ 22915 22918
+ 23063 1
+ 22915 22950
= 23064 23065
spec 23003 22896 23004
spec 23066 22897 23067
* 22893 8836
* 17 8836
+ 23069 23070
* 22915 8772
* 127 8772
+ 23072 23073
= 23074 1
+ 23061 23070
+ 23063 23073
= 23077 23064
= 23073 1
+ 14815 1821
+ 14802 2068
= 23081 13478
spec 53 17 2756
refl 23080
law 23084
subst 23082 14815 17 23083 23085
* 127 304
+ 14802 326
= 23087 23088
spec 13823 51 13824
spec 23089 127 23090
subst 23079 23080 22897 23086 23091
refl 23076
law 23093
subst 23078 23070 22897 23092 23094
+ 1 23073
= 23074 23096
= 23072 1
* 22893 51
* 22893 127
+ 23099 23100
* 22915 51
* 22915 142
+ 23102 23103
= 23104 1
+ 22893 23100
+ 22915 23103
= 23107 22943
= 23103 1
* 1821 127
* 1 23110
* 2068 142
* 5 23112
= 23113 59
* 2068 1
* 127 1578
= 23115 23116
spec 13806 127 13807
spec 23117 127 23118
refl 23111
law 23120
subst 23114 23110 22895 23119 23121
* 22915 1
* 5 23115
= 23123 23124
spec 85 1821 13504
spec 23125 127 23126
subst 23109 23111 22896 23122 23127
refl 23106
law 23129
subst 23108 23100 22896 23128 23130
+ 1 23103
= 23104 23132
spec 53 22893 2756
refl 23101
law 23135
subst 23133 23099 22893 23134 23136
subst 23105 23106 23061 23131 23137
* 22915 304
+ 23102 23123
= 23139 23140
* 13214 8
* 13214 5
* 13214 1
+ 23143 23144
= 23142 23145
all 23146
spec 74 22893 2756
spec 23147 51 23148
spec 23141 127 23149
subst 23098 23101 23061 23138 23150
refl 23071
law 23152
subst 23097 23069 23061 23151 23153
subst 23075 23076 23062 23095 23154
* 23038 1
+ 23123 326
= 23156 23157
* 22999 1
+ 23144 59
= 23159 23160
all 23161
spec 80 22893 2756
spec 23162 17 23163
spec 23158 8836 23164
subst 23060 23071 23062 23155 23165
subst 23060 23062 22910 23068 23166
refl 23057
law 23168
subst 23059 23051 22910 23167 23169
+ 1 23054
= 23055 23171
= 23053 1
* 64 51
* 64 127
+ 23174 23175
* 13052 51
* 13052 142
+ 23177 23178
= 23179 1
+ 64 23175
+ 13052 23178
= 23182 14084
* 13052 1
* 5 70
= 23184 23185
spec 85 5 13504
spec 23186 127 23187
refl 23181
law 23189
subst 23183 23175 22892 23188 23190
+ 1 23178
= 23179 23192
spec 53 64 2756
refl 23176
law 23195
subst 23193 23174 64 23194 23196
subst 23180 23181 23042 23191 23197
* 13052 304
+ 23177 23184
= 23199 23200
* 1821 8
* 1821 5
+ 23203 13850
= 23202 23204
all 23205
spec 74 64 2756
spec 23206 51 23207
spec 23201 127 23208
subst 23173 23176 23042 23198 23209
refl 23052
law 23211
subst 23172 23050 23042 23210 23212
subst 23056 23057 23043 23170 23213
* 23039 1
+ 23184 23156
= 23215 23216
* 14400 1
+ 13850 59
= 23218 23219
all 23220
spec 80 64 2756
spec 23221 23035 23222
spec 23217 8836 23223
subst 23041 23052 23043 23214 23224
subst 23041 23043 22912 23049 23225
* 23036 371
* 23039 633
= 23228 23215
= 633 1
= 1 8784
= 8784 1
= 22482 208
refl 8869
law 23234
subst 23233 8868 127 16597 23235
addS 127 0
law 23237
subst 23232 8869 371 23236 23238
refl 8864
law 23240
subst 23231 8864 371 23239 23241
subst 23230 8864 8836 9132 23242
refl 23227
law 23244
subst 23229 371 8836 23243 23245
* 1 633
= 22905 23247
= 22904 1
+ 64 22893
+ 23250 17
+ 13052 22915
+ 23252 1
+ 13052 22943
= 23253 23254
spec 14404 22893 14405
spec 23255 17 23256
= 22904 8860
= 22903 1
* 1 22953
spec 14233 1821 14235
= 22903 59
= 1669 1
= 1669 42
refl 517
law 23265
subst 23264 421 1821 13544 23266
subst 23263 14400 22953 22964 23267
refl 520
law 23269
subst 23262 517 22953 23268 23270
subst 23259 23260 23250 23261 23271
refl 521
law 23273
subst 23258 520 23250 23272 23274
subst 23249 23251 23036 23257 23275
refl 522
law 23277
subst 23248 521 23036 23276 23278
subst 23034 23227 23037 23246 23279
subst 23034 23037 22912 23226 23280
refl 523
law 23282
subst 23033 522 22912 23281 23283
subst 22908 22913 22902 23032 23284
subst 22907 523 22902 23285 23283
+ 22896 22953
+ 22893 23287
+ 22892 23288
+ 64 23289
+ 17 23290
+ 17 2068
+ 22918 23292
+ 22915 23293
+ 22914 23294
+ 13052 23295
+ 127 23296
= 23297 1
+ 17 23289
+ 64 23299
+ 127 23295
+ 13052 23301
= 23302 14084
= 23301 1
+ 17 23288
+ 22892 23305
+ 127 23294
+ 22914 23307
= 23308 22936
= 23307 1
+ 17 23287
+ 22893 23311
+ 127 23293
+ 22915 23313
= 23314 22943
= 23313 1
+ 22896 22954
+ 127 23292
+ 22918 23318
= 23319 22950
refl 23317
law 23321
subst 23320 22954 22898 22959 23322
+ 127 22950
+ 22918 128
= 23324 23325
spec 8780 22896 8781
spec 23326 22953 23327
subst 23316 23317 22899 23323 23328
refl 23312
law 23330
subst 23315 23311 22899 23329 23331
+ 127 22943
+ 22915 128
= 23333 23334
spec 8780 22893 8781
spec 23335 23287 23336
subst 23310 23312 22900 23332 23337
refl 23306
law 23339
subst 23309 23305 22900 23338 23340
+ 127 22936
+ 22914 128
= 23342 23343
spec 8780 22892 8781
spec 23344 23288 23345
subst 23304 23306 22901 23341 23346
refl 23300
law 23348
subst 23303 23299 22901 23347 23349
+ 127 14084
+ 13052 128
= 23351 23352
spec 8780 64 8781
spec 23353 23289 23354
subst 23298 23300 22902 23350 23355
= 22890 128
= 22889 1
+ 1 1997
+ 51 23359
* 23360 22953
+ 5 15768
+ 51 23362
* 23363 23292
= 23364 1
+ 22892 23061
+ 64 23366
+ 22953 23367
+ 22914 23063
+ 13052 23369
+ 23292 23370
= 23371 1
+ 22896 1821
+ 22893 23373
+ 22892 23374
+ 64 23375
+ 5 23376
+ 22918 2068
+ 22915 23378
+ 22914 23379
+ 13052 23380
+ 17 23381
= 23382 1
+ 5 23375
+ 64 23384
+ 17 23380
+ 13052 23386
= 23387 14084
= 23386 1
+ 5 23374
+ 22892 23390
+ 17 23379
+ 22914 23392
= 23393 22936
= 23392 1
+ 5 23373
+ 22893 23396
+ 17 23378
+ 22915 23398
= 23399 22943
+ 17 22950
+ 22918 25
= 23401 23402
spec 14164 22896 14165
spec 23403 1821 23404
refl 23397
law 23406
subst 23400 23396 23287 23405 23407
+ 17 22943
+ 22915 25
= 23409 23410
spec 14164 22893 14165
spec 23411 23373 23412
subst 23395 23397 23288 23408 23413
refl 23391
law 23415
subst 23394 23390 23288 23414 23416
+ 17 22936
+ 22914 25
= 23418 23419
spec 14164 22892 14165
spec 23420 23374 23421
subst 23389 23391 23289 23417 23422
refl 23385
law 23424
subst 23388 23384 23289 23423 23425
spec 14173 23375 14174
subst 23383 23385 23290 23426 23427
+ 1821 23367
+ 5 23429
+ 2068 23370
+ 17 23431
= 23432 25
= 23431 1
+ 1821 23366
+ 64 23435
+ 2068 23369
+ 13052 23437
= 23438 14084
= 23437 1
+ 1821 23061
+ 22892 23441
+ 2068 23063
+ 22914 23443
= 23444 22936
= 23443 1
+ 1821 22896
+ 22893 23447
+ 2068 22918
+ 22915 23449
= 23450 22943
spec 13479 22896 13480
refl 23448
law 23453
subst 23451 23447 23373 23452 23454
+ 2068 22943
+ 22915 13477
= 23456 23457
+ 11972 8
+ 5 16310
= 23459 23460
all 23461
spec 34 1821 2756
spec 23462 22893 23463
spec 23458 22896 23464
subst 23446 23448 23374 23455 23465
refl 23442
law 23467
subst 23445 23441 23374 23466 23468
+ 2068 22936
+ 22914 13477
= 23470 23471
spec 23462 22892 23463
spec 23472 23061 23473
subst 23440 23442 23375 23469 23474
refl 23436
law 23476
subst 23439 23435 23375 23475 23477
+ 2068 14084
+ 13052 13477
= 23479 23480
spec 23462 64 23463
spec 23481 23366 23482
subst 23434 23436 23376 23478 23483
refl 23430
law 23485
subst 23433 23429 23376 23484 23486
+ 23292 1
+ 17 13477
= 23488 23489
spec 14215 1821 14216
spec 23490 23367 23491
subst 23372 23430 23377 23487 23492
subst 23372 23377 23290 23428 23493
* 51 22953
* 23359 22953
+ 23495 23496
* 51 23292
* 23362 23292
+ 23498 23499
= 23500 1
+ 22953 23496
+ 23292 23499
= 23503 23488
= 23499 1
+ 22892 22896
+ 23250 23506
+ 22914 22918
+ 23252 23508
= 23509 1
+ 22893 23506
+ 64 23511
+ 22915 23508
+ 13052 23513
= 23514 14084
+ 22915 22936
+ 22914 22943
= 23516 23517
+ 13214 1
+ 5 23519
= 23001 23520
all 23521
spec 34 22893 2756
spec 23522 22892 23523
spec 23518 22896 23524
refl 23512
law 23526
subst 23515 23511 23366 23525 23527
spec 23255 23506 23256
subst 23510 23512 23367 23528 23529
* 1997 22953
+ 23260 23531
* 5 23292
* 15768 23292
+ 23533 23534
= 23535 1
+ 23250 23531
+ 23252 23534
= 23538 23253
= 23534 1
* 1997 5
* 1997 1821
+ 23541 23542
* 15768 17
* 15768 2068
+ 23544 23545
= 23546 1
+ 22892 23542
+ 22914 23545
= 23549 22936
= 23545 1
* 127 1821
* 1 23552
* 142 2068
* 5 23554
= 23555 59
= 23554 1
* 421 127
* 1668 142
= 23559 12386
refl 23558
law 23561
subst 23560 421 1821 13544 23562
= 1 23559
* 1668 1
* 142 326
= 23565 23566
spec 16020 17 16021
spec 23567 127 23568
subst 23564 23558 23552 23569 23562
subst 23557 23558 23110 23563 23570
subst 23557 23110 22895 23119 23571
refl 23553
law 23573
subst 23556 23552 22895 23572 23574
* 15768 1
* 5 1578
= 23576 23577
spec 85 127 13504
spec 23578 1821 23579
subst 23551 23553 22896 23575 23580
refl 23548
law 23582
subst 23550 23542 22896 23581 23583
+ 1 23545
= 23546 23585
= 23544 1
* 1 163
* 5 161
= 23589 59
spec 13542 5 13543
refl 23588
law 23592
subst 23590 163 13488 23591 23593
spec 23578 5 23579
subst 23587 23588 22892 23594 23595
refl 23543
law 23597
subst 23586 23541 22892 23596 23598
subst 23547 23548 23506 23584 23599
* 15768 25
+ 23544 23576
= 23601 23602
* 7779 8
* 7779 5
* 7779 1
+ 23605 23606
= 23604 23607
all 23608
spec 74 1997 2756
spec 23609 5 23610
spec 23603 1821 23611
subst 23540 23543 23506 23600 23612
refl 23537
law 23614
subst 23539 23531 23506 23613 23615
+ 1 23534
= 23535 23617
refl 23532
law 23619
subst 23618 23260 23250 23261 23620
subst 23536 23537 23507 23616 23621
* 23362 1
+ 59 23576
= 23623 23624
spec 79 1997 22391
spec 23625 22953 23626
subst 23505 23532 23507 23622 23627
subst 23505 23507 23367 23530 23628
refl 23502
law 23630
subst 23504 23496 23367 23629 23631
+ 1 23499
= 23500 23633
= 23498 1
* 51 1821
+ 233 23636
* 51 2068
+ 3536 23638
= 23639 1
+ 5 23636
+ 17 23638
= 23642 25
spec 56 1821 2756
refl 23641
law 23645
subst 23643 23636 1821 23644 23646
+ 1 23638
= 23639 23648
refl 23637
law 23650
subst 23649 233 5 3540 23651
subst 23640 23641 22953 23647 23652
spec 14263 1821 14269
subst 23635 23637 22953 23653 23654
refl 23497
law 23656
subst 23634 23495 22953 23655 23657
subst 23501 23502 23368 23632 23658
* 23363 1
+ 55 23623
= 23660 23661
spec 14279 23359 14280
spec 23662 22953 23663
subst 23365 23497 23368 23659 23664
subst 23365 23368 23290 23494 23665
* 23360 517
* 23363 1669
= 23668 23660
refl 23667
law 23670
subst 23669 517 22953 23268 23671
* 1 1669
= 22889 23673
= 738 1
+ 23359 51
+ 23362 51
= 23677 1
+ 51 1997
+ 1 23679
+ 5 304
+ 51 8
= 23681 23682
spec 34 1 2756
spec 33 51 23684
spec 23683 1997 23685
+ 1997 51
+ 1 23687
+ 15768 51
+ 5 23689
= 23690 8
+ 15768 1
+ 1 15768
= 23692 23693
spec 15 1997 2756
spec 23694 51 23695
refl 23688
law 23697
subst 23691 23687 23679 23696 23698
+ 23362 1
+ 5 23692
= 23700 23701
spec 22 1997 22266
spec 23702 51 23703
subst 23678 23688 23680 23699 23704
subst 23678 23680 23360 23686 23705
s 23359
= 1 23677
+ 23359 0
s 23709
+ 23362 0
s 23711
= 23712 208
add0 23359
law 23714
refl 23710
law 23716
subst 23713 23709 23359 23715 23717
addS 23359 0
law 23719
subst 23678 23710 23707 23718 23720
refl 23676
law 23722
subst 23708 23676 23707 23721 23723
= 738 208
= 640 1
* 8836 1
* 8772 5
= 23728 1
+ 55 326
+ 233 1576
= 23731 1
+ 1 326
+ 5 1576
= 23734 8
refl 23733
law 23736
subst 23735 326 1997 18418 23737
+ 1 1576
= 23731 23739
refl 23730
law 23741
subst 23740 55 1 3549 23742
subst 23732 23733 23359 23738 23743
* 8772 1
+ 55 1578
= 23745 23746
spec 14279 127 14280
spec 23747 1 23748
subst 23729 23730 23359 23744 23749
= 640 64
refl 376
law 23752
subst 23751 371 8836 23243 23753
subst 23726 23727 23359 23750 23754
refl 516
law 23756
subst 23725 376 23359 23755 23757
subst 23675 23707 23676 23724 23758
subst 23675 23676 23360 23706 23759
refl 518
law 23761
subst 23674 516 23360 23760 23762
subst 23358 23667 23361 23672 23763
subst 23358 23361 23290 23666 23764
refl 519
law 23766
subst 23357 518 23290 23765 23767
subst 22891 23291 22902 23356 23768
subst 22891 22902 523 23286 23769
gen 23770
gen 23771
gen 23772
gen 23773
mp 528 22888 23774
intro 23775
imp 495 21718
all 23777
imp 23778 89
all 23779
imp 23780 89
imp 219 23781
all 23782
spec 23782 1 2756
spec 107 1 2756
mp 107 23784 23785
intro 23786
imp 375 21718
all 23788
imp 23789 89
all 23790
imp 23791 89
imp 451 23792
imp 23782 23793
all 23794
= 7 0
imp 23796 89
all 23797
imp 23798 89
imp 23799 506
all 23800
imp 23801 89
all 23802
imp 23803 89
imp 112 23804
ind 23782
s 17096
* 23807 1
* 253 0
s 23809
= 23808 23810
imp 23811 89
all 23812
imp 23813 89
imp 23799 23814
all 23815
spec 23802 0 2756
spec 196 1 2756
imp 112 201
imp 251 23819
spec 9042 0 9043
spec 23820 1 23821
mp 23799 23822 2756
mp 112 23823 17303
mp 195 23818 23824
intro 23825
dne 23826
intro 23827
gen 23828
mp 23816 23817 23829
intro 23830
intro 23831
mp 23805 23806 23832
spec 20949 5 20950
mp 117 23834 9019
mp 451 23835 2756
mp 219 2756 23836
* 20449 17
s 23838
= 21728 23839
imp 23840 89
all 23841
imp 23842 89
imp 19125 23843
all 23844
imp 23845 89
all 23846
imp 23847 89
* 456 5
= 23849 21909
imp 23850 89
all 23851
imp 23852 89
imp 23853 89
all 23854
* 586 5
= 23856 21920
imp 23857 89
all 23858
imp 23859 89
imp 23860 89
all 23861
imp 23862 89
imp 1215 23863
imp 8928 23864
imp 20447 23865
imp 3889 23866
imp 17086 2085
imp 317 23868
all 23869
* 757 5
s 21945
= 23871 23872
imp 23873 89
all 23874
imp 23875 89
imp 23876 89
all 23877
imp 23878 89
imp 451 23879
imp 12774 23880
imp 23870 23881
imp 4404 23882
all 23883
imp 436 2115
imp 317 23885
all 23886
* 790 5
* 19769 1
s 23889
= 23888 23890
imp 23891 89
all 23892
imp 23893 89
imp 23894 89
all 23895
imp 23896 89
imp 451 23897
imp 447 23898
imp 23887 23899
imp 4400 23900
all 23901
all 23902
spec 472 127 2756
spec 23903 17 23904
spec 23884 17 23905
spec 23867 5 23906
mp 432 23907 2756
mp 443 23908 2756
mp 14743 23909 14758
mp 812 23910 2756
* 22050 17
s 23912
= 22078 23913
imp 23914 89
all 23915
imp 23916 89
imp 19140 23917
all 23918
imp 23919 89
all 23920
imp 23921 89
= 7 861
imp 23923 89
all 23924
imp 23925 89
* 20700 1
* 20731 17
s 23928
= 23927 23929
imp 23930 89
all 23931
imp 23932 89
imp 23926 23933
all 23934
imp 23935 89
all 23936
imp 23937 89
* 142 23913
+ 23939 17
* 22050 23940
s 23941
= 22078 23942
imp 23943 89
all 23944
imp 23945 89
imp 19140 23946
all 23947
* 17 21909
+ 23949 1
spec 23936 23950 2756
* 790 1
= 23952 5
imp 23953 89
all 23954
imp 23955 89
s 22151
* 21777 23957
* 127 23957
+ 23959 5
* 20449 23960
s 23961
= 1 23942
* 22050 1
s 23964
* 142 23965
+ 23966 1
* 22050 23967
s 23968
* 22052 23965
= 23969 23970
* 20731 1
s 23972
* 5 23973
+ 23974 1
* 20731 23975
s 23976
* 20731 5
s 23978
* 23979 23973
= 23977 23980
all 23981
spec 483 20449 2756
spec 23982 127 23983
spec 23971 5 23984
refl 23962
law 23986
subst 23963 23962 23958 23985 23987
imp 4023 89
* 22052 23913
= 22078 23990
imp 23991 89
all 23992
imp 23993 89
* 20731 267
s 23995
= 23952 23996
imp 23997 89
all 23998
imp 23999 89
* 23996 5
= 23952 24001
imp 24002 89
all 24003
imp 24004 89
imp 24000 24005
= 22002 17
imp 24007 89
all 24008
imp 24009 89
= 22002 69
imp 24011 89
all 24012
imp 24013 89
imp 24010 24014
all 24015
* 208 584
s 24017
spec 337 24018 2756
spec 24016 21777 24019
spec 24006 23957 24020
= 23927 23996
imp 24022 89
all 24023
imp 24024 89
imp 2795 24025
spec 24026 1 2756
spec 224 142 21675
spec 340 1 2756
spec 339 142 24029
mp 19140 24030 2756
mp 19916 24028 24031
mp 23989 24032 2756
mp 1677 24027 24033
mp 22082 24021 24034
mp 23994 2756 24035
intro 24036
* 20731 127
s 24038
* 23996 24039
= 23927 24040
imp 24041 89
all 24042
imp 24043 89
subst 2277 1 142 2756 3313
* 861 762
s 24046
* 24047 1
= 24048 5
imp 24049 89
all 24050
imp 24051 89
* 23957 21777
= 1 23990
* 22052 1
* 1 22052
= 24055 24056
spec 66 21777 2756
spec 24057 23957 24058
refl 23958
law 24060
subst 24054 23958 24053 24059 24061
* 19739 1
= 24063 23913
imp 24064 89
all 24065
imp 24066 89
= 24048 24039
imp 24068 89
all 24069
imp 24070 89
* 24039 5
= 24048 24072
imp 24073 89
all 24074
imp 24075 89
imp 24071 24076
* 983 795
s 24078
* 24079 1
= 24080 17
imp 24081 89
all 24082
imp 24083 89
= 24080 69
imp 24085 89
all 24086
imp 24087 89
imp 24084 24088
all 24089
spec 337 19710 2756
spec 24090 23957 24091
spec 24077 21777 24092
* 19710 17
= 24094 23957
spec 24065 17 2756
mp 24095 24096 2756
intro 24097
mp 24067 24093 24098
subst 24052 24053 23958 24062 24099
subst 24044 142 1 24045 24100
mp 23994 2756 24101
intro 24102
mp 23989 24037 24103
intro 24104
dne 24105
subst 23956 23958 23962 23988 24106
intro 24107
gen 24108
mp 23948 23951 24109
intro 24110
mp 23938 2756 24111
intro 24112
gen 24113
mp 23852 2756 24114
intro 24115
dne 24116
mp 23922 2756 24117
intro 24118
gen 24119
mp 23855 23911 24120
intro 24121
dne 24122
mp 23848 2756 24123
intro 24124
gen 24125
mp 23780 23837 24126
intro 24127
dne 24128
intro 24129
intro 24130
gen 24131
mp 23795 23833 24132
mp 23783 23787 24133
intro 24134
intro 24135
gen 24136
gen 24137
mp 515 23776 24138
intro 24139
s 163
* 17 24141
+ 24142 5
* 127 24143
s 24144
= 24145 1
* 17 17
* 5 24147
* 1 24148
+ 13486 13052
+ 24149 24150
+ 51 24151
s 421
* 24153 24141
= 1 24154
= 24154 1
+ 51 13052
+ 51 13486
* 24157 24158
+ 51 1821
+ 51 13488
* 24160 24161
= 24162 1
+ 24149 13052
+ 24158 24164
* 5 22895
+ 24166 1821
+ 24161 24167
= 24168 1
+ 13486 24164
+ 51 24170
+ 13488 24167
+ 51 24172
= 24173 304
+ 24166 1
+ 13488 24175
+ 24166 14672
= 24176 24177
+ 1819 8
+ 1819 1
+ 5 24180
= 24179 24181
all 24182
spec 34 13486 2756
spec 24183 24149 24184
spec 24178 13052 24185
refl 24171
law 24187
subst 24174 24170 24151 24186 24188
+ 24161 1
+ 51 14672
= 24190 24191
+ 14138 1
= 24193 23682
all 24194
spec 23 51 2756
spec 24195 13486 24196
spec 24192 24164 24197
subst 24169 24171 24152 24189 24198
* 51 24158
* 13052 24158
+ 24200 24201
* 51 24161
* 1821 24161
+ 24203 24204
= 24205 1
+ 24158 24201
+ 24161 24204
= 24208 24190
= 24204 1
+ 13052 24149
+ 1821 1
+ 1 1821
= 24212 24213
spec 15 13052 2756
spec 24214 24149 24215
* 13052 13486
+ 23177 24217
* 1821 51
* 1821 13488
+ 24219 24220
= 24221 1
+ 13052 24217
+ 1821 24220
= 24224 24212
= 24220 1
* 1 24147
* 5 24227
* 5 22894
* 17 24229
= 24230 1
* 64 24147
spec 23186 24147 23187
* 59 24147
* 69 22894
* 1 22894
= 24235 24236
= 70 13486
spec 66 5 2756
spec 24238 1 24239
refl 24234
law 24241
subst 24237 59 64 24240 24242
= 1 24235
spec 13316 1 13317
spec 84 24147 24245
subst 24244 24234 24228 24246 24242
subst 24231 24234 24232 24243 24247
subst 24231 24232 24149 24233 24248
* 17 13486
* 5 24250
* 127 13488
* 17 24252
= 24253 70
= 24252 1
* 13486 17
spec 13793 17 13794
* 70 17
* 163 127
= 24259 1997
refl 24258
law 24261
subst 24260 70 13486 13532 24262
= 1 24259
spec 13315 17 13808
subst 24264 24258 24250 24265 24262
subst 24255 24258 24256 24263 24266
subst 24255 24256 24227 24257 24267
refl 24251
law 24269
subst 24254 24250 24227 24268 24270
spec 13852 13486 13853
subst 24226 24251 24228 24271 24272
subst 24226 24228 24149 24249 24273
refl 24223
law 24275
subst 24225 24217 24149 24274 24276
+ 1 24220
= 24221 24278
spec 53 13052 2756
refl 24218
law 24281
subst 24279 23177 13052 24280 24282
subst 24222 24223 24211 24277 24283
* 1821 304
+ 24219 13850
= 24285 24286
* 2068 8
* 2068 5
+ 24289 23115
= 24288 24290
all 24291
spec 74 13052 2756
spec 24292 51 24293
spec 24287 13486 24294
subst 24210 24218 24211 24284 24295
subst 24210 24211 24164 24216 24296
refl 24207
law 24298
subst 24209 24201 24164 24297 24299
+ 1 24204
= 24205 24301
= 24203 1
* 51 51
* 51 13486
+ 24304 24305
* 51 13488
+ 24304 24307
= 24308 1
+ 51 24305
+ 51 24307
= 24311 304
spec 56 13486 2756
refl 24310
law 24314
subst 24312 24305 13486 24313 24315
+ 1 24307
= 24308 24317
spec 56 51 2756
refl 24306
law 24320
subst 24318 24304 51 24319 24321
subst 24309 24310 24158 24316 24322
* 51 304
+ 24304 55
= 24324 24325
spec 14267 51 14268
spec 24326 13486 24327
subst 24303 24306 24158 24323 24328
refl 24202
law 24330
subst 24302 24200 24158 24329 24331
subst 24206 24207 24165 24300 24332
* 24160 1
+ 55 13850
= 24334 24335
spec 14279 13052 14280
spec 24336 24158 24337
subst 24163 24202 24165 24333 24338
subst 24163 24165 24152 24199 24339
* 24157 474
* 24160 24141
= 24342 24334
= 24141 1
+ 13486 51
+ 1 13488
= 14672 24346
spec 15 13486 2756
spec 24347 51 24348
s 13486
+ 13488 51
= 1 24351
= 24351 1
+ 13486 0
s 24354
+ 13488 0
s 24356
= 24357 208
add0 13486
law 24359
refl 24355
law 24361
subst 24358 24354 13486 24360 24362
addS 13486 0
law 24364
subst 24353 24355 24350 24363 24365
refl 24345
law 24367
subst 24352 24345 24350 24366 24368
= 24141 208
refl 474
law 24371
subst 24370 70 13486 13532 24372
subst 24344 24350 24345 24369 24373
subst 24344 24345 24158 24349 24374
refl 24341
law 24376
subst 24343 474 24158 24375 24377
* 1 24141
= 24154 24379
= 24153 1
+ 13052 51
spec 24214 51 24215
s 13052
+ 1821 51
= 1 24385
= 24385 1
+ 13052 0
s 24388
+ 1821 0
s 24390
= 24391 208
add0 13052
law 24393
refl 24389
law 24395
subst 24392 24388 13052 24394 24396
addS 13052 0
law 24398
subst 24387 24389 24384 24397 24399
refl 24382
law 24401
subst 24386 24382 24384 24400 24402
= 24153 208
refl 479
law 24405
subst 24404 69 13052 13705 24406
subst 24381 24384 24382 24403 24407
subst 24381 24382 24157 24383 24408
refl 480
law 24410
subst 24380 479 24157 24409 24411
subst 24156 24341 24159 24378 24412
subst 24156 24159 24152 24340 24413
subst 24155 480 24152 24414 24411
+ 24151 51
+ 13488 1821
+ 24166 24417
+ 24418 51
= 24419 1
+ 51 24150
+ 24149 24421
+ 24166 304
+ 51 24175
= 24423 24424
* 17 22917
+ 24426 8
+ 24426 1
+ 5 24428
= 24427 24429
all 24430
spec 34 24149 2756
spec 24431 51 24432
spec 24425 24150 24433
+ 24150 51
+ 24149 24435
+ 24417 51
+ 24166 24437
= 24438 24175
= 24437 1
+ 13486 24157
+ 13488 304
= 24442 24191
spec 24183 51 24184
spec 24443 13052 24444
+ 13486 24382
+ 13488 24385
= 24447 14672
refl 24446
law 24449
subst 24448 24382 24157 24383 24450
+ 24417 1
+ 13488 24212
= 24452 24453
+ 1819 5
+ 24455 1
= 24456 24179
all 24457
spec 23 13486 2756
spec 24458 13052 24459
spec 24454 51 24460
subst 24440 24446 24441 24451 24461
subst 24440 24441 24421 24445 24462
refl 24436
law 24464
subst 24439 24435 24421 24463 24465
+ 24418 1
+ 24166 24452
= 24467 24468
+ 24426 5
+ 24470 1
= 24471 24427
all 24472
spec 23 24149 2756
spec 24473 24150 24474
spec 24469 51 24475
subst 24420 24436 24422 24466 24476
subst 24420 24422 24152 24434 24477
s 24151
= 1 24419
+ 24151 0
s 24481
+ 24418 0
s 24483
= 24484 208
add0 24151
law 24486
refl 24482
law 24488
subst 24485 24481 24151 24487 24489
addS 24151 0
law 24491
subst 24420 24482 24479 24490 24492
refl 24416
law 24494
subst 24480 24416 24479 24493 24495
= 24145 208
= 24144 1
* 1 13052
+ 24499 5
+ 1 24500
* 17 24501
* 5 1821
+ 24503 17
+ 5 24504
* 127 24505
= 24506 1
* 17 24500
+ 70 24508
* 127 24504
+ 163 24510
= 24511 1
+ 13486 24508
+ 13488 24510
= 24514 14672
= 24510 1
* 17 24499
+ 24517 69
* 127 24503
+ 24519 421
= 24520 1
+ 24149 69
+ 24166 421
= 24523 24175
refl 24522
law 24525
subst 24524 69 13052 13705 24526
+ 1 421
= 24520 24528
= 24519 1
* 17 13052
* 1 24531
* 5 23552
= 24533 59
= 23552 1
* 13052 17
spec 13852 17 13853
* 69 17
= 23558 1997
refl 24538
law 24540
subst 24539 69 13052 13705 24541
= 1 23558
spec 13864 17 13865
subst 24543 24538 24531 24544 24541
subst 24535 24538 24536 24542 24545
subst 24535 24536 24148 24537 24546
refl 24532
law 24548
subst 24534 24531 24148 24547 24549
* 13486 13052
spec 13793 13052 13794
* 70 13052
* 163 1821
= 24554 22893
refl 24553
law 24556
subst 24555 70 13486 13532 24557
= 1 24554
spec 13315 13052 13808
subst 24559 24553 24517 24560 24557
subst 24530 24553 24551 24558 24561
subst 24530 24551 24532 24552 24562
subst 24530 24532 24149 24550 24563
refl 24518
law 24565
subst 24529 24517 24149 24564 24566
subst 24521 24522 24164 24527 24567
+ 24503 1
* 127 24569
+ 24519 326
= 24570 24571
spec 13823 24499 13824
spec 24572 5 24573
subst 24516 24518 24164 24568 24574
refl 24513
law 24576
subst 24515 24508 24164 24575 24577
+ 1 24510
= 24511 24579
refl 24509
law 24581
subst 24580 70 13486 13532 24582
subst 24512 24513 24170 24578 24583
spec 13823 1 13824
spec 22329 24500 24585
subst 24507 24509 24170 24584 24586
subst 24507 24170 24151 24186 24587
= 24144 326
= 24143 1
+ 24500 1
+ 24504 5
= 24592 1
+ 24499 13
+ 24503 8
+ 5 24569
= 24595 24596
* 17 2068
+ 24598 8
+ 24598 1
+ 5 24600
= 24599 24601
all 24602
spec 34 24499 2756
spec 24603 1 24604
spec 24597 5 24605
+ 24499 8
+ 24503 18
= 24608 24569
refl 24607
law 24610
subst 24609 8 13 3547 24611
+ 24504 1
+ 24503 25
= 24613 24614
+ 24598 5
+ 24616 1
= 24617 24599
all 24618
spec 23 24499 2756
spec 24619 5 24620
spec 24615 1 24621
subst 24593 24607 24594 24612 24622
subst 24593 24594 24501 24606 24623
= 24143 13
= 24142 1
* 5 24158
* 17 24161
= 24628 1
+ 5 24499
spec 3545 24499 3546
* 5 13486
+ 14824 24632
* 17 13488
+ 14815 24634
= 24635 1
+ 5 24632
+ 17 24634
= 24638 25
= 24634 1
* 64 17
spec 23186 17 23187
* 59 17
* 69 127
= 24644 1997
refl 24643
law 24646
subst 24645 59 64 24240 24647
= 1 24644
spec 84 17 24245
subst 24649 24643 24632 24650 24647
subst 24640 24643 24641 24648 24651
subst 24640 24641 24499 24642 24652
refl 24637
law 24654
subst 24639 24632 24499 24653 24655
+ 1 24634
= 24635 24657
refl 24633
law 24659
subst 24658 14824 5 14947 24660
subst 24636 24637 24630 24656 24661
spec 22345 13486 22346
subst 24629 24633 24630 24662 24663
subst 24629 24630 24500 24631 24664
= 24142 70
refl 475
law 24667
subst 24666 474 24158 24375 24668
subst 24626 24627 24500 24665 24669
refl 476
law 24671
subst 24625 475 24500 24670 24672
subst 24590 24591 24501 24624 24673
refl 477
law 24675
subst 24589 476 24501 24674 24676
subst 24498 24502 24151 24588 24677
refl 478
law 24679
subst 24497 477 24151 24678 24680
subst 24146 24479 24416 24496 24681
subst 24146 24416 24152 24478 24682
subst 24146 24152 480 24415 24683
gen 24684
gen 24685
gen 24686
mp 484 24140 24687
intro 24688
* 9927 5
* 19710 1
s 24691
= 24690 24692
imp 24693 89
all 24694
imp 24695 89
imp 24696 89
all 24697
imp 24698 89
= 58 267
imp 24700 89
all 24701
spec 20446 208 2756
spec 308 1 2756
mp 308 24703 24704
imp 707 201
imp 1222 24706
spec 9042 17 9043
spec 24707 127 24708
+ 208 5
= 24710 17
spec 493 5 2756
+ 6 17
= 24713 1
+ 51 13
+ 183 5
= 1 24716
= 24716 1
+ 8834 5
= 24719 1
+ 51 18
= 24721 304
refl 23682
law 24723
subst 24722 8 13 3547 24724
+ 8834 1
+ 51 25
= 24726 24727
spec 24195 5 24196
spec 24728 1 24729
subst 24720 23682 24715 24725 24730
= 24716 13
spec 3545 51 3546
= 1 8859
= 8859 1
= 8867 208
refl 14310
law 24737
subst 24736 8356 5 8361 24738
addS 5 0
law 24740
subst 24735 14310 6 24739 24741
refl 14306
law 24743
subst 24734 14306 6 24742 24744
subst 11197 14306 14138 24733 24745
refl 7
law 24747
subst 24732 6 14138 24746 24748
subst 24718 24193 24715 24731 24749
subst 24717 7 24715 24750 24748
+ 304 5
spec 24195 1 24196
spec 24194 5 24753
= 24713 42
refl 24710
law 24756
subst 24755 208 304 14323 24757
subst 24714 24752 24715 24754 24758
subst 24714 24715 7 24751 24759
subst 24714 7 17 2756 24760
mp 24711 24712 24761
intro 24762
mp 495 24709 24763
mp 1774 24764 2756
mp 1215 24705 24765
* 20587 5
s 24063
= 24767 24768
imp 24769 89
all 24770
imp 24771 89
imp 24772 89
all 24773
imp 24774 89
* 9927 1
* 9926 9926
* 9926 24777
s 24778
= 24776 24779
imp 24780 89
all 24781
= 304 9926
imp 24783 89
all 24784
imp 24785 89
spec 419 452 2756
= 304 640
imp 24788 89
all 24789
imp 24790 89
imp 317 24791
imp 17038 24792
spec 324 183 2756
spec 24793 267 24794
mp 17034 24795 21888
mp 4404 24796 2756
mp 24786 24787 24797
* 635 762
s 24799
* 24800 5
s 24048
= 24801 24802
imp 24803 89
all 24804
imp 24805 89
imp 24806 89
all 24807
imp 24808 89
* 633 17
* 633 20586
* 24810 24811
+ 24812 5
* 20587 24813
= 24814 24768
imp 24815 89
all 24816
imp 24817 89
* 371 9926
* 1285 24819
+ 24820 1
spec 24807 24821 2756
* 9927 24821
* 19710 24820
s 24824
= 24823 24825
spec 24816 24820 2756
= 24814 1
* 9927 24820
+ 24829 24776
* 20587 24812
+ 24831 24767
= 24832 1
+ 24829 24779
* 20586 20586
* 20586 24835
s 24836
+ 24831 24837
= 24838 1
* 585 24820
s 24840
+ 24829 24841
* 19648 24812
s 24843
+ 24831 24844
= 24845 1
+ 9927 585
* 24847 24820
s 24848
+ 20587 19648
* 24850 24812
s 24851
* 1 24812
s 24853
= 24852 24854
= 1 19739
= 19739 1
+ 371 183
* 24858 584
s 24859
+ 633 371
* 24861 591
s 24862
= 24863 1
+ 9926 585
s 24865
= 1 24850
+ 20587 1
+ 20586 1
s 24869
= 24868 24870
spec 11 9926 2756
spec 24871 585 24872
refl 24847
law 24874
subst 24867 24847 24866 24873 24875
= 24863 208
* 24861 1
+ 643 376
= 24878 24879
+ 635 5
* 24881 1
+ 21168 59
= 24882 24883
all 24884
spec 80 371 2756
spec 24885 183 24886
spec 24880 584 24887
refl 24860
law 24889
subst 24877 24859 24865 24888 24890
subst 24864 24866 24847 24876 24891
s 7182
= 19739 24893
+ 371 17
s 24895
= 1 24861
addS 371 17
law 24898
refl 24858
law 24900
subst 24897 24858 24896 24899 24901
= 635 208
+ 633 127
= 1 24904
refl 24895
law 24906
subst 24905 24895 142 2756 24907
refl 633
law 24909
subst 24903 142 24895 24908 24910
subst 22478 24896 24858 24902 24911
refl 19710
law 24913
subst 24894 633 24858 24912 24914
subst 24857 24860 24847 24892 24915
subst 24856 19710 24847 24916 24914
refl 24849
law 24918
subst 24855 24847 19710 24917 24919
+ 24829 24840
s 24921
+ 24831 24843
s 24923
= 24924 208
= 1 24851
* 24850 1
* 20587 1
* 19648 1
+ 24928 24929
= 24927 24930
+ 24800 5
* 24932 1
* 24800 1
+ 24934 59
= 24933 24935
all 24936
spec 80 9927 2756
spec 24937 585 24938
spec 24931 24820 24939
refl 24848
law 24941
subst 24926 24848 24921 24940 24942
refl 24922
law 24944
subst 24925 24921 24848 24943 24945
addS 24829 24840
law 24947
subst 24846 24922 24849 24946 24948
subst 24846 24849 24825 24920 24949
+ 24831 208
= 24838 24951
= 1 24843
= 24843 1
* 183 1285
* 584 24819
* 24955 24956
* 591 24811
* 1 24958
= 24959 24836
* 371 24810
= 1 24961
= 24961 1
* 371 17108
* 371 17
* 633 24965
= 24966 643
refl 24964
law 24968
subst 24967 17108 584 2756 24969
+ 24503 13488
+ 13052 24971
+ 5 24972
= 1 24966
= 24966 1
+ 5 13052
* 8836 24976
* 8772 22897
= 24978 1
+ 24976 24971
+ 22897 1
+ 17 24212
= 24981 24982
spec 14215 13052 14216
spec 24983 24971 24984
* 51 24976
* 127 24976
+ 24986 24987
* 51 22897
* 142 22897
+ 24989 24990
= 24991 1
+ 24976 24987
+ 22897 24990
= 24994 24981
= 24990 1
+ 13488 24503
+ 1 1819
= 24180 24998
spec 15 13488 2756
spec 24999 24503 25000
* 127 13052
+ 163 25002
* 142 1821
+ 161 25004
= 25005 1
+ 13488 25002
+ 1819 25004
= 25008 24180
= 25004 1
* 5 421
* 17 1668
= 25012 70
refl 25011
law 25014
subst 25013 421 1821 13544 25015
* 13488 17
* 1819 1
* 17 1578
= 25018 25019
spec 13316 127 13317
spec 25020 17 25021
* 163 17
* 161 127
= 25024 1997
refl 25023
law 25026
subst 25025 163 13488 23591 25027
= 1 25024
* 161 1
* 142 70
= 25030 25031
spec 16020 5 16021
spec 25032 17 25033
subst 25029 25023 25002 25034 25027
subst 25010 25023 25017 25028 25035
subst 25010 25017 25011 25022 25036
subst 25010 25011 24503 25016 25037
refl 25007
law 25039
subst 25009 25002 24503 25038 25040
+ 1 25004
= 25005 25042
refl 25003
law 25044
subst 25043 163 13488 23591 25045
subst 25006 25007 24997 25041 25046
* 142 25
+ 161 1578
= 25048 25049
* 267 8
+ 1023 1025
= 25051 25052
all 25053
spec 74 127 2756
spec 25054 5 25055
spec 25050 13052 25056
subst 24996 25003 24997 25047 25057
subst 24996 24997 24971 25001 25058
refl 24993
law 25060
subst 24995 24987 24971 25059 25061
+ 1 24990
= 24991 25063
= 24989 1
* 51 13052
+ 233 25066
+ 3536 23636
= 25068 1
+ 5 25066
+ 17 23636
= 25071 25
spec 56 13052 2756
refl 25070
law 25074
subst 25072 25066 13052 25073 25075
+ 1 23636
= 25068 25077
refl 25067
law 25079
subst 25078 233 5 3540 25080
subst 25069 25070 24976 25076 25081
spec 14263 13052 14269
subst 25065 25067 24976 25082 25083
refl 24988
law 25085
subst 25064 24986 24976 25084 25086
subst 24992 24993 24980 25062 25087
spec 23747 24976 23748
subst 24979 24988 24980 25088 25089
subst 24979 24980 24973 24985 25090
* 8836 17108
* 8772 24965
= 25093 23745
= 24965 1
* 8834 5
* 8836 17
= 25097 1
+ 233 69
+ 3536 421
= 25100 1
+ 5 69
+ 17 421
= 25103 25
refl 25102
law 25105
subst 25104 69 13052 13705 25106
= 25100 24528
refl 25099
law 25109
subst 25108 233 5 3540 25110
subst 25101 25102 24976 25107 25111
= 23727 23730
spec 14279 17 14280
spec 25113 5 25114
subst 25098 25099 24976 25112 25115
= 24965 13486
refl 17108
law 25118
subst 25117 183 8834 8880 25119
subst 25095 25096 24976 25116 25120
refl 25092
law 25122
subst 25094 17108 24976 25121 25123
* 1 24965
= 24966 25125
subst 25126 371 8836 23243 24969
subst 24975 25092 24977 25124 25127
subst 24975 24977 24973 25091 25128
subst 24974 24964 24973 25129 24969
+ 5 13488
* 8834 25131
+ 17 1819
* 8836 25133
= 25134 1
+ 13052 24503
+ 25131 25136
+ 1821 24598
+ 25133 25138
= 25139 1
+ 13488 25136
+ 5 25141
+ 1819 25138
+ 17 25143
= 25144 25
= 25143 1
+ 13052 24997
+ 1819 24598
+ 1821 25148
= 25149 24212
refl 25147
law 25151
subst 25150 24997 24971 25001 25152
+ 1819 24212
+ 1821 24180
= 25154 25155
+ 869 8
+ 5 13676
= 25157 25158
all 25159
spec 34 13488 2756
spec 25160 13052 25161
spec 25156 24503 25162
subst 25146 25147 24972 25153 25163
refl 25142
law 25165
subst 25145 25141 24972 25164 25166
+ 25133 1
+ 17 24180
= 25168 25169
spec 14215 13488 14216
spec 25170 25136 25171
subst 25140 25142 24973 25167 25172
* 51 25131
* 17 25131
+ 25174 25175
* 51 25133
* 127 25133
+ 25177 25178
= 25179 1
+ 25131 25175
+ 25133 25178
= 25182 25168
= 25178 1
+ 69 24634
* 127 1819
+ 421 25186
= 25187 1
+ 13052 24634
+ 1821 25186
= 25190 24212
= 25186 1
* 13052 127
spec 13852 127 13853
* 421 142
= 25195 12386
refl 24644
law 25197
subst 25196 69 13052 13705 25198
= 1 25195
spec 13864 127 13865
subst 25200 24644 24634 25201 25198
subst 25192 24644 25193 25199 25202
subst 25192 25193 24503 25194 25203
refl 25189
law 25205
subst 25191 24634 24503 25204 25206
+ 1 25186
= 25187 25208
refl 25185
law 25210
subst 25209 69 13052 13705 25211
subst 25188 25189 25136 25207 25212
* 127 25
+ 421 326
= 25214 25215
spec 13823 5 13824
spec 25216 13488 25217
subst 25184 25185 25136 25213 25218
refl 25181
law 25220
subst 25183 25175 25136 25219 25221
+ 1 25178
= 25179 25223
= 25177 1
+ 233 24307
* 51 1819
+ 3536 25227
= 25228 1
+ 5 24307
+ 17 25227
= 25231 25
spec 56 13488 2756
refl 25230
law 25234
subst 25232 24307 13488 25233 25235
+ 1 25227
= 25228 25237
refl 25226
law 25239
subst 25238 233 5 3540 25240
subst 25229 25230 25131 25236 25241
spec 14263 13488 14269
subst 25225 25226 25131 25242 25243
refl 25176
law 25245
subst 25224 25174 25131 25244 25246
subst 25180 25181 25137 25222 25247
spec 25113 25131 25114
subst 25135 25176 25137 25248 25249
subst 25135 25137 24973 25173 25250
* 8834 1285
* 8836 24810
= 25253 23727
= 24810 1
* 8836 5
* 8772 17
= 25257 1
+ 233 163
+ 3536 161
= 25260 1
+ 5 163
+ 17 161
= 25263 25
refl 25262
law 25265
subst 25264 163 13488 23591 25266
+ 1 161
= 25260 25268
refl 25259
law 25270
subst 25269 233 5 3540 25271
subst 25261 25262 25131 25267 25272
spec 23747 5 23748
subst 25258 25259 25131 25273 25274
= 24810 13486
refl 1285
law 25277
subst 25276 371 8836 23243 25278
subst 25255 25256 25131 25275 25279
refl 25252
law 25281
subst 25254 1285 25131 25280 25282
* 1 24810
= 24961 25284
refl 24955
law 25286
subst 25285 183 8834 8880 25287
subst 24963 25252 25132 25283 25288
subst 24963 25132 24973 25251 25289
subst 24963 24973 24964 25130 25290
subst 24963 24964 9926 24970 25291
subst 24962 24955 9926 25292 25287
* 20586 1
= 25294 24836
= 1 24958
= 24958 1
* 584 371
* 25298 9926
* 591 633
* 25300 20586
* 1 20586
= 25301 25302
spec 13302 371 13303
refl 25299
law 25305
subst 25303 25298 9926 25304 25306
= 1 25301
* 25300 1
* 591 643
= 25309 25310
spec 13332 371 13333
spec 25311 9926 25312
subst 25308 25299 24956 25313 25306
subst 25297 25299 24777 25307 25314
refl 24956
law 25316
subst 25296 24956 24777 25315 25317
refl 24778
law 25319
subst 25295 24777 24956 25318 25320
subst 24960 9926 24955 25293 25321
* 24810 1
* 19648 25323
* 24961 1184
= 25324 25325
* 19694 59
* 640 1747
= 25327 25328
all 25329
* 11296 59
* 956 70
= 25331 25332
all 25333
all 25334
spec 427 183 2756
spec 25335 584 25336
spec 25330 1285 25337
spec 25326 24819 25338
subst 24954 24957 24778 25322 25339
refl 24840
law 25341
subst 24953 24840 24778 25340 25342
refl 24834
law 25344
subst 24952 24778 24840 25343 25345
subst 24839 24842 24825 24950 25346
+ 24831 1
= 24832 25348
refl 24830
law 25350
subst 25349 24776 24779 2756 25351
subst 24833 24834 24825 25347 25352
+ 24812 1
* 20587 25354
+ 24831 24928
= 25355 25356
* 24800 8
+ 24801 24934
= 25358 25359
all 25360
spec 74 9927 2756
spec 25361 24820 25362
spec 25357 1 25363
subst 24828 24830 24825 25353 25364
mp 24826 24827 25365
intro 25366
mp 24818 24822 25367
intro 25368
mp 24809 2756 25369
intro 25370
gen 25371
mp 24782 24798 25372
intro 25373
dne 25374
mp 24775 2756 25375
intro 25376
gen 25377
mp 24702 24766 25378
intro 25379
dne 25380
mp 24699 2756 25381
intro 25382
gen 25383
mp 450 2756 25384
intro 25385
dne 25386
intro 25387
intro 25388
intro 25389
intro 25390
gen 25391
gen 25392
gen 25393
gen 25394
mp 473 24689 25395
intro 25396
* 1668 69
= 25398 1
* 127 83
* 127 69
* 142 25401
= 25402 1
* 127 23185
* 161 163
= 1 25405
spec 25032 70 25033
refl 423
law 25408
subst 25406 423 25404 25407 25409
= 25402 1578
= 25401 1
* 17 163
= 1 25413
= 25413 1
= 25413 70
refl 23185
law 25417
subst 25416 70 13486 13532 25418
subst 25415 24632 24499 24653 25419
subst 25414 23185 24499 25420 25418
* 17 64
= 25002 1
* 1 69
= 25011 59
refl 25424
law 25426
subst 25425 69 13052 13705 25427
* 13486 5
spec 13793 5 13794
* 70 5
= 25023 13486
refl 25431
law 25433
subst 25432 70 13486 13532 25434
= 1 25023
spec 13315 5 13808
subst 25436 25431 25422 25437 25434
subst 25423 25431 25429 25435 25438
subst 25423 25429 25424 25430 25439
subst 25423 25424 24499 25428 25440
= 25401 326
refl 83
law 25443
subst 25442 59 64 24240 25444
subst 25412 25422 24499 25441 25445
subst 25412 24499 23185 25421 25446
refl 25400
law 25448
subst 25411 83 23185 25447 25449
subst 25403 25404 423 25410 25450
spec 23567 59 23568
subst 25399 25400 423 25451 25452
gen 25453
gen 25454
gen 25455
gen 25456
mp 428 25397 25457
intro 25458
* 17 24147
s 25460
= 17111 25461
imp 25462 89
all 25463
imp 25464 89
s 59
* 6 25466
= 25467 414
spec 25463 25466 2756
s 64
* 208 25470
* 1 1
* 1 25472
s 25473
= 25471 25474
* 6 5
s 25476
* 1089 25477
= 25478 1
+ 25472 25473
+ 25472 25480
+ 25472 25481
+ 1 25482
+ 1 25483
+ 1 25484
+ 51 25485
+ 51 25486
* 208 208
* 208 25488
s 25489
* 6 6
* 6 25491
s 25492
= 1 25493
= 25493 1
+ 25486 51
+ 412 413
+ 412 25497
+ 412 25498
+ 5 25499
+ 5 25500
+ 5 25501
+ 51 25502
+ 25503 51
= 25504 1
+ 25485 51
+ 51 25506
+ 25502 51
+ 51 25508
= 25509 304
= 25508 1
+ 51 25484
+ 1 25512
spec 23683 25484 23685
+ 25484 51
+ 1 25515
+ 25501 51
+ 5 25517
= 25518 8
= 25517 1
+ 51 25483
+ 1 25521
spec 23683 25483 23685
+ 25483 51
+ 1 25524
+ 25500 51
+ 5 25526
= 25527 8
= 25526 1
+ 51 25482
+ 1 25530
spec 23683 25482 23685
+ 25482 51
+ 1 25533
+ 25499 51
+ 5 25535
= 25536 8
= 25535 1
+ 51 25481
+ 25472 25539
+ 412 304
+ 412 1
+ 51 25542
= 25541 25543
+ 24147 8
+ 24147 1
+ 5 25546
= 25545 25547
all 25548
spec 34 25472 2756
spec 25549 51 25550
spec 25544 25481 25551
+ 25481 51
+ 25472 25553
+ 25498 51
+ 412 25555
= 25556 25542
= 25555 1
+ 51 25480
+ 25472 25559
spec 25544 25480 25551
+ 25480 51
+ 25472 25562
+ 25497 51
+ 412 25564
= 25565 25542
= 25564 1
+ 51 25473
+ 25472 25568
spec 25544 25473 25551
+ 25473 51
+ 25472 25571
+ 413 51
+ 412 25573
= 25574 25542
+ 413 1
+ 1 413
= 25576 25577
spec 15 25473 2756
spec 25578 51 25579
refl 25572
law 25581
subst 25575 25571 25568 25580 25582
+ 25497 1
+ 412 25576
= 25584 25585
+ 24147 5
+ 25587 1
= 25588 25545
all 25589
spec 23 25472 2756
spec 25590 25473 25591
spec 25586 51 25592
subst 25567 25572 25569 25583 25593
subst 25567 25569 25559 25570 25594
refl 25563
law 25596
subst 25566 25562 25559 25595 25597
+ 25498 1
+ 412 25584
= 25599 25600
spec 25590 25480 25591
spec 25601 51 25602
subst 25558 25563 25560 25598 25603
subst 25558 25560 25539 25561 25604
refl 25554
law 25606
subst 25557 25553 25539 25605 25607
+ 25499 1
+ 412 25599
= 25609 25610
spec 25590 25481 25591
spec 25611 51 25612
subst 25538 25554 25540 25608 25613
subst 25538 25540 25530 25552 25614
refl 25534
law 25616
subst 25537 25533 25530 25615 25617
+ 25500 1
+ 5 25609
= 25619 25620
spec 22 25482 22266
spec 25621 51 25622
subst 25529 25534 25531 25618 25623
subst 25529 25531 25521 25532 25624
refl 25525
law 25626
subst 25528 25524 25521 25625 25627
+ 25501 1
+ 5 25619
= 25629 25630
spec 22 25483 22266
spec 25631 51 25632
subst 25520 25525 25522 25628 25633
subst 25520 25522 25512 25523 25634
refl 25516
law 25636
subst 25519 25515 25512 25635 25637
+ 25502 1
+ 5 25629
= 25639 25640
spec 22 25484 22266
spec 25641 51 25642
subst 25511 25516 25513 25638 25643
subst 25511 25513 25486 25514 25644
refl 25507
law 25646
subst 25510 25506 25486 25645 25647
+ 25503 1
+ 51 25639
= 25649 25650
spec 24195 25485 24196
spec 25651 51 25652
subst 25505 25507 25487 25648 25653
s 25486
= 1 25504
+ 25486 0
s 25657
+ 25503 0
s 25659
= 25660 208
add0 25486
law 25662
refl 25658
law 25664
subst 25661 25657 25486 25663 25665
addS 25486 0
law 25667
subst 25505 25658 25655 25666 25668
refl 25496
law 25670
subst 25656 25496 25655 25669 25671
= 25493 208
= 25492 1
+ 1 25472
+ 1 25675
+ 51 25676
* 304 25677
+ 5 412
+ 5 25679
+ 51 25680
* 14138 25681
= 25682 1
+ 1 25481
+ 25677 25684
+ 5 25498
+ 25681 25686
= 25687 1
+ 25676 25684
+ 51 25689
+ 25680 25686
+ 51 25691
= 25692 304
= 25691 1
+ 25675 25684
+ 1 25695
+ 25679 25686
+ 5 25697
= 25698 8
= 25697 1
+ 25472 25684
+ 1 25701
+ 412 25686
+ 5 25703
= 25704 8
+ 412 8
+ 5 25542
= 25706 25707
spec 25549 1 25550
spec 25708 25481 25709
refl 25702
law 25711
subst 25705 25701 25483 25710 25712
+ 25679 1
= 25714 25707
spec 22 25472 22266
spec 25715 25684 25716
subst 25700 25702 25484 25713 25717
refl 25696
law 25719
subst 25699 25695 25484 25718 25720
+ 25680 1
+ 5 25714
= 25722 25723
spec 22 25675 22266
spec 25724 25684 25725
subst 25694 25696 25485 25721 25726
refl 25690
law 25728
subst 25693 25689 25485 25727 25729
+ 25681 1
+ 51 25722
= 25731 25732
spec 24195 25676 24196
spec 25733 25684 25734
subst 25688 25690 25486 25730 25735
* 51 25677
* 1 25677
+ 25737 25738
* 51 25681
* 5 25681
+ 25740 25741
= 25742 1
+ 25677 25738
+ 25681 25741
= 25745 25731
= 25741 1
* 1 25676
+ 52 25748
* 5 25680
+ 14824 25750
= 25751 1
+ 1 25748
+ 5 25750
= 25754 8
= 25750 1
* 1 25675
+ 25472 25757
* 5 25679
+ 412 25759
= 25760 25542
* 5 8
+ 412 59
= 25762 25763
spec 73 1 14234
spec 25764 25472 25765
refl 25758
law 25767
subst 25761 25757 25480 25766 25768
spec 25764 25675 25765
subst 25756 25758 25481 25769 25770
refl 25753
law 25772
subst 25755 25748 25481 25771 25773
+ 1 25750
= 25751 25775
refl 25749
law 25777
subst 25776 52 1 22373 25778
subst 25752 25753 25684 25774 25779
spec 22380 25676 22381
subst 25747 25749 25684 25780 25781
refl 25744
law 25783
subst 25746 25738 25684 25782 25784
+ 1 25741
= 25742 25786
= 25740 1
* 51 25676
+ 24304 25789
* 51 25680
+ 24304 25791
= 25792 1
+ 51 25789
+ 51 25791
= 25795 304
= 25791 1
* 51 25675
+ 55 25798
* 51 25679
+ 233 25800
= 25801 1
+ 1 25798
+ 5 25800
= 25804 8
= 25800 1
* 51 25472
+ 55 25807
* 51 412
+ 233 25809
= 25810 1
+ 1 25807
+ 5 25809
= 25813 8
spec 56 25472 2756
refl 25812
law 25816
subst 25814 25807 25472 25815 25817
+ 1 25809
= 25810 25819
refl 25808
law 25821
subst 25820 55 1 3549 25822
subst 25811 25812 25675 25818 25823
spec 14267 1 14268
spec 14266 25472 25825
subst 25806 25808 25675 25824 25826
refl 25803
law 25828
subst 25805 25798 25675 25827 25829
+ 1 25800
= 25801 25831
refl 25799
law 25833
subst 25832 55 1 3549 25834
subst 25802 25803 25676 25830 25835
spec 14266 25675 25825
subst 25797 25799 25676 25836 25837
refl 25794
law 25839
subst 25796 25789 25676 25838 25840
+ 1 25791
= 25792 25842
refl 25790
law 25844
subst 25843 24304 51 24319 25845
subst 25793 25794 25677 25841 25846
spec 24326 25676 24327
subst 25788 25790 25677 25847 25848
refl 25739
law 25850
subst 25787 25737 25677 25849 25851
subst 25743 25744 25685 25785 25852
spec 14278 25677 14281
subst 25683 25739 25685 25853 25854
subst 25683 25685 25486 25736 25855
* 304 25488
* 14138 25491
= 25858 14276
= 25491 1
* 304 304
* 14138 14138
= 25862 1
+ 304 25675
spec 24194 25675 24753
* 1 304
+ 24324 25866
* 51 14138
* 5 14138
+ 25868 25869
= 25870 1
+ 304 25866
+ 14138 25869
= 25873 24193
= 25869 1
+ 52 25472
+ 14824 412
+ 1 412
= 25877 25878
refl 25876
law 25880
subst 25879 52 1 22373 25881
spec 22380 1 22381
subst 25875 25876 25675 25882 25883
refl 25872
law 25885
subst 25874 25866 25675 25884 25886
+ 1 25869
= 25870 25888
= 25868 1
+ 24304 233
= 25891 1
= 3480 304
refl 2574
law 25894
subst 25893 55 1 3549 25895
= 25891 3532
refl 24325
law 25898
subst 25897 24304 51 24319 25899
subst 25892 2574 304 25896 25900
spec 24326 1 24327
subst 25890 24325 304 25901 25902
refl 25867
law 25904
subst 25889 24324 304 25903 25905
subst 25871 25872 25864 25887 25906
spec 14278 304 14281
subst 25863 25867 25864 25907 25908
subst 25863 25864 25677 25865 25909
* 304 208
* 14138 6
= 25912 14276
refl 25911
law 25914
subst 25913 208 304 14323 25915
* 1 6
= 25491 25917
refl 25488
law 25919
subst 25918 208 304 14323 25920
subst 25860 25911 25861 25916 25921
subst 25860 25861 25677 25910 25922
refl 25857
law 25924
subst 25859 25488 25677 25923 25925
* 1 25491
= 25492 25927
refl 25489
law 25929
subst 25928 208 304 14323 25930
subst 25674 25857 25678 25926 25931
subst 25674 25678 25486 25856 25932
refl 25490
law 25934
subst 25673 25489 25486 25933 25935
subst 25495 25655 25496 25672 25936
subst 25495 25496 25487 25654 25937
subst 25494 25490 25487 25938 25935
+ 51 304
+ 51 25675
* 25940 25941
+ 51 14138
+ 51 25679
* 25943 25944
= 25945 1
+ 1 25684
+ 51 25947
+ 25941 25948
+ 5 25686
+ 51 25950
+ 25944 25951
= 25952 1
+ 25675 25948
+ 51 25954
+ 25679 25951
+ 51 25956
= 25957 304
= 25956 1
+ 25472 25948
+ 1 25960
+ 412 25951
+ 5 25962
= 25963 8
= 25962 1
+ 25472 25947
+ 51 25966
+ 412 25950
+ 51 25968
= 25969 304
= 25968 1
spec 25708 25684 25709
subst 25971 25702 25484 25713 25972
refl 25967
law 25974
subst 25970 25966 25484 25973 25975
spec 25544 25947 25551
subst 25965 25967 25512 25976 25977
refl 25961
law 25979
subst 25964 25960 25512 25978 25980
spec 25715 25948 25716
subst 25959 25961 25513 25981 25982
subst 25959 25513 25486 25514 25983
refl 25955
law 25985
subst 25958 25954 25486 25984 25986
+ 25944 1
+ 51 25714
= 25988 25989
spec 24195 25675 24196
spec 25990 25948 25991
subst 25953 25955 25487 25987 25992
* 51 25941
* 304 25941
+ 25994 25995
* 51 25944
* 14138 25944
+ 25997 25998
= 25999 1
+ 25941 25995
+ 25944 25998
= 26002 25988
= 25998 1
+ 1 25480
+ 25941 26005
+ 5 25497
+ 25944 26007
= 26008 1
+ 25675 26005
+ 51 26010
+ 25679 26007
+ 51 26012
= 26013 304
= 26012 1
+ 25472 26005
+ 1 26016
+ 412 26007
+ 5 26018
= 26019 8
spec 25708 25480 25709
refl 26017
law 26022
subst 26020 26016 25684 26021 26023
spec 25715 26005 25716
subst 26015 26017 25947 26024 26025
refl 26011
law 26027
subst 26014 26010 25947 26026 26028
spec 25990 26005 25991
subst 26009 26011 25948 26029 26030
* 1 25941
+ 25994 26032
* 5 25944
+ 25997 26034
= 26035 1
+ 25941 26032
+ 25944 26034
= 26038 25988
= 26034 1
+ 52 25757
+ 14824 25759
= 26042 1
+ 1 25757
+ 5 25759
= 26045 8
refl 26044
law 26047
subst 26046 25757 25480 25766 26048
+ 1 25759
= 26042 26050
refl 26041
law 26052
subst 26051 52 1 22373 26053
subst 26043 26044 26005 26049 26054
spec 22380 25675 22381
subst 26040 26041 26005 26055 26056
refl 26037
law 26058
subst 26039 26032 26005 26057 26059
+ 1 26034
= 26035 26061
= 25997 1
+ 24304 25798
+ 24304 25800
= 26065 1
+ 51 25798
+ 51 25800
= 26068 304
refl 26067
law 26070
subst 26069 25798 25675 25827 26071
= 26065 25831
refl 26064
law 26074
subst 26073 24304 51 24319 26075
subst 26066 26067 25941 26072 26076
spec 24326 25675 24327
subst 26063 26064 25941 26077 26078
refl 26033
law 26080
subst 26062 25994 25941 26079 26081
subst 26036 26037 26006 26060 26082
spec 14278 25941 14281
subst 26004 26033 26006 26083 26084
subst 26004 26006 25948 26031 26085
refl 26001
law 26087
subst 26003 25995 25948 26086 26088
+ 1 25998
= 25999 26090
refl 25996
law 26092
subst 26091 25994 25941 26079 26093
subst 26000 26001 25949 26089 26094
* 25943 1
+ 55 14276
= 26096 26097
spec 14279 304 14280
spec 26098 25941 26099
subst 25946 25996 25949 26095 26100
subst 25946 25949 25487 25993 26101
* 208 1
s 26103
* 25940 26104
* 25943 25477
= 26106 26096
= 25477 1
+ 25675 51
+ 25679 51
= 26110 1
+ 51 25472
+ 1 26112
spec 23683 25472 23685
+ 25472 51
+ 1 26115
+ 412 51
+ 5 26117
= 26118 8
= 25542 25878
spec 15 25472 2756
spec 26120 51 26121
refl 26116
law 26123
subst 26119 26115 26112 26122 26124
spec 25715 51 25716
subst 26111 26116 26113 26125 26126
subst 26111 26113 25941 26114 26127
s 25675
= 1 26110
+ 25675 0
s 26131
+ 25679 0
s 26133
= 26134 208
add0 25675
law 26136
refl 26132
law 26138
subst 26135 26131 25675 26137 26139
addS 25675 0
law 26141
subst 26111 26132 26129 26140 26142
refl 26109
law 26144
subst 26130 26109 26129 26143 26145
= 25477 208
= 25476 1
* 304 1
* 14138 5
= 26150 1
+ 55 25472
+ 233 412
= 26153 25878
refl 26152
law 26155
subst 26154 55 1 3549 26156
spec 14278 1 14281
subst 26151 26152 25675 26157 26158
= 25476 64
refl 26103
law 26161
subst 26160 208 304 14323 26162
subst 26148 26149 25675 26159 26163
refl 26104
law 26165
subst 26147 26103 25675 26164 26166
subst 26108 26129 26109 26146 26167
subst 26108 26109 25941 26128 26168
refl 26105
law 26170
subst 26107 26104 25941 26169 26171
* 1 25477
= 25478 26173
s 208
= 1089 1
+ 304 51
+ 14138 51
= 26178 1
+ 51 14303
+ 51 14306
= 26181 304
refl 26180
law 26183
subst 26182 14303 304 14305 26184
spec 24194 51 24753
subst 26179 26180 25940 26185 26186
s 304
= 1 26178
+ 304 0
s 26190
+ 14138 0
s 26192
= 26193 208
add0 304
law 26195
refl 26191
law 26197
subst 26194 26190 304 26196 26198
addS 304 0
law 26200
subst 26179 26191 26188 26199 26201
refl 26177
law 26203
subst 26189 26177 26188 26202 26204
= 1089 208
refl 26175
law 26207
subst 26206 208 304 14323 26208
subst 26176 26188 26177 26205 26209
subst 26176 26177 25940 26187 26210
* 26175 26104
refl 26212
law 26213
subst 26174 26175 25940 26211 26214
subst 25479 26105 25942 26172 26215
subst 25479 25942 25487 26102 26216
subst 25479 25487 25490 25939 26217
subst 25475 208 5 19105 26218
mp 25468 25469 26219
intro 26220
mp 25465 2756 26221
intro 26222
gen 26223
mp 211 19098 26224
intro 26225
dne 26226
intro 26227
gen 26228
mp 420 25459 26229
intro 26230
spec 213 1 2756
mp 207 26232 17373
intro 26233
gen 26234
mp 411 26231 26235
intro 26236
imp 398 89
all 26238
= 20969 17
imp 26240 89
all 26241
imp 26242 89
imp 26243 89
imp 688 26244
imp 26245 89
imp 26246 89
all 26247
imp 26248 89
spec 388 14439 2756
spec 26249 17 26250
imp 696 89
all 26252
imp 26253 89
spec 26252 1 2756
imp 20976 696
* 453 1
+ 26257 5
= 26258 584
imp 26259 89
all 26260
imp 26261 89
imp 26262 89
imp 9597 26263
imp 26264 89
imp 26265 9606
all 26266
= 391 591
imp 26268 89
all 26269
imp 26270 89
imp 26271 89
imp 257 26272
imp 26273 89
= 591 259
imp 26275 89
all 26276
imp 26277 89
imp 26278 89
imp 257 26279
imp 26280 89
imp 26274 26281
all 26282
all 26283
spec 402 127 2756
spec 26284 17 26285
spec 26267 5 26286
spec 26256 1 26287
mp 398 26288 2756
mp 266 26255 26289
intro 26290
mp 26254 2756 26291
intro 26292
gen 26293
mp 26239 26251 26294
intro 26295
dne 26296
gen 26297
gen 26298
gen 26299
mp 409 26237 26300
intro 26301
mp 397 2756 21115
intro 26303
dne 26304
mp 257 2756 26305
mp 395 2756 2756
intro 26307
intro 26308
mp 397 2756 26309
intro 26310
dne 26311
spec 536 1 2756
= 1 21128
subst 26314 391 142 2756 21136
subst 17087 391 259 21137 26315
mp 260 26313 26316
intro 26317
mp 538 2756 26318
intro 26319
gen 26320
mp 394 26312 26321
intro 26322
dne 26323
mp 263 26306 26324
intro 26325
intro 26326
gen 26327
gen 26328
gen 26329
gen 26330
mp 403 26302 26331
intro 26332
= 377 183
imp 26334 89
all 26335
imp 26336 89
imp 26337 89
imp 375 26338
imp 26339 89
imp 26340 89
all 26341
imp 26342 89
imp 387 26343
all 26344
= 19110 0
imp 26346 89
all 26347
imp 26348 89
imp 26349 89
imp 19109 26350
imp 26351 89
imp 26352 89
all 26353
imp 26354 89
ind 387
+ 58 0
= 26357 0
imp 26358 89
all 26359
imp 26360 89
imp 26361 89
imp 308 26362
imp 26363 89
spec 26353 0 2756
mp 308 2756 24704
* 208 0
+ 26367 0
= 26368 0
spec 26359 0 2756
* 6 0
+ 26371 0
= 26372 1
mul0 208
law 26374
add0 26367
law 26376
subst 26373 26367 0 26375 26377
mp 26369 26370 26378
intro 26379
mp 26361 26366 26380
intro 26381
mp 26364 26365 26382
intro 26383
mp 26355 26356 26384
+ 643 5
= 26386 371
imp 26387 89
all 26388
imp 26389 89
imp 26390 89
imp 19125 26391
imp 26392 89
imp 26393 89
all 26394
imp 26395 89
mp 381 2756 2756
intro 26397
intro 26398
mp 383 2756 26399
intro 26400
dne 26401
+ 21168 5
= 26403 633
imp 26404 89
all 26405
imp 26406 89
imp 26407 89
imp 19140 26408
imp 26409 89
imp 26410 89
all 26411
imp 26412 89
= 6 371
imp 26414 89
= 9855 633
imp 26416 89
all 26417
imp 26418 89
+ 643 183
= 26420 371
imp 26421 89
all 26422
imp 26423 89
imp 26424 89
imp 26419 26425
imp 26426 89
spec 26411 6 2756
imp 11197 89
= 2227 5
imp 26430 89
all 26431
imp 26432 89
imp 26429 26433
imp 9039 26434
spec 225 6 2756
spec 26435 371 26436
mp 20356 26437 2756
mp 26415 26438 2756
mp 26419 2756 26439
+ 376 6
= 26441 183
spec 26422 1 2756
+ 640 183
= 26444 1
s 377
s 21158
= 26447 208
refl 26446
law 26449
subst 26448 377 17 2756 26450
addS 376 5
law 26452
subst 26445 26446 183 26451 26453
mp 26442 26443 26454
intro 26455
mp 26424 26440 26456
intro 26457
mp 26427 26428 26458
intro 26459
mp 26413 2756 26460
intro 26461
+ 643 0
= 26463 371
imp 26464 89
all 26465
imp 26466 89
imp 26467 89
imp 17038 26468
imp 26469 89
spec 26411 0 2756
spec 308 127 2756
mp 17038 2756 26472
* 371 208
+ 26474 0
= 26475 183
spec 26465 208 2756
+ 21578 0
= 26478 1
+ 376 371
= 21423 1
+ 64 1
+ 64 183
= 26482 26483
= 1 183
subst 26485 6 371 2756 11208
refl 371
law 26487
subst 919 371 6 26486 26488
+ 58 6
refl 26490
law 26491
subst 26484 6 371 26489 26492
subst 26481 26441 183 26454 26493
mulS 371 1
law 26495
add0 26474
law 26497
subst 26479 26474 26480 26496 26498
subst 26479 26480 183 26494 26499
mp 26476 26477 26500
intro 26501
mp 26467 26473 26502
intro 26503
mp 26470 26471 26504
intro 26505
mp 26413 2756 26506
intro 26507
mp 26415 26462 26508
intro 26509
dne 26510
mp 26413 2756 26511
intro 26512
gen 26513
mp 380 26402 26514
intro 26515
dne 26516
intro 26517
mp 383 2756 21314
intro 26519
dne 26520
mp 375 26518 26521
mp 26396 2756 26522
intro 26523
gen 26524
mp 386 2756 26525
intro 26526
dne 26527
intro 26528
gen 26529
mp 26345 26385 26530
gen 26531
mp 389 26333 26532
intro 26533
= 8 371
imp 26535 89
all 26536
imp 26537 89
imp 26538 356
imp 317 26539
all 26540
imp 26541 360
imp 26542 89
imp 26543 89
imp 317 26544
imp 26545 89
imp 26546 89
all 26547
imp 26548 89
imp 368 26549
all 26550
imp 1506 356
imp 317 26552
all 26553
imp 26554 215
imp 26555 89
imp 26556 89
imp 317 26557
imp 26558 89
imp 26559 89
all 26560
imp 26561 89
ind 368
imp 1506 1259
imp 317 26564
all 26565
imp 117 89
imp 26566 26567
imp 26568 89
imp 26569 89
imp 308 26570
imp 26571 89
spec 26560 208 2756
= 304 0
imp 26574 89
all 26575
imp 26576 89
spec 196 0 2756
spec 4533 1 4534
spec 4532 0 26579
mp 317 26580 2756
mp 1506 26581 2756
mp 26577 26578 26582
intro 26583
dne 26584
intro 26585
intro 26586
gen 26587
mp 26566 2756 26588
mp 117 26589 9019
intro 26590
mp 26569 26366 26591
intro 26592
mp 26572 26573 26593
intro 26594
mp 26562 26563 26595
= 8 633
imp 26597 89
all 26598
imp 26599 89
imp 26600 356
imp 317 26601
all 26602
imp 707 89
imp 26603 26604
imp 26605 89
imp 26606 89
imp 317 26607
imp 26608 89
imp 26609 89
all 26610
imp 26611 89
* 5 183
= 304 26613
imp 26614 89
all 26615
imp 26616 89
* 17 371
= 59 26618
imp 26619 89
all 26620
imp 26621 89
imp 26538 26622
imp 317 26623
all 26624
= 128 26613
imp 26626 89
all 26627
imp 26628 89
imp 26629 89
imp 26625 26630
imp 26631 89
imp 26632 89
imp 26617 26633
imp 26634 89
spec 26610 25917 2756
spec 323 6 12443
mp 317 26637 2756
spec 308 5 2756
mp 17393 26638 26639
mp 26617 2756 26640
imp 26485 89
= 70 163
imp 26643 89
all 26644
imp 26645 89
imp 1478 26646
spec 336 5 12101
spec 26647 183 26648
imp 436 488
imp 317 26650
spec 26651 1 2756
mp 317 26652 2756
spec 339 17 24029
spec 224 183 21675
mp 26538 26655 2756
mp 26642 26656 2756
mp 375 26654 26657
mp 352 26653 26658
mp 356 26649 26659
mp 26622 2756 26660
intro 26661
= 64 26613
spec 26620 5 2756
= 13486 26618
subst 2277 1 183 2756 3313
* 1 371
= 376 26667
spec 66 183 2756
spec 26668 5 26669
subst 26665 183 1 26666 26670
mp 26663 26664 26671
intro 26672
mp 26622 2756 26673
intro 26674
mp 26642 26662 26675
intro 26676
dne 26677
intro 26678
intro 26679
gen 26680
mp 26625 2756 26681
= 8 26613
imp 26683 89
all 26684
imp 26685 89
spec 18975 1 18976
spec 21820 25917 26687
mp 136 26688 2756
spec 347 1 2756
spec 346 6 26690
mp 17393 26691 26639
mp 26686 26689 26692
mp 26629 26682 26693
intro 26694
mp 26632 26641 26695
intro 26696
mp 26635 26636 26697
intro 26698
intro 26699
mp 136 2756 2756
intro 26701
intro 26702
mp 361 2756 26703
intro 26704
dne 26705
mp 136 26700 26706
intro 26707
mp 359 2756 2756
intro 26709
intro 26710
mp 361 2756 26711
intro 26712
dne 26713
mp 359 26708 26714
intro 26715
mp 362 2756 2756
intro 26717
intro 26718
mp 364 2756 26719
intro 26720
dne 26721
mp 362 26716 26722
intro 26723
mp 364 2756 20321
intro 26725
dne 26726
mp 317 26724 26727
intro 26728
mp 365 26729 2756
mp 26612 2756 26730
intro 26731
gen 26732
mp 367 2756 26733
intro 26734
dne 26735
intro 26736
gen 26737
mp 26551 26596 26738
gen 26739
mp 370 26534 26740
intro 26741
+ 14815 1
= 26743 69
imp 26744 89
all 26745
imp 26746 89
= 25 14815
imp 26748 89
all 26749
imp 26750 89
= 128 14802
imp 26752 89
all 26753
imp 26754 89
+ 14802 1
= 26756 5
imp 26757 89
all 26758
imp 26759 89
imp 26760 136
imp 26755 26761
spec 21821 14824 21822
spec 26762 59 26763
= 5 14824
spec 8244 14824 8245
= 1 14815
refl 14824
law 26768
subst 26767 14824 5 14947 26769
mp 26765 26766 26770
mp 26751 26764 26771
= 26756 163
imp 26773 89
all 26774
imp 26775 89
imp 317 26776
imp 14743 26777
= 162 1576
imp 26779 89
all 26780
imp 26781 89
imp 123 26782
imp 8928 26783
all 26784
= 16644 163
imp 26786 89
all 26787
imp 26788 89
imp 123 26789
imp 17082 26790
all 26791
all 26792
spec 172 5 2756
spec 26793 5 26794
spec 26785 51 26795
spec 26778 1 26796
mp 7882 26797 20350
mp 317 26798 2756
mp 26747 26772 26799
intro 26800
gen 26801
gen 26802
mp 348 26742 26803
intro 26804
+ 8859 1
= 26806 14306
imp 26807 89
all 26808
imp 26809 89
= 8800 18
imp 26811 89
all 26812
imp 26813 89
imp 26814 8434
all 26815
spec 181 5 2756
spec 26816 1 26817
spec 179 51 26818
= 184 14306
imp 26820 89
all 26821
imp 26822 89
= 26806 183
imp 26824 89
all 26825
imp 26826 89
+ 8864 1
= 26828 371
imp 26829 89
all 26830
imp 26831 89
= 26828 5
imp 26833 89
all 26834
imp 26835 89
imp 9039 26836
imp 26832 26837
+ 8784 1
= 26839 17
imp 26840 89
all 26841
imp 26842 89
= 26839 5
imp 26844 89
all 26845
imp 26846 89
imp 123 26847
imp 26843 26848
all 26849
spec 140 14306 2756
spec 26850 6 26851
spec 26838 14303 26852
= 14306 6
imp 24735 26836
spec 125 14306 2756
spec 26855 6 26856
subst 26485 6 14138 24746 11208
subst 24735 14138 6 26858 24733
mp 26854 26857 26859
mp 26827 26853 26860
= 7 14306
imp 26862 89
all 26863
imp 26864 89
imp 201 9039
imp 17095 26866
spec 10925 208 10926
spec 26867 14303 26868
mp 188 26869 2756
= 208 14303
spec 9048 14303 9049
subst 14307 14303 304 14305 14321
subst 9047 304 14303 26873 14323
mp 26871 26872 26874
mp 26865 26870 26875
mp 26823 26861 26876
mp 26810 26819 26877
intro 26878
gen 26879
gen 26880
mp 341 26805 26881
intro 26882
= 1578 421
imp 26884 89
all 26885
imp 26886 89
* 127 64
= 26888 69
spec 26885 64 2756
* 142 13052
= 26891 1
* 326 5
* 1576 17
= 26894 13486
refl 26893
law 26896
subst 26895 326 17 2756 26897
= 1 26894
spec 16020 1 16021
spec 13805 5 26900
subst 26899 26893 26888 26901 26897
subst 26892 26893 69 26898 26902
mp 26889 26890 26903
intro 26904
mp 26887 2756 26905
intro 26906
gen 26907
mp 329 2756 26908
intro 26909
dne 26910
intro 26911
gen 26912
gen 26913
gen 26914
mp 338 26883 26915
intro 26916
+ 24304 1
= 26918 69
imp 26919 89
all 26920
imp 26921 89
= 304 24304
imp 26923 89
all 26924
imp 26925 89
= 26918 5
imp 26927 89
all 26928
imp 26929 89
imp 26930 317
imp 26926 26931
spec 4533 24304 4534
spec 26932 59 26933
= 51 24304
= 51 1
imp 26936 317
spec 125 51 2756
spec 26937 24304 26938
= 1 24304
refl 24304
law 26941
subst 26940 24304 51 24319 26942
mp 26935 26939 26943
mp 26926 26934 26944
= 26918 163
imp 26946 89
all 26947
imp 26948 89
imp 317 26949
imp 565 26950
= 21868 1576
imp 26952 89
all 26953
imp 26954 89
imp 123 26955
imp 432 26956
all 26957
spec 21883 5 21884
spec 26958 51 26959
spec 26951 1 26960
mp 313 26961 2756
mp 317 26962 2756
mp 26922 26945 26963
intro 26964
intro 26965
gen 26966
gen 26967
mp 325 26917 26968
intro 26969
gen 17399
mp 309 26970 26971
intro 26972
= 51 240
imp 26974 89
all 26975
imp 26976 89
imp 26977 89
imp 238 26978
imp 26979 89
= 51 259
imp 26981 89
all 26982
imp 26983 89
imp 26984 89
imp 257 26985
imp 26986 89
s 15768
+ 26988 1
= 26989 273
imp 26990 89
all 26991
imp 26992 89
+ 278 15768
= 51 26994
imp 26995 89
all 26996
imp 26997 89
imp 26998 89
imp 26993 26999
imp 27000 89
imp 26987 27001
imp 251 27002
all 27003
all 27004
imp 26980 89
imp 27005 27006
imp 27007 89
imp 27008 89
imp 26980 27009
imp 27010 89
imp 27011 89
all 27012
imp 27013 89
spec 300 51 2756
s 24304
= 232 27016
imp 27017 89
all 27018
imp 27019 89
* 1 27016
+ 27021 51
= 51 27022
imp 27023 89
all 27024
imp 27025 89
imp 27026 89
imp 27020 27027
imp 27028 89
* 183 51
s 27030
= 7 27031
imp 27032 89
all 27033
imp 27034 89
* 1 27031
+ 27036 5
= 51 27037
imp 27038 89
all 27039
imp 27040 89
imp 27041 89
imp 27035 27042
imp 27043 89
s 13488
+ 27045 1
* 271 51
s 27047
= 27046 27048
imp 27049 89
all 27050
imp 27051 89
* 1 27048
+ 27053 13488
= 51 27054
imp 27055 89
all 27056
imp 27057 89
imp 27058 89
imp 27052 27059
imp 27060 89
imp 27044 27061
imp 251 27062
all 27063
all 27064
imp 27029 89
imp 27065 27066
imp 27067 89
imp 27068 89
imp 27029 27069
imp 27070 89
spec 27012 51 2756
+ 231 0
= 27073 27016
spec 27018 0 2756
= 27073 1
+ 51 51
= 1 27016
= 27016 1
= 1 27077
= 27077 1
s 10857
= 27082 208
refl 27082
law 27084
subst 27083 10857 51 10870 27085
addS 51 0
law 27087
subst 27081 27082 231 27086 27088
refl 27077
law 27090
subst 27080 27077 231 27089 27091
= 27016 208
refl 27016
law 27094
subst 27093 24304 51 24319 27095
subst 27079 231 27077 27092 27096
subst 27078 27016 27077 27097 27095
+ 27077 0
add0 27077
law 27100
= 27073 10884
refl 27073
law 27103
subst 27102 231 27077 27092 27104
subst 27076 27099 27077 27101 27105
subst 27076 27077 27016 27098 27106
mp 27074 27075 27107
intro 27108
mp 27020 2756 27109
* 0 27016
+ 27111 51
= 51 27112
spec 27024 0 2756
= 1 27112
= 27112 1
+ 0 51
spec 3 51 2756
= 27112 14303
= 27111 1
* 0 27077
spec 49 27077 2756
= 27111 48
refl 27111
law 27124
subst 27123 27016 27077 27097 27125
subst 27120 27121 0 27122 27126
refl 27112
law 27128
subst 27119 27111 0 27127 27129
subst 27116 27117 51 27118 27130
subst 27115 27112 51 27131 27129
mp 27113 27114 27132
intro 27133
mp 27026 27110 27134
intro 27135
mp 27029 2756 27136
mp 27065 2756 10938
mp 27029 27138 27136
intro 27139
mp 27068 27137 27140
intro 27141
mp 27071 27072 27142
intro 27143
mp 27014 27015 27144
intro 27145
gen 27146
mp 303 26973 27147
intro 27148
spec 10925 1 10926
spec 9041 5 27150
spec 10190 1 10191
mp 123 27152 2756
mp 202 27153 2756
mp 201 27151 27154
mp 219 27155 2756
mp 10907 10908 27156
intro 27157
dne 27158
intro 27159
intro 27160
gen 27161
gen 27162
mp 230 27149 27163
intro 27164
mp 207 26232 2756
= 634 127
imp 27167 89
all 27168
imp 27169 89
spec 27168 1 2756
+ 633 5
= 27172 1
= 1 148
refl 150
law 27175
subst 27174 150 17 2756 27176
subst 1414 17 150 27177 2942
= 27172 143
+ 51 8860
+ 127 208
+ 142 6
= 1 27182
= 27182 1
+ 142 14138
= 27185 1
+ 51 8799
= 27187 304
spec 9100 1 9101
refl 8775
law 27190
subst 27188 128 8860 27189 27191
spec 9108 1 9114
subst 27186 8775 27180 27192 27193
= 27182 143
refl 27181
law 27196
subst 27195 208 304 14323 27197
subst 27184 8774 27180 27194 27198
subst 27183 27181 27180 27199 27197
+ 8836 1
+ 8772 5
= 27202 1
+ 8772 1
= 27204 9107
spec 24195 127 24196
spec 27205 1 27206
subst 27203 8775 27180 27192 27207
= 27172 13
refl 737
law 27210
subst 27209 371 8836 23243 27211
subst 27173 27201 27180 27208 27212
subst 27173 27180 27181 27200 27213
subst 27179 208 5 19105 27214
subst 27173 150 17 27178 27215
mp 9032 27171 27216
intro 27217
mp 27170 2756 27218
intro 27219
gen 27220
mp 211 27166 27221
intro 27222
dne 27223
mp 9035 2756 27224
intro 27225
= 127 128
= 1 8868
refl 8233
law 27229
subst 27228 8233 17 8351 27230
subst 27227 0 1 17371 27231
subst 11285 25 5 2756 27232
mp 37 2756 27233
intro 27234
dne 27235
mp 9035 2756 27236
intro 27237
mp 207 27226 27238
intro 27239
dne 27240
mp 9035 2756 27241
intro 27242
gen 27243
mp 122 2756 27244
intro 27245
dne 27246
intro 27247
intro 27248
gen 27249
gen 27250
mp 226 27165 27251
intro 27252
imp 201 89
= 8 183
imp 27255 89
all 27256
imp 27257 89
imp 27254 27258
all 27259
imp 221 27260
all 27261
imp 112 89
imp 27263 1506
all 27264
ind 221
mp 112 2756 17303
intro 27267
dne 27268
intro 27269
gen 27270
mp 27265 27266 27271
= 25 371
imp 27273 89
all 27274
imp 27275 89
spec 189 17 9080
imp 26604 436
spec 27278 1 2756
imp 707 17062
spec 190 17 2756
spec 27280 1 27281
mp 136 27282 2756
subst 5918 208 5 19105 27283
mp 9035 2756 27284
intro 27285
mp 360 27279 27286
mp 352 27277 27287
subst 26600 208 5 19105 27288
mp 27276 2756 27289
intro 27290
gen 27291
mp 211 27166 27292
intro 27293
dne 27294
mp 27258 2756 27295
intro 27296
spec 112 6 2756
subst 26538 0 1 17371 27298
mp 27258 2756 27299
intro 27300
mp 207 27297 27301
intro 27302
dne 27303
intro 27304
gen 27305
intro 27306
gen 27307
mp 27262 27272 27308
mp 222 27253 27309
intro 27310
= 208 0
imp 27312 89
= 6 208
imp 27314 89
all 27315
imp 27316 89
imp 27313 27317
imp 213 27318
all 27319
imp 17350 89
= 0 208
imp 27322 89
all 27323
imp 27324 89
imp 27321 27325
ind 213
mp 17350 2756 15691
intro 27328
dne 27329
intro 27330
mp 27326 27327 27331
spec 27315 1 2756
mp 9046 27333 9052
intro 27334
intro 27335
intro 27336
gen 27337
mp 27320 27332 27338
mp 214 27311 27339
intro 27340
mp 201 27151 2756
spec 124 5 7889
subst 1434 5 1 2756 7081
mp 2277 27343 27344
mp 219 27342 27345
mp 10907 10908 27346
intro 27347
intro 27348
gen 27349
gen 27350
mp 205 27341 27351
intro 27352
nz 1
law 27354
+ 5 208
= 27356 8356
+ 1 6
= 27358 10884
= 6 0
imp 27359 27360
+ 1 183
= 27362 13
= 183 5
imp 27363 27364
all 27365
spec 46 208 2756
spec 27366 0 27367
spec 27361 5 27368
+ 17 6
= 27370 1
subst 24718 5 8356 8364 2756
+ 17 14138
= 27373 1
+ 17 304
= 27375 24727
spec 14164 51 14165
spec 27376 1 27377
subst 27374 23682 24715 24725 27378
= 27370 25
refl 27356
law 27381
subst 27380 208 304 14323 27382
subst 27371 23681 24715 27379 27383
subst 27371 24715 7 24751 27384
subst 27371 7 8356 27372 27385
mp 27357 27369 27386
mp 27312 27355 27387
mp 89 2756 27388
intro 27389
gen 27390
mp 194 2756 27391
intro 27392
dne 27393
intro 27394
gen 27395
mp 197 27353 27396
intro 27397
spec 17093 1 2756
+ 371 5
= 27400 208
= 1 150
refl 25
law 27403
subst 27402 25 5 2756 27404
subst 1434 5 25 27405 7081
= 27400 1
+ 51 42
s 25
s 150
= 1 27410
= 27410 1
+ 42 51
+ 16148 51
= 27414 1
+ 1 8834
spec 23683 17 23685
+ 1 8859
+ 5 8864
= 27419 8
refl 27418
law 27421
subst 27420 8859 8834 8863 27422
+ 16148 1
= 27424 14162
spec 22 17 22266
spec 27425 51 27426
subst 27415 27418 27416 27423 27427
subst 27415 27416 27408 27417 27428
s 42
= 1 27414
+ 42 0
s 27432
+ 16148 0
s 27434
= 27435 208
add0 42
law 27437
refl 27433
law 27439
subst 27436 27432 42 27438 27440
addS 42 0
law 27442
subst 27415 27433 27430 27441 27443
refl 27413
law 27445
subst 27431 27413 27430 27444 27446
= 27410 208
refl 27409
law 27449
subst 27448 25 42 18062 27450
subst 27412 27430 27413 27447 27451
subst 27412 27413 27408 27429 27452
subst 27411 27409 27408 27453 27450
+ 8836 5
= 27455 1
+ 51 150
= 27457 304
refl 24727
law 27459
subst 27458 25 42 18062 27460
= 27201 8775
spec 24195 17 24196
spec 27462 1 27463
subst 27456 24727 27408 27461 27464
= 27400 13
refl 184
law 27467
subst 27466 183 8834 8880 27468
subst 27407 24726 27408 27465 27469
subst 27407 27408 27409 27454 27470
subst 27401 25 5 27406 27471
mp 185 27399 27472
intro 27473
mp 17095 2756 27474
intro 27475
gen 27476
mp 122 2756 27477
intro 27478
dne 27479
intro 27480
gen 27481
gen 27482
mp 191 27398 27483
intro 27484
spec 145 1 2756
+ 128 5
= 27487 18
= 8800 128
= 8799 127
imp 27489 27490
= 19864 8
= 19863 5
imp 27492 27493
all 27494
spec 40 128 2756
spec 27495 17 27496
spec 27491 5 27497
+ 8799 17
= 27499 1
+ 1 16148
+ 148 5
= 1 27502
= 27502 1
+ 8762 5
= 27505 1
+ 5 8860
spec 32 127 22562
+ 17 8799
= 27509 25
refl 14162
law 27511
subst 27510 128 8860 27189 27512
+ 8762 1
+ 17 143
= 27514 27515
spec 14215 127 14216
spec 27516 1 27517
subst 27506 14162 27507 27513 27518
subst 27506 27507 27501 27508 27519
= 27502 13
refl 174
law 27522
subst 27521 150 16148 16218 27523
subst 27504 27424 27501 27520 27524
subst 27503 174 27501 27525 27523
+ 8860 5
+ 5 142
+ 27528 17
= 27529 1
+ 1 150
+ 5 148
= 27532 8
refl 27531
law 27534
subst 27533 150 16148 16218 27535
+ 27528 1
= 27537 8778
spec 22 127 22266
spec 27538 5 27539
subst 27530 27531 27501 27536 27540
= 27499 42
refl 27487
law 27543
subst 27542 128 8860 27189 27544
subst 27500 27527 27501 27541 27545
subst 27500 27501 174 27526 27546
subst 27500 174 18 2756 27547
mp 27488 27498 27548
mp 129 27486 27549
intro 27550
mp 147 2756 27551
intro 27552
gen 27553
mp 177 2756 27554
intro 27555
dne 27556
intro 27557
gen 27558
gen 27559
gen 27560
mp 182 27485 27561
intro 27562
+ 1754 1
= 27564 161
imp 27565 89
all 27566
imp 27567 89
+ 7617 1
= 27569 1754
imp 27570 89
all 27571
imp 27572 89
+ 13488 1578
+ 1754 27574
= 27575 161
spec 27571 27574 2756
+ 1819 64
+ 7617 27578
= 27579 1997
= 1 8943
refl 547
law 27582
subst 27581 547 142 2756 27583
subst 15287 142 547 27584 17213
* 8943 5
+ 1819 27586
+ 7617 27587
* 8943 1
= 27588 27589
= 1 8799
refl 128
law 27592
subst 27591 128 17 2756 27593
subst 1414 17 128 27594 2942
= 27588 1
+ 13488 869
+ 7113 27597
+ 64 27598
* 547 128
* 8943 8799
= 1 27601
= 27601 1
+ 5 267
* 27604 8860
+ 17 584
* 27606 27528
= 27607 1
+ 64 13488
+ 7113 869
+ 27609 27610
+ 13052 1819
+ 1900 1040
+ 27612 27613
= 27614 1
+ 13488 27610
+ 64 27616
+ 1819 27613
+ 13052 27618
= 27619 14084
+ 1819 13816
+ 1900 24180
= 27621 27622
spec 25160 7113 25161
spec 27623 869 27624
refl 27617
law 27626
subst 27620 27616 27598 27625 27627
+ 27612 1
+ 13052 24180
= 27629 27630
spec 14404 13488 14405
spec 27631 27610 27632
subst 27615 27617 27599 27628 27633
* 5 8860
* 267 8860
+ 27635 27636
* 17 27528
* 584 27528
+ 27638 27639
= 27640 1
+ 27609 27636
+ 27612 27639
= 27643 27629
= 27639 1
+ 1025 1754
+ 1778 7617
= 27647 1
+ 7113 1754
+ 1900 7617
= 27650 13816
refl 27649
law 27652
subst 27651 1754 869 16066 27653
+ 1 7617
= 27647 27655
refl 27646
law 27657
subst 27656 1025 7113 13510 27658
subst 27648 27649 27610 27654 27659
* 584 8
+ 1778 2386
= 27661 27662
spec 18769 1 18770
spec 27663 127 27664
subst 27645 27646 27610 27660 27665
refl 27642
law 27667
subst 27644 27636 27610 27666 27668
+ 1 27639
= 27640 27670
= 27638 1
+ 59 13488
+ 69 1819
= 27674 24998
refl 27673
law 27676
subst 27675 59 64 24240 27677
spec 22330 1 22331
spec 72 127 27679
subst 27672 27673 27609 27678 27680
refl 27637
law 27682
subst 27671 27635 27609 27681 27683
subst 27641 27642 27611 27669 27684
* 27606 1
+ 70 2386
= 27686 27687
* 150 1
+ 326 59
= 27689 27690
all 27691
spec 80 5 2756
spec 27692 267 27693
spec 27688 8860 27694
subst 27608 27637 27611 27685 27695
subst 27608 27611 27599 27634 27696
* 27604 128
* 27606 8799
= 27699 27686
refl 27698
law 27701
subst 27700 128 8860 27189 27702
* 1 8799
= 27601 27704
spec 14100 5 14101
refl 27600
law 27707
subst 27705 547 27604 27706 27708
subst 27603 27698 27605 27703 27709
subst 27603 27605 27599 27697 27710
subst 27602 27600 27599 27711 27708
+ 7113 13488
+ 64 27713
+ 869 27714
+ 1900 1819
+ 13052 27716
+ 1040 27717
= 27718 1
+ 869 27713
+ 64 27720
+ 1040 27716
+ 13052 27722
= 27723 14084
= 27722 1
+ 869 13488
+ 7113 27726
+ 1040 1819
+ 1900 27728
= 27729 13816
+ 1040 1
+ 1 1040
= 27731 27732
spec 15 869 2756
spec 27733 13488 27734
refl 27727
law 27736
subst 27730 27726 27597 27735 27737
+ 1040 13816
+ 1900 27731
= 27739 27740
+ 3608 8
+ 3608 1
+ 5 27743
= 27742 27744
all 27745
spec 34 869 2756
spec 27746 7113 27747
spec 27741 13488 27748
subst 27725 27727 27598 27738 27749
refl 27721
law 27751
subst 27724 27720 27598 27750 27752
+ 1040 14084
+ 13052 27731
= 27754 27755
spec 27746 64 27747
spec 27756 27713 27757
subst 27719 27721 27599 27753 27758
* 547 1
+ 13488 27760
+ 869 27761
+ 1040 27587
= 27763 27731
= 27587 1
+ 64 7113
+ 13488 27766
+ 13052 1900
+ 1819 27768
= 27769 1
+ 13488 7113
+ 64 27771
+ 1819 1900
+ 13052 27773
= 27774 14084
spec 24999 7113 25000
refl 27772
law 27777
subst 27775 27771 27713 27776 27778
+ 1819 14084
= 27780 27630
spec 25160 64 25161
spec 27781 7113 27782
subst 27770 27772 27714 27779 27783
= 27587 24180
= 27586 1
* 27604 1
* 27606 5
= 27788 1
+ 59 1025
+ 69 1778
= 27791 1
+ 64 1025
+ 13052 1778
= 27794 14084
refl 27793
law 27796
subst 27795 1025 7113 13510 27797
= 27791 18738
refl 27790
law 27800
subst 27799 59 64 24240 27801
subst 27792 27793 27766 27798 27802
spec 27688 1 27694
subst 27789 27790 27766 27803 27804
= 27586 64
refl 27760
law 27807
subst 27806 547 27604 27706 27808
subst 27786 27787 27766 27805 27809
refl 27761
law 27811
subst 27785 27760 27766 27810 27812
subst 27765 27767 27714 27784 27813
refl 27762
law 27815
subst 27764 27761 27714 27814 27816
+ 1 27587
= 27588 27818
+ 1754 27761
refl 27820
law 27821
subst 27819 1754 869 16066 27822
subst 27596 27762 27715 27817 27823
subst 27596 27715 27599 27759 27824
subst 27596 27599 27600 27712 27825
subst 27590 128 17 27595 27826
subst 27580 547 142 27585 27827
mp 27576 27577 27828
intro 27829
mp 27573 2756 27830
intro 27831
gen 27832
mp 131 2756 27833
intro 27834
dne 27835
mp 27568 2756 27836
intro 27837
gen 27838
mp 146 2756 27839
intro 27840
dne 27841
intro 27842
intro 27843
gen 27844
gen 27845
gen 27846
gen 27847
mp 173 27563 27848
intro 27849
+ 8764 1
= 27851 148
imp 27852 89
all 27853
imp 27854 89
+ 2310 1
= 27856 8764
imp 27857 89
all 27858
imp 27859 89
+ 8764 8
= 27861 148
spec 27858 8 2756
+ 2310 18
= 27864 8860
= 27864 8944
= 27864 1
+ 5 8769
+ 1 27868
+ 547 128
+ 8943 8799
= 1 27871
= 27871 1
+ 27604 8860
+ 27606 27528
= 27875 1
+ 1 8769
+ 5 27877
spec 32 8769 22562
+ 267 8860
+ 5 27880
+ 584 27528
+ 17 27882
= 27883 25
= 27882 1
+ 1 8764
+ 5 2310
= 27887 8
spec 14100 127 14101
refl 27886
law 27890
subst 27888 8764 8769 27889 27891
spec 14112 1 14113
spec 8851 127 27893
subst 27885 27886 27877 27892 27894
refl 27881
law 27896
subst 27884 27880 27877 27895 27897
+ 27606 1
= 27899 14107
spec 14215 267 14216
spec 27900 8860 27901
subst 27876 27881 27878 27898 27902
subst 27876 27878 27869 27879 27903
+ 27604 128
+ 27606 8799
= 27906 27899
refl 27905
law 27908
subst 27907 128 8860 27189 27909
+ 1 8799
= 27871 27911
refl 27870
law 27913
subst 27912 547 27604 27706 27914
subst 27873 27905 27874 27910 27915
subst 27873 27874 27869 27904 27916
subst 27872 27870 27869 27917 27914
+ 8769 13
+ 142 584
+ 27920 18446
= 27921 1
+ 1 27604
+ 127 27923
+ 5 27606
+ 142 27925
= 27926 1
+ 127 27604
+ 1 27928
+ 142 27606
+ 5 27930
= 27931 8
+ 142 25
= 27933 27515
spec 9112 5 9113
spec 27934 267 27935
refl 27929
law 27937
subst 27932 27928 27868 27936 27938
spec 8779 27604 22701
subst 27927 27929 27869 27939 27940
+ 267 13
+ 127 27942
+ 584 18446
+ 142 27944
= 27945 143
= 27944 1
+ 1 547
+ 5 8943
= 27949 8
refl 27948
law 27951
subst 27950 547 27604 27706 27952
spec 8851 5 27893
subst 27947 27948 27923 27953 27954
refl 27943
law 27956
subst 27946 27942 27923 27955 27957
+ 27920 1
+ 142 8849
= 27959 27960
= 18512 9109
all 27962
spec 23 127 2756
spec 27963 267 27964
spec 27961 13 27965
subst 27922 27943 27924 27958 27966
subst 27922 27924 27869 27941 27967
+ 8769 8
+ 27920 18
= 27970 27959
refl 27969
law 27972
subst 27971 8 13 3547 27973
+ 1 18
= 27864 27975
refl 27861
law 27977
subst 27976 8764 8769 27889 27978
subst 27867 27969 27919 27974 27979
subst 27867 27919 27869 27968 27980
subst 27867 27869 27870 27918 27981
subst 27866 128 17 27595 27982
subst 27865 547 142 27585 27983
mp 27862 27863 27984
intro 27985
mp 27860 2756 27986
intro 27987
gen 27988
mp 131 2756 27989
intro 27990
dne 27991
mp 27855 2756 27992
intro 27993
gen 27994
mp 146 2756 27995
intro 27996
dne 27997
intro 27998
intro 27999
gen 28000
gen 28001
gen 28002
gen 28003
mp 160 27850 28004
intro 28005
= 8777 17
spec 17080 8 2756
+ 267 18
= 28009 1
= 28009 13
= 1 19863
subst 28012 8799 127 2756 19993
subst 4023 127 8799 28013 7328
+ 1 27528
+ 19863 5
= 1 28016
= 28016 1
+ 20157 5
= 28019 1
+ 5 9099
spec 32 142 22562
+ 17 547
= 28023 25
spec 8790 1 8791
refl 8778
law 28026
subst 28024 143 9099 28025 28027
+ 20157 1
+ 17 8459
= 28029 28030
spec 14215 142 14216
spec 28031 1 28032
subst 28020 8778 28021 28028 28033
subst 28020 28021 28015 28022 28034
= 28016 13
spec 8790 5 8791
refl 8800
law 28038
subst 28036 8799 27528 28037 28039
subst 28018 27537 28015 28035 28040
subst 28017 8800 28015 28041 28039
+ 142 13
+ 267 18446
= 28044 1
+ 5 19863
= 28046 8
refl 27911
law 28048
subst 28047 8799 27528 28037 28049
spec 8852 1 8853
spec 9111 5 28051
subst 28045 27911 28015 28050 28052
= 28009 8459
refl 8777
law 28055
subst 28054 8 13 3547 28056
subst 28010 28043 28015 28053 28057
subst 28010 28015 8800 28042 28058
subst 28011 8799 127 28014 28059
subst 28010 128 17 27595 28060
mp 28007 28008 28061
intro 28062
mp 17082 2756 28063
intro 28064
gen 28065
mp 131 2756 28066
intro 28067
dne 28068
mp 8434 2756 28069
intro 28070
gen 28071
mp 131 2756 28072
intro 28073
dne 28074
intro 28075
intro 28076
gen 28077
gen 28078
gen 28079
mp 141 28006 28080
intro 28081
= 8356 1
spec 121 0 2756
= 8233 1
subst 28085 5 1 2756 8361
mp 28083 28084 28086
intro 28087
intro 28088
gen 28089
gen 28090
mp 126 28082 28091
intro 28092
= 14303 208
spec 115 51 2756
subst 1260 208 304 14323 9052
subst 14308 304 208 28096 14305
mp 28094 28095 28097
intro 28098
gen 28099
mp 118 28093 28100
intro 28101
spec 110 1 2756
mp 3 28103 16803
intro 28104
gen 28105
mp 113 28102 28106
intro 28107
= 10884 1
spec 105 0 2756
mp 28109 28110 14313
intro 28111
gen 28112
mp 108 28108 28113
intro 28114
* 1 0
= 28116 0
spec 100 0 2756
mul0 1
law 28119
mp 28117 28118 28120
intro 28121
gen 28122
mp 103 28115 28123
intro 28124
spec 95 1 2756
mp 56 28126 3549
intro 28127
gen 28128
mp 98 28125 28129
intro 28130
spec 90 51 2756
mp 53 28132 22373
intro 28133
gen 28134
mp 93 28131 28135
intro 28136
* 69 208
* 5 208
* 17 28139
= 28138 28140
imp 84 28141
all 28142
* 59 0
* 5 28116
= 28144 28145
ind 84
* 69 0
= 28148 1
= 7818 70
= 1 3352
refl 28116
law 28152
subst 28151 28116 0 28120 28153
refl 3352
law 28155
subst 28150 0 28116 28154 28156
= 1 7818
subst 28158 3352 0 14926 28156
subst 15682 3352 28145 28157 28159
mul0 59
law 28161
subst 28149 0 28145 28160 28162
mp 28146 28147 28163
* 421 6
= 28165 1
+ 82 69
* 421 5
+ 28168 421
= 28169 1
+ 83 69
+ 25401 421
= 28172 1
+ 59 5
* 17 28174
+ 69 17
* 127 28176
= 28177 326
* 17 6
= 1 28179
mulS 5 1
law 28181
refl 28139
law 28183
subst 28180 28139 28174 28182 28184
refl 28175
law 28186
subst 28178 28174 28139 28185 28187
= 1 28177
* 127 1399
+ 25401 326
= 28190 28191
spec 13823 59 13824
spec 28192 5 28193
subst 28189 28175 28171 28194 28187
subst 28173 28175 28140 28188 28195
= 28169 24528
refl 28167
law 28198
subst 28197 82 83 2756 28199
subst 28170 28171 28140 28196 28200
mulS 69 1
law 28202
subst 28166 28167 28140 28201 28203
intro 28204
gen 28205
mp 28143 28164 28206
gen 28207
gen 28208
mp 87 28137 28209
intro 28210
* 2339 5
= 28212 1
* 1 18
* 5 2339
= 28215 1
+ 13486 64
+ 13488 13052
= 28218 1
+ 70 64
+ 163 13052
= 28221 16548
spec 66 1 2756
spec 65 5 28223
refl 28220
law 28225
subst 28222 64 59 28224 28226
= 28218 14490
spec 65 17 28223
refl 28217
law 28230
subst 28228 13486 70 28229 28231
subst 28219 28220 77 28227 28232
* 5 128
+ 13488 59
= 28234 28235
spec 73 17 14234
spec 28236 5 28237
subst 28216 28217 77 28233 28238
* 2339 1
* 1 2339
= 28240 28241
spec 66 18 2756
spec 28242 1 28243
subst 28213 28214 77 28239 28244
gen 28245
gen 28246
gen 28247
mp 81 28211 28248
intro 28249
* 17 27356
* 17 208
+ 69 28252
= 28251 28253
imp 72 28254
all 28255
* 5 10884
+ 59 3352
= 28257 28258
ind 72
* 17 8356
= 28261 1
= 69 1
+ 59 0
+ 69 0
= 28265 1399
refl 28264
law 28267
subst 28266 0 3352 28159 28268
= 1 28265
add0 59
law 28271
subst 28270 28264 59 28272 28268
subst 28263 28264 28258 28269 28273
= 28261 70
refl 28257
law 28276
subst 28275 10884 1 14313 28277
subst 28262 59 28258 28274 28278
mp 28259 28260 28279
* 127 27370
= 28281 1
* 17 9
s 18
* 127 28284
= 28285 1
+ 68 17
* 127 18
+ 28288 127
= 28289 1
+ 71 17
+ 421 163
+ 28292 127
= 28293 1
+ 70 17
+ 69 28295
+ 163 127
+ 421 28297
= 28298 1637
* 127 6
= 1 28300
mulS 17 1
law 28302
refl 28252
law 28304
subst 28301 28252 28295 28303 28305
refl 28296
law 28307
subst 28299 28295 28252 28306 28308
+ 28292 1
+ 421 16548
= 28310 28311
+ 16858 1
+ 1668 8
= 28313 28314
all 28315
spec 23 69 2756
spec 28316 70 28317
spec 28312 17 28318
subst 28294 28296 28253 28309 28319
= 28289 8860
refl 28287
law 28322
subst 28321 68 71 2756 28323
subst 28290 28291 28253 28320 28324
mulS 17 8
law 28326
subst 28286 28287 28253 28325 28327
= 28281 326
addS 5 1
law 28330
refl 28251
law 28332
subst 28329 27356 9 28331 28333
subst 28282 28283 28253 28328 28334
intro 28335
gen 28336
mp 28256 28280 28337
gen 28338
gen 28339
mp 75 28250 28340
intro 28341
= 28139 14439
imp 65 28343
all 28344
= 28116 48
ind 65
= 3352 1
subst 18942 48 0 18941 18944
subst 28348 0 48 28349 28120
mp 28346 28347 28350
= 28179 1
= 28176 1
= 1 14054
spec 62 1 2756
spec 61 5 28355
subst 28354 14439 14465 28356 14500
= 28176 42
refl 28174
law 28359
subst 28358 59 64 2756 28360
subst 28353 14465 14439 28357 28361
subst 28352 28174 14439 28362 28182
intro 28363
gen 28364
mp 28345 28351 28365
gen 28366
mp 67 28342 28367
intro 28368
* 6 208
+ 28139 208
= 28370 28371
imp 61 28372
all 28373
+ 28116 0
= 26367 28375
ind 61
= 26371 1
+ 3352 0
= 1 28379
add0 28116
law 28381
refl 28375
law 28383
subst 28380 28375 28116 28382 28384
subst 15682 28116 28375 28385 28154
subst 28378 0 28375 28386 26375
mp 28376 28377 28387
* 183 6
= 28389 1
+ 17108 183
= 28391 1
+ 60 6
+ 69 5
+ 28394 183
= 28395 1
+ 60 5
s 28397
+ 28394 17
s 28399
= 28400 1
+ 28174 1
s 28402
+ 28176 5
s 28404
= 28405 1
+ 28174 208
+ 28176 6
= 28408 27358
refl 28407
law 28410
subst 28409 28174 28139 28185 28411
= 1 28408
addS 28174 1
law 28414
subst 28413 28407 28403 28415 28411
subst 28406 28407 28371 28412 28416
= 28400 208
+ 28394 1
+ 1399 5
= 28419 28420
+ 517 1
+ 1637 5
= 28422 28423
all 28424
spec 29 59 2756
spec 28425 1 28426
spec 28421 5 28427
refl 28398
law 28429
subst 28418 28397 28402 28428 28430
subst 28401 28403 28371 28417 28431
addS 60 5
law 28433
subst 28396 28398 28371 28432 28434
= 28391 27362
subst 28436 58 60 2756 26492
subst 28392 28393 28371 28435 28437
mulS 6 1
law 28439
subst 28390 26490 28371 28438 28440
intro 28441
gen 28442
mp 28374 28388 28443
gen 28444
mp 63 28369 28445
intro 28446
* 51 208
= 28448 208
imp 56 28449
all 28450
= 10784 0
ind 56
mp 28452 28453 10864
* 51 6
= 28455 1
+ 55 51
+ 233 51
= 28458 1
+ 55 0
s 28460
+ 233 0
s 28462
= 28463 1
s 55
= 234 208
refl 28465
law 28467
subst 28466 55 1 2756 28468
= 28463 208
add0 55
law 28471
refl 28461
law 28473
subst 28470 28460 55 28472 28474
subst 28464 28465 208 28469 28475
addS 55 0
law 28477
subst 28459 28461 208 28476 28478
mulS 51 1
law 28480
subst 28456 28457 208 28479 28481
intro 28482
gen 28483
mp 28451 28454 28484
mp 57 28447 28485
intro 28486
= 14824 1
+ 28116 1
+ 3352 5
= 28490 1
= 28490 13
refl 28489
law 28493
subst 28492 28116 0 28120 28494
subst 28491 2 1 16803 28495
mulS 1 0
law 28497
subst 28488 28489 1 28496 28498
gen 28499
mp 54 28487 28500
intro 28501
* 0 208
= 28503 0
imp 49 28504
all 28505
= 3403 0
ind 49
mul0 0
law 28509
mp 28507 28508 28510
* 0 6
= 28512 1
+ 48 0
+ 16806 0
= 28515 1
add0 48
law 28517
subst 28516 48 0 2756 28518
mulS 0 1
law 28520
subst 28513 28514 0 28519 28521
intro 28522
gen 28523
mp 28506 28511 28524
mp 50 28502 28525
intro 28526
= 128 25
imp 28528 11126
= 143 8
imp 28530 16873
all 28531
spec 40 17 2756
spec 28532 5 28533
spec 28529 1 28534
= 150 1
= 16148 1
spec 14 5 14304
subst 28537 13 8 28538 2756
subst 28536 42 8 28539 18062
mp 36 28535 28540
intro 28541
gen 28542
gen 28543
gen 28544
mp 47 28527 28545
intro 28546
+ 17 208
= 28548 27356
imp 28549 37
imp 38 28550
all 28551
= 8356 10884
imp 28553 119
ind 38
subst 28085 10884 1 14313 2756
subst 1684 8356 1 28556 8364
intro 28557
mp 28554 28555 28558
= 27409 9
inj 25 8
law 28561
+ 127 6
= 28563 1
subst 28564 27356 9 28331 2756
= 1 28563
addS 17 1
law 28567
refl 28548
law 28569
subst 28566 28548 27409 28568 28570
subst 27412 28548 9 28565 28571
mp 28560 28562 28572
mp 36 2756 28573
intro 28574
intro 28575
gen 28576
mp 28552 28559 28577
gen 28578
gen 28579
mp 41 28547 28580
intro 28581
+ 127 18
= 28583 1
+ 2339 5
= 28585 1
+ 18446 1
+ 9089 1
= 28588 22956
spec 14215 17 14216
spec 28589 1 28590
= 28585 13
spec 8861 5 8862
refl 19
law 28594
subst 28592 18 18446 28593 28595
subst 28586 28587 31 28591 28596
= 1 28585
+ 2339 1
= 28599 22955
spec 8802 5 8803
spec 28600 1 28601
subst 28598 19 20 28602 28595
subst 28584 19 31 28597 28603
gen 28604
gen 28605
gen 28606
mp 35 28582 28607
intro 28608
+ 17 13
+ 150 17
= 1 28611
spec 8802 1 8803
spec 14214 5 28613
refl 26
law 28615
subst 28612 26 28610 28614 28616
= 28583 128
refl 20
law 28619
subst 28618 8 13 3547 28620
subst 28584 28610 26 28617 28621
subst 28586 20 26 28622 28602
gen 28623
gen 28624
gen 28625
mp 30 28609 28626
intro 28627
+ 18 208
+ 17 27356
= 28629 28630
imp 21 28631
all 28632
+ 8 0
+ 5 10884
= 28634 28635
ind 21
+ 18 0
= 28638 1
= 18 25
refl 10884
law 28641
subst 8357 10884 1 14313 28642
refl 8
law 28644
subst 28640 1 10884 28643 28645
add0 8
law 28647
subst 28639 8 28635 28646 28648
mp 28636 28637 28649
+ 2339 6
= 28651 1
s 19
s 28585
= 28654 1
s 20
s 28583
= 28657 1
+ 17 9
+ 127 28284
= 28660 128
= 1 27370
subst 28662 27356 9 28331 27382
refl 28659
law 28664
subst 28661 9 27356 28663 28665
= 1 28660
addS 17 8
law 28668
subst 28667 28659 28656 28669 28665
subst 28658 28659 28630 28666 28670
= 28654 208
refl 28653
law 28673
subst 28672 19 20 2756 28674
subst 28655 28656 28630 28671 28675
addS 18 1
law 28677
subst 28652 28653 28630 28676 28678
intro 28679
gen 28680
mp 28633 28650 28681
gen 28682
gen 28683
mp 24 28628 28684
intro 28685
= 27356 24710
imp 14 28687
all 28688
= 10884 2
ind 14
= 1 7915
refl 2
law 28693
subst 28692 2 1 16803 28694
subst 28083 1 2 28695 14313
mp 28690 28691 28696
= 28284 1
s 13
= 1 24713
spec 11 1 2756
spec 10 5 28701
subst 28700 24710 28699 28702 24757
= 28284 208
refl 9
law 28705
subst 28704 8 13 2756 28706
subst 28698 28699 24710 28703 28707
subst 27371 9 24710 28708 28331
intro 28709
gen 28710
mp 28689 28697 28711
gen 28712
mp 16 28686 28713
intro 28714
+ 6 208
s 27356
= 28716 28717
imp 10 28718
all 28719
+ 208 0
= 28721 14309
ind 10
+ 6 0
= 28724 1
subst 27314 1 10884 28643 9052
add0 208
law 28727
subst 28725 208 14309 28726 28728
mp 28722 28723 28729
+ 183 6
= 28731 1
s 7
s 24716
= 28734 1
s 9
s 28284
= 28737 208
refl 28736
law 28739
subst 28738 9 27356 28663 28740
= 28734 208
refl 28733
law 28743
subst 28742 7 9 2756 28744
subst 28735 28736 28717 28741 28745
addS 6 1
law 28747
subst 28732 28733 28717 28746 28748
intro 28749
gen 28750
mp 28720 28730 28751
gen 28752
mp 12 28715 28753
intro 28754
+ 0 208
= 28756 208
imp 3 28757
all 28758
= 10881 0
ind 3
mp 28760 28761 10883
+ 0 6
= 28763 1
s 2
s 7915
= 28766 208
refl 28765
law 28768
subst 28767 2 1 2756 28769
addS 0 1
law 28771
subst 28764 28765 208 28770 28772
intro 28773
gen 28774
mp 28759 28762 28775
mp 4 28755 28776"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ n0)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = (Nat.succ n0)) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = (Nat.succ n0))))) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n4) = (Nat.succ n0)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ n0))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ n0)))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n1)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ n0))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ n0)))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (n2 * n0)) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n4)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n4))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n3 * n7)) = ((Nat.succ 0) + (n3 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, ((((n2 * n0) * n6) = n5) → False)) → False)) → ((((∀ n6 : Nat, ((((n2 * n0) * n6) = n5) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n4)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n4))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n3 * n7)) = ((Nat.succ 0) + (n3 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → False)) → False) → False)) → False))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n2 * n5) = n4) → False)) → False)) → ((((∀ n5 : Nat, (((n2 * n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (n4 = (Nat.succ 0))))) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n2) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = (n3 + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))) → ((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ n0)) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = (Nat.succ n0)) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = (Nat.succ n0))))) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ n0))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ n0)))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n1)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ n0))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ n0)))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n3) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n3) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n3) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ (n2 * n0)) + n6) = (Nat.succ ((Nat.succ n3) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n3) * n5))) + (n2 * n0))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((n3 + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False) → (n5 = (Nat.succ 0))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ n0)) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = (Nat.succ n0)) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = (Nat.succ n0))))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n3) = (Nat.succ n0)) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ n0))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ n0)))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n2) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n4) + (n2 * n5)) = ((Nat.succ 0) + (n2 * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, ((((n5 * n6) + (n2 * n7)) = ((Nat.succ 0) + (n2 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n7) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n3)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n7) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n9 : Nat, (((∀ n10 : Nat, (((n8 + (n2 * n9)) = (n5 + (n2 * n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ n0))) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = (Nat.succ n0))) → (((n4 = (Nat.succ 0)) → False) → (n4 = (Nat.succ n0)))))) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n4) = (Nat.succ n0))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ n0))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ n0)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n1))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ n0))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ n0)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n3)))))))) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (n2 * n0))) ∧ (∀ n5 : Nat, (((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n4)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n4))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n3 * n7)) = ((Nat.succ 0) + (n3 * n8))))))) → (∃ n6 : Nat, (((n2 * n0) * n6) = n5))) ∧ ((∃ n6 : Nat, (((n2 * n0) * n6) = n5)) → (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n4)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n4))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n3 * n7)) = ((Nat.succ 0) + (n3 * n8)))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)))))))) → (((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) ∧ (∀ n4 : Nat, (((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))))) → (∃ n5 : Nat, ((n2 * n5) = n4))) ∧ ((∃ n5 : Nat, ((n2 * n5) = n4)) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))))))))) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) → ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n3)) → (n4 = (Nat.succ 0))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n2)) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = (n3 + (n0 * n7)))))))))))))))))) → ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ n0))) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = (Nat.succ n0))) → (((n1 = (Nat.succ 0)) → False) → (n1 = (Nat.succ n0)))))) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ n0))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ n0)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n1))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ n0))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ n0)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n3)))))))) → (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n3)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n3)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n3)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ (n2 * n0)) + n6) = (Nat.succ ((Nat.succ n3) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n3) * n5))) + (n2 * n0)))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))))) → ((∃ n5 : Nat, ((n3 + n5) = n2)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n4)) → (n5 = (Nat.succ 0))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ n0))) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = (Nat.succ n0))) → (((n3 = (Nat.succ 0)) → False) → (n3 = (Nat.succ n0)))))) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n3) = (Nat.succ n0))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ n0))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ n0)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n3) + n5) = n2)) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n3 * n4) + (n2 * n5)) = ((Nat.succ 0) + (n2 * n6))))))) ∧ (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) ∧ ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) ∧ (∃ n7 : Nat, (∃ n8 : Nat, (((n5 * n6) + (n2 * n7)) = ((Nat.succ 0) + (n2 * n8))))))) → (∃ n7 : Nat, (∃ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n7)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n3)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n3))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n7) * n10))) + n8)))))))) ∧ (∃ n9 : Nat, (∃ n10 : Nat, ((n8 + (n2 * n9)) = (n5 + (n2 * n10))))))))))))))))))))))))) :=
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
