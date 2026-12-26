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
v n1
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
s 12
+ 22 2
v n6
= 23 24
imp 25 8
all 26
imp 27 8
s 4
+ 29 2
v n3
* 22 31
s 32
= 30 33
imp 34 8
all 35
imp 36 8
v n4
* 2 33
+ 39 4
= 38 40
imp 41 8
all 42
imp 43 8
imp 44 8
imp 37 45
imp 46 8
* 4 2
v n7
= 48 49
imp 50 8
all 51
imp 52 8
= 48 31
imp 54 8
all 55
imp 56 8
= 2 1
imp 57 58
imp 53 59
all 60
s 29
+ 62 2
s 22
* 64 31
s 65
= 63 66
imp 67 8
all 68
imp 69 8
* 2 66
+ 71 29
= 38 72
imp 73 8
all 74
imp 75 8
imp 76 8
imp 70 77
imp 78 8
imp 61 79
imp 61 8
= 30 66
imp 82 8
all 83
imp 84 8
+ 71 4
= 38 86
imp 87 8
all 88
imp 89 8
imp 90 8
imp 85 91
imp 92 8
imp 81 93
imp 94 8
imp 80 95
imp 96 8
imp 47 97
imp 28 98
all 99
all 100
s 31
+ 102 2
s 38
* 104 4
s 105
= 103 106
imp 107 8
all 108
imp 109 8
* 2 106
+ 111 31
= 12 112
imp 113 8
all 114
imp 115 8
imp 116 8
imp 110 117
imp 118 8
imp 119 8
imp 101 120
imp 121 8
imp 122 8
imp 21 123
imp 124 8
imp 125 8
all 126
imp 127 8
imp 128 8
all 129
imp 130 8
v n5
* 132 49
= 23 133
imp 134 8
all 135
imp 136 8
v n8
= 48 138
imp 139 8
all 140
imp 141 8
imp 142 59
all 143
imp 144 79
imp 144 8
imp 146 93
imp 147 8
imp 145 148
imp 149 8
imp 47 150
imp 137 151
all 152
all 153
* 31 38
s 155
+ 156 2
* 31 132
s 158
* 159 4
s 160
= 157 161
imp 162 8
all 163
imp 164 8
* 2 161
+ 166 155
= 12 167
imp 168 8
all 169
imp 170 8
imp 171 8
imp 165 172
imp 173 8
imp 174 8
imp 154 175
imp 176 8
imp 177 8
imp 21 178
imp 179 8
imp 180 8
all 181
imp 182 8
imp 183 8
all 184
imp 185 8
all 186
imp 131 187
all 188
all 189"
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
+ 51 1
* 51 5
s 222
= 221 223
imp 224 89
all 225
imp 226 89
* 1 223
+ 228 0
= 17 229
imp 230 89
all 231
imp 232 89
imp 233 89
imp 227 234
imp 235 89
= 174 0
imp 237 89
all 238
imp 239 89
* 173 117
s 241
= 7 242
imp 243 89
all 244
imp 245 89
* 1 242
+ 247 5
= 132 248
imp 249 89
all 250
imp 251 89
imp 252 89
imp 246 253
imp 254 89
v n6
= 59 256
imp 257 89
all 258
imp 259 89
= 59 117
imp 261 89
all 262
imp 263 89
= 1 51
imp 264 265
imp 260 266
all 267
s 6
+ 269 1
s 173
* 271 117
s 272
= 270 273
imp 274 89
all 275
imp 276 89
* 1 273
+ 278 6
= 132 279
imp 280 89
all 281
imp 282 89
imp 283 89
imp 277 284
imp 285 89
imp 268 286
imp 268 89
= 7 273
imp 289 89
all 290
imp 291 89
+ 278 5
= 132 293
imp 294 89
all 295
imp 296 89
imp 297 89
imp 292 298
imp 299 89
imp 288 300
imp 301 89
imp 287 302
imp 303 89
imp 255 304
imp 240 305
all 306
all 307
imp 236 89
imp 308 309
imp 310 89
imp 311 89
imp 236 312
imp 313 89
imp 314 89
all 315
imp 316 89
imp 317 89
all 318
imp 319 89
all 320
= 7 17
imp 322 89
all 323
imp 324 89
imp 205 325
all 326
all 327
s 132
+ 329 1
v n5
s 331
= 330 332
imp 333 89
all 334
imp 335 89
* 329 5
+ 337 117
= 338 331
* 329 1
+ 340 17
= 341 331
imp 342 209
imp 339 343
imp 336 344
all 345
all 346
all 347
all 348
all 349
all 350
s 117
= 174 352
imp 353 89
all 354
imp 355 89
* 352 1
+ 357 17
= 358 132
imp 359 89
all 360
imp 361 89
imp 362 89
imp 356 363
imp 364 89
= 7 352
imp 366 89
all 367
imp 368 89
+ 357 5
= 370 132
imp 371 89
all 372
imp 373 89
imp 374 89
imp 369 375
imp 376 89
imp 377 109
imp 365 378
all 379
all 380
all 381
all 382
* 242 1
+ 384 5
= 385 132
imp 386 89
all 387
imp 388 89
imp 389 89
imp 246 390
imp 391 89
imp 255 392
all 393
all 394
all 395
all 396
* 352 132
s 398
= 174 399
imp 400 89
all 401
imp 402 89
* 1 399
+ 404 17
= 331 405
imp 406 89
all 407
imp 408 89
imp 409 89
imp 403 410
imp 411 89
= 7 399
imp 413 89
all 414
imp 415 89
+ 404 5
= 331 417
imp 418 89
all 419
imp 420 89
imp 421 89
imp 416 422
imp 423 89
imp 424 109
imp 412 425
all 426
all 427
all 428
all 429
all 430
v n7
= 59 432
imp 433 89
all 434
imp 435 89
imp 436 266
all 437
imp 438 286
imp 438 89
imp 440 300
imp 441 89
imp 439 442
imp 443 89
imp 255 444
imp 240 445
all 446
all 447
+ 352 1
= 449 223
imp 450 89
all 451
imp 452 89
+ 228 117
= 17 454
imp 455 89
all 456
imp 457 89
imp 458 89
imp 453 459
imp 460 89
imp 461 89
imp 448 462
imp 463 89
imp 464 89
imp 236 465
imp 466 89
imp 467 89
all 468
imp 469 89
imp 470 89
all 471
imp 472 89
imp 473 196
all 474
all 475
= 221 6
imp 477 89
all 478
imp 479 89
all 480
= 370 17
imp 482 89
all 483
imp 484 89
imp 485 89
imp 369 486
imp 487 89
imp 488 89
all 489
imp 490 89
all 491
all 492
imp 392 255
all 494
all 495
all 496
all 497
imp 255 89
all 499
imp 500 89
all 501
all 502
all 503
s 256
= 174 505
imp 506 89
all 507
imp 508 89
v n8
= 59 510
imp 511 89
all 512
imp 513 89
imp 514 266
all 515
imp 516 286
imp 516 89
imp 518 300
imp 519 89
imp 517 520
imp 521 89
imp 255 522
imp 509 523
all 524
all 525
s 329
* 527 5
s 528
= 449 529
imp 530 89
all 531
imp 532 89
* 1 529
+ 534 117
= 17 535
imp 536 89
all 537
imp 538 89
imp 539 89
imp 533 540
imp 541 89
imp 542 89
imp 526 543
imp 544 89
imp 545 89
imp 236 546
imp 547 89
imp 548 89
all 549
imp 550 89
imp 551 89
all 552
imp 553 89
= 174 432
imp 555 89
all 556
imp 557 89
v n9
= 59 559
imp 560 89
all 561
imp 562 89
imp 563 266
all 564
imp 565 286
imp 565 89
imp 567 300
imp 568 89
imp 566 569
imp 570 89
imp 255 571
imp 558 572
all 573
all 574
* 332 5
s 576
= 449 577
imp 578 89
all 579
imp 580 89
* 1 577
+ 582 117
= 17 583
imp 584 89
all 585
imp 586 89
imp 587 89
imp 581 588
imp 589 89
imp 590 89
imp 575 591
imp 592 89
imp 593 89
imp 236 594
imp 595 89
imp 596 89
all 597
imp 598 89
imp 599 89
all 600
imp 601 89
= 59 331
imp 603 89
all 604
imp 605 89
= 59 132
imp 607 89
all 608
imp 609 89
imp 610 265
imp 606 611
all 612
imp 613 199
imp 613 89
imp 615 109
imp 616 89
imp 614 617
imp 618 89
imp 619 89
imp 602 620
imp 621 89
imp 622 89
all 623
imp 624 89
imp 554 625
all 626
all 627
all 628
= 330 577
imp 630 89
all 631
imp 632 89
+ 582 132
= 17 634
imp 635 89
all 636
imp 637 89
imp 638 89
imp 633 639
imp 640 89
imp 641 89
imp 575 642
imp 643 89
imp 644 89
imp 236 645
imp 646 89
imp 647 89
all 648
imp 649 89
imp 650 89
all 651
imp 652 89
imp 602 109
imp 653 654
all 655
all 656
all 657
all 658
= 221 17
imp 660 89
all 661
imp 662 89
= 221 5
imp 664 89
all 665
imp 666 89
= 221 69
imp 668 89
all 669
imp 670 89
imp 667 671
imp 663 672
all 673
all 674
* 117 1
= 676 17
imp 677 89
all 678
imp 679 89
= 676 69
imp 681 89
all 682
imp 683 89
imp 680 684
all 685
all 686
all 687
imp 178 113
all 689
all 690
= 25 69
imp 692 89
all 693
imp 694 89
imp 667 695
all 696
all 697
= 8 117
imp 699 89
all 700
imp 701 89
= 59 17
imp 703 89
all 704
imp 705 89
imp 702 706
imp 667 707
all 708
imp 126 89
imp 709 710
imp 711 89
imp 712 89
imp 667 713
imp 714 89
imp 715 89
all 716
imp 717 89
all 718
all 719
imp 667 202
all 721
* 5 5
* 5 723
s 724
= 58 725
imp 726 89
all 727
imp 728 89
imp 667 729
all 730
* 117 17
* 732 59
* 153 70
= 733 734
all 735
all 736
all 737
all 738
= 221 132
imp 740 89
all 741
imp 742 89
= 8 132
imp 744 89
all 745
imp 746 89
imp 747 606
imp 667 748
all 749
= 25 117
imp 751 89
all 752
imp 753 89
* 173 331
s 755
* 756 5
* 352 331
s 758
* 759 1
s 760
= 757 761
imp 762 89
all 763
imp 764 89
imp 765 89
all 766
imp 767 89
imp 325 768
imp 754 769
imp 750 770
imp 743 771
all 772
all 773
all 774
all 775
s 70
* 5 777
+ 778 1
* 17 779
s 780
s 69
* 782 777
= 781 783
all 784
all 785
all 786
imp 209 264
imp 667 788
all 789
= 7 117
imp 791 89
all 792
imp 793 89
* 6 132
s 795
* 796 1
* 399 17
s 798
= 797 799
imp 800 89
all 801
imp 802 89
imp 794 803
all 804
imp 805 89
all 806
imp 807 89
imp 790 808
imp 663 809
all 810
all 811
s 357
+ 732 5
* 813 814
+ 17 815
* 1 814
+ 817 17
* 818 352
+ 819 5
= 816 820
all 821
all 822
all 823
all 824
* 399 1
= 826 5
imp 827 89
all 828
imp 829 89
+ 331 5
= 831 405
imp 832 89
all 833
imp 834 89
imp 835 89
imp 403 836
imp 837 89
imp 830 838
imp 412 839
all 840
all 841
all 842
all 843
all 844
= 221 117
imp 846 89
all 847
imp 848 89
imp 702 610
imp 667 850
all 851
= 5 405
imp 853 89
all 854
imp 855 89
imp 856 89
imp 403 857
imp 858 89
= 174 331
imp 860 89
all 861
imp 862 89
* 173 256
s 864
= 7 865
imp 866 89
all 867
imp 868 89
* 1 865
+ 870 5
= 432 871
imp 872 89
all 873
imp 874 89
imp 875 89
imp 869 876
imp 877 89
= 117 871
imp 879 89
all 880
imp 881 89
imp 882 89
imp 869 883
imp 884 89
imp 878 885
imp 863 886
all 887
all 888
imp 889 89
imp 859 890
imp 891 89
imp 892 89
all 893
imp 894 89
imp 702 895
imp 852 896
imp 849 897
all 898
all 899
all 900
all 901
imp 255 747
all 903
all 904
all 905
all 906
= 133 5
imp 908 89
all 909
imp 910 89
* 173 132
s 912
= 7 913
imp 914 89
all 915
imp 916 89
* 1 913
+ 918 5
= 117 919
imp 920 89
all 921
imp 922 89
imp 923 89
imp 917 924
imp 925 89
imp 878 926
imp 863 927
all 928
all 929
imp 930 89
all 931
imp 932 89
imp 911 933
imp 709 934
imp 667 935
all 936
all 937
all 938
all 939
s 337
= 449 941
imp 942 89
all 943
imp 944 89
* 1 941
+ 946 117
= 17 947
imp 948 89
all 949
imp 950 89
imp 951 89
imp 945 952
imp 953 89
= 174 256
imp 955 89
all 956
imp 957 89
* 173 432
s 959
= 7 960
imp 961 89
all 962
imp 963 89
* 1 960
+ 965 5
= 510 966
imp 967 89
all 968
imp 969 89
imp 970 89
imp 964 971
imp 972 89
imp 973 255
imp 958 974
all 975
all 976
imp 977 89
imp 954 978
imp 979 89
imp 980 89
all 981
imp 982 89
imp 983 89
all 984
imp 985 89
all 986
all 987
all 988
all 989
* 173 510
s 991
= 7 992
imp 993 89
all 994
imp 995 89
* 1 992
+ 997 5
= 559 998
imp 999 89
all 1000
imp 1001 89
imp 1002 89
imp 996 1003
imp 1004 89
imp 1005 878
imp 863 1006
all 1007
all 1008
= 174 117
imp 1010 89
all 1011
imp 1012 89
= 331 919
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
imp 917 1018
imp 1019 89
imp 1020 878
imp 1013 1021
imp 1009 1022
all 1023
all 1024
all 1025
all 1026
all 1027
all 1028
all 1029
imp 958 523
all 1031
all 1032
imp 954 89
imp 1033 1034
imp 1035 89
imp 1036 89
imp 236 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
all 1043
imp 1044 89
imp 610 266
all 1046
imp 1047 89
imp 1048 554
imp 1045 1049
all 1050
all 1051
all 1052
s 352
+ 1054 1
= 1055 529
imp 1056 89
all 1057
imp 1058 89
+ 534 352
= 17 1060
imp 1061 89
all 1062
imp 1063 89
imp 1064 89
imp 1059 1065
imp 1066 89
imp 1067 89
imp 526 1068
imp 1069 89
imp 1070 89
imp 236 1071
imp 1072 89
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
all 1077
imp 1078 89
imp 1047 1079
imp 1045 1080
all 1081
all 1082
all 1083
imp 1045 89
all 1085
imp 1086 89
all 1087
all 1088
s 432
= 174 1090
imp 1091 89
all 1092
imp 1093 89
imp 1094 572
all 1095
all 1096
s 332
* 1098 5
s 1099
= 449 1100
imp 1101 89
all 1102
imp 1103 89
* 1 1100
+ 1105 117
= 17 1106
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
imp 1104 1111
imp 1112 89
imp 1113 89
imp 1097 1114
imp 1115 89
imp 1116 89
imp 236 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
= 1 6
imp 613 1126
= 1 5
imp 615 1128
imp 1129 89
imp 1127 1130
imp 1131 89
imp 1125 1132
imp 653 1133
all 1134
all 1135
all 1136
all 1137
= 676 5
imp 1139 89
all 1140
imp 1141 89
= 676 18
imp 1143 89
all 1144
imp 1145 89
imp 1142 1146
imp 680 1147
all 1148
all 1149
all 1150
= 8 0
imp 1152 89
all 1153
imp 1154 89
imp 1155 196
all 1156
imp 1146 1142
imp 680 1158
all 1159
all 1160
all 1161
+ 117 17
= 59 1163
imp 1164 89
all 1165
imp 1166 89
imp 1167 265
imp 264 1168
all 1169
imp 706 265
imp 264 1171
all 1172
imp 1170 1173
imp 1173 1170
imp 1175 89
imp 1174 1176
imp 1177 89
all 1178
all 1179
imp 958 445
all 1181
all 1182
imp 1183 1034
imp 1184 89
imp 1185 89
imp 236 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 958 572
all 1195
all 1196
imp 1197 1034
imp 1198 89
imp 1199 89
imp 236 1200
imp 1201 89
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
all 1206
imp 1207 89
+ 510 256
= 174 1209
imp 1210 89
all 1211
imp 1212 89
imp 1213 572
all 1214
all 1215
+ 331 117
s 1217
+ 1218 1
+ 256 132
s 1220
* 1221 5
s 1222
= 1219 1223
imp 1224 89
all 1225
imp 1226 89
* 1 1223
+ 1228 1217
= 17 1229
imp 1230 89
all 1231
imp 1232 89
imp 1233 89
imp 1227 1234
imp 1235 89
imp 1236 89
imp 1216 1237
imp 1238 89
imp 1239 89
imp 236 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 1245 89
all 1246
imp 1247 89
imp 1208 1248
all 1249
all 1250
imp 1194 1251
all 1252
all 1253
* 331 432
= 174 1255
imp 1256 89
all 1257
imp 1258 89
imp 1259 523
all 1260
all 1261
* 117 132
s 1263
+ 1264 1
* 117 331
s 1266
* 1267 5
s 1268
= 1265 1269
imp 1270 89
all 1271
imp 1272 89
* 1 1269
+ 1274 1263
= 17 1275
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
imp 1273 1280
imp 1281 89
imp 1282 89
imp 1262 1283
imp 1284 89
imp 1285 89
imp 236 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
all 1294
imp 1194 1295
all 1296
all 1297
hyp
intro 1299
* 332 432
= 174 1301
imp 1302 89
all 1303
imp 1304 89
imp 1305 523
all 1306
all 1307
+ 399 1
* 759 5
s 1310
= 1309 1311
imp 1312 89
all 1313
imp 1314 89
* 1 1311
+ 1316 398
= 17 1317
imp 1318 89
all 1319
imp 1320 89
imp 1321 89
imp 1315 1322
imp 1323 89
imp 1324 89
imp 1308 1325
imp 1326 89
imp 1327 89
imp 236 1328
imp 1329 89
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
all 1334
imp 1335 89
imp 1294 1336
all 1337
* 0 256
= 174 1339
imp 1340 89
all 1341
imp 1342 89
imp 1343 445
all 1344
all 1345
* 0 117
s 1347
+ 1348 1
* 0 132
s 1350
* 1351 5
s 1352
= 1349 1353
imp 1354 89
all 1355
imp 1356 89
* 1 1353
+ 1358 1347
= 17 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
imp 1357 1364
imp 1365 89
imp 1366 89
imp 1346 1367
imp 1368 89
imp 1369 89
imp 236 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
ind 1294
imp 863 523
all 1380
all 1381
+ 1351 1
* 352 5
s 1384
= 1383 1385
imp 1386 89
all 1387
imp 1388 89
* 1 1385
+ 1390 1350
= 17 1391
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
imp 1389 1396
imp 1397 89
imp 1398 89
imp 1382 1399
imp 1400 89
imp 1401 89
imp 236 1402
imp 1403 89
imp 1404 89
all 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
* 0 5
* 0 17
= 1 1412
spec 49 5 1299
refl 1411
law 1415
subst 1413 1411 0 1414 1416
imp 240 523
all 1418
all 1419
imp 1420 462
imp 1421 89
imp 1422 89
imp 236 1423
imp 1424 89
imp 1425 89
all 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
= 1 1411
spec 49 1 1299
refl 48
law 1434
subst 1432 48 0 1433 1435
spec 320 5 1299
subst 1431 0 48 1436 1437
subst 1410 0 1411 1417 1438
mp 1378 1379 1439
imp 863 572
all 1441
all 1442
* 329 331
s 1444
+ 1445 1
= 1446 1385
imp 1447 89
all 1448
imp 1449 89
+ 1390 1444
= 17 1451
imp 1452 89
all 1453
imp 1454 89
imp 1455 89
imp 1450 1456
imp 1457 89
imp 1458 89
imp 1443 1459
imp 1460 89
imp 1461 89
imp 236 1462
imp 1463 89
imp 1464 89
all 1465
imp 1466 89
imp 1467 89
all 1468
imp 1469 89
* 1 17
+ 17 1471
* 198 17
* 5 117
+ 117 1474
= 1475 1
+ 1471 17
* 6 117
= 1 1478
= 1478 1
* 221 17
+ 51 5
* 1482 117
= 1483 1
+ 1 117
= 118 1485
spec 15 17 1299
spec 1486 1471 1487
* 51 17
+ 1489 1471
* 51 117
+ 1491 1474
+ 1 1474
= 1492 1493
spec 56 17 1299
refl 1490
law 1496
subst 1494 1489 17 1495 1497
* 1482 1
+ 55 59
= 1499 1500
all 1501
spec 80 51 1299
spec 1502 1 1503
spec 1501 17 1504
subst 1484 1490 1472 1498 1505
subst 1484 1472 1477 1488 1506
* 1 117
= 1478 1508
= 6 1
+ 1 51
spec 15 1 1299
spec 14 51 1512
+ 5 51
= 1 1514
= 1514 1
+ 1 0
s 1517
+ 5 0
s 1519
= 1520 198
add0 1
law 1522
refl 1518
law 1524
subst 1521 1517 1 1523 1525
addS 1 0
law 1527
subst 1516 1518 198 1526 1528
refl 1511
law 1530
subst 1515 1511 198 1529 1531
subst 1510 1511 221 1513 1532
refl 1473
law 1534
subst 1509 198 221 1533 1535
subst 1480 1481 1477 1507 1536
subst 1479 1473 1477 1537 1535
subst 1476 1477 1473 1538 1488
* 256 510
+ 510 1540
= 174 1541
imp 1542 89
all 1543
imp 1544 89
imp 1545 572
all 1546
all 1547
* 132 256
+ 256 1549
s 1550
* 1551 5
s 1552
= 449 1553
imp 1554 89
all 1555
imp 1556 89
* 1 1553
+ 1558 117
= 17 1559
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
imp 1557 1564
imp 1565 89
imp 1566 89
imp 1548 1567
imp 1568 89
imp 1569 89
imp 236 1570
imp 1571 89
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
+ 5 64
* 198 5
* 5 17
+ 17 1581
= 1582 1
+ 64 5
* 6 17
= 1 1585
= 1585 1
* 221 5
* 1482 17
= 1589 1
= 25 42
spec 15 5 1299
spec 1591 64 1592
+ 222 64
+ 1489 1581
+ 1 1581
= 1595 1596
spec 56 5 1299
refl 1594
law 1599
subst 1597 222 5 1598 1600
spec 1501 5 1504
subst 1590 1594 1579 1601 1602
subst 1590 1579 1584 1593 1603
= 1585 1471
refl 1580
law 1606
subst 1605 198 221 1533 1607
subst 1587 1588 1584 1604 1608
subst 1586 1580 1584 1609 1607
subst 1583 1584 1580 1610 1593
= 174 1540
imp 1612 89
all 1613
imp 1614 89
imp 1615 572
all 1616
all 1617
s 1549
* 1619 5
s 1620
= 449 1621
imp 1622 89
all 1623
imp 1624 89
* 1 1621
+ 1626 117
= 17 1627
imp 1628 89
all 1629
imp 1630 89
imp 1631 89
imp 1625 1632
imp 1633 89
imp 1634 89
imp 1618 1635
imp 1636 89
imp 1637 89
imp 236 1638
imp 1639 89
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
all 1644
imp 1645 89
= 1219 1553
imp 1647 89
all 1648
imp 1649 89
+ 1558 1217
= 17 1651
imp 1652 89
all 1653
imp 1654 89
imp 1655 89
imp 1650 1656
imp 1657 89
imp 1658 89
imp 1548 1659
imp 1660 89
imp 1661 89
imp 236 1662
imp 1663 89
imp 1664 89
all 1665
imp 1666 89
imp 1667 89
all 1668
imp 1669 89
imp 1646 1670
v n10
= 59 1672
imp 1673 89
all 1674
imp 1675 89
imp 1676 266
all 1677
imp 1678 286
imp 1678 89
imp 1680 300
imp 1681 89
imp 1679 1682
imp 1683 89
imp 255 1684
imp 958 1685
all 1686
all 1687
imp 1688 1034
imp 1689 89
imp 1690 89
imp 236 1691
imp 1692 89
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
+ 559 256
= 174 1700
imp 1701 89
all 1702
imp 1703 89
imp 1704 1685
all 1705
all 1706
+ 256 117
s 1708
+ 1709 1
+ 432 132
s 1711
* 1712 5
s 1713
= 1710 1714
imp 1715 89
all 1716
imp 1717 89
* 1 1714
+ 1719 1708
= 17 1720
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
imp 1718 1725
imp 1726 89
imp 1727 89
imp 1707 1728
imp 1729 89
imp 1730 89
imp 236 1731
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
imp 1736 89
all 1737
imp 1738 89
imp 1699 1739
all 1740
imp 558 523
all 1742
all 1743
imp 1744 642
imp 1745 89
imp 1746 89
imp 236 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
all 1753
imp 1754 89
= 174 510
imp 1756 89
all 1757
imp 1758 89
imp 1759 572
all 1760
all 1761
* 505 5
s 1763
= 449 1764
imp 1765 89
all 1766
imp 1767 89
* 1 1764
+ 1769 117
= 17 1770
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
imp 1768 1775
imp 1776 89
imp 1777 89
imp 1762 1778
imp 1779 89
imp 1780 89
imp 236 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
v n11
= 59 1790
imp 1791 89
all 1792
imp 1793 89
imp 1794 266
all 1795
imp 1796 286
imp 1796 89
imp 1798 300
imp 1799 89
imp 1797 1800
imp 1801 89
imp 255 1802
imp 958 1803
all 1804
all 1805
imp 1806 1034
imp 1807 89
imp 1808 89
imp 236 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
+ 1672 256
= 174 1818
imp 1819 89
all 1820
imp 1821 89
imp 1822 1803
all 1823
all 1824
+ 510 132
s 1826
* 1827 5
s 1828
= 1219 1829
imp 1830 89
all 1831
imp 1832 89
* 1 1829
+ 1834 1217
= 17 1835
imp 1836 89
all 1837
imp 1838 89
imp 1839 89
imp 1833 1840
imp 1841 89
imp 1842 89
imp 1825 1843
imp 1844 89
imp 1845 89
imp 236 1846
imp 1847 89
imp 1848 89
all 1849
imp 1850 89
imp 1851 89
all 1852
imp 1853 89
imp 1817 1854
all 1855
all 1856
imp 1789 1857
spec 1253 17 1299
spec 1858 5 1859
mp 1755 1860 1299
spec 1741 1471 1861
spec 1671 64 1862
mp 1294 1863 1299
subst 1578 1579 1580 1611 1864
subst 1470 1472 1473 1539 1865
intro 1866
gen 1867
mp 1338 1440 1868
intro 1869
gen 1870
gen 1871
mp 1298 1300 1872
intro 1873
imp 509 572
all 1875
all 1876
imp 1877 543
imp 1878 89
imp 1879 89
imp 236 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
+ 510 505
= 174 1889
imp 1890 89
all 1891
imp 1892 89
imp 1893 572
all 1894
all 1895
+ 256 329
s 1897
* 1898 5
s 1899
= 1219 1900
imp 1901 89
all 1902
imp 1903 89
* 1 1900
+ 1905 1217
= 17 1906
imp 1907 89
all 1908
imp 1909 89
imp 1910 89
imp 1904 1911
imp 1912 89
imp 1913 89
imp 1896 1914
imp 1915 89
imp 1916 89
imp 236 1917
imp 1918 89
imp 1919 89
all 1920
imp 1921 89
imp 1922 89
all 1923
imp 1924 89
imp 1888 1925
all 1926
imp 1250 1927
all 1928
+ 432 0
= 174 1930
imp 1931 89
all 1932
imp 1933 89
imp 1934 523
all 1935
all 1936
+ 132 117
s 1938
+ 1939 1
+ 331 0
s 1941
* 1942 5
s 1943
= 1940 1944
imp 1945 89
all 1946
imp 1947 89
* 1 1944
+ 1949 1938
= 17 1950
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
imp 1948 1955
imp 1956 89
imp 1957 89
imp 1937 1958
imp 1959 89
imp 1960 89
imp 236 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1431 1969
all 1970
ind 1250
+ 510 0
= 174 1973
imp 1974 89
all 1975
imp 1976 89
imp 1977 572
all 1978
all 1979
+ 256 0
s 1981
* 1982 5
s 1983
= 1219 1984
imp 1985 89
all 1986
imp 1987 89
* 1 1984
+ 1989 1217
= 17 1990
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
imp 1988 1995
imp 1996 89
imp 1997 89
imp 1980 1998
imp 1999 89
imp 2000 89
imp 236 2001
imp 2002 89
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
imp 1420 309
imp 2010 89
imp 2011 89
imp 236 2012
imp 2013 89
imp 2014 89
all 2015
imp 2016 89
imp 2017 89
all 2018
imp 2019 89
imp 240 572
all 2021
all 2022
imp 2023 309
imp 2024 89
imp 2025 89
imp 236 2026
imp 2027 89
imp 2028 89
all 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
imp 2023 462
imp 2035 89
imp 2036 89
imp 236 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
= 0 1
imp 2045 2046
imp 2034 2047
imp 240 1685
all 2049
all 2050
= 330 223
imp 2052 89
all 2053
imp 2054 89
+ 228 132
= 17 2056
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
imp 2055 2061
imp 2062 89
imp 2063 89
imp 2051 2064
imp 2065 89
imp 2066 89
imp 236 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
imp 2051 462
imp 2076 89
imp 2077 89
imp 236 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
imp 2083 89
all 2084
imp 2085 89
imp 2086 109
imp 2075 2087
all 2088
imp 558 1803
all 2090
all 2091
imp 2092 642
imp 2093 89
imp 2094 89
imp 236 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
all 2101
imp 2102 89
imp 2092 591
imp 2104 89
imp 2105 89
imp 236 2106
imp 2107 89
imp 2108 89
all 2109
imp 2110 89
imp 2111 89
all 2112
imp 2113 89
imp 2114 109
imp 2103 2115
all 2116
all 2117
spec 658 17 1299
spec 2118 0 2119
spec 2089 0 2120
spec 2048 1 2121
spec 320 17 1299
mp 2020 2122 2123
mp 1431 2124 1299
+ 1942 1
= 2126 1385
imp 2127 89
all 2128
imp 2129 89
+ 1390 1941
= 17 2131
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
imp 2130 2136
imp 2137 89
imp 2138 89
imp 1443 2139
imp 2140 89
imp 2141 89
imp 236 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
+ 17 0
+ 117 0
= 1 2152
add0 17
law 2154
refl 2151
law 2156
subst 2153 2151 17 2155 2157
= 1 2151
add0 5
law 2160
refl 1519
law 2162
subst 2159 1519 5 2161 2163
subst 1789 5 1519 2164 1299
subst 2150 17 2151 2158 2165
subst 2009 0 1 2125 2166
intro 2167
gen 2168
mp 1971 1972 2169
imp 558 1685
all 2171
all 2172
imp 2173 591
imp 2174 89
imp 2175 89
imp 236 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
all 2185
imp 1817 89
all 2187
imp 2188 89
spec 1088 117 1299
spec 2189 5 2190
+ 559 1090
= 174 2192
imp 2193 89
all 2194
imp 2195 89
imp 2196 1685
all 2197
all 2198
+ 1221 1
+ 432 332
s 2201
* 2202 5
s 2203
= 2200 2204
imp 2205 89
all 2206
imp 2207 89
* 1 2204
+ 2209 1220
= 17 2210
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
imp 2208 2215
imp 2216 89
imp 2217 89
imp 2199 2218
imp 2219 89
imp 2220 89
imp 236 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
all 2227
imp 2228 89
+ 559 432
= 174 2230
imp 2231 89
all 2232
imp 2233 89
imp 2234 1685
all 2235
all 2236
+ 432 331
s 2238
* 2239 5
s 2240
= 1710 2241
imp 2242 89
all 2243
imp 2244 89
* 1 2241
+ 2246 1708
= 17 2247
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
imp 2245 2252
imp 2253 89
imp 2254 89
imp 2237 2255
imp 2256 89
imp 2257 89
imp 236 2258
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
all 2264
imp 2265 89
imp 260 611
all 2267
imp 2268 89
s 510
+ 1672 2270
= 174 2271
imp 2272 89
all 2273
imp 2274 89
imp 2275 1803
all 2276
all 2277
+ 432 117
s 2279
+ 2280 1
s 1889
* 2282 5
s 2283
= 2281 2284
imp 2285 89
all 2286
imp 2287 89
* 1 2284
+ 2289 2279
= 17 2290
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
imp 2288 2295
imp 2296 89
imp 2297 89
imp 2278 2298
imp 2299 89
imp 2300 89
imp 236 2301
imp 2302 89
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
= 1 17
imp 2268 199
imp 2269 109
imp 2312 89
imp 2311 2313
imp 1094 1685
all 2315
all 2316
= 330 1100
imp 2318 89
all 2319
imp 2320 89
+ 1105 132
= 17 2322
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
imp 2321 2327
imp 2328 89
imp 2329 89
imp 2317 2330
imp 2331 89
imp 2332 89
imp 236 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 1759 1803
all 2342
all 2343
= 330 1764
imp 2345 89
all 2346
imp 2347 89
+ 1769 132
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
imp 236 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
= 174 2270
imp 2369 89
all 2370
imp 2371 89
imp 2372 1803
all 2373
all 2374
s 505
* 2376 5
s 2377
= 449 2378
imp 2379 89
all 2380
imp 2381 89
* 1 2378
+ 2383 117
= 17 2384
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
imp 2382 2389
imp 2390 89
imp 2391 89
imp 2375 2392
imp 2393 89
imp 2394 89
imp 236 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
imp 606 265
imp 436 2404
all 2405
imp 2406 1126
imp 2406 89
imp 2408 1128
imp 2409 89
imp 2407 2410
imp 2411 89
imp 2403 2412
imp 2368 2413
= 174 559
imp 2415 89
all 2416
imp 2417 89
v n12
= 59 2419
imp 2420 89
all 2421
imp 2422 89
imp 2423 266
all 2424
imp 2425 286
imp 2425 89
imp 2427 300
imp 2428 89
imp 2426 2429
imp 2430 89
imp 255 2431
imp 2418 2432
all 2433
all 2434
* 1090 5
s 2436
= 330 2437
imp 2438 89
all 2439
imp 2440 89
* 1 2437
+ 2442 132
= 17 2443
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
imp 2441 2448
imp 2449 89
imp 2450 89
imp 2435 2451
imp 2452 89
imp 2453 89
imp 236 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
imp 2459 89
all 2460
imp 2461 89
s 559
= 174 2463
imp 2464 89
all 2465
imp 2466 89
imp 2467 2432
all 2468
all 2469
s 1090
* 2471 5
s 2472
= 449 2473
imp 2474 89
all 2475
imp 2476 89
* 1 2473
+ 2478 117
= 17 2479
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
imp 2477 2484
imp 2485 89
imp 2486 89
imp 2470 2487
imp 2488 89
imp 2489 89
imp 236 2490
imp 2491 89
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
imp 260 265
imp 514 2499
all 2500
imp 2501 1126
imp 2501 89
imp 2503 1128
imp 2504 89
imp 2502 2505
imp 2506 89
imp 2498 2507
imp 2462 2508
all 2509
v n13
= 59 2511
imp 2512 89
all 2513
imp 2514 89
imp 2515 266
all 2516
imp 2517 286
imp 2517 89
imp 2519 300
imp 2520 89
imp 2518 2521
imp 2522 89
imp 255 2523
imp 558 2524
all 2525
all 2526
imp 2527 642
imp 2528 89
imp 2529 89
imp 236 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
all 2536
imp 2537 89
imp 1094 2524
all 2539
all 2540
imp 2541 1114
imp 2542 89
imp 2543 89
imp 236 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
all 2550
imp 2551 89
imp 563 611
all 2553
imp 2554 1126
imp 2554 89
imp 2556 1128
imp 2557 89
imp 2555 2558
imp 2559 89
imp 2552 2560
imp 2538 2561
all 2562
all 2563
spec 1137 132 1299
spec 2564 17 2565
spec 2510 1 2566
spec 2414 5 2567
mp 2184 2568 1299
mp 2341 2569 1299
mp 2312 1299 1299
intro 2571
intro 2572
mp 2314 2570 2573
intro 2574
dne 2575
mp 2269 2576 1299
refl 5
law 2578
subst 2310 5 1 2577 2579
imp 863 1803
all 2581
all 2582
+ 1712 1
= 2584 1385
imp 2585 89
all 2586
imp 2587 89
+ 1390 1711
= 17 2589
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
imp 2588 2594
imp 2595 89
imp 2596 89
imp 2583 2597
imp 2598 89
imp 2599 89
imp 236 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
s 138
+ 132 173
= 1218 1
+ 17 132
+ 51 2612
+ 331 352
= 1 2614
= 2614 1
+ 51 17
+ 132 2617
+ 51 117
+ 331 2619
= 2620 1
+ 51 138
+ 51 1217
= 2623 221
+ 331 1
+ 1 331
= 2625 2626
spec 15 132 1299
spec 2627 17 2628
refl 2622
law 2630
subst 2624 138 2612 2629 2631
+ 331 221
+ 51 2625
= 2633 2634
+ 256 8
+ 256 1
+ 5 2637
= 2636 2638
all 2639
spec 34 132 1299
spec 2640 51 2641
spec 2635 17 2642
subst 2621 2622 2613 2632 2643
= 2614 2625
= 352 1
+ 17 51
spec 1486 51 1487
+ 117 51
= 1 2649
= 2649 1
s 2151
s 2152
= 2653 198
refl 2652
law 2655
subst 2654 2151 17 2155 2656
addS 17 0
law 2658
subst 2651 2652 173 2657 2659
refl 2647
law 2661
subst 2650 2647 173 2660 2662
subst 2646 2647 2617 2648 2663
refl 2610
law 2665
subst 2645 173 2617 2664 2666
subst 2616 2618 2613 2644 2667
subst 2615 2610 2613 2668 2666
+ 2612 51
+ 117 331
+ 2671 51
= 2672 1
+ 51 132
+ 17 2674
+ 117 221
+ 51 118
= 2676 2677
+ 132 8
+ 5 133
= 2679 2680
all 2681
spec 34 17 1299
spec 2682 51 2683
spec 2678 132 2684
+ 132 51
+ 17 2686
+ 331 51
+ 117 2688
= 2689 118
spec 2627 51 2628
refl 2687
law 2692
subst 2690 2686 2674 2691 2693
+ 2671 1
+ 117 2625
= 2695 2696
+ 132 5
+ 2698 1
= 2699 2679
all 2700
spec 23 17 1299
spec 2701 132 2702
spec 2697 51 2703
subst 2673 2687 2675 2694 2704
subst 2673 2675 2613 2685 2705
s 2612
= 1 2672
+ 2612 0
s 2709
+ 2671 0
s 2711
= 2712 198
add0 2612
law 2714
refl 2710
law 2716
subst 2713 2709 2612 2715 2717
addS 2612 0
law 2719
subst 2673 2710 2707 2718 2720
refl 2670
law 2722
subst 2708 2670 2707 2721 2723
= 1218 198
refl 2609
law 2726
subst 2725 138 2612 2629 2727
subst 2611 2707 2670 2724 2728
subst 2611 2670 2613 2706 2729
subst 2611 2613 2610 2669 2730
+ 1672 510
s 2732
= 174 2733
imp 2734 89
all 2735
imp 2736 89
imp 2737 1803
all 2738
all 2739
s 1209
s 2741
* 2742 5
s 2743
= 449 2744
imp 2745 89
all 2746
imp 2747 89
* 1 2744
+ 2749 117
= 17 2750
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
imp 2748 2755
imp 2756 89
imp 2757 89
imp 2740 2758
imp 2759 89
imp 2760 89
imp 236 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
refl 118
law 2770
= 59 1220
imp 2772 89
all 2773
imp 2774 89
imp 2775 265
imp 260 2776
all 2777
imp 2778 89
= 174 2732
imp 2780 89
all 2781
imp 2782 89
imp 2783 1803
all 2784
all 2785
* 2741 5
s 2787
= 449 2788
imp 2789 89
all 2790
imp 2791 89
* 1 2788
+ 2793 117
= 17 2794
imp 2795 89
all 2796
imp 2797 89
imp 2798 89
imp 2792 2799
imp 2800 89
imp 2801 89
imp 2786 2802
imp 2803 89
imp 2804 89
imp 236 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
all 2811
imp 2812 89
= 59 2238
imp 2814 89
all 2815
imp 2816 89
imp 2817 265
imp 436 2818
all 2819
imp 2820 89
imp 2821 2769
imp 2813 2822
imp 958 2432
all 2824
all 2825
imp 2826 1034
imp 2827 89
imp 2828 89
imp 236 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
all 2835
imp 2836 89
imp 509 2432
all 2838
all 2839
imp 2840 543
imp 2841 89
imp 2842 89
imp 236 2843
imp 2844 89
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 518 2851
imp 2837 2852
all 2853
spec 1052 132 1299
spec 2854 138 2855
spec 2823 118 2856
mp 2266 2857 1299
imp 2778 2268
imp 2268 2778
imp 2860 89
imp 2859 2861
+ 432 17
= 59 2863
imp 2864 89
all 2865
imp 2866 89
imp 2867 265
imp 436 2868
all 2869
imp 436 1171
all 2871
imp 2870 2872
imp 2872 2870
imp 2874 89
imp 2873 2875
imp 2876 89
spec 1179 132 1299
spec 2877 17 2878
mp 2859 1299 1299
intro 2880
intro 2881
mp 2862 2879 2882
intro 2883
dne 2884
mp 2778 2885 1299
mp 2268 1299 2886
intro 2887
mp 2779 2858 2888
subst 2769 118 118 2771 2889
subst 2608 2609 2610 2731 2890
subst 2309 1 5 2580 2891
mp 2229 1299 2892
intro 2893
mp 2311 1299 1299
intro 2895
intro 2896
mp 2314 2570 2897
intro 2898
dne 2899
mp 2268 2900 1299
subst 2310 5 198 2901 2579
+ 432 329
s 2903
+ 2904 1
= 2905 1385
imp 2906 89
all 2907
imp 2908 89
+ 1390 2903
= 17 2910
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
imp 2909 2915
imp 2916 89
imp 2917 89
imp 2583 2918
imp 2919 89
imp 2920 89
imp 236 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
s 118
+ 117 198
s 2698
= 2932 1
+ 51 1485
+ 132 6
= 1 2935
= 2935 1
+ 132 1482
= 2938 1
+ 51 2698
= 2940 221
+ 1 132
= 133 2942
spec 15 117 1299
spec 2943 1 2944
refl 2677
law 2946
subst 2941 118 1485 2945 2947
+ 132 221
+ 51 133
= 2949 2950
+ 331 8
+ 5 2625
= 2952 2953
all 2954
spec 34 117 1299
spec 2955 51 2956
spec 2951 1 2957
subst 2939 2677 2934 2948 2958
= 2935 133
refl 2931
law 2961
subst 2960 198 221 1533 2962
subst 2937 2676 2934 2959 2963
subst 2936 2931 2934 2964 2962
+ 1485 51
+ 5 132
+ 2967 51
= 2968 1
+ 1 2619
+ 5 221
+ 51 8
= 2971 2972
spec 34 1 1299
spec 33 51 2974
spec 2973 117 2975
+ 1 2649
+ 5 2686
= 2978 8
spec 2943 51 2944
refl 2977
law 2981
subst 2979 2649 2619 2980 2982
+ 2967 1
= 2984 2680
spec 23 1 1299
spec 22 117 2986
spec 2985 51 2987
subst 2969 2977 2970 2983 2988
subst 2969 2970 2934 2976 2989
s 1485
= 1 2968
+ 1485 0
s 2993
+ 2967 0
s 2995
= 2996 198
add0 1485
law 2998
refl 2994
law 3000
subst 2997 2993 1485 2999 3001
addS 1485 0
law 3003
subst 2969 2994 2991 3002 3004
refl 2966
law 3006
subst 2992 2966 2991 3005 3007
= 2932 198
refl 2930
law 3010
subst 3009 118 1485 2945 3011
subst 2933 2991 2966 3008 3012
subst 2933 2966 2934 2990 3013
subst 2933 2934 2931 2965 3014
= 1055 2744
imp 3016 89
all 3017
imp 3018 89
+ 2749 352
= 17 3020
imp 3021 89
all 3022
imp 3023 89
imp 3024 89
imp 3019 3025
imp 3026 89
imp 3027 89
imp 2740 3028
imp 3029 89
imp 3030 89
imp 236 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 2820 3039
imp 2813 3040
imp 2840 1068
imp 3042 89
imp 3043 89
imp 236 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
imp 3049 89
all 3050
imp 3051 89
imp 516 3052
imp 2837 3053
all 3054
spec 1083 132 1299
spec 3055 138 3056
spec 3041 118 3057
mp 2266 3058 1299
mp 2860 1299 1299
intro 3060
intro 3061
mp 2862 2879 3062
intro 3063
dne 3064
mp 2268 3065 1299
mp 2778 3059 3066
subst 2769 2930 2931 3015 3067
subst 2929 2609 2610 2731 3068
subst 2309 198 5 2902 3069
mp 2229 1299 3070
intro 3071
mp 2269 2894 3072
intro 3073
dne 3074
intro 3075
imp 2344 1778
imp 3077 89
imp 3078 89
imp 236 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
imp 3084 89
all 3085
imp 3086 89
= 2281 2788
imp 3088 89
all 3089
imp 3090 89
+ 2793 2279
= 17 3092
imp 3093 89
all 3094
imp 3095 89
imp 3096 89
imp 3091 3097
imp 3098 89
imp 3099 89
imp 2786 3100
imp 3101 89
imp 3102 89
imp 236 3103
imp 3104 89
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
all 3109
imp 3110 89
imp 3087 3111
spec 3112 1 1299
mp 2184 3113 1299
mp 2266 3076 3114
mp 2229 1299 3115
intro 3116
gen 3117
mp 2186 2191 3118
intro 3119
dne 3120
intro 3121
gen 3122
intro 3123
gen 3124
mp 1929 2170 3125
intro 3126
gen 3127
gen 3128
mp 1254 1874 3129
intro 3130
= 59 1938
imp 3132 89
all 3133
imp 3134 89
imp 3135 265
imp 610 3136
spec 3137 1 1299
mp 264 3138 1299
= 70 132
imp 3140 89
all 3141
imp 3142 89
= 70 5
imp 3144 89
all 3145
imp 3146 89
= 70 2698
imp 3148 89
all 3149
imp 3150 89
imp 3147 3151
imp 3143 3152
spec 1150 1 1299
spec 1149 17 3154
spec 3153 5 3155
mp 264 3156 1299
mp 706 3157 1299
mp 1167 3139 3158
intro 3159
intro 3160
gen 3161
intro 3162
mp 1174 1299 3163
spec 1046 1 1299
mp 264 3165 1299
imp 3151 3147
imp 3143 3167
spec 1161 1 1299
spec 1160 17 3169
spec 3168 5 3170
mp 264 3171 1299
mp 1167 3172 1299
mp 706 3166 3173
intro 3174
intro 3175
gen 3176
intro 3177
mp 1175 3164 3178
intro 3179
gen 3180
gen 3181
mp 1180 3131 3182
intro 3183
* 132 1
= 3185 17
imp 3186 89
all 3187
imp 3188 89
= 3185 1163
imp 3190 89
all 3191
* 331 1
= 3193 117
imp 3194 89
all 3195
imp 3196 89
+ 1938 1
= 3198 132
imp 3199 89
all 3200
imp 3201 89
= 17 0
* 256 1
= 3204 5
imp 3205 89
all 3206
imp 3207 89
= 1 117
refl 17
law 3210
subst 3209 17 0 1299 3211
spec 92 132 1299
subst 3208 0 17 3212 3213
intro 3214
= 118 0
imp 3216 89
all 3217
imp 3218 89
spec 1156 17 1299
+ 117 132
+ 3221 1
+ 0 132
= 3222 3223
imp 3224 89
all 3225
imp 3226 89
+ 0 5
= 2699 3228
imp 3229 89
all 3230
imp 3231 89
= 133 0
imp 3233 89
all 3234
imp 3235 89
imp 3232 3236
+ 831 1
= 3238 18
imp 3239 89
all 3240
imp 3241 89
= 2625 17
imp 3243 89
all 3244
imp 3245 89
imp 3242 3246
all 3247
spec 171 17 1299
spec 3248 0 3249
spec 3237 117 3250
= 3198 3223
imp 3252 89
all 3253
imp 3254 89
= 3222 1938
imp 3256 89
all 3257
imp 3258 89
+ 132 331
+ 3260 1
+ 331 132
= 3261 3262
imp 3263 89
all 3264
imp 3265 89
+ 3262 1
= 3267 5
imp 3268 89
all 3269
imp 3270 89
= 3261 5
imp 3272 89
all 3273
imp 3274 89
imp 3271 3275
imp 3266 3276
+ 0 117
+ 331 256
+ 3279 1
= 3280 17
imp 3281 89
all 3282
imp 3283 89
= 3280 5
imp 3285 89
all 3286
imp 3287 89
imp 113 3288
imp 3284 3289
all 3290
+ 17 117
spec 130 3292 1299
spec 3291 1163 3293
spec 3277 3278 3294
= 3292 1163
= 3221 1
imp 3297 3275
spec 115 3292 1299
spec 3298 1163 3299
= 1 1938
spec 2943 17 2944
refl 1163
law 3303
subst 3301 1163 3292 3302 3304
mp 3296 3300 3305
mp 3259 3295 3306
= 133 3223
imp 3308 89
all 3309
imp 3310 89
= 3267 331
imp 3312 89
all 3313
imp 3314 89
= 2625 5
imp 3316 89
all 3317
imp 3318 89
imp 3319 3271
imp 3315 3320
+ 256 331
+ 3322 1
= 3323 17
imp 3324 89
all 3325
imp 3326 89
= 3323 5
imp 3328 89
all 3329
imp 3330 89
imp 113 3331
imp 3327 3332
all 3333
spec 130 1163 1299
spec 3334 117 3335
spec 3321 3278 3336
mp 3202 3337 1299
= 117 3278
= 132 1
imp 3340 3319
spec 115 117 1299
spec 3341 3278 3342
= 1 3223
spec 3 117 1299
refl 3278
law 3346
subst 3344 3278 117 3345 3347
mp 3339 3343 3348
mp 3311 3338 3349
mp 3255 3307 3350
mp 3227 3251 3351
mp 3219 3220 3352
mp 3203 3215 3353
intro 3354
* 331 5
+ 3356 1
= 3357 132
imp 3358 89
all 3359
imp 3360 89
= 3198 3356
imp 3362 89
all 3363
imp 3364 89
* 256 17
= 3267 3366
imp 3367 89
all 3368
imp 3369 89
+ 3366 1
= 3371 5
imp 3372 89
all 3373
imp 3374 89
imp 3375 3271
imp 3370 3376
spec 3334 3185 3335
spec 3377 117 3378
= 1163 3185
= 1938 1
imp 3381 3271
spec 115 1163 1299
spec 3382 3185 3383
= 1 3356
refl 3185
law 3386
subst 3385 3185 1163 1299 3387
mp 3380 3384 3388
mp 3365 3379 3389
* 331 17
+ 3391 1
= 3392 132
imp 3393 89
all 3394
imp 3395 89
= 3357 3391
imp 3397 89
all 3398
imp 3399 89
* 256 117
= 3371 3401
imp 3402 89
all 3403
imp 3404 89
+ 3401 1
= 3406 5
imp 3407 89
all 3408
imp 3409 89
imp 3410 3375
imp 3405 3411
* 432 117
+ 3413 1
= 3414 17
imp 3415 89
all 3416
imp 3417 89
= 3414 5
imp 3419 89
all 3420
imp 3421 89
imp 113 3422
imp 3418 3423
all 3424
* 132 5
spec 130 3185 1299
spec 3425 3426 3427
spec 3412 117 3428
= 2625 331
imp 3430 89
all 3431
imp 3432 89
= 2637 256
imp 3434 89
all 3435
imp 3436 89
* 256 5
= 3371 3438
imp 3439 89
all 3440
imp 3441 89
imp 113 3442
imp 3437 3443
+ 432 1
= 3445 432
imp 3446 89
all 3447
imp 3448 89
* 432 17
+ 3450 1
* 432 5
= 3451 3452
imp 3453 89
all 3454
imp 3455 89
imp 113 3456
imp 3449 3457
all 3458
+ 510 1
= 3460 117
imp 3461 89
all 3462
imp 3463 89
* 510 17
+ 3465 1
= 3466 153
imp 3467 89
all 3468
imp 3469 89
imp 113 3470
imp 3464 3471
all 3472
all 3473
spec 162 132 1299
spec 3474 132 3475
spec 3459 1 3476
spec 3444 5 3477
spec 97 132 1299
mp 3433 3478 3479
imp 710 702
spec 211 5 1299
spec 3481 1 3482
mp 205 3483 1299
mp 209 3480 3484
mp 3400 3429 3485
= 3426 117
= 3391 1
imp 3488 3410
spec 115 3426 1299
spec 3489 117 3490
mp 3487 3491 1299
mp 3396 3486 3492
mp 3361 3390 3493
mp 3202 3355 3494
mp 3197 1299 3495
intro 3496
= 3204 132
imp 3498 89
all 3499
imp 3500 89
spec 3499 1 1299
+ 132 3193
= 3503 1938
+ 1 3438
= 3505 2942
= 3438 132
imp 3506 3507
+ 1 3450
= 3509 13
= 3450 5
imp 3510 3511
all 3512
spec 46 3193 1299
spec 3513 117 3514
spec 3508 132 3515
+ 331 3438
= 3517 1
+ 3391 3193
+ 3401 3438
= 3520 1
* 331 25
* 256 140
= 3523 1
= 3523 3204
refl 3522
law 3526
subst 3525 25 5 1299 3527
subst 3524 3356 1938 1299 3528
= 1 3523
* 256 118
+ 3401 3204
= 3531 3532
* 432 8
* 432 1
+ 3452 3535
= 3534 3536
all 3537
spec 74 331 1299
spec 3538 17 3539
spec 3533 1 3540
subst 3530 3522 3519 3541 3527
subst 3521 3522 1938 3529 3542
= 3517 3505
= 1 3401
refl 3391
law 3546
subst 3545 3391 132 1299 3547
refl 3503
law 3549
subst 3544 132 3391 3548 3550
subst 3518 3519 1938 3543 3551
mp 3504 3516 3552
mp 3194 3502 3553
intro 3554
mp 3501 1299 3555
intro 3556
gen 3557
mp 112 1299 3558
intro 3559
dne 3560
mp 3197 1299 3561
intro 3562
mp 205 3497 3563
intro 3564
dne 3565
mp 3197 1299 3566
intro 3567
gen 3568
mp 3192 1299 3569
intro 3570
dne 3571
mp 3189 1299 3572
intro 3573
gen 3574
mp 679 1299 3575
intro 3576
dne 3577
intro 3578
intro 3579
gen 3580
gen 3581
gen 3582
mp 1162 3184 3583
intro 3584
spec 219 1 1299
spec 218 0 3586
mp 1155 3587 1299
spec 102 1 1299
mp 102 3588 3589
intro 3590
gen 3591
mp 1157 3585 3592
intro 3593
imp 3192 89
= 3193 1938
imp 3596 89
all 3597
imp 3598 89
* 132 8
= 3600 1163
spec 3597 8 1299
* 331 18
= 3603 1
+ 3426 3185
+ 3391 3356
= 3606 1
+ 117 3185
+ 132 3356
= 3609 133
refl 3608
law 3611
subst 3610 3185 17 1299 3612
+ 1 3356
= 3606 3614
refl 3605
law 3616
subst 3615 3426 117 1299 3617
subst 3607 3608 1163 3613 3618
= 3522 3519
* 256 8
+ 3438 3204
= 3621 3622
all 3623
spec 74 132 1299
spec 3624 5 3625
spec 3620 1 3626
subst 3604 3605 1163 3619 3627
mp 3601 3602 3628
intro 3629
mp 3599 1299 3630
intro 3631
gen 3632
mp 3188 1299 3633
intro 3634
dne 3635
mp 3595 1299 3636
intro 3637
gen 3638
mp 679 1299 3639
intro 3640
dne 3641
intro 3642
intro 3643
gen 3644
gen 3645
gen 3646
mp 1151 3594 3647
intro 3648
+ 527 1
= 3650 1100
imp 3651 89
all 3652
imp 3653 89
+ 1105 329
= 17 3655
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
imp 3654 3660
imp 3661 89
imp 3662 89
imp 1097 3663
imp 3664 89
imp 3665 89
imp 236 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
imp 2372 1685
all 3675
all 3676
= 330 2378
imp 3678 89
all 3679
imp 3680 89
+ 2383 132
= 17 3682
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
imp 3681 3687
imp 3688 89
imp 3689 89
imp 3677 3690
imp 3691 89
imp 3692 89
imp 236 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
imp 3677 2392
imp 3702 89
imp 3703 89
imp 236 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
imp 3712 109
imp 3701 3713
imp 2467 1803
all 3715
all 3716
= 330 2473
imp 3718 89
all 3719
imp 3720 89
+ 2478 132
= 17 3722
imp 3723 89
all 3724
imp 3725 89
imp 3726 89
imp 3721 3727
imp 3728 89
imp 3729 89
imp 3717 3730
imp 3731 89
imp 3732 89
imp 236 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
imp 3717 2487
imp 3742 89
imp 3743 89
imp 236 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
imp 3752 109
imp 3741 3753
all 3754
imp 558 2432
all 3756
all 3757
imp 3758 642
imp 3759 89
imp 3760 89
imp 236 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
imp 3758 591
imp 3770 89
imp 3771 89
imp 236 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
imp 3780 109
imp 3769 3781
all 3782
all 3783
spec 658 117 1299
spec 3784 173 3785
spec 3755 1 3786
spec 3714 6 3787
mp 1125 3788 1299
imp 1759 1685
all 3790
all 3791
imp 3792 1778
imp 3793 89
imp 3794 89
imp 236 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
imp 260 2404
all 3804
= 1055 2378
imp 3806 89
all 3807
imp 3808 89
+ 2383 352
= 17 3810
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
imp 3809 3815
imp 3816 89
imp 3817 89
imp 3677 3818
imp 3819 89
imp 3820 89
imp 236 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
all 3827
imp 3828 89
imp 3805 3829
imp 3803 3830
imp 509 1803
all 3832
all 3833
imp 3834 1068
imp 3835 89
imp 3836 89
imp 236 3837
imp 3838 89
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 438 3845
imp 1817 3846
all 3847
spec 1083 117 1299
spec 3848 17 3849
spec 3831 5 3850
mp 653 3851 1299
mp 613 3852 1299
mp 3674 3789 3853
intro 3854
mp 1127 1299 3855
imp 1097 2330
imp 3857 89
imp 3858 89
imp 236 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
spec 3714 5 3787
mp 1125 3868 1299
imp 3805 89
imp 3870 3712
imp 3803 3871
imp 3834 543
imp 3873 89
imp 3874 89
imp 236 3875
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
imp 440 3883
imp 1817 3884
all 3885
spec 1052 117 1299
spec 3886 17 3887
spec 3872 5 3888
mp 653 3889 1299
mp 615 3890 1299
mp 3867 3869 3891
intro 3892
mp 1129 3856 3893
intro 3894
intro 3895
intro 3896
gen 3897
gen 3898
gen 3899
gen 3900
mp 1138 3649 3901
intro 3902
imp 554 89
all 3904
imp 3905 89
imp 1087 3906
all 3907
imp 473 89
all 3909
imp 3910 89
ind 1087
spec 3909 0 1299
spec 320 1 1299
mp 320 3913 3914
intro 3915
mp 3911 3912 3916
imp 1125 89
all 3918
imp 3919 89
spec 3918 1 1299
imp 615 1125
imp 602 3922
imp 509 1685
all 3924
all 3925
imp 3926 543
imp 3927 89
imp 3928 89
imp 236 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
imp 288 3937
imp 1699 3938
all 3939
spec 1052 17 1299
spec 3940 5 3941
spec 3923 1 3942
mp 1045 3943 1299
mp 1048 3944 1299
mp 554 3921 3945
intro 3946
mp 3920 1299 3947
intro 3948
spec 3918 198 1299
= 1055 1100
imp 3951 89
all 3952
imp 3953 89
+ 1105 352
= 17 3955
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
imp 3954 3960
imp 3961 89
imp 3962 89
imp 1097 3963
imp 3964 89
imp 3965 89
imp 236 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 613 3974
imp 602 3975
imp 3926 1068
imp 3977 89
imp 3978 89
imp 236 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
imp 268 3987
imp 1699 3988
all 3989
spec 1083 17 1299
spec 3990 5 3991
spec 3976 1 3992
mp 1045 3993 1299
mp 1047 3994 1299
mp 1079 3950 3995
intro 3996
mp 3920 1299 3997
intro 3998
mp 1048 3949 3999
intro 4000
dne 4001
mp 3920 1299 4002
intro 4003
gen 4004
mp 1086 1299 4005
intro 4006
dne 4007
intro 4008
gen 4009
mp 3908 3917 4010
gen 4011
mp 1089 3903 4012
intro 4013
+ 1098 1
= 4015 2378
imp 4016 89
all 4017
imp 4018 89
+ 2383 332
= 17 4020
imp 4021 89
all 4022
imp 4023 89
imp 4024 89
imp 4019 4025
imp 4026 89
imp 4027 89
imp 3677 4028
imp 4029 89
imp 4030 89
imp 236 4031
imp 4032 89
imp 4033 89
all 4034
imp 4035 89
imp 4036 89
all 4037
imp 4038 89
= 7 756
imp 4040 89
all 4041
imp 4042 89
* 1 756
+ 4044 5
= 256 4045
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
imp 4043 4050
imp 4051 89
imp 4052 255
imp 2372 4053
all 4054
all 4055
imp 4056 89
imp 4027 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
all 4063
imp 878 255
imp 2467 4065
all 4066
all 4067
imp 4068 89
imp 2486 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
= 559 966
imp 4078 89
all 4079
imp 4080 89
imp 4081 89
imp 964 4082
imp 4083 89
imp 4084 255
imp 958 4085
all 4086
all 4087
imp 4088 89
imp 954 4089
imp 4090 89
imp 4091 89
all 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
all 4097
all 4098
spec 989 5 1299
spec 4099 1 4100
spec 987 352 4101
spec 4077 173 4102
+ 2376 1
= 4104 2473
imp 4105 89
all 4106
imp 4107 89
+ 2478 505
= 17 4109
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
imp 4108 4114
imp 4115 89
imp 4116 89
imp 3717 4117
imp 4118 89
imp 4119 89
imp 236 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
s 1672
= 174 4129
imp 4130 89
all 4131
imp 4132 89
imp 4133 2432
all 4134
all 4135
+ 2471 1
s 2270
* 4138 5
s 4139
= 4137 4140
imp 4141 89
all 4142
imp 4143 89
* 1 4140
+ 4145 1090
= 17 4146
imp 4147 89
all 4148
imp 4149 89
imp 4150 89
imp 4144 4151
imp 4152 89
imp 4153 89
imp 4136 4154
imp 4155 89
imp 4156 89
imp 236 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
imp 436 265
imp 514 4166
all 4167
imp 4168 4027
imp 4168 89
+ 332 1
= 4171 2378
imp 4172 89
all 4173
imp 4174 89
+ 2383 331
= 17 4176
imp 4177 89
all 4178
imp 4179 89
imp 4180 89
imp 4175 4181
imp 4182 89
imp 4170 4183
imp 4184 89
imp 4169 4185
imp 4186 89
= 117 229
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
imp 227 4192
imp 4193 89
= 331 248
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
imp 246 4199
imp 4200 89
= 331 279
imp 4202 89
all 4203
imp 4204 89
imp 4205 89
imp 277 4206
imp 4207 89
imp 1796 4208
= 331 293
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
imp 292 4214
imp 4215 89
imp 1798 4216
imp 4217 89
imp 4209 4218
imp 4219 89
imp 4201 4220
imp 2467 4221
all 4222
all 4223
= 117 4109
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
imp 4108 4229
imp 4230 89
imp 4231 89
imp 4224 4232
imp 4233 89
imp 4234 89
imp 4194 4235
imp 4236 89
imp 4237 89
all 4238
imp 4239 89
spec 4163 5 1299
spec 4238 1 1299
s 1491
= 221 4243
imp 4244 89
all 4245
imp 4246 89
* 1 4243
+ 4248 0
= 132 4249
imp 4250 89
all 4251
imp 4252 89
imp 4253 89
imp 4247 4254
imp 4255 89
= 221 505
imp 4257 89
all 4258
imp 4259 89
= 221 1090
imp 4261 89
all 4262
imp 4263 89
* 51 132
s 4265
= 7 4266
imp 4267 89
all 4268
imp 4269 89
* 1 4266
+ 4271 5
= 331 4272
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
imp 4270 4277
imp 4278 89
s 1489
= 7 4280
imp 4281 89
all 4282
imp 4283 89
* 1 4280
+ 4285 5
= 117 4286
imp 4287 89
all 4288
imp 4289 89
imp 4290 89
imp 4284 4291
imp 4292 89
imp 4279 4293
imp 4264 4294
spec 4055 0 1299
spec 4295 0 4296
spec 480 331 1299
mp 4260 4297 4298
mp 4256 4299 1299
mp 236 1299 4300
= 5 432
imp 4302 89
* 271 331
s 4304
= 270 4305
imp 4306 89
all 4307
imp 4308 89
* 1 4305
+ 4310 6
= 256 4311
imp 4312 89
all 4313
imp 4314 89
imp 4315 89
imp 4309 4316
imp 4317 89
+ 271 1
= 4319 2270
imp 4320 89
all 4321
imp 4322 89
= 1055 2463
imp 4324 89
all 4325
imp 4326 89
* 1054 256
s 4328
= 7 4329
imp 4330 89
all 4331
imp 4332 89
* 1 4329
+ 4334 5
= 432 4335
imp 4336 89
all 4337
imp 4338 89
imp 4339 89
imp 4333 4340
imp 4341 89
* 1054 132
s 4343
= 7 4344
imp 4345 89
all 4346
imp 4347 89
* 1 4344
+ 4349 5
= 331 4350
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
imp 4348 4355
imp 4356 89
imp 4342 4357
imp 4327 4358
imp 973 4052
imp 4133 4360
all 4361
spec 4362 6 1299
spec 4359 198 4363
= 449 5
imp 4365 89
all 4366
imp 4367 89
= 1055 6
imp 4369 89
all 4370
imp 4371 89
imp 4368 4372
spec 180 6 1299
spec 4373 432 4374
mp 1759 4375 1299
mp 4323 4364 4376
imp 1678 4318
= 7 4305
imp 4379 89
all 4380
imp 4381 89
+ 4310 5
= 256 4383
imp 4384 89
all 4385
imp 4386 89
imp 4387 89
imp 4382 4388
imp 4389 89
imp 1680 4390
imp 4391 89
imp 4378 4392
= 449 559
imp 4394 89
all 4395
imp 4396 89
* 352 256
s 4398
= 7 4399
imp 4400 89
all 4401
imp 4402 89
* 1 4399
+ 4404 5
= 432 4405
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
imp 4403 4410
imp 4411 89
imp 1794 611
all 4413
= 270 4329
imp 4415 89
all 4416
imp 4417 89
+ 4334 6
= 432 4419
imp 4420 89
all 4421
imp 4422 89
imp 4423 89
imp 4418 4424
imp 4425 89
imp 4414 4426
imp 4414 89
imp 4428 4342
imp 4429 89
imp 4427 4430
imp 4431 89
imp 4412 4432
imp 4397 4433
= 174 1672
imp 4435 89
all 4436
imp 4437 89
* 271 432
s 4439
= 270 4440
imp 4441 89
all 4442
imp 4443 89
* 1 4440
+ 4445 6
= 510 4446
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
imp 4444 4451
imp 4452 89
imp 2425 4453
= 7 4440
imp 4455 89
all 4456
imp 4457 89
+ 4445 5
= 510 4459
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
imp 4458 4464
imp 4465 89
imp 2427 4466
imp 4467 89
imp 4454 4468
imp 4469 89
imp 973 4470
imp 4438 4471
all 4472
spec 4473 5 1299
spec 4434 1 4474
mp 1759 4475 1299
all 4362
s 1790
= 174 4478
imp 4479 89
all 4480
imp 4481 89
imp 4482 1006
all 4483
all 4484
= 449 2463
imp 4486 89
all 4487
imp 4488 89
imp 424 4412
imp 4489 4490
imp 4485 4491
s 2419
= 174 4493
imp 4494 89
all 4495
imp 4496 89
* 173 559
s 4498
= 7 4499
imp 4500 89
all 4501
imp 4502 89
* 1 4499
+ 4504 5
= 1672 4505
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
imp 4503 4510
imp 4511 89
imp 4512 973
imp 4497 4513
all 4514
all 4515
imp 4052 973
imp 4133 4517
imp 4516 4518
all 4519
* 173 1672
s 4521
= 7 4522
imp 4523 89
all 4524
imp 4525 89
* 1 4522
+ 4527 5
= 1790 4528
imp 4529 89
all 4530
imp 4531 89
imp 4532 89
imp 4526 4533
imp 4534 89
imp 4535 1005
imp 863 4536
all 4537
all 4538
imp 878 1005
imp 1013 4540
imp 4539 4541
all 4542
all 4543
* 173 1790
s 4545
= 7 4546
imp 4547 89
all 4548
imp 4549 89
* 1 4546
+ 4551 5
= 2419 4552
imp 4553 89
all 4554
imp 4555 89
imp 4556 89
imp 4550 4557
imp 4558 89
= 1672 871
imp 4560 89
all 4561
imp 4562 89
imp 4563 89
imp 869 4564
imp 4565 89
imp 4559 4566
imp 863 4567
all 4568
all 4569
= 510 919
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
imp 917 4575
imp 4576 89
imp 4577 4512
imp 1013 4578
imp 4570 4579
all 4580
all 4581
all 4582
* 173 2419
s 4584
= 7 4585
imp 4586 89
all 4587
imp 4588 89
* 1 4585
+ 4590 5
= 2511 4591
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
imp 4589 4596
imp 4597 89
imp 4598 878
imp 863 4599
all 4600
all 4601
imp 1020 4535
imp 1013 4603
imp 4602 4604
all 4605
all 4606
all 4607
all 4608
v n14
= 4610 998
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
imp 996 4615
imp 4616 89
imp 4617 878
imp 863 4618
all 4619
all 4620
= 2419 871
imp 4622 89
all 4623
imp 4624 89
imp 4625 89
imp 869 4626
imp 4627 89
imp 1020 4628
imp 1013 4629
imp 4621 4630
all 4631
all 4632
all 4633
all 4634
all 4635
spec 1029 331 1299
spec 4636 132 4637
spec 4609 117 4638
spec 4583 17 4639
spec 4544 1090 4640
spec 4520 5 4641
spec 4492 1 4642
mp 4477 4643 1299
mp 2372 4644 1299
mp 255 4645 1299
mp 4052 4476 4646
mp 4378 1299 1299
intro 4648
intro 4649
mp 4393 4647 4650
intro 4651
dne 4652
mp 1678 4653 1299
mp 4318 4377 4654
intro 4655
mp 1679 1299 4656
spec 4359 1 4363
mp 4323 4658 4376
mp 4391 1299 1299
intro 4660
intro 4661
mp 4393 4647 4662
intro 4663
dne 4664
mp 1680 4665 1299
mp 4390 4659 4666
intro 4667
mp 1681 4657 4668
intro 4669
intro 4670
= 25 510
imp 4672 89
all 4673
imp 4674 89
= 17 1
imp 4676 89
imp 4677 4368
imp 126 4678
spec 215 5 1299
spec 4679 432 4680
= 449 6
imp 4682 89
all 4683
imp 4684 89
imp 4685 126
spec 690 5 1299
spec 4686 432 4687
mp 2372 4688 1299
mp 4675 4681 4689
mp 4303 4690 1299
mp 1759 4671 4691
mp 1684 1299 4692
intro 4693
imp 1794 1171
all 4695
* 269 132
s 4697
= 4319 4698
imp 4699 89
all 4700
imp 4701 89
* 1 4698
+ 4703 173
= 331 4704
imp 4705 89
all 4706
imp 4707 89
imp 4708 89
imp 4702 4709
imp 4710 89
imp 4696 4711
imp 4696 89
= 174 4698
imp 4714 89
all 4715
imp 4716 89
+ 4703 17
= 331 4718
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
imp 4717 4723
imp 4724 89
imp 4713 4725
imp 4726 89
imp 4712 4727
imp 4728 89
subst 2310 5 432 1299 2579
imp 1676 265
imp 1794 4731
all 4732
s 2463
* 4734 132
s 4735
= 270 4736
imp 4737 89
all 4738
imp 4739 89
* 1 4736
+ 4741 6
= 331 4742
imp 4743 89
all 4744
imp 4745 89
imp 4746 89
imp 4740 4747
imp 4748 89
imp 4733 4749
imp 4733 89
= 7 4736
imp 4752 89
all 4753
imp 4754 89
+ 4741 5
= 331 4756
imp 4757 89
all 4758
imp 4759 89
imp 4760 89
imp 4755 4761
imp 4762 89
imp 4751 4763
imp 4764 89
imp 4750 4765
imp 4766 89
* 2270 117
s 4768
= 7 4769
imp 4770 89
all 4771
imp 4772 89
* 1 4769
+ 4774 5
= 132 4775
imp 4776 89
all 4777
imp 4778 89
imp 4779 89
imp 4773 4780
imp 4781 89
+ 1090 1
= 4783 4769
imp 4784 89
all 4785
imp 4786 89
+ 4774 432
= 132 4788
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
imp 4787 4793
imp 4794 89
+ 2270 1
* 2463 132
s 4797
= 4796 4798
imp 4799 89
all 4800
imp 4801 89
* 1 4798
+ 4803 510
= 331 4804
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
imp 4802 4809
imp 4810 89
= 7 4798
imp 4812 89
all 4813
imp 4814 89
+ 4803 5
= 331 4816
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
imp 4815 4821
imp 4822 89
= 432 1
imp 4823 4824
imp 4811 4825
* 4129 331
s 4827
= 174 4828
imp 4829 89
all 4830
imp 4831 89
* 1 4828
+ 4833 17
= 256 4834
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
imp 4832 4839
imp 4840 89
= 7 4828
imp 4842 89
all 4843
imp 4844 89
+ 4833 5
= 256 4846
imp 4847 89
all 4848
imp 4849 89
imp 4850 89
imp 4845 4851
imp 4852 89
imp 4853 109
imp 4841 4854
all 4855
= 174 4399
imp 4857 89
all 4858
imp 4859 89
+ 4404 17
= 432 4861
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
imp 4860 4866
imp 4867 89
imp 4412 109
imp 4868 4869
all 4870
all 4871
= 510 405
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
imp 403 4877
imp 4878 89
= 510 417
imp 4880 89
all 4881
imp 4882 89
imp 4883 89
imp 416 4884
imp 4885 89
imp 4886 109
imp 4879 4887
all 4888
all 4889
all 4890
spec 430 117 1299
spec 4891 17 4892
spec 4872 432 4893
spec 4856 256 4894
spec 4826 1 4895
* 2270 331
s 4897
= 4783 4898
imp 4899 89
all 4900
imp 4901 89
* 1 4898
+ 4903 432
= 256 4904
imp 4905 89
all 4906
imp 4907 89
imp 4908 89
imp 4902 4909
imp 4910 89
= 4796 2270
imp 4912 89
all 4913
imp 4914 89
+ 2463 1
= 4916 2463
imp 4917 89
all 4918
imp 4919 89
* 2463 256
s 4921
= 7 4922
imp 4923 89
all 4924
imp 4925 89
* 1 4922
+ 4927 5
= 432 4928
imp 4929 89
all 4930
imp 4931 89
imp 4932 89
imp 4926 4933
imp 4934 89
imp 4935 4823
imp 4920 4936
spec 4362 432 1299
spec 4937 256 4938
spec 97 1090 1299
mp 4915 4939 4940
mp 4911 4941 1299
mp 4795 4896 4942
= 174 796
imp 4944 89
all 4945
imp 4946 89
* 1 796
+ 4948 17
= 331 4949
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
imp 4947 4954
imp 4955 89
subst 4956 5 432 1299 1299
mp 4782 4943 4957
subst 4767 256 1 4958 1299
subst 4729 432 5 4730 4959
mp 1684 1299 4960
intro 4961
mp 4303 4694 4962
intro 4963
dne 4964
intro 4965
intro 4966
gen 4967
gen 4968
mp 3677 1299 4969
mp 4027 4970 1299
intro 4971
mp 4030 4301 4972
intro 4973
mp 4033 4242 4974
intro 4975
mp 4240 4241 4976
intro 4977
intro 4978
mp 4169 1299 1300
mp 4168 1299 1299
intro 4981
dne 4982
intro 4983
mp 4184 4980 4984
intro 4985
mp 4187 4979 4986
intro 4987
mp 4056 1299 1299
intro 4989
intro 4990
mp 4058 1299 4991
intro 4992
dne 4993
mp 4056 4988 4994
intro 4995
mp 4027 1299 1299
intro 4997
intro 4998
mp 4058 1299 4999
intro 5000
dne 5001
mp 4027 4996 5002
intro 5003
mp 4059 5004 1299
mp 4165 1299 5005
intro 5006
gen 5007
mp 4061 1299 5008
intro 5009
dne 5010
mp 4128 1299 5011
intro 5012
gen 5013
mp 4064 4103 5014
intro 5015
dne 5016
intro 5017
mp 954 1299 1299
intro 5019
intro 5020
mp 1035 1299 5021
intro 5022
dne 5023
mp 954 5018 5024
intro 5025
mp 1033 1299 1299
intro 5027
intro 5028
mp 1035 1299 5029
intro 5030
dne 5031
mp 1033 5026 5032
intro 5033
mp 1036 1299 1299
intro 5035
intro 5036
mp 1038 1299 5037
intro 5038
dne 5039
mp 1036 5034 5040
intro 5041
mp 236 1299 1299
intro 5043
intro 5044
mp 1038 1299 5045
intro 5046
dne 5047
mp 236 5042 5048
intro 5049
mp 1039 5050 1299
mp 4039 1299 5051
intro 5052
gen 5053
mp 1041 1299 5054
intro 5055
dne 5056
mp 3674 1299 5057
intro 5058
gen 5059
mp 1044 1299 5060
intro 5061
dne 5062
intro 5063
intro 5064
gen 5065
gen 5066
gen 5067
mp 1084 4014 5068
intro 5069
imp 4183 89
imp 3677 5071
imp 5072 89
imp 5073 89
imp 236 5074
imp 5075 89
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
all 5080
imp 5081 89
imp 4183 4057
imp 5083 89
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
all 5088
spec 4077 17 4102
+ 505 1
= 5091 2473
imp 5092 89
all 5093
imp 5094 89
+ 2478 256
= 17 5096
imp 5097 89
all 5098
imp 5099 89
imp 5100 89
imp 5095 5101
imp 5102 89
imp 5103 89
imp 3717 5104
imp 5105 89
imp 5106 89
imp 236 5107
imp 5108 89
imp 5109 89
all 5110
imp 5111 89
imp 5112 89
all 5113
imp 5114 89
= 4783 4140
imp 5116 89
all 5117
imp 5118 89
+ 4145 432
= 17 5120
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
imp 5119 5125
imp 5126 89
imp 5127 89
imp 4136 5128
imp 5129 89
imp 5130 89
imp 236 5131
imp 5132 89
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
all 5137
imp 5138 89
= 117 5096
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
imp 5095 5144
imp 5145 89
imp 5146 89
imp 4224 5147
imp 5148 89
imp 5149 89
imp 4194 5150
imp 5151 89
imp 5152 89
all 5153
imp 5154 89
spec 5137 5 1299
spec 5153 1 1299
mp 4183 4970 1299
intro 5158
mp 5073 4301 5159
intro 5160
mp 5076 5157 5161
intro 5162
mp 5155 5156 5163
intro 5164
intro 5165
mp 4169 1299 4984
mp 4184 5167 1300
intro 5168
mp 4187 5166 5169
intro 5170
mp 5083 1299 4991
intro 5172
dne 5173
mp 4056 5171 5174
intro 5175
mp 4183 1299 1299
intro 5177
intro 5178
mp 5083 1299 5179
intro 5180
dne 5181
mp 4183 5176 5182
intro 5183
mp 5084 5184 1299
mp 5139 1299 5185
intro 5186
gen 5187
mp 5086 1299 5188
intro 5189
dne 5190
mp 5115 1299 5191
intro 5192
gen 5193
mp 5089 5090 5194
intro 5195
dne 5196
intro 5197
mp 954 5198 5024
intro 5199
mp 1033 5200 5032
intro 5201
mp 1036 5202 5040
intro 5203
mp 236 5204 5048
intro 5205
mp 1039 5206 1299
mp 5082 1299 5207
intro 5208
gen 5209
mp 1041 1299 5210
intro 5211
dne 5212
mp 3867 1299 5213
intro 5214
gen 5215
mp 1044 1299 5216
intro 5217
dne 5218
intro 5219
intro 5220
gen 5221
gen 5222
gen 5223
mp 1053 5070 5224
intro 5225
* 352 432
s 5227
= 7 5228
imp 5229 89
all 5230
imp 5231 89
* 1 5228
+ 5233 5
= 510 5234
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
imp 5232 5239
imp 5240 89
imp 5241 89
all 5242
imp 1005 89
all 5244
imp 5245 89
= 1672 248
imp 5247 89
all 5248
imp 5249 89
imp 5250 89
imp 246 5251
imp 5252 89
imp 5253 89
all 5254
imp 5255 89
all 5256
spec 503 256 1299
spec 5257 331 5258
spec 5246 5 5259
= 174 5228
imp 5261 89
all 5262
imp 5263 89
+ 5233 17
= 510 5265
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
imp 5264 5270
imp 5271 89
* 329 510
s 5273
= 7 5274
imp 5275 89
all 5276
imp 5277 89
* 1 5274
+ 5279 5
= 559 5280
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
imp 5278 5285
imp 5286 89
= 174 759
imp 5288 89
all 5289
imp 5290 89
* 1 759
+ 5292 17
= 256 5293
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
imp 5291 5298
imp 5299 89
= 7 759
imp 5301 89
all 5302
imp 5303 89
+ 5292 5
= 256 5305
imp 5306 89
all 5307
imp 5308 89
imp 5309 89
imp 5304 5310
imp 5311 89
* 329 256
s 5313
= 174 5314
imp 5315 89
all 5316
imp 5317 89
* 1 5314
+ 5319 17
= 432 5320
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
imp 5318 5325
imp 5326 89
= 7 5314
imp 5328 89
all 5329
imp 5330 89
+ 5319 5
= 432 5332
imp 5333 89
all 5334
imp 5335 89
imp 5336 89
imp 5331 5337
imp 5338 89
imp 5339 109
imp 5327 5340
s 1301
= 174 5342
imp 5343 89
all 5344
imp 5345 89
* 1 5342
+ 5347 17
= 510 5348
imp 5349 89
all 5350
imp 5351 89
imp 5352 89
imp 5346 5353
imp 5354 89
= 7 5342
imp 5356 89
all 5357
imp 5358 89
+ 5347 5
= 510 5360
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
imp 5359 5365
imp 5366 89
imp 5367 109
imp 5355 5368
all 5369
* 352 510
s 5371
= 174 5372
imp 5373 89
all 5374
imp 5375 89
* 1 5372
+ 5377 17
= 559 5378
imp 5379 89
all 5380
imp 5381 89
imp 5382 89
imp 5376 5383
imp 5384 89
= 7 5372
imp 5386 89
all 5387
imp 5388 89
+ 5377 5
= 559 5390
imp 5391 89
all 5392
imp 5393 89
imp 5394 89
imp 5389 5395
imp 5396 89
imp 5397 109
imp 5385 5398
all 5399
all 5400
= 1672 405
imp 5402 89
all 5403
imp 5404 89
imp 5405 89
imp 403 5406
imp 5407 89
= 1672 417
imp 5409 89
all 5410
imp 5411 89
imp 5412 89
imp 416 5413
imp 5414 89
imp 5415 109
imp 5408 5416
all 5417
all 5418
all 5419
spec 430 331 1299
spec 5420 132 5421
spec 5401 17 5422
spec 5370 1 5423
spec 5341 5 5424
= 449 132
imp 5426 89
all 5427
imp 5428 89
= 330 331
imp 5430 89
all 5431
imp 5432 89
imp 5287 5339
imp 5433 5434
imp 958 4513
all 5436
spec 5437 17 1299
spec 5435 1 5438
mp 5429 5439 1299
mp 5241 5440 1299
mp 5312 5425 5441
mp 5300 5442 1299
subst 5287 1 5 5443 1299
mp 5272 1299 5444
intro 5445
gen 5446
mp 5243 5260 5447
intro 5448
dne 5449
intro 5450
intro 5451
intro 5452
gen 5453
gen 5454
gen 5455
gen 5456
gen 5457
gen 5458
gen 5459
mp 1030 5226 5460
intro 5461
imp 747 706
imp 667 5463
all 5464
+ 331 17
+ 5466 1
= 5467 5
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
imp 5465 5472
imp 5473 89
imp 5474 89
imp 667 5475
imp 5476 89
imp 5477 89
all 5478
+ 1708 1
= 5480 5
imp 5481 89
all 5482
imp 5483 89
imp 5484 89
imp 709 5485
imp 5486 89
imp 5487 89
imp 667 5488
imp 5489 89
imp 5490 89
all 5491
imp 5492 89
spec 719 118 1299
spec 5493 5 5494
imp 1005 255
imp 558 5496
all 5497
all 5498
imp 5499 89
imp 641 5500
imp 5501 89
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
all 5506
imp 5507 89
imp 973 926
imp 958 5509
all 5510
all 5511
imp 5512 89
all 5513
= 8 331
imp 5515 89
all 5516
imp 5517 89
imp 5518 706
imp 667 5519
all 5520
= 2637 5
imp 5522 89
all 5523
imp 5524 89
imp 1005 926
imp 558 5526
all 5527
all 5528
imp 5529 89
all 5530
imp 5531 89
imp 5525 5532
imp 5521 5533
imp 667 5534
= 3445 5
imp 5536 89
all 5537
imp 5538 89
imp 4512 926
imp 863 5540
all 5541
all 5542
imp 5543 89
all 5544
imp 5545 89
imp 5539 5546
imp 709 5547
imp 667 5548
all 5549
= 3460 5
imp 5551 89
all 5552
imp 5553 89
= 1790 871
imp 5555 89
all 5556
imp 5557 89
imp 5558 89
imp 869 5559
imp 5560 89
imp 5561 926
imp 863 5562
all 5563
all 5564
imp 5565 89
all 5566
imp 5567 89
imp 5554 5568
imp 709 5569
imp 667 5570
all 5571
all 5572
spec 939 132 1299
spec 5573 117 5574
spec 5550 17 5575
spec 5535 1 5576
mp 667 5577 1299
mp 5465 5578 1299
= 2625 5466
imp 5580 89
all 5581
imp 5582 89
= 2637 1708
imp 5584 89
all 5585
imp 5586 89
imp 5484 5525
imp 5587 5588
= 3445 17
imp 5590 89
all 5591
imp 5592 89
imp 113 5539
imp 5593 5594
all 5595
spec 130 132 1299
spec 5596 2698 5597
spec 5589 1 5598
= 2698 2698
spec 5581 5 1299
refl 2698
law 5602
mp 5600 5601 5603
intro 5604
mp 5583 5599 5605
mp 5471 5606 1299
mp 3319 5579 5607
= 4171 1764
imp 5609 89
all 5610
imp 5611 89
+ 1769 331
= 17 5613
imp 5614 89
all 5615
imp 5616 89
imp 5617 89
imp 5612 5618
imp 5619 89
imp 4512 255
imp 1759 5621
all 5622
all 5623
imp 5624 89
imp 5620 5625
imp 5626 89
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
all 5631
imp 5632 89
* 332 117
s 5634
= 330 5635
imp 5636 89
all 5637
imp 5638 89
* 1 5635
+ 5640 132
= 5 5641
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
imp 5639 5646
imp 5647 89
= 132 4045
imp 5649 89
all 5650
imp 5651 89
imp 5652 89
imp 4043 5653
imp 5654 89
= 117 4045
imp 5656 89
all 5657
imp 5658 89
imp 5659 89
imp 4043 5660
imp 5661 89
imp 5655 5662
imp 558 5663
all 5664
all 5665
imp 5666 89
imp 5648 5667
imp 5668 89
imp 5669 89
all 5670
imp 5518 264
imp 667 5672
all 5673
= 8 256
imp 5675 89
all 5676
imp 5677 89
imp 5678 610
imp 667 5679
all 5680
* 505 132
s 5682
= 174 5683
imp 5684 89
all 5685
imp 5686 89
* 1 5683
+ 5688 17
= 5 5689
imp 5690 89
all 5691
imp 5692 89
imp 5693 89
imp 5687 5694
imp 5695 89
= 331 871
imp 5697 89
all 5698
imp 5699 89
imp 5700 89
imp 869 5701
imp 5702 89
imp 5703 885
imp 1759 5704
all 5705
all 5706
imp 5707 89
imp 5696 5708
imp 5709 89
imp 5710 89
all 5711
imp 5712 89
imp 702 5713
imp 5681 5714
imp 849 5715
imp 702 606
imp 667 5717
all 5718
= 5 5293
imp 5720 89
all 5721
imp 5722 89
imp 5723 89
imp 5291 5724
imp 5725 89
= 256 966
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
imp 964 5731
imp 5732 89
= 117 966
imp 5734 89
all 5735
imp 5736 89
imp 5737 89
imp 964 5738
imp 5739 89
imp 5733 5740
imp 863 5741
all 5742
all 5743
imp 5744 89
imp 5726 5745
imp 5746 89
imp 5747 89
all 5748
imp 5749 89
imp 747 5750
imp 5719 5751
imp 743 5752
all 5753
spec 901 1 1299
spec 900 5 5755
spec 5754 117 5756
spec 5716 17 5757
mp 663 5758 1299
mp 5674 5759 1299
= 5480 17
imp 5761 89
all 5762
imp 5763 89
= 118 1708
imp 5765 89
all 5766
imp 5767 89
= 133 1711
imp 5769 89
all 5770
imp 5771 89
+ 1711 1
= 5773 5
imp 5774 89
all 5775
imp 5776 89
imp 5777 911
imp 5772 5778
imp 113 3319
imp 3246 5780
all 5781
spec 130 17 1299
spec 5782 5466 5783
spec 5779 5 5784
+ 17 331
= 5786 5466
spec 5766 331 1299
spec 1486 331 1487
mp 5787 5788 5789
intro 5790
mp 5768 5785 5791
mp 5764 5792 1299
mp 122 5760 5793
= 5091 2437
imp 5795 89
all 5796
imp 5797 89
+ 2442 256
= 17 5799
imp 5800 89
all 5801
imp 5802 89
imp 5803 89
imp 5798 5804
imp 5805 89
imp 4535 255
imp 2418 5807
all 5808
all 5809
imp 5810 89
imp 5806 5811
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
imp 5816 89
all 5817
imp 5818 89
spec 5817 1 1299
imp 1005 5662
imp 558 5821
all 5822
all 5823
imp 5824 89
imp 5648 5825
imp 5826 89
spec 5628 17 1299
mp 5648 1299 1299
= 449 510
imp 5830 89
all 5831
imp 5832 89
= 331 4405
imp 5834 89
all 5835
imp 5836 89
imp 5837 89
imp 4403 5838
imp 5839 89
= 132 4405
imp 5841 89
all 5842
imp 5843 89
imp 5844 89
imp 4403 5845
imp 5846 89
imp 5840 5847
imp 5833 5848
= 331 966
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
imp 964 5854
imp 5855 89
imp 5733 5856
imp 2418 5857
all 5858
spec 5859 5 1299
spec 5849 1 5860
mp 558 5861 1299
* 352 559
s 5863
= 7 5864
imp 5865 89
all 5866
imp 5867 89
* 1 5864
+ 5869 5
= 1672 5870
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
imp 5868 5875
imp 5876 89
imp 5877 5840
imp 5833 5878
imp 4535 5733
imp 2418 5880
all 5881
spec 5882 5 1299
spec 5879 1 5883
mp 558 5884 1299
mp 1005 5885 1299
mp 5655 5862 5886
intro 5887
intro 5888
gen 5889
gen 5890
mp 5824 5829 5891
intro 5892
mp 5827 5828 5893
intro 5894
mp 5630 5820 5895
intro 5896
intro 5897
mp 5666 1299 1299
intro 5899
intro 5900
mp 5668 1299 5901
intro 5902
dne 5903
mp 5666 5898 5904
intro 5905
intro 5829
intro 5907
mp 5668 1299 5908
intro 5909
dne 5910
mp 5648 5906 5911
intro 5912
mp 5669 5913 1299
mp 5819 1299 5914
intro 5915
gen 5916
mp 5671 5794 5917
intro 5918
dne 5919
mp 5633 1299 5920
intro 5921
gen 5922
mp 5514 5608 5923
intro 5924
dne 5925
intro 5926
mp 5471 1299 1299
intro 5928
intro 5929
mp 5473 1299 5930
intro 5931
dne 5932
mp 5471 5927 5933
intro 5934
mp 5465 1299 1299
intro 5936
intro 5937
mp 5473 1299 5938
intro 5939
dne 5940
mp 5465 5935 5941
intro 5942
mp 5474 1299 1299
intro 5944
intro 5945
mp 5476 1299 5946
intro 5947
dne 5948
mp 5474 5943 5949
intro 5950
mp 667 1299 1299
intro 5952
intro 5953
mp 5476 1299 5954
intro 5955
dne 5956
mp 667 5951 5957
intro 5958
mp 5477 5959 1299
mp 5508 1299 5960
intro 5961
gen 5962
mp 5479 5495 5963
intro 5964
dne 5965
gen 5966
gen 5967
gen 5968
gen 5969
mp 990 5462 5970
intro 5971
= 174 132
imp 5973 89
all 5974
imp 5975 89
imp 973 5662
imp 5976 5977
all 5978
all 5979
imp 5980 89
all 5981
imp 5982 89
imp 702 5983
all 5984
= 25 17
imp 5986 89
all 5987
imp 5988 89
spec 5984 5 1299
spec 97 5 1299
mp 5989 5990 5991
intro 5992
= 174 329
imp 5994 89
all 5995
imp 5996 89
imp 5997 5977
all 5998
all 5999
imp 6000 89
all 6001
imp 6002 89
imp 794 6003
imp 5984 6004
all 6005
= 2 17
imp 6007 89
all 6008
imp 6009 89
imp 240 927
all 6011
all 6012
imp 6013 89
all 6014
imp 6015 89
imp 6010 6016
ind 5984
= 0 248
imp 6019 89
all 6020
imp 6021 89
imp 6022 89
imp 246 6023
imp 6024 89
imp 4052 6025
imp 240 6026
all 6027
all 6028
spec 6014 0 1299
= 174 17
imp 6031 89
all 6032
imp 6033 89
spec 186 5 1299
= 449 0
imp 6036 89
all 6037
imp 6038 89
imp 102 4368
imp 6039 6040
= 330 17
imp 6042 89
all 6043
imp 6044 89
= 330 5
imp 6046 89
all 6047
imp 6048 89
imp 113 6049
imp 6045 6050
all 6051
spec 130 6 1299
spec 6052 0 6053
spec 6041 5 6054
mp 240 6055 1299
spec 102 5 1299
mp 6010 6056 6057
mp 6034 6035 6058
intro 6059
dne 6060
intro 6061
intro 6062
gen 6063
gen 6064
mp 6029 6030 6065
intro 6066
intro 6067
mp 6017 6018 6068
mp 702 1299 1299
= 174 332
imp 6071 89
all 6072
imp 6073 89
imp 1005 885
imp 6074 6075
all 6076
all 6077
imp 6078 89
all 6079
imp 6080 89
imp 4412 89
all 6082
imp 973 89
all 6084
imp 6085 89
= 559 248
imp 6087 89
all 6088
imp 6089 89
imp 6090 89
imp 246 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
all 6096
spec 503 331 1299
spec 6097 132 6098
spec 6086 5 6099
imp 4512 5740
imp 509 6101
all 6102
all 6103
imp 6104 89
all 6105
imp 6106 89
= 174 1445
imp 6108 89
all 6109
imp 6110 89
* 1 1445
+ 6112 17
= 5 6113
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
imp 6111 6118
imp 6119 89
imp 5856 5740
imp 958 6121
all 6122
all 6123
imp 6124 89
imp 6120 6125
imp 6126 89
imp 6127 89
all 6128
= 221 331
imp 6130 89
all 6131
imp 6132 89
imp 5518 260
imp 667 6134
all 6135
* 332 256
s 6137
= 174 6138
imp 6139 89
all 6140
imp 6141 89
* 1 6138
+ 6143 17
= 5 6144
imp 6145 89
all 6146
imp 6147 89
imp 6148 89
imp 6142 6149
imp 6150 89
= 256 998
imp 6152 89
all 6153
imp 6154 89
imp 6155 89
imp 996 6156
imp 6157 89
= 117 998
imp 6159 89
all 6160
imp 6161 89
imp 6162 89
imp 996 6163
imp 6164 89
imp 6158 6165
imp 558 6166
all 6167
all 6168
imp 6169 89
imp 6151 6170
imp 6171 89
imp 6172 89
all 6173
imp 6174 89
imp 5518 6175
imp 6136 6176
imp 6133 6177
= 221 256
imp 6179 89
all 6180
imp 6181 89
imp 702 436
imp 667 6183
all 6184
= 5 5265
imp 6186 89
all 6187
imp 6188 89
imp 6189 89
imp 5264 6190
imp 6191 89
= 432 4505
imp 6193 89
all 6194
imp 6195 89
imp 6196 89
imp 4503 6197
imp 6198 89
= 117 4505
imp 6200 89
all 6201
imp 6202 89
imp 6203 89
imp 4503 6204
imp 6205 89
imp 6199 6206
imp 863 6207
all 6208
all 6209
imp 6210 89
imp 6192 6211
imp 6212 89
imp 6213 89
all 6214
imp 6215 89
imp 5678 6216
imp 6185 6217
imp 6182 6218
all 6219
= 510 871
imp 6221 89
all 6222
imp 6223 89
imp 6224 89
imp 869 6225
imp 6226 89
imp 6227 885
imp 863 6228
all 6229
all 6230
imp 6231 89
imp 859 6232
imp 6233 89
imp 6234 89
all 6235
imp 6236 89
imp 702 6237
imp 852 6238
imp 849 6239
all 6240
all 6241
spec 901 5 1299
spec 6242 117 6243
spec 6220 17 6244
spec 6178 1 6245
mp 743 6246 1299
= 8 432
imp 6248 89
all 6249
imp 6250 89
imp 6251 260
imp 667 6252
spec 6253 1 1299
mp 667 6254 1299
= 133 256
imp 6256 89
all 6257
imp 6258 89
= 25 331
imp 6260 89
all 6261
imp 6262 89
imp 3319 113
imp 6263 6264
spec 130 1 1299
spec 129 117 6266
spec 6265 331 6267
mp 747 6268 1299
mp 6259 6269 1299
mp 5678 6255 6270
intro 6271
intro 6272
gen 6273
mp 750 6247 6274
= 3445 132
imp 6276 89
all 6277
imp 6278 89
imp 5554 113
imp 4675 6280
spec 129 256 6266
spec 6281 117 6282
* 329 432
s 6284
= 7 6285
imp 6286 89
all 6287
imp 6288 89
* 1 6285
+ 6290 5
= 510 6291
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
imp 6289 6296
imp 6297 89
= 8 510
imp 6299 89
all 6300
imp 6301 89
imp 6298 6302
= 8 559
imp 6304 89
all 6305
imp 6306 89
imp 1005 6307
all 6308
= 8 1672
imp 6310 89
all 6311
imp 6312 89
imp 5253 6313
all 6314
all 6315
spec 906 256 1299
spec 6316 331 6317
spec 6309 17 6318
spec 6303 1 6319
mp 4412 6320 1299
mp 6251 6283 6321
mp 6279 6322 1299
mp 747 6275 6323
imp 4535 6165
imp 1094 6325
all 6326
all 6327
imp 6328 89
all 6329
imp 6330 89
spec 6329 1 1299
= 5 331
imp 6333 89
= 449 432
imp 6335 89
all 6336
imp 6337 89
= 256 5390
imp 6339 89
all 6340
imp 6341 89
imp 6342 89
imp 5389 6343
imp 6344 89
= 132 5390
imp 6346 89
all 6347
imp 6348 89
imp 6349 89
imp 5389 6350
imp 6351 89
imp 6345 6352
imp 6338 6353
= 331 4505
imp 6355 89
all 6356
imp 6357 89
imp 6358 89
imp 4503 6359
imp 6360 89
imp 6199 6361
imp 1759 6362
all 6363
spec 6364 5 1299
spec 6354 1 6365
mp 958 6366 1299
* 352 1672
s 6368
= 7 6369
imp 6370 89
all 6371
imp 6372 89
* 1 6369
+ 6374 5
= 1790 6375
imp 6376 89
all 6377
imp 6378 89
imp 6379 89
imp 6373 6380
imp 6381 89
imp 6382 6345
imp 6338 6383
imp 4559 6199
imp 1759 6385
all 6386
spec 6387 5 1299
spec 6384 1 6388
mp 958 6389 1299
mp 4512 6390 1299
mp 5856 6367 6391
intro 6392
= 25 256
imp 6394 89
all 6395
imp 6396 89
spec 4679 331 4680
spec 4686 331 4687
mp 509 6399 1299
mp 6397 6398 6400
mp 6334 6401 1299
mp 958 6393 6402
mp 5740 1299 6403
intro 6404
* 6 510
s 6406
= 174 6407
imp 6408 89
all 6409
imp 6410 89
* 1 6407
+ 6412 17
= 132 6413
imp 6414 89
all 6415
imp 6416 89
imp 6417 89
imp 6411 6418
imp 6419 89
subst 2310 5 331 1299 2579
* 505 559
s 6422
= 7 6423
imp 6424 89
all 6425
imp 6426 89
* 1 6423
+ 6428 5
= 1672 6429
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
imp 6427 6434
imp 6435 89
* 1090 510
s 6437
= 7 6438
imp 6439 89
all 6440
imp 6441 89
* 1 6438
+ 6443 5
= 132 6444
imp 6445 89
all 6446
imp 6447 89
imp 6448 89
imp 6442 6449
imp 6450 89
= 330 6423
imp 6452 89
all 6453
imp 6454 89
+ 6428 132
= 1672 6456
imp 6457 89
all 6458
imp 6459 89
imp 6460 89
imp 6455 6461
imp 6462 89
* 1090 1672
s 6464
= 4171 6465
imp 6466 89
all 6467
imp 6468 89
* 1 6465
+ 6470 331
= 1790 6471
imp 6472 89
all 6473
imp 6474 89
imp 6475 89
imp 6469 6476
imp 6477 89
= 7 6465
imp 6479 89
all 6480
imp 6481 89
+ 6470 5
= 1790 6483
imp 6484 89
all 6485
imp 6486 89
imp 6487 89
imp 6482 6488
imp 6489 89
imp 6490 3340
imp 6478 6491
* 2270 1790
s 6493
= 174 6494
imp 6495 89
all 6496
imp 6497 89
* 1 6494
+ 6499 17
= 2419 6500
imp 6501 89
all 6502
imp 6503 89
imp 6504 89
imp 6498 6505
imp 6506 89
= 7 6494
imp 6508 89
all 6509
imp 6510 89
+ 6499 5
= 2419 6512
imp 6513 89
all 6514
imp 6515 89
imp 6516 89
imp 6511 6517
imp 6518 89
imp 6519 109
imp 6507 6520
all 6521
* 352 2419
s 6523
= 174 6524
imp 6525 89
all 6526
imp 6527 89
* 1 6524
+ 6529 17
= 2511 6530
imp 6531 89
all 6532
imp 6533 89
imp 6534 89
imp 6528 6535
imp 6536 89
= 7 6524
imp 6538 89
all 6539
imp 6540 89
+ 6529 5
= 2511 6542
imp 6543 89
all 6544
imp 6545 89
imp 6546 89
imp 6541 6547
imp 6548 89
imp 6549 109
imp 6537 6550
all 6551
all 6552
= 4610 405
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
imp 403 6558
imp 6559 89
= 4610 417
imp 6561 89
all 6562
imp 6563 89
imp 6564 89
imp 416 6565
imp 6566 89
imp 6567 109
imp 6560 6568
all 6569
all 6570
all 6571
spec 430 559 1299
spec 6572 510 6573
spec 6553 331 6574
spec 6522 117 6575
spec 6492 1 6576
mp 6463 6577 1299
mp 6436 6578 1299
subst 6451 117 1 6579 1299
intro 6580
* 6 1672
s 6582
= 174 6583
imp 6584 89
all 6585
imp 6586 89
* 1 6583
+ 6588 17
= 1790 6589
imp 6590 89
all 6591
imp 6592 89
imp 6593 89
imp 6587 6594
imp 6595 89
= 1 256
refl 331
law 6598
subst 6597 331 5 6421 6599
subst 6596 5 331 6600 1299
mp 6436 6581 6601
subst 6420 331 5 6421 6602
mp 5740 1299 6603
intro 6604
mp 6334 6405 6605
intro 6606
dne 6607
intro 6608
intro 6609
gen 6610
gen 6611
mp 6104 6332 6612
intro 6613
intro 6614
mp 6124 1299 1299
intro 6616
intro 6617
mp 6126 1299 6618
intro 6619
dne 6620
mp 6124 6615 6621
intro 6622
mp 6120 1299 1299
intro 6624
intro 6625
mp 6126 1299 6626
intro 6627
dne 6628
mp 6120 6623 6629
intro 6630
mp 6127 6631 1299
mp 6331 1299 6632
intro 6633
gen 6634
mp 6129 6324 6635
intro 6636
dne 6637
mp 6107 1299 6638
intro 6639
gen 6640
mp 6083 6100 6641
intro 6642
dne 6643
mp 6081 1299 6644
intro 6645
gen 6646
mp 5982 6070 6647
intro 6648
dne 6649
intro 6650
= 25 173
imp 6652 89
all 6653
imp 6654 89
imp 191 113
imp 6655 6656
spec 129 198 6266
spec 6657 17 6658
spec 107 1 1299
mp 107 6659 6660
mp 794 6661 1299
mp 702 6651 6662
intro 6663
intro 6664
gen 6665
mp 6006 6069 6666
mp 5985 5993 6667
intro 6668
intro 6669
intro 6670
gen 6671
gen 6672
gen 6673
gen 6674
mp 940 5972 6675
intro 6676
mp 252 1299 1299
intro 6678
intro 6679
mp 254 1299 6680
intro 6681
dne 6682
+ 5 247
= 6684 132
spec 6261 247 1299
* 5 399
+ 17 6687
= 6688 1
= 1 331
refl 132
law 6691
subst 6690 132 248 1299 6692
spec 1591 247 1592
subst 6689 248 132 6693 6694
mp 6685 6686 6695
intro 6696
mp 6263 1299 6697
intro 6698
gen 6699
mp 251 6683 6700
intro 6701
dne 6702
intro 6703
gen 6704
gen 6705
gen 6706
gen 6707
mp 907 6677 6708
intro 6709
= 7 132
imp 6711 89
all 6712
imp 6713 89
* 6 331
s 6715
* 6716 1
* 1445 17
s 6718
= 6717 6719
imp 6720 89
all 6721
imp 6722 89
imp 6714 6723
all 6724
imp 6725 89
all 6726
imp 209 606
imp 667 6728
all 6729
* 6 256
s 6731
* 6732 1
* 4399 17
s 6734
= 6733 6735
imp 6736 89
all 6737
imp 6738 89
imp 794 6739
all 6740
imp 6741 89
all 6742
imp 6743 89
imp 6730 6744
imp 743 6745
spec 811 17 1299
spec 6746 5 6747
mp 849 6748 1299
mp 852 6749 1299
= 449 1445
imp 6751 89
all 6752
imp 6753 89
+ 6112 117
= 5 6755
imp 6756 89
all 6757
imp 6758 89
imp 6759 89
imp 6754 6760
imp 6761 89
imp 973 5740
imp 958 6763
all 6764
all 6765
imp 6766 89
imp 6762 6767
imp 6768 89
imp 6769 89
all 6770
imp 6771 89
* 399 5
s 6773
* 398 331
+ 6775 17
* 6774 6776
+ 331 6777
= 6778 405
imp 6779 89
all 6780
imp 6781 89
imp 6782 89
imp 403 6783
imp 6784 89
* 6138 117
s 6786
* 6137 432
+ 6788 132
* 6787 6789
+ 432 6790
= 6791 871
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
imp 869 6796
imp 6797 89
imp 878 6798
imp 863 6799
all 6800
all 6801
imp 6802 89
imp 6785 6803
imp 6804 89
s 384
* 241 132
+ 6807 5
* 6806 6808
+ 132 6809
spec 6770 6810 1299
= 25 398
imp 6812 89
all 6813
imp 6814 89
imp 126 4685
spec 180 5 1299
spec 6816 241 6817
= 133 398
imp 6819 89
all 6820
imp 6821 89
= 25 132
imp 6823 89
all 6824
imp 6825 89
= 118 331
imp 6827 89
all 6828
imp 6829 89
imp 3319 126
imp 6830 6831
= 133 17
imp 6833 89
all 6834
imp 6835 89
imp 113 911
imp 6836 6837
all 6838
spec 130 5 1299
spec 6839 117 6840
spec 6832 241 6841
mp 6826 6842 1299
+ 4265 1
= 6844 398
imp 6845 89
all 6846
imp 6847 89
= 133 4265
imp 6849 89
all 6850
imp 6851 89
* 51 331
= 2625 6853
imp 6854 89
all 6855
imp 6856 89
+ 6853 1
= 6858 5
imp 6859 89
all 6860
imp 6861 89
imp 6862 3319
imp 6857 6863
= 2637 17
imp 6865 89
all 6866
imp 6867 89
imp 113 5525
imp 6868 6869
all 6870
spec 130 117 1299
spec 6871 1491 6872
spec 6864 241 6873
= 117 1491
spec 3341 1491 3342
= 1 4265
spec 56 117 1299
refl 1491
law 6879
subst 6877 1491 117 6878 6880
mp 6875 6876 6881
mp 6852 6874 6882
= 133 132
imp 6884 89
all 6885
imp 6886 89
= 221 352
imp 6888 89
all 6889
imp 6890 89
= 221 329
imp 6892 89
all 6893
imp 6894 89
= 6858 337
imp 6896 89
all 6897
imp 6898 89
imp 3319 6899
imp 6895 6900
= 221 332
imp 6902 89
all 6903
imp 6904 89
+ 1489 1
= 6906 576
imp 6907 89
all 6908
imp 6909 89
imp 113 6910
imp 6905 6911
all 6912
= 6906 153
imp 6914 89
all 6915
imp 6916 89
imp 113 6917
imp 849 6918
all 6919
all 6920
spec 162 51 1299
spec 6921 173 6922
spec 6913 117 6923
spec 6901 117 6924
spec 480 17 1299
mp 6891 6925 6926
spec 97 117 1299
mp 6887 6927 6928
mp 6848 6883 6929
mp 6822 6843 6930
mp 6815 6818 6931
mp 403 1299 6932
* 1 6808
+ 6934 132
* 6935 242
+ 6936 5
= 6810 6937
spec 6780 6935 1299
s 826
* 6940 6776
+ 331 6941
* 1 6776
+ 6943 331
* 6944 399
+ 6945 17
= 6942 6946
* 1445 1
s 6948
* 1444 256
+ 6950 5
* 6949 6951
+ 256 6952
* 1 6951
+ 6954 256
* 6955 1445
+ 6956 5
= 6953 6957
all 6958
* 6138 1
s 6960
* 6137 17
+ 6962 5
* 6961 6963
+ 17 6964
* 1 6963
+ 6966 17
* 6967 6138
+ 6968 5
= 6965 6969
all 6970
all 6971
spec 824 241 1299
spec 6972 132 6973
spec 6959 5 6974
spec 6947 1 6975
mp 6938 6939 6976
intro 6977
mp 6782 6933 6978
intro 6979
mp 6785 1299 6980
* 865 1
= 6982 6790
imp 6983 89
all 6984
imp 6985 89
* 5228 1
= 6987 5
imp 6988 89
all 6989
imp 6990 89
+ 510 5
= 6992 5265
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
imp 5264 6997
imp 6998 89
imp 6991 6999
imp 5272 7000
+ 6950 117
* 6719 7002
= 174 5274
imp 7004 89
all 7005
imp 7006 89
+ 5279 17
= 559 7008
imp 7009 89
all 7010
imp 7011 89
imp 7012 89
imp 7007 7013
imp 7014 89
* 5274 1
= 7016 5
imp 7017 89
all 7018
imp 7019 89
+ 559 5
= 7021 7008
imp 7022 89
all 7023
imp 7024 89
imp 7025 89
imp 7007 7026
imp 7027 89
imp 7020 7028
imp 7015 7029
all 7030
= 174 5864
imp 7032 89
all 7033
imp 7034 89
+ 5869 17
= 1672 7036
imp 7037 89
all 7038
imp 7039 89
imp 7040 89
imp 7035 7041
imp 7042 89
* 5864 1
= 7044 5
imp 7045 89
all 7046
imp 7047 89
+ 1672 5
= 7049 7036
imp 7050 89
all 7051
imp 7052 89
imp 7053 89
imp 7035 7054
imp 7055 89
imp 7048 7056
imp 7043 7057
all 7058
all 7059
= 1790 405
imp 7061 89
all 7062
imp 7063 89
imp 7064 89
imp 403 7065
imp 7066 89
+ 1790 5
= 7068 405
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
imp 403 7073
imp 7074 89
imp 830 7075
imp 7067 7076
all 7077
all 7078
all 7079
spec 844 256 1299
spec 7080 331 7081
spec 7060 5 7082
spec 7031 1 7083
spec 7001 7003 7084
mp 878 7085 1299
= 6982 6787
imp 7087 89
all 7088
imp 7089 89
* 505 432
s 7091
* 7092 132
s 7093
= 6987 7094
imp 7095 89
all 7096
imp 7097 89
* 7094 5
= 6987 7099
imp 7100 89
all 7101
imp 7102 89
imp 7098 7103
= 7016 17
imp 7105 89
all 7106
imp 7107 89
= 7016 69
imp 7109 89
all 7110
imp 7111 89
imp 7108 7112
all 7113
spec 687 6716 1299
spec 7114 6719 7115
spec 7104 7002 7116
= 7 256
imp 7118 89
all 7119
imp 7120 89
* 6 432
s 7122
* 7123 1
= 7124 7094
imp 7125 89
all 7126
imp 7127 89
imp 7121 7128
spec 7129 5 1299
mp 863 7130 1299
mp 7090 7117 7131
mp 6986 7086 7132
intro 7133
intro 7134
gen 7135
gen 7136
mp 6802 6981 7137
intro 7138
mp 6805 6811 7139
intro 7140
mp 6772 1299 7141
intro 7142
gen 7143
mp 6727 6750 7144
intro 7145
dne 7146
intro 7147
intro 7148
intro 7149
gen 7150
gen 7151
gen 7152
gen 7153
mp 902 6710 7154
intro 7155
mp 403 1299 1299
intro 7157
intro 7158
mp 411 1299 7159
intro 7160
dne 7161
mp 403 1299 7162
mp 409 1299 1299
intro 7164
intro 7165
mp 411 1299 7166
intro 7167
dne 7168
+ 256 17
= 7170 6755
imp 7171 89
all 7172
imp 7173 89
= 6948 17
imp 7175 89
all 7176
+ 6143 132
= 2279 7178
imp 7179 89
all 7180
imp 7181 89
* 8 1445
+ 7183 117
= 7170 7184
spec 7180 8 1299
* 18 6138
+ 7187 132
= 1485 7188
* 5 1445
+ 7190 117
= 1 432
refl 256
law 7193
subst 7192 256 7191 1299 7194
* 17 6138
+ 7196 132
+ 7197 1
= 7198 7188
* 6138 5
= 1 7200
refl 6948
law 7202
subst 7201 6948 17 1299 7203
subst 3209 17 6948 7204 3211
+ 7197 7200
= 7206 1
* 132 331
* 1 7208
* 1 331
* 5 7208
* 5 331
+ 7212 117
+ 7211 7213
+ 5 7214
+ 7210 7215
+ 7209 7216
+ 1 7217
= 1 7188
= 7188 1
+ 7211 7212
+ 5 7221
+ 7210 7222
+ 7209 7223
+ 1 7224
+ 7225 117
* 331 256
* 5 7227
* 5 256
* 17 7227
* 17 256
+ 7230 7231
+ 17 7232
+ 7229 7233
+ 7228 7234
+ 5 7235
+ 7236 132
= 7237 1
+ 7224 117
+ 1 7239
+ 7235 132
+ 5 7241
= 7242 8
= 7241 1
+ 7223 117
+ 7209 7245
+ 7234 132
+ 7228 7247
+ 7228 1
= 7248 7249
= 7247 1
+ 7222 117
+ 7210 7252
+ 7233 132
+ 7229 7254
+ 7229 1
= 7255 7256
= 7254 1
+ 7221 117
+ 5 7259
+ 7232 132
+ 17 7261
= 7262 25
+ 7232 1
+ 7231 1
+ 7230 7265
= 7264 7266
* 256 432
* 117 7268
+ 7269 5
+ 7270 1
+ 7269 8
= 7271 7272
all 7273
spec 23 7211 1299
spec 7274 7212 7275
spec 7267 117 7276
refl 7260
law 7278
subst 7263 7259 7214 7277 7279
+ 7233 1
+ 17 7264
= 7281 7282
+ 117 8
= 164 7284
all 7285
spec 23 5 1299
spec 7286 7221 7287
spec 7283 117 7288
subst 7258 7260 7215 7280 7289
refl 7253
law 7291
subst 7257 7252 7215 7290 7292
+ 7234 1
+ 7229 7281
= 7294 7295
* 17 432
+ 7297 5
+ 7298 1
+ 7297 8
= 7299 7300
all 7301
spec 23 7210 1299
spec 7302 7222 7303
spec 7296 117 7304
subst 7251 7253 7216 7293 7305
refl 7246
law 7307
subst 7250 7245 7216 7306 7308
+ 7235 1
+ 7228 7294
= 7310 7311
* 17 7268
+ 7313 5
+ 7314 1
+ 7313 8
= 7315 7316
all 7317
spec 23 7209 1299
spec 7318 7223 7319
spec 7312 117 7320
subst 7244 7246 7217 7309 7321
refl 7240
law 7323
subst 7243 7239 7217 7322 7324
+ 7236 1
+ 5 7310
= 7326 7327
spec 22 7224 2986
spec 7328 117 7329
subst 7238 7240 7218 7325 7330
= 7188 2942
= 7187 1
+ 7208 331
+ 51 7334
* 13 7335
+ 5 17
+ 7227 256
+ 51 7338
* 7337 7339
= 7340 1
+ 7209 7210
+ 1 7342
+ 7343 7222
+ 7228 7229
+ 5 7345
+ 7346 7233
= 7347 1
+ 7342 7222
+ 1 7349
+ 7345 7233
+ 5 7351
= 7352 8
+ 7345 1
+ 7228 7256
= 7354 7355
spec 7318 7210 7319
spec 7356 7222 7357
refl 7350
law 7359
subst 7353 7349 7224 7358 7360
+ 7346 1
+ 5 7354
= 7362 7363
spec 22 7342 2986
spec 7364 7222 7365
subst 7348 7350 7225 7361 7366
* 1 7335
* 5 7335
+ 7368 7369
* 5 7339
* 17 7339
+ 7371 7372
= 7373 1
+ 7343 7369
+ 7346 7372
= 7376 7362
= 7372 1
* 5 51
* 5 7334
+ 7379 7380
* 17 51
* 17 7338
+ 7382 7383
= 7384 1
+ 5 7380
+ 17 7383
= 7387 25
+ 7227 1
* 17 7389
+ 7230 70
= 7390 7391
* 117 8
+ 153 676
= 7393 7394
all 7395
spec 74 5 1299
spec 7396 7208 7397
spec 7392 331 7398
refl 7386
law 7400
subst 7388 7380 7221 7399 7401
+ 1 7383
= 7384 7403
spec 53 5 1299
refl 7381
law 7406
subst 7404 7379 5 7405 7407
subst 7385 7386 7222 7402 7408
* 17 221
+ 7382 70
= 7410 7411
spec 7396 51 7397
spec 7412 7334 7413
subst 7378 7381 7222 7409 7414
refl 7375
law 7416
subst 7377 7369 7222 7415 7417
+ 1 7372
= 7373 7419
= 7371 1
* 1 7334
+ 52 7422
* 5 7338
+ 7379 7424
= 7425 1
+ 1 7422
+ 5 7424
= 7428 8
* 5 7389
+ 7228 59
= 7430 7431
spec 74 1 1299
spec 73 7208 7433
spec 7432 331 7434
refl 7427
law 7436
subst 7429 7422 7342 7435 7437
+ 1 7424
= 7425 7439
spec 53 1 1299
refl 7423
law 7442
subst 7440 52 1 7441 7443
subst 7426 7427 7343 7438 7444
* 5 221
+ 7379 59
= 7446 7447
spec 73 51 7433
spec 7448 7334 7449
subst 7421 7423 7343 7445 7450
refl 7370
law 7452
subst 7420 7368 7343 7451 7453
subst 7374 7375 7344 7418 7454
* 7337 1
+ 59 70
= 7456 7457
spec 80 1 1299
spec 79 5 7459
spec 7458 7335 7460
subst 7341 7370 7344 7455 7461
subst 7341 7344 7225 7367 7462
* 13 1445
* 7337 6138
= 7465 7456
= 6138 1
+ 7334 51
+ 7338 51
= 7469 1
+ 51 331
+ 7208 7471
+ 7227 221
+ 51 7389
= 7473 7474
+ 7268 8
+ 7268 1
+ 5 7477
= 7476 7478
all 7479
spec 34 7208 1299
spec 7480 51 7481
spec 7475 331 7482
+ 7208 2688
+ 256 51
+ 7227 7485
= 7486 7389
+ 1 256
= 2637 7488
spec 15 331 1299
spec 7489 51 7490
refl 7484
law 7492
subst 7487 2688 7471 7491 7493
+ 7338 1
+ 7227 2637
= 7495 7496
+ 7268 5
+ 7498 1
= 7499 7476
all 7500
spec 23 7208 1299
spec 7501 331 7502
spec 7497 51 7503
subst 7470 7484 7472 7494 7504
subst 7470 7472 7335 7483 7505
s 7334
= 1 7469
+ 7334 0
s 7509
+ 7338 0
s 7511
= 7512 198
add0 7334
law 7514
refl 7510
law 7516
subst 7513 7509 7334 7515 7517
addS 7334 0
law 7519
subst 7470 7510 7507 7518 7520
refl 7468
law 7522
subst 7508 7468 7507 7521 7523
= 6138 198
= 6137 1
* 2674 331
* 7471 256
= 7528 1
+ 331 7208
spec 7489 7208 7490
+ 6853 7208
* 51 256
+ 7533 7227
+ 1 7227
= 7534 7535
spec 56 331 1299
refl 7532
law 7538
subst 7536 6853 331 7537 7539
* 7471 1
+ 55 3193
= 7541 7542
spec 1502 132 1503
spec 7543 331 7544
subst 7529 7532 7530 7540 7545
subst 7529 7530 7334 7531 7546
* 1 256
= 6137 7548
= 332 1
= 1 2688
= 2688 1
+ 132 0
s 7553
= 1942 198
add0 132
law 7556
refl 7554
law 7558
subst 7555 7553 132 7557 7559
addS 132 0
law 7561
subst 7552 7554 329 7560 7562
refl 2686
law 7564
subst 7551 2686 329 7563 7565
subst 7550 2686 2674 2691 7566
refl 1444
law 7568
subst 7549 329 2674 7567 7569
subst 7526 7527 7334 7547 7570
refl 1445
law 7572
subst 7525 1444 7334 7571 7573
subst 7467 7507 7468 7524 7574
subst 7467 7468 7335 7506 7575
refl 7464
law 7577
subst 7466 1445 7335 7576 7578
= 7187 6143
spec 1591 1 1592
refl 7183
law 7582
subst 7580 8 13 7581 7583
subst 7333 7464 7336 7579 7584
subst 7333 7336 7225 7463 7585
refl 7184
law 7587
subst 7332 7183 7225 7586 7588
subst 7220 7226 7218 7331 7589
subst 7219 7184 7218 7590 7588
+ 7215 7343
+ 7231 132
+ 7230 7593
+ 17 7594
+ 7595 7346
= 7596 1
+ 7210 7214
+ 7209 7598
+ 1 7599
+ 5 7600
+ 7229 7594
+ 7228 7602
+ 5 7603
+ 17 7604
= 7605 1
+ 5 7599
+ 1 7607
+ 17 7603
+ 5 7609
= 7610 8
= 7609 1
+ 5 7598
+ 7209 7613
+ 17 7602
+ 7228 7615
= 7616 7249
+ 17 7256
+ 7229 25
= 7618 7619
+ 5 118
= 7284 7621
all 7622
spec 34 5 1299
spec 7623 7210 7624
spec 7620 7214 7625
refl 7614
law 7627
subst 7617 7613 7216 7626 7628
+ 17 7249
+ 7228 25
= 7630 7631
spec 7623 7209 7624
spec 7632 7598 7633
subst 7612 7614 7217 7629 7634
refl 7608
law 7636
subst 7611 7607 7217 7635 7637
spec 7623 1 7624
spec 32 7599 7639
subst 7606 7608 7218 7638 7640
+ 7214 7343
+ 5 7642
+ 7594 7346
+ 17 7644
= 7645 25
= 7644 1
+ 7210 7213
+ 7209 7648
+ 1 7649
+ 7211 7650
+ 7229 7593
+ 7228 7652
+ 5 7653
+ 7230 7654
= 7655 1
+ 7211 7649
+ 1 7657
+ 7230 7653
+ 5 7659
= 7660 8
= 7659 1
+ 7211 7648
+ 7209 7663
+ 7230 7652
+ 7228 7665
= 7666 7249
+ 7230 7256
+ 7230 1
+ 7229 7669
= 7668 7670
+ 7269 1
+ 5 7672
= 7272 7673
all 7674
spec 34 7211 1299
spec 7675 7210 7676
spec 7671 7213 7677
refl 7664
law 7679
subst 7667 7663 7598 7678 7680
+ 7230 7249
+ 7228 7669
= 7682 7683
spec 7675 7209 7676
spec 7684 7648 7685
subst 7662 7664 7599 7681 7686
refl 7658
law 7688
subst 7661 7657 7599 7687 7689
+ 7230 8
+ 5 7669
= 7691 7692
spec 7675 1 7676
spec 7693 7649 7694
subst 7656 7658 7600 7690 7695
+ 7213 7343
+ 7211 7697
+ 7593 7346
+ 7230 7699
= 7700 7669
= 7699 1
+ 7210 117
+ 7209 7703
+ 1 7704
+ 7212 7705
+ 7229 132
+ 7228 7707
+ 5 7708
+ 7231 7709
= 7710 1
+ 7212 7704
+ 1 7712
+ 7231 7708
+ 5 7714
= 7715 8
= 7714 1
+ 7212 7703
+ 7209 7718
+ 7231 7707
+ 7228 7720
= 7721 7249
+ 7231 7256
+ 7229 7265
= 7723 7724
* 117 432
+ 7726 8
+ 7726 1
+ 5 7728
= 7727 7729
all 7730
spec 34 7212 1299
spec 7731 7210 7732
spec 7725 117 7733
refl 7719
law 7735
subst 7722 7718 7648 7734 7736
+ 7231 7249
+ 7228 7265
= 7738 7739
spec 7731 7209 7732
spec 7740 7703 7741
subst 7717 7719 7649 7737 7742
refl 7713
law 7744
subst 7716 7712 7649 7743 7745
+ 7231 8
+ 5 7265
= 7747 7748
spec 7731 1 7732
spec 7749 7704 7750
subst 7711 7713 7650 7746 7751
+ 117 7343
+ 7212 7753
+ 132 7346
+ 7231 7755
= 7756 7265
= 7755 1
+ 117 7342
+ 1 7759
+ 132 7345
+ 5 7761
= 7762 8
= 7761 1
+ 117 7210
+ 7209 7765
+ 132 7229
+ 7228 7767
= 7768 7249
spec 2943 7210 2944
refl 7766
law 7771
subst 7769 7765 7703 7770 7772
+ 132 7249
+ 7228 133
= 7774 7775
spec 2955 7209 2956
spec 7776 7210 7777
subst 7764 7766 7704 7773 7778
refl 7760
law 7780
subst 7763 7759 7704 7779 7781
spec 2955 1 2956
spec 2681 7342 7783
subst 7758 7760 7705 7782 7784
refl 7754
law 7786
subst 7757 7753 7705 7785 7787
+ 7593 1
+ 7231 133
= 7789 7790
+ 7726 5
+ 7792 1
= 7793 7727
all 7794
spec 23 7212 1299
spec 7795 117 7796
spec 7791 7343 7797
subst 7702 7754 7706 7788 7798
subst 7702 7706 7650 7752 7799
refl 7698
law 7801
subst 7701 7697 7650 7800 7802
+ 7594 1
+ 7230 7789
= 7804 7805
spec 7274 7213 7275
spec 7806 7343 7807
subst 7647 7698 7651 7803 7808
subst 7647 7651 7600 7696 7809
refl 7643
law 7811
subst 7646 7642 7600 7810 7812
+ 7595 1
+ 17 7804
= 7814 7815
spec 7286 7214 7287
spec 7816 7343 7817
subst 7597 7643 7601 7813 7818
subst 7597 7601 7218 7641 7819
+ 7215 6948
+ 7595 7200
= 7822 7814
= 7200 1
* 7335 1
* 7339 5
= 7826 1
* 7334 1
+ 55 7828
* 7338 5
+ 222 7830
= 7831 1
+ 1 7828
+ 5 7830
= 7834 8
= 7830 1
* 7208 1
+ 7837 3193
* 7227 5
+ 7839 3438
= 7840 1
+ 7209 3193
+ 7228 3438
= 7843 7249
= 3204 7548
spec 66 331 1299
spec 7845 1 7846
refl 7842
law 7848
subst 7844 3193 7210 7847 7849
= 7840 3505
= 7839 1
* 132 7210
* 331 7229
= 7854 1
* 1 132
* 7856 331
* 7212 1
* 5 3193
= 7858 7859
spec 86 1 1299
spec 85 132 7861
spec 7860 331 7862
* 3185 331
* 3356 256
= 7865 7548
= 3193 7210
spec 66 132 1299
spec 7867 1 7868
refl 7864
law 7870
subst 7866 3185 7856 7869 7871
= 1 7865
* 3356 1
* 331 59
= 7874 7875
* 3438 1
* 256 59
= 7877 7878
all 7879
spec 86 132 1299
spec 7880 1 7881
spec 7876 331 7882
subst 7873 7864 7853 7883 7871
subst 7855 7864 7857 7872 7884
subst 7855 7857 7209 7863 7885
* 132 3193
* 331 3438
= 7888 3193
refl 7887
law 7890
subst 7889 3193 7210 7847 7891
* 7227 1
* 331 3204
= 7893 7894
spec 7880 331 7881
spec 7895 1 7896
subst 7852 7887 7853 7892 7897
subst 7852 7853 7209 7886 7898
refl 7838
law 7900
subst 7851 7837 7209 7899 7901
subst 7841 7842 7342 7850 7902
* 7338 1
+ 7893 3204
= 7904 7905
* 7498 1
* 7268 1
+ 7908 59
= 7907 7909
all 7910
spec 80 7208 1299
spec 7911 331 7912
spec 7906 1 7913
subst 7836 7838 7342 7903 7914
refl 7833
law 7916
subst 7835 7828 7342 7915 7917
+ 1 7830
= 7831 7919
spec 56 1 1299
refl 7829
law 7922
subst 7920 55 1 7921 7923
subst 7832 7833 7343 7918 7924
* 7339 1
+ 55 7904
= 7926 7927
spec 1502 7334 1503
spec 7928 1 7929
subst 7827 7829 7343 7925 7930
= 7200 64
subst 7932 1445 7335 7576 7203
subst 7824 7825 7343 7931 7933
refl 7821
law 7935
subst 7823 6948 7343 7934 7936
+ 1 7200
= 7206 7938
= 7197 1
= 7197 2942
= 7196 1
= 7196 70
refl 7190
law 7944
subst 7943 1445 7335 7576 7945
subst 7942 7369 7222 7415 7946
refl 7191
law 7948
subst 7941 7190 7222 7947 7949
subst 7940 7252 7215 7290 7950
+ 7191 6948
refl 7952
law 7953
subst 7939 7191 7215 7951 7954
subst 7207 7821 7592 7937 7955
subst 7207 7592 7218 7820 7956
subst 7207 7218 7184 7591 7957
subst 7199 6948 17 7205 7958
subst 7189 7191 256 7195 7959
mp 7185 7186 7960
intro 7961
mp 7182 1299 7962
intro 7963
gen 7964
mp 7177 1299 7965
intro 7966
dne 7967
mp 7174 1299 7968
intro 7969
gen 7970
mp 408 7169 7971
intro 7972
dne 7973
mp 835 7163 7974
intro 7975
intro 7976
intro 7977
gen 7978
gen 7979
gen 7980
gen 7981
gen 7982
mp 845 7156 7983
intro 7984
* 132 117
+ 7986 17
* 941 7987
+ 117 7988
= 7989 1
* 1 1474
* 17 117
* 1 7992
* 117 117
* 17 7994
* 1 7995
+ 17 7992
+ 5 7997
+ 7996 7998
+ 7993 7999
+ 7991 8000
+ 64 8001
* 5 7987
+ 8003 117
* 8004 329
+ 8005 17
= 1 8006
= 8006 1
+ 7996 7997
+ 7993 8009
+ 7991 8010
+ 64 8011
+ 8012 5
* 17 132
* 5 8014
* 5 1263
* 132 132
* 117 8017
* 5 8018
+ 117 1263
+ 8019 8020
+ 8016 8021
+ 8015 8022
+ 1581 8023
+ 8024 17
= 8025 1
+ 8011 5
+ 64 8027
+ 8023 17
+ 1581 8029
+ 1581 1
= 8030 8031
= 8029 1
+ 8010 5
+ 7991 8034
+ 8022 17
+ 8015 8036
+ 8015 1
= 8037 8038
= 8036 1
+ 8009 5
+ 7993 8041
+ 8021 17
+ 8016 8043
+ 8016 1
= 8044 8045
= 8043 1
+ 7997 5
+ 7996 8048
+ 8020 17
+ 8019 8050
+ 8019 1
= 8051 8052
= 8050 1
+ 5 7992
+ 17 8055
+ 117 25
+ 17 118
= 8057 8058
spec 2682 5 2683
spec 8059 7992 8060
+ 7992 5
+ 17 8062
+ 1263 17
+ 117 8064
= 8065 118
+ 1263 1
+ 1 1263
= 8067 8068
spec 15 7992 1299
spec 8069 5 8070
refl 8063
law 8072
subst 8066 8062 8055 8071 8073
+ 8020 1
+ 117 8067
= 8075 8076
spec 2701 7992 2702
spec 8077 5 8078
subst 8054 8063 8056 8074 8079
subst 8054 8056 7998 8061 8080
refl 8049
law 8082
subst 8053 8048 7998 8081 8083
+ 8021 1
+ 8019 8075
= 8085 8086
* 331 331
* 132 8088
* 17 8089
+ 8090 5
+ 8091 1
+ 8090 8
= 8092 8093
all 8094
spec 23 7996 1299
spec 8095 7997 8096
spec 8087 5 8097
subst 8047 8049 7999 8084 8098
refl 8042
law 8100
subst 8046 8041 7999 8099 8101
+ 8022 1
+ 8016 8085
= 8103 8104
* 17 7208
+ 8106 5
+ 8107 1
+ 8106 8
= 8108 8109
all 8110
spec 23 7993 1299
spec 8111 8009 8112
spec 8105 5 8113
subst 8040 8042 8000 8102 8114
refl 8035
law 8116
subst 8039 8034 8000 8115 8117
+ 8023 1
+ 8015 8103
= 8119 8120
* 17 1266
+ 8122 5
+ 8123 1
+ 8122 8
= 8124 8125
all 8126
spec 23 7991 1299
spec 8127 8010 8128
spec 8121 5 8129
subst 8033 8035 8001 8118 8130
refl 8028
law 8132
subst 8032 8027 8001 8131 8133
+ 8024 1
+ 1581 8119
= 8135 8136
+ 8062 1
+ 7992 8
= 8138 8139
all 8140
spec 23 64 1299
spec 8141 8011 8142
spec 8137 5 8143
subst 8026 8028 8002 8134 8144
= 8006 42
= 8005 1
+ 7993 17
+ 64 8148
* 8149 2619
+ 8016 117
+ 1581 8151
* 8152 2674
= 8153 1
+ 64 7991
+ 8155 8010
+ 1581 8015
+ 8157 1
+ 1581 8038
= 8158 8159
spec 8141 7991 8142
spec 8160 8010 8161
* 64 2619
* 8148 2619
+ 8163 8164
* 1581 2674
* 8151 2674
+ 8166 8167
= 8168 1
+ 8155 8164
+ 8157 8167
= 8171 8158
= 8167 1
+ 7993 7996
+ 8174 7997
+ 8016 8019
+ 8176 1
+ 8016 8052
= 8177 8178
spec 8111 7996 8112
spec 8179 7997 8180
* 7993 2619
* 17 2619
+ 8182 8183
* 8016 2674
* 117 2674
+ 8185 8186
= 8187 1
+ 8174 8183
+ 8176 8186
= 8190 8177
= 8186 1
+ 7382 7992
* 117 51
+ 8194 1263
= 8195 8068
spec 53 17 1299
refl 8193
law 8198
subst 8196 7382 17 8197 8199
* 117 221
+ 8194 676
= 8201 8202
= 3600 3605
all 8204
spec 74 17 1299
spec 8205 51 8206
spec 8203 117 8207
subst 8192 8193 7997 8200 8208
refl 8189
law 8210
subst 8191 8183 7997 8209 8211
+ 1 8186
= 8187 8213
= 8185 1
* 7993 51
* 7993 117
+ 8216 8217
* 8016 51
* 8016 132
+ 8219 8220
= 8221 1
+ 7993 8217
+ 8016 8220
= 8224 8045
= 8220 1
* 7992 117
* 1 8227
* 1263 132
* 5 8229
= 8230 59
* 1263 1
* 117 3185
= 8232 8233
* 3426 1
* 132 59
= 8235 8236
all 8237
spec 86 17 1299
spec 8238 117 8239
spec 8234 117 8240
refl 8228
law 8242
subst 8231 8227 7995 8241 8243
* 8016 1
* 5 8232
= 8245 8246
spec 85 7992 7861
spec 8247 117 8248
subst 8226 8228 7996 8244 8249
refl 8223
law 8251
subst 8225 8217 7996 8250 8252
+ 1 8220
= 8221 8254
spec 53 7993 1299
refl 8218
law 8257
subst 8255 8216 7993 8256 8258
subst 8222 8223 8174 8253 8259
* 8016 221
+ 8219 8245
= 8261 8262
* 8106 8
* 8106 5
* 8106 1
+ 8265 8266
= 8264 8267
all 8268
spec 74 7993 1299
spec 8269 51 8270
spec 8263 117 8271
subst 8215 8218 8174 8260 8272
refl 8184
law 8274
subst 8214 8182 8174 8273 8275
subst 8188 8189 8175 8212 8276
* 8151 1
+ 8245 676
= 8278 8279
* 8107 1
+ 8266 59
= 8281 8282
all 8283
spec 80 7993 1299
spec 8284 17 8285
spec 8280 2619 8286
subst 8173 8184 8175 8277 8287
subst 8173 8175 8010 8181 8288
refl 8170
law 8290
subst 8172 8164 8010 8289 8291
+ 1 8167
= 8168 8293
= 8166 1
* 64 51
* 64 117
+ 8296 8297
* 1581 51
* 1581 132
+ 8299 8300
= 8301 1
+ 64 8297
+ 1581 8300
= 8304 8031
* 1581 1
* 5 70
= 8306 8307
spec 85 5 7861
spec 8308 117 8309
refl 8303
law 8311
subst 8305 8297 7991 8310 8312
+ 1 8300
= 8301 8314
spec 53 64 1299
refl 8298
law 8317
subst 8315 8296 64 8316 8318
subst 8302 8303 8155 8313 8319
* 1581 221
+ 8299 8306
= 8321 8322
* 7992 8
* 7992 5
* 7992 1
+ 8325 8326
= 8324 8327
all 8328
spec 74 64 1299
spec 8329 51 8330
spec 8323 117 8331
subst 8295 8298 8155 8320 8332
refl 8165
law 8334
subst 8294 8163 8155 8333 8335
subst 8169 8170 8156 8292 8336
* 8152 1
+ 8306 8278
= 8338 8339
* 8062 1
+ 8326 59
= 8341 8342
all 8343
spec 80 64 1299
spec 8344 8148 8345
spec 8340 2619 8346
subst 8154 8165 8156 8337 8347
subst 8154 8156 8012 8162 8348
* 8149 352
* 8152 329
= 8351 8338
= 329 1
= 1 2686
= 2686 1
= 7554 198
add0 117
law 8357
refl 2653
law 8359
subst 8356 2152 117 8358 8360
addS 117 0
law 8362
subst 8355 2653 352 8361 8363
refl 2649
law 8365
subst 8354 2649 352 8364 8366
subst 8353 2649 2619 2980 8367
refl 8350
law 8369
subst 8352 352 2619 8368 8370
* 1 329
= 8005 8372
= 8004 1
+ 64 7993
+ 8375 17
+ 1581 8016
+ 8377 1
+ 1581 8045
= 8378 8379
spec 8141 7993 8142
spec 8380 17 8381
= 8004 1485
= 8003 1
* 1 8055
* 5 25
+ 1581 59
= 8386 8387
spec 73 5 7433
spec 8388 7992 8389
= 8003 59
= 7987 1
= 7987 42
= 3185 7856
spec 66 117 1299
spec 8394 17 8395
refl 814
law 8397
subst 8393 732 7992 8396 8398
subst 8392 8062 8055 8071 8399
refl 817
law 8401
subst 8391 814 8055 8400 8402
subst 8384 8385 8375 8390 8403
refl 818
law 8405
subst 8383 817 8375 8404 8406
subst 8374 8376 8149 8382 8407
refl 819
law 8409
subst 8373 818 8149 8408 8410
subst 8147 8350 8150 8371 8411
subst 8147 8150 8012 8349 8412
refl 820
law 8414
subst 8146 819 8012 8413 8415
subst 8008 8013 8002 8145 8416
subst 8007 820 8002 8417 8415
+ 7996 8055
+ 7993 8419
+ 7991 8420
+ 64 8421
+ 17 8422
+ 17 1263
+ 8019 8424
+ 8016 8425
+ 8015 8426
+ 1581 8427
+ 117 8428
= 8429 1
+ 17 8421
+ 64 8431
+ 117 8427
+ 1581 8433
= 8434 8031
= 8433 1
+ 17 8420
+ 7991 8437
+ 117 8426
+ 8015 8439
= 8440 8038
= 8439 1
+ 17 8419
+ 7993 8443
+ 117 8425
+ 8016 8445
= 8446 8045
= 8445 1
+ 7996 8056
+ 117 8424
+ 8019 8450
= 8451 8052
refl 8449
law 8453
subst 8452 8056 7998 8061 8454
+ 117 8052
+ 8019 118
= 8456 8457
spec 2682 7996 2683
spec 8458 8055 8459
subst 8448 8449 7999 8455 8460
refl 8444
law 8462
subst 8447 8443 7999 8461 8463
+ 117 8045
+ 8016 118
= 8465 8466
spec 2682 7993 2683
spec 8467 8419 8468
subst 8442 8444 8000 8464 8469
refl 8438
law 8471
subst 8441 8437 8000 8470 8472
+ 117 8038
+ 8015 118
= 8474 8475
spec 2682 7991 2683
spec 8476 8420 8477
subst 8436 8438 8001 8473 8478
refl 8432
law 8480
subst 8435 8431 8001 8479 8481
+ 117 8031
+ 1581 118
= 8483 8484
spec 2682 64 2683
spec 8485 8421 8486
subst 8430 8432 8002 8482 8487
= 7989 118
= 7988 1
+ 1 1508
+ 51 8491
* 8492 8055
* 5 132
+ 5 8494
+ 51 8495
* 8496 8424
= 8497 1
+ 7991 8174
+ 64 8499
+ 8055 8500
+ 8015 8176
+ 1581 8502
+ 8424 8503
= 8504 1
+ 7996 7992
+ 7993 8506
+ 7991 8507
+ 64 8508
+ 5 8509
+ 8019 1263
+ 8016 8511
+ 8015 8512
+ 1581 8513
+ 17 8514
= 8515 1
+ 5 8508
+ 64 8517
+ 17 8513
+ 1581 8519
= 8520 8031
= 8519 1
+ 5 8507
+ 7991 8523
+ 17 8512
+ 8015 8525
= 8526 8038
= 8525 1
+ 5 8506
+ 7993 8529
+ 17 8511
+ 8016 8531
= 8532 8045
+ 17 8052
+ 8019 25
= 8534 8535
spec 7623 7996 7624
spec 8536 7992 8537
refl 8530
law 8539
subst 8533 8529 8419 8538 8540
+ 17 8045
+ 8016 25
= 8542 8543
spec 7623 7993 7624
spec 8544 8506 8545
subst 8528 8530 8420 8541 8546
refl 8524
law 8548
subst 8527 8523 8420 8547 8549
+ 17 8038
+ 8015 25
= 8551 8552
spec 7623 7991 7624
spec 8553 8507 8554
subst 8522 8524 8421 8550 8555
refl 8518
law 8557
subst 8521 8517 8421 8556 8558
+ 17 8031
+ 1581 25
= 8560 8561
spec 7623 64 7624
spec 8562 8508 8563
subst 8516 8518 8422 8559 8564
+ 7992 8500
+ 5 8566
+ 1263 8503
+ 17 8568
= 8569 25
= 8568 1
+ 7992 8499
+ 64 8572
+ 1263 8502
+ 1581 8574
= 8575 8031
= 8574 1
+ 7992 8174
+ 7991 8578
+ 1263 8176
+ 8015 8580
= 8581 8038
= 8580 1
+ 7992 7996
+ 7993 8584
+ 1263 8019
+ 8016 8586
= 8587 8045
spec 8069 7996 8070
refl 8585
law 8590
subst 8588 8584 8506 8589 8591
+ 1263 8045
+ 8016 8067
= 8593 8594
+ 7208 8
+ 7208 1
+ 5 8597
= 8596 8598
all 8599
spec 34 7992 1299
spec 8600 7993 8601
spec 8595 7996 8602
subst 8583 8585 8507 8592 8603
refl 8579
law 8605
subst 8582 8578 8507 8604 8606
+ 1263 8038
+ 8015 8067
= 8608 8609
spec 8600 7991 8601
spec 8610 8174 8611
subst 8577 8579 8508 8607 8612
refl 8573
law 8614
subst 8576 8572 8508 8613 8615
+ 1263 8031
+ 1581 8067
= 8617 8618
spec 8600 64 8601
spec 8619 8499 8620
subst 8571 8573 8509 8616 8621
refl 8567
law 8623
subst 8570 8566 8509 8622 8624
+ 8424 1
+ 17 8067
= 8626 8627
spec 7286 7992 7287
spec 8628 8500 8629
subst 8505 8567 8510 8625 8630
subst 8505 8510 8422 8565 8631
* 51 8055
* 8491 8055
+ 8633 8634
* 51 8424
* 8495 8424
+ 8636 8637
= 8638 1
+ 8055 8634
+ 8424 8637
= 8641 8626
= 8637 1
+ 7991 7996
+ 8375 8644
+ 8015 8019
+ 8377 8646
= 8647 1
+ 7993 8644
+ 64 8649
+ 8016 8646
+ 1581 8651
= 8652 8031
+ 8016 8038
+ 8015 8045
= 8654 8655
+ 8106 1
+ 5 8657
= 8109 8658
all 8659
spec 34 7993 1299
spec 8660 7991 8661
spec 8656 7996 8662
refl 8650
law 8664
subst 8653 8649 8499 8663 8665
spec 8380 8644 8381
subst 8648 8650 8500 8666 8667
* 1508 8055
+ 8385 8669
* 5 8424
* 8494 8424
+ 8671 8672
= 8673 1
+ 8375 8669
+ 8377 8672
= 8676 8378
= 8672 1
* 1508 5
* 1508 7992
+ 8679 8680
* 8494 17
* 8494 1263
+ 8682 8683
= 8684 1
+ 7991 8680
+ 8015 8683
= 8687 8038
= 8683 1
* 117 7992
* 1 8690
* 132 1263
* 5 8692
= 8693 59
= 8692 1
* 732 117
* 7986 132
= 8697 7856
refl 8696
law 8699
subst 8698 732 7992 8396 8700
= 1 8697
* 7986 1
* 132 676
= 8703 8704
all 7876
spec 86 117 1299
spec 8706 17 8707
spec 8705 117 8708
subst 8702 8696 8690 8709 8700
subst 8695 8696 8227 8701 8710
subst 8695 8227 7995 8241 8711
refl 8691
law 8713
subst 8694 8690 7995 8712 8714
* 8494 1
* 5 3185
= 8716 8717
spec 85 117 7861
spec 8718 7992 8719
subst 8689 8691 7996 8715 8720
refl 8686
law 8722
subst 8688 8680 7996 8721 8723
+ 1 8683
= 8684 8725
= 8682 1
* 1 153
* 5 151
= 8729 59
spec 8394 5 8395
refl 8728
law 8732
subst 8730 153 1474 8731 8733
spec 8718 5 8719
subst 8727 8728 7991 8734 8735
refl 8681
law 8737
subst 8726 8679 7991 8736 8738
subst 8685 8686 8644 8724 8739
* 8494 25
+ 8682 8716
= 8741 8742
* 17 331
* 8744 8
* 8744 5
* 8744 1
+ 8746 8747
= 8745 8748
all 8749
spec 74 1508 1299
spec 8750 5 8751
spec 8743 7992 8752
subst 8678 8681 8644 8740 8753
refl 8675
law 8755
subst 8677 8669 8644 8754 8756
+ 1 8672
= 8673 8758
refl 8670
law 8760
subst 8759 8385 8375 8390 8761
subst 8674 8675 8645 8757 8762
* 8495 1
+ 59 8716
= 8764 8765
spec 79 1508 7459
spec 8766 8055 8767
subst 8643 8670 8645 8763 8768
subst 8643 8645 8500 8668 8769
refl 8640
law 8771
subst 8642 8634 8500 8770 8772
+ 1 8637
= 8638 8774
= 8636 1
* 51 7992
+ 222 8777
* 51 1263
+ 1489 8779
= 8780 1
+ 5 8777
+ 17 8779
= 8783 25
spec 56 7992 1299
refl 8782
law 8786
subst 8784 8777 7992 8785 8787
+ 1 8779
= 8780 8789
refl 8778
law 8791
subst 8790 222 5 1598 8792
subst 8781 8782 8055 8788 8793
* 51 25
+ 1489 55
= 8795 8796
* 51 8
+ 222 55
= 8798 8799
all 8800
spec 74 51 1299
spec 8801 5 8802
spec 8797 7992 8803
subst 8776 8778 8055 8794 8804
refl 8635
law 8806
subst 8775 8633 8055 8805 8807
subst 8639 8640 8501 8773 8808
* 8496 1
+ 55 8764
= 8810 8811
spec 1502 8491 1503
spec 8812 8055 8813
subst 8498 8635 8501 8809 8814
subst 8498 8501 8422 8632 8815
* 8492 814
* 8496 7987
= 8818 8810
refl 8817
law 8820
subst 8819 814 8055 8400 8821
* 1 7987
= 7988 8823
= 941 1
+ 8491 51
+ 8495 51
= 8827 1
+ 51 1508
+ 1 8829
spec 2973 1508 2975
+ 1508 51
+ 1 8832
+ 8494 51
+ 5 8834
= 8835 8
+ 8494 1
+ 1 8494
= 8837 8838
spec 15 1508 1299
spec 8839 51 8840
refl 8833
law 8842
subst 8836 8832 8829 8841 8843
+ 8495 1
+ 5 8837
= 8845 8846
spec 22 1508 2986
spec 8847 51 8848
subst 8828 8833 8830 8844 8849
subst 8828 8830 8492 8831 8850
s 8491
= 1 8827
+ 8491 0
s 8854
+ 8495 0
s 8856
= 8857 198
add0 8491
law 8859
refl 8855
law 8861
subst 8858 8854 8491 8860 8862
addS 8491 0
law 8864
subst 8828 8855 8852 8863 8865
refl 8826
law 8867
subst 8853 8826 8852 8866 8868
= 941 198
= 337 1
* 2619 1
* 2674 5
= 8873 1
+ 55 676
+ 222 3426
= 8876 1
+ 1 676
+ 5 3426
= 8879 8
spec 8394 1 8395
refl 8878
law 8882
subst 8880 676 1508 8881 8883
+ 1 3426
= 8876 8885
refl 8875
law 8887
subst 8886 55 1 7921 8888
subst 8877 8878 8491 8884 8889
* 2674 1
+ 55 3185
= 8891 8892
spec 1502 117 1503
spec 8893 1 8894
subst 8874 8875 8491 8890 8895
= 337 64
refl 357
law 8898
subst 8897 352 2619 8368 8899
subst 8871 8872 8491 8896 8900
refl 813
law 8902
subst 8870 357 8491 8901 8903
subst 8825 8852 8826 8869 8904
subst 8825 8826 8492 8851 8905
refl 815
law 8907
subst 8824 813 8492 8906 8908
subst 8490 8817 8493 8822 8909
subst 8490 8493 8422 8816 8910
refl 816
law 8912
subst 8489 815 8422 8911 8913
subst 7990 8423 8002 8488 8914
subst 7990 8002 820 8418 8915
gen 8916
gen 8917
gen 8918
gen 8919
mp 825 7985 8920
intro 8921
imp 794 6723
all 8923
imp 8924 89
all 8925
imp 8926 89
imp 209 8927
all 8928
spec 8928 1 1299
spec 97 1 1299
mp 97 8930 8931
intro 8932
imp 369 6723
all 8934
imp 8935 89
all 8936
imp 8937 89
imp 325 8938
imp 8928 8939
all 8940
= 7 0
imp 8942 89
all 8943
imp 8944 89
imp 8945 803
all 8946
imp 8947 89
all 8948
imp 8949 89
imp 102 8950
ind 8928
s 1478
* 8953 1
* 242 0
s 8955
= 8954 8956
imp 8957 89
all 8958
imp 8959 89
imp 8945 8960
all 8961
spec 8948 0 1299
spec 186 1 1299
imp 102 191
imp 240 8965
= 449 17
imp 8967 89
all 8968
imp 8969 89
imp 113 4368
imp 8970 8971
all 8972
spec 130 198 1299
spec 8973 0 8974
spec 8966 1 8975
mp 8945 8976 1299
mp 102 8977 3589
mp 185 8964 8978
intro 8979
dne 8980
intro 8981
gen 8982
mp 8962 8963 8983
intro 8984
intro 8985
mp 8951 8952 8986
spec 6657 5 6658
mp 107 8988 6660
mp 325 8989 1299
mp 209 1299 8990
= 7 329
imp 8992 89
all 8993
imp 8994 89
* 6138 17
s 8996
= 6733 8997
imp 8998 89
all 8999
imp 9000 89
imp 8995 9001
all 9002
imp 9003 89
all 9004
imp 9005 89
= 1310 6949
imp 9007 89
all 9008
imp 9009 89
imp 9010 89
all 9011
= 118 117
imp 9013 89
all 9014
imp 9015 89
* 865 5
= 9017 6961
imp 9018 89
all 9019
imp 9020 89
imp 9021 89
all 9022
imp 9023 89
imp 6714 9024
imp 6887 9025
imp 6136 9026
imp 6133 9027
imp 5678 436
imp 667 9029
all 9030
* 960 5
s 6987
= 9032 9033
imp 9034 89
all 9035
imp 9036 89
imp 9037 89
all 9038
imp 9039 89
imp 325 9040
imp 6263 9041
imp 9031 9042
imp 6182 9043
all 9044
= 221 432
imp 9046 89
all 9047
imp 9048 89
imp 747 514
imp 667 9050
all 9051
* 992 5
* 5372 1
s 9054
= 9053 9055
imp 9056 89
all 9057
imp 9058 89
imp 9059 89
all 9060
imp 9061 89
imp 325 9062
imp 754 9063
imp 9052 9064
imp 9049 9065
all 9066
all 9067
spec 775 117 1299
spec 9068 17 9069
spec 9045 17 9070
spec 9028 5 9071
mp 743 9072 1299
mp 750 9073 1299
spec 97 17 1299
mp 9016 9074 9075
mp 1013 9076 1299
= 7 332
imp 9078 89
all 9079
imp 9080 89
* 7092 17
s 9082
= 7124 9083
imp 9084 89
all 9085
imp 9086 89
imp 9081 9087
all 9088
imp 9089 89
all 9090
imp 9091 89
= 7 505
imp 9093 89
all 9094
imp 9095 89
* 6407 1
* 6438 17
s 9098
= 9097 9099
imp 9100 89
all 9101
imp 9102 89
imp 9096 9103
all 9104
imp 9105 89
all 9106
imp 9107 89
* 132 9083
+ 9109 17
* 7092 9110
s 9111
= 7124 9112
imp 9113 89
all 9114
imp 9115 89
imp 9081 9116
all 9117
* 17 6949
+ 9119 1
spec 9106 9120 1299
* 992 1
= 9122 5
imp 9123 89
all 9124
imp 9125 89
s 7200
* 6787 9127
* 117 9127
+ 9129 5
* 6138 9130
s 9131
= 1 9112
* 7092 1
s 9134
* 132 9135
+ 9136 1
* 7092 9137
s 9138
* 7094 9135
= 9139 9140
* 6438 1
s 9142
* 5 9143
+ 9144 1
* 6438 9145
s 9146
* 6438 5
s 9148
* 9149 9143
= 9147 9150
all 9151
spec 786 6138 1299
spec 9152 117 9153
spec 9141 5 9154
refl 9132
law 9156
subst 9133 9132 9128 9155 9157
= 1 132
imp 9159 89
* 7094 9083
= 7124 9161
imp 9162 89
all 9163
imp 9164 89
* 6438 331
s 9166
= 9122 9167
imp 9168 89
all 9169
imp 9170 89
* 9167 5
= 9122 9172
imp 9173 89
all 9174
imp 9175 89
imp 9171 9176
= 7044 17
imp 9178 89
all 9179
imp 9180 89
= 7044 69
imp 9182 89
all 9183
imp 9184 89
imp 9181 9185
all 9186
* 198 256
s 9188
spec 687 9189 1299
spec 9187 6787 9190
spec 9177 9127 9191
= 7 331
imp 9193 89
all 9194
imp 9195 89
= 9097 9167
imp 9197 89
all 9198
imp 9199 89
imp 7121 9200
spec 9201 1 1299
spec 215 1 1299
spec 214 132 9203
spec 690 1 1299
spec 689 132 9205
mp 9081 9206 1299
mp 5518 9204 9207
mp 9160 9208 1299
mp 9196 9202 9209
mp 7128 9192 9210
mp 9165 1299 9211
intro 9212
* 6438 117
s 9214
* 9167 9215
= 9097 9216
imp 9217 89
all 9218
imp 9219 89
refl 1
law 9221
subst 1128 1 132 1299 9222
* 505 510
s 9224
* 9225 1
= 9226 5
imp 9227 89
all 9228
imp 9229 89
* 9127 6787
= 1 9161
* 7094 1
* 1 7094
= 9233 9234
spec 66 6787 1299
spec 9235 9127 9236
refl 9128
law 9238
subst 9232 9128 9231 9237 9239
* 5342 1
= 9241 9083
imp 9242 89
all 9243
imp 9244 89
= 9226 9215
imp 9246 89
all 9247
imp 9248 89
* 9215 5
= 9226 9250
imp 9251 89
all 9252
imp 9253 89
imp 9249 9254
* 1090 559
s 9256
* 9257 1
= 9258 17
imp 9259 89
all 9260
imp 9261 89
= 9258 69
imp 9263 89
all 9264
imp 9265 89
imp 9262 9266
all 9267
spec 687 5314 1299
spec 9268 9127 9269
spec 9255 6787 9270
* 5314 17
= 9272 9127
spec 9243 17 1299
mp 9273 9274 1299
intro 9275
mp 9245 9271 9276
subst 9230 9231 9128 9240 9277
subst 9220 132 1 9223 9278
mp 9165 1299 9279
intro 9280
mp 9160 9213 9281
intro 9282
dne 9283
subst 9126 9128 9132 9158 9284
intro 9285
gen 9286
mp 9118 9121 9287
intro 9288
mp 9108 1299 9289
intro 9290
gen 9291
mp 9009 1299 9292
intro 9293
dne 9294
mp 9092 1299 9295
intro 9296
gen 9297
mp 9012 9077 9298
intro 9299
dne 9300
mp 9006 1299 9301
intro 9302
gen 9303
mp 8926 8991 9304
intro 9305
dne 9306
intro 9307
intro 9308
gen 9309
mp 8941 8987 9310
mp 8929 8933 9311
intro 9312
intro 9313
gen 9314
gen 9315
mp 812 8922 9316
intro 9317
s 153
* 17 9319
+ 9320 5
* 117 9321
s 9322
= 9323 1
* 17 17
* 5 9325
* 1 9326
+ 1471 1581
+ 9327 9328
+ 51 9329
s 732
* 9331 9319
= 1 9332
= 9332 1
+ 51 1581
+ 51 1471
* 9335 9336
+ 51 7992
+ 51 1474
* 9338 9339
= 9340 1
+ 9327 1581
+ 9336 9342
* 5 7995
+ 9344 7992
+ 9339 9345
= 9346 1
+ 1471 9342
+ 51 9348
+ 1474 9345
+ 51 9350
= 9351 221
+ 9344 1
+ 1474 9353
+ 1474 1
+ 9344 9355
= 9354 9356
+ 8014 8
+ 8014 1
+ 5 9359
= 9358 9360
all 9361
spec 34 1471 1299
spec 9362 9327 9363
spec 9357 1581 9364
refl 9349
law 9366
subst 9352 9348 9329 9365 9367
+ 9339 1
+ 51 9355
= 9369 9370
+ 1482 1
= 9372 2972
all 9373
spec 23 51 1299
spec 9374 1471 9375
spec 9371 9342 9376
subst 9347 9349 9330 9368 9377
* 51 9336
* 1581 9336
+ 9379 9380
* 51 9339
* 7992 9339
+ 9382 9383
= 9384 1
+ 9336 9380
+ 9339 9383
= 9387 9369
= 9383 1
+ 1581 9327
+ 7992 1
+ 1 7992
= 9391 9392
spec 15 1581 1299
spec 9393 9327 9394
* 1581 1471
+ 8299 9396
* 7992 51
* 7992 1474
+ 9398 9399
= 9400 1
+ 1581 9396
+ 7992 9399
= 9403 9391
= 9399 1
* 1 9325
* 5 9406
* 5 7994
* 17 9408
= 9409 1
* 64 9325
spec 8308 9325 8309
* 59 9325
* 69 7994
* 1 7994
= 9414 9415
= 70 1471
spec 66 5 1299
spec 9417 1 9418
refl 9413
law 9420
subst 9416 59 64 9419 9421
= 1 9414
* 153 1
* 117 59
= 9424 9425
all 9426
spec 86 5 1299
spec 9427 1 9428
spec 84 9325 9429
subst 9423 9413 9407 9430 9421
subst 9410 9413 9411 9422 9431
subst 9410 9411 9327 9412 9432
* 17 1471
* 5 9434
* 117 1474
* 17 9436
= 9437 70
= 9436 1
* 1471 17
* 1474 1
* 5 676
= 9441 9442
spec 85 17 7861
spec 9443 17 9444
* 70 17
* 153 117
= 9447 1508
= 676 1508
spec 66 17 1299
spec 9449 1 9450
refl 9446
law 9452
subst 9448 70 1471 9451 9453
= 1 9447
spec 8238 1 8239
spec 9426 17 9456
subst 9455 9446 9434 9457 9453
subst 9439 9446 9440 9454 9458
subst 9439 9440 9406 9445 9459
refl 9435
law 9461
subst 9438 9434 9406 9460 9462
* 17 676
= 8326 9464
spec 9427 17 9428
spec 9465 1471 9466
subst 9405 9435 9407 9463 9467
subst 9405 9407 9327 9433 9468
refl 9402
law 9470
subst 9404 9396 9327 9469 9471
+ 1 9399
= 9400 9473
spec 53 1581 1299
refl 9397
law 9476
subst 9474 8299 1581 9475 9477
subst 9401 9402 9390 9472 9478
* 7992 221
+ 9398 8326
= 9480 9481
* 1263 8
* 1263 5
+ 9484 8232
= 9483 9485
all 9486
spec 74 1581 1299
spec 9487 51 9488
spec 9482 1471 9489
subst 9389 9397 9390 9479 9490
subst 9389 9390 9342 9395 9491
refl 9386
law 9493
subst 9388 9380 9342 9492 9494
+ 1 9383
= 9384 9496
= 9382 1
* 51 51
* 51 1471
+ 9499 9500
* 51 1474
+ 9499 9502
= 9503 1
+ 51 9500
+ 51 9502
= 9506 221
spec 56 1471 1299
refl 9505
law 9509
subst 9507 9500 1471 9508 9510
+ 1 9502
= 9503 9512
spec 56 51 1299
refl 9501
law 9515
subst 9513 9499 51 9514 9516
subst 9504 9505 9336 9511 9517
* 51 221
+ 9499 55
= 9519 9520
spec 8801 51 8802
spec 9521 1471 9522
subst 9498 9501 9336 9518 9523
refl 9381
law 9525
subst 9497 9379 9336 9524 9526
subst 9385 9386 9343 9495 9527
* 9338 1
+ 55 8326
= 9529 9530
spec 1502 1581 1503
spec 9531 9336 9532
subst 9341 9381 9343 9528 9533
subst 9341 9343 9330 9378 9534
* 9335 777
* 9338 9319
= 9537 9529
= 9319 1
+ 1471 51
= 9355 1493
spec 15 1471 1299
spec 9541 51 9542
s 1471
+ 1474 51
= 1 9545
= 9545 1
+ 1471 0
s 9548
+ 1474 0
s 9550
= 9551 198
add0 1471
law 9553
refl 9549
law 9555
subst 9552 9548 1471 9554 9556
addS 1471 0
law 9558
subst 9547 9549 9544 9557 9559
refl 9540
law 9561
subst 9546 9540 9544 9560 9562
= 9319 198
refl 777
law 9565
subst 9564 70 1471 9451 9566
subst 9539 9544 9540 9563 9567
subst 9539 9540 9336 9543 9568
refl 9536
law 9570
subst 9538 777 9336 9569 9571
* 1 9319
= 9332 9573
= 9331 1
+ 1581 51
spec 9393 51 9394
s 1581
+ 7992 51
= 1 9579
= 9579 1
+ 1581 0
s 9582
+ 7992 0
s 9584
= 9585 198
add0 1581
law 9587
refl 9583
law 9589
subst 9586 9582 1581 9588 9590
addS 1581 0
law 9592
subst 9581 9583 9578 9591 9593
refl 9576
law 9595
subst 9580 9576 9578 9594 9596
= 9331 198
spec 9449 5 9450
refl 782
law 9600
subst 9598 69 1581 9599 9601
subst 9575 9578 9576 9597 9602
subst 9575 9576 9335 9577 9603
refl 783
law 9605
subst 9574 782 9335 9604 9606
subst 9334 9536 9337 9572 9607
subst 9334 9337 9330 9535 9608
subst 9333 783 9330 9609 9606
+ 9329 51
+ 1474 7992
+ 9344 9612
+ 9613 51
= 9614 1
+ 51 9328
+ 9327 9616
+ 9344 221
+ 51 9353
= 9618 9619
* 17 8018
+ 9621 8
+ 9621 1
+ 5 9623
= 9622 9624
all 9625
spec 34 9327 1299
spec 9626 51 9627
spec 9620 9328 9628
+ 9328 51
+ 9327 9630
+ 9612 51
+ 9344 9632
= 9633 9353
= 9632 1
+ 1471 9335
+ 1474 221
= 9637 9370
spec 9362 51 9363
spec 9638 1581 9639
+ 1471 9576
+ 1474 9579
= 9642 9355
refl 9641
law 9644
subst 9643 9576 9335 9577 9645
+ 9612 1
+ 1474 9391
= 9647 9648
+ 8014 5
+ 9650 1
= 9651 9358
all 9652
spec 23 1471 1299
spec 9653 1581 9654
spec 9649 51 9655
subst 9635 9641 9636 9646 9656
subst 9635 9636 9616 9640 9657
refl 9631
law 9659
subst 9634 9630 9616 9658 9660
+ 9613 1
+ 9344 9647
= 9662 9663
+ 9621 5
+ 9665 1
= 9666 9622
all 9667
spec 23 9327 1299
spec 9668 9328 9669
spec 9664 51 9670
subst 9615 9631 9617 9661 9671
subst 9615 9617 9330 9629 9672
s 9329
= 1 9614
+ 9329 0
s 9676
+ 9613 0
s 9678
= 9679 198
add0 9329
law 9681
refl 9677
law 9683
subst 9680 9676 9329 9682 9684
addS 9329 0
law 9686
subst 9615 9677 9674 9685 9687
refl 9611
law 9689
subst 9675 9611 9674 9688 9690
= 9323 198
= 9322 1
* 1 1581
+ 9694 5
+ 1 9695
* 17 9696
* 5 7992
+ 9698 17
+ 5 9699
* 117 9700
= 9701 1
* 17 9695
+ 70 9703
* 117 9699
+ 153 9705
= 9706 1
+ 1471 9703
+ 1474 9705
= 9709 9355
= 9705 1
* 17 9694
+ 9712 69
* 117 9698
+ 9714 732
= 9715 1
+ 9327 69
+ 9344 732
= 9718 9353
refl 9717
law 9720
subst 9719 69 1581 9599 9721
+ 1 732
= 9715 9723
= 9714 1
* 17 1581
* 1 9726
* 5 8690
= 9728 59
= 8690 1
* 1581 17
spec 9465 17 9466
* 69 17
= 8696 1508
refl 9733
law 9735
subst 9734 69 1581 9599 9736
= 1 8696
* 732 1
* 117 70
= 9739 9740
spec 8238 5 8239
spec 9741 17 9742
subst 9738 9733 9726 9743 9736
subst 9730 9733 9731 9737 9744
subst 9730 9731 9326 9732 9745
refl 9727
law 9747
subst 9729 9726 9326 9746 9748
* 1471 1581
spec 9443 1581 9444
* 70 1581
* 153 7992
= 9753 7993
refl 9752
law 9755
subst 9754 70 1471 9451 9756
= 1 9753
spec 9426 1581 9456
subst 9758 9752 9712 9759 9756
subst 9725 9752 9750 9757 9760
subst 9725 9750 9727 9751 9761
subst 9725 9727 9327 9749 9762
refl 9713
law 9764
subst 9724 9712 9327 9763 9765
subst 9716 9717 9342 9722 9766
+ 9698 1
* 117 9768
+ 9714 676
= 9769 9770
spec 8205 9694 8206
spec 9771 5 9772
subst 9711 9713 9342 9767 9773
refl 9708
law 9775
subst 9710 9703 9342 9774 9776
+ 1 9705
= 9706 9778
refl 9704
law 9780
subst 9779 70 1471 9451 9781
subst 9707 9708 9348 9777 9782
spec 8205 1 8206
spec 7395 9695 9784
subst 9702 9704 9348 9783 9785
subst 9702 9348 9329 9365 9786
= 9322 676
= 9321 1
+ 9695 1
+ 9699 5
= 9791 1
+ 9694 13
+ 9698 8
+ 5 9768
= 9794 9795
* 17 1263
+ 9797 8
+ 9797 1
+ 5 9799
= 9798 9800
all 9801
spec 34 9694 1299
spec 9802 1 9803
spec 9796 5 9804
+ 9694 8
+ 9698 18
= 9807 9768
refl 9806
law 9809
subst 9808 8 13 7581 9810
+ 9699 1
+ 9698 25
= 9812 9813
+ 9797 5
+ 9815 1
= 9816 9798
all 9817
spec 23 9694 1299
spec 9818 5 9819
spec 9814 1 9820
subst 9792 9806 9793 9811 9821
subst 9792 9793 9696 9805 9822
= 9321 13
= 9320 1
* 5 9336
* 17 9339
= 9827 1
+ 5 9694
spec 1591 9694 1592
* 5 1471
+ 7379 9831
* 17 1474
+ 7382 9833
= 9834 1
+ 5 9831
+ 17 9833
= 9837 25
= 9833 1
* 64 17
spec 8308 17 8309
* 59 17
* 69 117
= 9843 1508
refl 9842
law 9845
subst 9844 59 64 9419 9846
= 1 9843
spec 84 17 9429
subst 9848 9842 9831 9849 9846
subst 9839 9842 9840 9847 9850
subst 9839 9840 9694 9841 9851
refl 9836
law 9853
subst 9838 9831 9694 9852 9854
+ 1 9833
= 9834 9856
refl 9832
law 9858
subst 9857 7379 5 7405 9859
subst 9835 9836 9829 9855 9860
spec 7412 1471 7413
subst 9828 9832 9829 9861 9862
subst 9828 9829 9695 9830 9863
= 9320 70
refl 778
law 9866
subst 9865 777 9336 9569 9867
subst 9825 9826 9695 9864 9868
refl 779
law 9870
subst 9824 778 9695 9869 9871
subst 9789 9790 9696 9823 9872
refl 780
law 9874
subst 9788 779 9696 9873 9875
subst 9693 9697 9329 9787 9876
refl 781
law 9878
subst 9692 780 9329 9877 9879
subst 9324 9674 9611 9691 9880
subst 9324 9611 9330 9673 9881
subst 9324 9330 783 9610 9882
gen 9883
gen 9884
gen 9885
mp 787 9318 9886
intro 9887
* 4399 5
* 5314 1
s 9890
= 9889 9891
imp 9892 89
all 9893
imp 9894 89
imp 9895 89
all 9896
imp 9897 89
= 58 331
imp 9899 89
all 9900
spec 6135 198 1299
spec 480 1 1299
mp 480 9902 9903
= 118 132
imp 9905 89
all 9906
imp 9907 89
imp 911 191
imp 5976 9909
spec 8973 17 8974
spec 9910 117 9911
+ 198 5
= 9913 17
spec 792 5 1299
+ 6 17
= 9916 1
+ 51 13
+ 173 5
= 1 9919
= 9919 1
+ 2617 5
= 9922 1
+ 51 18
= 9924 221
refl 2972
law 9926
subst 9925 8 13 7581 9927
+ 2617 1
+ 51 25
= 9929 9930
spec 9374 5 9375
spec 9931 1 9932
subst 9923 2972 9918 9928 9933
= 9919 13
= 173 1
spec 1591 51 1592
= 1 2647
= 2647 1
= 2652 198
refl 1520
law 9941
subst 9940 1519 5 2161 9942
addS 5 0
law 9944
subst 9939 1520 6 9943 9945
refl 1514
law 9947
subst 9938 1514 6 9946 9948
subst 9936 1514 1482 9937 9949
refl 7
law 9951
subst 9935 6 1482 9950 9952
subst 9921 9372 9918 9934 9953
subst 9920 7 9918 9954 9952
+ 221 5
spec 9374 1 9375
spec 9373 5 9957
= 9916 42
refl 9913
law 9960
subst 9959 198 221 1533 9961
subst 9917 9956 9918 9958 9962
subst 9917 9918 7 9955 9963
subst 9917 7 17 1299 9964
mp 9914 9915 9965
intro 9966
mp 794 9912 9967
mp 9908 9968 1299
mp 6714 9904 9969
* 6285 5
s 9241
= 9971 9972
imp 9973 89
all 9974
imp 9975 89
imp 9976 89
all 9977
imp 9978 89
* 4399 1
* 4398 4398
* 4398 9981
s 9982
= 9980 9983
imp 9984 89
all 9985
= 221 4398
imp 9987 89
all 9988
imp 9989 89
spec 730 755 1299
= 221 337
imp 9992 89
all 9993
imp 9994 89
imp 667 9995
imp 6895 9996
spec 674 173 1299
spec 9997 331 9998
mp 6891 9999 6926
mp 6182 10000 1299
mp 9990 9991 10001
* 332 510
s 10003
* 10004 5
s 9226
= 10005 10006
imp 10007 89
all 10008
imp 10009 89
imp 10010 89
all 10011
imp 10012 89
* 329 17
* 329 6284
* 10014 10015
+ 10016 5
* 6285 10017
= 10018 9972
imp 10019 89
all 10020
imp 10021 89
* 352 4398
* 1384 10023
+ 10024 1
spec 10011 10025 1299
* 4399 10025
* 5314 10024
s 10028
= 10027 10029
spec 10020 10024 1299
= 10018 1
* 4399 10024
+ 10033 9980
* 6285 10016
+ 10035 9971
= 10036 1
+ 10033 9983
* 6284 6284
* 6284 10039
s 10040
+ 10035 10041
= 10042 1
* 864 10024
s 10044
+ 10033 10045
* 5227 10016
s 10047
+ 10035 10048
= 10049 1
+ 4399 864
* 10051 10024
s 10052
+ 6285 5227
* 10054 10016
s 10055
* 1 10016
s 10057
= 10056 10058
= 1 5342
= 5342 1
+ 352 173
* 10062 256
s 10063
+ 329 352
* 10065 432
s 10066
= 10067 1
+ 4398 864
s 10069
= 1 10054
+ 6285 1
+ 6284 1
s 10073
= 10072 10074
spec 11 4398 1299
spec 10075 864 10076
refl 10051
law 10078
subst 10071 10051 10070 10077 10079
= 10067 198
* 10065 1
+ 340 357
= 10082 10083
+ 332 5
* 10085 1
* 332 1
+ 10087 59
= 10086 10088
all 10089
spec 80 352 1299
spec 10090 173 10091
spec 10084 256 10092
refl 10064
law 10094
subst 10081 10063 10069 10093 10095
subst 10068 10070 10051 10080 10096
* 1 432
s 10098
= 5342 10099
+ 352 17
s 10101
= 1 10065
addS 352 17
law 10104
refl 10062
law 10106
subst 10103 10062 10102 10105 10107
= 332 198
+ 329 117
= 1 10110
refl 10101
law 10112
subst 10111 10101 132 1299 10113
refl 329
law 10115
subst 10109 132 10101 10114 10116
subst 7550 10102 10062 10108 10117
refl 5314
law 10119
subst 10100 329 10062 10118 10120
subst 10061 10064 10051 10097 10121
subst 10060 5314 10051 10122 10120
refl 10053
law 10124
subst 10059 10051 5314 10123 10125
+ 10033 10044
s 10127
+ 10035 10047
s 10129
= 10130 198
= 1 10055
* 10054 1
* 6285 1
* 5227 1
+ 10134 10135
= 10133 10136
+ 10004 5
* 10138 1
* 10004 1
+ 10140 59
= 10139 10141
all 10142
spec 80 4399 1299
spec 10143 864 10144
spec 10137 10024 10145
refl 10052
law 10147
subst 10132 10052 10127 10146 10148
refl 10128
law 10150
subst 10131 10127 10052 10149 10151
addS 10033 10044
law 10153
subst 10050 10128 10053 10152 10154
subst 10050 10053 10029 10126 10155
+ 10035 198
= 10042 10157
= 1 10047
= 10047 1
* 173 1384
* 256 10023
* 10161 10162
* 432 10015
* 1 10164
= 10165 10040
* 352 10014
= 1 10167
= 10167 1
* 173 5
* 352 10170
* 352 17
* 329 10172
= 10173 340
refl 10171
law 10175
subst 10174 10170 256 1299 10176
+ 9698 1474
+ 1581 10178
+ 5 10179
= 1 10173
= 10173 1
+ 5 1581
* 2619 10183
* 2674 7997
= 10185 1
+ 10183 10178
+ 7997 1
+ 17 9391
= 10188 10189
spec 7286 1581 7287
spec 10190 10178 10191
* 51 10183
* 117 10183
+ 10193 10194
* 51 7997
* 132 7997
+ 10196 10197
= 10198 1
+ 10183 10194
+ 7997 10197
= 10201 10188
= 10197 1
+ 1474 9698
+ 1 8014
= 9359 10205
spec 15 1474 1299
spec 10206 9698 10207
* 117 1581
+ 153 10209
* 132 7992
+ 151 10211
= 10212 1
+ 1474 10209
+ 8014 10211
= 10215 9359
= 10211 1
* 5 732
* 17 7986
= 10219 70
refl 10218
law 10221
subst 10220 732 7992 8396 10222
* 1474 17
* 8014 1
* 17 3185
= 10225 10226
spec 9427 117 9428
spec 10227 17 10228
* 153 17
* 151 117
= 10231 1508
refl 10230
law 10233
subst 10232 153 1474 8731 10234
= 1 10231
* 151 1
* 132 70
= 10237 10238
spec 8706 5 8707
spec 10239 17 10240
subst 10236 10230 10209 10241 10234
subst 10217 10230 10224 10235 10242
subst 10217 10224 10218 10229 10243
subst 10217 10218 9698 10223 10244
refl 10214
law 10246
subst 10216 10209 9698 10245 10247
+ 1 10211
= 10212 10249
refl 10210
law 10251
subst 10250 153 1474 8731 10252
subst 10213 10214 10204 10248 10253
* 132 25
+ 151 3185
= 10255 10256
* 331 8
+ 3356 3193
= 10258 10259
all 10260
spec 74 117 1299
spec 10261 5 10262
spec 10257 1581 10263
subst 10203 10210 10204 10254 10264
subst 10203 10204 10178 10208 10265
refl 10200
law 10267
subst 10202 10194 10178 10266 10268
+ 1 10197
= 10198 10270
= 10196 1
* 51 1581
+ 222 10273
+ 1489 8777
= 10275 1
+ 5 10273
+ 17 8777
= 10278 25
spec 56 1581 1299
refl 10277
law 10281
subst 10279 10273 1581 10280 10282
+ 1 8777
= 10275 10284
refl 10274
law 10286
subst 10285 222 5 1598 10287
subst 10276 10277 10183 10283 10288
spec 8797 1581 8803
subst 10272 10274 10183 10289 10290
refl 10195
law 10292
subst 10271 10193 10183 10291 10293
subst 10199 10200 10187 10269 10294
spec 8893 10183 8894
subst 10186 10195 10187 10295 10296
subst 10186 10187 10180 10192 10297
* 2619 10170
* 2674 10172
= 10300 8891
= 10172 1
* 2617 5
* 2619 17
= 10304 1
+ 222 69
+ 1489 732
= 10307 1
+ 5 69
+ 17 732
= 10310 25
refl 10309
law 10312
subst 10311 69 1581 9599 10313
= 10307 9723
refl 10306
law 10316
subst 10315 222 5 1598 10317
subst 10308 10309 10183 10314 10318
= 8872 8875
spec 1502 17 1503
spec 10320 5 10321
subst 10305 10306 10183 10319 10322
= 10172 1471
refl 10170
law 10325
subst 10324 173 2617 2664 10326
subst 10302 10303 10183 10323 10327
refl 10299
law 10329
subst 10301 10170 10183 10328 10330
* 1 10172
= 10173 10332
subst 10333 352 2619 8368 10176
subst 10182 10299 10184 10331 10334
subst 10182 10184 10180 10298 10335
subst 10181 10171 10180 10336 10176
+ 5 1474
* 2617 10338
+ 17 8014
* 2619 10340
= 10341 1
+ 1581 9698
+ 10338 10343
+ 7992 9797
+ 10340 10345
= 10346 1
+ 1474 10343
+ 5 10348
+ 8014 10345
+ 17 10350
= 10351 25
= 10350 1
+ 1581 10204
+ 8014 9797
+ 7992 10355
= 10356 9391
refl 10354
law 10358
subst 10357 10204 10178 10208 10359
+ 8014 9391
+ 7992 9359
= 10361 10362
+ 1266 8
+ 1266 1
+ 5 10365
= 10364 10366
all 10367
spec 34 1474 1299
spec 10368 1581 10369
spec 10363 9698 10370
subst 10353 10354 10179 10360 10371
refl 10349
law 10373
subst 10352 10348 10179 10372 10374
+ 10340 1
+ 17 9359
= 10376 10377
spec 7286 1474 7287
spec 10378 10343 10379
subst 10347 10349 10180 10375 10380
* 51 10338
* 17 10338
+ 10382 10383
* 51 10340
* 117 10340
+ 10385 10386
= 10387 1
+ 10338 10383
+ 10340 10386
= 10390 10376
= 10386 1
+ 69 9833
* 117 8014
+ 732 10394
= 10395 1
+ 1581 9833
+ 7992 10394
= 10398 9391
= 10394 1
* 1581 117
spec 9465 117 9466
* 732 132
= 10403 7856
refl 9843
law 10405
subst 10404 69 1581 9599 10406
= 1 10403
spec 9741 117 9742
subst 10408 9843 9833 10409 10406
subst 10400 9843 10401 10407 10410
subst 10400 10401 9698 10402 10411
refl 10397
law 10413
subst 10399 9833 9698 10412 10414
+ 1 10394
= 10395 10416
refl 10393
law 10418
subst 10417 69 1581 9599 10419
subst 10396 10397 10343 10415 10420
* 117 25
+ 732 676
= 10422 10423
spec 8205 5 8206
spec 10424 1474 10425
subst 10392 10393 10343 10421 10426
refl 10389
law 10428
subst 10391 10383 10343 10427 10429
+ 1 10386
= 10387 10431
= 10385 1
+ 222 9502
* 51 8014
+ 1489 10435
= 10436 1
+ 5 9502
+ 17 10435
= 10439 25
spec 56 1474 1299
refl 10438
law 10442
subst 10440 9502 1474 10441 10443
+ 1 10435
= 10436 10445
refl 10434
law 10447
subst 10446 222 5 1598 10448
subst 10437 10438 10338 10444 10449
spec 8797 1474 8803
subst 10433 10434 10338 10450 10451
refl 10384
law 10453
subst 10432 10382 10338 10452 10454
subst 10388 10389 10344 10430 10455
spec 10320 10338 10321
subst 10342 10384 10344 10456 10457
subst 10342 10344 10180 10381 10458
* 2617 1384
* 2619 10014
= 10461 8872
= 10014 1
* 2619 5
* 2674 17
= 10465 1
+ 222 153
+ 1489 151
= 10468 1
+ 5 153
+ 17 151
= 10471 25
refl 10470
law 10473
subst 10472 153 1474 8731 10474
+ 1 151
= 10468 10476
refl 10467
law 10478
subst 10477 222 5 1598 10479
subst 10469 10470 10338 10475 10480
spec 8893 5 8894
subst 10466 10467 10338 10481 10482
= 10014 1471
refl 1384
law 10485
subst 10484 352 2619 8368 10486
subst 10463 10464 10338 10483 10487
refl 10460
law 10489
subst 10462 1384 10338 10488 10490
* 1 10014
= 10167 10492
refl 10161
law 10494
subst 10493 173 2617 2664 10495
subst 10169 10460 10339 10491 10496
subst 10169 10339 10180 10459 10497
subst 10169 10180 10171 10337 10498
subst 10169 10171 4398 10177 10499
subst 10168 10161 4398 10500 10495
* 6284 1
= 10502 10040
= 1 10164
= 10164 1
* 256 352
* 10506 4398
* 432 329
* 10508 6284
* 1 6284
= 10509 10510
= 3535 10098
spec 66 256 1299
spec 10512 352 10513
refl 10507
law 10515
subst 10511 10506 4398 10514 10516
= 1 10509
* 10508 1
* 432 340
= 10519 10520
* 510 5
* 10522 1
* 510 59
= 10523 10524
all 10525
spec 86 256 1299
spec 10526 352 10527
spec 10521 4398 10528
subst 10518 10507 10162 10529 10516
subst 10505 10507 9981 10517 10530
refl 10162
law 10532
subst 10504 10162 9981 10531 10533
refl 9982
law 10535
subst 10503 9981 10162 10534 10536
subst 10166 4398 10161 10501 10537
* 10014 1
* 5227 10539
* 10167 3535
= 10540 10541
* 5273 59
* 510 1
* 337 10544
= 10543 10545
all 10546
* 332 17
* 10548 59
* 576 70
= 10549 10550
all 10551
all 10552
spec 738 173 1299
spec 10553 256 10554
spec 10547 1384 10555
spec 10542 10023 10556
subst 10160 10163 9982 10538 10557
refl 10044
law 10559
subst 10159 10044 9982 10558 10560
refl 10038
law 10562
subst 10158 9982 10044 10561 10563
subst 10043 10046 10029 10156 10564
+ 10035 1
= 10036 10566
refl 10034
law 10568
subst 10567 9980 9983 1299 10569
subst 10037 10038 10029 10565 10570
+ 10016 1
* 6285 10572
+ 10035 10134
= 10573 10574
* 10004 8
+ 10005 10140
= 10576 10577
all 10578
spec 74 4399 1299
spec 10579 10024 10580
spec 10575 1 10581
subst 10032 10034 10029 10571 10582
mp 10030 10031 10583
intro 10584
mp 10022 10026 10585
intro 10586
mp 10013 1299 10587
intro 10588
gen 10589
mp 9986 10002 10590
intro 10591
dne 10592
mp 9979 1299 10593
intro 10594
gen 10595
mp 9901 9970 10596
intro 10597
dne 10598
mp 9898 1299 10599
intro 10600
gen 10601
mp 324 1299 10602
intro 10603
dne 10604
intro 10605
intro 10606
intro 10607
intro 10608
gen 10609
gen 10610
gen 10611
gen 10612
mp 776 9888 10613
intro 10614
* 7986 69
= 10616 1
* 117 83
* 117 69
* 132 10619
= 10620 1
* 117 8307
* 151 153
= 1 10623
spec 10239 70 10240
refl 734
law 10626
subst 10624 734 10622 10625 10627
= 10620 3185
= 10619 1
* 17 153
= 1 10631
= 10631 1
= 10631 70
refl 8307
law 10635
subst 10634 70 1471 9451 10636
subst 10633 9831 9694 9852 10637
subst 10632 8307 9694 10638 10636
* 17 64
= 10209 1
* 1 69
= 10218 59
refl 10642
law 10644
subst 10643 69 1581 9599 10645
* 1471 5
spec 9443 5 9444
* 70 5
= 10230 1471
refl 10649
law 10651
subst 10650 70 1471 9451 10652
= 1 10230
spec 9426 5 9456
subst 10654 10649 10640 10655 10652
subst 10641 10649 10647 10653 10656
subst 10641 10647 10642 10648 10657
subst 10641 10642 9694 10646 10658
= 10619 676
refl 83
law 10661
subst 10660 59 64 9419 10662
subst 10630 10640 9694 10659 10663
subst 10630 9694 8307 10639 10664
refl 10618
law 10666
subst 10629 83 8307 10665 10667
subst 10621 10622 734 10628 10668
spec 8705 59 8708
subst 10617 10618 734 10669 10670
gen 10671
gen 10672
gen 10673
gen 10674
mp 739 10615 10675
intro 10676
spec 721 1 1299
mp 667 10678 1299
* 173 1
* 17 9325
s 10681
= 10680 10682
imp 10683 89
all 10684
imp 10685 89
s 59
* 6 10687
= 10688 725
spec 10684 10687 1299
s 64
* 198 10691
* 1 1
* 1 10693
s 10694
= 10692 10695
subst 2310 5 198 1299 2579
* 6 5
s 10698
* 269 10699
= 10700 1
+ 10693 10694
+ 10693 10702
+ 10693 10703
+ 1 10704
+ 1 10705
+ 1 10706
+ 51 10707
+ 51 10708
* 198 198
* 198 10710
s 10711
* 6 6
* 6 10713
s 10714
= 1 10715
= 10715 1
+ 10708 51
+ 723 724
+ 723 10719
+ 723 10720
+ 5 10721
+ 5 10722
+ 5 10723
+ 51 10724
+ 10725 51
= 10726 1
+ 10707 51
+ 51 10728
+ 10724 51
+ 51 10730
= 10731 221
= 10730 1
+ 51 10706
+ 1 10734
spec 2973 10706 2975
+ 10706 51
+ 1 10737
+ 10723 51
+ 5 10739
= 10740 8
= 10739 1
+ 51 10705
+ 1 10743
spec 2973 10705 2975
+ 10705 51
+ 1 10746
+ 10722 51
+ 5 10748
= 10749 8
= 10748 1
+ 51 10704
+ 1 10752
spec 2973 10704 2975
+ 10704 51
+ 1 10755
+ 10721 51
+ 5 10757
= 10758 8
= 10757 1
+ 51 10703
+ 10693 10761
+ 723 221
+ 723 1
+ 51 10764
= 10763 10765
+ 9325 8
+ 9325 1
+ 5 10768
= 10767 10769
all 10770
spec 34 10693 1299
spec 10771 51 10772
spec 10766 10703 10773
+ 10703 51
+ 10693 10775
+ 10720 51
+ 723 10777
= 10778 10764
= 10777 1
+ 51 10702
+ 10693 10781
spec 10766 10702 10773
+ 10702 51
+ 10693 10784
+ 10719 51
+ 723 10786
= 10787 10764
= 10786 1
+ 51 10694
+ 10693 10790
spec 10766 10694 10773
+ 10694 51
+ 10693 10793
+ 724 51
+ 723 10795
= 10796 10764
+ 724 1
+ 1 724
= 10798 10799
spec 15 10694 1299
spec 10800 51 10801
refl 10794
law 10803
subst 10797 10793 10790 10802 10804
+ 10719 1
+ 723 10798
= 10806 10807
+ 9325 5
+ 10809 1
= 10810 10767
all 10811
spec 23 10693 1299
spec 10812 10694 10813
spec 10808 51 10814
subst 10789 10794 10791 10805 10815
subst 10789 10791 10781 10792 10816
refl 10785
law 10818
subst 10788 10784 10781 10817 10819
+ 10720 1
+ 723 10806
= 10821 10822
spec 10812 10702 10813
spec 10823 51 10824
subst 10780 10785 10782 10820 10825
subst 10780 10782 10761 10783 10826
refl 10776
law 10828
subst 10779 10775 10761 10827 10829
+ 10721 1
+ 723 10821
= 10831 10832
spec 10812 10703 10813
spec 10833 51 10834
subst 10760 10776 10762 10830 10835
subst 10760 10762 10752 10774 10836
refl 10756
law 10838
subst 10759 10755 10752 10837 10839
+ 10722 1
+ 5 10831
= 10841 10842
spec 22 10704 2986
spec 10843 51 10844
subst 10751 10756 10753 10840 10845
subst 10751 10753 10743 10754 10846
refl 10747
law 10848
subst 10750 10746 10743 10847 10849
+ 10723 1
+ 5 10841
= 10851 10852
spec 22 10705 2986
spec 10853 51 10854
subst 10742 10747 10744 10850 10855
subst 10742 10744 10734 10745 10856
refl 10738
law 10858
subst 10741 10737 10734 10857 10859
+ 10724 1
+ 5 10851
= 10861 10862
spec 22 10706 2986
spec 10863 51 10864
subst 10733 10738 10735 10860 10865
subst 10733 10735 10708 10736 10866
refl 10729
law 10868
subst 10732 10728 10708 10867 10869
+ 10725 1
+ 51 10861
= 10871 10872
spec 9374 10707 9375
spec 10873 51 10874
subst 10727 10729 10709 10870 10875
s 10708
= 1 10726
+ 10708 0
s 10879
+ 10725 0
s 10881
= 10882 198
add0 10708
law 10884
refl 10880
law 10886
subst 10883 10879 10708 10885 10887
addS 10708 0
law 10889
subst 10727 10880 10877 10888 10890
refl 10718
law 10892
subst 10878 10718 10877 10891 10893
= 10715 198
= 10714 1
+ 1 10693
+ 1 10897
+ 51 10898
* 221 10899
+ 5 723
+ 5 10901
+ 51 10902
* 1482 10903
= 10904 1
+ 1 10703
+ 10899 10906
+ 5 10720
+ 10903 10908
= 10909 1
+ 10898 10906
+ 51 10911
+ 10902 10908
+ 51 10913
= 10914 221
= 10913 1
+ 10897 10906
+ 1 10917
+ 10901 10908
+ 5 10919
= 10920 8
= 10919 1
+ 10693 10906
+ 1 10923
+ 723 10908
+ 5 10925
= 10926 8
+ 723 8
+ 5 10764
= 10928 10929
spec 10771 1 10772
spec 10930 10703 10931
refl 10924
law 10933
subst 10927 10923 10705 10932 10934
+ 10901 1
= 10936 10929
spec 22 10693 2986
spec 10937 10906 10938
subst 10922 10924 10706 10935 10939
refl 10918
law 10941
subst 10921 10917 10706 10940 10942
+ 10902 1
+ 5 10936
= 10944 10945
spec 22 10897 2986
spec 10946 10906 10947
subst 10916 10918 10707 10943 10948
refl 10912
law 10950
subst 10915 10911 10707 10949 10951
+ 10903 1
+ 51 10944
= 10953 10954
spec 9374 10898 9375
spec 10955 10906 10956
subst 10910 10912 10708 10952 10957
* 51 10899
* 1 10899
+ 10959 10960
* 51 10903
* 5 10903
+ 10962 10963
= 10964 1
+ 10899 10960
+ 10903 10963
= 10967 10953
= 10963 1
* 1 10898
+ 52 10970
* 5 10902
+ 7379 10972
= 10973 1
+ 1 10970
+ 5 10972
= 10976 8
= 10972 1
* 1 10897
+ 10693 10979
* 5 10901
+ 723 10981
= 10982 10764
* 5 8
+ 723 59
= 10984 10985
spec 73 1 7433
spec 10986 10693 10987
refl 10980
law 10989
subst 10983 10979 10702 10988 10990
spec 10986 10897 10987
subst 10978 10980 10703 10991 10992
refl 10975
law 10994
subst 10977 10970 10703 10993 10995
+ 1 10972
= 10973 10997
refl 10971
law 10999
subst 10998 52 1 7441 11000
subst 10974 10975 10906 10996 11001
spec 7448 10898 7449
subst 10969 10971 10906 11002 11003
refl 10966
law 11005
subst 10968 10960 10906 11004 11006
+ 1 10963
= 10964 11008
= 10962 1
* 51 10898
+ 9499 11011
* 51 10902
+ 9499 11013
= 11014 1
+ 51 11011
+ 51 11013
= 11017 221
= 11013 1
* 51 10897
+ 55 11020
* 51 10901
+ 222 11022
= 11023 1
+ 1 11020
+ 5 11022
= 11026 8
= 11022 1
* 51 10693
+ 55 11029
* 51 723
+ 222 11031
= 11032 1
+ 1 11029
+ 5 11031
= 11035 8
spec 56 10693 1299
refl 11034
law 11038
subst 11036 11029 10693 11037 11039
+ 1 11031
= 11032 11041
refl 11030
law 11043
subst 11042 55 1 7921 11044
subst 11033 11034 10897 11040 11045
spec 8801 1 8802
spec 8800 10693 11047
subst 11028 11030 10897 11046 11048
refl 11025
law 11050
subst 11027 11020 10897 11049 11051
+ 1 11022
= 11023 11053
refl 11021
law 11055
subst 11054 55 1 7921 11056
subst 11024 11025 10898 11052 11057
spec 8800 10897 11047
subst 11019 11021 10898 11058 11059
refl 11016
law 11061
subst 11018 11011 10898 11060 11062
+ 1 11013
= 11014 11064
refl 11012
law 11066
subst 11065 9499 51 9514 11067
subst 11015 11016 10899 11063 11068
spec 9521 10898 9522
subst 11010 11012 10899 11069 11070
refl 10961
law 11072
subst 11009 10959 10899 11071 11073
subst 10965 10966 10907 11007 11074
spec 1501 10899 1504
subst 10905 10961 10907 11075 11076
subst 10905 10907 10708 10958 11077
* 221 10710
* 1482 10713
= 11080 1499
= 10713 1
* 221 221
* 1482 1482
= 11084 1
+ 221 10897
spec 9373 10897 9957
* 1 221
+ 9519 11088
* 51 1482
* 5 1482
+ 11090 11091
= 11092 1
+ 221 11088
+ 1482 11091
= 11095 9372
= 11091 1
+ 52 10693
+ 7379 723
+ 1 723
= 11099 11100
refl 11098
law 11102
subst 11101 52 1 7441 11103
spec 7448 1 7449
subst 11097 11098 10897 11104 11105
refl 11094
law 11107
subst 11096 11088 10897 11106 11108
+ 1 11091
= 11092 11110
= 11090 1
+ 9499 222
= 11113 1
+ 51 55
+ 51 222
= 11116 221
refl 11115
law 11118
subst 11117 55 1 7921 11119
+ 1 222
= 11113 11121
refl 9520
law 11123
subst 11122 9499 51 9514 11124
subst 11114 11115 221 11120 11125
spec 9521 1 9522
subst 11112 9520 221 11126 11127
refl 11089
law 11129
subst 11111 9519 221 11128 11130
subst 11093 11094 11086 11109 11131
spec 1501 221 1504
subst 11085 11089 11086 11132 11133
subst 11085 11086 10899 11087 11134
* 221 198
* 1482 6
= 11137 1499
refl 11136
law 11139
subst 11138 198 221 1533 11140
* 1 6
= 10713 11142
refl 10710
law 11144
subst 11143 198 221 1533 11145
subst 11082 11136 11083 11141 11146
subst 11082 11083 10899 11135 11147
refl 11079
law 11149
subst 11081 10710 10899 11148 11150
* 1 10713
= 10714 11152
refl 10711
law 11154
subst 11153 198 221 1533 11155
subst 10896 11079 10900 11151 11156
subst 10896 10900 10708 11078 11157
refl 10712
law 11159
subst 10895 10711 10708 11158 11160
subst 10717 10877 10718 10894 11161
subst 10717 10718 10709 10876 11162
subst 10716 10712 10709 11163 11160
+ 51 221
+ 51 10897
* 11165 11166
+ 51 1482
+ 51 10901
* 11168 11169
= 11170 1
+ 1 10906
+ 51 11172
+ 11166 11173
+ 5 10908
+ 51 11175
+ 11169 11176
= 11177 1
+ 10897 11173
+ 51 11179
+ 10901 11176
+ 51 11181
= 11182 221
= 11181 1
+ 10693 11173
+ 1 11185
+ 723 11176
+ 5 11187
= 11188 8
= 11187 1
+ 10693 11172
+ 51 11191
+ 723 11175
+ 51 11193
= 11194 221
= 11193 1
spec 10930 10906 10931
subst 11196 10924 10706 10935 11197
refl 11192
law 11199
subst 11195 11191 10706 11198 11200
spec 10766 11172 10773
subst 11190 11192 10734 11201 11202
refl 11186
law 11204
subst 11189 11185 10734 11203 11205
spec 10937 11173 10938
subst 11184 11186 10735 11206 11207
subst 11184 10735 10708 10736 11208
refl 11180
law 11210
subst 11183 11179 10708 11209 11211
+ 11169 1
+ 51 10936
= 11213 11214
spec 9374 10897 9375
spec 11215 11173 11216
subst 11178 11180 10709 11212 11217
* 51 11166
* 221 11166
+ 11219 11220
* 51 11169
* 1482 11169
+ 11222 11223
= 11224 1
+ 11166 11220
+ 11169 11223
= 11227 11213
= 11223 1
+ 1 10702
+ 11166 11230
+ 5 10719
+ 11169 11232
= 11233 1
+ 10897 11230
+ 51 11235
+ 10901 11232
+ 51 11237
= 11238 221
= 11237 1
+ 10693 11230
+ 1 11241
+ 723 11232
+ 5 11243
= 11244 8
spec 10930 10702 10931
refl 11242
law 11247
subst 11245 11241 10906 11246 11248
spec 10937 11230 10938
subst 11240 11242 11172 11249 11250
refl 11236
law 11252
subst 11239 11235 11172 11251 11253
spec 11215 11230 11216
subst 11234 11236 11173 11254 11255
* 1 11166
+ 11219 11257
* 5 11169
+ 11222 11259
= 11260 1
+ 11166 11257
+ 11169 11259
= 11263 11213
= 11259 1
+ 52 10979
+ 7379 10981
= 11267 1
+ 1 10979
+ 5 10981
= 11270 8
refl 11269
law 11272
subst 11271 10979 10702 10988 11273
+ 1 10981
= 11267 11275
refl 11266
law 11277
subst 11276 52 1 7441 11278
subst 11268 11269 11230 11274 11279
spec 7448 10897 7449
subst 11265 11266 11230 11280 11281
refl 11262
law 11283
subst 11264 11257 11230 11282 11284
+ 1 11259
= 11260 11286
= 11222 1
+ 9499 11020
+ 9499 11022
= 11290 1
+ 51 11020
+ 51 11022
= 11293 221
refl 11292
law 11295
subst 11294 11020 10897 11049 11296
= 11290 11053
refl 11289
law 11299
subst 11298 9499 51 9514 11300
subst 11291 11292 11166 11297 11301
spec 9521 10897 9522
subst 11288 11289 11166 11302 11303
refl 11258
law 11305
subst 11287 11219 11166 11304 11306
subst 11261 11262 11231 11285 11307
spec 1501 11166 1504
subst 11229 11258 11231 11308 11309
subst 11229 11231 11173 11256 11310
refl 11226
law 11312
subst 11228 11220 11173 11311 11313
+ 1 11223
= 11224 11315
refl 11221
law 11317
subst 11316 11219 11166 11304 11318
subst 11225 11226 11174 11314 11319
* 11168 1
+ 55 1499
= 11321 11322
spec 1502 221 1503
spec 11323 11166 11324
subst 11171 11221 11174 11320 11325
subst 11171 11174 10709 11218 11326
* 198 1
s 11328
* 11165 11329
* 11168 10699
= 11331 11321
= 10699 1
+ 10897 51
+ 10901 51
= 11335 1
+ 51 10693
+ 1 11337
spec 2973 10693 2975
+ 10693 51
+ 1 11340
+ 723 51
+ 5 11342
= 11343 8
= 10764 11100
spec 15 10693 1299
spec 11345 51 11346
refl 11341
law 11348
subst 11344 11340 11337 11347 11349
spec 10937 51 10938
subst 11336 11341 11338 11350 11351
subst 11336 11338 11166 11339 11352
s 10897
= 1 11335
+ 10897 0
s 11356
+ 10901 0
s 11358
= 11359 198
add0 10897
law 11361
refl 11357
law 11363
subst 11360 11356 10897 11362 11364
addS 10897 0
law 11366
subst 11336 11357 11354 11365 11367
refl 11334
law 11369
subst 11355 11334 11354 11368 11370
= 10699 198
= 10698 1
* 221 1
* 1482 5
= 11375 1
+ 55 10693
+ 222 723
= 11378 11100
refl 11377
law 11380
subst 11379 55 1 7921 11381
spec 1501 1 1504
subst 11376 11377 10897 11382 11383
= 10698 64
refl 11328
law 11386
subst 11385 198 221 1533 11387
subst 11373 11374 10897 11384 11388
refl 11329
law 11390
subst 11372 11328 10897 11389 11391
subst 11333 11354 11334 11371 11392
subst 11333 11334 11166 11353 11393
refl 11330
law 11395
subst 11332 11329 11166 11394 11396
* 1 10699
= 10700 11398
s 198
= 269 1
+ 221 51
+ 1482 51
= 11403 1
+ 51 1511
+ 51 1514
= 11406 221
refl 11405
law 11408
subst 11407 1511 221 1513 11409
spec 9373 51 9957
subst 11404 11405 11165 11410 11411
s 221
= 1 11403
+ 221 0
s 11415
+ 1482 0
s 11417
= 11418 198
add0 221
law 11420
refl 11416
law 11422
subst 11419 11415 221 11421 11423
addS 221 0
law 11425
subst 11404 11416 11413 11424 11426
refl 11402
law 11428
subst 11414 11402 11413 11427 11429
= 269 198
refl 11400
law 11432
subst 11431 198 221 1533 11433
subst 11401 11413 11402 11430 11434
subst 11401 11402 11165 11412 11435
* 11400 11329
refl 11437
law 11438
subst 11399 11400 11165 11436 11439
subst 10701 11330 11167 11397 11440
subst 10701 11167 10709 11327 11441
subst 10701 10709 10712 11164 11442
subst 10696 198 5 10697 11443
mp 10689 10690 11444
intro 11445
mp 10686 1299 11446
intro 11447
gen 11448
mp 201 10679 11449
intro 11450
dne 11451
intro 11452
gen 11453
mp 731 10677 11454
intro 11455
spec 203 1 1299
imp 2046 89
imp 667 11458
spec 194 0 1299
spec 11459 1 11460
mp 667 11461 1299
subst 1128 1 0 1299 9222
mp 2046 11462 11463
intro 11464
mp 197 11457 11465
intro 11466
gen 11467
mp 722 11456 11468
intro 11469
= 8 352
imp 11471 89
all 11472
imp 11473 89
imp 11474 706
imp 667 11475
all 11476
imp 11477 710
imp 11478 89
imp 11479 89
imp 667 11480
imp 11481 89
imp 11482 89
all 11483
imp 11484 89
imp 718 11485
all 11486
imp 1155 706
imp 667 11488
all 11489
imp 11490 205
imp 11491 89
imp 11492 89
imp 667 11493
imp 11494 89
imp 11495 89
all 11496
imp 11497 89
ind 718
= 59 173
imp 11500 89
all 11501
imp 11502 89
imp 1155 11503
imp 667 11504
all 11505
imp 107 89
imp 11506 11507
imp 11508 89
imp 11509 89
imp 480 11510
imp 11511 89
spec 11496 198 1299
mp 480 1299 9903
= 221 0
imp 11515 89
all 11516
imp 11517 89
spec 186 0 1299
imp 113 667
imp 663 11520
all 11521
spec 130 51 1299
spec 11522 1 11523
spec 11521 0 11524
mp 667 11525 1299
mp 1155 11526 1299
mp 11518 11519 11527
intro 11528
dne 11529
intro 11530
intro 11531
gen 11532
mp 11506 1299 11533
mp 107 11534 6660
intro 11535
mp 11509 11514 11536
intro 11537
mp 11512 11513 11538
intro 11539
mp 11498 11499 11540
= 8 329
imp 11542 89
all 11543
imp 11544 89
imp 11545 706
imp 667 11546
all 11547
imp 911 89
imp 11548 11549
imp 11550 89
imp 11551 89
imp 667 11552
imp 11553 89
imp 11554 89
all 11555
imp 11556 89
* 5 173
= 221 11558
imp 11559 89
all 11560
imp 11561 89
* 17 352
= 59 11563
imp 11564 89
all 11565
imp 11566 89
imp 11474 11567
imp 667 11568
all 11569
= 118 11558
imp 11571 89
all 11572
imp 11573 89
imp 11574 89
imp 11570 11575
imp 11576 89
imp 11577 89
imp 11562 11578
imp 11579 89
spec 11555 11142 1299
= 221 173
imp 11582 89
all 11583
imp 11584 89
spec 674 1 1299
spec 673 6 11586
mp 667 11587 1299
spec 480 5 1299
mp 11585 11588 11589
mp 11562 1299 11590
= 1 173
imp 11592 89
= 70 117
imp 11594 89
all 11595
imp 11596 89
= 70 153
imp 11598 89
all 11599
imp 11600 89
imp 11597 11601
spec 687 1 1299
spec 686 5 11603
spec 11602 173 11604
imp 747 264
imp 667 11606
spec 11607 1 1299
mp 667 11608 1299
spec 689 17 9205
spec 214 173 9203
mp 11474 11611 1299
mp 11593 11612 1299
mp 369 11610 11613
mp 702 11609 11614
mp 706 11605 11615
mp 11567 1299 11616
intro 11617
= 64 11558
spec 11565 5 1299
= 1471 11563
subst 1128 1 173 1299 9222
* 1 352
= 357 11623
spec 66 173 1299
spec 11624 5 11625
subst 11621 173 1 11622 11626
mp 11619 11620 11627
intro 11628
mp 11567 1299 11629
intro 11630
mp 11593 11618 11631
intro 11632
dne 11633
intro 11634
intro 11635
gen 11636
mp 11570 1299 11637
= 8 11558
imp 11639 89
all 11640
imp 11641 89
spec 5782 1 5783
spec 6838 11142 11643
mp 126 11644 1299
spec 697 1 1299
spec 696 6 11646
mp 11585 11647 11589
mp 11642 11645 11648
mp 11574 11638 11649
intro 11650
mp 11577 11591 11651
intro 11652
mp 11580 11581 11653
intro 11654
intro 11655
mp 126 1299 1299
intro 11657
intro 11658
mp 711 1299 11659
intro 11660
dne 11661
mp 126 11656 11662
intro 11663
mp 709 1299 1299
intro 11665
intro 11666
mp 711 1299 11667
intro 11668
dne 11669
mp 709 11664 11670
intro 11671
mp 712 1299 1299
intro 11673
intro 11674
mp 714 1299 11675
intro 11676
dne 11677
mp 712 11672 11678
intro 11679
mp 714 1299 5954
intro 11681
dne 11682
mp 667 11680 11683
intro 11684
mp 715 11685 1299
mp 11557 1299 11686
intro 11687
gen 11688
mp 717 1299 11689
intro 11690
dne 11691
intro 11692
gen 11693
mp 11487 11541 11694
gen 11695
mp 720 11470 11696
intro 11697
+ 7382 1
= 11699 69
imp 11700 89
all 11701
imp 11702 89
= 25 7382
imp 11704 89
all 11705
imp 11706 89
= 118 8194
imp 11708 89
all 11709
imp 11710 89
+ 8194 1
= 11712 5
imp 11713 89
all 11714
imp 11715 89
imp 11716 126
imp 11711 11717
spec 6839 7379 6840
spec 11718 59 11719
= 5 7379
imp 4676 126
spec 115 5 1299
spec 11722 7379 11723
= 1 7382
refl 7379
law 11726
subst 11725 7379 5 7405 11727
mp 11721 11724 11728
mp 11707 11720 11729
= 11712 153
imp 11731 89
all 11732
imp 11733 89
imp 667 11734
imp 9016 11735
= 152 3426
imp 11737 89
all 11738
imp 11739 89
imp 113 11740
imp 6887 11741
all 11742
= 2625 117
imp 11744 89
all 11745
imp 11746 89
= 3392 153
imp 11748 89
all 11749
imp 11750 89
imp 113 11751
imp 11747 11752
all 11753
all 11754
spec 162 5 1299
spec 11755 5 11756
spec 11743 51 11757
spec 11736 1 11758
mp 5989 11759 5991
mp 667 11760 1299
mp 11703 11730 11761
intro 11762
gen 11763
gen 11764
mp 698 11698 11765
intro 11766
+ 2647 1
= 11768 1514
imp 11769 89
all 11770
imp 11771 89
= 2699 18
imp 11773 89
all 11774
imp 11775 89
imp 11776 6836
all 11777
spec 171 5 1299
spec 11778 1 11779
spec 169 51 11780
= 174 1514
imp 11782 89
all 11783
imp 11784 89
= 11768 173
imp 11786 89
all 11787
imp 11788 89
+ 2649 1
= 11790 352
imp 11791 89
all 11792
imp 11793 89
= 11790 5
imp 11795 89
all 11796
imp 11797 89
imp 4368 11798
imp 11794 11799
+ 2686 1
= 11801 17
imp 11802 89
all 11803
imp 11804 89
= 11801 5
imp 11806 89
all 11807
imp 11808 89
imp 113 11809
imp 11805 11810
all 11811
spec 130 1514 1299
spec 11812 6 11813
spec 11800 1511 11814
= 1514 6
imp 9939 11798
spec 115 1514 1299
spec 11817 6 11818
refl 6
law 11820
subst 11592 6 1482 9950 11821
subst 9939 1482 6 11822 9937
mp 11816 11819 11823
mp 11789 11815 11824
= 7 1514
imp 11826 89
all 11827
imp 11828 89
= 449 173
imp 11830 89
all 11831
imp 11832 89
imp 191 4368
imp 11833 11834
spec 6052 198 6053
spec 11835 1511 11836
mp 178 11837 1299
= 198 1511
imp 1510 191
spec 115 198 1299
spec 11840 1511 11841
subst 1515 1511 221 1513 1531
subst 1510 221 1511 11843 1533
mp 11839 11842 11844
mp 11829 11838 11845
mp 11785 11825 11846
mp 11772 11781 11847
intro 11848
gen 11849
gen 11850
mp 691 11767 11851
intro 11852
= 3185 732
imp 11854 89
all 11855
imp 11856 89
* 117 64
= 11858 69
spec 11855 64 1299
* 132 1581
= 11861 1
* 676 5
* 3426 17
= 11864 1471
refl 11863
law 11866
subst 11865 676 17 1299 11867
= 1 11864
spec 8706 1 8707
spec 8237 5 11870
subst 11869 11863 11858 11871 11867
subst 11862 11863 69 11868 11872
mp 11859 11860 11873
intro 11874
mp 11857 1299 11875
intro 11876
gen 11877
mp 679 1299 11878
intro 11879
dne 11880
intro 11881
gen 11882
gen 11883
gen 11884
mp 688 11853 11885
intro 11886
+ 9499 1
= 11888 69
imp 11889 89
all 11890
imp 11891 89
= 221 9499
imp 11893 89
all 11894
imp 11895 89
= 11888 5
imp 11897 89
all 11898
imp 11899 89
imp 11900 667
imp 11896 11901
spec 11522 9499 11523
spec 11902 59 11903
= 51 9499
= 51 1
imp 11906 667
spec 115 51 1299
spec 11907 9499 11908
= 1 9499
refl 9499
law 11911
subst 11910 9499 51 9514 11912
mp 11905 11909 11913
mp 11896 11904 11914
= 11888 153
imp 11916 89
all 11917
imp 11918 89
imp 667 11919
imp 849 11920
= 6906 3426
imp 11922 89
all 11923
imp 11924 89
imp 113 11925
imp 743 11926
all 11927
spec 6921 5 6922
spec 11928 51 11929
spec 11921 1 11930
mp 663 11931 1299
mp 667 11932 1299
mp 11892 11915 11933
intro 11934
intro 11935
gen 11936
gen 11937
mp 675 11887 11938
intro 11939
imp 1125 109
imp 3867 11941
all 11942
all 11943
imp 657 11944
all 11945
imp 1420 2064
imp 11947 89
imp 11948 89
imp 236 11949
imp 11950 89
imp 11951 89
all 11952
imp 11953 89
imp 11954 89
all 11955
imp 11956 89
imp 1431 109
imp 11957 11958
all 11959
all 11960
ind 657
imp 2045 196
spec 475 17 1299
spec 11963 1 11964
mp 1431 11965 1299
subst 1128 1 0 11966 9222
spec 11963 5 11964
mp 11957 11968 1299
subst 4676 0 1 11967 11969
intro 11970
intro 11971
gen 11972
gen 11973
mp 11961 11962 11974
= 17 198
imp 3805 11976
imp 3870 4676
imp 11978 89
imp 11977 11979
imp 11980 89
imp 11981 89
imp 3803 11982
imp 11983 89
imp 11984 89
all 11985
imp 2418 1803
all 11987
all 11988
= 449 2437
imp 11990 89
all 11991
imp 11992 89
+ 2442 117
= 17 11994
imp 11995 89
all 11996
imp 11997 89
imp 11998 89
imp 11993 11999
imp 12000 89
imp 12001 89
imp 11989 12002
imp 12003 89
imp 12004 89
imp 236 12005
imp 12006 89
imp 12007 89
all 12008
imp 12009 89
imp 12010 89
all 12011
imp 12012 89
imp 436 2499
all 12014
imp 12015 199
imp 12015 89
imp 12017 109
imp 12018 89
imp 12016 12019
imp 12020 89
imp 12021 89
imp 12013 12022
imp 12023 89
imp 12024 89
all 12025
imp 12026 89
imp 3712 12027
imp 514 611
all 12029
imp 12030 199
imp 12030 89
imp 12032 109
imp 12033 89
imp 12031 12034
imp 12035 89
imp 12036 89
imp 3780 12037
imp 12038 89
imp 12039 89
all 12040
imp 12041 89
imp 3883 12042
all 12043
spec 628 117 1299
spec 12044 17 12045
spec 12028 5 12046
mp 3867 12047 1299
imp 12015 11976
imp 12017 4676
imp 12050 89
imp 12049 12051
imp 12052 89
imp 12053 89
imp 12013 12054
imp 12055 89
imp 12056 89
all 12057
imp 4438 2432
all 12059
all 12060
* 2270 5
s 12062
= 449 12063
imp 12064 89
all 12065
imp 12066 89
* 1 12063
+ 12068 117
= 17 12069
imp 12070 89
all 12071
imp 12072 89
imp 12073 89
imp 12067 12074
imp 12075 89
imp 12076 89
imp 12061 12077
imp 12078 89
imp 12079 89
imp 236 12080
imp 12081 89
imp 12082 89
all 12083
imp 12084 89
imp 12085 89
all 12086
imp 12087 89
imp 4168 199
imp 4170 109
imp 12090 89
imp 12089 12091
imp 12092 89
imp 12093 89
imp 12088 12094
imp 12095 89
imp 12096 89
all 12097
imp 12098 89
imp 3752 12099
imp 2527 591
imp 12101 89
imp 12102 89
imp 236 12103
imp 12104 89
imp 12105 89
all 12106
imp 12107 89
imp 12108 89
all 12109
imp 12110 89
imp 2554 199
imp 2556 109
imp 12113 89
imp 12112 12114
imp 12115 89
imp 12116 89
imp 12111 12117
imp 12118 89
imp 12119 89
all 12120
imp 12121 89
imp 2851 12122
all 12123
spec 628 132 1299
spec 12124 117 12125
spec 12100 5 12126
mp 3701 12127 1299
= 117 17
mp 12050 1299 1299
intro 12130
intro 12131
mp 12052 1299 12132
intro 12133
dne 12134
mp 12017 12135 1299
subst 3209 17 1 12136 3211
imp 11989 2451
imp 12138 89
imp 12139 89
imp 236 12140
imp 12141 89
imp 12142 89
all 12143
imp 12144 89
imp 12145 89
all 12146
imp 12147 89
= 4171 12063
imp 12149 89
all 12150
imp 12151 89
+ 12068 331
= 17 12153
imp 12154 89
all 12155
imp 12156 89
imp 12157 89
imp 12152 12158
imp 12159 89
imp 12160 89
imp 12061 12161
imp 12162 89
imp 12163 89
imp 236 12164
imp 12165 89
imp 12166 89
all 12167
imp 12168 89
imp 12169 89
all 12170
imp 12171 89
imp 12088 4676
imp 12172 12173
= 174 1790
imp 12175 89
all 12176
imp 12177 89
imp 12178 2524
all 12179
all 12180
* 2463 5
s 12182
= 330 12183
imp 12184 89
all 12185
imp 12186 89
* 1 12183
+ 12188 132
= 17 12189
imp 12190 89
all 12191
imp 12192 89
imp 12193 89
imp 12187 12194
imp 12195 89
imp 12196 89
imp 12181 12197
imp 12198 89
imp 12199 89
imp 236 12200
imp 12201 89
imp 12202 89
all 12203
imp 12204 89
imp 12205 89
all 12206
imp 12207 89
= 449 12183
imp 12209 89
all 12210
imp 12211 89
+ 12188 117
= 17 12213
imp 12214 89
all 12215
imp 12216 89
imp 12217 89
imp 12212 12218
imp 12219 89
imp 12220 89
imp 12181 12221
imp 12222 89
imp 12223 89
imp 236 12224
imp 12225 89
imp 12226 89
all 12227
imp 12228 89
imp 12229 89
all 12230
imp 12231 89
imp 12232 109
imp 12208 12233
all 12234
spec 12235 5 1299
spec 12174 1 12236
mp 12148 12237 1299
mp 12013 12238 1299
subst 4676 1 17 12137 12239
= 117 6
imp 12015 12241
= 117 5
imp 12017 12243
imp 12244 89
imp 12242 12245
mp 12244 1299 1299
intro 12247
intro 12248
mp 12246 1299 12249
intro 12250
dne 12251
mp 12017 12252 1299
subst 3340 5 17 12240 12253
mp 12129 1299 12254
intro 12255
mp 12049 1299 1299
intro 12257
intro 12258
mp 12052 1299 12259
intro 12260
dne 12261
mp 12015 12262 1299
subst 3209 17 198 12263 3211
= 173 198
subst 12265 5 1 12239 11821
subst 9936 198 17 12264 12266
mp 12242 1299 1299
intro 12268
intro 12269
mp 12246 1299 12270
intro 12271
dne 12272
mp 12015 12273 1299
subst 3340 6 17 12267 12274
mp 12129 1299 12275
intro 12276
mp 12017 12256 12277
intro 12278
dne 12279
intro 12280
mp 12053 1299 1299
intro 12282
intro 12283
mp 12055 1299 12284
intro 12285
dne 12286
mp 12053 12281 12287
intro 12288
mp 12013 1299 1299
intro 12290
intro 12291
mp 12055 1299 12292
intro 12293
dne 12294
mp 12013 12289 12295
intro 12296
mp 12056 12297 1299
mp 12129 1299 12298
intro 12299
gen 12300
mp 12058 12128 12301
intro 12302
dne 12303
intro 12304
mp 11981 1299 1299
intro 12306
intro 12307
mp 11983 1299 12308
intro 12309
dne 12310
mp 11981 12305 12311
intro 12312
mp 3803 1299 1299
intro 12314
intro 12315
mp 11983 1299 12316
intro 12317
dne 12318
mp 3803 12313 12319
intro 12320
mp 11984 12321 1299
mp 37 1299 12322
intro 12323
gen 12324
mp 11986 12048 12325
intro 12326
dne 12327
intro 12328
intro 12329
gen 12330
gen 12331
intro 12332
gen 12333
mp 11946 11975 12334
gen 12335
mp 659 11940 12336
intro 12337
imp 11986 89
= 117 198
imp 12015 12340
= 117 1
imp 12017 12342
imp 12343 89
imp 12341 12344
imp 12345 89
imp 12346 89
imp 12013 12347
imp 12348 89
imp 12349 89
all 12350
imp 12351 89
s 10548
= 7 12353
imp 12354 89
all 12355
imp 12356 89
* 1 12353
+ 12358 5
= 117 12359
imp 12360 89
all 12361
imp 12362 89
imp 12363 89
imp 12357 12364
imp 12365 89
imp 12366 89
all 12367
imp 4201 89
all 12369
imp 12370 89
all 12371
spec 503 5 1299
spec 12372 1 12373
spec 501 117 12374
= 132 198
imp 4168 12376
imp 4170 3340
imp 12378 89
imp 12377 12379
imp 12380 89
imp 12381 89
imp 12088 12382
imp 12383 89
imp 12384 89
all 12385
imp 12386 89
spec 12385 1 1299
= 132 229
imp 12389 89
all 12390
imp 12391 89
imp 12392 89
imp 227 12393
imp 12394 89
= 256 248
imp 12396 89
all 12397
imp 12398 89
imp 12399 89
imp 246 12400
imp 12401 89
= 256 279
imp 12403 89
all 12404
imp 12405 89
imp 12406 89
imp 277 12407
imp 12408 89
imp 1678 12409
= 256 293
imp 12411 89
all 12412
imp 12413 89
imp 12414 89
imp 292 12415
imp 12416 89
imp 1680 12417
imp 12418 89
imp 12410 12419
imp 12420 89
imp 12402 12421
imp 1759 12422
all 12423
all 12424
= 174 1764
imp 12426 89
all 12427
imp 12428 89
+ 1769 17
= 132 12430
imp 12431 89
all 12432
imp 12433 89
imp 12434 89
imp 12429 12435
imp 12436 89
imp 12437 89
imp 12425 12438
imp 12439 89
imp 12440 89
imp 12395 12441
imp 12442 89
imp 12443 89
all 12444
imp 12445 89
spec 12011 17 1299
= 221 4280
imp 12448 89
all 12449
imp 12450 89
+ 4285 0
= 117 12452
imp 12453 89
all 12454
imp 12455 89
imp 12456 89
imp 12451 12457
imp 12458 89
* 271 132
s 12460
= 270 12461
imp 12462 89
all 12463
imp 12464 89
* 1 12461
+ 12466 6
= 331 12467
imp 12468 89
all 12469
imp 12470 89
imp 12471 89
imp 12465 12472
imp 12473 89
imp 565 12474
= 7 12461
imp 12476 89
all 12477
imp 12478 89
+ 12466 5
= 331 12480
imp 12481 89
all 12482
imp 12483 89
imp 12484 89
imp 12479 12485
imp 12486 89
imp 567 12487
imp 12488 89
imp 12475 12489
imp 12490 89
imp 1020 12491
imp 558 12492
all 12493
all 12494
imp 12495 12367
imp 12496 89
imp 12497 89
imp 12459 12498
imp 12499 89
spec 12444 5 1299
mp 12459 1299 1299
= 449 2270
imp 12503 89
all 12504
imp 12505 89
imp 1676 611
all 12507
* 1054 331
s 12509
= 270 12510
imp 12511 89
all 12512
imp 12513 89
* 1 12510
+ 12515 6
= 256 12516
imp 12517 89
all 12518
imp 12519 89
imp 12520 89
imp 12514 12521
imp 12522 89
imp 12508 12523
imp 12508 89
= 7 12510
imp 12526 89
all 12527
imp 12528 89
+ 12515 5
= 256 12530
imp 12531 89
all 12532
imp 12533 89
imp 12534 89
imp 12529 12535
imp 12536 89
imp 12525 12537
imp 12538 89
imp 12524 12539
imp 12540 89
imp 5312 12541
imp 12506 12542
* 271 256
s 12544
= 270 12545
imp 12546 89
all 12547
imp 12548 89
* 1 12545
+ 12550 6
= 432 12551
imp 12552 89
all 12553
imp 12554 89
imp 12555 89
imp 12549 12556
imp 12557 89
imp 1796 12558
= 7 12545
imp 12560 89
all 12561
imp 12562 89
+ 12550 5
= 432 12564
imp 12565 89
all 12566
imp 12567 89
imp 12568 89
imp 12563 12569
imp 12570 89
imp 1798 12571
imp 12572 89
imp 12559 12573
imp 12574 89
imp 878 12575
imp 2467 12576
all 12577
spec 12578 5 1299
spec 12543 1 12579
= 3445 1090
imp 12581 89
all 12582
imp 12583 89
imp 5554 4368
imp 5833 12585
spec 6052 256 6053
spec 12586 505 12587
mp 558 12588 1299
spec 107 256 1299
mp 12584 12589 12590
mp 1094 12580 12591
mp 1020 12592 1299
intro 12593
intro 12594
gen 12595
gen 12596
mp 12495 1299 12597
mp 12366 12598 1299
intro 12599
mp 12497 12502 12600
intro 12601
mp 12500 12501 12602
intro 12603
mp 12446 12447 12604
intro 12605
mp 12013 1299 12606
* 1098 17
s 12608
= 270 12609
imp 12610 89
all 12611
imp 12612 89
* 1 12609
+ 12614 6
= 117 12615
imp 12616 89
all 12617
imp 12618 89
imp 12619 89
imp 12613 12620
imp 12621 89
= 330 12609
imp 12623 89
all 12624
imp 12625 89
+ 12614 132
= 117 12627
imp 12628 89
all 12629
imp 12630 89
imp 12631 89
imp 12626 12632
imp 12633 89
* 2376 117
s 12635
= 4171 12636
imp 12637 89
all 12638
imp 12639 89
* 1 12636
+ 12641 331
= 132 12642
imp 12643 89
all 12644
imp 12645 89
imp 12646 89
imp 12640 12647
imp 12648 89
= 7 12636
imp 12650 89
all 12651
imp 12652 89
+ 12641 5
= 132 12654
imp 12655 89
all 12656
imp 12657 89
imp 12658 89
imp 12653 12659
imp 12660 89
imp 12661 3340
imp 12649 12662
* 2471 132
s 12664
= 174 12665
imp 12666 89
all 12667
imp 12668 89
* 1 12665
+ 12670 17
= 331 12671
imp 12672 89
all 12673
imp 12674 89
imp 12675 89
imp 12669 12676
imp 12677 89
= 7 12665
imp 12679 89
all 12680
imp 12681 89
+ 12670 5
= 331 12683
imp 12684 89
all 12685
imp 12686 89
imp 12687 89
imp 12682 12688
imp 12689 89
imp 12690 109
imp 12678 12691
all 12692
imp 5312 109
imp 5300 12694
all 12695
all 12696
= 432 405
imp 12698 89
all 12699
imp 12700 89
imp 12701 89
imp 403 12702
imp 12703 89
= 432 417
imp 12705 89
all 12706
imp 12707 89
imp 12708 89
imp 416 12709
imp 12710 89
imp 12711 109
imp 12704 12712
all 12713
all 12714
all 12715
spec 430 17 1299
spec 12716 5 12717
spec 12697 329 12718
spec 12693 117 12719
spec 12663 198 12720
mp 12634 12721 1299
imp 12015 12622
= 7 12609
imp 12724 89
all 12725
imp 12726 89
+ 12614 5
= 117 12728
imp 12729 89
all 12730
imp 12731 89
imp 12732 89
imp 12727 12733
imp 12734 89
imp 12017 12735
imp 12736 89
imp 12723 12737
= 4171 332
imp 12739 89
all 12740
imp 12741 89
= 5091 505
imp 12743 89
all 12744
imp 12745 89
* 505 117
s 12747
= 7 12748
imp 12749 89
all 12750
imp 12751 89
* 1 12748
+ 12753 5
= 132 12754
imp 12755 89
all 12756
imp 12757 89
imp 12758 89
imp 12752 12759
imp 12760 89
= 270 12636
imp 12762 89
all 12763
imp 12764 89
+ 12641 6
= 132 12766
imp 12767 89
all 12768
imp 12769 89
imp 12770 89
imp 12765 12771
imp 12772 89
imp 4168 12773
imp 4170 12661
imp 12775 89
imp 12774 12776
imp 12777 89
imp 12761 12778
imp 12746 12779
imp 1094 12492
all 12781
spec 12782 132 1299
spec 12780 1 12783
spec 97 329 1299
mp 12742 12784 12785
mp 12366 12786 1299
mp 12723 1299 1299
intro 12788
intro 12789
mp 12738 12787 12790
intro 12791
dne 12792
mp 12015 12793 1299
mp 12622 12722 12794
intro 12795
mp 12341 1299 12796
spec 12663 1 12720
mp 12634 12798 1299
mp 12736 1299 1299
intro 12800
intro 12801
mp 12738 12787 12802
intro 12803
dne 12804
mp 12017 12805 1299
mp 12735 12799 12806
intro 12807
mp 12343 12797 12808
intro 12809
mp 12346 12607 12810
intro 12811
mp 12349 12388 12812
intro 12813
mp 12387 1299 12814
intro 12815
gen 12816
mp 12368 12375 12817
intro 12818
dne 12819
intro 12820
mp 542 1299 1299
intro 12822
intro 12823
mp 544 1299 12824
intro 12825
dne 12826
mp 542 12821 12827
intro 12828
mp 526 1299 1299
intro 12830
intro 12831
mp 544 1299 12832
intro 12833
dne 12834
mp 526 12829 12835
intro 12836
mp 545 1299 1299
intro 12838
intro 12839
mp 547 1299 12840
intro 12841
dne 12842
mp 545 12837 12843
intro 12844
mp 547 1299 5045
intro 12846
dne 12847
mp 236 12845 12848
intro 12849
mp 548 12850 1299
mp 12352 1299 12851
intro 12852
gen 12853
mp 550 1299 12854
intro 12855
dne 12856
mp 12339 1299 12857
intro 12858
gen 12859
mp 553 1299 12860
intro 12861
dne 12862
intro 12863
gen 12864
gen 12865
gen 12866
mp 629 12338 12867
intro 12868
imp 392 89
all 12870
+ 826 5
= 12872 17
imp 12873 89
all 12874
imp 12875 89
imp 12876 89
imp 416 12877
imp 12878 89
imp 12879 89
all 12880
imp 12881 89
spec 492 1580 1299
spec 12882 17 12883
imp 424 89
all 12885
imp 12886 89
spec 12885 1 1299
= 12872 331
imp 12889 89
all 12890
imp 12891 89
imp 12892 89
imp 416 12893
imp 12894 89
imp 12895 424
* 756 1
+ 12897 5
= 12898 256
imp 12899 89
all 12900
imp 12901 89
imp 12902 89
imp 4043 12903
imp 12904 89
imp 12905 4052
all 12906
= 385 432
imp 12908 89
all 12909
imp 12910 89
imp 12911 89
imp 246 12912
imp 12913 89
= 432 248
imp 12915 89
all 12916
imp 12917 89
imp 12918 89
imp 246 12919
imp 12920 89
imp 12914 12921
all 12922
all 12923
spec 497 117 1299
spec 12924 17 12925
spec 12907 5 12926
spec 12896 1 12927
mp 392 12928 1299
mp 255 12888 12929
intro 12930
mp 12887 1299 12931
intro 12932
gen 12933
mp 12871 12884 12934
intro 12935
dne 12936
gen 12937
gen 12938
gen 12939
mp 504 12869 12940
intro 12941
mp 246 1299 1299
intro 12943
intro 12944
mp 391 1299 12945
intro 12946
dne 12947
mp 246 1299 12948
mp 389 1299 1299
intro 12950
intro 12951
mp 391 1299 12952
intro 12953
dne 12954
spec 407 1 1299
= 331 1
+ 6773 17
= 12958 42
= 826 404
spec 66 242 1299
spec 12960 1 12961
refl 385
law 12963
subst 12959 384 247 12962 12964
= 1 12958
subst 12966 385 132 1299 12964
subst 12957 385 248 12965 12967
mp 249 12956 12968
intro 12969
mp 409 1299 12970
intro 12971
gen 12972
mp 388 12955 12973
intro 12974
dne 12975
mp 252 12949 12976
intro 12977
intro 12978
gen 12979
gen 12980
gen 12981
gen 12982
mp 498 12942 12983
intro 12984
= 370 173
imp 12986 89
all 12987
imp 12988 89
imp 12989 89
imp 369 12990
imp 12991 89
imp 12992 89
all 12993
imp 12994 89
imp 491 12995
all 12996
= 7 173
imp 12998 89
all 12999
imp 13000 89
+ 10680 5
= 13002 0
imp 13003 89
all 13004
imp 13005 89
imp 13006 89
imp 13001 13007
imp 13008 89
imp 13009 89
all 13010
imp 13011 89
ind 491
+ 58 0
= 13014 0
imp 13015 89
all 13016
imp 13017 89
imp 13018 89
imp 480 13019
imp 13020 89
spec 13010 0 1299
* 198 0
+ 13023 0
= 13024 0
spec 13016 0 1299
* 6 0
+ 13027 0
= 13028 1
mul0 198
law 13030
add0 13023
law 13032
subst 13029 13023 0 13031 13033
mp 13025 13026 13034
intro 13035
mp 13018 11514 13036
intro 13037
mp 13021 13022 13038
intro 13039
mp 13012 13013 13040
+ 340 5
= 13042 352
imp 13043 89
all 13044
imp 13045 89
imp 13046 89
imp 8995 13047
imp 13048 89
imp 13049 89
all 13050
imp 13051 89
mp 485 1299 1299
intro 13053
intro 13054
mp 487 1299 13055
intro 13056
dne 13057
+ 10087 5
= 13059 329
imp 13060 89
all 13061
imp 13062 89
imp 13063 89
imp 9081 13064
imp 13065 89
imp 13066 89
all 13067
imp 13068 89
= 6 352
imp 13070 89
= 4319 329
imp 13072 89
all 13073
imp 13074 89
+ 340 173
= 13076 352
imp 13077 89
all 13078
imp 13079 89
imp 13080 89
imp 13075 13081
imp 13082 89
spec 13067 6 1299
imp 9936 89
= 1055 5
imp 13086 89
all 13087
imp 13088 89
imp 13085 13089
imp 4368 13090
spec 215 6 1299
spec 13091 352 13092
mp 5997 13093 1299
mp 13071 13094 1299
mp 13075 1299 13095
+ 357 6
= 13097 173
spec 13078 1 1299
+ 337 173
= 13100 1
s 370
+ 337 17
s 13103
= 13104 198
refl 13102
law 13106
subst 13105 370 17 1299 13107
addS 357 5
law 13109
subst 13101 13102 173 13108 13110
mp 13098 13099 13111
intro 13112
mp 13080 13096 13113
intro 13114
mp 13083 13084 13115
intro 13116
mp 13069 1299 13117
intro 13118
+ 340 0
= 13120 352
imp 13121 89
all 13122
imp 13123 89
imp 13124 89
imp 6895 13125
imp 13126 89
spec 13067 0 1299
spec 480 117 1299
mp 6895 1299 13129
* 352 198
+ 13131 0
= 13132 173
spec 13122 198 1299
* 329 6
+ 13135 0
= 13136 1
+ 357 352
+ 337 329
= 13139 1
+ 64 1
+ 64 173
= 13141 13142
= 1 329
subst 11592 6 352 1299 11821
refl 352
law 13146
subst 13144 352 6 13145 13147
+ 58 6
refl 13149
law 13150
subst 13143 6 352 13148 13151
subst 13140 13097 173 13111 13152
mulS 352 1
law 13154
add0 13131
law 13156
subst 13137 13131 13138 13155 13157
subst 13137 13138 173 13153 13158
mp 13133 13134 13159
intro 13160
mp 13124 13130 13161
intro 13162
mp 13127 13128 13163
intro 13164
mp 13069 1299 13165
intro 13166
mp 13071 13119 13167
intro 13168
dne 13169
mp 13069 1299 13170
intro 13171
gen 13172
mp 484 13058 13173
intro 13174
dne 13175
intro 13176
mp 369 1299 1299
intro 13178
intro 13179
mp 487 1299 13180
intro 13181
dne 13182
mp 369 13177 13183
mp 13052 1299 13184
intro 13185
gen 13186
mp 490 1299 13187
intro 13188
dne 13189
intro 13190
gen 13191
mp 12997 13041 13192
gen 13193
mp 493 12985 13194
intro 13195
imp 102 480
spec 180 0 1299
spec 13197 1 13198
mp 102 13199 3589
gen 13200
mp 481 13196 13201
intro 13202
= 5 0
= 330 4280
imp 13205 89
all 13206
imp 13207 89
+ 4285 132
= 117 13209
imp 13210 89
all 13211
imp 13212 89
imp 13213 89
imp 13208 13214
imp 13215 89
imp 4293 12342
imp 13216 13217
= 174 4243
imp 13219 89
all 13220
imp 13221 89
+ 4248 17
= 132 13223
imp 13224 89
all 13225
imp 13226 89
imp 13227 89
imp 13222 13228
imp 13229 89
= 7 4243
imp 13231 89
all 13232
imp 13233 89
+ 4248 5
= 132 13235
imp 13236 89
all 13237
imp 13238 89
imp 13239 89
imp 13234 13240
imp 13241 89
imp 13242 109
imp 13230 13243
all 13244
= 256 405
imp 13246 89
all 13247
imp 13248 89
imp 13249 89
imp 403 13250
imp 13251 89
= 256 417
imp 13253 89
all 13254
imp 13255 89
imp 13256 89
imp 416 13257
imp 13258 89
imp 13259 109
imp 13252 13260
all 13261
all 13262
all 13263
spec 430 5 1299
spec 13264 1 13265
spec 428 0 13266
spec 13245 17 13267
spec 13218 0 13268
mp 461 13269 1299
mp 236 13270 1299
intro 13271
mp 461 1299 1299
intro 13273
intro 13274
mp 463 1299 13275
intro 13276
dne 13277
mp 461 13272 13278
intro 13279
mp 448 1299 1299
intro 13281
intro 13282
mp 463 1299 13283
intro 13284
dne 13285
mp 448 13280 13286
intro 13287
mp 464 1299 1299
intro 13289
intro 13290
mp 466 1299 13291
intro 13292
dne 13293
mp 464 13288 13294
intro 13295
mp 466 1299 5045
intro 13297
dne 13298
mp 236 13296 13299
intro 13300
mp 467 13301 1299
mp 3203 1299 13302
intro 13303
gen 13304
mp 469 1299 13305
intro 13306
dne 13307
mp 13204 1299 13308
intro 13309
gen 13310
mp 472 1299 13311
intro 13312
dne 13313
intro 13314
gen 13315
gen 13316
mp 476 13203 13317
intro 13318
+ 826 17
= 13320 331
imp 13321 89
all 13322
imp 13323 89
imp 13324 89
imp 403 13325
imp 13326 89
+ 6948 117
= 13328 256
imp 13329 89
all 13330
imp 13331 89
imp 13332 89
imp 6754 13333
imp 13334 89
= 7 1445
imp 13336 89
all 13337
imp 13338 89
+ 6948 5
= 13340 256
imp 13341 89
all 13342
imp 13343 89
imp 13344 89
imp 13339 13345
imp 13346 89
imp 13347 4676
imp 13335 13348
+ 6960 17
= 13350 432
imp 13351 89
all 13352
imp 13353 89
imp 13354 89
imp 6142 13355
imp 13356 89
= 7 6138
imp 13358 89
all 13359
imp 13360 89
+ 6960 5
= 13362 432
imp 13363 89
all 13364
imp 13365 89
imp 13366 89
imp 13361 13367
imp 13368 89
imp 13369 109
imp 13357 13370
all 13371
= 358 510
imp 13373 89
all 13374
imp 13375 89
imp 13376 89
imp 356 13377
imp 13378 89
= 370 510
imp 13380 89
all 13381
imp 13382 89
imp 13383 89
imp 369 13384
imp 13385 89
imp 13386 109
imp 13379 13387
all 13388
all 13389
spec 382 132 1299
spec 13390 241 13391
spec 13372 5 13392
spec 13349 1 13393
+ 6112 5
= 256 13395
imp 13396 89
all 13397
imp 13398 89
imp 13399 89
imp 13339 13400
imp 13401 89
imp 13402 13347
+ 6982 5
= 13404 432
imp 13405 89
all 13406
imp 13407 89
imp 13408 89
imp 869 13409
imp 13410 89
imp 878 13411
all 13412
= 510 248
imp 13414 89
all 13415
imp 13416 89
imp 13417 89
imp 246 13418
imp 13419 89
= 385 510
imp 13421 89
all 13422
imp 13423 89
imp 13424 89
imp 246 13425
imp 13426 89
imp 13420 13427
all 13428
all 13429
spec 396 132 1299
spec 13430 117 13431
spec 13413 17 13432
spec 13403 5 13433
mp 412 13434 1299
mp 13327 13394 13435
spec 13403 1 13433
mp 424 13437 1299
mp 12895 13436 13438
intro 13439
intro 13440
gen 13441
gen 13442
gen 13443
gen 13444
gen 13445
mp 431 13319 13446
intro 13447
mp 254 1299 12945
intro 13449
dne 13450
mp 246 1299 13451
spec 13322 1 1299
= 12958 1
subst 13454 248 132 6693 12965
mp 386 13453 13455
intro 13456
mp 13324 1299 13457
intro 13458
gen 13459
mp 251 6683 13460
intro 13461
dne 13462
mp 389 13452 13463
intro 13464
intro 13465
gen 13466
gen 13467
gen 13468
gen 13469
mp 397 13448 13470
intro 13471
imp 342 89
all 13473
= 338 13103
= 2942 1485
= 132 117
imp 13476 13477
= 2626 13
= 331 5
imp 13479 13480
all 13481
spec 46 117 1299
spec 13482 17 13483
spec 13478 337 13484
+ 10548 132
= 13486 1
= 256 1
+ 10087 117
+ 10548 117
= 13489 13490
imp 702 4676
imp 126 13492
spec 219 5 1299
spec 13493 1 13494
= 449 332
imp 13496 89
all 13497
imp 13498 89
= 330 505
imp 13500 89
all 13501
imp 13502 89
+ 576 117
= 13504 256
+ 10087 132
= 13506 256
imp 13507 209
imp 13505 13508
imp 13503 13509
= 4171 1090
imp 13511 89
all 13512
imp 13513 89
+ 1763 132
= 13515 432
* 505 1
+ 13517 331
= 13518 432
imp 13519 209
imp 13516 13520
imp 13514 13521
all 13522
= 5091 2270
imp 13524 89
all 13525
imp 13526 89
+ 2436 331
= 13528 510
* 1090 1
+ 13530 17
= 13531 510
imp 13532 209
imp 13529 13533
imp 13527 13534
all 13535
all 13536
= 330 2463
imp 13538 89
all 13539
imp 13540 89
+ 12062 117
= 13542 559
* 2270 1
+ 13544 17
= 13545 559
imp 13546 209
imp 13543 13547
imp 13541 13548
all 13549
all 13550
all 13551
= 338 1672
= 341 1672
imp 13554 209
imp 13553 13555
imp 336 13556
all 13557
all 13558
all 13559
all 13560
spec 350 331 1299
spec 13561 132 13562
spec 13552 17 13563
spec 13537 117 13564
spec 13523 1 13565
spec 13510 5 13566
mp 13499 13567 1299
mp 342 13568 1299
mp 339 13569 1299
mp 113 13495 13570
= 4171 505
imp 13572 89
all 13573
imp 13574 89
= 13486 256
= 13489 256
imp 13577 702
imp 13576 13578
imp 13575 13579
= 5091 1090
imp 13581 89
all 13582
imp 13583 89
+ 1763 331
= 13585 432
+ 13517 132
= 13587 432
imp 13588 209
imp 13586 13589
imp 13584 13590
all 13591
= 4783 2270
imp 13593 89
all 13594
imp 13595 89
+ 2436 256
= 13597 510
imp 13598 13533
imp 13596 13599
all 13600
all 13601
spec 13552 117 13563
spec 13602 17 13603
spec 13592 5 13604
spec 13580 1 13605
mp 336 13606 1299
mp 339 13607 1299
mp 342 13608 1299
mp 209 13571 13609
subst 2310 5 1 13610 2579
subst 1128 1 5 13611 9222
refl 13103
law 13613
subst 13491 5 1 13612 13614
= 1 13504
refl 341
law 13617
subst 13616 341 331 1299 13618
subst 13488 341 13103 13615 13619
subst 13487 331 13103 13620 1299
mp 13475 13485 13621
mp 12129 1299 13622
intro 13623
gen 13624
mp 13474 1299 13625
intro 13626
dne 13627
mp 37 1299 13628
intro 13629
gen 13630
mp 361 1299 13631
intro 13632
dne 13633
intro 13634
mp 374 1299 1299
intro 13636
intro 13637
mp 376 1299 13638
intro 13639
dne 13640
mp 374 13635 13641
intro 13642
mp 376 1299 13180
intro 13644
dne 13645
mp 369 13643 13646
intro 13647
mp 377 13648 1299
intro 13649
mp 362 1299 1299
intro 13651
intro 13652
mp 364 1299 13653
intro 13654
dne 13655
mp 362 13650 13656
intro 13657
mp 356 1299 1299
intro 13659
intro 13660
mp 364 1299 13661
intro 13662
dne 13663
mp 356 13658 13664
intro 13665
mp 365 13666 1299
intro 13667
intro 13668
gen 13669
gen 13670
gen 13671
gen 13672
mp 383 13472 13673
intro 13674
s 13486
+ 13676 1
= 13677 13486
imp 13678 89
all 13679
imp 13680 89
spec 186 338 1299
+ 13504 1
= 13683 13486
imp 13684 89
all 13685
imp 13686 89
= 13677 13504
imp 13688 89
all 13689
imp 13690 89
+ 12747 331
s 13692
+ 13693 1
* 505 17
+ 13695 132
= 13694 13696
imp 13697 89
all 13698
imp 13699 89
+ 13696 1
= 13701 5
imp 13702 89
all 13703
imp 13704 89
= 13694 5
imp 13706 89
all 13707
imp 13708 89
imp 13705 13709
imp 13700 13710
* 1090 132
+ 13712 256
s 13713
+ 13714 1
= 13715 17
imp 13716 89
all 13717
imp 13718 89
= 13715 5
imp 13720 89
all 13721
imp 13722 89
imp 113 13723
imp 13719 13724
all 13725
s 338
spec 130 13727 1299
spec 13726 341 13728
spec 13711 338 13729
+ 10548 332
+ 13731 1
= 13732 13504
imp 13733 89
all 13734
imp 13735 89
= 13677 13731
imp 13737 89
all 13738
imp 13739 89
+ 12747 505
= 13694 13741
imp 13742 89
all 13743
imp 13744 89
+ 13741 1
= 13746 5
imp 13747 89
all 13748
imp 13749 89
imp 13750 13709
imp 13745 13751
spec 13726 13139 13728
spec 13752 341 13753
+ 10548 329
+ 13755 1
= 13756 13731
imp 13757 89
all 13758
imp 13759 89
= 13677 13755
imp 13761 89
all 13762
imp 13763 89
+ 12747 332
= 13694 13765
imp 13766 89
all 13767
imp 13768 89
+ 13765 1
= 13770 5
imp 13771 89
all 13772
imp 13773 89
imp 13774 13709
imp 13769 13775
+ 337 352
spec 13726 13777 13728
spec 13776 13139 13778
= 13727 13777
= 13676 1
imp 13781 13709
spec 115 13727 1299
spec 13782 13777 13783
= 1 13755
addS 337 117
law 13786
refl 13777
law 13788
subst 13785 13777 13727 13787 13789
mp 13780 13784 13790
mp 13764 13779 13791
+ 10548 1
= 13793 10548
imp 13794 89
all 13795
imp 13796 89
+ 12747 1
= 13798 12747
imp 13799 89
all 13800
imp 13801 89
= 4171 5
imp 13803 89
all 13804
imp 13805 89
+ 12747 5
= 13770 13807
imp 13808 89
all 13809
imp 13810 89
imp 13806 13811
imp 13802 13812
+ 13712 1
= 13814 13712
imp 13815 89
all 13816
imp 13817 89
+ 13712 17
+ 13819 1
+ 13712 5
= 13820 13821
imp 13822 89
all 13823
imp 13824 89
imp 113 13825
imp 13818 13826
all 13827
+ 4897 1
= 13829 117
imp 13830 89
all 13831
imp 13832 89
+ 4897 17
+ 13834 1
= 13835 140
imp 13836 89
all 13837
imp 13838 89
imp 113 13839
imp 13833 13840
all 13841
all 13842
spec 149 337 1299
spec 13843 337 13844
spec 13828 352 13845
spec 13813 329 13846
spec 97 337 1299
mp 13797 13847 13848
mp 336 13849 1299
mp 13760 13792 13850
mp 13740 13754 13851
+ 576 1
= 13853 13504
imp 13854 89
all 13855
imp 13856 89
= 13732 576
imp 13858 89
all 13859
imp 13860 89
= 13746 13695
imp 13862 89
all 13863
imp 13864 89
+ 13695 1
= 13866 5
imp 13867 89
all 13868
imp 13869 89
imp 13870 13750
imp 13865 13871
+ 13712 1090
+ 13873 1
= 13874 17
imp 13875 89
all 13876
imp 13877 89
= 13874 5
imp 13879 89
all 13880
imp 13881 89
imp 113 13882
imp 13878 13883
all 13884
spec 130 13139 1299
spec 13885 340 13886
spec 13872 341 13887
* 332 173
+ 13889 1
= 13890 576
imp 13891 89
all 13892
imp 13893 89
= 13732 13889
imp 13895 89
all 13896
imp 13897 89
* 505 352
= 13746 13899
imp 13900 89
all 13901
imp 13902 89
+ 13899 1
= 13904 5
imp 13905 89
all 13906
imp 13907 89
imp 13908 13750
imp 13903 13909
spec 13885 13135 13886
spec 13910 340 13911
= 13139 13135
= 13731 1
imp 13914 13750
spec 115 13139 1299
spec 13915 13135 13916
= 1 13889
mulS 329 5
law 13919
refl 13135
law 13921
subst 13918 13135 13139 13920 13922
mp 13913 13917 13923
mp 13898 13912 13924
= 13904 1763
imp 13926 89
all 13927
imp 13928 89
imp 4368 13929
imp 12746 13930
= 4783 1090
imp 13932 89
all 13933
imp 13934 89
* 1090 17
+ 13936 1
= 13937 2436
imp 13938 89
all 13939
imp 13940 89
imp 113 13941
imp 13935 13942
all 13943
= 4796 117
imp 13945 89
all 13946
imp 13947 89
* 2270 17
+ 13949 1
= 13950 153
imp 13951 89
all 13952
imp 13953 89
imp 113 13954
imp 13948 13955
all 13956
all 13957
spec 162 329 1299
spec 13958 329 13959
spec 13944 6 13960
spec 13931 1 13961
mp 12742 13962 12785
mp 191 13963 1299
mp 13894 13925 13964
mp 13861 13888 13965
= 341 341
spec 13855 17 1299
mp 13967 13968 13618
intro 13969
mp 13857 13966 13970
mp 13736 13852 13971
mp 13691 13730 13972
= 341 338
= 13504 1
imp 13975 13705
spec 115 341 1299
spec 13976 338 13977
= 1 13486
refl 338
law 13980
subst 13979 338 331 1299 13981
subst 13975 331 338 13982 1299
mp 13974 13978 13983
mp 13687 13973 13984
mp 13681 13682 13985
intro 13986
imp 209 89
spec 327 1 1299
spec 326 5 13989
mp 13988 13990 1299
mp 191 13987 13991
intro 13992
dne 13993
intro 13994
intro 13995
intro 13996
gen 13997
gen 13998
gen 13999
gen 14000
gen 14001
gen 14002
mp 351 13675 14003
intro 14004
imp 1128 89
spec 214 5 9203
mp 209 14007 3484
spec 11722 1 11723
subst 1128 1 5 1299 9222
mp 109 14009 14010
mp 113 1299 14011
intro 14012
mp 14006 14008 14013
intro 14014
gen 14015
gen 14016
mp 328 14005 14017
intro 14018
= 0 229
imp 14020 89
all 14021
imp 14022 89
imp 14023 89
imp 227 14024
imp 14025 89
imp 606 266
all 14027
= 0 279
imp 14029 89
all 14030
imp 14031 89
imp 14032 89
imp 277 14033
imp 14034 89
imp 14028 14035
imp 14028 89
= 0 293
imp 14038 89
all 14039
imp 14040 89
imp 14041 89
imp 292 14042
imp 14043 89
imp 14037 14044
imp 14045 89
imp 14036 14046
imp 14047 89
imp 6025 14048
imp 240 14049
all 14050
all 14051
imp 14026 89
imp 14052 14053
imp 14054 89
imp 14055 89
imp 14026 14056
imp 14057 89
imp 14058 89
all 14059
imp 14060 89
spec 318 0 1299
* 51 0
s 14063
= 221 14064
imp 14065 89
all 14066
imp 14067 89
* 1 14064
+ 14069 0
= 0 14070
imp 14071 89
all 14072
imp 14073 89
imp 14074 89
imp 14068 14075
imp 14076 89
* 173 0
s 14078
= 7 14079
imp 14080 89
all 14081
imp 14082 89
* 1 14079
+ 14084 5
= 0 14085
imp 14086 89
all 14087
imp 14088 89
imp 14089 89
imp 14083 14090
imp 14091 89
* 271 0
s 14093
= 270 14094
imp 14095 89
all 14096
imp 14097 89
* 1 14094
+ 14099 6
= 0 14100
imp 14101 89
all 14102
imp 14103 89
imp 14104 89
imp 14098 14105
imp 14106 89
imp 1047 14107
= 7 14094
imp 14109 89
all 14110
imp 14111 89
+ 14099 5
= 0 14113
imp 14114 89
all 14115
imp 14116 89
imp 14117 89
imp 14112 14118
imp 14119 89
imp 1048 14120
imp 14121 89
imp 14108 14122
imp 14123 89
imp 14092 14124
imp 240 14125
all 14126
all 14127
imp 14077 89
imp 14128 14129
imp 14130 89
imp 14131 89
imp 14077 14132
imp 14133 89
spec 14059 0 1299
+ 51 0
= 14136 14064
spec 14066 0 1299
= 14136 1
= 1 14064
= 14064 198
mul0 51
law 14142
refl 14064
law 14144
subst 14141 14063 0 14143 14145
subst 14140 14064 51 14146 14145
add0 51
law 14148
subst 14139 51 14064 14147 14149
mp 14137 14138 14150
intro 14151
mp 14068 1299 14152
* 0 14064
+ 14154 0
= 0 14155
spec 14072 0 1299
= 1 14155
= 14155 1
+ 0 0
add0 0
law 14161
= 14155 1517
= 14154 1
* 0 51
spec 49 51 1299
= 14154 48
refl 14154
law 14168
subst 14167 14064 51 14146 14169
subst 14164 14165 0 14166 14170
refl 14155
law 14172
subst 14163 14154 0 14171 14173
subst 14159 14160 0 14162 14174
subst 14158 14155 0 14175 14173
mp 14156 14157 14176
intro 14177
mp 14074 14153 14178
intro 14179
mp 14077 1299 14180
mp 14128 1299 6065
mp 14077 14182 14180
intro 14183
mp 14131 14181 14184
intro 14185
mp 14134 14135 14186
intro 14187
mp 14061 14062 14188
intro 14189
gen 14190
mp 321 14019 14191
intro 14192
spec 6052 1 6053
spec 8972 5 14194
spec 4679 1 4680
mp 113 14196 1299
mp 192 14197 1299
mp 191 14195 14198
mp 209 14199 1299
mp 6034 6035 14200
intro 14201
dne 14202
intro 14203
intro 14204
gen 14205
gen 14206
mp 220 14193 14207
intro 14208
mp 197 11457 1299
= 330 117
imp 14211 89
all 14212
imp 14213 89
spec 14212 1 1299
+ 329 5
= 14216 1
= 1 138
refl 140
law 14219
subst 14218 140 17 1299 14220
subst 3209 17 140 14221 3211
= 14216 133
+ 2619 1
+ 2674 5
= 14225 1
+ 2674 1
= 14227 2950
spec 9374 117 9375
spec 14228 1 14229
subst 14226 2677 2934 2948 14230
= 14216 13
refl 449
law 14233
subst 14232 352 2619 8368 14234
subst 14217 14224 2934 14231 14235
subst 14217 2934 2931 2965 14236
subst 14223 198 5 10697 14237
subst 14217 140 17 14222 14238
mp 8967 14215 14239
intro 14240
mp 14214 1299 14241
intro 14242
gen 14243
mp 201 14210 14244
intro 14245
dne 14246
mp 8970 1299 14247
intro 14248
= 117 118
subst 14250 0 1 11463 2158
subst 12342 25 5 1299 14251
mp 37 1299 14252
intro 14253
dne 14254
mp 8970 1299 14255
intro 14256
mp 197 14249 14257
intro 14258
dne 14259
mp 8970 1299 14260
intro 14261
gen 14262
mp 112 1299 14263
intro 14264
dne 14265
intro 14266
intro 14267
gen 14268
gen 14269
mp 216 14209 14270
intro 14271
imp 191 89
= 8 173
imp 14274 89
all 14275
imp 14276 89
imp 14273 14277
all 14278
imp 211 14279
all 14280
imp 102 89
imp 14282 1155
all 14283
ind 211
mp 102 1299 3589
intro 14286
dne 14287
intro 14288
gen 14289
mp 14284 14285 14290
= 25 352
imp 14292 89
all 14293
imp 14294 89
spec 180 1 1299
spec 179 17 14296
imp 11549 747
spec 14298 1 1299
= 330 6
imp 14300 89
all 14301
imp 14302 89
imp 911 14303
spec 180 17 1299
spec 14304 1 14305
mp 126 14306 1299
subst 6049 198 5 10697 14307
mp 8970 1299 14308
intro 14309
mp 710 14299 14310
mp 702 14297 14311
subst 11545 198 5 10697 14312
mp 14295 1299 14313
intro 14314
gen 14315
mp 201 14210 14316
intro 14317
dne 14318
mp 14277 1299 14319
intro 14320
spec 102 6 1299
subst 11474 0 1 11463 14322
mp 14277 1299 14323
intro 14324
mp 197 14321 14325
intro 14326
dne 14327
intro 14328
gen 14329
intro 14330
gen 14331
mp 14281 14291 14332
mp 212 14272 14333
intro 14334
= 198 0
imp 14336 89
= 6 198
imp 14338 89
all 14339
imp 14340 89
imp 14337 14341
imp 203 14342
all 14343
= 0 0
imp 14345 89
= 0 198
imp 14347 89
all 14348
imp 14349 89
imp 14346 14350
ind 203
refl 0
law 14353
mp 14345 1299 14354
intro 14355
dne 14356
intro 14357
mp 14351 14352 14358
= 198 198
spec 14339 1 1299
refl 198
law 14362
mp 14360 14361 14363
intro 14364
intro 14365
intro 14366
gen 14367
mp 14344 14359 14368
mp 204 14335 14369
intro 14370
mp 191 14195 1299
spec 115 1 1299
spec 114 5 14373
subst 2310 5 1 1299 2579
mp 1128 14374 14375
mp 209 14372 14376
mp 6034 6035 14377
intro 14378
intro 14379
gen 14380
gen 14381
mp 195 14371 14382
intro 14383
nz 1
law 14385
+ 5 198
= 14387 1519
+ 1 6
= 14389 1517
= 6 0
imp 14390 14391
+ 1 173
= 14393 13
= 173 5
imp 14394 14395
all 14396
spec 46 198 1299
spec 14397 0 14398
spec 14392 5 14399
+ 17 6
= 14401 1
subst 9921 5 1519 2164 1299
+ 17 1482
= 14404 1
+ 17 221
= 14406 9930
spec 7623 51 7624
spec 14407 1 14408
subst 14405 2972 9918 9928 14409
= 14401 25
refl 14387
law 14412
subst 14411 198 221 1533 14413
subst 14402 2971 9918 14410 14414
subst 14402 9918 7 9955 14415
subst 14402 7 1519 14403 14416
mp 14388 14400 14417
mp 14336 14386 14418
mp 89 1299 14419
intro 14420
gen 14421
mp 184 1299 14422
intro 14423
dne 14424
intro 14425
gen 14426
mp 187 14384 14427
intro 14428
spec 11831 1 1299
+ 352 5
= 14431 198
= 1 140
refl 25
law 14434
subst 14433 25 5 1299 14435
subst 2310 5 25 14436 2579
= 14431 1
+ 51 42
s 25
s 140
= 1 14441
= 14441 1
+ 42 51
+ 5 117
+ 14445 51
= 14446 1
+ 1 2617
spec 2973 17 2975
+ 1 2647
+ 5 2649
= 14451 8
refl 14450
law 14453
subst 14452 2647 2617 2648 14454
+ 14445 1
= 14456 7621
spec 22 17 2986
spec 14457 51 14458
subst 14447 14450 14448 14455 14459
subst 14447 14448 14439 14449 14460
s 42
= 1 14446
+ 42 0
s 14464
+ 14445 0
s 14466
= 14467 198
add0 42
law 14469
refl 14465
law 14471
subst 14468 14464 42 14470 14472
addS 42 0
law 14474
subst 14447 14465 14462 14473 14475
refl 14444
law 14477
subst 14463 14444 14462 14476 14478
= 14441 198
spec 1486 1 1487
refl 14440
law 14482
subst 14480 25 42 14481 14483
subst 14443 14462 14444 14479 14484
subst 14443 14444 14439 14461 14485
subst 14442 14440 14439 14486 14483
+ 2619 5
= 14488 1
+ 51 140
= 14490 221
refl 9930
law 14492
subst 14491 25 42 14481 14493
= 14224 2677
spec 9374 17 9375
spec 14495 1 14496
subst 14489 9930 14439 14494 14497
= 14431 13
refl 174
law 14500
subst 14499 173 2617 2664 14501
subst 14438 9929 14439 14498 14502
subst 14438 14439 14440 14487 14503
subst 14432 25 5 14437 14504
mp 175 14430 14505
intro 14506
mp 11833 1299 14507
intro 14508
gen 14509
mp 112 1299 14510
intro 14511
dne 14512
intro 14513
gen 14514
gen 14515
mp 181 14429 14516
intro 14517
spec 135 1 1299
+ 118 5
= 14520 18
= 2699 118
= 2698 117
imp 14522 14523
= 5467 8
= 5466 5
imp 14525 14526
all 14527
spec 40 118 1299
spec 14528 17 14529
spec 14524 5 14530
+ 2698 17
= 14532 1
+ 1 14445
+ 138 5
= 1 14535
= 14535 1
+ 2612 5
= 14538 1
+ 5 1485
spec 32 117 7639
+ 17 2698
= 14542 25
refl 7621
law 14544
subst 14543 118 1485 2945 14545
+ 2612 1
+ 17 133
= 14547 14548
spec 7286 117 7287
spec 14549 1 14550
subst 14539 7621 14540 14546 14551
subst 14539 14540 14534 14541 14552
= 14535 13
spec 2943 5 2944
refl 164
law 14556
subst 14554 140 14445 14555 14557
subst 14537 14456 14534 14553 14558
subst 14536 164 14534 14559 14557
+ 1485 5
+ 2967 17
= 14562 1
+ 1 140
+ 5 138
= 14565 8
refl 14564
law 14567
subst 14566 140 14445 14555 14568
spec 2985 5 2987
subst 14563 14564 14534 14569 14570
= 14532 42
refl 14520
law 14573
subst 14572 118 1485 2945 14574
subst 14533 14561 14534 14571 14575
subst 14533 14534 164 14560 14576
subst 14533 164 18 1299 14577
mp 14521 14531 14578
mp 119 14519 14579
intro 14580
mp 137 1299 14581
intro 14582
gen 14583
mp 167 1299 14584
intro 14585
dne 14586
intro 14587
gen 14588
gen 14589
gen 14590
mp 172 14518 14591
intro 14592
* 331 117
+ 14594 1
= 14595 151
imp 14596 89
all 14597
imp 14598 89
* 256 132
+ 14600 1
= 14601 14594
imp 14602 89
all 14603
imp 14604 89
+ 1474 3185
+ 14594 14606
= 14607 151
spec 14603 14606 1299
+ 8014 64
+ 14600 14610
= 14611 1508
= 1 7170
refl 831
law 14614
subst 14613 831 132 1299 14615
subst 6690 132 831 14616 6692
* 7170 5
+ 8014 14618
+ 14600 14619
* 7170 1
= 14620 14621
= 1 2698
subst 14623 118 17 1299 2771
subst 3209 17 118 14624 3211
= 14620 1
+ 1474 1266
+ 7210 14627
+ 64 14628
* 831 118
* 7170 2698
= 1 14631
= 14631 1
+ 5 331
* 14634 1485
+ 17 256
* 14636 2967
= 14637 1
+ 64 1474
+ 7210 1266
+ 14639 14640
+ 1581 8014
+ 7229 1549
+ 14642 14643
= 14644 1
+ 1474 14640
+ 64 14646
+ 8014 14643
+ 1581 14648
= 14649 8031
+ 8014 7256
+ 7229 9359
= 14651 14652
spec 10368 7210 10369
spec 14653 1266 14654
refl 14647
law 14656
subst 14650 14646 14628 14655 14657
+ 14642 1
+ 1581 9359
= 14659 14660
spec 8141 1474 8142
spec 14661 14640 14662
subst 14645 14647 14629 14658 14663
* 5 1485
* 331 1485
+ 14665 14666
* 17 2967
* 256 2967
+ 14668 14669
= 14670 1
+ 14639 14666
+ 14642 14669
= 14673 14659
= 14669 1
+ 3193 14594
+ 3438 14600
= 14677 1
+ 7210 14594
+ 7229 14600
= 14680 7256
spec 7845 117 7846
refl 14679
law 14683
subst 14681 14594 1266 14682 14684
+ 1 14600
= 14677 14686
refl 14676
law 14688
subst 14687 3193 7210 7847 14689
subst 14678 14679 14640 14685 14690
spec 3538 1 3539
spec 3623 117 14692
subst 14675 14676 14640 14691 14693
refl 14672
law 14695
subst 14674 14666 14640 14694 14696
+ 1 14669
= 14670 14698
= 14668 1
+ 59 1474
+ 69 8014
= 14702 10205
refl 14701
law 14704
subst 14703 59 64 9419 14705
spec 7396 1 7397
spec 72 117 14707
subst 14700 14701 14639 14706 14708
refl 14667
law 14710
subst 14699 14665 14639 14709 14711
subst 14671 14672 14641 14697 14712
* 14636 1
+ 70 3204
= 14714 14715
* 140 1
+ 676 59
= 14717 14718
all 14719
spec 80 5 1299
spec 14720 331 14721
spec 14716 1485 14722
subst 14638 14667 14641 14713 14723
subst 14638 14641 14629 14664 14724
* 14634 118
* 14636 2698
= 14727 14714
refl 14726
law 14729
subst 14728 118 1485 2945 14730
* 1 2698
= 14631 14732
spec 7489 5 7490
refl 14630
law 14735
subst 14733 831 14634 14734 14736
subst 14633 14726 14635 14731 14737
subst 14633 14635 14629 14725 14738
subst 14632 14630 14629 14739 14736
+ 7210 1474
+ 64 14741
+ 1266 14742
+ 7229 8014
+ 1581 14744
+ 1549 14745
= 14746 1
+ 1266 14741
+ 64 14748
+ 1549 14744
+ 1581 14750
= 14751 8031
= 14750 1
+ 1266 1474
+ 7210 14754
+ 1549 8014
+ 7229 14756
= 14757 7256
+ 1549 1
+ 1 1549
= 14759 14760
spec 15 1266 1299
spec 14761 1474 14762
refl 14755
law 14764
subst 14758 14754 14627 14763 14765
+ 1549 7256
+ 7229 14759
= 14767 14768
+ 1255 8
+ 1255 1
+ 5 14771
= 14770 14772
all 14773
spec 34 1266 1299
spec 14774 7210 14775
spec 14769 1474 14776
subst 14753 14755 14628 14766 14777
refl 14749
law 14779
subst 14752 14748 14628 14778 14780
+ 1549 8031
+ 1581 14759
= 14782 14783
spec 14774 64 14775
spec 14784 14741 14785
subst 14747 14749 14629 14781 14786
* 831 1
+ 1474 14788
+ 1266 14789
+ 1549 14619
= 14791 14759
= 14619 1
+ 64 7210
+ 1474 14794
+ 1581 7229
+ 8014 14796
= 14797 1
+ 1474 7210
+ 64 14799
+ 8014 7229
+ 1581 14801
= 14802 8031
spec 10206 7210 10207
refl 14800
law 14805
subst 14803 14799 14741 14804 14806
+ 8014 8031
= 14808 14660
spec 10368 64 10369
spec 14809 7210 14810
subst 14798 14800 14742 14807 14811
= 14619 9359
= 14618 1
* 14634 1
* 14636 5
= 14816 1
+ 59 3193
+ 69 3438
= 14819 1
+ 64 3193
+ 1581 3438
= 14822 8031
refl 14821
law 14824
subst 14823 3193 7210 7847 14825
= 14819 3505
refl 14818
law 14828
subst 14827 59 64 9419 14829
subst 14820 14821 14794 14826 14830
spec 14716 1 14722
subst 14817 14818 14794 14831 14832
= 14618 64
refl 14788
law 14835
subst 14834 831 14634 14734 14836
subst 14814 14815 14794 14833 14837
refl 14789
law 14839
subst 14813 14788 14794 14838 14840
subst 14793 14795 14742 14812 14841
refl 14790
law 14843
subst 14792 14789 14742 14842 14844
+ 1 14619
= 14620 14846
+ 14594 14789
refl 14848
law 14849
subst 14847 14594 1266 14682 14850
subst 14626 14790 14743 14845 14851
subst 14626 14743 14629 14787 14852
subst 14626 14629 14630 14740 14853
subst 14622 118 17 14625 14854
subst 14612 831 132 14617 14855
mp 14608 14609 14856
intro 14857
mp 14605 1299 14858
intro 14859
gen 14860
mp 121 1299 14861
intro 14862
dne 14863
mp 14599 1299 14864
intro 14865
gen 14866
mp 136 1299 14867
intro 14868
dne 14869
intro 14870
intro 14871
gen 14872
gen 14873
gen 14874
gen 14875
mp 163 14593 14876
intro 14877
+ 1217 1
= 14879 138
imp 14880 89
all 14881
imp 14882 89
+ 1220 1
= 14884 1217
imp 14885 89
all 14886
imp 14887 89
+ 1217 8
= 14889 138
spec 14886 8 1299
+ 1220 18
= 14892 1485
+ 7170 1
= 14892 14894
= 14892 1
+ 5 2671
+ 1 14897
+ 831 118
+ 7170 2698
= 1 14900
= 14900 1
+ 14634 1485
+ 14636 2967
= 14904 1
+ 1 2671
+ 5 14906
spec 32 2671 7639
+ 331 1485
+ 5 14909
+ 256 2967
+ 17 14911
= 14912 25
= 14911 1
+ 1 1217
+ 5 1220
= 14916 8
spec 7489 117 7490
refl 14915
law 14919
subst 14917 1217 2671 14918 14920
+ 432 8
+ 5 3445
= 14922 14923
all 14924
spec 34 331 1299
spec 14925 1 14926
spec 2639 117 14927
subst 14914 14915 14906 14921 14928
refl 14910
law 14930
subst 14913 14909 14906 14929 14931
+ 14636 1
+ 17 2637
= 14933 14934
spec 7286 331 7287
spec 14935 1485 14936
subst 14905 14910 14907 14932 14937
subst 14905 14907 14898 14908 14938
+ 14634 118
+ 14636 2698
= 14941 14933
refl 14940
law 14943
subst 14942 118 1485 2945 14944
+ 1 2698
= 14900 14946
refl 14899
law 14948
subst 14947 831 14634 14734 14949
subst 14902 14940 14903 14945 14950
subst 14902 14903 14898 14939 14951
subst 14901 14899 14898 14952 14949
+ 2671 13
+ 132 256
+ 14955 7337
= 14956 1
+ 1 14634
+ 117 14958
+ 5 14636
+ 132 14960
= 14961 1
+ 117 14634
+ 1 14963
+ 132 14636
+ 5 14965
= 14966 8
+ 132 25
= 14968 14548
spec 2955 5 2956
spec 14969 331 14970
refl 14964
law 14972
subst 14967 14963 14897 14971 14973
spec 2681 14634 7783
subst 14962 14964 14898 14974 14975
+ 331 13
+ 117 14977
+ 256 7337
+ 132 14979
= 14980 133
= 14979 1
+ 1 831
+ 5 7170
= 14984 8
refl 14983
law 14986
subst 14985 831 14634 14734 14987
spec 2639 5 14927
subst 14982 14983 14958 14988 14989
refl 14978
law 14991
subst 14981 14977 14958 14990 14992
+ 14955 1
+ 132 2637
= 14994 14995
= 3238 2952
all 14997
spec 23 117 1299
spec 14998 331 14999
spec 14996 13 15000
subst 14957 14978 14959 14993 15001
subst 14957 14959 14898 14976 15002
+ 2671 8
+ 14955 18
= 15005 14994
refl 15004
law 15007
subst 15006 8 13 7581 15008
+ 1 18
= 14892 15010
refl 14889
law 15012
subst 15011 1217 2671 14918 15013
subst 14896 15004 14954 15009 15014
subst 14896 14954 14898 15003 15015
subst 14896 14898 14899 14953 15016
subst 14895 118 17 14625 15017
subst 14893 831 132 14617 15018
mp 14890 14891 15019
intro 15020
mp 14888 1299 15021
intro 15022
gen 15023
mp 121 1299 15024
intro 15025
dne 15026
mp 14883 1299 15027
intro 15028
gen 15029
mp 136 1299 15030
intro 15031
dne 15032
intro 15033
intro 15034
gen 15035
gen 15036
gen 15037
gen 15038
mp 150 14878 15039
intro 15040
= 2679 17
spec 11745 8 1299
+ 331 18
= 15044 1
= 15044 13
= 1 5466
subst 15047 2698 117 1299 5603
refl 117
law 15049
subst 9159 117 2698 15048 15050
+ 1 2967
+ 5466 5
= 1 15053
= 15053 1
+ 5786 5
= 15056 1
+ 5 2942
spec 32 132 7639
+ 17 831
= 15060 25
spec 2627 1 2628
refl 2680
law 15063
subst 15061 133 2942 15062 15064
+ 5786 1
+ 17 2625
= 15066 15067
spec 7286 132 7287
spec 15068 1 15069
subst 15057 2680 15058 15065 15070
subst 15057 15058 15052 15059 15071
= 15053 13
spec 2627 5 2628
refl 2699
law 15075
subst 15073 2698 2967 15074 15076
subst 15055 2984 15052 15072 15077
subst 15054 2699 15052 15078 15076
+ 132 13
+ 331 7337
= 15081 1
+ 5 5466
= 15083 8
refl 14946
law 15085
subst 15084 2698 2967 15074 15086
spec 2640 1 2641
spec 2954 5 15088
subst 15082 14946 15052 15087 15089
= 15044 2625
refl 2679
law 15092
subst 15091 8 13 7581 15093
subst 15045 15080 15052 15090 15094
subst 15045 15052 2699 15079 15095
subst 15046 2698 117 15051 15096
subst 15045 118 17 14625 15097
mp 15042 15043 15098
intro 15099
mp 11747 1299 15100
intro 15101
gen 15102
mp 121 1299 15103
intro 15104
dne 15105
mp 6836 1299 15106
intro 15107
gen 15108
mp 121 1299 15109
intro 15110
dne 15111
intro 15112
intro 15113
gen 15114
gen 15115
gen 15116
mp 131 15041 15117
intro 15118
= 1519 1
spec 111 0 1299
= 2151 1
subst 15122 5 1 1299 2161
mp 15120 15121 15123
intro 15124
intro 15125
gen 15126
gen 15127
mp 116 15119 15128
intro 15129
= 1511 198
spec 105 51 1299
subst 1126 198 221 1533 14363
subst 1516 221 198 15133 1513
mp 15131 15132 15134
intro 15135
gen 15136
mp 108 15130 15137
intro 15138
spec 100 1 1299
spec 3 1 1299
mp 3 15140 15141
intro 15142
gen 15143
mp 103 15139 15144
intro 15145
= 1517 1
spec 95 0 1299
mp 15147 15148 1523
intro 15149
gen 15150
mp 98 15146 15151
intro 15152
* 1 0
= 15154 0
spec 90 0 1299
mul0 1
law 15157
mp 15155 15156 15158
intro 15159
gen 15160
mp 93 15153 15161
intro 15162
* 69 198
* 5 198
* 17 15165
= 15164 15166
imp 84 15167
all 15168
* 59 0
* 5 15154
= 15170 15171
ind 84
* 69 0
= 15174 1
* 5 0
* 17 0
= 15177 70
= 1 15176
refl 15154
law 15180
subst 15179 15154 0 15158 15181
refl 15176
law 15183
subst 15178 0 15154 15182 15184
= 1 15177
mul0 5
law 15187
subst 15186 15176 0 15188 15184
subst 2046 15176 15171 15185 15189
mul0 59
law 15191
subst 15175 0 15171 15190 15192
mp 15172 15173 15193
* 732 6
= 15195 1
+ 82 69
* 732 5
+ 15198 732
= 15199 1
+ 83 69
+ 10619 732
= 15202 1
+ 59 5
* 17 15204
+ 69 17
* 117 15206
= 15207 676
* 17 6
= 1 15209
mulS 5 1
law 15211
refl 15165
law 15213
subst 15210 15165 15204 15212 15214
refl 15205
law 15216
subst 15208 15204 15165 15215 15217
= 1 15207
+ 69 1
* 117 15220
+ 10619 676
= 15221 15222
spec 8205 59 8206
spec 15223 5 15224
subst 15219 15205 15201 15225 15217
subst 15203 15205 15166 15218 15226
= 15199 9723
refl 15197
law 15229
subst 15228 82 83 1299 15230
subst 15200 15201 15166 15227 15231
mulS 69 1
law 15233
subst 15196 15197 15166 15232 15234
intro 15235
gen 15236
mp 15169 15194 15237
gen 15238
gen 15239
mp 87 15163 15240
intro 15241
* 1163 5
= 15243 1
* 1 18
* 5 1163
= 15246 1
+ 1471 64
+ 1474 1581
= 15249 1
+ 70 64
+ 153 1581
+ 153 1
= 15252 15253
spec 66 1 1299
spec 65 5 15255
refl 15251
law 15257
subst 15254 64 59 15256 15258
= 15249 1596
spec 65 17 15255
refl 15248
law 15262
subst 15260 1471 70 15261 15263
subst 15250 15251 77 15259 15264
* 5 118
+ 1474 59
= 15266 15267
spec 73 17 7433
spec 15268 5 15269
subst 15247 15248 77 15265 15270
* 1163 1
* 1 1163
= 15272 15273
spec 66 18 1299
spec 15274 1 15275
subst 15244 15245 77 15271 15276
gen 15277
gen 15278
gen 15279
mp 81 15242 15280
intro 15281
* 17 14387
* 17 198
+ 69 15284
= 15283 15285
imp 72 15286
all 15287
* 5 1517
+ 59 15176
= 15289 15290
ind 72
* 17 1519
= 15293 1
= 69 1
+ 59 0
+ 69 0
= 15297 15220
refl 15296
law 15299
subst 15298 0 15176 15189 15300
= 1 15297
add0 59
law 15303
subst 15302 15296 59 15304 15300
subst 15295 15296 15290 15301 15305
= 15293 70
refl 15289
law 15308
subst 15307 1517 1 1523 15309
subst 15294 59 15290 15306 15310
mp 15291 15292 15311
* 117 14401
= 15313 1
* 17 9
s 18
* 117 15316
= 15317 1
+ 68 17
* 117 18
+ 15320 117
= 15321 1
+ 71 17
+ 732 153
+ 15324 117
= 15325 1
+ 70 17
+ 69 15327
+ 153 117
+ 732 15329
+ 732 1
= 15330 15331
* 117 6
= 1 15333
mulS 17 1
law 15335
refl 15284
law 15337
subst 15334 15284 15327 15336 15338
refl 15328
law 15340
subst 15332 15327 15284 15339 15341
+ 15324 1
+ 732 15253
= 15343 15344
+ 7986 5
+ 15346 1
+ 7986 8
= 15347 15348
all 15349
spec 23 69 1299
spec 15350 70 15351
spec 15345 17 15352
subst 15326 15328 15285 15342 15353
= 15321 1485
refl 15319
law 15356
subst 15355 68 71 1299 15357
subst 15322 15323 15285 15354 15358
mulS 17 8
law 15360
subst 15318 15319 15285 15359 15361
= 15313 676
addS 5 1
law 15364
refl 15283
law 15366
subst 15363 14387 9 15365 15367
subst 15314 15315 15285 15362 15368
intro 15369
gen 15370
mp 15288 15312 15371
gen 15372
gen 15373
mp 75 15282 15374
intro 15375
= 15165 1580
imp 65 15377
all 15378
= 15154 48
ind 65
= 15176 1
subst 15382 0 48 1436 15158
mp 15380 15381 15383
= 15209 1
= 15206 1
spec 62 1 1299
spec 61 5 15387
subst 1586 1580 1584 15388 1607
= 15206 42
refl 15204
law 15391
subst 15390 59 64 1299 15392
subst 15386 1584 1580 15389 15393
subst 15385 15204 1580 15394 15212
intro 15395
gen 15396
mp 15379 15384 15397
gen 15398
mp 67 15376 15399
intro 15400
* 6 198
+ 15165 198
= 15402 15403
imp 61 15404
all 15405
+ 15154 0
= 13023 15407
ind 61
= 13027 1
+ 15176 0
= 1 15411
add0 15154
law 15413
refl 15407
law 15415
subst 15412 15407 15154 15414 15416
subst 2046 15154 15407 15417 15182
subst 15410 0 15407 15418 13031
mp 15408 15409 15419
* 173 6
= 15421 1
+ 10170 173
= 15423 1
+ 60 6
+ 69 5
+ 15426 173
= 15427 1
+ 60 5
s 15429
+ 15426 17
s 15431
= 15432 1
+ 15204 1
s 15434
+ 15206 5
s 15436
= 15437 1
+ 15204 198
+ 15206 6
= 15440 14389
refl 15439
law 15442
subst 15441 15204 15165 15215 15443
= 1 15440
addS 15204 1
law 15446
subst 15445 15439 15435 15447 15443
subst 15438 15439 15403 15444 15448
= 15432 198
+ 15426 1
+ 15220 5
= 15451 15452
+ 814 1
+ 15331 5
= 15454 15455
all 15456
spec 29 59 1299
spec 15457 1 15458
spec 15453 5 15459
refl 15430
law 15461
subst 15450 15429 15434 15460 15462
subst 15433 15435 15403 15449 15463
addS 60 5
law 15465
subst 15428 15430 15403 15464 15466
= 15423 14393
subst 15468 58 60 1299 13151
subst 15424 15425 15403 15467 15469
mulS 6 1
law 15471
subst 15422 13149 15403 15470 15472
intro 15473
gen 15474
mp 15406 15420 15475
gen 15476
mp 63 15401 15477
intro 15478
* 51 198
= 15480 198
imp 56 15481
all 15482
= 14063 0
ind 56
mp 15484 15485 14143
* 51 6
= 15487 1
+ 55 51
+ 222 51
= 15490 1
+ 55 0
s 15492
+ 222 0
s 15494
= 15495 1
s 55
= 223 198
refl 15497
law 15499
subst 15498 55 1 1299 15500
= 15495 198
add0 55
law 15503
refl 15493
law 15505
subst 15502 15492 55 15504 15506
subst 15496 15497 198 15501 15507
addS 55 0
law 15509
subst 15491 15493 198 15508 15510
mulS 51 1
law 15512
subst 15488 15489 198 15511 15513
intro 15514
gen 15515
mp 15483 15486 15516
mp 57 15479 15517
intro 15518
= 7379 1
+ 15154 1
+ 15176 5
= 15522 1
= 15522 13
refl 15521
law 15525
subst 15524 15154 0 15158 15526
subst 15523 2 1 15141 15527
mulS 1 0
law 15529
subst 15520 15521 1 15528 15530
gen 15531
mp 54 15519 15532
intro 15533
* 0 198
= 15535 0
imp 49 15536
all 15537
* 0 0
= 15539 0
ind 49
mul0 0
law 15542
mp 15540 15541 15543
* 0 6
= 15545 1
+ 48 0
+ 1411 0
= 15548 1
add0 48
law 15550
subst 15549 48 0 1299 15551
mulS 0 1
law 15553
subst 15546 15547 0 15552 15554
intro 15555
gen 15556
mp 15538 15544 15557
mp 50 15534 15558
intro 15559
= 118 25
imp 15561 12129
= 133 8
= 132 5
imp 15563 15564
all 15565
spec 40 17 1299
spec 15566 5 15567
spec 15562 1 15568
= 140 1
= 14445 1
spec 14 5 1512
subst 15571 13 8 15572 1299
subst 15570 42 8 15573 14481
mp 36 15569 15574
intro 15575
gen 15576
gen 15577
gen 15578
mp 47 15560 15579
intro 15580
+ 17 198
= 15582 14387
imp 15583 37
imp 38 15584
all 15585
= 1519 1517
imp 15587 109
ind 38
subst 15122 1517 1 1523 1299
subst 4676 1519 1 15590 2164
intro 15591
mp 15588 15589 15592
= 14440 9
inj 25 8
law 15595
+ 117 6
= 15597 1
subst 15598 14387 9 15365 1299
= 1 15597
addS 17 1
law 15601
refl 15582
law 15603
subst 15600 15582 14440 15602 15604
subst 14443 15582 9 15599 15605
mp 15594 15596 15606
mp 36 1299 15607
intro 15608
intro 15609
gen 15610
mp 15586 15593 15611
gen 15612
gen 15613
mp 41 15581 15614
intro 15615
+ 117 18
= 15617 1
+ 1163 5
= 15619 1
+ 7337 1
+ 3292 1
= 15622 8058
spec 7286 17 7287
spec 15623 1 15624
= 15619 13
spec 1486 5 1487
refl 19
law 15628
subst 15626 18 7337 15627 15629
subst 15620 15621 31 15625 15630
= 1 15619
+ 1163 1
= 15633 8057
spec 2701 5 2702
spec 15634 1 15635
subst 15632 19 20 15636 15629
subst 15618 19 31 15631 15637
gen 15638
gen 15639
gen 15640
mp 35 15616 15641
intro 15642
+ 17 13
+ 140 17
= 1 15645
spec 2701 1 2702
spec 7285 5 15647
refl 26
law 15649
subst 15646 26 15644 15648 15650
= 15617 118
refl 20
law 15653
subst 15652 8 13 7581 15654
subst 15618 15644 26 15651 15655
subst 15620 20 26 15656 15636
gen 15657
gen 15658
gen 15659
mp 30 15643 15660
intro 15661
+ 18 198
+ 17 14387
= 15663 15664
imp 21 15665
all 15666
+ 8 0
+ 5 1517
= 15668 15669
ind 21
+ 18 0
= 15672 1
= 18 25
= 1 1519
refl 1517
law 15676
subst 15675 1517 1 1523 15677
refl 8
law 15679
subst 15674 1 1517 15678 15680
add0 8
law 15682
subst 15673 8 15669 15681 15683
mp 15670 15671 15684
+ 1163 6
= 15686 1
s 19
s 15619
= 15689 1
s 20
s 15617
= 15692 1
+ 17 9
+ 117 15316
= 15695 118
= 1 14401
subst 15697 14387 9 15365 14413
refl 15694
law 15699
subst 15696 9 14387 15698 15700
= 1 15695
addS 17 8
law 15703
subst 15702 15694 15691 15704 15700
subst 15693 15694 15664 15701 15705
= 15689 198
refl 15688
law 15708
subst 15707 19 20 1299 15709
subst 15690 15691 15664 15706 15710
addS 18 1
law 15712
subst 15687 15688 15664 15711 15713
intro 15714
gen 15715
mp 15667 15685 15716
gen 15717
gen 15718
mp 24 15662 15719
intro 15720
= 14387 9913
imp 14 15722
all 15723
= 1517 2
ind 14
= 1 3228
refl 2
law 15728
subst 15727 2 1 15141 15729
subst 15120 1 2 15730 1523
mp 15725 15726 15731
= 15316 1
s 13
= 1 9916
spec 11 1 1299
spec 10 5 15736
subst 15735 9913 15734 15737 9961
= 15316 198
refl 9
law 15740
subst 15739 8 13 1299 15741
subst 15733 15734 9913 15738 15742
subst 14402 9 9913 15743 15365
intro 15744
gen 15745
mp 15724 15732 15746
gen 15747
mp 16 15721 15748
intro 15749
+ 6 198
s 14387
= 15751 15752
imp 10 15753
all 15754
+ 198 0
= 15756 1518
ind 10
+ 6 0
= 15759 1
subst 14338 1 1517 15678 14363
add0 198
law 15762
subst 15760 198 1518 15761 15763
mp 15757 15758 15764
+ 173 6
= 15766 1
s 7
s 9919
= 15769 1
s 9
s 15316
= 15772 198
refl 15771
law 15774
subst 15773 9 14387 15698 15775
= 15769 198
refl 15768
law 15778
subst 15777 7 9 1299 15779
subst 15770 15771 15752 15776 15780
addS 6 1
law 15782
subst 15767 15768 15752 15781 15783
intro 15784
gen 15785
mp 15755 15765 15786
gen 15787
mp 12 15750 15788
intro 15789
+ 0 198
= 15791 198
imp 3 15792
all 15793
= 14160 0
ind 3
mp 15795 15796 14162
+ 0 6
= 15798 1
s 2
s 3228
= 15801 198
refl 15800
law 15803
subst 15802 2 1 1299 15804
addS 0 1
law 15806
subst 15799 15800 198 15805 15807
intro 15808
gen 15809
mp 15794 15797 15810
mp 4 15790 15811"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (n2 * n0)) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6))) → False)) → False) → False)) → False)) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ (n2 * n1)) + n5) = (Nat.succ ((Nat.succ (n2 * n0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (n2 * n0)) * n4))) + (n2 * n1))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) → (∀ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (n2 * n0))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → ((∃ n7 : Nat, (((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6)))))) ∧ (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → False) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ (n2 * n1)) + n5) = (Nat.succ ((Nat.succ (n2 * n0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (n2 * n0)) * n4))) + (n2 * n1))))))))))))) :=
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
