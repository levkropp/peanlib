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
v n8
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
v n5
s 75
* 76 5
s 77
= 74 78
imp 79 9
all 80
imp 81 9
* 3 78
+ 83 32
= 13 84
imp 85 9
all 86
imp 87 9
imp 88 9
imp 82 89
imp 90 9
imp 91 9
imp 72 92
imp 93 9
imp 94 9
imp 22 95
imp 96 9
imp 97 9
all 98
imp 99 9
imp 100 9
all 101
imp 102 9
v n6
* 104 5
+ 13 105
* 104 3
+ 1 107
= 106 108
imp 109 9
all 110
imp 111 9
imp 112 9
all 113
imp 114 9
imp 115 9
imp 103 116
imp 117 9
imp 118 9
all 119
imp 120 9
= 4 32
imp 122 9
all 123
imp 124 9
* 5 3
= 126 39
imp 127 9
all 128
imp 129 9
= 3 1
imp 131 9
= 3 32
imp 132 133
imp 130 134
all 135
imp 136 9
imp 125 137
imp 138 9
* 32 3
= 140 75
imp 141 9
all 142
imp 143 9
= 13 0
= 5 0
imp 145 146
+ 1 3
= 148 32
imp 149 9
all 150
imp 151 9
= 31 39
imp 153 9
all 154
imp 155 9
* 32 13
+ 157 3
= 158 75
imp 159 9
imp 156 160
imp 161 9
imp 162 9
all 163
imp 164 9
imp 152 165
imp 166 9
imp 147 167
imp 168 9
= 24 104
imp 170 9
all 171
imp 172 9
v n10
* 5 174
s 175
+ 176 3
= 177 55
imp 178 9
all 179
imp 180 9
+ 60 175
= 39 182
imp 183 9
all 184
imp 185 9
imp 186 9
imp 181 187
imp 188 9
imp 48 189
imp 173 190
all 191
all 192
s 39
* 194 5
s 195
= 74 196
imp 197 9
all 198
imp 199 9
* 3 196
+ 201 32
= 13 202
imp 203 9
all 204
imp 205 9
imp 206 9
imp 200 207
imp 208 9
imp 209 9
imp 193 210
imp 211 9
imp 212 9
imp 22 213
imp 214 9
imp 215 9
all 216
imp 217 9
imp 218 9
all 219
imp 220 9
* 49 5
+ 13 222
* 49 3
+ 1 224
= 223 225
imp 226 9
all 227
imp 228 9
imp 229 9
all 230
imp 231 9
imp 232 9
imp 221 233
imp 169 234
imp 144 235
imp 139 236
all 237
all 238
all 239
= 148 5
imp 241 9
all 242
imp 243 9
= 31 13
imp 245 9
all 246
imp 247 9
imp 173 69
all 249
all 250
imp 251 210
imp 252 9
imp 253 9
imp 22 254
imp 255 9
imp 256 9
all 257
imp 258 9
imp 259 9
all 260
imp 261 9
imp 262 116
imp 263 9
imp 264 9
all 265
imp 266 9
imp 267 9
imp 248 268
imp 244 269
imp 240 270
imp 121 271
all 272
all 273
all 274
all 275"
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
imp 183 118
all 226
all 227
+ 51 1
= 229 5
imp 230 89
all 231
imp 232 89
s 51
+ 234 1
* 51 5
s 236
= 235 237
imp 238 89
all 239
imp 240 89
* 1 237
+ 242 51
= 17 243
imp 244 89
all 245
imp 246 89
imp 247 89
imp 241 248
imp 249 89
v n6
= 179 251
imp 252 89
all 253
imp 254 89
* 178 122
s 256
= 7 257
imp 258 89
all 259
imp 260 89
* 1 257
+ 262 5
= 137 263
imp 264 89
all 265
imp 266 89
imp 267 89
imp 261 268
imp 269 89
v n7
* 5 271
s 272
+ 273 1
s 178
* 275 122
s 276
= 274 277
imp 278 89
all 279
imp 280 89
* 1 277
+ 282 272
= 137 283
imp 284 89
all 285
imp 286 89
imp 287 89
imp 281 288
imp 289 89
imp 270 290
imp 255 291
all 292
all 293
s 122
+ 295 1
s 137
* 297 5
s 298
= 296 299
imp 300 89
all 301
imp 302 89
* 1 299
+ 304 122
= 17 305
imp 306 89
all 307
imp 308 89
imp 309 89
imp 303 310
imp 311 89
imp 312 89
imp 294 313
imp 314 89
imp 315 89
imp 250 316
imp 317 89
imp 318 89
all 319
imp 320 89
imp 321 89
all 322
imp 323 89
v n5
* 325 5
+ 17 326
* 325 1
+ 51 328
= 327 329
imp 330 89
all 331
imp 332 89
imp 333 89
all 334
imp 335 89
imp 336 89
imp 324 337
imp 338 89
imp 339 89
all 340
imp 341 89
v n8
* 5 343
s 344
+ 345 1
= 346 277
imp 347 89
all 348
imp 349 89
+ 282 344
= 137 351
imp 352 89
all 353
imp 354 89
imp 355 89
imp 350 356
imp 357 89
imp 270 358
imp 255 359
all 360
all 361
imp 362 313
imp 363 89
imp 364 89
imp 250 365
imp 366 89
imp 367 89
all 368
imp 369 89
imp 370 89
all 371
imp 372 89
* 251 5
+ 17 374
* 251 1
+ 51 376
= 375 377
imp 378 89
all 379
imp 380 89
imp 381 89
all 382
imp 383 89
imp 384 89
imp 373 385
imp 386 89
imp 387 89
all 388
imp 389 89
= 7 17
imp 391 89
all 392
imp 393 89
v n9
* 5 395
s 396
+ 397 1
= 398 277
imp 399 89
all 400
imp 401 89
+ 282 396
= 137 403
imp 404 89
all 405
imp 406 89
imp 407 89
imp 402 408
imp 409 89
imp 270 410
imp 255 411
all 412
all 413
imp 414 313
imp 415 89
imp 416 89
imp 250 417
imp 418 89
imp 419 89
all 420
imp 421 89
imp 422 89
all 423
imp 424 89
* 271 5
+ 17 426
* 271 1
+ 51 428
= 427 429
imp 430 89
all 431
imp 432 89
imp 433 89
all 434
imp 435 89
imp 436 89
imp 425 437
imp 438 89
imp 439 89
all 440
imp 441 89
imp 442 89
imp 394 443
imp 233 444
all 445
imp 446 89
imp 390 447
imp 448 89
imp 449 89
imp 214 450
imp 451 89
imp 452 89
imp 233 453
imp 454 89
imp 455 89
all 456
imp 457 89
imp 342 458
imp 233 459
all 460
all 461
all 462
imp 233 207
all 464
= 229 6
imp 466 89
all 467
imp 468 89
all 469
= 7 295
imp 471 89
all 472
imp 473 89
* 295 1
+ 475 5
= 476 17
imp 477 89
all 478
imp 479 89
imp 480 89
imp 474 481
imp 482 89
imp 483 89
all 484
imp 485 89
all 486
all 487
= 7 122
imp 489 89
all 490
imp 491 89
+ 69 1
= 493 122
imp 494 89
imp 492 495
imp 496 89
imp 497 89
all 498
imp 499 89
imp 500 89
all 501
imp 502 89
imp 233 503
all 504
all 505
= 179 0
imp 507 89
all 508
imp 509 89
* 5 325
s 511
+ 512 1
= 513 277
imp 514 89
all 515
imp 516 89
+ 282 511
= 137 518
imp 519 89
all 520
imp 521 89
imp 522 89
imp 517 523
imp 524 89
imp 270 525
imp 510 526
all 527
all 528
imp 250 89
imp 529 530
imp 531 89
imp 532 89
imp 250 533
imp 534 89
imp 535 89
all 536
imp 537 89
imp 538 89
all 539
imp 540 89
all 541
= 229 17
imp 543 89
all 544
imp 545 89
= 229 69
imp 547 89
all 548
imp 549 89
imp 233 550
imp 546 551
all 552
all 553
* 122 1
= 555 17
imp 556 89
all 557
imp 558 89
= 555 69
imp 560 89
all 561
imp 562 89
imp 559 563
all 564
all 565
all 566
= 25 69
imp 568 89
all 569
imp 570 89
imp 233 571
all 572
all 573
= 8 122
imp 575 89
all 576
imp 577 89
= 59 17
imp 579 89
all 580
imp 581 89
imp 578 582
imp 233 583
all 584
imp 131 89
imp 585 586
imp 587 89
imp 588 89
imp 233 589
imp 590 89
imp 591 89
all 592
imp 593 89
all 594
all 595
* 257 1
+ 597 5
= 598 137
imp 599 89
all 600
imp 601 89
imp 602 89
imp 261 603
imp 604 89
imp 605 270
all 606
all 607
all 608
all 609
imp 270 89
all 611
imp 612 89
all 613
all 614
all 615
* 5 5
* 5 617
s 618
= 58 619
imp 620 89
all 621
imp 622 89
imp 233 623
all 624
* 122 17
* 626 59
* 158 70
= 627 628
all 629
all 630
all 631
all 632
= 229 137
imp 634 89
all 635
imp 636 89
= 8 137
imp 638 89
all 639
imp 640 89
= 59 325
imp 642 89
all 643
imp 644 89
imp 641 645
imp 233 646
all 647
= 25 122
imp 649 89
all 650
imp 651 89
* 178 325
s 653
* 654 5
* 295 325
s 656
* 657 1
s 658
= 655 659
imp 660 89
all 661
imp 662 89
imp 663 89
all 664
imp 665 89
imp 394 666
imp 652 667
imp 648 668
imp 637 669
all 670
all 671
all 672
all 673
s 70
* 5 675
+ 676 1
* 17 677
s 678
s 69
* 680 675
= 679 681
all 682
all 683
all 684
= 59 122
imp 686 89
all 687
imp 688 89
imp 214 689
imp 233 690
all 691
* 6 137
s 693
* 694 1
* 295 137
s 696
* 697 17
s 698
= 695 699
imp 700 89
all 701
imp 702 89
imp 492 703
all 704
imp 705 89
all 706
imp 707 89
imp 692 708
imp 546 709
all 710
all 711
s 475
+ 626 5
* 713 714
+ 17 715
* 1 714
+ 717 17
* 718 295
+ 719 5
= 716 720
all 721
all 722
all 723
all 724
= 179 697
imp 726 89
all 727
imp 728 89
* 1 697
+ 730 17
= 325 731
imp 732 89
all 733
imp 734 89
imp 735 89
imp 729 736
imp 737 89
* 697 1
= 739 5
imp 740 89
all 741
imp 742 89
+ 325 5
= 744 731
imp 745 89
all 746
imp 747 89
imp 748 89
imp 729 749
imp 750 89
imp 743 751
imp 738 752
all 753
all 754
all 755
all 756
all 757
= 229 122
imp 759 89
all 760
imp 761 89
= 59 137
imp 763 89
all 764
imp 765 89
imp 578 766
imp 233 767
all 768
= 5 731
imp 770 89
all 771
imp 772 89
imp 773 89
imp 729 774
imp 775 89
= 179 325
imp 777 89
all 778
imp 779 89
* 178 251
s 781
= 7 782
imp 783 89
all 784
imp 785 89
* 1 782
+ 787 5
= 271 788
imp 789 89
all 790
imp 791 89
imp 792 89
imp 786 793
imp 794 89
= 122 788
imp 796 89
all 797
imp 798 89
imp 799 89
imp 786 800
imp 801 89
imp 795 802
imp 780 803
all 804
all 805
imp 806 89
imp 776 807
imp 808 89
imp 809 89
all 810
imp 811 89
imp 578 812
imp 769 813
imp 762 814
all 815
all 816
all 817
all 818
imp 270 641
all 820
all 821
all 822
all 823
imp 210 394
all 825
all 826
+ 297 1
s 325
= 828 829
imp 830 89
all 831
imp 832 89
+ 298 122
= 834 325
* 297 1
+ 836 17
= 837 325
imp 838 214
imp 835 839
imp 833 840
all 841
all 842
all 843
all 844
all 845
all 846
= 179 295
imp 848 89
all 849
imp 850 89
+ 475 17
= 852 137
imp 853 89
all 854
imp 855 89
imp 856 89
imp 851 857
imp 858 89
= 476 137
imp 860 89
all 861
imp 862 89
imp 863 89
imp 474 864
imp 865 89
imp 866 114
imp 859 867
all 868
all 869
all 870
all 871
imp 270 605
all 873
all 874
all 875
all 876
= 7 697
imp 878 89
all 879
imp 880 89
+ 730 5
= 325 882
imp 883 89
all 884
imp 885 89
imp 886 89
imp 881 887
imp 888 89
imp 889 114
imp 738 890
all 891
all 892
all 893
all 894
all 895
= 138 5
imp 897 89
all 898
imp 899 89
* 178 137
s 901
= 7 902
imp 903 89
all 904
imp 905 89
* 1 902
+ 907 5
= 122 908
imp 909 89
all 910
imp 911 89
imp 912 89
imp 906 913
imp 914 89
imp 795 915
imp 780 916
all 917
all 918
imp 919 89
all 920
imp 921 89
imp 900 922
imp 585 923
imp 233 924
all 925
all 926
all 927
all 928
* 178 271
s 930
= 7 931
imp 932 89
all 933
imp 934 89
* 1 931
+ 936 5
= 343 937
imp 938 89
all 939
imp 940 89
imp 941 89
imp 935 942
imp 943 89
imp 944 270
imp 255 945
all 946
all 947
imp 948 89
imp 312 949
imp 950 89
imp 951 89
all 952
imp 953 89
imp 954 89
all 955
imp 956 89
all 957
all 958
all 959
all 960
* 178 343
s 962
= 7 963
imp 964 89
all 965
imp 966 89
* 1 963
+ 968 5
= 395 969
imp 970 89
all 971
imp 972 89
imp 973 89
imp 967 974
imp 975 89
imp 976 795
imp 780 977
all 978
all 979
= 179 122
imp 981 89
all 982
imp 983 89
= 325 908
imp 985 89
all 986
imp 987 89
imp 988 89
imp 906 989
imp 990 89
imp 991 795
imp 984 992
imp 980 993
all 994
all 995
all 996
all 997
all 998
all 999
all 1000
s 251
= 179 1002
imp 1003 89
all 1004
imp 1005 89
imp 1006 291
all 1007
all 1008
* 122 325
s 1010
+ 1011 1
s 297
* 1013 5
s 1014
= 1012 1015
imp 1016 89
all 1017
imp 1018 89
* 1 1015
+ 1020 1010
= 17 1021
imp 1022 89
all 1023
imp 1024 89
imp 1025 89
imp 1019 1026
imp 1027 89
imp 1028 89
imp 1009 1029
imp 1030 89
imp 1031 89
imp 250 1032
imp 1033 89
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
all 1038
imp 1039 89
imp 324 1040
all 1041
all 1042
all 1043
imp 324 89
all 1045
imp 1046 89
all 1047
all 1048
+ 137 326
+ 122 328
= 1050 1051
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
all 1056
imp 1057 89
+ 122 326
+ 17 328
= 1059 1060
imp 1061 89
all 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
= 1050 1060
imp 1068 89
all 1069
imp 1070 89
imp 1071 89
all 1072
imp 1073 89
imp 1067 1074
imp 1058 1075
all 1076
all 1077
all 1078
all 1079
* 137 5
+ 122 1081
* 137 1
+ 17 1083
= 1082 1084
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
+ 17 1081
+ 122 1083
= 1092 1093
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
all 1098
imp 1099 89
imp 1091 1100
all 1101
all 1102
all 1103
+ 156 326
+ 626 328
= 1105 1106
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
all 1111
imp 1112 89
imp 1058 1113
all 1114
all 1115
all 1116
all 1117
* 5 251
s 1119
+ 1120 1
= 1121 277
imp 1122 89
all 1123
imp 1124 89
+ 282 1119
= 137 1126
imp 1127 89
all 1128
imp 1129 89
imp 1130 89
imp 1125 1131
imp 1132 89
imp 270 1133
imp 510 1134
all 1135
all 1136
= 296 237
imp 1138 89
all 1139
imp 1140 89
+ 242 122
= 17 1142
imp 1143 89
all 1144
imp 1145 89
imp 1146 89
imp 1141 1147
imp 1148 89
imp 1149 89
imp 1137 1150
imp 1151 89
imp 1152 89
imp 250 1153
imp 1154 89
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
all 1159
imp 1160 89
= 1 51
imp 1161 1162
all 1163
all 1164
= 296 1015
imp 1166 89
all 1167
imp 1168 89
+ 1020 122
= 17 1170
imp 1171 89
all 1172
imp 1173 89
imp 1174 89
imp 1169 1175
imp 1176 89
imp 1177 89
imp 1009 1178
imp 1179 89
imp 1180 89
imp 250 1181
imp 1182 89
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
all 1187
imp 1188 89
= 179 271
imp 1190 89
all 1191
imp 1192 89
imp 1193 359
all 1194
all 1195
* 829 5
s 1197
= 296 1198
imp 1199 89
all 1200
imp 1201 89
* 1 1198
+ 1203 122
= 17 1204
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
imp 1202 1209
imp 1210 89
imp 1211 89
imp 1196 1212
imp 1213 89
imp 1214 89
imp 250 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
* 1 122
= 5 1224
imp 1225 89
imp 1223 1226
imp 1227 89
imp 1228 89
all 1229
imp 1230 89
imp 1189 1231
all 1232
all 1233
all 1234
= 828 1198
imp 1236 89
all 1237
imp 1238 89
+ 1203 137
= 17 1240
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
imp 1239 1245
imp 1246 89
imp 1247 89
imp 1196 1248
imp 1249 89
imp 1250 89
imp 250 1251
imp 1252 89
imp 1253 89
all 1254
imp 1255 89
imp 1256 89
all 1257
imp 1258 89
imp 1223 114
imp 1259 1260
all 1261
all 1262
all 1263
all 1264
+ 343 251
= 179 1266
imp 1267 89
all 1268
imp 1269 89
imp 1270 411
all 1271
all 1272
* 325 122
s 1274
+ 1275 1
+ 251 137
s 1277
* 1278 5
s 1279
= 1276 1280
imp 1281 89
all 1282
imp 1283 89
* 1 1280
+ 1285 1274
= 17 1286
imp 1287 89
all 1288
imp 1289 89
imp 1290 89
imp 1284 1291
imp 1292 89
imp 1293 89
imp 1273 1294
imp 1295 89
imp 1296 89
imp 250 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 425 1305
all 1306
all 1307
imp 324 1308
all 1309
all 1310
all 1311
imp 1223 385
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
+ 271 251
= 179 1318
imp 1319 89
all 1320
imp 1321 89
imp 1322 359
all 1323
all 1324
+ 325 137
s 1326
* 1327 5
s 1328
= 296 1329
imp 1330 89
all 1331
imp 1332 89
* 1 1329
+ 1334 122
= 17 1335
imp 1336 89
all 1337
imp 1338 89
imp 1339 89
imp 1333 1340
imp 1341 89
imp 1342 89
imp 1325 1343
imp 1344 89
imp 1345 89
imp 250 1346
imp 1347 89
imp 1348 89
all 1349
imp 1350 89
imp 1351 89
all 1352
imp 1353 89
imp 1354 385
imp 1355 89
imp 1356 89
all 1357
imp 1358 89
imp 1359 390
imp 1317 1360
all 1361
all 1362
all 1363
all 1364
+ 17 158
+ 17 555
= 1366 1367
imp 1368 89
all 1369
imp 1370 89
imp 1371 89
all 1372
imp 1373 89
all 1374
all 1375
* 17 137
+ 1377 326
* 17 122
+ 1379 328
= 1378 1380
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
all 1385
imp 1386 89
imp 1058 1387
all 1388
all 1389
all 1390
all 1391
+ 325 374
+ 137 376
= 1393 1394
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
all 1399
imp 1400 89
+ 122 374
+ 17 376
= 1402 1403
imp 1404 89
all 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
+ 1274 374
+ 156 376
= 1411 1412
imp 1413 89
all 1414
imp 1415 89
imp 1416 89
all 1417
imp 1418 89
imp 1410 1419
imp 1401 1420
all 1421
all 1422
all 1423
all 1424
all 1425
imp 390 1359
imp 1317 1427
all 1428
all 1429
all 1430
all 1431
* 271 251
= 179 1433
imp 1434 89
all 1435
imp 1436 89
imp 1437 359
all 1438
all 1439
* 325 137
s 1441
* 1442 5
s 1443
= 296 1444
imp 1445 89
all 1446
imp 1447 89
* 1 1444
+ 1449 122
= 17 1450
imp 1451 89
all 1452
imp 1453 89
imp 1454 89
imp 1448 1455
imp 1456 89
imp 1457 89
imp 1440 1458
imp 1459 89
imp 1460 89
imp 250 1461
imp 1462 89
imp 1463 89
all 1464
imp 1465 89
imp 1466 89
all 1467
imp 1468 89
imp 1469 385
imp 1470 89
imp 1471 89
all 1472
imp 1473 89
all 1474
imp 342 1475
all 1476
all 1477
all 1478
imp 492 443
imp 233 1480
all 1481
= 70 5
imp 1483 89
all 1484
imp 1485 89
imp 390 1486
imp 1482 1487
imp 1317 1488
imp 546 1489
all 1490
all 1491
all 1492
all 1493
= 235 5
imp 1495 89
all 1496
imp 1497 89
imp 1162 89
= 1 5
imp 1499 1500
imp 582 1501
all 1502
imp 1503 89
imp 1498 1504
imp 1505 89
imp 1506 89
imp 1500 89
imp 1508 89
imp 1499 1509
imp 1510 89
imp 1511 89
imp 582 1512
imp 1513 89
imp 1514 89
all 1515
imp 1516 89
imp 1507 1517
imp 1498 1518
all 1519
= 48 5
imp 1521 89
all 1522
imp 1523 89
imp 1524 201
all 1525
= 5 0
imp 1527 89
imp 202 1528
imp 1486 1529
all 1530
all 1531
imp 202 118
imp 1486 1533
all 1534
all 1535
imp 394 89
imp 1498 1537
imp 1538 89
imp 1539 89
imp 582 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
imp 1507 1545
imp 1498 1546
all 1547
= 555 5
imp 1549 89
all 1550
imp 1551 89
imp 1486 1552
imp 559 1553
all 1554
all 1555
all 1556
* 0 0
+ 1558 1
= 1559 0
imp 1560 89
all 1561
imp 1562 89
* 51 51
= 229 1564
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
imp 1563 1569
imp 1570 89
imp 196 89
imp 1572 214
all 1573
all 1574
s 617
+ 1576 1
* 6 6
= 1577 1578
imp 1579 89
all 1580
imp 1581 89
all 1582
+ 617 1
= 1584 617
imp 1585 89
all 1586
imp 1587 89
imp 1582 89
imp 1588 1589
imp 1590 89
all 1591
= 1584 17
imp 1593 89
all 1594
imp 1595 89
= 179 1578
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
imp 1596 1601
imp 1602 89
= 1584 295
imp 1604 89
all 1605
imp 1606 89
s 295
+ 1608 1
= 1609 1578
imp 1610 89
all 1611
imp 1612 89
imp 1613 89
imp 1607 1614
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
imp 1603 1619
all 1620
all 1621
imp 1603 89
all 1623
imp 1624 89
all 1625
= 5 51
imp 1627 89
imp 197 1507
imp 1628 1629
imp 1486 1630
all 1631
all 1632
= 235 17
imp 1634 89
all 1635
imp 1636 89
imp 196 1507
imp 1637 1638
imp 1486 1639
all 1640
all 1641
= 828 122
imp 1643 89
all 1644
imp 1645 89
s 156
+ 1647 1
= 1648 158
imp 1649 89
all 1650
imp 1651 89
imp 118 1652
imp 546 1653
imp 1646 1654
all 1655
all 1656
all 1657
all 1658
= 7 617
imp 1660 89
all 1661
imp 1662 89
imp 1498 1663
all 1664
imp 1603 394
imp 1637 1666
all 1667
all 1668
all 1666
imp 1498 1670
all 1671
* 17 17
+ 1673 1
= 1674 122
imp 1675 89
all 1676
imp 1677 89
= 1584 122
imp 1679 89
all 1680
imp 1681 89
= 296 1578
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
imp 1682 1687
imp 1688 89
imp 1689 118
imp 1678 1690
all 1691
all 1692
all 1693
all 1690
imp 582 89
imp 1695 1696
imp 1498 1697
all 1698
imp 1699 89
imp 1498 1700
imp 1701 89
imp 1506 1702
imp 1702 1506
imp 1704 89
imp 1703 1705
imp 1706 89
all 1707
imp 689 89
imp 214 1709
imp 1498 1710
all 1711
= 1 17
imp 1499 1713
imp 689 1714
all 1715
imp 1716 89
imp 1637 1717
imp 1718 89
imp 1712 1719
imp 1600 1720
imp 1637 1721
all 1722
all 1723
= 235 234
imp 1725 89
all 1726
imp 1727 89
= 59 234
imp 1729 89
all 1730
imp 1731 89
= 1 234
imp 1499 1733
imp 1732 1734
all 1735
imp 1736 89
imp 1728 1737
imp 1738 89
imp 1506 1696
imp 1740 89
imp 1741 89
all 1742
imp 1743 89
imp 1499 1744
all 1745
= 17 0
imp 1747 1527
= 7 137
imp 1749 89
all 1750
imp 1751 89
+ 626 1
= 1753 137
imp 1754 89
imp 1752 1755
imp 1756 89
imp 1757 89
all 1758
imp 1759 89
imp 762 1760
imp 1761 89
imp 1748 1762
imp 1763 89
imp 497 1764
all 1765
all 1766
all 1767
all 1768
imp 1506 233
all 1770
= 235 122
imp 1772 89
all 1773
imp 1774 89
= 1 122
imp 1499 1776
imp 766 1777
all 1778
imp 1779 89
imp 1775 1780
imp 1781 89
= 555 325
imp 1783 89
all 1784
imp 1785 89
= 1753 325
imp 1787 89
imp 1752 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 762 1793
imp 1794 89
imp 1748 1795
imp 1796 89
v n10
* 5 1798
s 1799
+ 1800 1
= 1801 277
imp 1802 89
all 1803
imp 1804 89
+ 282 1799
= 137 1806
imp 1807 89
all 1808
imp 1809 89
imp 1810 89
imp 1805 1811
imp 1812 89
imp 270 1813
imp 255 1814
all 1815
all 1816
imp 1817 313
imp 1818 89
imp 1819 89
imp 250 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
imp 1825 89
all 1826
imp 1827 89
* 343 5
+ 17 1829
* 343 1
+ 51 1831
= 1830 1832
imp 1833 89
all 1834
imp 1835 89
imp 1836 89
all 1837
imp 1838 89
imp 1839 89
imp 1828 1840
imp 1797 1841
imp 1786 1842
imp 1782 1843
all 1844
all 1845
all 1846
imp 390 89
imp 394 1848
imp 233 1849
imp 1847 1850
imp 1317 1851
all 1852
all 1853
all 1854
all 1855
hyp
intro 1857
imp 1841 89
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
imp 394 1863
imp 233 1864
all 1865
imp 1866 89
imp 442 1867
imp 1868 89
imp 1869 89
imp 214 1870
imp 1871 89
imp 1872 89
imp 233 1873
imp 1874 89
imp 1875 89
all 1876
v n11
* 5 1878
s 1879
+ 1880 1
= 1881 277
imp 1882 89
all 1883
imp 1884 89
+ 282 1879
= 137 1886
imp 1887 89
all 1888
imp 1889 89
imp 1890 89
imp 1885 1891
imp 1892 89
imp 270 1893
imp 255 1894
all 1895
all 1896
imp 1897 313
imp 1898 89
imp 1899 89
imp 250 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
all 1906
imp 1907 89
* 395 5
+ 17 1909
* 395 1
+ 51 1911
= 1910 1912
imp 1913 89
all 1914
imp 1915 89
imp 1916 89
all 1917
imp 1918 89
imp 1919 89
imp 1908 1920
imp 1921 89
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
imp 394 1926
imp 233 1927
all 1928
imp 1929 89
imp 1862 1930
imp 1931 89
imp 1932 89
imp 214 1933
imp 1934 89
imp 1935 89
imp 233 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
imp 442 1941
imp 233 1942
imp 324 1840
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 373 1920
imp 1949 89
imp 1950 89
all 1951
imp 1952 89
* 1798 5
+ 17 1954
* 1798 1
+ 51 1956
= 1955 1957
imp 1958 89
all 1959
imp 1960 89
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
imp 425 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
imp 394 1971
imp 233 1972
all 1973
imp 1974 89
imp 1953 1975
imp 1976 89
imp 1977 89
imp 214 1978
imp 1979 89
imp 1980 89
imp 233 1981
imp 1982 89
imp 1983 89
all 1984
imp 1985 89
imp 1948 1986
imp 233 1987
all 1988
spec 462 122 1857
spec 1989 17 1990
spec 1943 1 1991
mp 233 1992 1857
mp 390 1993 1857
= 179 343
imp 1995 89
all 1996
imp 1997 89
imp 1998 411
all 1999
all 2000
* 1002 5
s 2002
= 296 2003
imp 2004 89
all 2005
imp 2006 89
* 1 2003
+ 2008 122
= 17 2009
imp 2010 89
all 2011
imp 2012 89
imp 2013 89
imp 2007 2014
imp 2015 89
imp 2016 89
imp 2001 2017
imp 2018 89
imp 2019 89
imp 250 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
imp 2028 437
imp 2029 89
imp 2030 89
all 2031
imp 2032 89
imp 1193 1814
all 2034
all 2035
imp 2036 1212
imp 2037 89
imp 2038 89
imp 250 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
imp 2047 1840
imp 2048 89
imp 2049 89
all 2050
imp 2051 89
imp 492 1926
imp 233 2053
all 2054
imp 1862 1486
imp 2055 2056
imp 2052 2057
imp 546 2058
imp 1193 1894
all 2060
all 2061
imp 2062 1212
imp 2063 89
imp 2064 89
imp 250 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
imp 2073 1920
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
v n12
* 5 2079
s 2080
+ 2081 1
= 2082 277
imp 2083 89
all 2084
imp 2085 89
+ 282 2080
= 137 2087
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
imp 2086 2092
imp 2093 89
imp 270 2094
imp 255 2095
all 2096
all 2097
imp 2098 313
imp 2099 89
imp 2100 89
imp 250 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
imp 2109 1965
imp 2110 89
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
imp 492 2115
imp 233 2116
all 2117
imp 1925 1486
imp 2118 2119
imp 2078 2120
imp 546 2121
all 2122
imp 1223 1965
imp 2124 89
imp 2125 89
all 2126
imp 2127 89
* 1878 5
+ 17 2129
* 1878 1
+ 51 2131
= 2130 2132
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
imp 425 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
imp 2145 89
imp 492 2146
imp 233 2147
all 2148
imp 373 1965
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
imp 2154 1486
imp 2149 2155
imp 2128 2156
imp 546 2157
all 2158
all 2159
spec 1493 137 1857
spec 2160 122 2161
spec 2123 1 2162
spec 2059 17 2163
mp 233 2164 1857
mp 442 2165 1857
mp 1866 2166 1857
mp 2033 2167 1857
spec 1745 1 1857
= 5 122
= 179 137
imp 2171 89
all 2172
imp 2173 89
= 296 5
imp 2175 89
all 2176
imp 2177 89
= 17 1
imp 2179 89
imp 2178 2180
spec 199 5 1857
spec 2181 122 2182
= 296 137
imp 2184 89
all 2185
imp 2186 89
= 296 297
imp 2188 89
all 2189
imp 2190 89
= 828 5
imp 2192 89
all 2193
imp 2194 89
imp 2195 2178
imp 2191 2196
= 828 17
imp 2198 89
all 2199
imp 2200 89
imp 118 2195
imp 2201 2202
all 2203
spec 135 6 1857
spec 2204 178 2205
spec 2197 122 2206
= 296 6
imp 2208 89
all 2209
imp 2210 89
imp 131 2211
spec 185 5 1857
spec 2212 17 2213
mp 652 2214 1857
mp 851 2207 2215
mp 2187 2216 1857
mp 2174 2183 2217
= 1 69
= 70 17
refl 1
law 2221
subst 1500 1 51 1857 2222
spec 53 5 1857
subst 2220 51 1 2223 2224
refl 59
law 2226
subst 2219 59 5 2225 2227
subst 2179 59 122 1857 2228
mp 2170 2218 2229
intro 2230
mp 1499 2169 2231
* 5 555
= 2233 325
* 395 251
= 179 2235
imp 2236 89
all 2237
imp 2238 89
imp 2239 2095
all 2240
all 2241
* 271 137
s 2243
* 2244 5
s 2245
= 296 2246
imp 2247 89
all 2248
imp 2249 89
* 1 2246
+ 2251 122
= 17 2252
imp 2253 89
all 2254
imp 2255 89
imp 2256 89
imp 2250 2257
imp 2258 89
imp 2259 89
imp 2242 2260
imp 2261 89
imp 2262 89
imp 250 2263
imp 2264 89
imp 2265 89
all 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
imp 2271 1965
imp 2272 89
imp 2273 89
all 2274
* 1798 251
= 179 2276
imp 2277 89
all 2278
imp 2279 89
v n13
* 5 2281
s 2282
+ 2283 1
= 2284 277
imp 2285 89
all 2286
imp 2287 89
+ 282 2282
= 137 2289
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
imp 2288 2294
imp 2295 89
imp 270 2296
imp 2280 2297
all 2298
all 2299
* 343 137
s 2301
* 2302 5
s 2303
= 296 2304
imp 2305 89
all 2306
imp 2307 89
* 1 2304
+ 2309 122
= 17 2310
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
imp 2308 2315
imp 2316 89
imp 2317 89
imp 2300 2318
imp 2319 89
imp 2320 89
imp 250 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
imp 2329 2140
imp 2330 89
imp 2331 89
all 2332
imp 2333 89
= 179 395
imp 2335 89
all 2336
imp 2337 89
imp 2338 2095
all 2339
all 2340
s 271
* 2342 5
s 2343
= 296 2344
imp 2345 89
all 2346
imp 2347 89
* 1 2344
+ 2349 122
= 17 2350
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
imp 2348 2355
imp 2356 89
imp 2357 89
imp 2341 2358
imp 2359 89
imp 2360 89
imp 250 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
imp 2369 1965
imp 2370 89
imp 2371 89
all 2372
imp 2373 89
imp 255 2297
all 2375
all 2376
imp 2377 313
imp 2378 89
imp 2379 89
imp 250 2380
imp 2381 89
imp 2382 89
all 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
imp 2388 2140
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
v n14
* 5 2394
s 2395
+ 2396 1
= 2397 277
imp 2398 89
all 2399
imp 2400 89
+ 282 2395
= 137 2402
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
imp 2401 2407
imp 2408 89
imp 270 2409
imp 1437 2410
all 2411
all 2412
imp 2413 1458
imp 2414 89
imp 2415 89
imp 250 2416
imp 2417 89
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
* 2079 5
+ 17 2425
* 2079 1
+ 51 2427
= 2426 2428
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
imp 2424 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
all 2441
imp 2393 2442
imp 324 2436
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
* 2281 5
+ 17 2449
* 2281 1
+ 51 2451
= 2450 2452
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
imp 2459 89
imp 1469 2460
imp 2461 89
imp 2462 89
all 2463
imp 2464 89
all 2465
imp 2448 2466
all 2467
spec 1478 271 1857
spec 2468 251 2469
spec 2443 122 2470
mp 2374 2471 1857
spec 2334 1 2472
= 1081 0
imp 1747 2474
* 325 17
* 122 2476
+ 2477 1
= 2478 271
imp 2479 89
imp 1752 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 762 2485
imp 2486 89
imp 2475 2487
imp 2488 89
= 555 271
imp 2490 89
all 2491
imp 2492 89
= 235 137
imp 2494 89
all 2495
imp 2496 89
= 1 137
imp 1499 2498
imp 645 2499
all 2500
imp 2501 89
imp 2497 2502
imp 2503 89
= 1083 343
imp 2505 89
all 2506
imp 2507 89
= 122 0
= 2476 0
imp 2509 2510
= 7 325
imp 2512 89
all 2513
imp 2514 89
* 251 122
* 137 2516
+ 2517 1
= 2518 343
imp 2519 89
imp 2515 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 637 2525
imp 2526 89
imp 2511 2527
imp 2528 89
* 1798 271
= 179 2530
imp 2531 89
all 2532
imp 2533 89
imp 2534 2297
all 2535
all 2536
* 343 325
s 2538
* 2539 5
s 2540
= 296 2541
imp 2542 89
all 2543
imp 2544 89
* 1 2541
+ 2546 122
= 17 2547
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
imp 2545 2552
imp 2553 89
imp 2554 89
imp 2537 2555
imp 2556 89
imp 2557 89
imp 250 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
imp 2566 2140
imp 2529 2567
imp 2508 2568
imp 2504 2569
= 235 325
imp 2571 89
all 2572
imp 2573 89
= 59 251
imp 2575 89
all 2576
imp 2577 89
= 1 325
imp 1499 2579
imp 2578 2580
all 2581
imp 2582 89
imp 2574 2583
imp 2584 89
= 328 395
imp 2586 89
all 2587
imp 2588 89
= 137 0
imp 2590 1527
= 229 325
imp 2592 89
all 2593
imp 2594 89
= 7 251
imp 2596 89
all 2597
imp 2598 89
+ 2476 1
= 2600 395
imp 2601 89
imp 2599 2602
imp 2603 89
imp 2604 89
all 2605
imp 2606 89
imp 2595 2607
imp 2608 89
imp 2591 2609
imp 2610 89
imp 255 2410
all 2612
all 2613
imp 2614 313
imp 2615 89
imp 2616 89
imp 250 2617
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
all 2623
imp 2624 89
imp 2625 2436
imp 2611 2626
imp 2589 2627
imp 2585 2628
all 2629
= 555 1798
imp 2631 89
all 2632
imp 2633 89
= 1753 1798
imp 2635 89
imp 1752 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
imp 762 2641
imp 2642 89
imp 1748 2643
imp 2644 89
v n15
* 5 2646
s 2647
+ 2648 1
= 2649 277
imp 2650 89
all 2651
imp 2652 89
+ 282 2647
= 137 2654
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
imp 2653 2659
imp 2660 89
imp 270 2661
imp 255 2662
all 2663
all 2664
imp 2665 313
imp 2666 89
imp 2667 89
imp 250 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
imp 2676 2460
imp 2645 2677
imp 2634 2678
imp 1782 2679
all 2680
all 2681
spec 2682 17 1857
spec 2630 1081 2683
spec 2570 1 2684
mp 1782 2685 1857
* 17 1081
= 2687 251
spec 2491 1081 1857
mp 2688 2689 1857
intro 2690
mp 2493 2686 2691
+ 2687 0
= 2693 251
imp 2694 89
imp 762 2695
imp 2696 89
imp 2482 2529
+ 1081 1
= 2699 343
imp 2700 89
imp 2515 2701
imp 2702 89
imp 2703 2611
all 2704
= 493 395
imp 2706 89
imp 492 2707
imp 2708 89
imp 2709 2645
all 2710
all 2711
spec 1768 251 1857
spec 2712 17 2713
spec 2705 1081 2714
spec 2698 0 2715
spec 1770 17 1857
mp 1782 2717 1857
mp 762 1857 2718
+ 2477 0
= 2720 1
* 5 1377
= 1 2477
= 2477 1
* 5 137
* 17 2725
* 17 325
* 122 2727
= 2728 1
* 5 17
* 2730 137
* 1379 1
* 17 555
= 2732 2733
* 158 1
* 122 59
= 2735 2736
all 2737
spec 86 5 1857
spec 2738 17 2739
spec 2734 137 2740
* 69 137
* 626 325
* 1 325
= 2743 2744
= 555 1224
spec 66 17 1857
spec 2746 5 2747
refl 2742
law 2749
subst 2745 69 2730 2748 2750
= 1 2743
* 626 1
* 122 70
= 2753 2754
* 1081 1
* 137 59
= 2756 2757
all 2758
spec 86 17 1857
spec 2759 5 2760
spec 2755 137 2761
subst 2752 2742 2726 2762 2750
subst 2729 2742 2731 2751 2763
subst 2729 2731 2722 2741 2764
= 2477 555
= 328 2744
spec 66 137 1857
spec 2767 5 2768
refl 2687
law 2770
subst 2766 1081 2725 2769 2771
subst 2724 2726 2722 2765 2772
subst 2723 2687 2722 2773 2771
+ 2722 0
add0 2722
law 2776
+ 1 0
= 2720 2778
refl 2693
law 2780
subst 2779 2687 2722 2773 2781
subst 2721 2775 2722 2777 2782
subst 2721 2722 2687 2774 2783
subst 2721 2687 251 1857 2784
mp 2694 2719 2785
intro 2786
mp 2697 2716 2787
mp 2489 2692 2788
mp 2271 2789 1857
mp 1964 2790 1857
intro 2791
mp 1964 1857 1857
intro 2793
intro 2794
mp 2272 1857 2795
intro 2796
dne 2797
mp 1964 2792 2798
intro 2799
mp 2271 1857 1857
intro 2801
intro 2802
mp 2272 1857 2803
intro 2804
dne 2805
mp 2271 2800 2806
intro 2807
mp 2273 2808 1857
mp 89 1857 2809
intro 2810
gen 2811
mp 2275 2473 2812
intro 2813
dne 2814
intro 2815
= 2687 1
* 137 69
= 2818 1
* 137 122
= 1083 2820
subst 2219 59 17 1857 2227
refl 626
law 2823
subst 2821 17 59 2822 2824
subst 2819 626 325 1857 2825
* 5 122
* 1 2827
= 1 2818
* 122 64
* 137 2730
= 2831 1
* 1 158
* 5 156
= 2834 59
* 1 137
= 1083 2836
spec 66 122 1857
spec 2837 5 2838
refl 2833
law 2840
subst 2835 158 2827 2839 2841
* 1224 5
* 2725 1
* 5 1083
= 2844 2845
spec 86 1 1857
spec 85 122 2847
spec 2846 5 2848
* 555 5
* 1081 17
* 1 17
= 2851 2852
spec 2837 1 2838
refl 2850
law 2855
subst 2853 555 1224 2854 2856
= 1 2851
* 326 1
* 325 59
= 2859 2860
all 2861
spec 86 122 1857
spec 2862 1 2863
spec 2758 5 2864
subst 2858 2850 2830 2865 2856
subst 2832 2850 2843 2857 2866
subst 2832 2843 2833 2849 2867
subst 2832 2833 2828 2842 2868
= 2818 1083
= 70 2852
spec 66 5 1857
spec 2871 1 2872
refl 2736
law 2874
subst 2870 59 64 2873 2875
subst 2819 2830 2828 2869 2876
subst 2829 2736 2828 2877 2875
* 5 1224
= 2726 1
* 64 122
* 2730 1
* 5 70
= 2882 2883
spec 85 5 2847
spec 2884 122 2885
* 59 122
= 2742 2836
refl 2887
law 2889
subst 2888 59 64 2873 2890
= 1 2742
spec 2738 1 2739
spec 84 122 2893
subst 2892 2887 2879 2894 2890
subst 2880 2887 2881 2891 2895
subst 2880 2881 2828 2886 2896
= 2687 70
refl 2233
law 2899
subst 2898 555 1224 2854 2900
subst 2817 2879 2828 2897 2901
subst 2817 2828 2736 2878 2902
subst 2817 2736 325 2826 2903
mp 2234 2816 2904
mp 89 1857 2905
intro 2906
gen 2907
mp 581 1857 2908
intro 2909
dne 2910
intro 2911
mp 582 1857 1857
intro 2913
intro 2914
mp 1740 1857 2915
intro 2916
dne 2917
mp 582 2912 2918
intro 2919
mp 1506 1857 1857
intro 2921
intro 2922
mp 1740 1857 2923
intro 2924
dne 2925
mp 1506 2920 2926
intro 2927
mp 1741 2928 1857
mp 89 1857 2929
intro 2930
gen 2931
mp 1743 2232 2932
intro 2933
dne 2934
mp 89 1857 2935
intro 2936
gen 2937
mp 688 2168 2938
intro 2939
dne 2940
intro 2941
mp 1866 1857 1857
intro 2943
intro 2944
mp 1868 1857 2945
intro 2946
dne 2947
mp 1866 2942 2948
intro 2949
mp 442 1857 1857
intro 2951
intro 2952
mp 1868 1857 2953
intro 2954
dne 2955
mp 442 2950 2956
intro 2957
mp 1869 1857 1857
intro 2959
intro 2960
mp 1871 1857 2961
intro 2962
dne 2963
mp 1869 2958 2964
intro 2965
mp 214 1857 1857
intro 2967
intro 2968
mp 1871 1857 2969
intro 2970
dne 2971
mp 214 2966 2972
intro 2973
mp 1872 1857 1857
intro 2975
intro 2976
mp 1874 1857 2977
intro 2978
dne 2979
mp 1872 2974 2980
intro 2981
mp 233 1857 1857
intro 2983
intro 2984
mp 1874 1857 2985
intro 2986
dne 2987
mp 233 2982 2988
intro 2989
mp 1875 2990 1857
mp 89 1857 2991
intro 2992
gen 2993
mp 1877 1994 2994
intro 2995
dne 2996
intro 2997
intro 2998
intro 2999
intro 3000
intro 3001
gen 3002
gen 3003
gen 3004
gen 3005
mp 1856 1858 3006
intro 3007
= 229 234
imp 3009 89
all 3010
imp 3011 89
imp 1498 233
imp 3012 3013
imp 118 233
imp 546 3015
all 3016
spec 135 51 1857
spec 3017 234 3018
spec 3014 1 3019
spec 112 51 1857
mp 3012 3020 3021
mp 1498 1857 1857
intro 3023
intro 3024
mp 1505 1857 3025
intro 3026
dne 3027
mp 1498 3022 3028
intro 3029
gen 3030
mp 1771 3008 3031
intro 3032
= 0 17
= 0 1
imp 3035 89
imp 233 3036
spec 199 0 1857
spec 3037 17 3038
= 229 178
imp 3040 89
all 3041
imp 3042 89
imp 196 233
imp 3043 3044
spec 3017 203 3018
spec 3045 17 3046
imp 107 469
spec 185 0 1857
spec 3048 1 3049
spec 107 1 1857
mp 107 3050 3051
mp 469 3047 3052
mp 492 1857 1857
intro 3054
intro 3055
mp 496 1857 3056
intro 3057
dne 3058
mp 492 3053 3059
mp 762 3039 3060
refl 17
law 3062
subst 1776 17 0 1857 3063
mp 3034 3061 3064
intro 3065
dne 3066
intro 3067
mp 1748 1857 3068
spec 1758 1 1857
mp 497 3070 1857
intro 3071
intro 3072
mp 1761 3069 3073
intro 3074
intro 3075
gen 3076
gen 3077
gen 3078
gen 3079
mp 1769 3033 3080
intro 3081
imp 394 1745
all 3083
all 3084
= 7 6
imp 3086 89
all 3087
imp 3088 89
= 7 178
imp 3090 89
all 3091
imp 3092 89
imp 3093 1745
spec 3084 203 1857
spec 3094 1 3095
spec 102 203 1857
mp 3089 3096 3097
gen 3098
intro 3099
all 3094
imp 3084 3101
all 3102
= 7 0
imp 3104 89
all 3105
imp 3106 89
imp 3107 1745
all 3108
ind 3084
spec 191 1 1857
imp 107 196
imp 510 3112
= 296 17
imp 3114 89
all 3115
imp 3116 89
imp 118 2178
imp 3117 3118
all 3119
spec 135 203 1857
spec 3120 0 3121
spec 3113 1 3122
mp 3107 3123 1857
mp 107 3124 3051
mp 190 3111 3125
intro 3126
dne 3127
intro 3128
gen 3129
mp 3109 3110 3130
spec 1547 1 1857
= 51 1
imp 3133 89
imp 3134 1498
imp 233 3135
spec 220 51 1857
spec 3136 1 3137
imp 3036 233
imp 107 3139
spec 220 0 1857
spec 3140 1 3141
mp 107 3142 3051
refl 0
law 3144
subst 201 0 1 1857 3145
mp 201 1857 3146
intro 3147
mp 3036 3143 3148
mp 233 3138 3149
refl 51
law 3151
subst 1162 51 1 1857 3152
mp 1162 1857 3153
intro 3154
mp 3134 3150 3155
mp 1498 3132 3156
mp 1507 3157 1857
imp 1506 1709
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
imp 492 1745
spec 3164 1 1857
mp 394 3165 1857
imp 1498 3134
spec 199 51 1857
spec 3167 1 3168
mp 1498 3169 1857
mp 3133 3170 2223
intro 3171
mp 1499 3166 3172
imp 766 89
imp 1506 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
spec 3177 1 1857
= 70 122
imp 3181 89
all 3182
imp 3183 89
imp 1552 1486
imp 3184 3185
spec 1556 1 1857
spec 1555 5 3187
spec 3186 17 3188
mp 582 3189 1857
mp 3184 3190 1857
mp 689 2921 3191
intro 3192
mp 3160 3180 3193
intro 3194
intro 3195
mp 582 3196 2918
intro 3197
mp 1506 3198 2926
intro 3199
mp 1741 3200 1857
mp 3179 1857 3201
intro 3202
gen 3203
mp 1743 3173 3204
intro 3205
dne 3206
intro 3207
mp 394 1857 1857
intro 3209
intro 3210
mp 1538 1857 3211
intro 3212
dne 3213
mp 394 3208 3214
intro 3215
mp 1538 1857 3025
intro 3217
dne 3218
mp 1498 3216 3219
intro 3220
mp 1539 1857 1857
intro 3222
intro 3223
mp 1541 1857 3224
intro 3225
dne 3226
mp 1539 3221 3227
intro 3228
mp 1541 1857 2915
intro 3230
dne 3231
mp 582 3229 3232
intro 3233
mp 1542 3234 1857
mp 3163 1857 3235
intro 3236
gen 3237
mp 1544 3158 3238
intro 3239
dne 3240
mp 1744 1857 3241
intro 3242
imp 92 89
imp 1506 3244
imp 3245 89
spec 1742 1 1857
spec 92 1 1857
mp 92 2921 3248
intro 3249
mp 3246 3247 3250
intro 3251
mp 1744 1857 3252
intro 3253
mp 1507 3243 3254
intro 3255
dne 3256
mp 1744 1857 3257
intro 3258
* 234 1
= 3260 5
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
imp 1739 3265
imp 3266 89
spec 1742 234 1857
mp 1739 1857 1857
subst 1500 1 0 1857 2222
spec 97 234 1857
subst 3264 0 1 3270 3271
mp 3264 3269 3272
intro 3273
mp 3267 3268 3274
intro 3275
mp 1744 1857 3276
intro 3277
mp 202 3259 3278
intro 3279
dne 3280
intro 3281
intro 3282
imp 1752 1745
spec 3284 1 1857
imp 131 196
imp 984 3286
spec 3120 5 3121
spec 3287 17 3288
mp 394 3289 1857
imp 2211 131
spec 227 5 1857
spec 3291 17 3292
mp 851 3293 1857
mp 652 3290 3294
mp 492 3285 3295
intro 3296
gen 3297
mp 3084 3283 3298
intro 3299
gen 3300
intro 3301
gen 3302
mp 3103 3131 3303
mp 3085 3100 3304
mp 1746 3082 3305
intro 3306
= 8 51
imp 3308 89
all 3309
imp 3310 89
imp 1732 89
imp 3311 3312
imp 1498 3313
all 3314
s 234
+ 3316 1
* 234 234
= 3317 3318
imp 3319 89
all 3320
imp 3321 89
= 3317 1578
imp 3323 89
all 3324
imp 3325 89
imp 214 3312
imp 1498 3327
all 3328
imp 3329 1739
imp 3326 3330
imp 1728 3331
spec 1723 234 1857
spec 3332 51 3333
+ 234 0
= 3335 234
spec 1726 0 1857
= 3335 1
+ 51 51
= 1 3339
= 3339 1
+ 51 0
s 3342
= 3343 203
add0 51
law 3345
refl 3343
law 3347
subst 3344 3342 51 3346 3348
addS 51 0
law 3350
subst 3341 3343 234 3349 3351
refl 3339
law 3353
subst 3340 3339 234 3352 3354
refl 234
law 3356
subst 1733 234 3339 3355 3357
+ 3339 0
add0 3339
law 3360
= 3335 2778
refl 3335
law 3363
subst 3362 234 3339 3355 3364
subst 3338 3359 3339 3361 3365
subst 3338 3339 234 3358 3366
mp 3336 3337 3367
intro 3368
mp 1728 3334 3369
+ 3316 51
= 3371 3318
spec 3320 51 1857
= 3371 1
+ 51 3339
+ 51 3375
= 1 3318
= 3318 1
* 3339 3339
= 3379 1
+ 3339 3339
+ 3339 1
+ 51 229
= 3382 3383
+ 51 5
+ 3385 1
+ 51 8
= 3386 3387
all 3388
spec 23 51 1857
spec 3389 51 3390
spec 3384 3339 3391
* 51 3339
+ 3393 3393
= 3394 1
+ 3339 3393
= 3396 3382
= 3393 1
+ 1564 1564
= 3399 1
+ 51 1564
= 3401 229
spec 56 51 1857
refl 3401
law 3404
subst 3402 1564 51 3403 3405
+ 1 1564
= 3399 3407
refl 3399
law 3409
subst 3408 1564 51 3403 3410
subst 3400 3401 3339 3406 3411
* 51 229
+ 1564 55
= 3413 3414
* 51 8
+ 236 55
= 3416 3417
all 3418
spec 74 51 1857
spec 3419 51 3420
spec 3415 51 3421
subst 3398 3399 3339 3412 3422
refl 3396
law 3424
subst 3397 3393 3339 3423 3425
+ 1 3393
= 3394 3427
refl 3394
law 3429
subst 3428 3393 3339 3423 3430
subst 3395 3396 3381 3426 3431
* 3339 1
+ 55 55
= 3433 3434
* 3385 1
+ 55 59
= 3436 3437
all 3438
spec 80 51 1857
spec 3439 51 3440
spec 3435 3339 3441
subst 3380 3394 3381 3432 3442
subst 3380 3381 3376 3392 3443
* 3339 234
= 3445 3433
refl 3445
law 3447
subst 3446 234 3339 3355 3448
* 1 234
= 3318 3450
refl 3318
law 3452
subst 3451 234 3339 3355 3453
subst 3378 3445 3379 3449 3454
subst 3378 3379 3376 3444 3455
subst 3377 3318 3376 3456 3453
+ 3375 51
= 3458 1
+ 3339 51
+ 51 3460
= 3461 229
spec 3384 51 3391
refl 3461
law 3464
subst 3462 3460 3375 3463 3465
+ 3375 1
+ 51 3382
= 3467 3468
spec 3389 3339 3390
spec 3469 51 3470
subst 3459 3461 3376 3466 3471
+ 1 51
= 3371 3473
= 3316 1
s 3339
= 1 3460
= 3460 1
s 3359
= 3479 203
refl 3479
law 3481
subst 3480 3359 3339 3361 3482
addS 3339 0
law 3484
subst 3478 3479 3476 3483 3485
refl 3460
law 3487
subst 3477 3460 3476 3486 3488
= 3316 203
refl 3316
law 3491
subst 3490 234 3339 3355 3492
subst 3475 3476 3460 3489 3493
subst 3475 3460 3375 3463 3494
refl 3371
law 3496
subst 3474 3316 3375 3495 3497
subst 3374 3458 3376 3472 3498
subst 3374 3376 3318 3457 3499
mp 3372 3373 3500
intro 3501
mp 3322 3370 3502
= 235 51
imp 3504 89
all 3505
imp 3506 89
spec 191 51 1857
imp 118 1498
imp 1637 3509
all 3510
spec 135 234 1857
spec 3511 1 3512
spec 3510 51 3513
mp 1498 3514 1857
mp 3311 3515 1857
mp 3507 3508 3516
intro 3517
intro 3518
intro 3519
gen 3520
mp 3315 3503 3521
mp 1739 3307 3522
intro 3523
= 1584 137
imp 3525 89
all 3526
imp 3527 89
= 828 1578
imp 3529 89
all 3530
imp 3531 89
imp 3532 89
imp 3528 3533
imp 3534 89
imp 3535 118
all 3536
imp 3537 1709
imp 1498 3538
all 3539
imp 3540 89
imp 1637 3541
imp 3542 89
imp 1719 3543
imp 3543 1719
imp 3545 89
imp 3544 3546
spec 1707 5 1857
mp 3545 1857 1857
intro 3549
intro 3550
mp 3547 3548 3551
intro 3552
dne 3553
mp 1637 1857 1857
imp 578 3174
imp 1498 3556
spec 3557 1 1857
mp 1498 3558 1857
imp 2178 89
imp 3560 578
spec 1574 5 1857
spec 3561 1 3562
imp 3535 89
all 3564
spec 1625 17 1857
= 828 137
imp 3567 89
all 3568
imp 3569 89
spec 191 122 1857
* 295 295
+ 3572 1
= 3573 137
imp 3574 89
all 3575
imp 3576 89
= 828 3572
imp 3578 89
all 3579
imp 3580 89
+ 829 1
* 297 297
= 3582 3583
imp 3584 89
all 3585
imp 3586 89
+ 3583 1
= 3588 5
imp 3589 89
all 3590
imp 3591 89
= 3582 5
imp 3593 89
all 3594
imp 3595 89
imp 3592 3596
imp 3587 3597
+ 1002 1
= 3599 17
imp 3600 89
all 3601
imp 3602 89
= 3599 5
imp 3604 89
all 3605
imp 3606 89
imp 118 3607
imp 3603 3608
all 3609
* 178 178
spec 135 295 1857
spec 3610 3611 3612
spec 3598 122 3613
mp 3581 3614 1857
= 3573 617
imp 3616 89
all 3617
imp 3618 89
= 3588 1673
imp 3620 89
all 3621
imp 3622 89
= 1674 5
imp 3624 89
all 3625
imp 3626 89
imp 3627 3592
imp 3623 3628
* 829 829
+ 3630 1
= 3631 17
imp 3632 89
all 3633
imp 3634 89
= 3631 5
imp 3636 89
all 3637
imp 3638 89
imp 118 3639
imp 3635 3640
all 3641
* 1 1
spec 135 3611 1857
spec 3642 3643 3644
spec 3629 122 3645
= 3588 69
imp 3647 89
all 3648
imp 3649 89
imp 2195 3650
imp 2201 3651
= 3582 122
imp 3653 89
all 3654
imp 3655 89
* 829 17
+ 3657 1
= 3658 158
imp 3659 89
all 3660
imp 3661 89
imp 118 3662
imp 3656 3663
all 3664
= 3599 122
imp 3666 89
all 3667
imp 3668 89
* 1002 17
+ 3670 1
= 3671 158
imp 3672 89
all 3673
imp 3674 89
imp 118 3675
imp 3669 3676
all 3677
all 3678
spec 167 178 1857
spec 3679 1 3680
spec 3665 178 3681
spec 3652 1 3682
imp 131 2195
imp 1646 3684
= 3582 17
imp 3686 89
all 3687
imp 3688 89
imp 118 3596
imp 3689 3690
all 3691
spec 135 178 1857
spec 3692 5 3693
spec 3685 1 3694
mp 3117 3695 1857
= 1584 325
imp 3697 89
all 3698
imp 3699 89
= 3582 1578
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
imp 3700 3705
imp 3706 89
imp 3707 131
spec 3708 1 1857
mp 3535 3709 1857
mp 118 3696 3710
mp 2178 3683 3711
mp 2178 3712 3711
mp 3619 3646 3713
mp 3528 1857 1857
intro 3715
intro 3716
mp 3534 1857 3717
intro 3718
dne 3719
mp 3528 3714 3720
mp 3577 3615 3721
mp 3570 3571 3722
mp 89 1857 3723
intro 3724
gen 3725
mp 3565 3566 3726
intro 3727
dne 3728
intro 3729
mp 1572 3563 3730
mp 214 3559 3731
mp 689 3732 1857
intro 3733
intro 3734
intro 3735
gen 3736
mp 3540 3555 3737
intro 3738
mp 3543 3554 3739
intro 3740
intro 3741
intro 3742
gen 3743
gen 3744
mp 1724 3524 3745
intro 3746
mp 1498 1857 3028
imp 1689 89
all 3749
spec 1625 5 1857
imp 2178 1507
imp 1775 3752
imp 1552 3753
spec 1641 5 1857
spec 3754 17 3755
mp 3184 3756 1857
mp 1637 3757 1857
= 296 178
imp 3759 89
all 3760
imp 3761 89
imp 196 2178
imp 3762 3763
spec 2204 203 2205
spec 3764 17 3765
spec 2212 1 2213
imp 3535 131
spec 3768 1 1857
mp 1689 3769 1857
mp 118 3767 3770
mp 183 3766 3771
imp 3535 1752
spec 1671 17 1857
mp 1775 1857 1857
intro 3775
intro 3776
mp 1781 1857 3777
intro 3778
dne 3779
mp 1775 3774 3780
spec 3773 1 3781
mp 1689 3782 1857
mp 492 3772 3783
mp 984 3758 3784
mp 1782 3785 1857
mp 89 1857 3786
intro 3787
gen 3788
mp 3750 3751 3789
intro 3790
dne 3791
intro 3792
intro 3793
intro 3794
gen 3795
mp 1699 3748 3796
intro 3797
intro 3798
mp 1703 1857 3799
mp 1498 3132 1857
mp 1507 3801 1857
imp 3707 118
all 3803
imp 3804 3174
imp 1498 3805
spec 3806 1 1857
imp 1747 89
spec 1531 1 1857
spec 1530 17 3809
= 64 17
spec 687 5 1857
= 2730 1
subst 2219 59 64 2873 2227
subst 3813 59 17 1857 3814
mp 3811 3812 3815
intro 3816
mp 689 3810 3817
spec 3014 17 3019
mp 3012 3819 3021
mp 1775 3820 1857
mp 762 3039 3821
mp 3034 3822 3064
intro 3823
mp 3808 3818 3824
mp 201 3825 3146
intro 3826
mp 3036 3143 3827
mp 233 3138 3828
= 5 17
spec 2181 17 2182
mp 984 3831 1857
subst 2179 59 17 1857 2228
mp 3830 3832 3833
intro 3834
mp 1162 3835 3153
intro 3836
mp 3134 3829 3837
mp 1498 3807 3838
= 1674 137
imp 3840 89
all 3841
imp 3842 89
* 122 122
+ 3844 1
= 3845 325
imp 3846 89
all 3847
imp 3848 89
imp 3849 3708
= 1674 251
imp 3851 89
all 3852
imp 3853 89
= 1584 251
imp 3855 89
all 3856
imp 3857 89
= 3599 1578
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
imp 3858 3863
imp 3864 89
imp 3865 118
imp 3854 3866
all 3867
spec 1693 122 1857
spec 3868 5 3869
spec 3850 1 3870
all 1755
imp 3872 89
= 1674 626
imp 3874 89
all 3875
imp 3876 89
= 3845 2820
imp 3878 89
all 3879
imp 3880 89
+ 2820 1
= 3882 5
imp 3883 89
all 3884
imp 3885 89
= 3845 5
imp 3887 89
all 3888
imp 3889 89
imp 3886 3890
imp 3881 3891
* 137 137
+ 3893 1
= 3894 17
imp 3895 89
all 3896
imp 3897 89
= 3894 5
imp 3899 89
all 3900
imp 3901 89
imp 118 3902
imp 3898 3903
all 3904
spec 135 617 1857
spec 3905 69 3906
spec 3892 122 3907
= 25 17
imp 3909 89
all 3910
imp 3911 89
= 123 137
imp 3913 89
all 3914
imp 3915 89
= 3845 1081
imp 3917 89
all 3918
imp 3919 89
imp 131 3920
imp 3916 3921
= 138 325
imp 3923 89
all 3924
imp 3925 89
= 157 326
imp 3927 89
all 3928
imp 3929 89
imp 118 3930
imp 3926 3931
all 3932
+ 325 1
= 3934 122
imp 3935 89
all 3936
imp 3937 89
= 2600 158
imp 3939 89
all 3940
imp 3941 89
imp 118 3942
imp 3938 3943
all 3944
all 3945
spec 167 5 1857
spec 3946 17 3947
spec 3933 5 3948
spec 3922 5 3949
imp 127 89
imp 900 89
imp 3952 641
spec 216 17 1857
spec 3953 5 3954
mp 3951 3955 1857
mp 652 3950 3956
spec 102 5 1857
mp 3912 3957 3958
mp 3877 3908 3959
= 69 122
= 626 1
imp 3962 3886
spec 120 69 1857
spec 3963 122 3964
mp 3961 3965 1857
mp 3873 3960 3966
mp 3843 3871 3967
mp 3535 3968 1857
intro 3969
gen 3970
mp 3537 3839 3971
mp 689 3972 3817
mp 89 1857 3973
intro 3974
all 3768
spec 3806 5 1857
mp 1637 3977 1857
= 3845 137
imp 3979 89
all 3980
imp 3981 89
= 3894 325
imp 3983 89
all 3984
imp 3985 89
imp 3707 900
imp 3986 3987
spec 3868 17 3869
spec 3988 1 3989
= 3845 626
imp 3991 89
all 3992
imp 3993 89
= 3894 2820
imp 3995 89
all 3996
imp 3997 89
imp 3886 3902
imp 3998 3999
* 325 325
+ 4001 1
= 4002 17
imp 4003 89
all 4004
imp 4005 89
= 4002 5
imp 4007 89
all 4008
imp 4009 89
imp 118 4010
imp 4006 4011
all 4012
spec 135 1673 1857
spec 4013 69 4014
spec 4000 122 4015
= 123 122
imp 4017 89
all 4018
imp 4019 89
= 138 137
imp 4021 89
all 4022
imp 4023 89
= 3894 1081
imp 4025 89
all 4026
imp 4027 89
imp 900 4028
imp 4024 4029
= 3934 325
imp 4031 89
all 4032
imp 4033 89
= 2600 326
imp 4035 89
all 4036
imp 4037 89
imp 118 4038
imp 4034 4039
all 4040
+ 251 1
= 4042 122
imp 4043 89
all 4044
imp 4045 89
* 251 17
+ 4047 1
= 4048 158
imp 4049 89
all 4050
imp 4051 89
imp 118 4052
imp 4046 4053
all 4054
all 4055
spec 167 17 1857
spec 4056 17 4057
spec 4041 17 4058
spec 4030 5 4059
spec 102 17 1857
mp 4020 4060 4061
mp 127 4062 1857
mp 3994 4016 4063
mp 3873 4064 3966
mp 3982 3990 4065
mp 3535 4066 1857
intro 4067
gen 4068
mp 3976 3978 4069
mp 3184 4070 1857
mp 89 1857 4071
intro 4072
mp 210 3975 4073
intro 4074
dne 4075
mp 89 1857 4076
intro 4077
gen 4078
mp 581 1857 4079
intro 4080
dne 4081
intro 4082
mp 394 4083 3214
intro 4084
mp 1498 4085 3219
intro 4086
mp 1539 4087 3227
intro 4088
mp 582 4089 3232
intro 4090
mp 1542 4091 1857
mp 89 1857 4092
intro 4093
gen 4094
mp 1544 3802 4095
intro 4096
dne 4097
intro 4098
dne 4099
intro 4100
mp 1699 1857 1857
intro 4102
intro 4103
mp 1701 1857 4104
intro 4105
dne 4106
mp 1699 4101 4107
intro 4108
mp 1701 1857 3025
intro 4110
dne 4111
mp 1498 4109 4112
intro 4113
mp 1702 4114 1857
intro 4115
mp 1704 3800 4116
intro 4117
gen 4118
mp 1708 3747 4119
intro 4120
spec 1574 1 1857
spec 1573 5 4122
= 296 122
imp 4124 89
all 4125
imp 4126 89
spec 191 17 1857
+ 1578 1
= 4129 122
imp 4130 89
all 4131
imp 4132 89
= 828 3611
imp 4134 89
all 4135
imp 4136 89
+ 3611 1
= 4138 5
imp 4139 89
all 4140
imp 4141 89
imp 4142 2195
imp 4137 4143
* 203 203
spec 3692 4145 3693
spec 4144 17 4146
mp 1686 1857 1857
intro 4148
intro 4149
mp 1688 1857 4150
intro 4151
dne 4152
mp 1686 4147 4153
= 4129 1673
imp 4155 89
all 4156
imp 4157 89
= 4138 3844
imp 4159 89
all 4160
imp 4161 89
imp 3890 4142
imp 4162 4163
= 3573 17
imp 4165 89
all 4166
imp 4167 89
= 3573 5
imp 4169 89
all 4170
imp 4171 89
imp 118 4172
imp 4168 4173
all 4174
spec 135 4145 1857
spec 4175 617 4176
spec 4164 17 4177
= 4138 158
imp 4179 89
all 4180
imp 4181 89
imp 196 4182
imp 984 4183
* 295 17
+ 4185 1
= 4186 1081
imp 4187 89
all 4188
imp 4189 89
imp 118 4190
imp 2187 4191
all 4192
* 297 17
+ 4194 1
= 4195 158
imp 4196 89
all 4197
imp 4198 89
imp 118 4199
imp 1646 4200
all 4201
all 4202
spec 167 203 1857
spec 4203 5 4204
spec 4193 203 4205
spec 4184 5 4206
mp 394 4207 1857
mp 394 4208 1857
mp 4158 4178 4209
mp 1678 4210 1857
mp 4133 4154 4211
mp 4127 4128 4212
intro 4213
mp 1537 4123 4214
intro 4215
intro 4216
gen 4217
gen 4218
gen 4219
mp 1694 4121 4220
intro 4221
imp 1689 492
imp 1775 4223
spec 1668 5 1857
spec 4224 1 4225
mp 1637 4226 1857
mp 1603 4227 1857
intro 4228
gen 4229
intro 4230
gen 4231
mp 1672 4222 4232
intro 4233
imp 586 492
spec 826 5 1857
spec 4235 1 4236
= 179 17
imp 4238 89
all 4239
imp 4240 89
spec 191 5 1857
= 1674 17
imp 4243 89
all 4244
imp 4245 89
= 179 1673
imp 4247 89
all 4248
imp 4249 89
= 296 3844
imp 4251 89
all 4252
imp 4253 89
imp 3890 2178
imp 4254 4255
spec 2204 617 2205
spec 4256 5 4257
spec 1664 5 1857
mp 1637 4259 1857
mp 4250 4258 4260
= 1674 617
imp 4262 89
all 4263
imp 4264 89
= 3845 1673
imp 4266 89
all 4267
imp 4268 89
imp 3627 3890
imp 4269 4270
spec 3905 3643 3906
spec 4271 5 4272
= 3845 69
imp 4274 89
all 4275
imp 4276 89
imp 131 4277
imp 127 4278
spec 3946 1 3947
spec 165 5 4280
spec 4279 1 4281
mp 118 4282 1857
mp 118 4283 1857
mp 4265 4273 4284
mp 1596 1857 1857
intro 4286
intro 4287
mp 1602 1857 4288
intro 4289
dne 4290
mp 1596 4285 4291
mp 4246 4261 4292
mp 4241 4242 4293
intro 4294
mp 210 4237 4295
intro 4296
intro 4297
gen 4298
gen 4299
mp 1669 4234 4300
intro 4301
+ 237 1
= 4303 617
imp 4304 89
all 4305
imp 4306 89
= 7 237
imp 4308 89
all 4309
imp 4310 89
* 51 17
s 4312
= 179 4313
imp 4314 89
all 4315
imp 4316 89
+ 4313 1
= 4318 5
imp 4319 89
all 4320
imp 4321 89
imp 4322 196
imp 4317 4323
s 55
spec 3120 4325 3121
spec 4324 3643 4326
= 203 4325
= 6 1
imp 4329 196
spec 120 203 1857
spec 4330 4325 4331
= 1 237
= 237 1
spec 15 1 1857
spec 14 51 4335
+ 5 51
= 1 4337
= 4337 1
s 2778
+ 5 0
s 4341
= 4342 203
add0 1
law 4344
refl 4340
law 4346
subst 4343 2778 1 4345 4347
addS 1 0
law 4349
subst 4339 4340 203 4348 4350
refl 3473
law 4352
subst 4338 3473 203 4351 4353
= 237 203
spec 56 1 1857
refl 4325
law 4357
subst 4355 55 1 4356 4358
subst 4334 203 3473 4354 4359
subst 4334 3473 229 4336 4360
subst 4333 4325 229 4361 4358
subst 4329 3473 229 4336 4354
subst 4329 229 4325 4362 4363
mp 4328 4332 4364
mp 4311 4327 4365
= 4318 1673
imp 4367 89
all 4368
imp 4369 89
imp 3627 4322
imp 4370 4371
* 51 122
s 4373
+ 4374 1
= 4375 17
imp 4376 89
all 4377
imp 4378 89
= 4375 5
imp 4380 89
all 4381
imp 4382 89
imp 118 4383
imp 4379 4384
all 4385
spec 135 4325 1857
spec 4386 3643 4387
spec 4372 3643 4388
= 4318 69
imp 4390 89
all 4391
imp 4392 89
imp 118 4393
imp 546 4394
imp 1637 4395
= 4318 158
imp 4397 89
all 4398
imp 4399 89
imp 118 4400
imp 546 4401
imp 1775 4402
all 4403
all 4404
spec 1658 51 1857
spec 4405 1 4406
spec 4404 1 4407
spec 4396 1 4408
mp 1498 4409 1857
mp 1498 3022 1857
mp 233 4410 4411
spec 102 1 1857
mp 102 4412 4413
mp 4307 4389 4414
= 3643 3643
= 617 1
imp 4417 3627
spec 120 3643 1857
spec 4418 3643 4419
refl 3643
law 4421
mp 4416 4420 4422
mp 1588 4415 4423
mp 4307 4366 4424
intro 4425
gen 4426
mp 1665 4302 4427
intro 4428
= 1648 4194
imp 4430 89
all 4431
imp 4432 89
* 829 122
= 1276 4434
imp 4435 89
all 4436
imp 4437 89
+ 4434 1
= 4439 5
imp 4440 89
all 4441
imp 4442 89
= 1276 5
imp 4444 89
all 4445
imp 4446 89
imp 4443 4447
imp 4438 4448
* 251 137
s 4450
+ 4451 1
= 4452 17
imp 4453 89
all 4454
imp 4455 89
= 4452 5
imp 4457 89
all 4458
imp 4459 89
imp 118 4460
imp 4456 4461
all 4462
* 295 5
s 158
spec 135 4465 1857
spec 4463 4464 4466
spec 4449 70 4467
+ 156 51
+ 4469 1
= 4470 4194
imp 4471 89
all 4472
imp 4473 89
= 1648 4469
imp 4475 89
all 4476
imp 4477 89
+ 1274 51
= 1276 4479
imp 4480 89
all 4481
imp 4482 89
+ 4479 1
= 4484 5
imp 4485 89
all 4486
imp 4487 89
imp 4488 4447
imp 4483 4489
+ 158 51
spec 4463 4491 4466
spec 4490 4464 4492
= 4465 4491
= 1647 1
imp 4495 4447
spec 120 4465 1857
spec 4496 4491 4497
+ 51 2827
= 1 4469
= 4469 1
+ 2827 51
+ 1377 1
+ 1 1377
= 4503 4504
spec 15 2827 1857
spec 4505 51 4506
= 4469 3473
refl 4491
law 4509
subst 4508 158 2827 2839 4510
subst 4501 4502 4499 4507 4511
subst 4500 4491 4499 4512 4510
s 2827
+ 1377 51
= 1 4515
= 4515 1
+ 2827 0
s 4518
+ 1377 0
s 4520
= 4521 203
add0 2827
law 4523
refl 4519
law 4525
subst 4522 4518 2827 4524 4526
addS 2827 0
law 4528
subst 4517 4519 4514 4527 4529
refl 4502
law 4531
subst 4516 4502 4514 4530 4532
= 1647 203
refl 4465
law 4535
subst 4534 158 2827 2839 4536
subst 4495 4514 4502 4533 4537
subst 4495 4502 4499 4507 4538
subst 4495 4499 4491 4513 4539
mp 4494 4498 4540
mp 4478 4493 4541
+ 156 17
+ 4543 1
= 4544 4194
imp 4545 89
all 4546
imp 4547 89
= 4470 4543
imp 4549 89
all 4550
imp 4551 89
+ 1274 122
= 4484 4553
imp 4554 89
all 4555
imp 4556 89
+ 4553 1
= 4558 5
imp 4559 89
all 4560
imp 4561 89
imp 4562 4488
imp 4557 4563
+ 4450 51
+ 4565 1
= 4566 17
imp 4567 89
all 4568
imp 4569 89
= 4566 5
imp 4571 89
all 4572
imp 4573 89
imp 118 4574
imp 4570 4575
all 4576
+ 158 5
spec 135 4491 1857
spec 4577 4578 4579
spec 4564 4464 4580
= 157 156
imp 4582 89
all 4583
imp 4584 89
+ 1274 1
= 4586 1274
imp 4587 89
all 4588
imp 4589 89
+ 1274 5
= 4484 4591
imp 4592 89
all 4593
imp 4594 89
imp 233 4595
imp 4590 4596
+ 4450 1
= 4598 4450
imp 4599 89
all 4600
imp 4601 89
+ 4450 17
+ 4603 1
+ 4450 5
= 4604 4605
imp 4606 89
all 4607
imp 4608 89
imp 118 4609
imp 4602 4610
all 4611
* 271 325
+ 4613 1
= 4614 122
imp 4615 89
all 4616
imp 4617 89
+ 4613 17
+ 4619 1
= 4620 145
imp 4621 89
all 4622
imp 4623 89
imp 118 4624
imp 4618 4625
all 4626
all 4627
spec 154 158 1857
spec 4628 158 4629
spec 4612 51 4630
spec 4597 5 4631
spec 102 158 1857
mp 4585 4632 4633
mp 546 4634 1857
mp 4552 4581 4635
= 4578 4464
= 4543 1
imp 4638 4562
spec 120 4578 1857
spec 4639 4464 4640
+ 5 2827
= 1 4194
= 4194 1
+ 51 122
* 4645 5
+ 51 137
* 4647 17
= 4648 1
+ 236 158
+ 4312 156
= 4651 1
+ 5 158
+ 17 156
= 4654 25
refl 4653
law 4656
subst 4655 158 2827 2839 4657
+ 1 156
= 4651 4659
spec 56 5 1857
refl 4650
law 4662
subst 4660 236 5 4661 4663
subst 4652 4653 4642 4658 4664
* 4647 1
+ 55 1083
= 4666 4667
spec 3439 122 3440
spec 4668 5 4669
subst 4649 4650 4642 4665 4670
= 4194 2852
= 297 1
+ 122 51
+ 1 137
= 138 4675
spec 15 122 1857
spec 4676 51 4677
+ 137 51
= 1 4679
= 4679 1
+ 122 0
s 4682
+ 137 0
s 4684
= 4685 203
add0 122
law 4687
refl 4683
law 4689
subst 4686 4682 122 4688 4690
addS 122 0
law 4692
subst 4681 4683 295 4691 4693
refl 4674
law 4695
subst 4680 4674 295 4694 4696
subst 4673 4674 4645 4678 4697
refl 4464
law 4699
subst 4672 295 4645 4698 4700
subst 4644 4646 4642 4671 4701
subst 4643 4464 4642 4702 4700
+ 2827 5
spec 4505 5 4506
= 4543 42
refl 4578
law 4707
subst 4706 158 2827 2839 4708
subst 4638 4704 4642 4705 4709
subst 4638 4642 4464 4703 4710
mp 4637 4641 4711
mp 4548 4636 4712
mp 4474 4542 4713
mp 4433 4468 4714
= 3582 137
imp 4716 89
all 4717
imp 4718 89
= 4439 1081
imp 4720 89
all 4721
imp 4722 89
imp 131 4723
imp 4719 4724
= 3599 325
imp 4726 89
all 4727
imp 4728 89
= 3671 326
imp 4730 89
all 4731
imp 4732 89
imp 118 4733
imp 4729 4734
all 4735
+ 2342 1
= 4737 122
imp 4738 89
all 4739
imp 4740 89
* 2342 17
+ 4742 1
= 4743 158
imp 4744 89
all 4745
imp 4746 89
imp 118 4747
imp 4741 4748
all 4749
all 4750
spec 167 295 1857
spec 4751 17 4752
spec 4736 5 4753
spec 4725 1 4754
mp 1646 4755 1857
mp 118 4756 1857
mp 4199 4715 4757
intro 4758
intro 4759
intro 4760
gen 4761
gen 4762
gen 4763
gen 4764
mp 1659 4429 4765
intro 4766
= 17 51
imp 4768 89
imp 2180 1507
imp 4769 4770
imp 1552 4771
spec 1632 5 1857
spec 4772 1 4773
mp 1486 4774 1857
= 51 5
spec 3167 5 3168
mp 1637 4777 1857
refl 5
law 4779
subst 1713 5 51 1857 4780
mp 4776 4778 4781
intro 4782
mp 1628 4775 4783
spec 2181 1 2182
mp 196 4785 1857
mp 197 4784 4786
intro 4787
intro 4788
intro 4789
gen 4790
gen 4791
mp 1642 4767 4792
intro 4793
mp 1503 1857 1857
intro 4795
intro 4796
mp 1505 1857 4797
intro 4798
dne 4799
spec 1502 5 4800
mp 1486 4801 1857
mp 1628 4802 1857
mp 114 1857 4803
intro 4804
intro 4805
intro 4806
intro 4807
gen 4808
gen 4809
mp 1633 4794 4810
intro 4811
= 1584 178
imp 4813 89
all 4814
imp 4815 89
+ 275 1
= 4817 1578
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
imp 4816 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
imp 1625 4827
all 4828
= 1584 0
imp 4830 89
all 4831
imp 4832 89
= 229 1578
imp 4834 89
all 4835
imp 4836 89
imp 4837 89
imp 4833 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
ind 1625
spec 4841 0 1857
mp 1571 4845 1857
intro 4846
mp 4843 4844 4847
= 1584 297
imp 4849 89
all 4850
imp 4851 89
+ 1013 1
= 4853 1578
imp 4854 89
all 4855
imp 4856 89
imp 4857 89
imp 4852 4858
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
imp 1689 4863
spec 1621 5 1857
spec 4864 1 4865
mp 1603 4866 1857
mp 1619 1857 4867
intro 4868
gen 4869
mp 1624 1857 4870
intro 4871
dne 4872
intro 4873
gen 4874
mp 4829 4848 4875
mp 1626 4812 4876
intro 4877
= 4129 178
imp 4879 89
all 4880
imp 4881 89
s 6
* 4883 4883
= 4817 4884
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
imp 4882 4889
imp 4890 89
spec 1617 203 1857
* 275 275
= 7 4893
imp 4894 89
all 4895
imp 4896 89
imp 4897 89
imp 4142 4898
imp 4899 89
= 8 3611
imp 4901 89
all 4902
imp 4903 89
= 1578 1
imp 4904 4905
imp 4142 4906
spec 224 4145 1857
spec 4907 6 4908
= 1609 5
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
= 8 295
imp 4915 89
all 4916
imp 4917 89
imp 4914 4918
spec 1574 6 1857
spec 4919 4145 4920
mp 4822 4921 1857
mp 4882 4909 4922
mp 1600 1857 1857
intro 4924
intro 4925
mp 1602 1857 4926
intro 4927
dne 4928
mp 1600 4923 4929
spec 1591 203 1857
subst 4900 4145 6 4930 4931
mp 4891 4892 4932
intro 4933
mp 1619 1857 4934
intro 4935
spec 1617 1 1857
= 25 178
imp 4938 89
all 4939
imp 4940 89
imp 131 3627
imp 1678 4942
= 3845 17
imp 4944 89
all 4945
imp 4946 89
imp 118 3890
imp 4947 4948
all 4949
spec 135 3643 1857
spec 4950 5 4951
spec 4943 6 4952
mp 1596 4953 4291
spec 112 5 1857
mp 4941 4954 4955
mp 4816 1857 4956
mp 4821 4957 1857
intro 4958
mp 4824 4937 4959
intro 4960
mp 1619 1857 4961
intro 4962
mp 4822 4936 4963
intro 4964
dne 4965
intro 4966
gen 4967
gen 4968
mp 1622 4878 4969
intro 4970
spec 102 3643 1857
mp 1588 1857 4972
spec 1582 1 1857
mp 1582 4973 4974
intro 4975
gen 4976
mp 1592 4971 4977
intro 4978
s 3643
+ 1 1
+ 4980 4981
= 4982 4145
spec 1580 4981 1857
+ 5 5
+ 1576 4985
= 4986 1
+ 1 3643
+ 1 4988
+ 51 4989
= 1 1578
* 229 229
* 3385 3385
= 4993 1
+ 229 4988
spec 3389 1 3390
spec 3388 4988 4996
* 1 229
+ 3413 4998
* 51 3385
* 5 3385
+ 5000 5001
= 5002 1
+ 229 4998
+ 3385 5001
= 5005 3386
= 5001 1
+ 52 3643
* 5 51
+ 5009 617
+ 1 617
= 5010 5011
spec 53 1 1857
refl 5008
law 5014
subst 5012 52 1 5013 5015
* 5 229
+ 5009 59
= 5017 5018
spec 74 1 1857
spec 73 51 5020
spec 5019 1 5021
subst 5007 5008 4988 5016 5022
refl 5004
law 5024
subst 5006 4998 4988 5023 5025
+ 1 5001
= 5002 5027
= 5000 1
+ 1564 236
= 5030 1
+ 51 55
+ 51 236
= 5033 229
refl 5032
law 5035
subst 5034 55 1 4356 5036
+ 1 236
= 5030 5038
refl 3414
law 5040
subst 5039 1564 51 3403 5041
subst 5031 5032 229 5037 5042
spec 3415 1 3421
subst 5029 3414 229 5043 5044
refl 4999
law 5046
subst 5028 3413 229 5045 5047
subst 5003 5004 4995 5026 5048
spec 3439 1 3440
spec 3438 229 5050
subst 4994 4999 4995 5049 5051
subst 4994 4995 4990 4997 5052
* 229 203
* 3385 6
= 5055 3436
refl 5054
law 5057
subst 5056 203 229 4363 5058
* 1 6
= 1578 5060
refl 4145
law 5062
subst 5061 203 229 4363 5063
subst 4905 5054 4992 5059 5064
subst 4905 4992 4990 5053 5065
subst 4991 4145 4990 5066 5063
+ 51 3643
+ 5068 4981
+ 51 617
+ 5070 4985
= 5071 1
+ 3643 4981
+ 51 5073
+ 617 4985
+ 51 5075
= 5076 229
= 5075 1
+ 3643 1
+ 1 5079
+ 617 5
+ 5 5081
= 5082 8
= 1584 5011
spec 15 3643 1857
spec 5084 1 5085
refl 5080
law 5087
subst 5083 5079 4988 5086 5088
+ 617 8
+ 5 1584
= 5090 5091
+ 1673 8
+ 5 1674
= 5093 5094
all 5095
spec 34 3643 1857
spec 5096 1 5097
spec 5092 1 5098
subst 5078 5080 4989 5089 5099
refl 5074
law 5101
subst 5077 5073 4989 5100 5102
+ 5070 1
+ 51 1584
= 5104 5105
spec 3389 3643 3390
spec 5106 4981 5107
subst 5072 5074 4990 5103 5108
+ 1 4985
= 4986 5110
= 1576 1
+ 3643 51
spec 5084 51 5085
+ 617 51
= 1 5115
= 5115 1
+ 3643 0
s 5118
+ 617 0
s 5120
= 5121 203
add0 3643
law 5123
refl 5119
law 5125
subst 5122 5118 3643 5124 5126
addS 3643 0
law 5128
subst 5117 5119 4980 5127 5129
refl 5113
law 5131
subst 5116 5113 4980 5130 5132
subst 5112 5113 5068 5114 5133
refl 4982
law 5135
subst 5111 4980 5068 5134 5136
subst 4987 5069 4990 5109 5137
subst 4987 4990 4145 5067 5138
mp 4983 4984 5139
intro 5140
gen 5141
mp 1583 4979 5142
intro 5143
imp 214 89
spec 826 1 1857
spec 825 5 5146
mp 5145 5147 1857
mp 196 1857 5148
intro 5149
dne 5150
intro 5151
gen 5152
gen 5153
mp 1575 5144 5154
intro 5155
+ 1558 0
= 5157 0
spec 1561 0 1857
= 5157 1
+ 0 0
add0 0
law 5162
= 5157 2778
mul0 0
law 5165
refl 5157
law 5167
subst 5164 1558 0 5166 5168
subst 5160 5161 0 5163 5169
mp 5158 5159 5170
intro 5171
mp 1563 1857 5172
= 3342 1564
spec 1566 0 1857
= 3342 1
= 1 1564
refl 1564
law 5178
subst 5177 1564 51 3403 5179
subst 5176 51 1564 5180 3346
mp 5174 5175 5181
intro 5182
mp 1568 5173 5183
intro 5184
mp 1571 5156 5185
intro 5186
= 1083 17
imp 5188 89
all 5189
imp 5190 89
= 328 122
imp 5192 89
all 5193
imp 5194 89
= 2757 17
spec 5193 59 1857
* 325 69
= 5198 1
* 2476 5
= 5200 1
= 5200 64
refl 2756
law 5203
subst 5202 1081 122 1857 5204
subst 5201 555 17 1857 5205
= 1 5200
* 2476 1
* 325 70
= 5208 5209
* 374 1
* 251 59
= 5211 5212
all 5213
spec 86 137 1857
spec 5214 5 5215
spec 5210 1 5216
subst 5207 2756 2757 5217 5204
subst 5199 2756 17 5206 5218
mp 5196 5197 5219
intro 5220
mp 5195 1857 5221
intro 5222
gen 5223
mp 558 1857 5224
intro 5225
dne 5226
mp 5191 1857 5227
intro 5228
gen 5229
mp 558 1857 5230
intro 5231
dne 5232
intro 5233
intro 5234
gen 5235
gen 5236
gen 5237
mp 1557 5187 5238
intro 5239
spec 1519 1 1857
mp 1498 5241 1857
mp 1507 5242 1857
imp 492 89
imp 1498 5244
imp 5245 89
imp 5246 89
imp 689 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
spec 5250 1 1857
spec 1530 5 3809
mp 582 5254 1857
= 0 5
spec 3037 5 3038
spec 3014 5 3019
mp 3012 5258 3021
mp 1637 5259 1857
mp 546 5257 5260
subst 1713 5 0 1857 4780
mp 5256 5261 5262
intro 5263
mp 1528 5255 5264
mp 201 5265 3146
intro 5266
mp 3036 3143 5267
mp 233 3138 5268
mp 3134 5269 3155
mp 1498 1857 5270
spec 220 1 1857
spec 219 5 5272
spec 1535 1 1857
spec 1534 5 5274
mp 582 5275 1857
mp 1528 5276 5264
mp 214 5273 5277
mp 1508 5278 1857
mp 394 5271 5279
intro 5280
mp 1539 2913 5281
intro 5282
mp 1542 5253 5283
intro 5284
intro 5285
mp 1508 1857 1857
intro 5287
intro 5288
mp 1510 1857 5289
intro 5290
dne 5291
mp 1508 5286 5292
intro 5293
mp 1499 1857 1857
intro 5295
intro 5296
mp 1510 1857 5297
intro 5298
dne 5299
mp 1499 5294 5300
intro 5301
mp 1511 1857 1857
intro 5303
intro 5304
mp 1513 1857 5305
intro 5306
dne 5307
mp 1511 5302 5308
intro 5309
mp 1513 1857 2915
intro 5311
dne 5312
mp 582 5310 5313
intro 5314
mp 1514 5315 1857
mp 5252 1857 5316
intro 5317
gen 5318
mp 1516 5243 5319
intro 5320
dne 5321
intro 5322
intro 5323
gen 5324
mp 1548 5240 5325
intro 5326
+ 158 1
= 5328 17
imp 5329 89
all 5330
imp 5331 89
= 123 158
imp 5333 89
all 5334
imp 5335 89
= 138 156
imp 5337 89
all 5338
imp 5339 89
= 157 5
imp 5341 89
all 5342
imp 5343 89
imp 5344 900
imp 5340 5345
= 3934 17
imp 5347 89
all 5348
imp 5349 89
= 3934 5
imp 5351 89
all 5352
imp 5353 89
imp 118 5354
imp 5350 5355
all 5356
spec 135 17 1857
spec 5357 70 5358
spec 5346 5 5359
= 138 1081
imp 5361 89
all 5362
imp 5363 89
imp 233 5364
spec 573 17 1857
spec 5365 1 5366
mp 233 5367 3149
mp 5336 5360 5368
= 158 1
imp 5370 5344
spec 120 70 1857
spec 5371 5 5372
mp 1483 5373 1857
mp 5332 5369 5374
intro 5375
* 17 0
mul0 17
law 5378
= 158 555
refl 70
law 5381
subst 5380 1 0 1857 5382
subst 5370 5377 0 5379 5383
= 1 158
subst 5385 70 5 1857 5382
subst 2179 70 0 5384 5386
mp 1527 1857 5387
intro 5388
mp 202 5376 5389
mp 127 1857 5390
intro 5391
gen 5392
mp 1485 1857 5393
intro 5394
dne 5395
intro 5396
intro 5397
gen 5398
gen 5399
mp 1536 5327 5400
intro 5401
spec 1525 1 1857
subst 582 5 0 1857 1857
mp 1524 5403 5404
mp 201 1857 5405
intro 5406
intro 5407
intro 5408
gen 5409
gen 5410
mp 1532 5402 5411
intro 5412
spec 49 1 1857
* 0 5
= 1 5415
refl 48
law 5417
subst 5416 48 5 1857 5418
subst 2179 48 0 5414 5419
mp 1527 1857 5420
intro 5421
gen 5422
mp 1523 1857 5423
intro 5424
dne 5425
intro 5426
gen 5427
mp 1526 5413 5428
intro 5429
imp 1713 89
imp 5431 89
imp 1499 5432
imp 5433 89
imp 5434 89
imp 689 5435
imp 5436 89
imp 5437 89
all 5438
imp 5439 89
spec 5438 1 1857
mp 1508 5295 1857
intro 5442
mp 1511 2913 5443
intro 5444
mp 1514 5441 5445
intro 5446
mp 5440 1857 5447
intro 5448
dne 5449
intro 5450
intro 5451
gen 5452
mp 1503 3023 5453
intro 5454
mp 1506 1857 5455
intro 5456
dne 5457
intro 5458
intro 5459
gen 5460
mp 1520 5430 5461
intro 5462
imp 1752 5330
imp 5464 89
imp 5465 89
all 5466
imp 5467 89
imp 5468 89
all 5469
spec 505 1 1857
spec 504 5 5471
mp 546 5472 1857
= 1083 122
imp 5474 89
all 5475
imp 5476 89
imp 2515 1926
imp 233 5478
spec 5479 1 1857
mp 233 5480 3149
mp 1752 5481 1857
* 395 271
+ 5483 251
= 179 5484
imp 5485 89
all 5486
imp 5487 89
imp 5488 1814
all 5489
all 5490
+ 4613 137
s 5492
* 5493 5
s 5494
= 296 5495
imp 5496 89
all 5497
imp 5498 89
* 1 5495
+ 5500 122
= 17 5501
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
imp 5499 5506
imp 5507 89
imp 5508 89
imp 5491 5509
imp 5510 89
imp 5511 89
imp 250 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
all 5518
imp 5519 89
imp 5520 1840
imp 5521 89
imp 5522 89
all 5523
imp 5524 89
= 179 5483
imp 5526 89
all 5527
imp 5528 89
imp 5529 1814
all 5530
all 5531
s 4613
* 5533 5
s 5534
= 296 5535
imp 5536 89
all 5537
imp 5538 89
* 1 5535
+ 5540 122
= 17 5541
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
imp 5539 5546
imp 5547 89
imp 5548 89
imp 5532 5549
imp 5550 89
imp 5551 89
imp 250 5552
imp 5553 89
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
all 5558
imp 5559 89
imp 5560 1840
imp 5561 89
imp 5562 89
all 5563
imp 5564 89
* 1798 343
= 179 5566
imp 5567 89
all 5568
imp 5569 89
imp 5570 1894
all 5571
all 5572
* 343 251
s 5574
* 5575 5
s 5576
= 296 5577
imp 5578 89
all 5579
imp 5580 89
* 1 5577
+ 5582 122
= 17 5583
imp 5584 89
all 5585
imp 5586 89
imp 5587 89
imp 5581 5588
imp 5589 89
imp 5590 89
imp 5573 5591
imp 5592 89
imp 5593 89
imp 250 5594
imp 5595 89
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
imp 5602 1920
imp 5603 89
imp 5604 89
all 5605
imp 5606 89
+ 5566 251
= 179 5608
imp 5609 89
all 5610
imp 5611 89
imp 5612 1894
all 5613
all 5614
+ 5574 137
s 5616
* 5617 5
s 5618
= 296 5619
imp 5620 89
all 5621
imp 5622 89
* 1 5619
+ 5624 122
= 17 5625
imp 5626 89
all 5627
imp 5628 89
imp 5629 89
imp 5623 5630
imp 5631 89
imp 5632 89
imp 5615 5633
imp 5634 89
imp 5635 89
imp 250 5636
imp 5637 89
imp 5638 89
all 5639
imp 5640 89
imp 5641 89
all 5642
imp 5643 89
imp 5644 1920
imp 5645 89
imp 5646 89
all 5647
imp 5648 89
imp 5649 1925
imp 5607 5650
imp 1193 2095
all 5652
all 5653
imp 5654 1212
imp 5655 89
imp 5656 89
imp 250 5657
imp 5658 89
imp 5659 89
all 5660
imp 5661 89
imp 5662 89
all 5663
imp 5664 89
imp 5665 1965
imp 5666 89
imp 5667 89
all 5668
imp 5669 89
imp 1322 2095
all 5671
all 5672
imp 5673 1343
imp 5674 89
imp 5675 89
imp 250 5676
imp 5677 89
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
imp 5684 1965
imp 5685 89
imp 5686 89
all 5687
imp 5688 89
imp 5689 2114
imp 5670 5690
all 5691
imp 1223 2140
imp 5693 89
imp 5694 89
all 5695
imp 5696 89
imp 1354 2140
imp 5698 89
imp 5699 89
all 5700
imp 5701 89
imp 373 2140
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
imp 5702 5707
imp 5697 5708
all 5709
all 5710
spec 1364 325 1857
spec 5711 137 5712
spec 5692 158 5713
spec 5651 1 5714
imp 2280 1894
all 5716
all 5717
imp 5718 2318
imp 5719 89
imp 5720 89
imp 250 5721
imp 5722 89
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
all 5727
imp 5728 89
imp 5729 1920
imp 5730 89
imp 5731 89
all 5732
imp 5733 89
imp 2338 1814
all 5735
all 5736
imp 5737 2358
imp 5738 89
imp 5739 89
imp 250 5740
imp 5741 89
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
all 5746
imp 5747 89
imp 5748 1840
imp 5749 89
imp 5750 89
all 5751
imp 5752 89
imp 1437 2095
all 5754
all 5755
imp 5756 1458
imp 5757 89
imp 5758 89
imp 250 5759
imp 5760 89
imp 5761 89
all 5762
imp 5763 89
imp 5764 89
all 5765
imp 5766 89
imp 5767 1965
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
all 5772
imp 1925 5773
imp 324 1965
imp 5775 89
imp 5776 89
all 5777
imp 5778 89
imp 1469 2140
imp 5780 89
imp 5781 89
all 5782
imp 5783 89
all 5784
imp 5779 5785
all 5786
spec 1478 325 1857
spec 5787 137 5788
spec 5774 122 5789
mp 5753 5790 1857
spec 5734 5 5791
mp 5565 5715 5792
+ 156 5
= 1 5794
refl 5328
law 5796
subst 5795 5328 17 1857 5797
subst 1925 17 5328 5798 1857
mp 5525 5793 5799
mp 1862 5482 5800
intro 5801
dne 5802
mp 5477 1857 5803
intro 5804
= 158 17
spec 5475 5 1857
= 156 1
= 156 157
+ 158 0
+ 156 0
= 1 5811
= 5811 1
= 5811 2778
refl 5810
law 5815
subst 5814 158 2827 2839 5816
subst 5813 4518 2827 4524 5817
subst 5812 5810 2827 5818 5816
subst 5808 2827 5810 5819 2839
subst 5809 0 1 3270 5820
subst 5808 5328 17 1857 5821
mp 5806 5807 5822
intro 5823
mp 5477 1857 5824
intro 5825
mp 202 5805 5826
intro 5827
dne 5828
intro 5829
mp 5329 1857 1857
intro 5831
intro 5832
mp 5464 1857 5833
intro 5834
dne 5835
mp 5329 5830 5836
intro 5837
mp 1752 1857 1857
intro 5839
intro 5840
mp 5464 1857 5841
intro 5842
dne 5843
mp 1752 5838 5844
intro 5845
mp 5465 5846 1857
mp 5477 1857 5847
intro 5848
gen 5849
mp 5467 1857 5850
intro 5851
dne 5852
mp 559 1857 5853
intro 5854
gen 5855
mp 5470 5473 5856
intro 5857
dne 5858
intro 5859
intro 5860
intro 5861
intro 5862
gen 5863
gen 5864
gen 5865
gen 5866
mp 1494 5463 5867
intro 5868
* 271 1002
= 179 5870
imp 5871 89
all 5872
imp 5873 89
imp 5874 359
all 5875
all 5876
* 325 297
s 5878
* 5879 5
s 5880
= 296 5881
imp 5882 89
all 5883
imp 5884 89
* 1 5881
+ 5886 122
= 17 5887
imp 5888 89
all 5889
imp 5890 89
imp 5891 89
imp 5885 5892
imp 5893 89
imp 5894 89
imp 5877 5895
imp 5896 89
imp 5897 89
imp 250 5898
imp 5899 89
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
all 5904
imp 5905 89
imp 5906 385
imp 5907 89
imp 5908 89
all 5909
imp 5910 89
imp 1474 5911
all 5912
* 251 0
= 179 5914
imp 5915 89
all 5916
imp 5917 89
imp 5918 291
all 5919
all 5920
* 137 0
s 5922
* 5923 5
s 5924
= 296 5925
imp 5926 89
all 5927
imp 5928 89
* 1 5925
+ 5930 122
= 17 5931
imp 5932 89
all 5933
imp 5934 89
imp 5935 89
imp 5929 5936
imp 5937 89
imp 5938 89
imp 5921 5939
imp 5940 89
imp 5941 89
imp 250 5942
imp 5943 89
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
all 5948
imp 5949 89
imp 5950 337
imp 5951 89
imp 5952 89
all 5953
imp 5954 89
ind 1474
* 1 0
* 5 0
= 1 5958
mul0 1
law 5960
refl 5957
law 5962
subst 5959 5957 0 5961 5963
imp 1137 530
imp 5965 89
imp 5966 89
imp 250 5967
imp 5968 89
imp 5969 89
all 5970
imp 5971 89
imp 5972 89
all 5973
imp 5974 89
+ 51 1081
+ 51 1083
= 5976 5977
imp 5978 89
all 5979
imp 5980 89
imp 5981 89
all 5982
imp 5983 89
imp 5984 89
imp 5975 5985
imp 5986 89
imp 510 291
all 5988
all 5989
imp 5990 1150
imp 5991 89
imp 5992 89
imp 250 5993
imp 5994 89
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
all 5999
imp 6000 89
imp 6001 337
imp 6002 89
imp 6003 89
spec 6004 51 1857
spec 541 5 1857
mp 5975 1857 6006
= 327 1060
imp 6008 89
all 6009
imp 6010 89
imp 6011 89
all 6012
imp 6013 89
spec 1375 17 1857
spec 6014 51 6015
mp 5984 6007 6016
intro 6017
mp 5987 6005 6018
intro 6019
subst 390 0 5957 5964 6020
mp 5955 5956 6021
+ 59 5
* 5 203
+ 69 17
= 6025 1
+ 64 5
* 17 6
= 1 6028
= 6028 1
* 17 3385
= 6031 1
+ 5 64
= 25 42
spec 15 5 1857
spec 6034 64 6035
* 17 51
+ 6037 69
= 6038 1
+ 5 59
+ 17 69
= 6041 25
refl 6040
law 6043
subst 6042 59 64 2873 6044
+ 1 69
= 6038 6046
refl 5018
law 6048
subst 6047 5009 5 2224 6049
subst 6039 6040 6033 6045 6050
* 17 229
+ 6037 70
= 6052 6053
* 122 8
+ 158 555
= 6055 6056
all 6057
spec 74 5 1857
spec 6058 51 6059
spec 6054 1 6060
subst 6032 5018 6033 6051 6061
subst 6032 6033 6027 6036 6062
= 6028 70
refl 6024
law 6065
subst 6064 203 229 4363 6066
subst 6030 5017 6027 6063 6067
subst 6029 6024 6027 6068 6066
= 6025 42
refl 6023
law 6071
subst 6070 59 64 2873 6072
subst 6026 6027 6024 6069 6073
* 343 271
= 179 6075
imp 6076 89
all 6077
imp 6078 89
imp 6079 411
all 6080
all 6081
* 251 325
s 6083
* 6084 5
s 6085
= 296 6086
imp 6087 89
all 6088
imp 6089 89
* 1 6086
+ 6091 122
= 17 6092
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
imp 6090 6097
imp 6098 89
imp 6099 89
imp 6082 6100
imp 6101 89
imp 6102 89
imp 250 6103
imp 6104 89
imp 6105 89
all 6106
imp 6107 89
imp 6108 89
all 6109
imp 6110 89
imp 6111 437
imp 6112 89
imp 6113 89
all 6114
imp 6115 89
+ 6075 251
= 179 6117
imp 6118 89
all 6119
imp 6120 89
imp 6121 411
all 6122
all 6123
+ 6083 137
s 6125
* 6126 5
s 6127
= 296 6128
imp 6129 89
all 6130
imp 6131 89
* 1 6128
+ 6133 122
= 17 6134
imp 6135 89
all 6136
imp 6137 89
imp 6138 89
imp 6132 6139
imp 6140 89
imp 6141 89
imp 6124 6142
imp 6143 89
imp 6144 89
imp 250 6145
imp 6146 89
imp 6147 89
all 6148
imp 6149 89
imp 6150 89
all 6151
imp 6152 89
imp 6153 437
imp 6154 89
imp 6155 89
all 6156
imp 6157 89
imp 442 6158
imp 6116 6159
imp 1322 1814
all 6161
all 6162
imp 6163 1343
imp 6164 89
imp 6165 89
imp 250 6166
imp 6167 89
imp 6168 89
all 6169
imp 6170 89
imp 6171 89
all 6172
imp 6173 89
imp 6174 1840
imp 6175 89
imp 6176 89
all 6177
imp 6178 89
imp 1862 6179
imp 2052 6180
all 6181
imp 1223 1920
imp 6183 89
imp 6184 89
all 6185
imp 6186 89
imp 1354 1920
imp 6188 89
imp 6189 89
all 6190
imp 6191 89
imp 1953 6192
imp 6187 6193
all 6194
all 6195
spec 1431 122 1857
spec 6196 17 6197
spec 6182 59 6198
spec 6160 5 6199
mp 1474 6200 1857
mp 1317 6201 1857
subst 442 6023 6024 6074 6202
intro 6203
gen 6204
mp 5913 6022 6205
intro 6206
gen 6207
gen 6208
gen 6209
mp 1479 5869 6210
intro 6211
+ 343 271
= 179 6213
imp 6214 89
all 6215
imp 6216 89
imp 6217 411
all 6218
all 6219
+ 251 325
s 6221
* 6222 5
s 6223
= 296 6224
imp 6225 89
all 6226
imp 6227 89
* 1 6224
+ 6229 122
= 17 6230
imp 6231 89
all 6232
imp 6233 89
imp 6234 89
imp 6228 6235
imp 6236 89
imp 6237 89
imp 6220 6238
imp 6239 89
imp 6240 89
imp 250 6241
imp 6242 89
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
all 6247
imp 6248 89
imp 6249 437
imp 6250 89
imp 6251 89
all 6252
imp 6253 89
imp 1193 411
all 6255
all 6256
imp 6257 1212
imp 6258 89
imp 6259 89
imp 250 6260
imp 6261 89
imp 6262 89
all 6263
imp 6264 89
imp 6265 89
all 6266
imp 6267 89
imp 6268 437
imp 6269 89
imp 6270 89
all 6271
+ 395 343
= 179 6273
imp 6274 89
all 6275
imp 6276 89
imp 6277 1814
all 6278
all 6279
s 1318
* 6281 5
s 6282
= 296 6283
imp 6284 89
all 6285
imp 6286 89
* 1 6283
+ 6288 122
= 17 6289
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
imp 6287 6294
imp 6295 89
imp 6296 89
imp 6280 6297
imp 6298 89
imp 6299 89
imp 250 6300
imp 6301 89
imp 6302 89
all 6303
imp 6304 89
imp 6305 89
all 6306
imp 6307 89
imp 6308 1840
imp 6309 89
imp 6310 89
all 6311
imp 6312 89
s 2820
+ 6314 1
= 6315 6224
imp 6316 89
all 6317
imp 6318 89
+ 6229 2820
= 17 6320
imp 6321 89
all 6322
imp 6323 89
imp 6324 89
imp 6319 6325
imp 6326 89
imp 6327 89
imp 6220 6328
imp 6329 89
imp 6330 89
imp 250 6331
imp 6332 89
imp 6333 89
all 6334
imp 6335 89
imp 6336 89
all 6337
imp 6338 89
+ 626 426
= 6340 429
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
imp 6339 6348
imp 6349 89
spec 6311 59 1857
imp 1998 1814
all 6352
all 6353
imp 6354 2017
imp 6355 89
imp 6356 89
imp 250 6357
imp 6358 89
imp 6359 89
all 6360
imp 6361 89
imp 6362 89
all 6363
imp 6364 89
= 1276 6283
imp 6366 89
all 6367
imp 6368 89
+ 6288 1274
= 17 6370
imp 6371 89
all 6372
imp 6373 89
imp 6374 89
imp 6369 6375
imp 6376 89
imp 6377 89
imp 6280 6378
imp 6379 89
imp 6380 89
imp 250 6381
imp 6382 89
imp 6383 89
all 6384
imp 6385 89
imp 6386 89
all 6387
imp 6388 89
imp 6365 6389
+ 1798 251
= 179 6391
imp 6392 89
all 6393
imp 6394 89
imp 6395 1894
all 6396
all 6397
s 2516
+ 6399 1
+ 343 137
s 6401
* 6402 5
s 6403
= 6400 6404
imp 6405 89
all 6406
imp 6407 89
* 1 6404
+ 6409 2516
= 17 6410
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
imp 6408 6415
imp 6416 89
imp 6417 89
imp 6398 6418
imp 6419 89
imp 6420 89
imp 250 6421
imp 6422 89
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
all 6427
imp 6428 89
imp 1908 6429
all 6430
= 828 2003
imp 6432 89
all 6433
imp 6434 89
+ 2008 137
= 17 6436
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
imp 6435 6441
imp 6442 89
imp 6443 89
imp 2001 6444
imp 6445 89
imp 6446 89
imp 250 6447
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
all 6453
imp 6454 89
+ 1878 251
= 179 6456
imp 6457 89
all 6458
imp 6459 89
imp 6460 2095
all 6461
all 6462
+ 395 137
s 6464
* 6465 5
s 6466
= 1276 6467
imp 6468 89
all 6469
imp 6470 89
* 1 6467
+ 6472 1274
= 17 6473
imp 6474 89
all 6475
imp 6476 89
imp 6477 89
imp 6471 6478
imp 6479 89
imp 6480 89
imp 6463 6481
imp 6482 89
imp 6483 89
imp 250 6484
imp 6485 89
imp 6486 89
all 6487
imp 6488 89
imp 6489 89
all 6490
imp 6491 89
imp 2109 6492
all 6493
all 6494
imp 5748 6495
imp 1270 2297
all 6497
all 6498
imp 6499 1294
imp 6500 89
imp 6501 89
imp 250 6502
imp 6503 89
imp 6504 89
all 6505
imp 6506 89
imp 6507 89
all 6508
imp 6509 89
imp 2388 6510
all 6511
all 6512
imp 1908 6513
all 6514
spec 1311 137 1857
spec 6515 122 6516
spec 6496 5 6517
mp 6455 6518 1857
spec 6431 17 6519
spec 6390 1 6520
mp 6268 6521 1857
mp 6339 1857 6522
+ 2820 1829
+ 17 1831
= 6524 6525
imp 6526 89
all 6527
imp 6528 89
imp 6529 89
all 6530
imp 6531 89
+ 1564 1831
= 1830 6533
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
all 6538
imp 6539 89
+ 122 426
= 6541 429
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
all 6546
imp 6547 89
+ 137 1829
= 6549 1832
imp 6550 89
all 6551
imp 6552 89
imp 6553 89
all 6554
imp 6555 89
+ 122 1829
= 6557 6525
imp 6558 89
all 6559
imp 6560 89
imp 6561 89
all 6562
imp 6563 89
+ 4312 1831
= 6524 6565
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
all 6570
imp 6571 89
imp 6564 6572
imp 6556 6573
+ 325 1909
= 6575 1912
imp 6576 89
all 6577
imp 6578 89
imp 6579 89
all 6580
imp 6581 89
+ 122 1909
+ 17 1911
= 6583 6584
imp 6585 89
all 6586
imp 6587 89
imp 6588 89
all 6589
imp 6590 89
+ 1274 1909
+ 4312 1911
= 6592 6593
imp 6594 89
all 6595
imp 6596 89
imp 6597 89
all 6598
imp 6599 89
imp 6591 6600
imp 6582 6601
all 6602
+ 251 1954
+ 137 1956
= 6604 6605
imp 6606 89
all 6607
imp 6608 89
imp 6609 89
all 6610
imp 6611 89
+ 122 1954
+ 17 1956
= 6613 6614
imp 6615 89
all 6616
imp 6617 89
imp 6618 89
all 6619
imp 6620 89
+ 2516 1954
+ 156 1956
= 6622 6623
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
all 6628
imp 6629 89
imp 6621 6630
imp 6612 6631
all 6632
all 6633
+ 325 2129
+ 137 2131
= 6635 6636
imp 6637 89
all 6638
imp 6639 89
imp 6640 89
all 6641
imp 6642 89
+ 122 2129
+ 17 2131
= 6644 6645
imp 6646 89
all 6647
imp 6648 89
imp 6649 89
all 6650
imp 6651 89
+ 1274 2129
+ 156 2131
= 6653 6654
imp 6655 89
all 6656
imp 6657 89
imp 6658 89
all 6659
imp 6660 89
imp 6652 6661
imp 6643 6662
all 6663
all 6664
all 6665
spec 1425 325 1857
spec 6666 5 6667
spec 6634 51 6668
spec 6603 1 6669
spec 6574 51 6670
mp 6548 6671 1857
mp 436 6672 1857
subst 6540 59 59 2227 6673
subst 6532 1564 51 3403 6674
mp 6347 6523 6675
intro 6676
mp 6350 6351 6677
intro 6678
intro 6679
mp 436 1857 1857
intro 6681
intro 6682
mp 6269 1857 6683
intro 6684
dne 6685
mp 436 6680 6686
intro 6687
mp 6268 1857 1857
intro 6689
intro 6690
mp 6269 1857 6691
intro 6692
dne 6693
mp 6268 6688 6694
intro 6695
mp 6270 6696 1857
mp 6313 1857 6697
intro 6698
gen 6699
mp 6272 1857 6700
intro 6701
dne 6702
intro 6703
mp 384 1857 1857
intro 6705
intro 6706
mp 1313 1857 6707
intro 6708
dne 6709
mp 384 6704 6710
intro 6711
mp 1223 1857 1857
intro 6713
intro 6714
mp 1313 1857 6715
intro 6716
dne 6717
mp 1223 6712 6718
intro 6719
mp 1314 6720 1857
mp 6254 1857 6721
intro 6722
gen 6723
mp 1316 1857 6724
intro 6725
dne 6726
intro 6727
intro 6728
gen 6729
gen 6730
gen 6731
gen 6732
mp 1432 6212 6733
intro 6734
+ 2820 374
= 6736 1412
imp 6737 89
all 6738
imp 6739 89
imp 6740 89
all 6741
imp 6742 89
+ 2820 376
= 1411 6744
imp 6745 89
all 6746
imp 6747 89
imp 6748 89
all 6749
imp 6750 89
+ 4450 426
+ 1441 428
= 6752 6753
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
all 6758
imp 6759 89
+ 1441 426
+ 17 428
= 6761 6762
imp 6763 89
all 6764
imp 6765 89
imp 6766 89
all 6767
imp 6768 89
= 6752 6762
imp 6770 89
all 6771
imp 6772 89
imp 6773 89
all 6774
imp 6775 89
imp 6769 6776
imp 6760 6777
+ 4613 1829
+ 122 1831
= 6779 6780
imp 6781 89
all 6782
imp 6783 89
imp 6784 89
all 6785
imp 6786 89
= 6779 6525
imp 6788 89
all 6789
imp 6790 89
imp 6791 89
all 6792
imp 6793 89
imp 6564 6794
imp 6787 6795
all 6796
+ 137 1909
+ 122 1911
= 6798 6799
imp 6800 89
all 6801
imp 6802 89
imp 6803 89
all 6804
imp 6805 89
= 6798 6584
imp 6807 89
all 6808
imp 6809 89
imp 6810 89
all 6811
imp 6812 89
imp 6591 6813
imp 6806 6814
all 6815
all 6816
spec 1079 137 1857
spec 6817 158 6818
spec 6797 69 6819
spec 6778 70 6820
+ 251 426
+ 325 428
= 6822 6823
imp 6824 89
all 6825
imp 6826 89
imp 6827 89
all 6828
imp 6829 89
+ 4047 426
+ 2476 428
= 6831 6832
imp 6833 89
all 6834
imp 6835 89
imp 6836 89
all 6837
imp 6838 89
imp 6830 6839
+ 271 1829
= 6841 6780
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
all 6846
imp 6847 89
* 271 17
+ 6849 1829
+ 626 1831
= 6850 6851
imp 6852 89
all 6853
imp 6854 89
imp 6855 89
all 6856
imp 6857 89
imp 6848 6858
all 6859
+ 156 1909
+ 626 1911
= 6861 6862
imp 6863 89
all 6864
imp 6865 89
imp 6866 89
all 6867
imp 6868 89
imp 6806 6869
all 6870
all 6871
spec 1117 137 1857
spec 6872 122 6873
spec 6860 17 6874
spec 6840 5 6875
mp 1401 6876 1857
mp 6751 6821 6877
+ 137 426
+ 122 428
= 6879 6880
imp 6881 89
all 6882
imp 6883 89
imp 6884 89
all 6885
imp 6886 89
+ 1377 426
+ 1379 428
= 6888 6889
imp 6890 89
all 6891
imp 6892 89
imp 6893 89
all 6894
imp 6895 89
imp 6887 6896
+ 325 1829
= 6898 6780
imp 6899 89
all 6900
imp 6901 89
imp 6902 89
all 6903
imp 6904 89
+ 2727 1829
+ 1379 1831
= 6906 6907
imp 6908 89
all 6909
imp 6910 89
imp 6911 89
all 6912
imp 6913 89
imp 6905 6914
all 6915
+ 1377 1909
+ 1379 1911
= 6917 6918
imp 6919 89
all 6920
imp 6921 89
imp 6922 89
all 6923
imp 6924 89
imp 6806 6925
all 6926
all 6927
spec 1391 137 1857
spec 6928 5 6929
spec 6916 1 6930
spec 6897 17 6931
mp 1410 6932 1857
mp 6743 6878 6933
intro 6934
intro 6935
gen 6936
gen 6937
gen 6938
gen 6939
gen 6940
mp 1426 6735 6941
intro 6942
+ 1010 374
* 122 137
+ 6945 376
= 6944 6946
imp 6947 89
all 6948
imp 6949 89
imp 6950 89
all 6951
imp 6952 89
* 137 251
+ 6954 426
* 137 325
+ 6956 428
= 6955 6957
imp 6958 89
all 6959
imp 6960 89
imp 6961 89
all 6962
imp 6963 89
* 251 626
+ 1010 6965
= 6966 6946
imp 6967 89
all 6968
imp 6969 89
spec 6962 69 1857
+ 1377 5198
+ 1379 5209
= 6972 6973
spec 6968 70 1857
= 6966 1
* 17 1050
+ 325 4047
* 122 6978
= 6979 1
* 17 1051
+ 137 374
* 122 6982
= 6983 1
* 1 2727
+ 6985 1379
* 251 158
+ 6945 6987
= 1 6988
= 6988 1
+ 1379 6985
+ 6945 1
+ 1 6945
= 6992 6993
spec 15 1379 1857
spec 6994 6985 6995
= 6988 6992
= 6987 1
* 325 2852
* 251 2827
= 7000 1
* 1 2476
* 5 2516
= 7003 59
* 1 251
= 376 7005
spec 66 325 1857
spec 7006 17 7007
refl 7002
law 7009
subst 7004 2476 2727 7008 7010
* 2744 17
* 1119 1
* 5 376
= 7013 7014
spec 85 325 2847
spec 7015 17 7016
* 328 17
* 374 122
= 7019 1224
spec 7006 1 7007
refl 7018
law 7022
subst 7020 328 2744 7021 7023
= 1 7019
* 426 1
* 271 59
= 7026 7027
all 7028
spec 86 325 1857
spec 7029 1 7030
spec 5213 17 7031
subst 7025 7018 6999 7032 7023
subst 7001 7018 7012 7024 7033
subst 7001 7012 7002 7017 7034
subst 7001 7002 6985 7011 7035
= 6987 376
spec 2746 1 2747
refl 5209
law 7039
subst 7037 70 2852 7038 7040
subst 6998 6999 6985 7036 7041
refl 6973
law 7043
subst 6997 5209 6985 7042 7044
subst 6990 6991 6986 6996 7045
subst 6989 6973 6986 7046 7044
+ 2744 122
* 17 7048
+ 1119 137
* 122 7050
= 7051 1
* 17 2744
+ 7053 1379
* 122 1119
+ 7055 6945
= 7056 6993
= 7055 1
* 2852 325
* 2827 1
= 7060 2233
spec 85 17 2847
spec 7061 325 7062
* 70 325
* 158 251
= 7065 7005
refl 7064
law 7067
subst 7066 70 2852 7038 7068
= 1 7065
spec 2759 1 2760
spec 2737 325 7071
subst 7070 7064 7053 7072 7068
subst 7058 7064 7059 7069 7073
subst 7058 7059 6985 7063 7074
refl 7054
law 7076
subst 7057 7053 6985 7075 7077
+ 1119 1
* 122 7079
+ 7055 555
= 7080 7081
* 137 8
+ 1081 1083
= 7083 7084
all 7085
spec 74 17 1857
spec 7086 2744 7087
spec 7082 122 7088
subst 7052 7054 6986 7078 7089
= 6983 555
= 6982 1
+ 122 2744
spec 4676 2744 4677
= 6982 138
refl 1051
law 7096
subst 7095 328 2744 7021 7097
subst 7092 7093 7048 7094 7098
refl 6981
law 7100
subst 7091 1051 7048 7099 7101
subst 6984 7049 6986 7090 7102
subst 6984 6986 6973 7047 7103
= 6979 555
refl 6977
law 7106
subst 7105 1050 1051 1857 7107
subst 6980 6981 6973 7104 7108
* 5 2727
+ 7110 1377
= 1 6979
+ 511 137
* 17 7113
* 17 251
+ 7115 325
* 122 7116
= 7117 1
* 17 511
+ 7119 1377
* 122 7115
+ 7121 1010
+ 1 1010
= 7122 7123
= 7121 1
* 2730 325
spec 2734 325 2740
* 69 325
* 626 251
= 7129 7005
refl 7128
law 7131
subst 7130 69 2730 2748 7132
= 1 7129
spec 2755 325 2761
subst 7134 7128 7119 7135 7132
subst 7125 7128 7126 7133 7136
subst 7125 7126 7110 7127 7137
refl 7120
law 7139
subst 7124 7119 7110 7138 7140
+ 7115 1
* 122 7142
+ 7121 555
= 7143 7144
spec 7086 511 7087
spec 7145 137 7146
subst 7118 7120 7111 7141 7147
= 6978 1
+ 137 511
+ 1 325
= 3934 7151
spec 15 137 1857
spec 7152 511 7153
= 6978 3934
spec 7006 5 7007
refl 1050
law 7157
subst 7155 326 511 7156 7158
subst 7149 7150 7113 7154 7159
subst 7105 1050 7113 7160 7107
subst 6980 7114 7111 7148 7161
subst 7112 6977 7111 7162 7107
+ 1377 7110
+ 1010 1
= 7165 7123
spec 15 1377 1857
spec 7166 7110 7167
= 6966 7165
= 6965 1
* 325 2730
* 251 1379
= 7172 1
* 5 2476
* 17 2516
= 7175 70
refl 7174
law 7177
subst 7176 2476 2727 7008 7178
* 511 17
* 7115 1
* 17 376
= 7181 7182
spec 2738 325 2739
spec 7183 17 7184
* 326 17
* 4047 122
= 7187 1224
refl 7186
law 7189
subst 7188 326 511 7156 7190
= 1 7187
* 4047 1
* 251 70
= 7193 7194
spec 7029 5 7030
spec 7195 17 7196
subst 7192 7186 7171 7197 7190
subst 7173 7186 7180 7191 7198
subst 7173 7180 7174 7185 7199
subst 7173 7174 7110 7179 7200
= 6965 376
refl 5198
law 7203
subst 7202 69 2730 2748 7204
subst 7170 7171 7110 7201 7205
refl 6972
law 7207
subst 7169 5198 7110 7206 7208
subst 6976 7164 7111 7168 7209
subst 6976 7111 6977 7163 7210
subst 6976 6977 6973 7109 7211
mp 6974 6975 7212
intro 7213
mp 6970 6971 7214
intro 7215
mp 6964 1857 7216
intro 7217
gen 7218
mp 1054 1857 7219
intro 7220
dne 7221
mp 6953 1857 7222
intro 7223
gen 7224
mp 1057 1857 7225
intro 7226
dne 7227
intro 7228
gen 7229
gen 7230
gen 7231
gen 7232
mp 1392 6943 7233
intro 7234
+ 5 5377
+ 5 70
= 7236 7237
imp 7238 89
all 7239
imp 7240 89
spec 1372 0 1857
+ 1 5958
= 7243 7243
spec 7239 0 1857
refl 7243
law 7246
mp 7244 7245 7247
intro 7248
mp 7241 7242 7249
intro 7250
gen 7251
gen 7252
mp 1376 7235 7253
intro 7254
imp 6272 89
imp 6365 1840
imp 7257 89
imp 7258 89
all 7259
imp 7260 89
imp 6365 89
all 7262
imp 1908 89
all 7264
imp 7265 89
spec 1048 137 1857
spec 7266 17 7267
imp 2338 1894
all 7269
all 7270
imp 7271 2358
imp 7272 89
imp 7273 89
imp 250 7274
imp 7275 89
imp 7276 89
all 7277
imp 7278 89
imp 7279 89
all 7280
imp 7281 89
imp 7282 1920
imp 7283 89
imp 7284 89
all 7285
imp 7286 89
spec 7285 1 1857
mp 6365 1857 1857
+ 156 1829
= 7290 1832
imp 7291 89
all 7292
imp 7293 89
imp 7294 89
all 7295
imp 7296 89
+ 156 1831
= 1830 7298
imp 7299 89
all 7300
imp 7301 89
imp 7302 89
all 7303
imp 7304 89
+ 1274 1911
= 6583 7306
imp 7307 89
all 7308
imp 7309 89
imp 7310 89
all 7311
imp 7312 89
= 6592 6584
imp 7314 89
all 7315
imp 7316 89
imp 7317 89
all 7318
imp 7319 89
imp 7320 6591
imp 7313 7321
+ 137 1954
+ 122 1956
= 7323 7324
imp 7325 89
all 7326
imp 7327 89
imp 7328 89
all 7329
imp 7330 89
= 7323 6614
imp 7332 89
all 7333
imp 7334 89
imp 7335 89
all 7336
imp 7337 89
imp 6621 7338
imp 7331 7339
all 7340
+ 137 2129
+ 122 2131
= 7342 7343
imp 7344 89
all 7345
imp 7346 89
imp 7347 89
all 7348
imp 7349 89
= 7342 6645
imp 7351 89
all 7352
imp 7353 89
imp 7354 89
all 7355
imp 7356 89
imp 6652 7357
imp 7350 7358
all 7359
all 7360
spec 1079 251 1857
spec 7361 1 7362
spec 7341 70 7363
spec 7322 51 7364
= 7290 6525
imp 7366 89
all 7367
imp 7368 89
imp 7369 89
all 7370
imp 7371 89
= 1910 7306
imp 7373 89
all 7374
imp 7375 89
imp 7376 89
all 7377
imp 7378 89
imp 7320 7379
= 1955 7324
imp 7381 89
all 7382
imp 7383 89
imp 7384 89
all 7385
imp 7386 89
imp 6621 7387
all 7388
spec 1103 251 1857
spec 7389 70 7390
spec 7380 1 7391
+ 4373 1911
= 1910 7393
imp 7394 89
all 7395
imp 7396 89
imp 7397 89
all 7398
imp 7399 89
+ 2476 1909
= 7401 6593
imp 7402 89
all 7403
imp 7404 89
imp 7405 89
all 7406
imp 7407 89
imp 6582 7408
= 6604 7324
imp 7410 89
all 7411
imp 7412 89
imp 7413 89
all 7414
imp 7415 89
+ 4047 1954
+ 626 1956
= 7417 7418
imp 7419 89
all 7420
imp 7421 89
imp 7422 89
all 7423
imp 7424 89
imp 7416 7425
all 7426
+ 156 2129
+ 626 2131
= 7428 7429
imp 7430 89
all 7431
imp 7432 89
imp 7433 89
all 7434
imp 7435 89
imp 7350 7436
all 7437
all 7438
spec 1117 251 1857
spec 7439 17 7440
spec 7427 51 7441
spec 7409 1 7442
mp 6556 7443 1857
subst 7400 70 70 5382 7444
subst 7320 55 1 4356 7445
mp 7372 7392 7446
mp 7305 7365 7447
= 828 6283
imp 7449 89
all 7450
imp 7451 89
+ 6288 137
= 17 7453
imp 7454 89
all 7455
imp 7456 89
imp 7457 89
imp 7452 7458
imp 7459 89
imp 7460 89
imp 6280 7461
imp 7462 89
imp 7463 89
imp 250 7464
imp 7465 89
imp 7466 89
all 7467
imp 7468 89
imp 7469 89
all 7470
imp 7471 89
+ 1798 395
= 179 7473
imp 7474 89
all 7475
imp 7476 89
imp 7477 1894
all 7478
all 7479
s 6213
* 7481 5
s 7482
= 4452 7483
imp 7484 89
all 7485
imp 7486 89
* 1 7483
+ 7488 4450
= 17 7489
imp 7490 89
all 7491
imp 7492 89
imp 7493 89
imp 7487 7494
imp 7495 89
imp 7496 89
imp 7480 7497
imp 7498 89
imp 7499 89
imp 250 7500
imp 7501 89
imp 7502 89
all 7503
imp 7504 89
imp 7505 89
all 7506
imp 7507 89
= 296 7483
imp 7509 89
all 7510
imp 7511 89
+ 7488 122
= 17 7513
imp 7514 89
all 7515
imp 7516 89
imp 7517 89
imp 7512 7518
imp 7519 89
imp 7520 89
imp 7480 7521
imp 7522 89
imp 7523 89
imp 250 7524
imp 7525 89
imp 7526 89
all 7527
imp 7528 89
imp 7529 89
all 7530
imp 7531 89
imp 7532 5370
imp 7508 7533
+ 1878 1798
= 179 7535
imp 7536 89
all 7537
imp 7538 89
imp 7539 2095
all 7540
all 7541
s 6273
* 7543 5
s 7544
= 828 7545
imp 7546 89
all 7547
imp 7548 89
* 1 7545
+ 7550 137
= 17 7551
imp 7552 89
all 7553
imp 7554 89
imp 7555 89
imp 7549 7556
imp 7557 89
imp 7558 89
imp 7542 7559
imp 7560 89
imp 7561 89
imp 250 7562
imp 7563 89
imp 7564 89
all 7565
imp 7566 89
imp 7567 89
all 7568
imp 7569 89
= 296 7545
imp 7571 89
all 7572
imp 7573 89
+ 7550 122
= 17 7575
imp 7576 89
all 7577
imp 7578 89
imp 7579 89
imp 7574 7580
imp 7581 89
imp 7582 89
imp 7542 7583
imp 7584 89
imp 7585 89
imp 250 7586
imp 7587 89
imp 7588 89
all 7589
imp 7590 89
imp 7591 89
all 7592
imp 7593 89
imp 7594 114
imp 7570 7595
all 7596
imp 1193 2297
all 7598
all 7599
imp 7600 1248
imp 7601 89
imp 7602 89
imp 250 7603
imp 7604 89
imp 7605 89
all 7606
imp 7607 89
imp 7608 89
all 7609
imp 7610 89
imp 7600 1212
imp 7612 89
imp 7613 89
imp 250 7614
imp 7615 89
imp 7616 89
all 7617
imp 7618 89
imp 7619 89
all 7620
imp 7621 89
imp 7622 114
imp 7611 7623
all 7624
all 7625
+ 137 122
spec 1264 325 1857
spec 7626 7627 7628
spec 7597 70 7629
spec 7534 5 7630
= 6400 7483
imp 7632 89
all 7633
imp 7634 89
+ 7488 2516
= 17 7636
imp 7637 89
all 7638
imp 7639 89
imp 7640 89
imp 7635 7641
imp 7642 89
imp 7643 89
imp 7480 7644
imp 7645 89
imp 7646 89
imp 250 7647
imp 7648 89
imp 7649 89
all 7650
imp 7651 89
imp 7652 89
all 7653
imp 7654 89
imp 7282 7655
* 271 122
s 7657
+ 7658 1
= 7659 6467
imp 7660 89
all 7661
imp 7662 89
+ 6472 7657
= 17 7664
imp 7665 89
all 7666
imp 7667 89
imp 7668 89
imp 7663 7669
imp 7670 89
imp 7671 89
imp 6463 7672
imp 7673 89
imp 7674 89
imp 250 7675
imp 7676 89
imp 7677 89
all 7678
imp 7679 89
imp 7680 89
all 7681
imp 7682 89
imp 2109 7683
all 7684
= 3582 2344
imp 7686 89
all 7687
imp 7688 89
+ 2349 325
= 17 7690
imp 7691 89
all 7692
imp 7693 89
imp 7694 89
imp 7689 7695
imp 7696 89
imp 7697 89
imp 5737 7698
imp 7699 89
imp 7700 89
imp 250 7701
imp 7702 89
imp 7703 89
all 7704
imp 7705 89
imp 7706 89
all 7707
imp 7708 89
= 179 1798
imp 7710 89
all 7711
imp 7712 89
imp 7713 1894
all 7714
all 7715
s 343
* 7717 5
s 7718
= 296 7719
imp 7720 89
all 7721
imp 7722 89
* 1 7719
+ 7724 122
= 17 7725
imp 7726 89
all 7727
imp 7728 89
imp 7729 89
imp 7723 7730
imp 7731 89
imp 7732 89
imp 7716 7733
imp 7734 89
imp 7735 89
imp 250 7736
imp 7737 89
imp 7738 89
all 7739
imp 7740 89
imp 7741 89
all 7742
imp 7743 89
+ 2079 251
= 179 7745
imp 7746 89
all 7747
imp 7748 89
imp 7749 2297
all 7750
all 7751
+ 1798 137
s 7753
* 7754 5
s 7755
= 1276 7756
imp 7757 89
all 7758
imp 7759 89
* 1 7756
+ 7761 1274
= 17 7762
imp 7763 89
all 7764
imp 7765 89
imp 7766 89
imp 7760 7767
imp 7768 89
imp 7769 89
imp 7752 7770
imp 7771 89
imp 7772 89
imp 250 7773
imp 7774 89
imp 7775 89
all 7776
imp 7777 89
imp 7778 89
all 7779
imp 7780 89
imp 2388 7781
all 7782
all 7783
imp 7744 7784
imp 1270 2410
all 7786
all 7787
imp 7788 1294
imp 7789 89
imp 7790 89
imp 250 7791
imp 7792 89
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
all 7797
imp 7798 89
imp 2625 7799
all 7800
all 7801
imp 2109 7802
all 7803
spec 1311 325 1857
spec 7804 137 7805
spec 7785 17 7806
mp 7709 7807 1857
spec 7685 122 7808
spec 7656 1 7809
mp 6365 7810 1857
mp 6389 7631 7811
mp 7472 7812 1857
subst 5385 70 5 7813 5382
subst 1919 5 70 7814 1857
mp 7297 7448 7815
mp 1839 7289 7816
intro 7817
mp 7258 7288 7818
intro 7819
mp 7287 1857 7820
intro 7821
gen 7822
mp 7263 7268 7823
intro 7824
dne 7825
intro 7826
mp 6250 1857 6683
intro 7828
dne 7829
mp 436 7827 7830
intro 7831
mp 6249 1857 1857
intro 7833
intro 7834
mp 6250 1857 7835
intro 7836
dne 7837
mp 6249 7832 7838
intro 7839
mp 6251 7840 1857
mp 7261 1857 7841
intro 7842
gen 7843
mp 6253 1857 7844
intro 7845
dne 7846
intro 7847
mp 384 7848 6710
intro 7849
mp 1223 7850 6718
intro 7851
mp 1314 7852 1857
mp 7256 1857 7853
intro 7854
gen 7855
mp 1316 1857 7856
intro 7857
dne 7858
intro 7859
intro 7860
gen 7861
gen 7862
gen 7863
gen 7864
mp 1365 7255 7865
intro 7866
imp 1006 411
all 7868
all 7869
imp 7870 1178
imp 7871 89
imp 7872 89
imp 250 7873
imp 7874 89
imp 7875 89
all 7876
imp 7877 89
imp 7878 89
all 7879
imp 7880 89
+ 343 1002
= 179 7882
imp 7883 89
all 7884
imp 7885 89
imp 7886 411
all 7887
all 7888
+ 251 297
s 7890
* 7891 5
s 7892
= 1276 7893
imp 7894 89
all 7895
imp 7896 89
* 1 7893
+ 7898 1274
= 17 7899
imp 7900 89
all 7901
imp 7902 89
imp 7903 89
imp 7897 7904
imp 7905 89
imp 7906 89
imp 7889 7907
imp 7908 89
imp 7909 89
imp 250 7910
imp 7911 89
imp 7912 89
all 7913
imp 7914 89
imp 7915 89
all 7916
imp 7917 89
imp 7881 7918
all 7919
imp 1307 7920
all 7921
imp 510 359
all 7923
all 7924
imp 7925 1150
imp 7926 89
imp 7927 89
imp 250 7928
imp 7929 89
imp 7930 89
all 7931
imp 7932 89
imp 7933 89
all 7934
imp 7935 89
+ 271 0
= 179 7937
imp 7938 89
all 7939
imp 7940 89
imp 7941 359
all 7942
all 7943
+ 325 0
s 7945
* 7946 5
s 7947
= 6315 7948
imp 7949 89
all 7950
imp 7951 89
* 1 7948
+ 7953 2820
= 17 7954
imp 7955 89
all 7956
imp 7957 89
imp 7958 89
imp 7952 7959
imp 7960 89
imp 7961 89
imp 7944 7962
imp 7963 89
imp 7964 89
imp 250 7965
imp 7966 89
imp 7967 89
all 7968
imp 7969 89
imp 7970 89
all 7971
imp 7972 89
imp 7936 7973
all 7974
ind 1307
+ 343 0
= 179 7977
imp 7978 89
all 7979
imp 7980 89
imp 7981 411
all 7982
all 7983
+ 251 0
s 7985
* 7986 5
s 7987
= 296 7988
imp 7989 89
all 7990
imp 7991 89
* 1 7988
+ 7993 122
= 17 7994
imp 7995 89
all 7996
imp 7997 89
imp 7998 89
imp 7992 7999
imp 8000 89
imp 8001 89
imp 7984 8002
imp 8003 89
imp 8004 89
imp 250 8005
imp 8006 89
imp 8007 89
all 8008
imp 8009 89
imp 8010 89
all 8011
imp 8012 89
imp 510 411
all 8014
all 8015
imp 8016 1150
imp 8017 89
imp 8018 89
imp 250 8019
imp 8020 89
imp 8021 89
all 8022
imp 8023 89
imp 8024 89
all 8025
imp 8026 89
imp 8027 1162
spec 1164 122 1857
spec 8028 1 8029
mp 7936 8030 1857
subst 1500 1 51 8031 2222
subst 2220 51 1 8032 2224
subst 2219 59 5 8033 2227
imp 780 411
all 8035
all 8036
s 4464
= 3582 8038
imp 8039 89
all 8040
imp 8041 89
* 1 8038
+ 8043 325
= 17 8044
imp 8045 89
all 8046
imp 8047 89
imp 8048 89
imp 8042 8049
imp 8050 89
imp 8051 89
imp 8037 8052
imp 8053 89
imp 8054 89
imp 250 8055
imp 8056 89
imp 8057 89
all 8058
imp 8059 89
imp 8060 89
all 8061
imp 8062 89
+ 17 0
= 1 4682
add0 17
law 8066
refl 8064
law 8068
subst 8065 8064 17 8067 8069
subst 8063 17 8064 8070 1857
subst 8013 5 59 8034 8071
intro 8072
gen 8073
mp 7975 7976 8074
= 5 2744
imp 8076 89
imp 2047 8077
imp 8078 89
imp 8079 89
all 8080
= 179 2342
imp 8082 89
all 8083
imp 8084 89
imp 8085 1814
all 8086
all 8087
s 829
* 8089 5
s 8090
= 296 8091
imp 8092 89
all 8093
imp 8094 89
* 1 8091
+ 8096 122
= 17 8097
imp 8098 89
all 8099
imp 8100 89
imp 8101 89
imp 8095 8102
imp 8103 89
imp 8104 89
imp 8088 8105
imp 8106 89
imp 8107 89
imp 250 8108
imp 8109 89
imp 8110 89
all 8111
imp 8112 89
imp 8113 89
all 8114
imp 8115 89
imp 1998 1894
all 8117
all 8118
imp 8119 2017
imp 8120 89
imp 8121 89
imp 250 8122
imp 8123 89
imp 8124 89
all 8125
imp 8126 89
imp 8127 89
all 8128
imp 8129 89
= 5 7005
imp 8131 89
imp 8130 8132
imp 8133 89
imp 8134 89
all 8135
imp 8136 89
imp 8116 8137
imp 1006 1894
all 8139
all 8140
imp 8141 1178
imp 8142 89
imp 8143 89
imp 250 8144
imp 8145 89
imp 8146 89
all 8147
imp 8148 89
imp 8149 89
all 8150
imp 8151 89
* 1 271
= 5 8153
imp 8154 89
imp 5665 8155
imp 8156 89
imp 8157 89
all 8158
imp 8159 89
imp 8152 8160
all 8161
spec 1234 137 1857
spec 8162 5 8163
spec 8138 1 8164
mp 7881 8165 1857
+ 395 2342
= 179 8167
imp 8168 89
all 8169
imp 8170 89
imp 8171 1814
all 8172
all 8173
+ 271 829
s 8175
* 8176 5
s 8177
= 4452 8178
imp 8179 89
all 8180
imp 8181 89
* 1 8178
+ 8183 4450
= 17 8184
imp 8185 89
all 8186
imp 8187 89
imp 8188 89
imp 8182 8189
imp 8190 89
imp 8191 89
imp 8174 8192
imp 8193 89
imp 8194 89
imp 250 8195
imp 8196 89
imp 8197 89
all 8198
imp 8199 89
imp 8200 89
all 8201
imp 8202 89
+ 1798 7717
= 179 8204
imp 8205 89
all 8206
imp 8207 89
imp 8208 1894
all 8209
all 8210
s 7882
* 8212 5
s 8213
= 296 8214
imp 8215 89
all 8216
imp 8217 89
* 1 8214
+ 8219 122
= 17 8220
imp 8221 89
all 8222
imp 8223 89
imp 8224 89
imp 8218 8225
imp 8226 89
imp 8227 89
imp 8211 8228
imp 8229 89
imp 8230 89
imp 250 8231
imp 8232 89
imp 8233 89
all 8234
imp 8235 89
imp 8236 89
all 8237
imp 8238 89
* 555 325
* 1081 251
= 8241 1
* 122 2744
* 137 1119
= 8244 1083
subst 1713 5 2744 1857 4780
refl 8243
law 8247
subst 8245 2744 5 8246 8248
* 1 1010
= 1 8244
= 8244 1
* 1224 325
spec 2846 325 2848
= 8241 7005
refl 8240
law 8256
subst 8255 555 1224 2854 8257
= 1 8241
spec 2758 325 2864
subst 8259 8240 8243 8260 8257
subst 8252 8240 8253 8258 8261
subst 8252 8253 8250 8254 8262
subst 8251 8243 8250 8263 8248
subst 8242 8253 8250 8254 8258
subst 8242 8250 8243 8264 8265
subst 8242 8243 158 8249 8266
imp 780 1894
all 8268
all 8269
* 2243 395
s 8271
+ 8272 1
= 8273 8038
imp 8274 89
all 8275
imp 8276 89
+ 8043 8271
= 17 8278
imp 8279 89
all 8280
imp 8281 89
imp 8282 89
imp 8277 8283
imp 8284 89
imp 8285 89
imp 8270 8286
imp 8287 89
imp 8288 89
imp 250 8289
imp 8290 89
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
all 8295
imp 8296 89
s 143
+ 137 178
+ 325 122
s 8300
= 8301 1
+ 17 137
+ 51 8303
+ 325 295
= 1 8305
= 8305 1
+ 51 17
+ 137 8308
+ 325 4645
= 8310 1
+ 51 143
+ 51 8300
= 8313 229
spec 7152 17 7153
refl 8312
law 8316
subst 8314 143 8303 8315 8317
+ 325 229
+ 51 3934
= 8319 8320
+ 251 8
+ 5 4042
= 8322 8323
all 8324
spec 34 137 1857
spec 8325 51 8326
spec 8321 17 8327
subst 8311 8312 8304 8318 8328
= 8305 3934
= 295 1
+ 17 51
+ 1 122
= 123 8333
spec 15 17 1857
spec 8334 51 8335
= 1 4674
= 4674 1
s 8064
= 4683 203
refl 8339
law 8341
subst 8340 8064 17 8067 8342
addS 17 0
law 8344
subst 8338 8339 178 8343 8345
refl 8332
law 8347
subst 8337 8332 178 8346 8348
subst 8331 8332 8308 8336 8349
refl 8299
law 8351
subst 8330 178 8308 8350 8352
subst 8307 8309 8304 8329 8353
subst 8306 8299 8304 8354 8352
+ 8303 51
+ 122 325
+ 8357 51
= 8358 1
+ 17 4647
+ 122 229
+ 51 123
= 8361 8362
+ 137 8
+ 5 138
= 8364 8365
all 8366
spec 34 17 1857
spec 8367 51 8368
spec 8363 137 8369
+ 17 4679
+ 325 51
+ 122 8372
= 8373 123
spec 7152 51 7153
refl 8371
law 8376
subst 8374 4679 4647 8375 8377
+ 8357 1
+ 122 3934
= 8379 8380
+ 137 5
+ 8382 1
= 8383 8364
all 8384
spec 23 17 1857
spec 8385 137 8386
spec 8381 51 8387
subst 8359 8371 8360 8378 8388
subst 8359 8360 8304 8370 8389
s 8303
= 1 8358
+ 8303 0
s 8393
+ 8357 0
s 8395
= 8396 203
add0 8303
law 8398
refl 8394
law 8400
subst 8397 8393 8303 8399 8401
addS 8303 0
law 8403
subst 8359 8394 8391 8402 8404
refl 8356
law 8406
subst 8392 8356 8391 8405 8407
= 8301 203
refl 8298
law 8410
subst 8409 143 8303 8315 8411
subst 8302 8391 8356 8408 8412
subst 8302 8356 8304 8390 8413
subst 8302 8304 8299 8355 8414
+ 395 271
= 179 8416
imp 8417 89
all 8418
imp 8419 89
imp 8420 1814
all 8421
all 8422
+ 271 325
s 8424
* 8425 5
s 8426
= 6400 8427
imp 8428 89
all 8429
imp 8430 89
* 1 8427
+ 8432 2516
= 17 8433
imp 8434 89
all 8435
imp 8436 89
imp 8437 89
imp 8431 8438
imp 8439 89
imp 8440 89
imp 8423 8441
imp 8442 89
imp 8443 89
imp 250 8444
imp 8445 89
imp 8446 89
all 8447
imp 8448 89
imp 8449 89
all 8450
imp 8451 89
+ 1798 343
= 179 8453
imp 8454 89
all 8455
imp 8456 89
imp 8457 1894
all 8458
all 8459
s 1266
* 8461 5
s 8462
= 296 8463
imp 8464 89
all 8465
imp 8466 89
* 1 8463
+ 8468 122
= 17 8469
imp 8470 89
all 8471
imp 8472 89
imp 8473 89
imp 8467 8474
imp 8475 89
imp 8476 89
imp 8460 8477
imp 8478 89
imp 8479 89
imp 250 8480
imp 8481 89
imp 8482 89
all 8483
imp 8484 89
imp 8485 89
all 8486
imp 8487 89
s 8453
= 179 8489
imp 8490 89
all 8491
imp 8492 89
imp 8493 1894
all 8494
all 8495
* 122 395
s 8497
+ 8498 1
s 8461
* 8500 5
s 8501
= 8499 8502
imp 8503 89
all 8504
imp 8505 89
* 1 8502
+ 8507 8497
= 17 8508
imp 8509 89
all 8510
imp 8511 89
imp 8512 89
imp 8506 8513
imp 8514 89
imp 8515 89
imp 8496 8516
imp 8517 89
imp 8518 89
imp 250 8519
imp 8520 89
imp 8521 89
all 8522
imp 8523 89
imp 8524 89
all 8525
imp 8526 89
imp 8488 8527
imp 1006 2095
all 8529
all 8530
* 122 1798
s 8532
+ 8533 1
= 8534 1015
imp 8535 89
all 8536
imp 8537 89
+ 1020 8532
= 17 8539
imp 8540 89
all 8541
imp 8542 89
imp 8543 89
imp 8538 8544
imp 8545 89
imp 8546 89
imp 8531 8547
imp 8548 89
imp 8549 89
imp 250 8550
imp 8551 89
imp 8552 89
all 8553
imp 8554 89
imp 8555 89
all 8556
imp 8557 89
imp 2109 8558
all 8559
spec 1043 325 1857
spec 8560 143 8561
spec 8528 555 8562
= 7659 8463
imp 8564 89
all 8565
imp 8566 89
+ 8468 7657
= 17 8568
imp 8569 89
all 8570
imp 8571 89
imp 8572 89
imp 8567 8573
imp 8574 89
imp 8575 89
imp 8460 8576
imp 8577 89
imp 8578 89
imp 250 8579
imp 8580 89
imp 8581 89
all 8582
imp 8583 89
imp 8584 89
all 8585
imp 8586 89
imp 8130 8587
spec 8588 1 1857
mp 2047 8589 1857
mp 8452 8563 8590
subst 8297 8298 8299 8415 8591
subst 8239 8240 158 8267 8592
intro 8593
mp 8076 1857 1857
intro 8595
intro 8596
mp 8078 1857 8597
intro 8598
dne 8599
mp 8076 8594 8600
intro 8601
mp 2047 1857 1857
intro 8603
intro 8604
mp 8078 1857 8605
intro 8606
dne 8607
mp 2047 8602 8608
intro 8609
mp 8079 8610 1857
mp 8203 1857 8611
intro 8612
gen 8613
mp 8081 8166 8614
intro 8615
dne 8616
intro 8617
gen 8618
intro 8619
gen 8620
mp 7922 8075 8621
intro 8622
gen 8623
gen 8624
gen 8625
mp 1312 7867 8626
intro 8627
imp 8085 359
all 8629
all 8630
= 828 8091
imp 8632 89
all 8633
imp 8634 89
+ 8096 137
= 17 8636
imp 8637 89
all 8638
imp 8639 89
imp 8640 89
imp 8635 8641
imp 8642 89
imp 8643 89
imp 8631 8644
imp 8645 89
imp 8646 89
imp 250 8647
imp 8648 89
imp 8649 89
all 8650
imp 8651 89
imp 8652 89
all 8653
imp 8654 89
imp 8631 8105
imp 8656 89
imp 8657 89
imp 250 8658
imp 8659 89
imp 8660 89
all 8661
imp 8662 89
imp 8663 89
all 8664
imp 8665 89
imp 8666 114
imp 8655 8667
all 8668
all 8669
imp 1263 8670
all 8671
= 828 237
imp 8673 89
all 8674
imp 8675 89
+ 242 137
= 17 8677
imp 8678 89
all 8679
imp 8680 89
imp 8681 89
imp 8676 8682
imp 8683 89
imp 8684 89
imp 5990 8685
imp 8686 89
imp 8687 89
imp 250 8688
imp 8689 89
imp 8690 89
all 8691
imp 8692 89
imp 8693 89
all 8694
imp 8695 89
imp 6001 114
imp 8696 8697
all 8698
all 8699
ind 1263
imp 7936 1162
spec 1164 17 1857
spec 8702 1 8703
mp 6001 8704 1857
subst 1500 1 51 8705 2222
spec 8702 5 8703
mp 8696 8707 1857
subst 2179 51 1 8706 8708
intro 8709
intro 8710
gen 8711
gen 8712
mp 8700 8701 8713
= 17 2836
imp 8715 89
imp 2028 8716
imp 8717 89
imp 8718 89
all 8719
= 179 7717
imp 8721 89
all 8722
imp 8723 89
imp 8724 411
all 8725
all 8726
s 1002
* 8728 5
s 8729
= 296 8730
imp 8731 89
all 8732
imp 8733 89
* 1 8730
+ 8735 122
= 17 8736
imp 8737 89
all 8738
imp 8739 89
imp 8740 89
imp 8734 8741
imp 8742 89
imp 8743 89
imp 8727 8744
imp 8745 89
imp 8746 89
imp 250 8747
imp 8748 89
imp 8749 89
all 8750
imp 8751 89
imp 8752 89
all 8753
imp 8754 89
imp 5748 8077
imp 8756 89
imp 8757 89
all 8758
imp 8759 89
imp 8755 8760
imp 1006 1814
all 8762
all 8763
imp 8764 1178
imp 8765 89
imp 8766 89
imp 250 8767
imp 8768 89
imp 8769 89
all 8770
imp 8771 89
imp 8772 89
all 8773
imp 8774 89
imp 2073 8132
imp 8776 89
imp 8777 89
all 8778
imp 8779 89
imp 8775 8780
all 8781
spec 1234 122 1857
spec 8782 17 8783
spec 8761 5 8784
mp 8655 8785 1857
= 17 2744
imp 8787 89
imp 5748 8788
imp 8789 89
imp 8790 89
all 8791
= 828 8730
imp 8793 89
all 8794
imp 8795 89
+ 8735 137
= 17 8797
imp 8798 89
all 8799
imp 8800 89
imp 8801 89
imp 8796 8802
imp 8803 89
imp 8804 89
imp 8727 8805
imp 8806 89
imp 8807 89
imp 250 8808
imp 8809 89
imp 8810 89
all 8811
imp 8812 89
imp 8813 89
all 8814
imp 8815 89
s 395
= 179 8817
imp 8818 89
all 8819
imp 8820 89
imp 8821 1814
all 8822
all 8823
s 2342
* 8825 5
s 8826
= 296 8827
imp 8828 89
all 8829
imp 8830 89
* 1 8827
+ 8832 122
= 17 8833
imp 8834 89
all 8835
imp 8836 89
imp 8837 89
imp 8831 8838
imp 8839 89
imp 8840 89
imp 8824 8841
imp 8842 89
imp 8843 89
imp 250 8844
imp 8845 89
imp 8846 89
all 8847
imp 8848 89
imp 8849 89
all 8850
imp 8851 89
imp 7744 8132
imp 8853 89
imp 8854 89
all 8855
imp 8856 89
imp 8852 8857
spec 8162 122 8163
spec 8858 5 8859
mp 8816 8860 1857
= 122 17
= 137 1
= 7115 1
mp 8787 1857 1857
intro 8865
intro 8866
mp 8789 1857 8867
intro 8868
dne 8869
subst 1776 17 2744 8870 3063
= 7115 7005
= 828 2344
imp 8873 89
all 8874
imp 8875 89
+ 2349 137
= 17 8877
imp 8878 89
all 8879
imp 8880 89
imp 8881 89
imp 8876 8882
imp 8883 89
imp 8884 89
imp 5737 8885
imp 8886 89
imp 8887 89
imp 250 8888
imp 8889 89
imp 8890 89
all 8891
imp 8892 89
imp 8893 89
all 8894
imp 8895 89
= 3582 7719
imp 8897 89
all 8898
imp 8899 89
+ 7724 325
= 17 8901
imp 8902 89
all 8903
imp 8904 89
imp 8905 89
imp 8900 8906
imp 8907 89
imp 8908 89
imp 7716 8909
imp 8910 89
imp 8911 89
imp 250 8912
imp 8913 89
imp 8914 89
all 8915
imp 8916 89
imp 8917 89
all 8918
imp 8919 89
imp 7744 2179
imp 8920 8921
= 179 1878
imp 8923 89
all 8924
imp 8925 89
imp 8926 2095
all 8927
all 8928
* 8817 5
s 8930
= 828 8931
imp 8932 89
all 8933
imp 8934 89
* 1 8931
+ 8936 137
= 17 8937
imp 8938 89
all 8939
imp 8940 89
imp 8941 89
imp 8935 8942
imp 8943 89
imp 8944 89
imp 8929 8945
imp 8946 89
imp 8947 89
imp 250 8948
imp 8949 89
imp 8950 89
all 8951
imp 8952 89
imp 8953 89
all 8954
imp 8955 89
= 296 8931
imp 8957 89
all 8958
imp 8959 89
+ 8936 122
= 17 8961
imp 8962 89
all 8963
imp 8964 89
imp 8965 89
imp 8960 8966
imp 8967 89
imp 8968 89
imp 8929 8969
imp 8970 89
imp 8971 89
imp 250 8972
imp 8973 89
imp 8974 89
all 8975
imp 8976 89
imp 8977 89
all 8978
imp 8979 89
imp 8980 114
imp 8956 8981
all 8982
spec 8983 5 1857
spec 8922 1 8984
= 122 511
imp 8986 89
imp 8896 8987
mp 8896 1857 1857
intro 8989
intro 8990
mp 8988 1857 8991
intro 8992
dne 8993
mp 8896 8985 8994
mp 5748 1857 1857
intro 8996
intro 8997
mp 8789 1857 8998
intro 8999
dne 9000
mp 5748 8995 9001
refl 511
law 9003
subst 8872 5 1 9002 9004
subst 8864 2744 17 8871 9005
mp 8986 1857 1857
intro 9007
intro 9008
mp 8988 1857 9009
intro 9010
dne 9011
subst 8863 511 17 9006 9012
mp 8862 1857 9013
intro 9014
gen 9015
mp 8792 8861 9016
intro 9017
dne 9018
mp 37 1857 9019
intro 9020
gen 9021
mp 8720 8786 9022
intro 9023
dne 9024
intro 9025
intro 9026
gen 9027
gen 9028
intro 9029
gen 9030
mp 8672 8714 9031
gen 9032
mp 1265 8628 9033
intro 9034
imp 8720 89
= 122 2744
imp 9037 89
imp 5748 9038
imp 9039 89
imp 9040 89
all 9041
imp 9042 89
s 3657
= 7 9044
imp 9045 89
all 9046
imp 9047 89
* 1 9044
+ 9049 5
= 122 9050
imp 9051 89
all 9052
imp 9053 89
imp 9054 89
imp 9048 9055
imp 9056 89
imp 9057 89
all 9058
= 325 263
imp 9060 89
all 9061
imp 9062 89
imp 9063 89
imp 261 9064
imp 9065 89
imp 9066 89
all 9067
imp 9068 89
all 9069
spec 615 5 1857
spec 9070 1 9071
spec 613 122 9072
= 137 7005
imp 9074 89
imp 7744 9075
imp 9076 89
imp 9077 89
all 9078
imp 9079 89
spec 9078 1 1857
= 137 243
imp 9082 89
all 9083
imp 9084 89
imp 9085 89
imp 241 9086
imp 9087 89
= 251 263
imp 9089 89
all 9090
imp 9091 89
imp 9092 89
imp 261 9093
imp 9094 89
= 251 403
imp 9096 89
all 9097
imp 9098 89
imp 9099 89
imp 402 9100
imp 9101 89
imp 9095 9102
imp 1998 9103
all 9104
all 9105
= 179 2003
imp 9107 89
all 9108
imp 9109 89
+ 2008 17
= 137 9111
imp 9112 89
all 9113
imp 9114 89
imp 9115 89
imp 9110 9116
imp 9117 89
imp 9118 89
imp 9106 9119
imp 9120 89
imp 9121 89
imp 9088 9122
imp 9123 89
imp 9124 89
all 9125
imp 9126 89
spec 5746 17 1857
= 235 4313
imp 9129 89
all 9130
imp 9131 89
* 1 4313
+ 9133 51
= 122 9134
imp 9135 89
all 9136
imp 9137 89
imp 9138 89
imp 9132 9139
imp 9140 89
* 275 137
s 9142
= 346 9143
imp 9144 89
all 9145
imp 9146 89
* 1 9143
+ 9148 344
= 325 9149
imp 9150 89
all 9151
imp 9152 89
imp 9153 89
imp 9147 9154
imp 9155 89
imp 991 9156
imp 1193 9157
all 9158
all 9159
imp 9160 9058
imp 9161 89
imp 9162 89
imp 9141 9163
imp 9164 89
spec 9125 5 1857
mp 9141 1857 1857
= 296 7717
imp 9168 89
all 9169
imp 9170 89
= 7 657
imp 9172 89
all 9173
imp 9174 89
* 1 657
+ 9176 5
= 251 9177
imp 9178 89
all 9179
imp 9180 89
imp 9181 89
imp 9175 9182
imp 9183 89
* 1608 325
s 9185
= 398 9186
imp 9187 89
all 9188
imp 9189 89
* 1 9186
+ 9191 396
= 251 9192
imp 9193 89
all 9194
imp 9195 89
imp 9196 89
imp 9190 9197
imp 9198 89
imp 9184 9199
imp 9171 9200
* 275 251
s 9202
= 1801 9203
imp 9204 89
all 9205
imp 9206 89
* 1 9203
+ 9208 1799
= 271 9209
imp 9210 89
all 9211
imp 9212 89
imp 9213 89
imp 9207 9214
imp 9215 89
imp 795 9216
imp 8821 9217
all 9218
spec 9219 5 1857
spec 9201 1 9220
+ 271 1
= 9222 2342
imp 9223 89
all 9224
imp 9225 89
= 296 343
imp 9227 89
all 9228
imp 9229 89
+ 343 1
= 9231 5
imp 9232 89
all 9233
imp 9234 89
imp 9235 2178
imp 9230 9236
spec 2204 251 2205
spec 9237 1002 9238
mp 1193 9239 1857
spec 112 251 1857
mp 9226 9240 9241
mp 8085 9221 9242
mp 991 9243 1857
intro 9244
intro 9245
gen 9246
gen 9247
mp 9160 1857 9248
mp 9057 9249 1857
intro 9250
mp 9162 9167 9251
intro 9252
mp 9165 9166 9253
intro 9254
mp 9127 9128 9255
intro 9256
mp 5748 1857 9257
* 8089 17
s 9259
= 1121 9260
imp 9261 89
all 9262
imp 9263 89
* 1 9260
+ 9265 1119
= 122 9266
imp 9267 89
all 9268
imp 9269 89
imp 9270 89
imp 9264 9271
imp 9272 89
= 828 9260
imp 9274 89
all 9275
imp 9276 89
+ 9265 137
= 122 9278
imp 9279 89
all 9280
imp 9281 89
imp 9282 89
imp 9277 9283
imp 9284 89
* 8728 122
s 9286
= 3582 9287
imp 9288 89
all 9289
imp 9290 89
* 1 9287
+ 9292 325
= 137 9293
imp 9294 89
all 9295
imp 9296 89
imp 9297 89
imp 9291 9298
imp 9299 89
= 7 9287
imp 9301 89
all 9302
imp 9303 89
+ 9292 5
= 137 9305
imp 9306 89
all 9307
imp 9308 89
imp 9309 89
imp 9304 9310
imp 9311 89
imp 9312 8863
imp 9300 9313
* 8825 137
s 9315
= 179 9316
imp 9317 89
all 9318
imp 9319 89
* 1 9316
+ 9321 17
= 325 9322
imp 9323 89
all 9324
imp 9325 89
imp 9326 89
imp 9320 9327
imp 9328 89
= 7 9316
imp 9330 89
all 9331
imp 9332 89
+ 9321 5
= 325 9334
imp 9335 89
all 9336
imp 9337 89
imp 9338 89
imp 9333 9339
imp 9340 89
imp 9341 114
imp 9329 9342
all 9343
= 179 657
imp 9345 89
all 9346
imp 9347 89
+ 9176 17
= 251 9349
imp 9350 89
all 9351
imp 9352 89
imp 9353 89
imp 9348 9354
imp 9355 89
imp 9184 114
imp 9356 9357
all 9358
all 9359
= 271 731
imp 9361 89
all 9362
imp 9363 89
imp 9364 89
imp 729 9365
imp 9366 89
= 271 882
imp 9368 89
all 9369
imp 9370 89
imp 9371 89
imp 881 9372
imp 9373 89
imp 9374 114
imp 9367 9375
all 9376
all 9377
all 9378
spec 895 17 1857
spec 9379 5 9380
spec 9360 297 9381
spec 9344 122 9382
spec 9314 2744 9383
mp 9285 9384 1857
= 3582 829
imp 9386 89
all 9387
imp 9388 89
= 3599 1002
imp 9390 89
all 9391
imp 9392 89
* 1002 122
s 9394
= 7 9395
imp 9396 89
all 9397
imp 9398 89
* 1 9395
+ 9400 5
= 137 9401
imp 9402 89
all 9403
imp 9404 89
imp 9405 89
imp 9399 9406
imp 9407 89
= 274 9287
imp 9409 89
all 9410
imp 9411 89
+ 9292 272
= 137 9413
imp 9414 89
all 9415
imp 9416 89
imp 9417 89
imp 9412 9418
imp 9419 89
imp 9408 9420
imp 9393 9421
imp 8085 9157
all 9423
spec 9424 137 1857
spec 9422 1 9425
spec 102 297 1857
mp 9389 9426 9427
mp 9057 9428 1857
mp 9273 9385 9429
mp 9037 9258 9430
intro 9431
mp 9040 9081 9432
intro 9433
mp 9080 1857 9434
intro 9435
gen 9436
mp 9059 9073 9437
intro 9438
dne 9439
intro 9440
mp 1177 1857 1857
intro 9442
intro 9443
mp 1179 1857 9444
intro 9445
dne 9446
mp 1177 9441 9447
intro 9448
mp 1009 1857 1857
intro 9450
intro 9451
mp 1179 1857 9452
intro 9453
dne 9454
mp 1009 9449 9455
intro 9456
mp 1180 1857 1857
intro 9458
intro 9459
mp 1182 1857 9460
intro 9461
dne 9462
mp 1180 9457 9463
intro 9464
mp 250 1857 1857
intro 9466
intro 9467
mp 1182 1857 9468
intro 9469
dne 9470
mp 250 9465 9471
intro 9472
mp 1183 9473 1857
mp 9043 1857 9474
intro 9475
gen 9476
mp 1185 1857 9477
intro 9478
dne 9479
mp 9036 1857 9480
intro 9481
gen 9482
mp 1188 1857 9483
intro 9484
dne 9485
intro 9486
gen 9487
gen 9488
gen 9489
mp 1235 9035 9490
intro 9491
= 828 4313
imp 9493 89
all 9494
imp 9495 89
+ 9133 137
= 122 9497
imp 9498 89
all 9499
imp 9500 89
imp 9501 89
imp 9496 9502
imp 9503 89
= 7 4313
imp 9505 89
all 9506
imp 9507 89
+ 9133 5
= 122 9509
imp 9510 89
all 9511
imp 9512 89
imp 9513 89
imp 9508 9514
imp 9515 89
= 122 1
imp 9516 9517
imp 9504 9518
= 179 4374
imp 9520 89
all 9521
imp 9522 89
* 1 4374
+ 9524 17
= 137 9525
imp 9526 89
all 9527
imp 9528 89
imp 9529 89
imp 9523 9530
imp 9531 89
= 7 4374
imp 9533 89
all 9534
imp 9535 89
+ 9524 5
= 137 9537
imp 9538 89
all 9539
imp 9540 89
imp 9541 89
imp 9536 9542
imp 9543 89
imp 9544 114
imp 9532 9545
all 9546
= 251 731
imp 9548 89
all 9549
imp 9550 89
imp 9551 89
imp 729 9552
imp 9553 89
= 251 882
imp 9555 89
all 9556
imp 9557 89
imp 9558 89
imp 881 9559
imp 9560 89
imp 9561 114
imp 9554 9562
all 9563
all 9564
all 9565
spec 895 5 1857
spec 9566 1 9567
spec 893 0 9568
spec 9547 17 9569
spec 9519 51 9570
mp 1149 9571 1857
mp 250 9572 1857
intro 9573
mp 1149 1857 1857
intro 9575
intro 9576
mp 1151 1857 9577
intro 9578
dne 9579
mp 1149 9574 9580
intro 9581
mp 1137 1857 1857
intro 9583
intro 9584
mp 1151 1857 9585
intro 9586
dne 9587
mp 1137 9582 9588
intro 9589
mp 1152 1857 1857
intro 9591
intro 9592
mp 1154 1857 9593
intro 9594
dne 9595
mp 1152 9590 9596
intro 9597
mp 1154 1857 9468
intro 9599
dne 9600
mp 250 9598 9601
intro 9602
mp 1155 9603 1857
mp 4768 1857 9604
intro 9605
gen 9606
mp 1157 1857 9607
intro 9608
dne 9609
mp 1627 1857 9610
intro 9611
gen 9612
mp 1160 1857 9613
intro 9614
dne 9615
intro 9616
gen 9617
gen 9618
mp 1165 9492 9619
intro 9620
+ 1274 6965
= 9622 6744
imp 9623 89
all 9624
imp 9625 89
spec 6758 69 1857
+ 156 5198
+ 626 5209
= 9628 9629
spec 9624 70 1857
= 9622 1
* 1050 17
* 6978 122
= 9634 1
* 1051 17
* 6982 122
= 9637 1
+ 2820 6987
= 1 9639
= 9639 1
+ 1 6987
= 9639 9642
spec 2837 17 2838
refl 9629
law 9645
subst 9643 626 1379 9644 9646
subst 9641 6973 6991 7045 9647
subst 9641 6991 6986 6996 9648
subst 9640 9629 6986 9649 9646
* 7048 17
* 7050 122
= 9652 1
+ 7012 626
* 1119 122
+ 9655 2820
= 9656 1
+ 6985 626
* 122 251
* 5 9659
+ 9660 2820
+ 9660 1
= 9661 9662
refl 9658
law 9664
subst 9663 626 1379 9644 9665
+ 1 2820
= 9656 9667
= 9655 1
subst 9669 7002 6985 7011 7017
refl 9654
law 9671
subst 9668 7012 6985 9670 9672
subst 9657 9658 6986 9666 9673
* 7050 1
+ 7013 1083
= 9675 9676
* 17 271
+ 9678 5
* 9679 1
* 9678 1
+ 9681 59
= 9680 9682
all 9683
spec 80 2744 1857
spec 9684 122 9685
spec 9677 17 9686
subst 9653 9654 6986 9674 9687
= 9637 1224
refl 9636
law 9690
subst 9689 1051 7048 7099 9691
subst 9638 9651 6986 9688 9692
subst 9638 6986 9629 9650 9693
= 9634 1224
refl 9633
law 9696
subst 9695 1050 1051 1857 9697
subst 9635 9636 9629 9694 9698
= 1 9634
* 7113 17
* 7116 122
= 9702 1
+ 7180 156
* 7115 122
+ 9705 1274
= 9706 1
+ 7110 156
* 17 9659
+ 9709 1274
+ 9709 1
= 9710 9711
spec 2767 17 2768
refl 9708
law 9714
subst 9712 156 1377 9713 9715
+ 1 1274
= 9706 9717
= 9705 1
subst 9719 7174 7110 7179 7185
refl 9704
law 9721
subst 9718 7180 7110 9720 9722
subst 9707 9708 7111 9716 9723
* 7116 1
+ 7181 328
= 9725 9726
* 122 271
+ 9728 5
* 9729 1
* 9728 1
+ 9731 59
= 9730 9732
all 9733
spec 80 511 1857
spec 9734 137 9735
spec 9727 17 9736
subst 9703 9704 7111 9724 9737
subst 9695 1050 7113 7160 9697
subst 9635 9701 7111 9738 9739
subst 9700 9633 7111 9740 9697
+ 1 6965
= 9622 9742
refl 9628
law 9744
subst 9743 156 1377 9713 9745
subst 9632 6972 7164 7209 9746
subst 9632 7164 7111 7168 9747
subst 9632 7111 9633 9741 9748
subst 9632 9633 9629 9699 9749
mp 9630 9631 9750
intro 9751
mp 9626 9627 9752
intro 9753
mp 6760 1857 9754
intro 9755
gen 9756
mp 1054 1857 9757
intro 9758
dne 9759
mp 6751 1857 9760
intro 9761
gen 9762
mp 1057 1857 9763
intro 9764
dne 9765
intro 9766
gen 9767
gen 9768
gen 9769
gen 9770
mp 1118 9621 9771
intro 9772
+ 137 328
= 1059 9774
imp 9775 89
all 9776
imp 9777 89
imp 9778 89
all 9779
imp 9780 89
+ 325 376
= 6982 9782
imp 9783 89
all 9784
imp 9785 89
imp 9786 89
all 9787
imp 9788 89
spec 9787 1 1857
= 1084 1082
spec 9776 5 1857
+ 137 2476
= 1 9793
refl 1082
law 9795
subst 9794 1082 1084 1857 9796
mp 9791 9792 9797
intro 9798
mp 9778 9790 9799
intro 9800
mp 9789 1857 9801
intro 9802
gen 9803
mp 1087 1857 9804
intro 9805
dne 9806
mp 9781 1857 9807
intro 9808
gen 9809
mp 1090 1857 9810
intro 9811
dne 9812
intro 9813
gen 9814
gen 9815
gen 9816
mp 1104 9773 9817
intro 9818
+ 122 376
= 1393 9820
imp 9821 89
all 9822
imp 9823 89
imp 9824 89
all 9825
imp 9826 89
+ 137 428
= 6822 9828
imp 9829 89
all 9830
imp 9831 89
imp 9832 89
all 9833
imp 9834 89
+ 325 426
= 9836 9828
imp 9837 89
all 9838
imp 9839 89
imp 9840 89
all 9841
+ 325 1831
= 6841 9843
imp 9844 89
all 9845
imp 9846 89
imp 9847 89
all 9848
imp 9849 89
+ 343 1909
+ 251 1911
= 9851 9852
imp 9853 89
all 9854
imp 9855 89
imp 9856 89
all 9857
imp 9858 89
* 343 143
+ 271 9860
= 9861 9843
imp 9862 89
all 9863
imp 9864 89
spec 9857 145 1857
* 271 145
+ 251 9867
* 271 25
+ 137 9869
= 9868 9870
spec 9863 25 1857
= 9861 1
+ 251 7657
+ 9874 426
+ 271 2301
* 343 17
+ 9876 9877
= 9878 1
+ 325 6849
+ 9880 426
* 343 122
+ 251 9882
+ 9883 9877
= 9884 1
+ 9836 6849
+ 251 9877
+ 9887 9882
= 9888 1
+ 9828 6849
+ 6898 9882
= 9891 1
+ 9678 137
+ 8153 9893
* 343 145
+ 325 9895
= 1 9896
= 9896 1
+ 8153 9678
+ 137 9899
* 122 343
+ 344 9901
+ 325 9902
= 9903 1
+ 137 9678
+ 8153 9905
+ 325 9901
+ 344 9907
+ 344 1
= 9908 9909
spec 7152 9678 7153
refl 9906
law 9912
subst 9910 9905 9893 9911 9913
+ 325 9909
+ 344 3934
= 9915 9916
spec 8325 8153 8326
spec 9917 9678 9918
subst 9904 9906 9894 9914 9919
= 9896 3934
= 9895 1
* 271 42
+ 5 122
* 343 9924
= 9925 1
+ 428 6849
+ 1829 9882
= 9928 1
+ 8153 6849
+ 344 9882
= 9931 9909
* 1 343
= 1831 9933
spec 66 271 1857
spec 9934 17 9935
refl 9930
law 9937
subst 9932 6849 9678 9936 9938
+ 1 9882
= 9928 9940
spec 9934 1 9935
refl 9927
law 9943
subst 9941 428 8153 9942 9944
subst 9929 9930 9899 9939 9945
* 343 8
+ 1829 1831
= 9947 9948
* 395 8
+ 1909 1911
= 9950 9951
all 9952
spec 74 271 1857
spec 9953 1 9954
spec 9949 17 9955
subst 9926 9927 9899 9946 9956
= 9895 1831
spec 8334 1 8335
refl 9869
law 9960
subst 9958 25 42 9959 9961
subst 9922 9923 9899 9957 9962
refl 9870
law 9964
subst 9921 9869 9899 9963 9965
subst 9898 9900 9894 9920 9966
subst 9897 9870 9894 9967 9965
+ 8153 137
+ 9969 9678
+ 344 325
+ 9971 9901
= 9972 1
+ 9971 1
= 9974 9916
* 17 395
+ 9976 5
+ 9977 1
+ 9976 8
= 9978 9979
all 9980
spec 23 8153 1857
spec 9981 137 9982
spec 9975 9678 9983
subst 9973 9906 9894 9914 9984
+ 9969 6849
+ 9971 9882
= 9987 9974
refl 9986
law 9989
subst 9988 6849 9678 9936 9990
= 9891 9940
= 6898 1
+ 137 8153
spec 7152 8153 7153
= 6898 3934
refl 9828
law 9997
subst 9996 428 8153 9942 9998
subst 9993 9994 9969 9995 9999
refl 9890
law 10001
subst 9992 9828 9969 10000 10002
subst 9892 9986 9970 9991 10003
subst 9892 9970 9894 9985 10004
subst 9892 9894 9870 9968 10005
= 9888 9940
refl 9886
law 10008
subst 10007 9836 9828 1857 10009
subst 9889 9890 9870 10006 10010
+ 9678 325
+ 272 10012
= 1 9888
+ 272 325
+ 10015 9678
* 17 343
+ 10017 251
+ 10018 9901
= 10019 1
+ 325 9678
+ 272 10021
+ 251 9901
+ 10017 10023
+ 10017 1
= 10024 10025
+ 1 251
= 4042 10027
spec 15 325 1857
spec 10028 9678 10029
refl 10022
law 10031
subst 10026 10021 10012 10030 10032
+ 10018 1
+ 10017 4042
= 10034 10035
+ 8497 5
+ 10037 1
+ 8497 8
= 10038 10039
all 10040
spec 23 272 1857
spec 10041 325 10042
spec 10036 9678 10043
subst 10020 10022 10013 10033 10044
+ 10015 6849
+ 10018 9882
= 10047 10034
refl 10046
law 10049
subst 10048 6849 9678 9936 10050
= 9887 1
+ 325 272
spec 10028 272 10029
= 9887 4042
spec 9934 5 9935
refl 9836
law 10057
subst 10055 426 272 10056 10058
subst 10052 10053 10015 10054 10059
subst 10007 9836 10015 10060 10009
subst 9889 10046 10016 10051 10061
subst 9889 10016 10013 10045 10062
subst 10014 9886 10013 10063 10009
+ 10012 272
+ 9901 251
+ 10066 10017
= 10067 1
+ 9678 10015
+ 9901 10025
+ 9901 1
+ 10017 10071
= 10070 10072
* 137 395
+ 10074 8
+ 10074 1
+ 5 10076
= 10075 10077
all 10078
spec 34 9678 1857
spec 10079 272 10080
spec 10073 325 10081
+ 9678 10053
+ 251 10017
+ 9901 10084
= 10085 10071
refl 10083
law 10087
subst 10086 10053 10015 10054 10088
+ 10066 1
+ 9901 4042
= 10090 10091
+ 10074 5
+ 10093 1
= 10094 10075
all 10095
spec 23 9678 1857
spec 10096 325 10097
spec 10092 272 10098
subst 10068 10083 10069 10089 10099
subst 10068 10069 10013 10082 10100
+ 10012 426
+ 10066 9877
= 10103 10090
refl 10102
law 10105
subst 10104 426 272 10056 10106
+ 1 9877
= 9884 10108
= 9883 1
= 9883 4042
refl 9880
law 10112
subst 10111 6849 9678 9936 10113
subst 10110 10021 10012 10030 10114
refl 9881
law 10116
subst 10109 9880 10012 10115 10117
subst 9885 10102 10065 10107 10118
subst 9885 10065 10013 10101 10119
subst 9885 10013 9886 10064 10120
subst 9885 9886 9870 10011 10121
= 9878 10108
refl 9875
law 10124
subst 10123 9874 9880 1857 10125
subst 9879 9881 9870 10122 10126
+ 9728 251
+ 272 10128
= 1 9878
+ 10128 272
* 137 343
+ 10132 271
+ 10133 10017
= 10134 1
+ 272 251
+ 9728 10136
+ 10132 10025
+ 10132 1
+ 10017 10139
= 10138 10140
* 325 395
+ 10142 8
+ 10142 1
+ 5 10144
= 10143 10145
all 10146
spec 34 9728 1857
spec 10147 272 10148
spec 10141 251 10149
+ 251 272
+ 9728 10151
+ 271 10017
+ 10132 10153
= 10154 10139
+ 1 271
= 9222 10156
spec 15 251 1857
spec 10157 272 10158
refl 10152
law 10160
subst 10155 10151 10136 10159 10161
+ 10133 1
+ 10132 9222
= 10163 10164
+ 10142 5
+ 10166 1
= 10167 10143
all 10168
spec 23 9728 1857
spec 10169 251 10170
spec 10165 272 10171
subst 10135 10152 10137 10162 10172
subst 10135 10137 10129 10150 10173
+ 10128 426
+ 10133 9877
= 10176 10163
refl 10175
law 10178
subst 10177 426 272 10056 10179
= 9876 1
+ 251 9728
spec 10157 9728 10158
= 9876 9222
spec 9934 122 9935
refl 9874
law 10186
subst 10184 7657 9728 10185 10187
subst 10181 10182 10128 10183 10188
subst 10123 9874 10128 10189 10125
subst 9879 10175 10131 10180 10190
subst 9879 10131 10129 10174 10191
subst 10130 9875 10129 10192 10125
+ 272 9728
+ 251 10194
+ 10017 10132
+ 271 10196
= 10197 1
+ 272 10182
+ 271 10132
+ 10017 10200
= 10201 10025
refl 10199
law 10203
subst 10202 10182 10128 10183 10204
+ 271 10025
+ 10017 9222
= 10206 10207
+ 343 8
+ 5 9231
= 10209 10210
all 10211
spec 34 251 1857
spec 10212 272 10213
spec 10208 9728 10214
subst 10198 10199 10129 10205 10215
= 9861 9222
= 9860 1
* 271 9924
* 343 8303
= 10220 1
+ 426 7657
+ 9877 2301
= 10223 1
+ 272 7657
+ 10017 2301
= 10226 10025
refl 10225
law 10228
subst 10227 7657 9728 10185 10229
+ 1 2301
= 10223 10231
refl 10222
law 10233
subst 10232 426 272 10056 10234
subst 10224 10225 10194 10230 10235
* 343 25
+ 9877 1831
= 10237 10238
spec 9953 5 9954
spec 10239 122 10240
subst 10221 10222 10194 10236 10241
= 9860 1831
spec 4676 5 4677
refl 9867
law 10245
subst 10243 145 9924 10244 10246
subst 10218 10219 10194 10242 10247
refl 9868
law 10249
subst 10217 9867 10194 10248 10250
subst 9873 10195 10129 10216 10251
subst 9873 10129 9875 10193 10252
subst 9873 9875 9870 10127 10253
mp 9871 9872 10254
intro 10255
mp 9865 9866 10256
intro 10257
mp 9859 1857 10258
intro 10259
gen 10260
mp 9839 1857 10261
intro 10262
dne 10263
mp 9850 1857 10264
intro 10265
gen 10266
mp 9842 1857 10267
intro 10268
dne 10269
mp 9835 1857 10270
intro 10271
gen 10272
mp 1054 1857 10273
intro 10274
dne 10275
mp 9827 1857 10276
intro 10277
gen 10278
mp 1057 1857 10279
intro 10280
dne 10281
intro 10282
intro 10283
gen 10284
gen 10285
gen 10286
gen 10287
mp 1080 9819 10288
intro 10289
imp 1189 89
all 10291
imp 10292 89
imp 1047 10293
all 10294
imp 1161 89
all 10296
imp 10297 89
ind 1047
spec 10296 51 1857
spec 541 1 1857
mp 541 10300 10301
intro 10302
mp 10298 10299 10303
imp 8666 89
all 10305
imp 10306 89
spec 10305 2852 1857
s 9659
+ 10309 1
= 10310 8091
imp 10311 89
all 10312
imp 10313 89
+ 8096 9659
= 17 10315
imp 10316 89
all 10317
imp 10318 89
imp 10319 89
imp 10314 10320
imp 10321 89
imp 10322 89
imp 8631 10323
imp 10324 89
imp 10325 89
imp 250 10326
imp 10327 89
imp 10328 89
all 10329
imp 10330 89
imp 10331 89
all 10332
imp 10333 89
imp 1223 10334
s 9728
+ 10336 1
= 10337 1015
imp 10338 89
all 10339
imp 10340 89
+ 1020 9728
= 17 10342
imp 10343 89
all 10344
imp 10345 89
imp 10346 89
imp 10341 10347
imp 10348 89
imp 10349 89
imp 7870 10350
imp 10351 89
imp 10352 89
imp 250 10353
imp 10354 89
imp 10355 89
all 10356
imp 10357 89
imp 10358 89
all 10359
imp 10360 89
imp 425 10361
all 10362
spec 1043 17 1857
spec 10363 5 10364
spec 10335 1 10365
mp 324 10366 1857
mp 1040 10308 10367
intro 10368
mp 10307 1857 10369
intro 10370
gen 10371
mp 1046 1857 10372
intro 10373
dne 10374
intro 10375
gen 10376
mp 10295 10304 10377
gen 10378
mp 1049 10290 10379
intro 10380
s 6954
+ 10382 1
= 10383 8091
imp 10384 89
all 10385
imp 10386 89
+ 8096 6954
= 17 10388
imp 10389 89
all 10390
imp 10391 89
imp 10392 89
imp 10387 10393
imp 10394 89
imp 10395 89
imp 8631 10396
imp 10397 89
imp 10398 89
imp 250 10399
imp 10400 89
imp 10401 89
all 10402
imp 10403 89
imp 10404 89
all 10405
imp 10406 89
* 325 271
s 10408
+ 10409 1
= 10410 8730
imp 10411 89
all 10412
imp 10413 89
+ 8735 10408
= 17 10415
imp 10416 89
all 10417
imp 10418 89
imp 10419 89
imp 10414 10420
imp 10421 89
imp 10422 89
imp 8727 10423
imp 10424 89
imp 10425 89
imp 250 10426
imp 10427 89
imp 10428 89
all 10429
imp 10430 89
imp 10431 89
all 10432
imp 10433 89
= 7 654
imp 10435 89
all 10436
imp 10437 89
* 1 654
+ 10439 5
= 251 10440
imp 10441 89
all 10442
imp 10443 89
imp 10444 89
imp 10438 10445
imp 10446 89
imp 10447 270
imp 8724 10448
all 10449
all 10450
imp 10451 89
imp 10422 10452
imp 10453 89
imp 10454 89
all 10455
imp 10456 89
imp 10457 89
all 10458
imp 795 270
imp 8821 10460
all 10461
all 10462
imp 10463 89
imp 8840 10464
imp 10465 89
imp 10466 89
all 10467
imp 10468 89
imp 10469 89
all 10470
imp 10471 89
= 395 937
imp 10473 89
all 10474
imp 10475 89
imp 10476 89
imp 935 10477
imp 10478 89
imp 10479 270
imp 255 10480
all 10481
all 10482
imp 10483 89
imp 312 10484
imp 10485 89
imp 10486 89
all 10487
imp 10488 89
imp 10489 89
all 10490
imp 10491 89
all 10492
all 10493
spec 960 5 1857
spec 10494 1 10495
spec 958 295 10496
spec 10472 1377 10497
* 251 343
s 10499
+ 10500 1
= 10501 8827
imp 10502 89
all 10503
imp 10504 89
+ 8832 10499
= 17 10506
imp 10507 89
all 10508
imp 10509 89
imp 10510 89
imp 10505 10511
imp 10512 89
imp 10513 89
imp 8824 10514
imp 10515 89
imp 10516 89
imp 250 10517
imp 10518 89
imp 10519 89
all 10520
imp 10521 89
imp 10522 89
all 10523
imp 10524 89
s 1798
= 179 10526
imp 10527 89
all 10528
imp 10529 89
imp 10530 1894
all 10531
all 10532
* 271 395
s 10534
+ 10535 1
s 7717
* 10537 5
s 10538
= 10536 10539
imp 10540 89
all 10541
imp 10542 89
* 1 10539
+ 10544 10534
= 17 10545
imp 10546 89
all 10547
imp 10548 89
imp 10549 89
imp 10543 10550
imp 10551 89
imp 10552 89
imp 10533 10553
imp 10554 89
imp 10555 89
imp 250 10556
imp 10557 89
imp 10558 89
all 10559
imp 10560 89
imp 10561 89
all 10562
imp 10563 89
= 122 243
imp 10565 89
all 10566
imp 10567 89
imp 10568 89
imp 241 10569
imp 10570 89
= 325 1806
imp 10572 89
all 10573
imp 10574 89
imp 10575 89
imp 1805 10576
imp 10577 89
imp 9066 10578
imp 8821 10579
all 10580
all 10581
= 122 10506
imp 10583 89
all 10584
imp 10585 89
imp 10586 89
imp 10505 10587
imp 10588 89
imp 10589 89
imp 10582 10590
imp 10591 89
imp 10592 89
imp 10571 10593
imp 10594 89
imp 10595 89
all 10596
imp 10597 89
spec 10562 5 1857
spec 10596 1 1857
= 235 4374
imp 10601 89
all 10602
imp 10603 89
+ 9524 51
= 137 10605
imp 10606 89
all 10607
imp 10608 89
imp 10609 89
imp 10604 10610
imp 10611 89
= 229 1002
imp 10613 89
all 10614
imp 10615 89
= 229 2342
imp 10617 89
all 10618
imp 10619 89
* 51 137
s 10621
= 7 10622
imp 10623 89
all 10624
imp 10625 89
* 1 10622
+ 10627 5
= 325 10628
imp 10629 89
all 10630
imp 10631 89
imp 10632 89
imp 10626 10633
imp 10634 89
imp 10635 9516
imp 10620 10636
spec 10450 0 1857
spec 10637 51 10638
spec 469 325 1857
mp 10616 10639 10640
mp 10612 10641 1857
mp 250 1857 10642
= 5 271
imp 10644 89
* 275 325
s 10646
= 398 10647
imp 10648 89
all 10649
imp 10650 89
* 1 10647
+ 10652 396
= 251 10653
imp 10654 89
all 10655
imp 10656 89
imp 10657 89
imp 10651 10658
imp 10659 89
= 4817 7717
imp 10661 89
all 10662
imp 10663 89
= 1609 8817
imp 10665 89
all 10666
imp 10667 89
* 1608 251
s 10669
= 7 10670
imp 10671 89
all 10672
imp 10673 89
* 1 10670
+ 10675 5
= 271 10676
imp 10677 89
all 10678
imp 10679 89
imp 10680 89
imp 10674 10681
imp 10682 89
* 1608 137
s 10684
= 7 10685
imp 10686 89
all 10687
imp 10688 89
* 1 10685
+ 10690 5
= 325 10691
imp 10692 89
all 10693
imp 10694 89
imp 10695 89
imp 10689 10696
imp 10697 89
imp 10683 10698
imp 10668 10699
imp 944 10447
imp 10530 10701
all 10702
spec 10703 6 1857
spec 10700 9933 10704
= 1609 6
imp 10706 89
all 10707
imp 10708 89
imp 2178 10709
spec 185 6 1857
spec 10710 271 10711
mp 1998 10712 1857
mp 10664 10705 10713
= 296 395
imp 10715 89
all 10716
imp 10717 89
* 295 251
s 10719
= 7 10720
imp 10721 89
all 10722
imp 10723 89
* 1 10720
+ 10725 5
= 271 10726
imp 10727 89
all 10728
imp 10729 89
imp 10730 89
imp 10724 10731
imp 10732 89
= 1801 10670
imp 10734 89
all 10735
imp 10736 89
+ 10675 1799
= 271 10738
imp 10739 89
all 10740
imp 10741 89
imp 10742 89
imp 10737 10743
imp 10744 89
imp 10733 10745
imp 10718 10746
* 275 271
s 10748
= 1881 10749
imp 10750 89
all 10751
imp 10752 89
* 1 10749
+ 10754 1879
= 343 10755
imp 10756 89
all 10757
imp 10758 89
imp 10759 89
imp 10753 10760
imp 10761 89
imp 944 10762
imp 7713 10763
all 10764
spec 10765 5 1857
spec 10747 1 10766
mp 1998 10767 1857
all 10703
s 1878
= 179 10770
imp 10771 89
all 10772
imp 10773 89
imp 10774 977
all 10775
all 10776
= 296 8817
imp 10778 89
all 10779
imp 10780 89
imp 889 10733
imp 10781 10782
imp 10777 10783
s 2079
= 179 10785
imp 10786 89
all 10787
imp 10788 89
* 178 395
s 10790
= 7 10791
imp 10792 89
all 10793
imp 10794 89
* 1 10791
+ 10796 5
= 1798 10797
imp 10798 89
all 10799
imp 10800 89
imp 10801 89
imp 10795 10802
imp 10803 89
imp 10804 944
imp 10789 10805
all 10806
all 10807
imp 10447 944
imp 10530 10809
imp 10808 10810
all 10811
* 178 1798
s 10813
= 7 10814
imp 10815 89
all 10816
imp 10817 89
* 1 10814
+ 10819 5
= 1878 10820
imp 10821 89
all 10822
imp 10823 89
imp 10824 89
imp 10818 10825
imp 10826 89
imp 10827 976
imp 780 10828
all 10829
all 10830
imp 795 976
imp 984 10832
imp 10831 10833
all 10834
all 10835
* 178 1878
s 10837
= 7 10838
imp 10839 89
all 10840
imp 10841 89
* 1 10838
+ 10843 5
= 2079 10844
imp 10845 89
all 10846
imp 10847 89
imp 10848 89
imp 10842 10849
imp 10850 89
= 1798 788
imp 10852 89
all 10853
imp 10854 89
imp 10855 89
imp 786 10856
imp 10857 89
imp 10851 10858
imp 780 10859
all 10860
all 10861
= 343 908
imp 10863 89
all 10864
imp 10865 89
imp 10866 89
imp 906 10867
imp 10868 89
imp 10869 10804
imp 984 10870
imp 10862 10871
all 10872
all 10873
all 10874
* 178 2079
s 10876
= 7 10877
imp 10878 89
all 10879
imp 10880 89
* 1 10877
+ 10882 5
= 2281 10883
imp 10884 89
all 10885
imp 10886 89
imp 10887 89
imp 10881 10888
imp 10889 89
imp 10890 795
imp 780 10891
all 10892
all 10893
imp 991 10827
imp 984 10895
imp 10894 10896
all 10897
all 10898
all 10899
all 10900
= 2394 969
imp 10902 89
all 10903
imp 10904 89
imp 10905 89
imp 967 10906
imp 10907 89
imp 10908 795
imp 780 10909
all 10910
all 10911
= 2079 788
imp 10913 89
all 10914
imp 10915 89
imp 10916 89
imp 786 10917
imp 10918 89
imp 991 10919
imp 984 10920
imp 10912 10921
all 10922
all 10923
all 10924
all 10925
all 10926
spec 1000 325 1857
spec 10927 137 10928
spec 10901 122 10929
spec 10875 17 10930
spec 10836 2342 10931
spec 10812 5 10932
spec 10784 1 10933
mp 10769 10934 1857
mp 8724 10935 1857
mp 270 10936 1857
mp 10447 10768 10937
mp 10660 10714 10938
intro 10939
= 25 343
imp 10941 89
all 10942
imp 10943 89
imp 2180 2178
imp 131 10945
spec 220 5 1857
spec 10946 271 10947
spec 3291 271 3292
mp 8724 10949 1857
mp 10944 10948 10950
mp 10645 10951 1857
mp 1998 10940 10952
mp 410 1857 10953
intro 10954
* 17 1798
s 10956
+ 10957 1
* 4883 137
s 10959
= 10958 10960
imp 10961 89
all 10962
imp 10963 89
* 1 10960
+ 10965 10956
= 325 10966
imp 10967 89
all 10968
imp 10969 89
imp 10970 89
imp 10964 10971
imp 10972 89
subst 1713 5 271 1857 4780
s 8817
* 10975 137
s 10976
= 1801 10977
imp 10978 89
all 10979
imp 10980 89
* 1 10977
+ 10982 1799
= 325 10983
imp 10984 89
all 10985
imp 10986 89
imp 10987 89
imp 10981 10988
imp 10989 89
* 7717 122
s 10991
= 7 10992
imp 10993 89
all 10994
imp 10995 89
* 1 10992
+ 10997 5
= 137 10998
imp 10999 89
all 11000
imp 11001 89
imp 11002 89
imp 10996 11003
imp 11004 89
= 4737 10992
imp 11006 89
all 11007
imp 11008 89
+ 10997 271
= 137 11010
imp 11011 89
all 11012
imp 11013 89
imp 11014 89
imp 11009 11015
imp 11016 89
+ 7717 1
* 8817 137
s 11019
= 11018 11020
imp 11021 89
all 11022
imp 11023 89
* 1 11020
+ 11025 343
= 325 11026
imp 11027 89
all 11028
imp 11029 89
imp 11030 89
imp 11024 11031
imp 11032 89
= 7 11020
imp 11034 89
all 11035
imp 11036 89
+ 11025 5
= 325 11038
imp 11039 89
all 11040
imp 11041 89
imp 11042 89
imp 11037 11043
imp 11044 89
= 271 1
imp 11045 11046
imp 11033 11047
* 10526 325
s 11049
= 179 11050
imp 11051 89
all 11052
imp 11053 89
* 1 11050
+ 11055 17
= 251 11056
imp 11057 89
all 11058
imp 11059 89
imp 11060 89
imp 11054 11061
imp 11062 89
= 7 11050
imp 11064 89
all 11065
imp 11066 89
+ 11055 5
= 251 11068
imp 11069 89
all 11070
imp 11071 89
imp 11072 89
imp 11067 11073
imp 11074 89
imp 11075 114
imp 11063 11076
all 11077
= 179 10720
imp 11079 89
all 11080
imp 11081 89
+ 10725 17
= 271 11083
imp 11084 89
all 11085
imp 11086 89
imp 11087 89
imp 11082 11088
imp 11089 89
imp 10733 114
imp 11090 11091
all 11092
all 11093
= 343 731
imp 11095 89
all 11096
imp 11097 89
imp 11098 89
imp 729 11099
imp 11100 89
= 343 882
imp 11102 89
all 11103
imp 11104 89
imp 11105 89
imp 881 11106
imp 11107 89
imp 11108 114
imp 11101 11109
all 11110
all 11111
all 11112
spec 895 122 1857
spec 11113 17 11114
spec 11094 271 11115
spec 11078 251 11116
spec 11048 1 11117
* 7717 325
s 11119
= 4737 11120
imp 11121 89
all 11122
imp 11123 89
* 1 11120
+ 11125 271
= 251 11126
imp 11127 89
all 11128
imp 11129 89
imp 11130 89
imp 11124 11131
imp 11132 89
= 11018 7717
imp 11134 89
all 11135
imp 11136 89
+ 8817 1
= 11138 8817
imp 11139 89
all 11140
imp 11141 89
* 8817 251
s 11143
= 7 11144
imp 11145 89
all 11146
imp 11147 89
* 1 11144
+ 11149 5
= 271 11150
imp 11151 89
all 11152
imp 11153 89
imp 11154 89
imp 11148 11155
imp 11156 89
imp 11157 11045
imp 11142 11158
spec 10703 271 1857
spec 11159 251 11160
spec 102 2342 1857
mp 11137 11161 11162
mp 11133 11163 1857
mp 11017 11118 11164
= 179 694
imp 11166 89
all 11167
imp 11168 89
* 1 694
+ 11170 17
= 325 11171
imp 11172 89
all 11173
imp 11174 89
imp 11175 89
imp 11169 11176
imp 11177 89
subst 11178 5 271 1857 1857
mp 11005 11165 11179
subst 10990 251 1 11180 1857
subst 10973 271 5 10974 11181
mp 410 1857 11182
intro 11183
mp 10645 10955 11184
intro 11185
dne 11186
intro 11187
intro 11188
gen 11189
gen 11190
mp 8727 1857 11191
mp 10422 11192 1857
intro 11193
mp 10425 10643 11194
intro 11195
mp 10428 10600 11196
intro 11197
mp 10598 10599 11198
intro 11199
intro 11200
mp 10451 1857 1857
intro 11202
intro 11203
mp 10453 1857 11204
intro 11205
dne 11206
mp 10451 11201 11207
intro 11208
mp 10422 1857 1857
intro 11210
intro 11211
mp 10453 1857 11212
intro 11213
dne 11214
mp 10422 11209 11215
intro 11216
mp 10454 11217 1857
mp 10564 1857 11218
intro 11219
gen 11220
mp 10456 1857 11221
intro 11222
dne 11223
mp 10525 1857 11224
intro 11225
gen 11226
mp 10459 10498 11227
intro 11228
dne 11229
intro 11230
mp 312 1857 1857
intro 11232
intro 11233
mp 314 1857 11234
intro 11235
dne 11236
mp 312 11231 11237
intro 11238
mp 294 1857 1857
intro 11240
intro 11241
mp 314 1857 11242
intro 11243
dne 11244
mp 294 11239 11245
intro 11246
mp 315 1857 1857
intro 11248
intro 11249
mp 317 1857 11250
intro 11251
dne 11252
mp 315 11247 11253
intro 11254
mp 317 1857 9468
intro 11256
dne 11257
mp 250 11255 11258
intro 11259
mp 318 11260 1857
mp 10434 1857 11261
intro 11262
gen 11263
mp 320 1857 11264
intro 11265
dne 11266
mp 10407 1857 11267
intro 11268
gen 11269
mp 323 1857 11270
intro 11271
dne 11272
intro 11273
gen 11274
gen 11275
gen 11276
mp 1044 10381 11277
intro 11278
* 295 271
s 11280
= 7 11281
imp 11282 89
all 11283
imp 11284 89
* 1 11281
+ 11286 5
= 343 11287
imp 11288 89
all 11289
imp 11290 89
imp 11291 89
imp 11285 11292
imp 11293 89
imp 11294 89
all 11295
imp 976 89
all 11297
imp 11298 89
= 1798 263
imp 11300 89
all 11301
imp 11302 89
imp 11303 89
imp 261 11304
imp 11305 89
imp 11306 89
all 11307
imp 11308 89
all 11309
spec 615 251 1857
spec 11310 325 11311
spec 11299 5 11312
= 179 11281
imp 11314 89
all 11315
imp 11316 89
+ 11286 17
= 343 11318
imp 11319 89
all 11320
imp 11321 89
imp 11322 89
imp 11317 11323
imp 11324 89
* 297 343
s 11326
= 7 11327
imp 11328 89
all 11329
imp 11330 89
* 1 11327
+ 11332 5
= 395 11333
imp 11334 89
all 11335
imp 11336 89
imp 11337 89
imp 11331 11338
imp 11339 89
* 297 251
s 11341
= 179 11342
imp 11343 89
all 11344
imp 11345 89
* 1 11342
+ 11347 17
= 271 11348
imp 11349 89
all 11350
imp 11351 89
imp 11352 89
imp 11346 11353
imp 11354 89
= 7 11342
imp 11356 89
all 11357
imp 11358 89
+ 11347 5
= 271 11360
imp 11361 89
all 11362
imp 11363 89
imp 11364 89
imp 11359 11365
imp 11366 89
imp 11367 114
imp 11355 11368
* 829 271
s 11370
= 179 11371
imp 11372 89
all 11373
imp 11374 89
* 1 11371
+ 11376 17
= 343 11377
imp 11378 89
all 11379
imp 11380 89
imp 11381 89
imp 11375 11382
imp 11383 89
= 7 11371
imp 11385 89
all 11386
imp 11387 89
+ 11376 5
= 343 11389
imp 11390 89
all 11391
imp 11392 89
imp 11393 89
imp 11388 11394
imp 11395 89
imp 11396 114
imp 11384 11397
all 11398
* 295 343
s 11400
= 179 11401
imp 11402 89
all 11403
imp 11404 89
* 1 11401
+ 11406 17
= 395 11407
imp 11408 89
all 11409
imp 11410 89
imp 11411 89
imp 11405 11412
imp 11413 89
= 7 11401
imp 11415 89
all 11416
imp 11417 89
+ 11406 5
= 395 11419
imp 11420 89
all 11421
imp 11422 89
imp 11423 89
imp 11418 11424
imp 11425 89
imp 11426 114
imp 11414 11427
all 11428
all 11429
= 1798 731
imp 11431 89
all 11432
imp 11433 89
imp 11434 89
imp 729 11435
imp 11436 89
= 1798 882
imp 11438 89
all 11439
imp 11440 89
imp 11441 89
imp 881 11442
imp 11443 89
imp 11444 114
imp 11437 11445
all 11446
all 11447
all 11448
spec 895 325 1857
spec 11449 137 11450
spec 11430 17 11451
spec 11399 1 11452
spec 11369 5 11453
= 828 325
imp 11455 89
all 11456
imp 11457 89
imp 11340 11367
imp 11458 11459
imp 255 10805
all 11461
spec 11462 17 1857
spec 11460 1 11463
mp 2187 11464 1857
mp 11294 11465 1857
mp 9184 11454 11466
mp 9356 11467 1857
subst 11340 1 5 11468 1857
mp 11325 1857 11469
intro 11470
gen 11471
mp 11296 11313 11472
intro 11473
dne 11474
intro 11475
intro 11476
intro 11477
gen 11478
gen 11479
gen 11480
gen 11481
gen 11482
gen 11483
gen 11484
mp 1001 11279 11485
intro 11486
imp 641 582
imp 233 11488
all 11489
+ 325 17
+ 11491 1
= 11492 5
imp 11493 89
all 11494
imp 11495 89
imp 11496 89
imp 11490 11497
imp 11498 89
imp 11499 89
imp 233 11500
imp 11501 89
imp 11502 89
all 11503
+ 251 122
+ 11505 1
= 11506 5
imp 11507 89
all 11508
imp 11509 89
imp 11510 89
imp 585 11511
imp 11512 89
imp 11513 89
imp 233 11514
imp 11515 89
imp 11516 89
all 11517
imp 11518 89
spec 595 123 1857
spec 11519 5 11520
imp 976 270
imp 1193 11522
all 11523
all 11524
imp 11525 89
imp 1247 11526
imp 11527 89
imp 11528 89
all 11529
imp 11530 89
imp 11531 89
all 11532
imp 11533 89
imp 944 915
imp 255 11535
all 11536
all 11537
imp 11538 89
all 11539
= 8 325
imp 11541 89
all 11542
imp 11543 89
imp 11544 582
imp 233 11545
all 11546
= 4042 5
imp 11548 89
all 11549
imp 11550 89
imp 976 915
imp 1193 11552
all 11553
all 11554
imp 11555 89
all 11556
imp 11557 89
imp 11551 11558
imp 11547 11559
imp 233 11560
= 9222 5
imp 11562 89
all 11563
imp 11564 89
imp 10804 915
imp 780 11566
all 11567
all 11568
imp 11569 89
all 11570
imp 11571 89
imp 11565 11572
imp 585 11573
imp 233 11574
all 11575
= 1878 788
imp 11577 89
all 11578
imp 11579 89
imp 11580 89
imp 786 11581
imp 11582 89
imp 11583 915
imp 780 11584
all 11585
all 11586
imp 11587 89
all 11588
imp 11589 89
imp 9235 11590
imp 585 11591
imp 233 11592
all 11593
all 11594
spec 928 137 1857
spec 11595 122 11596
spec 11576 17 11597
spec 11561 1 11598
mp 233 11599 1857
mp 11490 11600 1857
= 3934 11491
imp 11602 89
all 11603
imp 11604 89
= 4042 11505
imp 11606 89
all 11607
imp 11608 89
imp 11510 11551
imp 11609 11610
= 9222 17
imp 11612 89
all 11613
imp 11614 89
imp 118 11565
imp 11615 11616
all 11617
spec 135 137 1857
spec 11618 8382 11619
spec 11611 1 11620
= 8382 8382
spec 11603 5 1857
refl 8382
law 11624
mp 11622 11623 11625
intro 11626
mp 11605 11621 11627
mp 11496 11628 1857
mp 5354 11601 11629
= 3582 2003
imp 11631 89
all 11632
imp 11633 89
+ 2008 325
= 17 11635
imp 11636 89
all 11637
imp 11638 89
imp 11639 89
imp 11634 11640
imp 11641 89
imp 10804 270
imp 1998 11643
all 11644
all 11645
imp 11646 89
imp 11642 11647
imp 11648 89
imp 11649 89
all 11650
imp 11651 89
imp 11652 89
all 11653
imp 11654 89
s 4434
= 828 11656
imp 11657 89
all 11658
imp 11659 89
* 1 11656
+ 11661 137
= 5 11662
imp 11663 89
all 11664
imp 11665 89
imp 11666 89
imp 11660 11667
imp 11668 89
= 137 10440
imp 11670 89
all 11671
imp 11672 89
imp 11673 89
imp 10438 11674
imp 11675 89
= 122 10440
imp 11677 89
all 11678
imp 11679 89
imp 11680 89
imp 10438 11681
imp 11682 89
imp 11676 11683
imp 1193 11684
all 11685
all 11686
imp 11687 89
imp 11669 11688
imp 11689 89
imp 11690 89
all 11691
imp 11544 689
imp 233 11693
all 11694
= 8 251
imp 11696 89
all 11697
imp 11698 89
imp 11699 766
imp 233 11700
all 11701
* 1002 137
s 11703
= 179 11704
imp 11705 89
all 11706
imp 11707 89
* 1 11704
+ 11709 17
= 5 11710
imp 11711 89
all 11712
imp 11713 89
imp 11714 89
imp 11708 11715
imp 11716 89
= 325 788
imp 11718 89
all 11719
imp 11720 89
imp 11721 89
imp 786 11722
imp 11723 89
imp 11724 802
imp 1998 11725
all 11726
all 11727
imp 11728 89
imp 11717 11729
imp 11730 89
imp 11731 89
all 11732
imp 11733 89
imp 578 11734
imp 11702 11735
imp 762 11736
imp 578 645
imp 233 11738
all 11739
= 5 9349
imp 11741 89
all 11742
imp 11743 89
imp 11744 89
imp 9348 11745
imp 11746 89
= 251 937
imp 11748 89
all 11749
imp 11750 89
imp 11751 89
imp 935 11752
imp 11753 89
= 122 937
imp 11755 89
all 11756
imp 11757 89
imp 11758 89
imp 935 11759
imp 11760 89
imp 11754 11761
imp 780 11762
all 11763
all 11764
imp 11765 89
imp 11747 11766
imp 11767 89
imp 11768 89
all 11769
imp 11770 89
imp 641 11771
imp 11740 11772
imp 637 11773
all 11774
spec 818 1 1857
spec 817 5 11776
spec 11775 122 11777
spec 11737 17 11778
mp 546 11779 1857
mp 11695 11780 1857
= 11506 17
imp 11782 89
all 11783
imp 11784 89
= 123 11505
imp 11786 89
all 11787
imp 11788 89
+ 271 137
= 138 11790
imp 11791 89
all 11792
imp 11793 89
+ 11790 1
= 11795 5
imp 11796 89
all 11797
imp 11798 89
imp 11799 900
imp 11794 11800
spec 5357 11491 5358
spec 11801 5 11802
+ 17 325
= 11804 11491
spec 11787 325 1857
spec 8334 325 8335
mp 11805 11806 11807
intro 11808
mp 11789 11803 11809
mp 11785 11810 1857
mp 127 11781 11811
= 3599 2344
imp 11813 89
all 11814
imp 11815 89
+ 2349 251
= 17 11817
imp 11818 89
all 11819
imp 11820 89
imp 11821 89
imp 11816 11822
imp 11823 89
imp 10827 270
imp 2338 11825
all 11826
all 11827
imp 11828 89
imp 11824 11829
imp 11830 89
imp 11831 89
all 11832
imp 11833 89
imp 11834 89
all 11835
imp 11836 89
spec 11835 1 1857
imp 976 11683
imp 1193 11839
all 11840
all 11841
imp 11842 89
imp 11669 11843
imp 11844 89
spec 11650 17 1857
mp 11669 1857 1857
= 325 10726
imp 11848 89
all 11849
imp 11850 89
imp 11851 89
imp 10724 11852
imp 11853 89
= 137 10726
imp 11855 89
all 11856
imp 11857 89
imp 11858 89
imp 10724 11859
imp 11860 89
imp 11854 11861
imp 9230 11862
= 325 937
imp 11864 89
all 11865
imp 11866 89
imp 11867 89
imp 935 11868
imp 11869 89
imp 11754 11870
imp 2338 11871
all 11872
spec 11873 5 1857
spec 11863 1 11874
mp 1193 11875 1857
* 295 395
s 11877
= 7 11878
imp 11879 89
all 11880
imp 11881 89
* 1 11878
+ 11883 5
= 1798 11884
imp 11885 89
all 11886
imp 11887 89
imp 11888 89
imp 11882 11889
imp 11890 89
imp 11891 11854
imp 9230 11892
imp 10827 11754
imp 2338 11894
all 11895
spec 11896 5 1857
spec 11893 1 11897
mp 1193 11898 1857
mp 976 11899 1857
mp 11676 11876 11900
intro 11901
intro 11902
gen 11903
gen 11904
mp 11842 11847 11905
intro 11906
mp 11845 11846 11907
intro 11908
mp 11652 11838 11909
intro 11910
intro 11911
mp 11687 1857 1857
intro 11913
intro 11914
mp 11689 1857 11915
intro 11916
dne 11917
mp 11687 11912 11918
intro 11919
intro 11847
intro 11921
mp 11689 1857 11922
intro 11923
dne 11924
mp 11669 11920 11925
intro 11926
mp 11690 11927 1857
mp 11837 1857 11928
intro 11929
gen 11930
mp 11692 11812 11931
intro 11932
dne 11933
mp 11655 1857 11934
intro 11935
gen 11936
mp 11540 11630 11937
intro 11938
dne 11939
intro 11940
mp 11496 1857 1857
intro 11942
intro 11943
mp 11498 1857 11944
intro 11945
dne 11946
mp 11496 11941 11947
intro 11948
mp 11490 1857 1857
intro 11950
intro 11951
mp 11498 1857 11952
intro 11953
dne 11954
mp 11490 11949 11955
intro 11956
mp 11499 1857 1857
intro 11958
intro 11959
mp 11501 1857 11960
intro 11961
dne 11962
mp 11499 11957 11963
intro 11964
mp 11501 1857 2985
intro 11966
dne 11967
mp 233 11965 11968
intro 11969
mp 11502 11970 1857
mp 11534 1857 11971
intro 11972
gen 11973
mp 11504 11521 11974
intro 11975
dne 11976
gen 11977
gen 11978
gen 11979
gen 11980
mp 961 11487 11981
intro 11982
imp 944 11683
imp 2174 11984
all 11985
all 11986
imp 11987 89
all 11988
imp 11989 89
imp 578 11990
all 11991
spec 11991 5 1857
mp 3912 11993 3958
intro 11994
= 179 297
imp 11996 89
all 11997
imp 11998 89
imp 11999 11984
all 12000
all 12001
imp 12002 89
all 12003
imp 12004 89
imp 492 12005
imp 11991 12006
all 12007
= 2 17
imp 12009 89
all 12010
imp 12011 89
imp 510 916
all 12013
all 12014
imp 12015 89
all 12016
imp 12017 89
imp 12012 12018
ind 11991
= 0 263
imp 12021 89
all 12022
imp 12023 89
imp 12024 89
imp 261 12025
imp 12026 89
imp 10447 12027
imp 510 12028
all 12029
all 12030
spec 12016 0 1857
= 296 0
imp 12033 89
all 12034
imp 12035 89
imp 107 2178
imp 12036 12037
spec 2204 0 2205
spec 12038 5 12039
mp 510 12040 1857
spec 107 5 1857
mp 12012 12041 12042
mp 4241 4242 12043
intro 12044
dne 12045
intro 12046
intro 12047
gen 12048
gen 12049
mp 12031 12032 12050
intro 12051
intro 12052
mp 12019 12020 12053
mp 578 1857 1857
= 179 829
imp 12056 89
all 12057
imp 12058 89
imp 976 802
imp 12059 12060
all 12061
all 12062
imp 12063 89
all 12064
imp 12065 89
imp 10733 89
all 12067
imp 944 89
all 12069
imp 12070 89
= 395 263
imp 12072 89
all 12073
imp 12074 89
imp 12075 89
imp 261 12076
imp 12077 89
imp 12078 89
all 12079
imp 12080 89
all 12081
spec 615 325 1857
spec 12082 137 12083
spec 12071 5 12084
imp 10804 11761
imp 1006 12086
all 12087
all 12088
imp 12089 89
all 12090
imp 12091 89
* 297 325
s 12093
= 179 12094
imp 12095 89
all 12096
imp 12097 89
* 1 12094
+ 12099 17
= 5 12100
imp 12101 89
all 12102
imp 12103 89
imp 12104 89
imp 12098 12105
imp 12106 89
imp 11870 11761
imp 255 12108
all 12109
all 12110
imp 12111 89
imp 12107 12112
imp 12113 89
imp 12114 89
all 12115
imp 11544 2578
imp 233 12117
all 12118
* 829 251
s 12120
= 179 12121
imp 12122 89
all 12123
imp 12124 89
* 1 12121
+ 12126 17
= 5 12127
imp 12128 89
all 12129
imp 12130 89
imp 12131 89
imp 12125 12132
imp 12133 89
= 251 969
imp 12135 89
all 12136
imp 12137 89
imp 12138 89
imp 967 12139
imp 12140 89
= 122 969
imp 12142 89
all 12143
imp 12144 89
imp 12145 89
imp 967 12146
imp 12147 89
imp 12141 12148
imp 1193 12149
all 12150
all 12151
imp 12152 89
imp 12134 12153
imp 12154 89
imp 12155 89
all 12156
imp 12157 89
imp 11544 12158
imp 12119 12159
imp 2595 12160
= 229 251
imp 12162 89
all 12163
imp 12164 89
= 59 271
imp 12166 89
all 12167
imp 12168 89
imp 578 12169
imp 233 12170
all 12171
= 5 11318
imp 12173 89
all 12174
imp 12175 89
imp 12176 89
imp 11317 12177
imp 12178 89
= 271 10797
imp 12180 89
all 12181
imp 12182 89
imp 12183 89
imp 10795 12184
imp 12185 89
= 122 10797
imp 12187 89
all 12188
imp 12189 89
imp 12190 89
imp 10795 12191
imp 12192 89
imp 12186 12193
imp 780 12194
all 12195
all 12196
imp 12197 89
imp 12179 12198
imp 12199 89
imp 12200 89
all 12201
imp 12202 89
imp 11699 12203
imp 12172 12204
imp 12165 12205
all 12206
= 343 788
imp 12208 89
all 12209
imp 12210 89
imp 12211 89
imp 786 12212
imp 12213 89
imp 12214 802
imp 780 12215
all 12216
all 12217
imp 12218 89
imp 776 12219
imp 12220 89
imp 12221 89
all 12222
imp 12223 89
imp 578 12224
imp 769 12225
imp 762 12226
all 12227
all 12228
spec 818 5 1857
spec 12229 122 12230
spec 12207 17 12231
spec 12161 1 12232
mp 637 12233 1857
= 8 271
imp 12235 89
all 12236
imp 12237 89
imp 12238 2578
imp 233 12239
spec 12240 1 1857
mp 233 12241 1857
= 138 251
imp 12243 89
all 12244
imp 12245 89
= 25 325
imp 12247 89
all 12248
imp 12249 89
imp 5354 118
imp 12250 12251
spec 135 1 1857
spec 134 122 12253
spec 12252 325 12254
mp 641 12255 1857
mp 12246 12256 1857
mp 11699 12242 12257
intro 12258
intro 12259
gen 12260
mp 648 12234 12261
= 9222 137
imp 12263 89
all 12264
imp 12265 89
imp 9235 118
imp 10944 12267
spec 134 251 12253
spec 12268 122 12269
* 297 271
s 12271
= 7 12272
imp 12273 89
all 12274
imp 12275 89
* 1 12272
+ 12277 5
= 343 12278
imp 12279 89
all 12280
imp 12281 89
imp 12282 89
imp 12276 12283
imp 12284 89
= 8 343
imp 12286 89
all 12287
imp 12288 89
imp 12285 12289
= 8 395
imp 12291 89
all 12292
imp 12293 89
imp 976 12294
all 12295
= 8 1798
imp 12297 89
all 12298
imp 12299 89
imp 11306 12300
all 12301
all 12302
spec 823 251 1857
spec 12303 325 12304
spec 12296 17 12305
spec 12290 1 12306
mp 10733 12307 1857
mp 12238 12270 12308
mp 12266 12309 1857
mp 641 12262 12310
imp 10827 12148
imp 8085 12312
all 12313
all 12314
imp 12315 89
all 12316
imp 12317 89
spec 12316 1 1857
= 5 325
imp 12320 89
= 296 271
imp 12322 89
all 12323
imp 12324 89
= 251 11419
imp 12326 89
all 12327
imp 12328 89
imp 12329 89
imp 11418 12330
imp 12331 89
= 137 11419
imp 12333 89
all 12334
imp 12335 89
imp 12336 89
imp 11418 12337
imp 12338 89
imp 12332 12339
imp 12325 12340
= 325 10797
imp 12342 89
all 12343
imp 12344 89
imp 12345 89
imp 10795 12346
imp 12347 89
imp 12186 12348
imp 1998 12349
all 12350
spec 12351 5 1857
spec 12341 1 12352
mp 255 12353 1857
* 295 1798
s 12355
= 7 12356
imp 12357 89
all 12358
imp 12359 89
* 1 12356
+ 12361 5
= 1878 12362
imp 12363 89
all 12364
imp 12365 89
imp 12366 89
imp 12360 12367
imp 12368 89
imp 12369 12332
imp 12325 12370
imp 10851 12186
imp 1998 12372
all 12373
spec 12374 5 1857
spec 12371 1 12375
mp 255 12376 1857
mp 10804 12377 1857
mp 11870 12354 12378
intro 12379
= 25 251
imp 12381 89
all 12382
imp 12383 89
spec 10946 325 10947
spec 3291 325 3292
mp 1006 12386 1857
mp 12384 12385 12387
mp 12321 12388 1857
mp 255 12380 12389
mp 11761 1857 12390
intro 12391
* 6 343
s 12393
= 179 12394
imp 12395 89
all 12396
imp 12397 89
* 1 12394
+ 12399 17
= 137 12400
imp 12401 89
all 12402
imp 12403 89
imp 12404 89
imp 12398 12405
imp 12406 89
subst 1713 5 325 1857 4780
* 1002 395
s 12409
= 7 12410
imp 12411 89
all 12412
imp 12413 89
* 1 12410
+ 12415 5
= 1798 12416
imp 12417 89
all 12418
imp 12419 89
imp 12420 89
imp 12414 12421
imp 12422 89
* 2342 343
s 12424
= 7 12425
imp 12426 89
all 12427
imp 12428 89
* 1 12425
+ 12430 5
= 137 12431
imp 12432 89
all 12433
imp 12434 89
imp 12435 89
imp 12429 12436
imp 12437 89
= 828 12410
imp 12439 89
all 12440
imp 12441 89
+ 12415 137
= 1798 12443
imp 12444 89
all 12445
imp 12446 89
imp 12447 89
imp 12442 12448
imp 12449 89
* 2342 1798
s 12451
= 3582 12452
imp 12453 89
all 12454
imp 12455 89
* 1 12452
+ 12457 325
= 1878 12458
imp 12459 89
all 12460
imp 12461 89
imp 12462 89
imp 12456 12463
imp 12464 89
= 7 12452
imp 12466 89
all 12467
imp 12468 89
+ 12457 5
= 1878 12470
imp 12471 89
all 12472
imp 12473 89
imp 12474 89
imp 12469 12475
imp 12476 89
imp 12477 8863
imp 12465 12478
* 7717 1878
s 12480
= 179 12481
imp 12482 89
all 12483
imp 12484 89
* 1 12481
+ 12486 17
= 2079 12487
imp 12488 89
all 12489
imp 12490 89
imp 12491 89
imp 12485 12492
imp 12493 89
= 7 12481
imp 12495 89
all 12496
imp 12497 89
+ 12486 5
= 2079 12499
imp 12500 89
all 12501
imp 12502 89
imp 12503 89
imp 12498 12504
imp 12505 89
imp 12506 114
imp 12494 12507
all 12508
* 295 2079
s 12510
= 179 12511
imp 12512 89
all 12513
imp 12514 89
* 1 12511
+ 12516 17
= 2281 12517
imp 12518 89
all 12519
imp 12520 89
imp 12521 89
imp 12515 12522
imp 12523 89
= 7 12511
imp 12525 89
all 12526
imp 12527 89
+ 12516 5
= 2281 12529
imp 12530 89
all 12531
imp 12532 89
imp 12533 89
imp 12528 12534
imp 12535 89
imp 12536 114
imp 12524 12537
all 12538
all 12539
= 2394 731
imp 12541 89
all 12542
imp 12543 89
imp 12544 89
imp 729 12545
imp 12546 89
= 2394 882
imp 12548 89
all 12549
imp 12550 89
imp 12551 89
imp 881 12552
imp 12553 89
imp 12554 114
imp 12547 12555
all 12556
all 12557
all 12558
spec 895 395 1857
spec 12559 343 12560
spec 12540 325 12561
spec 12509 122 12562
spec 12479 1 12563
mp 12450 12564 1857
mp 12423 12565 1857
subst 12438 122 1 12566 1857
intro 12567
* 6 1798
s 12569
= 179 12570
imp 12571 89
all 12572
imp 12573 89
* 1 12570
+ 12575 17
= 1878 12576
imp 12577 89
all 12578
imp 12579 89
imp 12580 89
imp 12574 12581
imp 12582 89
= 1 251
refl 325
law 12585
subst 12584 325 5 12408 12586
subst 12583 5 325 12587 1857
mp 12423 12568 12588
subst 12407 325 5 12408 12589
mp 11761 1857 12590
intro 12591
mp 12321 12392 12592
intro 12593
dne 12594
intro 12595
intro 12596
gen 12597
gen 12598
mp 12089 12319 12599
intro 12600
intro 12601
mp 12111 1857 1857
intro 12603
intro 12604
mp 12113 1857 12605
intro 12606
dne 12607
mp 12111 12602 12608
intro 12609
mp 12107 1857 1857
intro 12611
intro 12612
mp 12113 1857 12613
intro 12614
dne 12615
mp 12107 12610 12616
intro 12617
mp 12114 12618 1857
mp 12318 1857 12619
intro 12620
gen 12621
mp 12116 12311 12622
intro 12623
dne 12624
mp 12092 1857 12625
intro 12626
gen 12627
mp 12068 12085 12628
intro 12629
dne 12630
mp 12066 1857 12631
intro 12632
gen 12633
mp 11989 12055 12634
intro 12635
dne 12636
intro 12637
imp 196 118
imp 4941 12639
spec 134 203 12253
spec 12640 17 12641
spec 112 1 1857
mp 112 12642 12643
mp 492 12644 1857
mp 578 12638 12645
intro 12646
intro 12647
gen 12648
mp 12008 12054 12649
mp 11992 11995 12650
intro 12651
intro 12652
intro 12653
gen 12654
gen 12655
gen 12656
gen 12657
mp 929 11983 12658
intro 12659
+ 739 5
= 12661 325
imp 12662 89
all 12663
imp 12664 89
imp 12665 89
imp 881 12666
imp 12667 89
+ 739 17
= 12669 325
imp 12670 89
all 12671
imp 12672 89
imp 12673 89
imp 729 12674
imp 12675 89
= 296 12094
imp 12677 89
all 12678
imp 12679 89
* 12094 1
+ 12681 122
= 12682 251
imp 12683 89
all 12684
imp 12685 89
imp 12686 89
imp 12680 12687
imp 12688 89
= 7 12094
imp 12690 89
all 12691
imp 12692 89
+ 12681 5
= 12694 251
imp 12695 89
all 12696
imp 12697 89
imp 12698 89
imp 12693 12699
imp 12700 89
imp 12701 2179
imp 12689 12702
* 12121 1
+ 12704 17
= 12705 271
imp 12706 89
all 12707
imp 12708 89
imp 12709 89
imp 12125 12710
imp 12711 89
= 7 12121
imp 12713 89
all 12714
imp 12715 89
+ 12704 5
= 12717 271
imp 12718 89
all 12719
imp 12720 89
imp 12721 89
imp 12716 12722
imp 12723 89
imp 12724 114
imp 12712 12725
all 12726
= 852 343
imp 12728 89
all 12729
imp 12730 89
imp 12731 89
imp 851 12732
imp 12733 89
= 476 343
imp 12735 89
all 12736
imp 12737 89
imp 12738 89
imp 474 12739
imp 12740 89
imp 12741 114
imp 12734 12742
all 12743
all 12744
spec 871 137 1857
spec 12745 256 12746
spec 12727 5 12747
spec 12703 1 12748
+ 12099 5
= 251 12750
imp 12751 89
all 12752
imp 12753 89
imp 12754 89
imp 12693 12755
imp 12756 89
imp 12757 12701
* 782 1
+ 12759 5
= 12760 271
imp 12761 89
all 12762
imp 12763 89
imp 12764 89
imp 786 12765
imp 12766 89
imp 795 12767
all 12768
= 343 263
imp 12770 89
all 12771
imp 12772 89
imp 12773 89
imp 261 12774
imp 12775 89
= 598 343
imp 12777 89
all 12778
imp 12779 89
imp 12780 89
imp 261 12781
imp 12782 89
imp 12776 12783
all 12784
all 12785
spec 876 137 1857
spec 12786 122 12787
spec 12769 17 12788
spec 12758 5 12789
mp 738 12790 1857
mp 12676 12749 12791
spec 12758 1 12789
mp 889 12793 1857
mp 12668 12792 12794
intro 12795
intro 12796
gen 12797
gen 12798
gen 12799
gen 12800
gen 12801
mp 896 12660 12802
intro 12803
mp 261 1857 1857
intro 12805
intro 12806
mp 269 1857 12807
intro 12808
dne 12809
mp 261 1857 12810
mp 267 1857 1857
intro 12812
intro 12813
mp 269 1857 12814
intro 12815
dne 12816
spec 12671 1 1857
* 697 5
+ 12819 17
= 12820 1
refl 137
law 12822
subst 2579 137 263 1857 12823
= 12820 42
= 739 730
spec 66 257 1857
spec 12826 1 12827
refl 598
law 12829
subst 12825 597 262 12828 12830
subst 12821 263 137 12824 12831
mp 599 12818 12832
intro 12833
mp 12673 1857 12834
intro 12835
gen 12836
mp 266 12817 12837
intro 12838
dne 12839
mp 602 12811 12840
intro 12841
intro 12842
gen 12843
gen 12844
gen 12845
gen 12846
mp 877 12804 12847
intro 12848
imp 838 89
all 12850
+ 298 17
= 834 12852
= 4675 8333
= 137 122
imp 12854 12855
= 7151 13
= 325 5
imp 12857 12858
all 12859
spec 46 122 1857
spec 12860 17 12861
spec 12856 298 12862
+ 3657 137
= 12864 1
= 251 1
* 829 1
+ 12867 122
+ 3657 122
= 12868 12869
imp 578 2179
imp 131 12871
spec 224 5 1857
spec 12872 1 12873
= 296 829
imp 12875 89
all 12876
imp 12877 89
= 828 1002
imp 12879 89
all 12880
imp 12881 89
+ 1197 122
= 12883 251
+ 12867 137
= 12885 251
imp 12886 214
imp 12884 12887
imp 12882 12888
= 3582 2342
imp 12890 89
all 12891
imp 12892 89
+ 2002 137
= 12894 271
* 1002 1
+ 12896 325
= 12897 271
imp 12898 214
imp 12895 12899
imp 12893 12900
all 12901
= 3599 7717
imp 12903 89
all 12904
imp 12905 89
+ 2343 325
= 12907 343
* 2342 1
+ 12909 17
= 12910 343
imp 12911 214
imp 12908 12912
imp 12906 12913
all 12914
all 12915
= 828 8817
imp 12917 89
all 12918
imp 12919 89
+ 7718 122
= 12921 395
* 7717 1
+ 12923 17
= 12924 395
imp 12925 214
imp 12922 12926
imp 12920 12927
all 12928
all 12929
all 12930
= 834 1798
= 837 1798
imp 12933 214
imp 12932 12934
imp 833 12935
all 12936
all 12937
all 12938
all 12939
spec 846 325 1857
spec 12940 137 12941
spec 12931 17 12942
spec 12916 122 12943
spec 12902 1 12944
spec 12889 5 12945
mp 12878 12946 1857
mp 838 12947 1857
mp 835 12948 1857
mp 118 12874 12949
= 3582 1002
imp 12951 89
all 12952
imp 12953 89
= 12864 251
= 12868 251
imp 12956 578
imp 12955 12957
imp 12954 12958
= 3599 2342
imp 12960 89
all 12961
imp 12962 89
+ 2002 325
= 12964 271
+ 12896 137
= 12966 271
imp 12967 214
imp 12965 12968
imp 12963 12969
all 12970
= 4737 7717
imp 12972 89
all 12973
imp 12974 89
+ 2343 251
= 12976 343
imp 12977 12912
imp 12975 12978
all 12979
all 12980
spec 12931 122 12942
spec 12981 17 12982
spec 12971 5 12983
spec 12959 1 12984
mp 833 12985 1857
mp 835 12986 1857
mp 838 12987 1857
mp 214 12950 12988
subst 1713 5 1 12989 4780
subst 1500 1 5 12990 2222
refl 12852
law 12992
subst 12870 5 1 12991 12993
= 1 12883
refl 837
law 12996
subst 12995 837 325 1857 12997
subst 12866 837 12852 12994 12998
subst 12865 325 12852 12999 1857
mp 12853 12863 13000
mp 8862 1857 13001
intro 13002
gen 13003
mp 12851 1857 13004
intro 13005
dne 13006
mp 37 1857 13007
intro 13008
gen 13009
mp 855 1857 13010
intro 13011
dne 13012
intro 13013
mp 863 1857 1857
intro 13015
intro 13016
mp 865 1857 13017
intro 13018
dne 13019
mp 863 13014 13020
intro 13021
mp 474 1857 1857
intro 13023
intro 13024
mp 865 1857 13025
intro 13026
dne 13027
mp 474 13022 13028
intro 13029
mp 866 13030 1857
intro 13031
mp 856 1857 1857
intro 13033
intro 13034
mp 858 1857 13035
intro 13036
dne 13037
mp 856 13032 13038
intro 13039
mp 851 1857 1857
intro 13041
intro 13042
mp 858 1857 13043
intro 13044
dne 13045
mp 851 13040 13046
intro 13047
mp 859 13048 1857
intro 13049
intro 13050
gen 13051
gen 13052
gen 13053
gen 13054
mp 872 12849 13055
intro 13056
s 12864
+ 13058 1
= 13059 12864
imp 13060 89
all 13061
imp 13062 89
spec 191 834 1857
+ 12883 1
= 13065 12864
imp 13066 89
all 13067
imp 13068 89
= 13059 12883
imp 13070 89
all 13071
imp 13072 89
+ 9394 325
s 13074
+ 13075 1
+ 3670 137
= 13076 13077
imp 13078 89
all 13079
imp 13080 89
+ 13077 1
= 13082 5
imp 13083 89
all 13084
imp 13085 89
= 13076 5
imp 13087 89
all 13088
imp 13089 89
imp 13086 13090
imp 13081 13091
* 2342 137
+ 13093 251
s 13094
+ 13095 1
= 13096 17
imp 13097 89
all 13098
imp 13099 89
= 13096 5
imp 13101 89
all 13102
imp 13103 89
imp 118 13104
imp 13100 13105
all 13106
s 834
spec 135 13108 1857
spec 13107 837 13109
spec 13092 834 13110
+ 3657 829
+ 13112 1
= 13113 12883
imp 13114 89
all 13115
imp 13116 89
= 13059 13112
imp 13118 89
all 13119
imp 13120 89
+ 9394 1002
= 13076 13122
imp 13123 89
all 13124
imp 13125 89
+ 13122 1
= 13127 5
imp 13128 89
all 13129
imp 13130 89
imp 13131 13090
imp 13126 13132
+ 298 297
spec 13107 13134 13109
spec 13133 837 13135
+ 3657 297
+ 13137 1
= 13138 13112
imp 13139 89
all 13140
imp 13141 89
= 13059 13137
imp 13143 89
all 13144
imp 13145 89
+ 9394 829
= 13076 13147
imp 13148 89
all 13149
imp 13150 89
+ 13147 1
= 13152 5
imp 13153 89
all 13154
imp 13155 89
imp 13156 13090
imp 13151 13157
+ 298 295
spec 13107 13159 13109
spec 13158 13134 13160
= 13108 13159
= 13058 1
imp 13163 13090
spec 120 13108 1857
spec 13164 13159 13165
= 1 13137
addS 298 122
law 13168
refl 13159
law 13170
subst 13167 13159 13108 13169 13171
mp 13162 13166 13172
mp 13146 13161 13173
= 3658 3657
imp 13175 89
all 13176
imp 13177 89
+ 9394 1
= 13179 9394
imp 13180 89
all 13181
imp 13182 89
+ 9394 5
= 13152 13184
imp 13185 89
all 13186
imp 13187 89
imp 3596 13188
imp 13183 13189
+ 13093 1
= 13191 13093
imp 13192 89
all 13193
imp 13194 89
+ 13093 17
+ 13196 1
+ 13093 5
= 13197 13198
imp 13199 89
all 13200
imp 13201 89
imp 118 13202
imp 13195 13203
all 13204
+ 11119 1
= 13206 122
imp 13207 89
all 13208
imp 13209 89
+ 11119 17
+ 13211 1
= 13212 145
imp 13213 89
all 13214
imp 13215 89
imp 118 13216
imp 13210 13217
all 13218
all 13219
spec 154 298 1857
spec 13220 298 13221
spec 13205 295 13222
spec 13190 297 13223
spec 102 298 1857
mp 13178 13224 13225
mp 833 13226 1857
mp 13142 13174 13227
mp 13121 13136 13228
+ 1197 1
= 13230 12883
imp 13231 89
all 13232
imp 13233 89
= 13113 1197
imp 13235 89
all 13236
imp 13237 89
= 13127 3670
imp 13239 89
all 13240
imp 13241 89
= 3671 5
imp 13243 89
all 13244
imp 13245 89
imp 13246 13131
imp 13242 13247
+ 13093 2342
+ 13249 1
= 13250 17
imp 13251 89
all 13252
imp 13253 89
= 13250 5
imp 13255 89
all 13256
imp 13257 89
imp 118 13258
imp 13254 13259
all 13260
spec 135 13134 1857
spec 13261 836 13262
spec 13248 837 13263
* 829 178
+ 13265 1
= 13266 1197
imp 13267 89
all 13268
imp 13269 89
= 13113 13265
imp 13271 89
all 13272
imp 13273 89
* 1002 295
= 13127 13275
imp 13276 89
all 13277
imp 13278 89
+ 13275 1
= 13280 5
imp 13281 89
all 13282
imp 13283 89
imp 13284 13131
imp 13279 13285
* 297 6
spec 13261 13287 13262
spec 13286 836 13288
= 13134 13287
= 13112 1
imp 13291 13131
spec 120 13134 1857
spec 13292 13287 13293
= 1 13265
mulS 297 5
law 13296
refl 13287
law 13298
subst 13295 13287 13134 13297 13299
mp 13290 13294 13300
mp 13274 13289 13301
= 13280 2002
imp 13303 89
all 13304
imp 13305 89
imp 2178 13306
imp 9393 13307
= 4737 2342
imp 13309 89
all 13310
imp 13311 89
= 4743 2343
imp 13313 89
all 13314
imp 13315 89
imp 118 13316
imp 13312 13317
all 13318
= 11018 122
imp 13320 89
all 13321
imp 13322 89
* 7717 17
+ 13324 1
= 13325 158
imp 13326 89
all 13327
imp 13328 89
imp 118 13329
imp 13323 13330
all 13331
all 13332
spec 167 297 1857
spec 13333 297 13334
spec 13319 6 13335
spec 13308 1 13336
mp 9389 13337 9427
mp 196 13338 1857
mp 13270 13302 13339
mp 13238 13264 13340
= 837 837
spec 13232 17 1857
mp 13342 13343 12997
intro 13344
mp 13234 13341 13345
mp 13117 13229 13346
mp 13073 13111 13347
= 837 834
= 12883 1
imp 13350 13086
spec 120 837 1857
spec 13351 834 13352
= 1 12864
refl 834
law 13355
subst 13354 834 325 1857 13356
subst 13350 325 834 13357 1857
mp 13349 13353 13358
mp 13069 13348 13359
mp 13063 13064 13360
intro 13361
mp 196 13362 5148
intro 13363
dne 13364
intro 13365
intro 13366
intro 13367
gen 13368
gen 13369
gen 13370
gen 13371
gen 13372
gen 13373
mp 847 13057 13374
intro 13375
imp 586 578
spec 216 5 1857
spec 13377 1 13378
mp 210 13379 1857
mp 214 5273 13380
imp 2179 131
spec 120 5 1857
spec 13382 1 13383
subst 1500 1 5 1857 2222
mp 114 13384 13385
mp 118 1857 13386
intro 13387
mp 1508 13381 13388
intro 13389
gen 13390
gen 13391
mp 827 13376 13392
intro 13393
+ 5 262
= 13395 137
spec 12248 262 1857
* 5 697
+ 17 13398
= 13399 1
spec 6034 262 6035
subst 13400 263 137 12824 13401
mp 13396 13397 13402
intro 13403
mp 12250 1857 13404
intro 13405
gen 13406
mp 266 12817 13407
intro 13408
dne 13409
intro 13410
gen 13411
gen 13412
gen 13413
gen 13414
mp 824 13394 13415
intro 13416
* 6 325
s 13418
* 13419 1
* 12094 17
s 13421
= 13420 13422
imp 13423 89
all 13424
imp 13425 89
imp 1752 13426
all 13427
imp 13428 89
all 13429
imp 214 645
imp 233 13431
all 13432
* 6 251
s 13434
* 13435 1
* 10720 17
s 13437
= 13436 13438
imp 13439 89
all 13440
imp 13441 89
imp 492 13442
all 13443
imp 13444 89
all 13445
imp 13446 89
imp 13433 13447
imp 637 13448
spec 711 17 1857
spec 13449 5 13450
mp 762 13451 1857
mp 769 13452 1857
+ 12099 122
= 5 13454
imp 13455 89
all 13456
imp 13457 89
imp 13458 89
imp 12680 13459
imp 13460 89
imp 944 11761
imp 255 13462
all 13463
all 13464
imp 13465 89
imp 13461 13466
imp 13467 89
imp 13468 89
all 13469
imp 13470 89
s 12819
* 696 325
+ 13473 17
* 13472 13474
+ 325 13475
= 13476 731
imp 13477 89
all 13478
imp 13479 89
imp 13480 89
imp 729 13481
imp 13482 89
* 12121 122
s 13484
* 12120 271
+ 13486 137
* 13485 13487
+ 271 13488
= 13489 788
imp 13490 89
all 13491
imp 13492 89
imp 13493 89
imp 786 13494
imp 13495 89
imp 795 13496
imp 780 13497
all 13498
all 13499
imp 13500 89
imp 13483 13501
imp 13502 89
s 597
* 256 137
+ 13505 5
* 13504 13506
+ 137 13507
spec 13469 13508 1857
= 25 696
imp 13510 89
all 13511
imp 13512 89
spec 2212 256 2213
= 138 696
imp 13515 89
all 13516
imp 13517 89
= 25 137
imp 13519 89
all 13520
imp 13521 89
= 123 325
imp 13523 89
all 13524
imp 13525 89
imp 5354 131
imp 13526 13527
= 138 17
imp 13529 89
all 13530
imp 13531 89
imp 118 900
imp 13532 13533
all 13534
spec 135 5 1857
spec 13535 122 13536
spec 13528 256 13537
mp 13522 13538 1857
+ 10621 1
= 13540 696
imp 13541 89
all 13542
imp 13543 89
= 138 10621
imp 13545 89
all 13546
imp 13547 89
* 51 325
= 3934 13549
imp 13550 89
all 13551
imp 13552 89
+ 13549 1
= 13554 5
imp 13555 89
all 13556
imp 13557 89
imp 13558 5354
imp 13553 13559
= 4042 17
imp 13561 89
all 13562
imp 13563 89
imp 118 11551
imp 13564 13565
all 13566
spec 135 122 1857
spec 13567 4373 13568
spec 13560 256 13569
= 122 4373
imp 8863 5354
spec 120 122 1857
spec 13572 4373 13573
= 1 10621
spec 56 122 1857
refl 4373
law 13577
subst 13575 4373 122 13576 13578
mp 13571 13574 13579
mp 13548 13570 13580
= 229 295
imp 13582 89
all 13583
imp 13584 89
= 229 297
imp 13586 89
all 13587
imp 13588 89
= 13554 298
imp 13590 89
all 13591
imp 13592 89
imp 5354 13593
imp 13589 13594
= 229 829
imp 13596 89
all 13597
imp 13598 89
+ 4312 1
= 13600 1197
imp 13601 89
all 13602
imp 13603 89
imp 118 13604
imp 13599 13605
all 13606
= 13600 158
imp 13608 89
all 13609
imp 13610 89
imp 118 13611
imp 762 13612
all 13613
all 13614
spec 167 51 1857
spec 13615 178 13616
spec 13607 122 13617
spec 13595 122 13618
spec 469 17 1857
mp 13585 13619 13620
spec 102 122 1857
mp 4024 13621 13622
mp 13544 13581 13623
mp 13518 13539 13624
mp 13513 13514 13625
mp 729 1857 13626
* 1 13506
+ 13628 137
* 13629 257
+ 13630 5
= 13508 13631
spec 13478 13629 1857
s 739
* 13634 13474
+ 325 13635
* 1 13474
+ 13637 325
* 13638 697
+ 13639 17
= 13636 13640
s 12681
* 12093 251
+ 13643 5
* 13642 13644
+ 251 13645
* 1 13644
+ 13647 251
* 13648 12094
+ 13649 5
= 13646 13650
all 13651
s 12704
* 12120 17
+ 13654 5
* 13653 13655
+ 17 13656
* 1 13655
+ 13658 17
* 13659 12121
+ 13660 5
= 13657 13661
all 13662
all 13663
spec 724 256 1857
spec 13664 137 13665
spec 13652 5 13666
spec 13641 1 13667
mp 13632 13633 13668
intro 13669
mp 13480 13627 13670
intro 13671
mp 13483 1857 13672
= 12759 13488
imp 13674 89
all 13675
imp 13676 89
* 11281 1
= 13678 5
imp 13679 89
all 13680
imp 13681 89
+ 343 5
= 13683 11318
imp 13684 89
all 13685
imp 13686 89
imp 13687 89
imp 11317 13688
imp 13689 89
imp 13682 13690
imp 11325 13691
+ 13643 122
* 13422 13693
= 179 11327
imp 13695 89
all 13696
imp 13697 89
+ 11332 17
= 395 13699
imp 13700 89
all 13701
imp 13702 89
imp 13703 89
imp 13698 13704
imp 13705 89
* 11327 1
= 13707 5
imp 13708 89
all 13709
imp 13710 89
+ 395 5
= 13712 13699
imp 13713 89
all 13714
imp 13715 89
imp 13716 89
imp 13698 13717
imp 13718 89
imp 13711 13719
imp 13706 13720
all 13721
= 179 11878
imp 13723 89
all 13724
imp 13725 89
+ 11883 17
= 1798 13727
imp 13728 89
all 13729
imp 13730 89
imp 13731 89
imp 13726 13732
imp 13733 89
* 11878 1
= 13735 5
imp 13736 89
all 13737
imp 13738 89
+ 1798 5
= 13740 13727
imp 13741 89
all 13742
imp 13743 89
imp 13744 89
imp 13726 13745
imp 13746 89
imp 13739 13747
imp 13734 13748
all 13749
all 13750
= 1878 731
imp 13752 89
all 13753
imp 13754 89
imp 13755 89
imp 729 13756
imp 13757 89
+ 1878 5
= 13759 731
imp 13760 89
all 13761
imp 13762 89
imp 13763 89
imp 729 13764
imp 13765 89
imp 743 13766
imp 13758 13767
all 13768
all 13769
all 13770
spec 757 251 1857
spec 13771 325 13772
spec 13751 5 13773
spec 13722 1 13774
spec 13692 13694 13775
mp 795 13776 1857
= 12759 13485
imp 13778 89
all 13779
imp 13780 89
* 1002 271
s 13782
* 13783 137
s 13784
= 13678 13785
imp 13786 89
all 13787
imp 13788 89
* 13785 5
= 13678 13790
imp 13791 89
all 13792
imp 13793 89
imp 13789 13794
= 13707 17
imp 13796 89
all 13797
imp 13798 89
= 13707 69
imp 13800 89
all 13801
imp 13802 89
imp 13799 13803
all 13804
spec 566 13419 1857
spec 13805 13422 13806
spec 13795 13693 13807
* 6 271
s 13809
* 13810 1
= 13811 13785
imp 13812 89
all 13813
imp 13814 89
imp 2599 13815
spec 13816 5 1857
mp 780 13817 1857
mp 13781 13808 13818
mp 13677 13777 13819
intro 13820
intro 13821
gen 13822
gen 13823
mp 13500 13673 13824
intro 13825
mp 13503 13509 13826
intro 13827
mp 13471 1857 13828
intro 13829
gen 13830
mp 13430 13453 13831
intro 13832
dne 13833
intro 13834
intro 13835
intro 13836
gen 13837
gen 13838
gen 13839
gen 13840
mp 819 13417 13841
intro 13842
mp 729 1857 1857
intro 13844
intro 13845
mp 737 1857 13846
intro 13847
dne 13848
mp 729 1857 13849
mp 735 1857 1857
intro 13851
intro 13852
mp 737 1857 13853
intro 13854
dne 13855
+ 251 17
= 13857 13454
imp 13858 89
all 13859
imp 13860 89
= 12681 17
imp 13862 89
all 13863
+ 271 122
+ 12126 137
= 13865 13866
imp 13867 89
all 13868
imp 13869 89
* 8 12094
+ 13871 122
= 13857 13872
spec 13868 8 1857
* 18 12121
+ 13875 137
= 8333 13876
* 5 12094
+ 13878 122
= 1 271
refl 251
law 13881
subst 13880 251 13879 1857 13882
* 17 12121
+ 13884 137
+ 13885 1
= 13886 13876
* 12121 5
= 1 13888
refl 12681
law 13890
subst 13889 12681 17 1857 13891
subst 1776 17 12681 13892 3063
+ 13885 13888
= 13894 1
* 1 6956
* 5 6956
+ 511 122
+ 13897 13898
+ 5 13899
+ 2744 13900
+ 13896 13901
+ 1 13902
= 1 13876
= 13876 1
+ 13897 511
+ 5 13906
+ 2744 13907
+ 13896 13908
+ 1 13909
+ 13910 122
* 325 251
* 5 13912
* 17 13912
+ 13914 7115
+ 17 13915
+ 1119 13916
+ 13913 13917
+ 5 13918
+ 13919 137
= 13920 1
+ 13909 122
+ 1 13922
+ 13918 137
+ 5 13924
= 13925 8
= 13924 1
+ 13908 122
+ 13896 13928
+ 13917 137
+ 13913 13930
+ 13913 1
= 13931 13932
= 13930 1
+ 13907 122
+ 2744 13935
+ 13916 137
+ 1119 13937
= 13938 7079
= 13937 1
+ 13906 122
+ 5 13941
+ 13915 137
+ 17 13943
= 13944 25
+ 13915 1
+ 13914 7142
= 13946 13947
* 251 271
* 122 13949
+ 13950 5
+ 13951 1
+ 13950 8
= 13952 13953
all 13954
spec 23 13897 1857
spec 13955 511 13956
spec 13948 122 13957
refl 13942
law 13959
subst 13945 13941 13899 13958 13960
+ 13916 1
+ 17 13946
= 13962 13963
+ 122 8
= 169 13965
all 13966
spec 23 5 1857
spec 13967 13906 13968
spec 13964 122 13969
subst 13940 13942 13900 13961 13970
refl 13936
law 13972
subst 13939 13935 13900 13971 13973
+ 13917 1
+ 1119 13962
= 13975 13976
+ 9679 1
+ 9678 8
= 13978 13979
all 13980
spec 23 2744 1857
spec 13981 13907 13982
spec 13977 122 13983
subst 13934 13936 13901 13974 13984
refl 13929
law 13986
subst 13933 13928 13901 13985 13987
+ 13918 1
+ 13913 13975
= 13989 13990
* 17 13949
+ 13992 5
+ 13993 1
+ 13992 8
= 13994 13995
all 13996
spec 23 13896 1857
spec 13997 13908 13998
spec 13991 122 13999
subst 13927 13929 13902 13988 14000
refl 13923
law 14002
subst 13926 13922 13902 14001 14003
+ 13919 1
+ 5 13989
= 14005 14006
spec 23 1 1857
spec 22 13909 14008
spec 14007 122 14009
subst 13921 13923 13903 14004 14010
= 13876 4675
= 13875 1
+ 6956 325
+ 51 14014
* 13 14015
+ 5 17
+ 13912 251
+ 51 14018
* 14017 14019
= 14020 1
+ 13896 2744
+ 1 14022
+ 14023 13907
+ 13913 1119
+ 5 14025
+ 14026 13916
= 14027 1
+ 14022 13907
+ 1 14029
+ 14025 13916
+ 5 14031
= 14032 8
+ 14025 1
+ 13913 7079
= 14034 14035
spec 13997 2744 13998
spec 14036 13907 14037
refl 14030
law 14039
subst 14033 14029 13909 14038 14040
+ 14026 1
+ 5 14034
= 14042 14043
spec 22 14022 14008
spec 14044 13907 14045
subst 14028 14030 13910 14041 14046
* 1 14015
* 5 14015
+ 14048 14049
* 5 14019
* 17 14019
+ 14051 14052
= 14053 1
+ 14023 14049
+ 14026 14052
= 14056 14042
= 14052 1
* 5 14014
+ 5009 14059
* 17 14018
+ 6037 14061
= 14062 1
+ 5 14059
+ 17 14061
= 14065 25
+ 13912 1
* 17 14067
+ 13914 70
= 14068 14069
spec 6058 6956 6059
spec 14070 325 14071
refl 14064
law 14073
subst 14066 14059 13906 14072 14074
+ 1 14061
= 14062 14076
refl 14060
law 14078
subst 14077 5009 5 2224 14079
subst 14063 14064 13907 14075 14080
spec 6054 14014 6060
subst 14058 14060 13907 14081 14082
refl 14055
law 14084
subst 14057 14049 13907 14083 14085
+ 1 14052
= 14053 14087
= 14051 1
* 1 14014
+ 52 14090
* 5 14018
+ 5009 14092
= 14093 1
+ 1 14090
+ 5 14092
= 14096 8
* 5 14067
+ 13913 59
= 14098 14099
spec 73 6956 5020
spec 14100 325 14101
refl 14095
law 14103
subst 14097 14090 14022 14102 14104
+ 1 14092
= 14093 14106
refl 14091
law 14108
subst 14107 52 1 5013 14109
subst 14094 14095 14023 14105 14110
spec 5019 14014 5021
subst 14089 14091 14023 14111 14112
refl 14050
law 14114
subst 14088 14048 14023 14113 14115
subst 14054 14055 14024 14086 14116
* 14017 1
+ 59 70
= 14118 14119
spec 80 1 1857
spec 79 5 14121
spec 14120 14015 14122
subst 14021 14050 14024 14117 14123
subst 14021 14024 13910 14047 14124
* 13 12094
* 14017 12121
= 14127 14118
= 12121 1
+ 14014 51
+ 14018 51
= 14131 1
+ 51 325
+ 6956 14133
+ 13912 229
+ 51 14067
= 14135 14136
+ 13949 8
+ 13949 1
+ 5 14139
= 14138 14140
all 14141
spec 34 6956 1857
spec 14142 51 14143
spec 14137 325 14144
+ 6956 8372
+ 251 51
+ 13912 14147
= 14148 14067
spec 10028 51 10029
refl 14146
law 14151
subst 14149 8372 14133 14150 14152
+ 14018 1
+ 13912 4042
= 14154 14155
+ 13949 5
+ 14157 1
= 14158 14138
all 14159
spec 23 6956 1857
spec 14160 325 14161
spec 14156 51 14162
subst 14132 14146 14134 14153 14163
subst 14132 14134 14015 14145 14164
s 14014
= 1 14131
+ 14014 0
s 14168
+ 14018 0
s 14170
= 14171 203
add0 14014
law 14173
refl 14169
law 14175
subst 14172 14168 14014 14174 14176
addS 14014 0
law 14178
subst 14132 14169 14166 14177 14179
refl 14130
law 14181
subst 14167 14130 14166 14180 14182
= 12121 203
= 12120 1
* 4647 325
* 14133 251
= 14187 1
+ 325 6956
spec 10028 6956 10029
+ 13549 6956
* 51 251
+ 14192 13912
+ 1 13912
= 14193 14194
spec 56 325 1857
refl 14191
law 14197
subst 14195 13549 325 14196 14198
* 14133 1
+ 55 328
= 14200 14201
spec 3439 137 3440
spec 14202 325 14203
subst 14188 14191 14189 14199 14204
subst 14188 14189 14014 14190 14205
= 12120 7005
= 829 1
= 1 8372
= 8372 1
= 7946 203
add0 137
law 14212
refl 4685
law 14214
subst 14211 4684 137 14213 14215
addS 137 0
law 14217
subst 14210 4685 297 14216 14218
refl 4679
law 14220
subst 14209 4679 297 14219 14221
subst 14208 4679 4647 8375 14222
refl 12093
law 14224
subst 14207 297 4647 14223 14225
subst 14185 14186 14014 14206 14226
refl 12094
law 14228
subst 14184 12093 14014 14227 14229
subst 14129 14166 14130 14183 14230
subst 14129 14130 14015 14165 14231
refl 14126
law 14233
subst 14128 12094 14015 14232 14234
= 13875 12126
spec 6034 1 6035
refl 13871
law 14238
subst 14236 8 13 14237 14239
subst 14013 14126 14016 14235 14240
subst 14013 14016 13910 14125 14241
refl 13872
law 14243
subst 14012 13871 13910 14242 14244
subst 13905 13911 13903 14011 14245
subst 13904 13872 13903 14246 14244
+ 13900 14023
+ 7115 137
+ 13914 14249
+ 17 14250
+ 14251 14026
= 14252 1
+ 2744 13899
+ 13896 14254
+ 1 14255
+ 5 14256
+ 1119 14250
+ 13913 14258
+ 5 14259
+ 17 14260
= 14261 1
+ 5 14255
+ 1 14263
+ 17 14259
+ 5 14265
= 14266 8
= 14265 1
+ 5 14254
+ 13896 14269
+ 17 14258
+ 13913 14271
= 14272 13932
+ 17 7079
+ 1119 25
= 14274 14275
+ 5 123
= 13965 14277
all 14278
spec 34 5 1857
spec 14279 2744 14280
spec 14276 13899 14281
refl 14270
law 14283
subst 14273 14269 13901 14282 14284
+ 17 13932
+ 13913 25
= 14286 14287
spec 14279 13896 14280
spec 14288 14254 14289
subst 14268 14270 13902 14285 14290
refl 14264
law 14292
subst 14267 14263 13902 14291 14293
spec 14279 1 14280
spec 32 14255 14295
subst 14262 14264 13903 14294 14296
+ 13899 14023
+ 5 14298
+ 14250 14026
+ 17 14300
= 14301 25
= 14300 1
+ 2744 13898
+ 13896 14304
+ 1 14305
+ 13897 14306
+ 1119 14249
+ 13913 14308
+ 5 14309
+ 13914 14310
= 14311 1
+ 13897 14305
+ 1 14313
+ 13914 14309
+ 5 14315
= 14316 8
= 14315 1
+ 13897 14304
+ 13896 14319
+ 13914 14308
+ 13913 14321
= 14322 13932
+ 13914 7079
+ 13914 1
+ 1119 14325
= 14324 14326
+ 13950 1
+ 5 14328
= 13953 14329
all 14330
spec 34 13897 1857
spec 14331 2744 14332
spec 14327 13898 14333
refl 14320
law 14335
subst 14323 14319 14254 14334 14336
+ 13914 13932
+ 13913 14325
= 14338 14339
spec 14331 13896 14332
spec 14340 14304 14341
subst 14318 14320 14255 14337 14342
refl 14314
law 14344
subst 14317 14313 14255 14343 14345
+ 13914 8
+ 5 14325
= 14347 14348
spec 14331 1 14332
spec 14349 14305 14350
subst 14312 14314 14256 14346 14351
+ 13898 14023
+ 13897 14353
+ 14249 14026
+ 13914 14355
= 14356 14325
= 14355 1
+ 13896 7048
+ 1 14359
+ 511 14360
+ 13913 7050
+ 5 14362
+ 7115 14363
= 14364 1
+ 511 14359
+ 1 14366
+ 7115 14362
+ 5 14368
= 14369 8
= 14368 1
+ 511 7048
+ 13896 14372
+ 7115 7050
+ 13913 14374
= 14375 13932
+ 7115 7079
+ 1119 7142
= 14377 14378
+ 9728 8
+ 9728 1
+ 5 14381
= 14380 14382
all 14383
spec 34 511 1857
spec 14384 2744 14385
spec 14379 122 14386
refl 14373
law 14388
subst 14376 14372 14304 14387 14389
+ 7115 13932
+ 13913 7142
= 14391 14392
spec 14384 13896 14385
spec 14393 7048 14394
subst 14371 14373 14305 14390 14395
refl 14367
law 14397
subst 14370 14366 14305 14396 14398
+ 7115 8
+ 5 7142
= 14400 14401
spec 14384 1 14385
spec 14402 14359 14403
subst 14365 14367 14306 14399 14404
+ 122 14023
+ 511 14406
+ 137 14026
+ 7115 14408
= 14409 7142
= 14408 1
+ 122 14022
+ 1 14412
+ 137 14025
+ 5 14414
= 14415 8
= 14414 1
+ 13896 7093
+ 137 1119
+ 13913 14419
= 14420 13932
refl 14418
law 14422
subst 14421 7093 7048 7094 14423
+ 137 13932
+ 13913 138
= 14425 14426
+ 325 8
+ 5 3934
= 14428 14429
all 14430
spec 34 122 1857
spec 14431 13896 14432
spec 14427 2744 14433
subst 14417 14418 14359 14424 14434
refl 14413
law 14436
subst 14416 14412 14359 14435 14437
spec 14431 1 14432
spec 8366 14022 14439
subst 14411 14413 14360 14438 14440
refl 14407
law 14442
subst 14410 14406 14360 14441 14443
+ 14249 1
+ 7115 138
= 14445 14446
+ 9729 1
= 14448 14380
all 14449
spec 23 511 1857
spec 14450 122 14451
spec 14447 14023 14452
subst 14358 14407 14361 14444 14453
subst 14358 14361 14306 14405 14454
refl 14354
law 14456
subst 14357 14353 14306 14455 14457
+ 14250 1
+ 13914 14445
= 14459 14460
spec 13955 13898 13956
spec 14461 14023 14462
subst 14303 14354 14307 14458 14463
subst 14303 14307 14256 14352 14464
refl 14299
law 14466
subst 14302 14298 14256 14465 14467
+ 14251 1
+ 17 14459
= 14469 14470
spec 13967 13899 13968
spec 14471 14023 14472
subst 14253 14299 14257 14468 14473
subst 14253 14257 13903 14297 14474
+ 13900 12681
+ 14251 13888
= 14477 14469
= 13888 1
* 14015 1
* 14019 5
= 14481 1
* 14014 1
+ 55 14483
* 14018 5
+ 236 14485
= 14486 1
+ 1 14483
+ 5 14485
= 14489 8
= 14485 1
* 6956 1
+ 14492 328
* 13912 5
+ 14494 374
= 14495 1
+ 13896 328
+ 13913 374
= 14498 13932
refl 14497
law 14500
subst 14499 328 2744 7021 14501
+ 1 374
= 14495 14503
= 14494 1
* 137 2744
* 325 1119
= 14507 1
* 2836 325
* 511 1
* 5 328
= 14510 14511
spec 85 137 2847
spec 14512 325 14513
* 1083 325
* 326 251
= 14516 7005
spec 2767 1 2768
refl 14515
law 14519
subst 14517 1083 2836 14518 14520
= 1 14516
spec 5214 1 5215
spec 2861 325 14523
subst 14522 14515 14506 14524 14520
subst 14508 14515 14509 14521 14525
subst 14508 14509 13896 14514 14526
* 137 328
* 325 374
= 14529 328
refl 14528
law 14531
subst 14530 328 2744 7021 14532
* 13912 1
* 325 376
= 14534 14535
spec 5214 325 5215
spec 14536 1 14537
subst 14505 14528 14506 14533 14538
subst 14505 14506 13896 14527 14539
refl 14493
law 14541
subst 14504 14492 13896 14540 14542
subst 14496 14497 14022 14502 14543
* 14018 1
+ 14534 376
= 14545 14546
* 14157 1
* 13949 1
+ 14549 59
= 14548 14550
all 14551
spec 80 6956 1857
spec 14552 325 14553
spec 14547 1 14554
subst 14491 14493 14022 14544 14555
refl 14488
law 14557
subst 14490 14483 14022 14556 14558
+ 1 14485
= 14486 14560
refl 14484
law 14562
subst 14561 55 1 4356 14563
subst 14487 14488 14023 14559 14564
* 14019 1
+ 55 14545
= 14566 14567
spec 3439 14014 3440
spec 14568 1 14569
subst 14482 14484 14023 14565 14570
= 13888 64
subst 14572 12094 14015 14232 13891
subst 14479 14480 14023 14571 14573
refl 14476
law 14575
subst 14478 12681 14023 14574 14576
+ 1 13888
= 13894 14578
= 13885 1
= 13885 4675
= 13884 1
= 13884 70
refl 13878
law 14584
subst 14583 12094 14015 14232 14585
subst 14582 14049 13907 14083 14586
refl 13879
law 14588
subst 14581 13878 13907 14587 14589
subst 14580 13935 13900 13971 14590
+ 13879 12681
refl 14592
law 14593
subst 14579 13879 13900 14591 14594
subst 13895 14476 14248 14577 14595
subst 13895 14248 13903 14475 14596
subst 13895 13903 13872 14247 14597
subst 13887 12681 17 13893 14598
subst 13877 13879 251 13883 14599
mp 13873 13874 14600
intro 14601
mp 13870 1857 14602
intro 14603
gen 14604
mp 13864 1857 14605
intro 14606
dne 14607
mp 13861 1857 14608
intro 14609
gen 14610
mp 734 13856 14611
intro 14612
dne 14613
mp 748 13850 14614
intro 14615
intro 14616
intro 14617
gen 14618
gen 14619
gen 14620
gen 14621
gen 14622
mp 758 13843 14623
intro 14624
+ 2820 17
* 299 14626
+ 122 14627
= 14628 1
* 1 1379
* 17 3844
* 1 14631
+ 17 1379
+ 5 14633
+ 14632 14634
+ 14630 14635
+ 2828 14636
+ 64 14637
* 5 14626
+ 14639 122
* 14640 297
+ 14641 17
= 1 14642
= 14642 1
+ 14632 14633
+ 14630 14645
+ 2828 14646
+ 64 14647
+ 14648 5
* 5 6945
* 122 3893
* 5 14651
+ 122 6945
+ 14652 14653
+ 14650 14654
+ 2722 14655
+ 2730 14656
+ 14657 17
= 14658 1
+ 14647 5
+ 64 14660
+ 14656 17
+ 2730 14662
+ 2730 1
= 14663 14664
= 14662 1
+ 14646 5
+ 2828 14667
+ 14655 17
+ 2722 14669
+ 2722 1
= 14670 14671
= 14669 1
+ 14645 5
+ 14630 14674
+ 14654 17
+ 14650 14676
+ 14650 1
= 14677 14678
= 14676 1
+ 14633 5
+ 14632 14681
+ 14653 17
+ 14652 14683
+ 14652 1
= 14684 14685
= 14683 1
+ 5 1379
+ 17 14688
+ 122 25
+ 17 123
= 14690 14691
spec 8367 5 8368
spec 14692 1379 14693
+ 1379 5
+ 17 14695
+ 6945 17
+ 122 14697
= 14698 123
spec 6994 5 6995
refl 14696
law 14701
subst 14699 14695 14688 14700 14702
+ 14653 1
+ 122 6992
= 14704 14705
spec 8385 1379 8386
spec 14706 5 14707
subst 14687 14696 14689 14703 14708
subst 14687 14689 14634 14694 14709
refl 14682
law 14711
subst 14686 14681 14634 14710 14712
+ 14654 1
+ 14652 14704
= 14714 14715
* 137 4001
* 17 14717
+ 14718 5
+ 14719 1
+ 14718 8
= 14720 14721
all 14722
spec 23 14632 1857
spec 14723 14633 14724
spec 14716 5 14725
subst 14680 14682 14635 14713 14726
refl 14675
law 14728
subst 14679 14674 14635 14727 14729
+ 14655 1
+ 14650 14714
= 14731 14732
* 17 6956
+ 14734 5
+ 14735 1
+ 14734 8
= 14736 14737
all 14738
spec 23 14630 1857
spec 14739 14645 14740
spec 14733 5 14741
subst 14673 14675 14636 14730 14742
refl 14668
law 14744
subst 14672 14667 14636 14743 14745
+ 14656 1
+ 2722 14731
= 14747 14748
* 17 1010
+ 14750 5
+ 14751 1
+ 14750 8
= 14752 14753
all 14754
spec 23 2828 1857
spec 14755 14646 14756
spec 14749 5 14757
subst 14666 14668 14637 14746 14758
refl 14661
law 14760
subst 14665 14660 14637 14759 14761
+ 14657 1
+ 2730 14747
= 14763 14764
+ 14695 1
+ 1379 8
= 14766 14767
all 14768
spec 23 64 1857
spec 14769 14647 14770
spec 14765 5 14771
subst 14659 14661 14638 14762 14772
= 14642 42
= 14641 1
+ 14630 17
+ 64 14776
* 14777 4645
+ 14650 122
+ 2730 14779
* 14780 4647
= 14781 1
+ 64 2828
+ 14783 14646
+ 2730 2722
+ 14785 1
+ 2730 14671
= 14786 14787
spec 14769 2828 14770
spec 14788 14646 14789
* 64 4645
* 14776 4645
+ 14791 14792
* 2730 4647
* 14779 4647
+ 14794 14795
= 14796 1
+ 14783 14792
+ 14785 14795
= 14799 14786
= 14795 1
+ 14630 14632
+ 14802 14633
+ 14650 14652
+ 14804 1
+ 14650 14685
= 14805 14806
spec 14739 14632 14740
spec 14807 14633 14808
* 14630 4645
* 17 4645
+ 14810 14811
* 14650 4647
* 122 4647
+ 14813 14814
= 14815 1
+ 14802 14811
+ 14804 14814
= 14818 14805
= 14814 1
+ 6037 1379
* 122 51
+ 14822 6945
= 14823 6993
spec 53 17 1857
refl 14821
law 14826
subst 14824 6037 17 14825 14827
* 122 229
+ 14822 555
= 14829 14830
spec 7086 51 7087
spec 14831 122 14832
subst 14820 14821 14633 14828 14833
refl 14817
law 14835
subst 14819 14811 14633 14834 14836
+ 1 14814
= 14815 14838
= 14813 1
* 14630 51
* 14630 122
+ 14841 14842
* 14650 51
* 14650 137
+ 14844 14845
= 14846 1
+ 14630 14842
+ 14650 14845
= 14849 14678
= 14845 1
* 1379 122
* 1 14852
* 6945 137
* 5 14854
= 14855 59
* 6945 1
* 122 1083
= 14857 14858
spec 2759 122 2760
spec 14859 122 14860
refl 14853
law 14862
subst 14856 14852 14631 14861 14863
* 14650 1
* 5 14857
= 14865 14866
spec 85 1379 2847
spec 14867 122 14868
subst 14851 14853 14632 14864 14869
refl 14848
law 14871
subst 14850 14842 14632 14870 14872
+ 1 14845
= 14846 14874
spec 53 14630 1857
refl 14843
law 14877
subst 14875 14841 14630 14876 14878
subst 14847 14848 14802 14873 14879
* 14650 229
+ 14844 14865
= 14881 14882
* 14734 8
* 14734 5
* 14734 1
+ 14885 14886
= 14884 14887
all 14888
spec 74 14630 1857
spec 14889 51 14890
spec 14883 122 14891
subst 14840 14843 14802 14880 14892
refl 14812
law 14894
subst 14839 14810 14802 14893 14895
subst 14816 14817 14803 14837 14896
* 14779 1
+ 14865 555
= 14898 14899
* 14735 1
+ 14886 59
= 14901 14902
all 14903
spec 80 14630 1857
spec 14904 17 14905
spec 14900 4645 14906
subst 14801 14812 14803 14897 14907
subst 14801 14803 14646 14809 14908
refl 14798
law 14910
subst 14800 14792 14646 14909 14911
+ 1 14795
= 14796 14913
= 14794 1
* 64 51
+ 14916 2881
* 2730 51
+ 14918 2731
= 14919 1
+ 64 2881
+ 2730 2731
= 14922 14664
refl 14921
law 14924
subst 14923 2881 2828 2886 14925
+ 1 2731
= 14919 14927
spec 53 64 1857
refl 14917
law 14930
subst 14928 14916 64 14929 14931
subst 14920 14921 14783 14926 14932
* 2730 229
+ 14918 2882
= 14934 14935
* 1379 8
* 1379 5
+ 14938 2732
= 14937 14939
all 14940
spec 74 64 1857
spec 14941 51 14942
spec 14936 122 14943
subst 14915 14917 14783 14933 14944
refl 14793
law 14946
subst 14914 14791 14783 14945 14947
subst 14797 14798 14784 14912 14948
* 14780 1
+ 2882 14898
= 14950 14951
* 14695 1
+ 2732 59
= 14953 14954
all 14955
spec 80 64 1857
spec 14956 14776 14957
spec 14952 4645 14958
subst 14782 14793 14784 14949 14959
subst 14782 14784 14648 14790 14960
* 14777 295
* 14780 297
= 14963 14950
refl 14962
law 14965
subst 14964 295 4645 4698 14966
* 1 297
= 14641 14968
= 14640 1
+ 64 14630
+ 14971 17
+ 2730 14650
+ 14973 1
+ 2730 14678
= 14974 14975
spec 14769 14630 14770
spec 14976 17 14977
= 14640 8333
= 14639 1
* 1 14688
* 5 25
+ 2730 59
= 14982 14983
spec 73 5 5020
spec 14984 1379 14985
= 14639 59
= 14626 1
= 14626 42
refl 714
law 14990
subst 14989 626 1379 9644 14991
subst 14988 14695 14688 14700 14992
refl 717
law 14994
subst 14987 714 14688 14993 14995
subst 14980 14981 14971 14986 14996
refl 718
law 14998
subst 14979 717 14971 14997 14999
subst 14970 14972 14777 14978 15000
refl 719
law 15002
subst 14969 718 14777 15001 15003
subst 14775 14962 14778 14967 15004
subst 14775 14778 14648 14961 15005
refl 720
law 15007
subst 14774 719 14648 15006 15008
subst 14644 14649 14638 14773 15009
subst 14643 720 14638 15010 15008
+ 14632 14688
+ 14630 15012
+ 2828 15013
+ 64 15014
+ 17 15015
+ 17 6945
+ 14652 15017
+ 14650 15018
+ 2722 15019
+ 2730 15020
+ 122 15021
= 15022 1
+ 17 15014
+ 64 15024
+ 122 15020
+ 2730 15026
= 15027 14664
= 15026 1
+ 17 15013
+ 2828 15030
+ 122 15019
+ 2722 15032
= 15033 14671
= 15032 1
+ 17 15012
+ 14630 15036
+ 122 15018
+ 14650 15038
= 15039 14678
= 15038 1
+ 14632 14689
+ 122 15017
+ 14652 15043
= 15044 14685
refl 15042
law 15046
subst 15045 14689 14634 14694 15047
+ 122 14685
+ 14652 123
= 15049 15050
spec 8367 14632 8368
spec 15051 14688 15052
subst 15041 15042 14635 15048 15053
refl 15037
law 15055
subst 15040 15036 14635 15054 15056
+ 122 14678
+ 14650 123
= 15058 15059
spec 8367 14630 8368
spec 15060 15012 15061
subst 15035 15037 14636 15057 15062
refl 15031
law 15064
subst 15034 15030 14636 15063 15065
+ 122 14671
+ 2722 123
= 15067 15068
spec 8367 2828 8368
spec 15069 15013 15070
subst 15029 15031 14637 15066 15071
refl 15025
law 15073
subst 15028 15024 14637 15072 15074
+ 122 14664
+ 2730 123
= 15076 15077
spec 8367 64 8368
spec 15078 15014 15079
subst 15023 15025 14638 15075 15080
= 14628 123
= 14627 1
+ 1 1224
+ 51 15084
* 15085 14688
+ 5 2725
+ 51 15087
* 15088 15017
= 15089 1
+ 2828 14802
+ 64 15091
+ 14688 15092
+ 2722 14804
+ 2730 15094
+ 15017 15095
= 15096 1
+ 14632 1379
+ 14630 15098
+ 2828 15099
+ 64 15100
+ 5 15101
+ 14652 6945
+ 14650 15103
+ 2722 15104
+ 2730 15105
+ 17 15106
= 15107 1
+ 5 15100
+ 64 15109
+ 17 15105
+ 2730 15111
= 15112 14664
= 15111 1
+ 5 15099
+ 2828 15115
+ 17 15104
+ 2722 15117
= 15118 14671
= 15117 1
+ 5 15098
+ 14630 15121
+ 17 15103
+ 14650 15123
= 15124 14678
+ 17 14685
+ 14652 25
= 15126 15127
spec 14279 14632 14280
spec 15128 1379 15129
refl 15122
law 15131
subst 15125 15121 15012 15130 15132
+ 17 14678
+ 14650 25
= 15134 15135
spec 14279 14630 14280
spec 15136 15098 15137
subst 15120 15122 15013 15133 15138
refl 15116
law 15140
subst 15119 15115 15013 15139 15141
+ 17 14671
+ 2722 25
= 15143 15144
spec 14279 2828 14280
spec 15145 15099 15146
subst 15114 15116 15014 15142 15147
refl 15110
law 15149
subst 15113 15109 15014 15148 15150
+ 17 14664
+ 2730 25
= 15152 15153
spec 14279 64 14280
spec 15154 15100 15155
subst 15108 15110 15015 15151 15156
+ 1379 15092
+ 5 15158
+ 6945 15095
+ 17 15160
= 15161 25
= 15160 1
+ 1379 15091
+ 64 15164
+ 6945 15094
+ 2730 15166
= 15167 14664
= 15166 1
+ 1379 14802
+ 2828 15170
+ 6945 14804
+ 2722 15172
= 15173 14671
= 15172 1
+ 1379 14632
+ 14630 15176
+ 6945 14652
+ 14650 15178
= 15179 14678
spec 6994 14632 6995
refl 15177
law 15182
subst 15180 15176 15098 15181 15183
+ 6945 14678
+ 14650 6992
= 15185 15186
+ 6956 8
+ 6956 1
+ 5 15189
= 15188 15190
all 15191
spec 34 1379 1857
spec 15192 14630 15193
spec 15187 14632 15194
subst 15175 15177 15099 15184 15195
refl 15171
law 15197
subst 15174 15170 15099 15196 15198
+ 6945 14671
+ 2722 6992
= 15200 15201
spec 15192 2828 15193
spec 15202 14802 15203
subst 15169 15171 15100 15199 15204
refl 15165
law 15206
subst 15168 15164 15100 15205 15207
+ 6945 14664
+ 2730 6992
= 15209 15210
spec 15192 64 15193
spec 15211 15091 15212
subst 15163 15165 15101 15208 15213
refl 15159
law 15215
subst 15162 15158 15101 15214 15216
+ 15017 1
+ 17 6992
= 15218 15219
spec 13967 1379 13968
spec 15220 15092 15221
subst 15097 15159 15102 15217 15222
subst 15097 15102 15015 15157 15223
* 51 14688
* 15084 14688
+ 15225 15226
* 51 15017
* 15087 15017
+ 15228 15229
= 15230 1
+ 14688 15226
+ 15017 15229
= 15233 15218
= 15229 1
+ 2828 14632
+ 14971 15236
+ 2722 14652
+ 14973 15238
= 15239 1
+ 14630 15236
+ 64 15241
+ 14650 15238
+ 2730 15243
= 15244 14664
+ 14650 14671
+ 2722 14678
= 15246 15247
+ 14734 1
+ 5 15249
= 14737 15250
all 15251
spec 34 14630 1857
spec 15252 2828 15253
spec 15248 14632 15254
refl 15242
law 15256
subst 15245 15241 15091 15255 15257
spec 14976 15236 14977
subst 15240 15242 15092 15258 15259
* 1224 14688
+ 14981 15261
* 5 15017
* 2725 15017
+ 15263 15264
= 15265 1
+ 14971 15261
+ 14973 15264
= 15268 14974
= 15264 1
* 1224 1379
+ 2843 15271
* 2725 17
* 2725 6945
+ 15273 15274
= 15275 1
+ 2828 15271
+ 2722 15274
= 15278 14671
= 15274 1
* 122 1379
* 1 15281
* 137 6945
* 5 15283
= 15284 59
= 15283 1
* 626 122
* 2820 137
= 15288 2836
refl 15287
law 15290
subst 15289 626 1379 9644 15291
= 1 15288
* 2820 1
* 137 555
= 15294 15295
spec 2862 17 2863
spec 15296 122 15297
subst 15293 15287 15281 15298 15291
subst 15286 15287 14852 15292 15299
subst 15286 14852 14631 14861 15300
refl 15282
law 15302
subst 15285 15281 14631 15301 15303
spec 2846 1379 2848
subst 15280 15282 14632 15304 15305
refl 15277
law 15307
subst 15279 15271 14632 15306 15308
+ 1 15274
= 15275 15310
= 15273 1
subst 15312 2833 2828 2842 2849
refl 15272
law 15314
subst 15311 2843 2828 15313 15315
subst 15276 15277 15236 15309 15316
* 2725 25
+ 15273 2844
= 15318 15319
* 2727 8
* 2727 5
* 2727 1
+ 15322 15323
= 15321 15324
all 15325
spec 74 1224 1857
spec 15326 5 15327
spec 15320 1379 15328
subst 15270 15272 15236 15317 15329
refl 15267
law 15331
subst 15269 15261 15236 15330 15332
+ 1 15264
= 15265 15334
refl 15262
law 15336
subst 15335 14981 14971 14986 15337
subst 15266 15267 15237 15333 15338
* 15087 1
+ 59 2844
= 15340 15341
spec 79 1224 14121
spec 15342 14688 15343
subst 15235 15262 15237 15339 15344
subst 15235 15237 15092 15260 15345
refl 15232
law 15347
subst 15234 15226 15092 15346 15348
+ 1 15229
= 15230 15350
= 15228 1
* 51 1379
+ 236 15353
* 51 6945
+ 4312 15355
= 15356 1
+ 5 15353
+ 17 15355
= 15359 25
spec 56 1379 1857
refl 15358
law 15362
subst 15360 15353 1379 15361 15363
+ 1 15355
= 15356 15365
refl 15354
law 15367
subst 15366 236 5 4661 15368
subst 15357 15358 14688 15364 15369
* 51 25
+ 4312 55
= 15371 15372
spec 3419 5 3420
spec 15373 1379 15374
subst 15352 15354 14688 15370 15375
refl 15227
law 15377
subst 15351 15225 14688 15376 15378
subst 15231 15232 15093 15349 15379
* 15088 1
+ 55 15340
= 15381 15382
spec 3439 15084 3440
spec 15383 14688 15384
subst 15090 15227 15093 15380 15385
subst 15090 15093 15015 15224 15386
* 15085 714
* 15088 14626
= 15389 15381
refl 15388
law 15391
subst 15390 714 14688 14993 15392
* 1 14626
= 14627 15394
= 299 1
+ 15084 51
+ 15087 51
= 15398 1
+ 51 1224
+ 1 15400
+ 5 229
= 15402 3387
spec 34 1 1857
spec 33 51 15404
spec 15403 1224 15405
+ 1224 51
+ 1 15407
+ 2725 51
+ 5 15409
= 15410 8
+ 2725 1
+ 1 2725
= 15412 15413
spec 15 1224 1857
spec 15414 51 15415
refl 15408
law 15417
subst 15411 15407 15400 15416 15418
+ 15087 1
+ 5 15412
= 15420 15421
spec 22 1224 14008
spec 15422 51 15423
subst 15399 15408 15401 15419 15424
subst 15399 15401 15085 15406 15425
s 15084
= 1 15398
+ 15084 0
s 15429
+ 15087 0
s 15431
= 15432 203
add0 15084
law 15434
refl 15430
law 15436
subst 15433 15429 15084 15435 15437
addS 15084 0
law 15439
subst 15399 15430 15427 15438 15440
refl 15397
law 15442
subst 15428 15397 15427 15441 15443
= 299 203
= 298 1
* 4645 1
* 4647 5
= 15448 1
+ 55 555
+ 236 1081
= 15451 1
+ 1 555
+ 5 1081
= 15454 8
refl 15453
law 15456
subst 15455 555 1224 2854 15457
+ 1 1081
= 15451 15459
refl 15450
law 15461
subst 15460 55 1 4356 15462
subst 15452 15453 15084 15458 15463
spec 4668 1 4669
subst 15449 15450 15084 15464 15465
= 298 64
refl 475
law 15468
subst 15467 295 4645 4698 15469
subst 15446 15447 15084 15466 15470
refl 713
law 15472
subst 15445 475 15084 15471 15473
subst 15396 15427 15397 15444 15474
subst 15396 15397 15085 15426 15475
refl 715
law 15477
subst 15395 713 15085 15476 15478
subst 15083 15388 15086 15393 15479
subst 15083 15086 15015 15387 15480
refl 716
law 15482
subst 15082 715 15015 15481 15483
subst 14629 15016 14638 15081 15484
subst 14629 14638 720 15011 15485
gen 15486
gen 15487
gen 15488
gen 15489
mp 725 14625 15490
intro 15491
imp 492 13426
all 15493
imp 15494 89
all 15495
imp 15496 89
imp 214 15497
all 15498
spec 15498 1 1857
mp 102 15500 4413
intro 15501
imp 474 13426
all 15503
imp 15504 89
all 15505
imp 15506 89
imp 394 15507
imp 15498 15508
all 15509
imp 3107 703
all 15511
imp 15512 89
all 15513
imp 15514 89
imp 107 15515
ind 15498
* 6 122
s 15518
* 15519 1
* 257 0
s 15521
= 15520 15522
imp 15523 89
all 15524
imp 15525 89
imp 3107 15526
all 15527
spec 15513 0 1857
mp 15528 15529 3130
intro 15530
intro 15531
mp 15516 15517 15532
spec 12640 5 12641
mp 112 15534 12643
mp 394 15535 1857
mp 214 1857 15536
= 7 297
imp 15538 89
all 15539
imp 15540 89
* 12121 17
s 15542
= 13436 15543
imp 15544 89
all 15545
imp 15546 89
imp 15541 15547
all 15548
imp 15549 89
all 15550
imp 15551 89
* 657 5
= 15553 13642
imp 15554 89
all 15555
imp 15556 89
imp 15557 89
all 15558
* 782 5
= 15560 13653
imp 15561 89
all 15562
imp 15563 89
imp 15564 89
all 15565
imp 15566 89
imp 1752 15567
imp 4024 15568
imp 12119 15569
imp 2595 15570
imp 11699 12169
imp 233 15572
all 15573
* 931 5
s 13678
= 15575 15576
imp 15577 89
all 15578
imp 15579 89
imp 15580 89
all 15581
imp 15582 89
imp 394 15583
imp 12250 15584
imp 15574 15585
imp 12165 15586
all 15587
= 229 271
imp 15589 89
all 15590
imp 15591 89
= 59 343
imp 15593 89
all 15594
imp 15595 89
imp 641 15596
imp 233 15597
all 15598
* 963 5
* 11401 1
s 15601
= 15600 15602
imp 15603 89
all 15604
imp 15605 89
imp 15606 89
all 15607
imp 15608 89
imp 394 15609
imp 652 15610
imp 15599 15611
imp 15592 15612
all 15613
all 15614
spec 673 122 1857
spec 15615 17 15616
spec 15588 17 15617
spec 15571 5 15618
mp 637 15619 1857
mp 648 15620 1857
mp 4020 15621 4061
mp 984 15622 1857
= 7 829
imp 15624 89
all 15625
imp 15626 89
* 13783 17
s 15628
= 13811 15629
imp 15630 89
all 15631
imp 15632 89
imp 15627 15633
all 15634
imp 15635 89
all 15636
imp 15637 89
= 7 1002
imp 15639 89
all 15640
imp 15641 89
* 12394 1
* 12425 17
s 15644
= 15643 15645
imp 15646 89
all 15647
imp 15648 89
imp 15642 15649
all 15650
imp 15651 89
all 15652
imp 15653 89
* 137 15629
+ 15655 17
* 13783 15656
s 15657
= 13811 15658
imp 15659 89
all 15660
imp 15661 89
imp 15627 15662
all 15663
* 17 13642
+ 15665 1
spec 15652 15666 1857
* 963 1
= 15668 5
imp 15669 89
all 15670
imp 15671 89
s 13888
* 13485 15673
* 122 15673
+ 15675 5
* 12121 15676
s 15677
= 1 15658
* 13783 1
s 15680
* 137 15681
+ 15682 1
* 13783 15683
s 15684
* 13785 15681
= 15685 15686
* 12425 1
s 15688
* 5 15689
+ 15690 1
* 12425 15691
s 15692
* 12425 5
s 15694
* 15695 15689
= 15693 15696
all 15697
spec 684 12121 1857
spec 15698 122 15699
spec 15687 5 15700
refl 15678
law 15702
subst 15679 15678 15674 15701 15703
imp 2498 89
* 13785 15629
= 13811 15706
imp 15707 89
all 15708
imp 15709 89
* 12425 325
s 15711
= 15668 15712
imp 15713 89
all 15714
imp 15715 89
* 15712 5
= 15668 15717
imp 15718 89
all 15719
imp 15720 89
imp 15716 15721
= 13735 17
imp 15723 89
all 15724
imp 15725 89
= 13735 69
imp 15727 89
all 15728
imp 15729 89
imp 15726 15730
all 15731
* 203 251
s 15733
spec 566 15734 1857
spec 15732 13485 15735
spec 15722 15673 15736
= 15643 15712
imp 15738 89
all 15739
imp 15740 89
imp 2599 15741
spec 15742 1 1857
spec 219 137 5272
spec 227 1 1857
spec 226 137 15745
mp 15627 15746 1857
mp 11544 15744 15747
mp 15705 15748 1857
mp 2515 15743 15749
mp 13815 15737 15750
mp 15710 1857 15751
intro 15752
* 12425 122
s 15754
* 15712 15755
= 15643 15756
imp 15757 89
all 15758
imp 15759 89
subst 1500 1 137 1857 2222
* 1002 343
s 15762
* 15763 1
= 15764 5
imp 15765 89
all 15766
imp 15767 89
* 15673 13485
= 1 15706
* 13785 1
* 1 13785
= 15771 15772
spec 66 13485 1857
spec 15773 15673 15774
refl 15674
law 15776
subst 15770 15674 15769 15775 15777
* 11371 1
= 15779 15629
imp 15780 89
all 15781
imp 15782 89
= 15764 15755
imp 15784 89
all 15785
imp 15786 89
* 15755 5
= 15764 15788
imp 15789 89
all 15790
imp 15791 89
imp 15787 15792
* 2342 395
s 15794
* 15795 1
= 15796 17
imp 15797 89
all 15798
imp 15799 89
= 15796 69
imp 15801 89
all 15802
imp 15803 89
imp 15800 15804
all 15805
spec 566 11342 1857
spec 15806 15673 15807
spec 15793 13485 15808
* 11342 17
= 15810 15673
spec 15781 17 1857
mp 15811 15812 1857
intro 15813
mp 15783 15809 15814
subst 15768 15769 15674 15778 15815
subst 15760 137 1 15761 15816
mp 15710 1857 15817
intro 15818
mp 15705 15753 15819
intro 15820
dne 15821
subst 15672 15674 15678 15704 15822
intro 15823
gen 15824
mp 15664 15667 15825
intro 15826
mp 15654 1857 15827
intro 15828
gen 15829
mp 15556 1857 15830
intro 15831
dne 15832
mp 15638 1857 15833
intro 15834
gen 15835
mp 15559 15623 15836
intro 15837
dne 15838
mp 15552 1857 15839
intro 15840
gen 15841
mp 15496 15537 15842
intro 15843
dne 15844
intro 15845
intro 15846
gen 15847
mp 15510 15533 15848
mp 15499 15502 15849
intro 15850
intro 15851
gen 15852
gen 15853
mp 712 15492 15854
intro 15855
* 17 4465
+ 15857 5
* 122 15858
s 15859
= 15860 1
* 5 1673
* 1 15862
+ 2852 2730
+ 15863 15864
+ 51 15865
s 626
* 15867 4465
= 1 15868
= 15868 1
+ 51 2730
+ 51 2852
* 15871 15872
+ 51 1379
* 15874 4499
= 15875 1
+ 15863 2730
+ 15872 15877
* 5 14631
+ 15879 1379
+ 4499 15880
= 15881 1
+ 2852 15877
+ 51 15883
+ 2827 15880
+ 51 15885
= 15886 229
+ 15879 1
+ 2827 15888
+ 2827 1
+ 15879 15890
= 15889 15891
+ 1377 8
+ 5 4503
= 15893 15894
all 15895
spec 34 2852 1857
spec 15896 15863 15897
spec 15892 2730 15898
refl 15884
law 15900
subst 15887 15883 15865 15899 15901
+ 4499 1
+ 51 15890
= 15903 15904
spec 3389 2852 3390
spec 15905 15877 15906
subst 15882 15884 15866 15902 15907
* 51 15872
* 2730 15872
+ 15909 15910
* 51 4499
* 1379 4499
+ 15912 15913
= 15914 1
+ 15872 15910
+ 4499 15913
= 15917 15903
= 15913 1
+ 2730 15863
+ 1379 1
+ 1 1379
= 15921 15922
spec 15 2730 1857
spec 15923 15863 15924
* 2730 2852
+ 14918 15926
* 1379 51
* 1379 2827
+ 15928 15929
= 15930 1
+ 2730 15926
+ 1379 15929
= 15933 15921
= 15929 1
* 1 1673
* 5 15936
* 5 3844
* 17 15938
= 15939 1
* 64 1673
spec 2884 1673 2885
* 59 1673
* 69 3844
* 1 3844
= 15944 15945
refl 15943
law 15947
subst 15946 59 64 2873 15948
= 1 15944
spec 84 1673 2893
subst 15950 15943 15937 15951 15948
subst 15940 15943 15941 15949 15952
subst 15940 15941 15863 15942 15953
* 17 2852
* 5 15955
* 122 2827
* 17 15957
= 15958 70
= 15957 1
* 2852 17
spec 7061 17 7062
* 70 17
* 158 122
= 15964 1224
refl 15963
law 15966
subst 15965 70 2852 7038 15967
= 1 15964
spec 2737 17 7071
subst 15969 15963 15955 15970 15967
subst 15960 15963 15961 15968 15971
subst 15960 15961 15936 15962 15972
refl 15956
law 15974
subst 15959 15955 15936 15973 15975
spec 2734 2852 2740
subst 15935 15956 15937 15976 15977
subst 15935 15937 15863 15954 15978
refl 15932
law 15980
subst 15934 15926 15863 15979 15981
+ 1 15929
= 15930 15983
spec 53 2730 1857
refl 15927
law 15986
subst 15984 14918 2730 15985 15987
subst 15931 15932 15920 15982 15988
* 1379 229
+ 15928 2732
= 15990 15991
* 6945 8
* 6945 5
+ 15994 14857
= 15993 15995
all 15996
spec 74 2730 1857
spec 15997 51 15998
spec 15992 2852 15999
subst 15919 15927 15920 15989 16000
subst 15919 15920 15877 15925 16001
refl 15916
law 16003
subst 15918 15910 15877 16002 16004
+ 1 15913
= 15914 16006
= 15912 1
* 51 2852
+ 1564 16009
* 51 2827
+ 1564 16011
= 16012 1
+ 51 16009
+ 51 16011
= 16015 229
spec 56 2852 1857
refl 16014
law 16018
subst 16016 16009 2852 16017 16019
+ 1 16011
= 16012 16021
refl 16010
law 16023
subst 16022 1564 51 3403 16024
subst 16013 16014 15872 16020 16025
spec 3415 2852 3421
subst 16008 16010 15872 16026 16027
refl 15911
law 16029
subst 16007 15909 15872 16028 16030
subst 15915 15916 15878 16005 16031
* 15874 1
+ 55 2732
= 16033 16034
spec 3439 2730 3440
spec 16035 15872 16036
subst 15876 15911 15878 16032 16037
subst 15876 15878 15866 15908 16038
* 15871 675
* 15874 4465
= 16041 16033
= 4465 1
+ 2852 51
+ 1 2827
= 15890 16045
spec 15 2852 1857
spec 16046 51 16047
s 2852
= 1 4502
= 4502 1
+ 2852 0
s 16052
= 4519 203
add0 2852
law 16055
refl 16053
law 16057
subst 16054 16052 2852 16056 16058
addS 2852 0
law 16060
subst 16051 16053 16049 16059 16061
refl 16044
law 16063
subst 16050 16044 16049 16062 16064
= 4465 203
refl 675
law 16067
subst 16066 70 2852 7038 16068
subst 16043 16049 16044 16065 16069
subst 16043 16044 15872 16048 16070
refl 16040
law 16072
subst 16042 675 15872 16071 16073
* 1 4465
= 15868 16075
= 15867 1
+ 2730 51
spec 15923 51 15924
s 2730
+ 1379 51
= 1 16081
= 16081 1
+ 2730 0
s 16084
+ 1379 0
s 16086
= 16087 203
add0 2730
law 16089
refl 16085
law 16091
subst 16088 16084 2730 16090 16092
addS 2730 0
law 16094
subst 16083 16085 16080 16093 16095
refl 16078
law 16097
subst 16082 16078 16080 16096 16098
= 15867 203
refl 680
law 16101
subst 16100 69 2730 2748 16102
subst 16077 16080 16078 16099 16103
subst 16077 16078 15871 16079 16104
refl 681
law 16106
subst 16076 680 15871 16105 16107
subst 15870 16040 15873 16074 16108
subst 15870 15873 15866 16039 16109
subst 15869 681 15866 16110 16107
+ 15865 51
+ 2827 1379
+ 15879 16113
+ 16114 51
= 16115 1
+ 51 15864
+ 15863 16117
+ 15879 229
+ 51 15888
= 16119 16120
* 17 14651
+ 16122 8
+ 16122 1
+ 5 16124
= 16123 16125
all 16126
spec 34 15863 1857
spec 16127 51 16128
spec 16121 15864 16129
+ 15864 51
+ 15863 16131
+ 16113 51
+ 15879 16133
= 16134 15888
= 16133 1
+ 2852 15871
+ 2827 229
= 16138 15904
spec 15896 51 15897
spec 16139 2730 16140
+ 2852 16078
+ 2827 16081
= 16143 15890
refl 16142
law 16145
subst 16144 16078 15871 16079 16146
+ 16113 1
+ 2827 15921
= 16148 16149
+ 1377 5
+ 16151 1
= 16152 15893
all 16153
spec 23 2852 1857
spec 16154 2730 16155
spec 16150 51 16156
subst 16136 16142 16137 16147 16157
subst 16136 16137 16117 16141 16158
refl 16132
law 16160
subst 16135 16131 16117 16159 16161
+ 16114 1
+ 15879 16148
= 16163 16164
+ 16122 5
+ 16166 1
= 16167 16123
all 16168
spec 23 15863 1857
spec 16169 15864 16170
spec 16165 51 16171
subst 16116 16132 16118 16162 16172
subst 16116 16118 15866 16130 16173
s 15865
= 1 16115
+ 15865 0
s 16177
+ 16114 0
s 16179
= 16180 203
add0 15865
law 16182
refl 16178
law 16184
subst 16181 16177 15865 16183 16185
addS 15865 0
law 16187
subst 16116 16178 16175 16186 16188
refl 16112
law 16190
subst 16176 16112 16175 16189 16191
= 15860 203
= 15859 1
* 1 2730
+ 16195 5
+ 1 16196
* 17 16197
* 5 1379
+ 16199 17
+ 5 16200
* 122 16201
= 16202 1
* 17 16196
+ 70 16204
* 122 16200
+ 158 16206
= 16207 1
+ 2852 16204
+ 2827 16206
= 16210 15890
= 16206 1
* 17 16195
+ 16213 69
* 122 16199
+ 16215 626
= 16216 1
+ 15863 69
+ 15879 626
= 16219 15888
refl 16218
law 16221
subst 16220 69 2730 2748 16222
+ 1 626
= 16216 16224
= 16215 1
* 17 2730
* 1 16227
* 5 15281
= 16229 59
= 15281 1
* 2730 17
spec 2734 17 2740
* 69 17
= 15287 1224
refl 16234
law 16236
subst 16235 69 2730 2748 16237
= 1 15287
spec 2755 17 2761
subst 16239 16234 16227 16240 16237
subst 16231 16234 16232 16238 16241
subst 16231 16232 15862 16233 16242
refl 16228
law 16244
subst 16230 16227 15862 16243 16245
* 2852 2730
spec 7061 2730 7062
* 70 2730
* 158 1379
= 16250 14630
refl 16249
law 16252
subst 16251 70 2852 7038 16253
= 1 16250
spec 2737 2730 7071
subst 16255 16249 16213 16256 16253
subst 16226 16249 16247 16254 16257
subst 16226 16247 16228 16248 16258
subst 16226 16228 15863 16246 16259
refl 16214
law 16261
subst 16225 16213 15863 16260 16262
subst 16217 16218 15877 16223 16263
+ 16199 1
* 122 16265
+ 16215 555
= 16266 16267
spec 7086 16195 7087
spec 16268 5 16269
subst 16212 16214 15877 16264 16270
refl 16209
law 16272
subst 16211 16204 15877 16271 16273
+ 1 16206
= 16207 16275
refl 16205
law 16277
subst 16276 70 2852 7038 16278
subst 16208 16209 15883 16274 16279
spec 7086 1 7087
spec 6057 16196 16281
subst 16203 16205 15883 16280 16282
subst 16203 15883 15865 15899 16283
= 15859 555
= 15858 1
+ 16196 1
+ 16200 5
= 16288 1
+ 16195 13
+ 16199 8
+ 5 16265
= 16291 16292
* 17 6945
+ 16294 8
+ 16294 1
+ 5 16296
= 16295 16297
all 16298
spec 34 16195 1857
spec 16299 1 16300
spec 16293 5 16301
+ 16195 8
+ 16199 18
= 16304 16265
refl 16303
law 16306
subst 16305 8 13 14237 16307
+ 16200 1
+ 16199 25
= 16309 16310
+ 16294 5
+ 16312 1
= 16313 16295
all 16314
spec 23 16195 1857
spec 16315 5 16316
spec 16311 1 16317
subst 16289 16303 16290 16308 16318
subst 16289 16290 16197 16302 16319
= 15858 13
= 15857 1
* 5 15872
* 17 4499
= 16324 1
+ 5 16195
spec 6034 16195 6035
* 5 2852
+ 5009 16328
* 17 2827
+ 6037 16330
= 16331 1
+ 5 16328
+ 17 16330
= 16334 25
= 16330 1
* 64 17
spec 2884 17 2885
* 59 17
* 69 122
= 16340 1224
refl 16339
law 16342
subst 16341 59 64 2873 16343
= 1 16340
spec 84 17 2893
subst 16345 16339 16328 16346 16343
subst 16336 16339 16337 16344 16347
subst 16336 16337 16195 16338 16348
refl 16333
law 16350
subst 16335 16328 16195 16349 16351
+ 1 16330
= 16331 16353
refl 16329
law 16355
subst 16354 5009 5 2224 16356
subst 16332 16333 16326 16352 16357
spec 6054 2852 6060
subst 16325 16329 16326 16358 16359
subst 16325 16326 16196 16327 16360
= 15857 70
refl 676
law 16363
subst 16362 675 15872 16071 16364
subst 16322 16323 16196 16361 16365
refl 677
law 16367
subst 16321 676 16196 16366 16368
subst 16286 16287 16197 16320 16369
refl 678
law 16371
subst 16285 677 16197 16370 16372
subst 16194 16198 15865 16284 16373
refl 679
law 16375
subst 16193 678 15865 16374 16376
subst 15861 16175 16112 16192 16377
subst 15861 16112 15866 16174 16378
subst 15861 15866 681 16111 16379
gen 16380
gen 16381
gen 16382
mp 685 15856 16383
intro 16384
* 10720 5
* 11342 1
s 16387
= 16386 16388
imp 16389 89
all 16390
imp 16391 89
imp 16392 89
all 16393
imp 16394 89
= 58 325
imp 16396 89
all 16397
spec 12118 203 1857
spec 469 1 1857
mp 469 16399 16400
imp 900 196
imp 2174 16402
spec 3120 17 3121
spec 16403 122 16404
+ 203 5
= 16406 17
spec 490 5 1857
+ 6 17
= 16409 1
+ 51 13
+ 178 5
= 1 16412
= 16412 1
+ 8308 5
= 16415 1
+ 51 18
= 16417 229
refl 3387
law 16419
subst 16418 8 13 14237 16420
+ 8308 1
+ 51 25
= 16422 16423
spec 3389 5 3390
spec 16424 1 16425
subst 16416 3387 16411 16421 16426
= 16412 13
= 178 1
spec 6034 51 6035
= 1 8332
= 8332 1
= 8339 203
add0 5
law 16434
refl 4342
law 16436
subst 16433 4341 5 16435 16437
addS 5 0
law 16439
subst 16432 4342 6 16438 16440
refl 4337
law 16442
subst 16431 4337 6 16441 16443
subst 16429 4337 3385 16430 16444
refl 7
law 16446
subst 16428 6 3385 16445 16447
subst 16414 3386 16411 16427 16448
subst 16413 7 16411 16449 16447
+ 229 5
spec 3388 5 4996
= 16409 42
refl 16406
law 16454
subst 16453 203 229 4363 16455
subst 16410 16451 16411 16452 16456
subst 16410 16411 7 16450 16457
subst 16410 7 17 1857 16458
mp 16407 16408 16459
intro 16460
mp 492 16405 16461
mp 3916 16462 1857
mp 1752 16401 16463
* 12272 5
s 15779
= 16465 16466
imp 16467 89
all 16468
imp 16469 89
imp 16470 89
all 16471
imp 16472 89
* 10720 1
* 10719 10719
* 10719 16475
s 16476
= 16474 16477
imp 16478 89
all 16479
= 229 10719
imp 16481 89
all 16482
imp 16483 89
spec 624 653 1857
= 229 298
imp 16486 89
all 16487
imp 16488 89
imp 233 16489
imp 13589 16490
spec 553 178 1857
spec 16491 325 16492
mp 13585 16493 13620
mp 12165 16494 1857
mp 16484 16485 16495
* 829 343
s 16497
* 16498 5
s 15764
= 16499 16500
imp 16501 89
all 16502
imp 16503 89
imp 16504 89
all 16505
imp 16506 89
* 297 12271
* 4194 16508
+ 16509 5
* 12272 16510
= 16511 16466
imp 16512 89
all 16513
imp 16514 89
* 295 10719
* 4464 16516
+ 16517 1
spec 16505 16518 1857
* 10720 16518
* 11342 16517
s 16521
= 16520 16522
spec 16513 16517 1857
= 16511 1
* 10720 16517
+ 16526 16474
* 12272 16509
+ 16528 16465
= 16529 1
+ 16526 16477
* 12271 12271
* 12271 16532
s 16533
+ 16528 16534
= 16535 1
* 781 16517
s 16537
+ 16526 16538
* 11280 16509
s 16540
+ 16528 16541
= 16542 1
+ 10720 781
* 16544 16517
s 16545
+ 12272 11280
* 16547 16509
s 16548
* 1 16509
s 16550
= 16549 16551
= 1 11371
= 11371 1
+ 295 178
* 16555 251
s 16556
+ 297 295
* 16558 271
s 16559
= 16560 1
+ 10719 781
s 16562
= 1 16547
+ 12272 1
+ 12271 1
s 16566
= 16565 16567
spec 11 10719 1857
spec 16568 781 16569
refl 16544
law 16571
subst 16564 16544 16563 16570 16572
= 16560 203
* 16558 1
+ 836 475
= 16575 16576
+ 829 5
* 16578 1
+ 12867 59
= 16579 16580
all 16581
spec 80 295 1857
spec 16582 178 16583
spec 16577 251 16584
refl 16557
law 16586
subst 16574 16556 16562 16585 16587
subst 16561 16563 16544 16573 16588
s 8153
= 11371 16590
+ 295 17
s 16592
= 1 16558
addS 295 17
law 16595
refl 16555
law 16597
subst 16594 16555 16593 16596 16598
= 829 203
+ 297 122
= 1 16601
refl 16592
law 16603
subst 16602 16592 137 1857 16604
refl 297
law 16606
subst 16600 137 16592 16605 16607
subst 14208 16593 16555 16599 16608
refl 11342
law 16610
subst 16591 297 16555 16609 16611
subst 16554 16557 16544 16589 16612
subst 16553 11342 16544 16613 16611
refl 16546
law 16615
subst 16552 16544 11342 16614 16616
+ 16526 16537
s 16618
+ 16528 16540
s 16620
= 16621 203
= 1 16548
* 16547 1
* 12272 1
* 11280 1
+ 16625 16626
= 16624 16627
+ 16498 5
* 16629 1
* 16498 1
+ 16631 59
= 16630 16632
all 16633
spec 80 10720 1857
spec 16634 781 16635
spec 16628 16517 16636
refl 16545
law 16638
subst 16623 16545 16618 16637 16639
refl 16619
law 16641
subst 16622 16618 16545 16640 16642
addS 16526 16537
law 16644
subst 16543 16619 16546 16643 16645
subst 16543 16546 16522 16617 16646
+ 16528 203
= 16535 16648
= 1 16540
= 16540 1
* 178 4464
* 251 16516
* 16652 16653
* 271 16508
* 1 16655
= 16656 16533
* 295 4194
= 1 16658
= 16658 1
* 178 5
* 295 16661
* 297 4185
= 16663 836
refl 16662
law 16665
subst 16664 16661 251 1857 16666
+ 16199 2827
+ 2730 16668
+ 5 16669
= 1 16663
= 16663 1
+ 5 2730
* 4645 16673
* 4647 14633
= 16675 1
+ 16673 16668
+ 14633 1
+ 17 15921
= 16678 16679
spec 13967 2730 13968
spec 16680 16668 16681
* 51 16673
* 122 16673
+ 16683 16684
* 51 14633
* 137 14633
+ 16686 16687
= 16688 1
+ 16673 16684
+ 14633 16687
= 16691 16678
= 16687 1
+ 2827 16199
spec 4505 16199 4506
* 122 2730
+ 158 16696
* 137 1379
+ 156 16698
= 16699 1
+ 2827 16696
+ 1377 16698
= 16702 4503
= 16698 1
* 5 626
* 17 2820
= 16706 70
refl 16705
law 16708
subst 16707 626 1379 9644 16709
* 2827 17
* 1377 1
* 17 1083
= 16712 16713
spec 2738 122 2739
spec 16714 17 16715
* 158 17
* 156 122
= 16718 1224
refl 16717
law 16720
subst 16719 158 2827 2839 16721
= 1 16718
* 156 1
* 137 70
= 16724 16725
spec 2862 5 2863
spec 16726 17 16727
subst 16723 16717 16696 16728 16721
subst 16704 16717 16711 16722 16729
subst 16704 16711 16705 16716 16730
subst 16704 16705 16199 16710 16731
refl 16701
law 16733
subst 16703 16696 16199 16732 16734
+ 1 16698
= 16699 16736
refl 16697
law 16738
subst 16737 158 2827 2839 16739
subst 16700 16701 16694 16735 16740
* 137 25
+ 156 1083
= 16742 16743
* 325 8
+ 326 328
= 16745 16746
all 16747
spec 74 122 1857
spec 16748 5 16749
spec 16744 2730 16750
subst 16693 16697 16694 16741 16751
subst 16693 16694 16668 16695 16752
refl 16690
law 16754
subst 16692 16684 16668 16753 16755
+ 1 16687
= 16688 16757
= 16686 1
* 51 2730
+ 236 16760
+ 4312 15353
= 16762 1
+ 5 16760
+ 17 15353
= 16765 25
spec 56 2730 1857
refl 16764
law 16768
subst 16766 16760 2730 16767 16769
+ 1 15353
= 16762 16771
refl 16761
law 16773
subst 16772 236 5 4661 16774
subst 16763 16764 16673 16770 16775
spec 15373 2730 15374
subst 16759 16761 16673 16776 16777
refl 16685
law 16779
subst 16758 16683 16673 16778 16780
subst 16689 16690 16677 16756 16781
spec 4668 16673 4669
subst 16676 16685 16677 16782 16783
subst 16676 16677 16670 16682 16784
* 4645 16661
* 4647 4185
= 16787 4666
= 4185 1
* 8308 5
* 4645 17
= 16791 1
+ 236 69
+ 4312 626
= 16794 1
+ 5 69
+ 17 626
= 16797 25
refl 16796
law 16799
subst 16798 69 2730 2748 16800
= 16794 16224
refl 16793
law 16803
subst 16802 236 5 4661 16804
subst 16795 16796 16673 16801 16805
= 15447 15450
spec 3439 17 3440
spec 16807 5 16808
subst 16792 16793 16673 16806 16809
= 4185 2852
refl 16661
law 16812
subst 16811 178 8308 8350 16813
subst 16789 16790 16673 16810 16814
refl 16786
law 16816
subst 16788 16661 16673 16815 16817
* 1 4185
= 16663 16819
subst 16820 295 4645 4698 16666
subst 16672 16786 16674 16818 16821
subst 16672 16674 16670 16785 16822
subst 16671 16662 16670 16823 16666
* 8308 4642
+ 17 1377
* 4645 16826
= 16827 1
+ 2730 16199
+ 4642 16829
+ 1379 16294
+ 16826 16831
= 16832 1
+ 2827 16829
+ 5 16834
+ 1377 16831
+ 17 16836
= 16837 25
= 16836 1
+ 2730 16694
+ 1377 16294
+ 1379 16841
= 16842 15921
refl 16840
law 16844
subst 16843 16694 16668 16695 16845
+ 1377 15921
+ 1379 4503
= 16847 16848
+ 1010 8
+ 5 7165
= 16850 16851
all 16852
spec 34 2827 1857
spec 16853 2730 16854
spec 16849 16199 16855
subst 16839 16840 16669 16846 16856
refl 16835
law 16858
subst 16838 16834 16669 16857 16859
+ 16826 1
+ 17 4503
= 16861 16862
spec 13967 2827 13968
spec 16863 16829 16864
subst 16833 16835 16670 16860 16865
* 51 4642
* 17 4642
+ 16867 16868
* 51 16826
* 122 16826
+ 16870 16871
= 16872 1
+ 4642 16868
+ 16826 16871
= 16875 16861
= 16871 1
+ 69 16330
* 122 1377
+ 626 16879
= 16880 1
+ 2730 16330
+ 1379 16879
= 16883 15921
= 16879 1
* 2730 122
spec 2734 122 2740
* 626 137
= 16888 2836
refl 16340
law 16890
subst 16889 69 2730 2748 16891
= 1 16888
spec 2755 122 2761
subst 16893 16340 16330 16894 16891
subst 16885 16340 16886 16892 16895
subst 16885 16886 16199 16887 16896
refl 16882
law 16898
subst 16884 16330 16199 16897 16899
+ 1 16879
= 16880 16901
refl 16878
law 16903
subst 16902 69 2730 2748 16904
subst 16881 16882 16829 16900 16905
* 122 25
+ 626 555
= 16907 16908
spec 7086 5 7087
spec 16909 2827 16910
subst 16877 16878 16829 16906 16911
refl 16874
law 16913
subst 16876 16868 16829 16912 16914
+ 1 16871
= 16872 16916
= 16870 1
+ 236 16011
* 51 1377
+ 4312 16920
= 16921 1
+ 5 16011
+ 17 16920
= 16924 25
spec 56 2827 1857
refl 16923
law 16927
subst 16925 16011 2827 16926 16928
+ 1 16920
= 16921 16930
refl 16919
law 16932
subst 16931 236 5 4661 16933
subst 16922 16923 4642 16929 16934
spec 15373 2827 15374
subst 16918 16919 4642 16935 16936
refl 16869
law 16938
subst 16917 16867 4642 16937 16939
subst 16873 16874 16830 16915 16940
spec 16807 4642 16808
subst 16828 16869 16830 16941 16942
subst 16828 16830 16670 16866 16943
* 8308 4464
* 4645 4194
= 16946 15447
refl 16945
law 16948
subst 16947 4464 4642 4702 16949
* 1 4194
= 16658 16951
refl 16652
law 16953
subst 16952 178 8308 8350 16954
subst 16660 16945 16825 16950 16955
subst 16660 16825 16670 16944 16956
subst 16660 16670 16662 16824 16957
subst 16660 16662 10719 16667 16958
subst 16659 16652 10719 16959 16954
* 12271 1
= 16961 16533
= 1 16655
= 16655 1
* 251 295
* 16965 10719
* 271 297
* 16967 12271
* 1 12271
= 16968 16969
= 428 8153
spec 66 251 1857
spec 16971 295 16972
refl 16966
law 16974
subst 16970 16965 10719 16973 16975
= 1 16968
* 16967 1
* 271 836
= 16978 16979
* 1829 1
* 343 59
= 16981 16982
all 16983
spec 86 251 1857
spec 16984 295 16985
spec 16980 10719 16986
subst 16977 16966 16653 16987 16975
subst 16964 16966 16475 16976 16988
refl 16653
law 16990
subst 16963 16653 16475 16989 16991
refl 16476
law 16993
subst 16962 16475 16653 16992 16994
subst 16657 10719 16652 16960 16995
* 4194 1
* 11280 16997
* 16658 428
= 16998 16999
* 11326 59
* 298 1831
= 17001 17002
all 17003
* 3657 59
* 1197 70
= 17005 17006
all 17007
all 17008
spec 632 178 1857
spec 17009 251 17010
spec 17004 4464 17011
spec 17000 16516 17012
subst 16651 16654 16476 16996 17013
refl 16537
law 17015
subst 16650 16537 16476 17014 17016
refl 16531
law 17018
subst 16649 16476 16537 17017 17019
subst 16536 16539 16522 16647 17020
+ 16528 1
= 16529 17022
refl 16527
law 17024
subst 17023 16474 16477 1857 17025
subst 16530 16531 16522 17021 17026
+ 16509 1
* 12272 17028
+ 16528 16625
= 17029 17030
* 16498 8
+ 16499 16631
= 17032 17033
all 17034
spec 74 10720 1857
spec 17035 16517 17036
spec 17031 1 17037
subst 16525 16527 16522 17027 17038
mp 16523 16524 17039
intro 17040
mp 16515 16519 17041
intro 17042
mp 16507 1857 17043
intro 17044
gen 17045
mp 16480 16496 17046
intro 17047
dne 17048
mp 16473 1857 17049
intro 17050
gen 17051
mp 16398 16464 17052
intro 17053
dne 17054
mp 16395 1857 17055
intro 17056
gen 17057
mp 393 1857 17058
intro 17059
dne 17060
intro 17061
intro 17062
intro 17063
intro 17064
gen 17065
gen 17066
gen 17067
gen 17068
mp 674 16385 17069
intro 17070
* 2820 69
= 17072 1
* 122 83
* 122 69
* 137 17075
= 17076 1
* 122 2883
* 156 158
= 1 17079
spec 16726 70 16727
refl 628
law 17082
subst 17080 628 17078 17081 17083
= 17076 1083
= 17075 1
* 17 158
= 1 17087
= 17087 1
= 17087 70
refl 2883
law 17091
subst 17090 70 2852 7038 17092
subst 17089 16328 16195 16349 17093
subst 17088 2883 16195 17094 17092
* 17 64
= 16696 1
* 1 69
= 16705 59
refl 17098
law 17100
subst 17099 69 2730 2748 17101
* 2852 5
spec 7061 5 7062
* 70 5
= 16717 2852
refl 17105
law 17107
subst 17106 70 2852 7038 17108
= 1 16717
spec 2737 5 7071
subst 17110 17105 17096 17111 17108
subst 17097 17105 17103 17109 17112
subst 17097 17103 17098 17104 17113
subst 17097 17098 16195 17102 17114
= 17075 555
refl 83
law 17117
subst 17116 59 64 2873 17118
subst 17086 17096 16195 17115 17119
subst 17086 16195 2883 17095 17120
refl 17074
law 17122
subst 17085 83 2883 17121 17123
subst 17077 17078 628 17084 17124
spec 15296 59 15297
subst 17073 17074 628 17125 17126
gen 17127
gen 17128
gen 17129
gen 17130
mp 633 17071 17131
intro 17132
spec 464 1 1857
mp 233 17134 1857
* 178 1
* 17 1673
s 17137
= 17136 17138
imp 17139 89
all 17140
imp 17141 89
s 59
* 6 17143
= 17144 619
spec 17140 17143 1857
s 64
* 203 17147
* 1 3643
s 17149
= 17148 17150
subst 1713 5 203 1857 4780
* 6 5
s 17153
* 4883 17154
= 17155 1
+ 3643 17149
+ 3643 17157
+ 3643 17158
+ 1 17159
+ 1 17160
+ 1 17161
+ 51 17162
+ 51 17163
* 203 4145
s 17165
* 6 1578
s 17167
= 1 17168
= 17168 1
+ 17163 51
+ 617 618
+ 617 17172
+ 617 17173
+ 5 17174
+ 5 17175
+ 5 17176
+ 51 17177
+ 17178 51
= 17179 1
+ 17162 51
+ 51 17181
+ 17177 51
+ 51 17183
= 17184 229
= 17183 1
+ 51 17161
+ 1 17187
spec 15403 17161 15405
+ 17161 51
+ 1 17190
+ 17176 51
+ 5 17192
= 17193 8
= 17192 1
+ 51 17160
+ 1 17196
spec 15403 17160 15405
+ 17160 51
+ 1 17199
+ 17175 51
+ 5 17201
= 17202 8
= 17201 1
+ 51 17159
+ 1 17205
spec 15403 17159 15405
+ 17159 51
+ 1 17208
+ 17174 51
+ 5 17210
= 17211 8
= 17210 1
+ 51 17158
+ 3643 17214
+ 617 229
= 17216 5105
spec 5096 51 5097
spec 17217 17158 17218
+ 17158 51
+ 3643 17220
+ 17173 51
+ 617 17222
= 17223 1584
= 17222 1
+ 51 17157
+ 3643 17226
spec 17217 17157 17218
+ 17157 51
+ 3643 17229
+ 17172 51
+ 617 17231
= 17232 1584
= 17231 1
+ 51 17149
+ 3643 17235
spec 17217 17149 17218
+ 17149 51
+ 3643 17238
+ 618 51
+ 617 17240
= 17241 1584
+ 618 1
+ 1 618
= 17243 17244
spec 15 17149 1857
spec 17245 51 17246
refl 17239
law 17248
subst 17242 17238 17235 17247 17249
+ 17172 1
+ 617 17243
= 17251 17252
+ 1673 5
+ 17254 1
= 17255 5093
all 17256
spec 23 3643 1857
spec 17257 17149 17258
spec 17253 51 17259
subst 17234 17239 17236 17250 17260
subst 17234 17236 17226 17237 17261
refl 17230
law 17263
subst 17233 17229 17226 17262 17264
+ 17173 1
+ 617 17251
= 17266 17267
spec 17257 17157 17258
spec 17268 51 17269
subst 17225 17230 17227 17265 17270
subst 17225 17227 17214 17228 17271
refl 17221
law 17273
subst 17224 17220 17214 17272 17274
+ 17174 1
+ 617 17266
= 17276 17277
spec 17257 17158 17258
spec 17278 51 17279
subst 17213 17221 17215 17275 17280
subst 17213 17215 17205 17219 17281
refl 17209
law 17283
subst 17212 17208 17205 17282 17284
+ 17175 1
+ 5 17276
= 17286 17287
spec 22 17159 14008
spec 17288 51 17289
subst 17204 17209 17206 17285 17290
subst 17204 17206 17196 17207 17291
refl 17200
law 17293
subst 17203 17199 17196 17292 17294
+ 17176 1
+ 5 17286
= 17296 17297
spec 22 17160 14008
spec 17298 51 17299
subst 17195 17200 17197 17295 17300
subst 17195 17197 17187 17198 17301
refl 17191
law 17303
subst 17194 17190 17187 17302 17304
+ 17177 1
+ 5 17296
= 17306 17307
spec 22 17161 14008
spec 17308 51 17309
subst 17186 17191 17188 17305 17310
subst 17186 17188 17163 17189 17311
refl 17182
law 17313
subst 17185 17181 17163 17312 17314
+ 17178 1
+ 51 17306
= 17316 17317
spec 3389 17162 3390
spec 17318 51 17319
subst 17180 17182 17164 17315 17320
s 17163
= 1 17179
+ 17163 0
s 17324
+ 17178 0
s 17326
= 17327 203
add0 17163
law 17329
refl 17325
law 17331
subst 17328 17324 17163 17330 17332
addS 17163 0
law 17334
subst 17180 17325 17322 17333 17335
refl 17171
law 17337
subst 17323 17171 17322 17336 17338
= 17168 203
= 17167 1
* 229 4990
+ 5 617
+ 5 17343
+ 51 17344
* 3385 17345
= 17346 1
+ 1 17158
+ 4990 17348
+ 5 17173
+ 17345 17350
= 17351 1
+ 4989 17348
+ 51 17353
+ 17344 17350
+ 51 17355
= 17356 229
= 17355 1
+ 4988 17348
+ 1 17359
+ 17343 17350
+ 5 17361
= 17362 8
= 17361 1
+ 3643 17348
+ 1 17365
+ 617 17350
+ 5 17367
= 17368 8
spec 5092 17158 5098
refl 17366
law 17371
subst 17369 17365 17160 17370 17372
+ 17343 1
= 17374 5091
spec 22 3643 14008
spec 17375 17348 17376
subst 17364 17366 17161 17373 17377
refl 17360
law 17379
subst 17363 17359 17161 17378 17380
+ 17344 1
+ 5 17374
= 17382 17383
spec 22 4988 14008
spec 17384 17348 17385
subst 17358 17360 17162 17381 17386
refl 17354
law 17388
subst 17357 17353 17162 17387 17389
+ 17345 1
+ 51 17382
= 17391 17392
spec 3389 4989 3390
spec 17393 17348 17394
subst 17352 17354 17163 17390 17395
* 51 4990
* 1 4990
+ 17397 17398
* 51 17345
* 5 17345
+ 17400 17401
= 17402 1
+ 4990 17398
+ 17345 17401
= 17405 17391
= 17401 1
* 1 4989
+ 52 17408
* 5 17344
+ 5009 17410
= 17411 1
+ 1 17408
+ 5 17410
= 17414 8
= 17410 1
* 1 4988
+ 3643 17417
* 5 17343
+ 617 17419
= 17420 1584
* 5 8
+ 617 59
= 17422 17423
spec 73 1 5020
spec 17424 3643 17425
refl 17418
law 17427
subst 17421 17417 17157 17426 17428
spec 17424 4988 17425
subst 17416 17418 17158 17429 17430
refl 17413
law 17432
subst 17415 17408 17158 17431 17433
+ 1 17410
= 17411 17435
refl 17409
law 17437
subst 17436 52 1 5013 17438
subst 17412 17413 17348 17434 17439
spec 5019 4989 5021
subst 17407 17409 17348 17440 17441
refl 17404
law 17443
subst 17406 17398 17348 17442 17444
+ 1 17401
= 17402 17446
= 17400 1
* 51 4989
+ 1564 17449
* 51 17344
+ 1564 17451
= 17452 1
+ 51 17449
+ 51 17451
= 17455 229
= 17451 1
* 51 4988
+ 55 17458
* 51 17343
+ 236 17460
= 17461 1
+ 1 17458
+ 5 17460
= 17464 8
= 17460 1
* 51 3643
+ 55 17467
* 51 617
+ 236 17469
= 17470 1
+ 1 17467
+ 5 17469
= 17473 8
spec 56 3643 1857
refl 17472
law 17476
subst 17474 17467 3643 17475 17477
+ 1 17469
= 17470 17479
refl 17468
law 17481
subst 17480 55 1 4356 17482
subst 17471 17472 4988 17478 17483
spec 3419 1 3420
spec 3418 3643 17485
subst 17466 17468 4988 17484 17486
refl 17463
law 17488
subst 17465 17458 4988 17487 17489
+ 1 17460
= 17461 17491
refl 17459
law 17493
subst 17492 55 1 4356 17494
subst 17462 17463 4989 17490 17495
spec 3418 4988 17485
subst 17457 17459 4989 17496 17497
refl 17454
law 17499
subst 17456 17449 4989 17498 17500
+ 1 17451
= 17452 17502
refl 17450
law 17504
subst 17503 1564 51 3403 17505
subst 17453 17454 4990 17501 17506
spec 3415 4989 3421
subst 17448 17450 4990 17507 17508
refl 17399
law 17510
subst 17447 17397 4990 17509 17511
subst 17403 17404 17349 17445 17512
spec 3438 4990 5050
subst 17347 17399 17349 17513 17514
subst 17347 17349 17163 17396 17515
* 229 4145
* 3385 1578
= 17518 3436
refl 17517
law 17520
subst 17519 4145 4990 5066 17521
* 1 1578
= 17167 17523
refl 17165
law 17525
subst 17524 203 229 4363 17526
subst 17341 17517 17342 17522 17527
subst 17341 17342 17163 17516 17528
refl 17166
law 17530
subst 17340 17165 17163 17529 17531
subst 17170 17322 17171 17339 17532
subst 17170 17171 17164 17321 17533
subst 17169 17166 17164 17534 17531
+ 51 4988
* 3383 17536
+ 51 3385
+ 51 17343
* 17538 17539
= 17540 1
+ 1 17348
+ 51 17542
+ 17536 17543
+ 5 17350
+ 51 17545
+ 17539 17546
= 17547 1
+ 4988 17543
+ 51 17549
+ 17343 17546
+ 51 17551
= 17552 229
= 17551 1
+ 3643 17543
+ 1 17555
+ 617 17546
+ 5 17557
= 17558 8
= 17557 1
+ 3643 17542
+ 51 17561
+ 617 17545
+ 51 17563
= 17564 229
= 17563 1
spec 5092 17348 5098
subst 17566 17366 17161 17373 17567
refl 17562
law 17569
subst 17565 17561 17161 17568 17570
spec 17217 17542 17218
subst 17560 17562 17187 17571 17572
refl 17556
law 17574
subst 17559 17555 17187 17573 17575
spec 17375 17543 17376
subst 17554 17556 17188 17576 17577
subst 17554 17188 17163 17189 17578
refl 17550
law 17580
subst 17553 17549 17163 17579 17581
+ 17539 1
+ 51 17374
= 17583 17584
spec 3389 4988 3390
spec 17585 17543 17586
subst 17548 17550 17164 17582 17587
* 51 17536
* 229 17536
+ 17589 17590
* 51 17539
* 3385 17539
+ 17592 17593
= 17594 1
+ 17536 17590
+ 17539 17593
= 17597 17583
= 17593 1
+ 1 17157
+ 17536 17600
+ 5 17172
+ 17539 17602
= 17603 1
+ 4988 17600
+ 51 17605
+ 17343 17602
+ 51 17607
= 17608 229
= 17607 1
+ 3643 17600
+ 1 17611
+ 617 17602
+ 5 17613
= 17614 8
spec 5092 17157 5098
refl 17612
law 17617
subst 17615 17611 17348 17616 17618
spec 17375 17600 17376
subst 17610 17612 17542 17619 17620
refl 17606
law 17622
subst 17609 17605 17542 17621 17623
spec 17585 17600 17586
subst 17604 17606 17543 17624 17625
* 1 17536
+ 17589 17627
* 5 17539
+ 17592 17629
= 17630 1
+ 17536 17627
+ 17539 17629
= 17633 17583
= 17629 1
+ 52 17417
+ 5009 17419
= 17637 1
+ 1 17417
+ 5 17419
= 17640 8
refl 17639
law 17642
subst 17641 17417 17157 17426 17643
+ 1 17419
= 17637 17645
refl 17636
law 17647
subst 17646 52 1 5013 17648
subst 17638 17639 17600 17644 17649
spec 5019 4988 5021
subst 17635 17636 17600 17650 17651
refl 17632
law 17653
subst 17634 17627 17600 17652 17654
+ 1 17629
= 17630 17656
= 17592 1
+ 1564 17458
+ 1564 17460
= 17660 1
+ 51 17458
+ 51 17460
= 17663 229
refl 17662
law 17665
subst 17664 17458 4988 17487 17666
= 17660 17491
refl 17659
law 17669
subst 17668 1564 51 3403 17670
subst 17661 17662 17536 17667 17671
spec 3415 4988 3421
subst 17658 17659 17536 17672 17673
refl 17628
law 17675
subst 17657 17589 17536 17674 17676
subst 17631 17632 17601 17655 17677
spec 3438 17536 5050
subst 17599 17628 17601 17678 17679
subst 17599 17601 17543 17626 17680
refl 17596
law 17682
subst 17598 17590 17543 17681 17683
+ 1 17593
= 17594 17685
refl 17591
law 17687
subst 17686 17589 17536 17674 17688
subst 17595 17596 17544 17684 17689
* 17538 1
+ 55 3436
= 17691 17692
spec 3439 229 3440
spec 17693 17536 17694
subst 17541 17591 17544 17690 17695
subst 17541 17544 17164 17588 17696
* 203 1
s 17698
* 3383 17699
* 17538 17154
= 17701 17691
= 17154 1
+ 4988 51
+ 17343 51
= 17705 1
+ 1 5068
spec 15403 3643 15405
+ 1 5113
+ 5 5115
= 17710 8
refl 17709
law 17712
subst 17711 5113 5068 5114 17713
spec 17375 51 17376
subst 17706 17709 17707 17714 17715
subst 17706 17707 17536 17708 17716
s 4988
= 1 17705
+ 4988 0
s 17720
+ 17343 0
s 17722
= 17723 203
add0 4988
law 17725
refl 17721
law 17727
subst 17724 17720 4988 17726 17728
addS 4988 0
law 17730
subst 17706 17721 17718 17729 17731
refl 17704
law 17733
subst 17719 17704 17718 17732 17734
= 17154 203
= 17153 1
* 229 1
* 3385 5
= 17739 1
+ 55 3643
+ 236 617
= 17742 5011
refl 17741
law 17744
subst 17743 55 1 4356 17745
spec 3438 1 5050
subst 17740 17741 4988 17746 17747
= 17153 64
refl 17698
law 17750
subst 17749 203 229 4363 17751
subst 17737 17738 4988 17748 17752
refl 17699
law 17754
subst 17736 17698 4988 17753 17755
subst 17703 17718 17704 17735 17756
subst 17703 17704 17536 17717 17757
refl 17700
law 17759
subst 17702 17699 17536 17758 17760
* 1 17154
= 17155 17762
s 203
= 4883 1
+ 229 51
+ 3385 51
= 17767 1
+ 51 3473
+ 51 4337
= 17770 229
refl 17769
law 17772
subst 17771 3473 229 4336 17773
spec 3388 51 4996
subst 17768 17769 3383 17774 17775
s 229
= 1 17767
+ 229 0
s 17779
+ 3385 0
s 17781
= 17782 203
add0 229
law 17784
refl 17780
law 17786
subst 17783 17779 229 17785 17787
addS 229 0
law 17789
subst 17768 17780 17777 17788 17790
refl 17766
law 17792
subst 17778 17766 17777 17791 17793
= 4883 203
refl 17764
law 17796
subst 17795 203 229 4363 17797
subst 17765 17777 17766 17794 17798
subst 17765 17766 3383 17776 17799
* 17764 17699
refl 17801
law 17802
subst 17763 17764 3383 17800 17803
subst 17156 17700 17537 17761 17804
subst 17156 17537 17164 17697 17805
subst 17156 17164 17166 17535 17806
subst 17151 203 5 17152 17807
mp 17145 17146 17808
intro 17809
mp 17142 1857 17810
intro 17811
gen 17812
mp 206 17135 17813
intro 17814
dne 17815
intro 17816
gen 17817
mp 625 17133 17818
intro 17819
imp 605 89
all 17821
= 12661 17
imp 17823 89
all 17824
imp 17825 89
imp 17826 89
imp 881 17827
imp 17828 89
imp 17829 89
all 17830
imp 17831 89
* 203 5
spec 487 17833 1857
spec 17832 17 17834
imp 889 89
all 17836
imp 17837 89
spec 17836 1 1857
imp 12668 889
* 654 1
+ 17841 5
= 17842 251
imp 17843 89
all 17844
imp 17845 89
imp 17846 89
imp 10438 17847
imp 17848 89
imp 17849 10447
all 17850
= 598 271
imp 17852 89
all 17853
imp 17854 89
imp 17855 89
imp 261 17856
imp 17857 89
= 271 263
imp 17859 89
all 17860
imp 17861 89
imp 17862 89
imp 261 17863
imp 17864 89
imp 17858 17865
all 17866
all 17867
spec 609 122 1857
spec 17868 17 17869
spec 17851 5 17870
spec 17840 1 17871
mp 605 17872 1857
mp 270 17839 17873
intro 17874
mp 17838 1857 17875
intro 17876
gen 17877
mp 17822 17835 17878
intro 17879
dne 17880
gen 17881
gen 17882
gen 17883
mp 616 17820 17884
intro 17885
mp 604 1857 12807
intro 17887
dne 17888
mp 261 1857 17889
mp 602 1857 1857
intro 17891
intro 17892
mp 604 1857 17893
intro 17894
dne 17895
spec 733 1 1857
= 325 1
= 1 12820
subst 17899 598 137 1857 12830
subst 17898 598 263 12831 17900
mp 264 17897 17901
intro 17902
mp 735 1857 17903
intro 17904
gen 17905
mp 601 17896 17906
intro 17907
dne 17908
mp 267 17890 17909
intro 17910
intro 17911
gen 17912
gen 17913
gen 17914
gen 17915
mp 610 17886 17916
intro 17917
imp 4918 582
imp 233 17919
all 17920
imp 17921 586
imp 17922 89
imp 17923 89
imp 233 17924
imp 17925 89
imp 17926 89
all 17927
imp 17928 89
imp 594 17929
all 17930
= 8 0
imp 17932 89
all 17933
imp 17934 89
imp 17935 582
imp 233 17936
all 17937
imp 17938 210
imp 17939 89
imp 17940 89
imp 233 17941
imp 17942 89
imp 17943 89
all 17944
imp 17945 89
ind 594
= 59 178
imp 17948 89
all 17949
imp 17950 89
imp 17935 17951
imp 233 17952
all 17953
imp 112 89
imp 17954 17955
imp 17956 89
imp 17957 89
imp 469 17958
imp 17959 89
spec 17944 203 1857
mp 469 1857 16400
= 229 0
imp 17963 89
all 17964
imp 17965 89
spec 191 0 1857
spec 3017 1 3018
spec 3016 0 17968
mp 233 17969 1857
mp 17935 17970 1857
mp 17966 17967 17971
intro 17972
dne 17973
intro 17974
intro 17975
gen 17976
mp 17954 1857 17977
mp 112 17978 12643
intro 17979
mp 17957 17962 17980
intro 17981
mp 17960 17961 17982
intro 17983
mp 17946 17947 17984
= 8 297
imp 17986 89
all 17987
imp 17988 89
imp 17989 582
imp 233 17990
all 17991
imp 17992 3952
imp 17993 89
imp 17994 89
imp 233 17995
imp 17996 89
imp 17997 89
all 17998
imp 17999 89
* 5 178
= 229 18001
imp 18002 89
all 18003
imp 18004 89
* 17 295
= 59 18006
imp 18007 89
all 18008
imp 18009 89
imp 4918 18010
imp 233 18011
all 18012
= 123 18001
imp 18014 89
all 18015
imp 18016 89
imp 18017 89
imp 18013 18018
imp 18019 89
imp 18020 89
imp 18005 18021
imp 18022 89
spec 17998 5060 1857
spec 553 1 1857
spec 552 6 18025
mp 233 18026 1857
spec 469 5 1857
mp 3043 18027 18028
mp 18005 1857 18029
= 1 178
imp 18031 89
= 70 158
imp 18033 89
all 18034
imp 18035 89
imp 3184 18036
spec 566 1 1857
spec 565 5 18038
spec 18037 178 18039
imp 641 689
imp 233 18041
spec 18042 1 1857
mp 233 18043 1857
spec 226 17 15745
spec 219 178 5272
mp 4918 18046 1857
mp 18032 18047 1857
mp 474 18045 18048
mp 578 18044 18049
mp 582 18040 18050
mp 18010 1857 18051
intro 18052
= 64 18001
spec 18008 5 1857
= 2852 18006
subst 1500 1 178 1857 2222
* 1 295
= 475 18058
spec 66 178 1857
spec 18059 5 18060
subst 18056 178 1 18057 18061
mp 18054 18055 18062
intro 18063
mp 18010 1857 18064
intro 18065
mp 18032 18053 18066
intro 18067
dne 18068
intro 18069
intro 18070
gen 18071
mp 18013 1857 18072
= 8 18001
imp 18074 89
all 18075
imp 18076 89
spec 5357 1 5358
spec 13534 5060 18078
mp 131 18079 1857
spec 573 1 1857
spec 572 6 18081
mp 3043 18082 18028
mp 18077 18080 18083
mp 18017 18073 18084
intro 18085
mp 18020 18030 18086
intro 18087
mp 18023 18024 18088
intro 18089
intro 18090
mp 131 1857 1857
intro 18092
intro 18093
mp 587 1857 18094
intro 18095
dne 18096
mp 131 18091 18097
intro 18098
mp 585 1857 1857
intro 18100
intro 18101
mp 587 1857 18102
intro 18103
dne 18104
mp 585 18099 18105
intro 18106
mp 588 1857 1857
intro 18108
intro 18109
mp 590 1857 18110
intro 18111
dne 18112
mp 588 18107 18113
intro 18114
mp 590 1857 2985
intro 18116
dne 18117
mp 233 18115 18118
intro 18119
mp 591 18120 1857
mp 18000 1857 18121
intro 18122
gen 18123
mp 593 1857 18124
intro 18125
dne 18126
intro 18127
gen 18128
mp 17931 17985 18129
gen 18130
mp 596 17918 18131
intro 18132
+ 6037 1
= 18134 69
imp 18135 89
all 18136
imp 18137 89
= 25 6037
imp 18139 89
all 18140
imp 18141 89
= 123 14822
imp 18143 89
all 18144
imp 18145 89
+ 14822 1
= 18147 5
imp 18148 89
all 18149
imp 18150 89
imp 18151 131
imp 18146 18152
spec 13535 5009 13536
spec 18153 59 18154
= 5 5009
spec 13382 5009 13383
= 1 6037
refl 5009
law 18159
subst 18158 5009 5 2224 18160
mp 18156 18157 18161
mp 18142 18155 18162
= 18147 158
imp 18164 89
all 18165
imp 18166 89
imp 233 18167
imp 4020 18168
= 157 1081
imp 18170 89
all 18171
imp 18172 89
imp 118 18173
imp 4024 18174
all 18175
spec 3946 5 3947
spec 18176 51 18177
spec 18169 1 18178
mp 3912 18179 3958
mp 233 18180 1857
mp 18138 18163 18181
intro 18182
gen 18183
gen 18184
mp 574 18133 18185
intro 18186
= 1083 626
imp 18188 89
all 18189
imp 18190 89
= 2830 69
spec 18189 64 1857
subst 2853 555 17 1857 2856
subst 2832 2850 69 18194 2866
mp 18192 18193 18195
intro 18196
mp 18191 1857 18197
intro 18198
gen 18199
mp 558 1857 18200
intro 18201
dne 18202
intro 18203
gen 18204
gen 18205
gen 18206
mp 567 18187 18207
intro 18208
+ 1564 1
= 18210 69
imp 18211 89
all 18212
imp 18213 89
= 18210 5
imp 18215 89
all 18216
imp 18217 89
imp 18218 233
imp 1568 18219
spec 3017 1564 3018
spec 18220 59 18221
= 51 1564
imp 3133 233
spec 120 51 1857
spec 18224 1564 18225
mp 18223 18226 5180
mp 1568 18222 18227
= 18210 158
imp 18229 89
all 18230
imp 18231 89
imp 233 18232
imp 762 18233
= 13600 1081
imp 18235 89
all 18236
imp 18237 89
imp 118 18238
imp 637 18239
all 18240
spec 13615 5 13616
spec 18241 51 18242
spec 18234 1 18243
mp 546 18244 1857
mp 233 18245 1857
mp 18214 18228 18246
intro 18247
intro 18248
gen 18249
gen 18250
mp 554 18209 18251
intro 18252
= 51 243
imp 18254 89
all 18255
imp 18256 89
imp 18257 89
imp 241 18258
imp 18259 89
= 51 263
imp 18261 89
all 18262
imp 18263 89
imp 18264 89
imp 261 18265
imp 18266 89
s 2725
+ 18268 1
= 18269 277
imp 18270 89
all 18271
imp 18272 89
+ 282 2725
= 51 18274
imp 18275 89
all 18276
imp 18277 89
imp 18278 89
imp 18273 18279
imp 18280 89
imp 18267 18281
imp 510 18282
all 18283
all 18284
imp 18260 89
imp 18285 18286
imp 18287 89
imp 18288 89
imp 18260 18289
imp 18290 89
imp 18291 89
all 18292
imp 18293 89
spec 539 51 1857
s 1564
= 235 18296
imp 18297 89
all 18298
imp 18299 89
* 1 18296
+ 18301 51
= 51 18302
imp 18303 89
all 18304
imp 18305 89
imp 18306 89
imp 18300 18307
imp 18308 89
* 178 51
s 18310
= 7 18311
imp 18312 89
all 18313
imp 18314 89
* 1 18311
+ 18316 5
= 51 18317
imp 18318 89
all 18319
imp 18320 89
imp 18321 89
imp 18315 18322
imp 18323 89
+ 4514 1
* 275 51
s 18326
= 18325 18327
imp 18328 89
all 18329
imp 18330 89
* 1 18327
+ 18332 2827
= 51 18333
imp 18334 89
all 18335
imp 18336 89
imp 18337 89
imp 18331 18338
imp 18339 89
imp 18324 18340
imp 510 18341
all 18342
all 18343
imp 18309 89
imp 18344 18345
imp 18346 89
imp 18347 89
imp 18309 18348
imp 18349 89
spec 18292 51 1857
= 3335 18296
spec 18298 0 1857
= 1 18296
= 18296 1
= 18296 203
refl 18296
law 18357
subst 18356 1564 51 3403 18358
subst 18355 234 3339 3355 18359
subst 18354 18296 3339 18360 18358
subst 3338 3339 18296 18361 3366
mp 18352 18353 18362
intro 18363
mp 18300 1857 18364
* 0 18296
+ 18366 51
= 51 18367
spec 18304 0 1857
= 1 18367
= 18367 1
+ 0 51
spec 3 51 1857
= 18367 3473
= 18366 1
* 0 3339
spec 49 3339 1857
= 18366 48
refl 18366
law 18379
subst 18378 18296 3339 18360 18380
subst 18375 18376 0 18377 18381
refl 18367
law 18383
subst 18374 18366 0 18382 18384
subst 18371 18372 51 18373 18385
subst 18370 18367 51 18386 18384
mp 18368 18369 18387
intro 18388
mp 18306 18365 18389
intro 18390
mp 18309 1857 18391
mp 18344 1857 12050
mp 18309 18393 18391
intro 18394
mp 18347 18392 18395
intro 18396
mp 18350 18351 18397
intro 18398
mp 18294 18295 18399
intro 18400
gen 18401
mp 542 18253 18402
intro 18403
= 5328 137
imp 18405 89
imp 1752 18406
imp 18407 89
imp 18408 89
all 18409
imp 18410 89
imp 18411 89
all 18412
imp 18413 89
= 493 325
imp 18415 89
imp 492 18416
imp 18417 89
imp 18418 89
all 18419
imp 18420 89
imp 18421 89
all 18422
imp 18423 89
+ 17136 5
= 18425 137
imp 18426 89
all 18427
imp 18428 89
imp 18429 89
imp 3093 18430
imp 18431 89
imp 18432 89
all 18433
spec 487 1 1857
spec 486 17 18435
+ 4464 1
= 18437 325
imp 18438 89
imp 15541 18439
imp 18440 89
imp 18441 89
all 18442
imp 18443 89
imp 18444 89
all 18445
imp 18446 89
+ 298 1
= 18448 251
imp 18449 89
imp 15627 18450
imp 18451 89
imp 18452 89
all 18453
imp 18454 89
imp 18455 89
all 18456
imp 18457 89
spec 18456 1 1857
imp 851 18427
imp 18460 89
spec 18442 5 1857
mp 18426 13041 1857
intro 18463
mp 18461 18462 18464
intro 18465
mp 18444 18459 18466
intro 18467
mp 18458 1857 18468
intro 18469
gen 18470
mp 18428 1857 18471
intro 18472
dne 18473
intro 18474
mp 18429 1857 1857
intro 18476
intro 18477
mp 18431 1857 18478
intro 18479
dne 18480
mp 18429 18475 18481
intro 18482
mp 3093 1857 1857
intro 18484
intro 18485
mp 18431 1857 18486
intro 18487
dne 18488
mp 3093 18483 18489
intro 18490
mp 18432 18491 1857
mp 18447 1857 18492
intro 18493
gen 18494
mp 18434 18436 18495
intro 18496
dne 18497
subst 18424 203 5 17152 18498
mp 18414 1857 18499
intro 18500
gen 18501
mp 206 17135 18502
intro 18503
dne 18504
intro 18505
gen 18506
gen 18507
mp 506 18404 18508
intro 18509
= 476 178
imp 18511 89
all 18512
imp 18513 89
imp 18514 89
imp 474 18515
imp 18516 89
imp 18517 89
all 18518
imp 18519 89
imp 486 18520
all 18521
= 18425 0
imp 18523 89
all 18524
imp 18525 89
imp 18526 89
imp 3093 18527
imp 18528 89
imp 18529 89
all 18530
imp 18531 89
ind 486
+ 58 0
= 18534 0
imp 18535 89
all 18536
imp 18537 89
imp 18538 89
imp 469 18539
imp 18540 89
spec 18530 0 1857
* 203 0
+ 18543 0
= 18544 0
spec 18536 0 1857
* 6 0
+ 18547 0
= 18548 1
mul0 203
law 18550
add0 18543
law 18552
subst 18549 18543 0 18551 18553
mp 18545 18546 18554
intro 18555
mp 18538 17962 18556
intro 18557
mp 18541 18542 18558
intro 18559
mp 18532 18533 18560
+ 836 5
= 18562 295
imp 18563 89
all 18564
imp 18565 89
imp 18566 89
imp 15541 18567
imp 18568 89
imp 18569 89
all 18570
imp 18571 89
mp 480 1857 1857
intro 18573
intro 18574
mp 482 1857 18575
intro 18576
dne 18577
+ 12867 5
= 18579 297
imp 18580 89
all 18581
imp 18582 89
imp 18583 89
imp 15627 18584
imp 18585 89
imp 18586 89
all 18587
imp 18588 89
= 6 295
imp 18590 89
= 4817 297
imp 18592 89
all 18593
imp 18594 89
+ 836 178
= 18596 295
imp 18597 89
all 18598
imp 18599 89
imp 18600 89
imp 18595 18601
imp 18602 89
spec 18587 6 1857
imp 16429 89
imp 18605 4913
imp 2178 18606
spec 220 6 1857
spec 18607 295 18608
mp 11999 18609 1857
mp 18591 18610 1857
mp 18595 1857 18611
+ 475 6
= 18613 178
spec 18598 1 1857
+ 298 178
= 18616 1
s 476
s 12852
= 18619 203
refl 18618
law 18621
subst 18620 476 17 1857 18622
addS 475 5
law 18624
subst 18617 18618 178 18623 18625
mp 18614 18615 18626
intro 18627
mp 18600 18612 18628
intro 18629
mp 18603 18604 18630
intro 18631
mp 18589 1857 18632
intro 18633
+ 836 0
= 18635 295
imp 18636 89
all 18637
imp 18638 89
imp 18639 89
imp 13589 18640
imp 18641 89
spec 18587 0 1857
spec 469 122 1857
mp 13589 1857 18644
* 295 203
+ 18646 0
= 18647 178
spec 18637 203 1857
+ 13287 0
= 18650 1
+ 475 295
= 13134 1
+ 64 1
+ 64 178
= 18654 18655
= 1 297
refl 6
law 18658
subst 18031 6 295 1857 18659
refl 295
law 18661
subst 18657 295 6 18660 18662
+ 58 6
refl 18664
law 18665
subst 18656 6 295 18663 18666
subst 18653 18613 178 18626 18667
mulS 295 1
law 18669
add0 18646
law 18671
subst 18651 18646 18652 18670 18672
subst 18651 18652 178 18668 18673
mp 18648 18649 18674
intro 18675
mp 18639 18645 18676
intro 18677
mp 18642 18643 18678
intro 18679
mp 18589 1857 18680
intro 18681
mp 18591 18634 18682
intro 18683
dne 18684
mp 18589 1857 18685
intro 18686
gen 18687
mp 479 18578 18688
intro 18689
dne 18690
intro 18691
mp 482 1857 13025
intro 18693
dne 18694
mp 474 18692 18695
mp 18572 1857 18696
intro 18697
gen 18698
mp 485 1857 18699
intro 18700
dne 18701
intro 18702
gen 18703
mp 18522 18561 18704
gen 18705
mp 488 18510 18706
intro 18707
gen 3052
mp 470 18708 18709
intro 18710
spec 208 1 1857
spec 3037 1 3038
mp 233 18713 1857
mp 3035 18714 3270
intro 18715
mp 202 18712 18716
intro 18717
gen 18718
mp 465 18711 18719
intro 18720
imp 1877 89
imp 390 18722
imp 233 18723
imp 394 18724
all 18725
all 18726
imp 3093 18724
imp 394 1943
all 18729
spec 18730 203 1857
spec 18728 1 18731
mp 3089 18732 3097
gen 18733
intro 18734
all 18728
imp 18726 18736
all 18737
imp 3107 460
all 18739
ind 18726
mp 18740 18741 3130
imp 444 89
imp 18743 89
imp 233 18744
imp 18745 89
imp 18746 89
all 18747
imp 18748 89
imp 18749 89
imp 102 450
imp 18751 89
imp 18752 89
imp 233 18753
imp 18754 89
spec 1876 1 1857
mp 102 1857 4413
mp 390 1857 1857
imp 492 1863
imp 18759 89
imp 18760 89
imp 233 18761
imp 18762 89
imp 18763 89
all 18764
imp 18765 89
spec 18764 1 1857
mp 442 3209 1857
intro 18768
mp 18743 2983 18769
intro 18770
mp 18746 18767 18771
intro 18772
mp 18766 1857 18773
intro 18774
intro 18775
intro 18776
gen 18777
mp 446 18758 18778
intro 18779
mp 449 18757 18780
intro 18781
mp 18752 2983 18782
intro 18783
mp 18755 18756 18784
intro 18785
mp 18722 1857 18786
intro 18787
imp 578 1933
imp 18789 89
imp 18790 89
imp 233 18791
imp 18792 89
imp 18793 89
all 18794
imp 18795 89
imp 394 2115
imp 233 18797
all 18798
imp 18799 89
imp 1925 18800
imp 18801 89
imp 18802 89
imp 214 18803
imp 18804 89
imp 18805 89
imp 233 18806
imp 18807 89
imp 18808 89
all 18809
imp 18810 89
imp 1862 18811
imp 233 18812
imp 492 18813
spec 18814 1 1857
mp 394 18815 1857
mp 233 18816 1857
mp 442 18817 1857
imp 641 18803
imp 18819 89
imp 18820 89
imp 233 18821
imp 18822 89
imp 18823 89
all 18824
imp 18825 89
spec 18824 1 1857
imp 131 118
imp 652 18828
spec 134 5 12253
spec 18829 17 18830
mp 214 18831 1857
= 123 295
imp 18833 89
all 18834
imp 18835 89
imp 2178 131
imp 18836 18837
spec 13535 6 13536
spec 18838 17 18839
mp 4941 18840 4955
mp 984 18841 1857
mp 652 18832 18842
mp 578 1857 18843
mp 1862 1857 1857
mp 1929 18845 1857
intro 18846
mp 1932 18844 18847
intro 18848
mp 18790 2983 18849
intro 18850
mp 18793 18827 18851
intro 18852
intro 18853
mp 1929 1857 1857
intro 18855
intro 18856
mp 1931 1857 18857
intro 18858
dne 18859
mp 1929 18854 18860
intro 18861
intro 18845
intro 18863
mp 1931 1857 18864
intro 18865
dne 18866
mp 1862 18862 18867
intro 18868
mp 1932 1857 1857
intro 18870
intro 18871
mp 1934 1857 18872
intro 18873
dne 18874
mp 1932 18869 18875
intro 18876
mp 1934 1857 2969
intro 18878
dne 18879
mp 214 18877 18880
intro 18881
mp 1935 1857 1857
intro 18883
intro 18884
mp 1937 1857 18885
intro 18886
dne 18887
mp 1935 18882 18888
intro 18889
mp 1937 1857 2985
intro 18891
dne 18892
mp 233 18890 18893
intro 18894
mp 1938 18895 1857
mp 18826 1857 18896
intro 18897
gen 18898
mp 1940 18818 18899
intro 18900
dne 18901
intro 18902
mp 444 1857 2953
intro 18904
dne 18905
mp 442 18903 18906
intro 18907
mp 444 1857 3211
intro 18909
dne 18910
mp 394 18908 18911
intro 18912
mp 18743 1857 1857
intro 18914
intro 18915
mp 18745 1857 18916
intro 18917
dne 18918
mp 18743 18913 18919
intro 18920
mp 18745 1857 2985
intro 18922
dne 18923
mp 233 18921 18924
intro 18925
mp 18746 18926 1857
mp 18796 1857 18927
intro 18928
gen 18929
mp 18748 1857 18930
intro 18931
dne 18932
mp 18722 1857 18933
intro 18934
mp 18750 18788 18935
intro 18936
dne 18937
intro 18938
intro 18939
intro 18940
imp 1752 18813
spec 18942 1 1857
mp 492 18943 3295
intro 18944
gen 18945
mp 18730 18941 18946
intro 18947
gen 18948
intro 18949
gen 18950
mp 18738 18742 18951
mp 18727 18735 18952
gen 18953
gen 18954
mp 463 18721 18955
intro 18956
+ 8332 1
= 18958 4337
imp 18959 89
all 18960
imp 18961 89
= 8383 18
imp 18963 89
all 18964
imp 18965 89
imp 18966 13532
all 18967
spec 176 5 1857
spec 18968 1 18969
spec 174 51 18970
= 179 4337
imp 18972 89
all 18973
imp 18974 89
= 18958 178
imp 18976 89
all 18977
imp 18978 89
+ 4674 1
= 18980 295
imp 18981 89
all 18982
imp 18983 89
= 18980 5
imp 18985 89
all 18986
imp 18987 89
imp 2178 18988
imp 18984 18989
+ 4679 1
= 18991 17
imp 18992 89
all 18993
imp 18994 89
= 18991 5
imp 18996 89
all 18997
imp 18998 89
imp 118 18999
imp 18995 19000
all 19001
spec 135 4337 1857
spec 19002 6 19003
spec 18990 3473 19004
= 4337 6
imp 16432 18988
spec 120 4337 1857
spec 19007 6 19008
subst 18031 6 3385 16445 18659
subst 16432 3385 6 19010 16430
mp 19006 19009 19011
mp 18979 19005 19012
= 7 4337
imp 19014 89
all 19015
imp 19016 89
spec 3764 3473 3765
mp 183 19018 1857
= 203 3473
spec 4330 3473 4331
subst 4338 3473 229 4336 4353
subst 4329 229 3473 19022 4363
mp 19020 19021 19023
mp 19017 19019 19024
mp 18975 19013 19025
mp 18962 18971 19026
intro 19027
gen 19028
gen 19029
mp 228 18957 19030
intro 19031
spec 2204 1 2205
spec 3119 5 19033
spec 10946 1 10947
mp 118 19035 1857
mp 197 19036 1857
mp 196 19034 19037
mp 214 19038 1857
mp 4241 4242 19039
intro 19040
dne 19041
intro 19042
intro 19043
gen 19044
gen 19045
mp 225 19032 19046
intro 19047
mp 202 18712 1857
spec 1644 1 1857
+ 297 5
= 19051 1
= 1 143
refl 145
law 19054
subst 19053 145 17 1857 19055
subst 1776 17 145 19056 3063
= 19051 138
+ 51 8333
+ 122 203
+ 137 6
= 1 19061
= 19061 1
+ 137 3385
= 19064 1
+ 51 8382
= 19066 229
spec 4676 1 4677
refl 8362
law 19069
subst 19067 123 8333 19068 19070
+ 137 229
+ 51 138
= 19072 19073
spec 14431 51 14432
spec 19074 1 19075
subst 19065 8362 19059 19071 19076
= 19061 138
refl 19060
law 19079
subst 19078 203 229 4363 19080
subst 19063 8361 19059 19077 19081
subst 19062 19060 19059 19082 19080
+ 4645 1
+ 4647 5
= 19085 1
+ 4647 1
= 19087 19073
spec 3389 122 3390
spec 19088 1 19089
subst 19086 8362 19059 19071 19090
= 19051 13
refl 296
law 19093
subst 19092 295 4645 4698 19094
subst 19052 19084 19059 19091 19095
subst 19052 19059 19060 19083 19096
subst 19058 203 5 17152 19097
subst 19052 145 17 19057 19098
mp 3114 19050 19099
intro 19100
mp 1646 1857 19101
intro 19102
gen 19103
mp 206 19049 19104
intro 19105
dne 19106
mp 3117 1857 19107
intro 19108
= 122 123
subst 19110 0 1 3270 8070
subst 9517 25 5 1857 19111
mp 37 1857 19112
intro 19113
dne 19114
mp 3117 1857 19115
intro 19116
mp 202 19109 19117
intro 19118
dne 19119
mp 3117 1857 19120
intro 19121
gen 19122
mp 117 1857 19123
intro 19124
dne 19125
intro 19126
intro 19127
gen 19128
gen 19129
mp 221 19048 19130
intro 19131
= 8 178
imp 19133 89
all 19134
imp 19135 89
imp 1572 19136
all 19137
imp 216 19138
all 19139
imp 107 89
imp 19141 17935
all 19142
ind 216
mp 107 1857 3051
intro 19145
dne 19146
intro 19147
gen 19148
mp 19143 19144 19149
= 25 295
imp 19151 89
all 19152
imp 19153 89
spec 185 1 1857
spec 184 17 19155
spec 3953 1 1857
= 828 6
imp 19158 89
all 19159
imp 19160 89
imp 900 19161
spec 185 17 1857
spec 19162 1 19163
mp 131 19164 1857
subst 2195 203 5 17152 19165
mp 3117 1857 19166
intro 19167
mp 586 19157 19168
mp 578 19156 19169
subst 17989 203 5 17152 19170
mp 19154 1857 19171
intro 19172
gen 19173
mp 206 19049 19174
intro 19175
dne 19176
mp 19136 1857 19177
intro 19178
spec 107 6 1857
subst 4918 0 1 3270 19180
mp 19136 1857 19181
intro 19182
mp 202 19179 19183
intro 19184
dne 19185
intro 19186
gen 19187
intro 19188
gen 19189
mp 19140 19150 19190
mp 217 19132 19191
intro 19192
= 203 0
imp 19194 89
= 6 203
imp 19196 89
all 19197
imp 19198 89
imp 19195 19199
imp 208 19200
all 19201
= 0 0
imp 19203 89
= 0 203
imp 19205 89
all 19206
imp 19207 89
imp 19204 19208
ind 208
mp 19203 1857 3145
intro 19211
dne 19212
intro 19213
mp 19209 19210 19214
= 203 203
spec 19197 1 1857
refl 203
law 19218
mp 19216 19217 19219
intro 19220
intro 19221
intro 19222
gen 19223
mp 19202 19215 19224
mp 209 19193 19225
intro 19226
mp 196 19034 1857
spec 120 1 1857
spec 119 5 19229
subst 1713 5 1 1857 4780
mp 1500 19230 19231
mp 214 19228 19232
mp 4241 4242 19233
intro 19234
intro 19235
gen 19236
gen 19237
mp 200 19227 19238
intro 19239
nz 1
law 19241
+ 5 203
= 19243 4341
+ 1 6
= 19245 2778
= 6 0
imp 19246 19247
+ 1 178
= 19249 13
= 178 5
imp 19250 19251
all 19252
spec 46 203 1857
spec 19253 0 19254
spec 19248 5 19255
+ 17 6
= 19257 1
= 1 8064
refl 4341
law 19260
subst 19259 4341 5 16435 19261
subst 16414 5 4341 19262 1857
+ 17 3385
= 19264 1
+ 17 229
= 19266 16423
spec 14279 51 14280
spec 19267 1 19268
subst 19265 3387 16411 16421 19269
= 19257 25
refl 19243
law 19272
subst 19271 203 229 4363 19273
subst 19258 15402 16411 19270 19274
subst 19258 16411 7 16450 19275
subst 19258 7 4341 19263 19276
mp 19244 19256 19277
mp 19194 19242 19278
mp 89 1857 19279
intro 19280
gen 19281
mp 189 1857 19282
intro 19283
dne 19284
intro 19285
gen 19286
mp 192 19240 19287
intro 19288
spec 3760 1 1857
+ 295 5
= 19291 203
= 1 145
refl 25
law 19294
subst 19293 25 5 1857 19295
subst 1713 5 25 19296 4780
= 19291 1
+ 51 42
s 25
s 145
= 1 19301
= 19301 1
+ 42 51
+ 9924 51
= 19305 1
+ 1 8308
spec 15403 17 15405
+ 1 8332
+ 5 4674
= 19310 8
refl 19309
law 19312
subst 19311 8332 8308 8336 19313
+ 9924 1
= 19315 14277
spec 22 17 14008
spec 19316 51 19317
subst 19306 19309 19307 19314 19318
subst 19306 19307 19299 19308 19319
s 42
= 1 19305
+ 42 0
s 19323
+ 9924 0
s 19325
= 19326 203
add0 42
law 19328
refl 19324
law 19330
subst 19327 19323 42 19329 19331
addS 42 0
law 19333
subst 19306 19324 19321 19332 19334
refl 19304
law 19336
subst 19322 19304 19321 19335 19337
= 19301 203
refl 19300
law 19340
subst 19339 25 42 9959 19341
subst 19303 19321 19304 19338 19342
subst 19303 19304 19299 19320 19343
subst 19302 19300 19299 19344 19341
+ 4645 5
= 19346 1
+ 51 145
= 19348 229
refl 16423
law 19350
subst 19349 25 42 9959 19351
= 19084 8362
spec 3389 17 3390
spec 19353 1 19354
subst 19347 16423 19299 19352 19355
= 19291 13
refl 179
law 19358
subst 19357 178 8308 8350 19359
subst 19298 16422 19299 19356 19360
subst 19298 19299 19300 19345 19361
subst 19292 25 5 19297 19362
mp 180 19290 19363
intro 19364
mp 3762 1857 19365
intro 19366
gen 19367
mp 117 1857 19368
intro 19369
dne 19370
intro 19371
gen 19372
gen 19373
mp 186 19289 19374
intro 19375
spec 140 1 1857
+ 123 5
= 19378 18
= 8383 123
= 8382 122
imp 19380 19381
= 11492 8
= 11491 5
imp 19383 19384
all 19385
spec 40 123 1857
spec 19386 17 19387
spec 19382 5 19388
+ 8382 17
= 19390 1
+ 1 9924
+ 143 5
= 1 19393
= 19393 1
+ 8303 5
= 19396 1
+ 5 8333
spec 32 122 14295
+ 17 8382
= 19400 25
refl 14277
law 19402
subst 19401 123 8333 19068 19403
+ 8303 1
+ 17 138
= 19405 19406
spec 13967 122 13968
spec 19407 1 19408
subst 19397 14277 19398 19404 19409
subst 19397 19398 19392 19399 19410
= 19393 13
refl 169
law 19413
subst 19412 145 9924 10244 19414
subst 19395 19315 19392 19411 19415
subst 19394 169 19392 19416 19414
+ 8333 5
+ 5 137
+ 19419 17
= 19420 1
+ 1 145
+ 5 143
= 19423 8
refl 19422
law 19425
subst 19424 145 9924 10244 19426
+ 19419 1
= 19428 8365
spec 22 122 14008
spec 19429 5 19430
subst 19421 19422 19392 19427 19431
= 19390 42
refl 19378
law 19434
subst 19433 123 8333 19068 19435
subst 19391 19418 19392 19432 19436
subst 19391 19392 169 19417 19437
subst 19391 169 18 1857 19438
mp 19379 19389 19439
mp 124 19377 19440
intro 19441
mp 142 1857 19442
intro 19443
gen 19444
mp 172 1857 19445
intro 19446
dne 19447
intro 19448
gen 19449
gen 19450
gen 19451
mp 177 19376 19452
intro 19453
= 4586 156
imp 19455 89
all 19456
imp 19457 89
= 4598 1274
imp 19459 89
all 19460
imp 19461 89
+ 2827 1083
+ 1274 19463
= 19464 156
spec 19460 19463 1857
+ 1377 64
+ 4450 19467
= 19468 1224
= 1 13857
refl 744
law 19471
subst 19470 744 137 1857 19472
subst 2579 137 744 19473 12823
* 13857 5
+ 1377 19475
+ 4450 19476
* 13857 1
= 19477 19478
= 1 8382
refl 123
law 19481
subst 19480 123 17 1857 19482
subst 1776 17 123 19483 3063
= 19477 1
+ 2827 1010
+ 2744 19486
+ 64 19487
* 744 123
* 13857 8382
= 1 19490
= 19490 1
+ 5 325
* 19493 8333
+ 17 251
* 19495 19419
= 19496 1
+ 64 2827
+ 2744 1010
+ 19498 19499
+ 2730 1377
+ 1119 6954
+ 19501 19502
= 19503 1
+ 2827 19499
+ 64 19505
+ 1377 19502
+ 2730 19507
= 19508 14664
+ 1377 7079
+ 1119 4503
= 19510 19511
spec 16853 2744 16854
spec 19512 1010 19513
refl 19506
law 19515
subst 19509 19505 19487 19514 19516
+ 19501 1
+ 2730 4503
= 19518 19519
spec 14769 2827 14770
spec 19520 19499 19521
subst 19504 19506 19488 19517 19522
* 5 8333
* 325 8333
+ 19524 19525
* 17 19419
* 251 19419
+ 19527 19528
= 19529 1
+ 19498 19525
+ 19501 19528
= 19532 19518
= 19528 1
+ 328 1274
+ 374 4450
= 19536 1
+ 2744 1274
+ 1119 4450
= 19539 7079
spec 7006 122 7007
refl 19538
law 19542
subst 19540 1274 1010 19541 19543
+ 1 4450
= 19536 19545
refl 19535
law 19547
subst 19546 328 2744 7021 19548
subst 19537 19538 19499 19544 19549
* 251 8
+ 374 376
= 19551 19552
* 271 8
+ 426 428
= 19554 19555
all 19556
spec 74 325 1857
spec 19557 1 19558
spec 19553 122 19559
subst 19534 19535 19499 19550 19560
refl 19531
law 19562
subst 19533 19525 19499 19561 19563
+ 1 19528
= 19529 19565
= 19527 1
+ 59 2827
+ 69 1377
= 19569 4504
refl 19568
law 19571
subst 19570 59 64 2873 19572
spec 6058 1 6059
spec 72 122 19574
subst 19567 19568 19498 19573 19575
refl 19526
law 19577
subst 19566 19524 19498 19576 19578
subst 19530 19531 19500 19564 19579
* 19495 1
+ 70 376
= 19581 19582
* 145 1
+ 555 59
= 19584 19585
all 19586
spec 80 5 1857
spec 19587 325 19588
spec 19583 8333 19589
subst 19497 19526 19500 19580 19590
subst 19497 19500 19488 19523 19591
* 19493 123
* 19495 8382
= 19594 19581
refl 19593
law 19596
subst 19595 123 8333 19068 19597
* 1 8382
= 19490 19599
spec 10028 5 10029
refl 19489
law 19602
subst 19600 744 19493 19601 19603
subst 19492 19593 19494 19598 19604
subst 19492 19494 19488 19592 19605
subst 19491 19489 19488 19606 19603
+ 2744 2827
+ 64 19608
+ 1010 19609
+ 1119 1377
+ 2730 19611
+ 6954 19612
= 19613 1
+ 1010 19608
+ 64 19615
+ 6954 19611
+ 2730 19617
= 19618 14664
= 19617 1
+ 1010 2827
+ 2744 19621
+ 6954 1377
+ 1119 19623
= 19624 7079
+ 6954 1
+ 1 6954
= 19626 19627
spec 15 1010 1857
spec 19628 2827 19629
refl 19622
law 19631
subst 19625 19621 19486 19630 19632
+ 6954 7079
+ 1119 19626
= 19634 19635
+ 10408 8
+ 10408 1
+ 5 19638
= 19637 19639
all 19640
spec 34 1010 1857
spec 19641 2744 19642
spec 19636 2827 19643
subst 19620 19622 19487 19633 19644
refl 19616
law 19646
subst 19619 19615 19487 19645 19647
+ 6954 14664
+ 2730 19626
= 19649 19650
spec 19641 64 19642
spec 19651 19608 19652
subst 19614 19616 19488 19648 19653
* 744 1
+ 2827 19655
+ 1010 19656
+ 6954 19476
= 19658 19626
= 19476 1
+ 64 2744
+ 2827 19661
+ 2730 1119
+ 1377 19663
= 19664 1
+ 2827 2744
+ 64 19666
+ 1377 1119
+ 2730 19668
= 19669 14664
spec 4505 2744 4506
refl 19667
law 19672
subst 19670 19666 19608 19671 19673
+ 1377 14664
= 19675 19519
spec 16853 64 16854
spec 19676 2744 19677
subst 19665 19667 19609 19674 19678
= 19476 4503
= 19475 1
* 19493 1
* 19495 5
= 19683 1
+ 59 328
+ 69 374
= 19686 1
+ 64 328
+ 2730 374
= 19689 14664
refl 19688
law 19691
subst 19690 328 2744 7021 19692
= 19686 14503
refl 19685
law 19695
subst 19694 59 64 2873 19696
subst 19687 19688 19661 19693 19697
spec 19583 1 19589
subst 19684 19685 19661 19698 19699
= 19475 64
refl 19655
law 19702
subst 19701 744 19493 19601 19703
subst 19681 19682 19661 19700 19704
refl 19656
law 19706
subst 19680 19655 19661 19705 19707
subst 19660 19662 19609 19679 19708
refl 19657
law 19710
subst 19659 19656 19609 19709 19711
+ 1 19476
= 19477 19713
+ 1274 19656
refl 19715
law 19716
subst 19714 1274 1010 19541 19717
subst 19485 19657 19610 19712 19718
subst 19485 19610 19488 19654 19719
subst 19485 19488 19489 19607 19720
subst 19479 123 17 19484 19721
subst 19469 744 137 19474 19722
mp 19465 19466 19723
intro 19724
mp 19462 1857 19725
intro 19726
gen 19727
mp 126 1857 19728
intro 19729
dne 19730
mp 19458 1857 19731
intro 19732
gen 19733
mp 141 1857 19734
intro 19735
dne 19736
intro 19737
intro 19738
gen 19739
gen 19740
gen 19741
gen 19742
mp 168 19454 19743
intro 19744
+ 8300 1
= 19746 143
imp 19747 89
all 19748
imp 19749 89
+ 1277 1
= 19751 8300
imp 19752 89
all 19753
imp 19754 89
+ 8300 8
= 19756 143
spec 19753 8 1857
+ 1277 18
= 19759 8333
+ 13857 1
= 19759 19761
= 19759 1
+ 5 8357
+ 1 19764
+ 744 123
+ 13857 8382
= 1 19767
= 19767 1
+ 19493 8333
+ 19495 19419
= 19771 1
+ 1 8357
+ 5 19773
spec 32 8357 14295
+ 325 8333
+ 5 19776
+ 251 19419
+ 17 19778
= 19779 25
= 19778 1
+ 1 8300
+ 5 1277
= 19783 8
spec 10028 122 10029
refl 19782
law 19786
subst 19784 8300 8357 19785 19787
+ 271 8
+ 5 9222
= 19789 19790
all 19791
spec 34 325 1857
spec 19792 1 19793
spec 8324 122 19794
subst 19781 19782 19773 19788 19795
refl 19777
law 19797
subst 19780 19776 19773 19796 19798
+ 19495 1
+ 17 4042
= 19800 19801
spec 13967 325 13968
spec 19802 8333 19803
subst 19772 19777 19774 19799 19804
subst 19772 19774 19765 19775 19805
+ 19493 123
+ 19495 8382
= 19808 19800
refl 19807
law 19810
subst 19809 123 8333 19068 19811
+ 1 8382
= 19767 19813
refl 19766
law 19815
subst 19814 744 19493 19601 19816
subst 19769 19807 19770 19812 19817
subst 19769 19770 19765 19806 19818
subst 19768 19766 19765 19819 19816
+ 8357 13
+ 137 251
+ 19822 14017
= 19823 1
+ 1 19493
+ 122 19825
+ 5 19495
+ 137 19827
= 19828 1
+ 122 19493
+ 1 19830
+ 137 19495
+ 5 19832
= 19833 8
+ 137 25
= 19835 19406
spec 14431 5 14432
spec 19836 325 19837
refl 19831
law 19839
subst 19834 19830 19764 19838 19840
spec 8366 19493 14439
subst 19829 19831 19765 19841 19842
+ 325 13
+ 122 19844
+ 251 14017
+ 137 19846
= 19847 138
= 19846 1
+ 1 744
+ 5 13857
= 19851 8
refl 19850
law 19853
subst 19852 744 19493 19601 19854
spec 8324 5 19794
subst 19849 19850 19825 19855 19856
refl 19845
law 19858
subst 19848 19844 19825 19857 19859
+ 19822 1
+ 137 4042
= 19861 19862
+ 744 1
= 19864 14428
all 19865
spec 23 122 1857
spec 19866 325 19867
spec 19863 13 19868
subst 19824 19845 19826 19860 19869
subst 19824 19826 19765 19843 19870
+ 8357 8
+ 19822 18
= 19873 19861
refl 19872
law 19875
subst 19874 8 13 14237 19876
+ 1 18
= 19759 19878
refl 19756
law 19880
subst 19879 8300 8357 19785 19881
subst 19763 19872 19821 19877 19882
subst 19763 19821 19765 19871 19883
subst 19763 19765 19766 19820 19884
subst 19762 123 17 19484 19885
subst 19760 744 137 19474 19886
mp 19757 19758 19887
intro 19888
mp 19755 1857 19889
intro 19890
gen 19891
mp 126 1857 19892
intro 19893
dne 19894
mp 19750 1857 19895
intro 19896
gen 19897
mp 141 1857 19898
intro 19899
dne 19900
intro 19901
intro 19902
gen 19903
gen 19904
gen 19905
gen 19906
mp 155 19745 19907
intro 19908
= 8364 17
spec 3936 8 1857
+ 325 18
= 19912 1
= 19912 13
= 1 11491
subst 19915 8382 122 1857 11625
refl 122
law 19917
subst 2498 122 8382 19916 19918
+ 1 19419
+ 11491 5
= 1 19921
= 19921 1
+ 11804 5
= 19924 1
+ 5 4675
spec 32 137 14295
+ 17 744
= 19928 25
spec 7152 1 7153
refl 8365
law 19931
subst 19929 138 4675 19930 19932
+ 11804 1
+ 17 3934
= 19934 19935
spec 13967 137 13968
spec 19936 1 19937
subst 19925 8365 19926 19933 19938
subst 19925 19926 19920 19927 19939
= 19921 13
spec 7152 5 7153
refl 8383
law 19943
subst 19941 8382 19419 19942 19944
subst 19923 19428 19920 19940 19945
subst 19922 8383 19920 19946 19944
+ 137 13
+ 325 14017
= 19949 1
+ 5 11491
= 19951 8
refl 19813
law 19953
subst 19952 8382 19419 19942 19954
spec 8325 1 8326
spec 14430 5 19956
subst 19950 19813 19920 19955 19957
= 19912 3934
refl 8364
law 19960
subst 19959 8 13 14237 19961
subst 19913 19948 19920 19958 19962
subst 19913 19920 8383 19947 19963
subst 19914 8382 122 19919 19964
subst 19913 123 17 19484 19965
mp 19910 19911 19966
intro 19967
mp 3938 1857 19968
intro 19969
gen 19970
mp 126 1857 19971
intro 19972
dne 19973
mp 13532 1857 19974
intro 19975
gen 19976
mp 126 1857 19977
intro 19978
dne 19979
intro 19980
intro 19981
gen 19982
gen 19983
gen 19984
mp 136 19909 19985
intro 19986
= 4341 1
spec 116 0 1857
= 8064 1
subst 19990 5 1 1857 16435
mp 19988 19989 19991
intro 19992
intro 19993
gen 19994
gen 19995
mp 121 19987 19996
intro 19997
= 3473 203
spec 110 51 1857
= 1 6
subst 20001 203 229 4363 19219
subst 4339 229 203 20002 4336
mp 19999 20000 20003
intro 20004
gen 20005
mp 113 19998 20006
intro 20007
spec 105 1 1857
spec 3 1 1857
mp 3 20009 20010
intro 20011
gen 20012
mp 108 20008 20013
intro 20014
= 2778 1
spec 100 0 1857
mp 20016 20017 4345
intro 20018
gen 20019
mp 103 20015 20020
intro 20021
= 5957 0
spec 95 0 1857
mp 20023 20024 5961
intro 20025
gen 20026
mp 98 20022 20027
intro 20028
spec 90 51 1857
mp 53 20030 5013
intro 20031
gen 20032
mp 93 20029 20033
intro 20034
* 69 203
* 17 6024
= 20036 20037
imp 84 20038
all 20039
* 59 0
* 5 5957
= 20041 20042
ind 84
* 69 0
= 20045 1
= 5377 70
refl 5958
law 20048
subst 20047 0 5957 5964 20049
= 1 5377
mul0 5
law 20052
subst 20051 5958 0 20053 20049
subst 3035 5958 20042 20050 20054
mul0 59
law 20056
subst 20046 0 20042 20055 20057
mp 20043 20044 20058
* 626 6
= 20060 1
+ 82 69
* 626 5
+ 20063 626
= 20064 1
+ 83 69
+ 17075 626
= 20067 1
* 17 6023
* 122 6025
= 20070 555
mulS 5 1
law 20072
subst 6029 6024 6023 20073 6066
refl 20069
law 20075
subst 20071 6023 6024 20074 20076
= 1 20070
* 122 493
+ 17075 555
= 20079 20080
spec 7086 59 7087
spec 20081 5 20082
subst 20078 20069 20066 20083 20076
subst 20068 20069 20037 20077 20084
= 20064 16224
refl 20062
law 20087
subst 20086 82 83 1857 20088
subst 20065 20066 20037 20085 20089
mulS 69 1
law 20091
subst 20061 20062 20037 20090 20092
intro 20093
gen 20094
mp 20040 20059 20095
gen 20096
gen 20097
mp 87 20035 20098
intro 20099
+ 122 17
* 20101 5
= 20102 1
* 1 18
* 5 20101
= 20105 1
+ 2852 64
+ 2827 2730
= 20108 1
+ 70 64
+ 158 2730
= 20111 5328
spec 66 1 1857
spec 65 5 20113
refl 20110
law 20115
subst 20112 64 59 20114 20116
+ 1 2730
= 20108 20118
spec 65 17 20113
refl 20107
law 20121
subst 20119 2852 70 20120 20122
subst 20109 20110 77 20117 20123
* 5 123
+ 2827 59
= 20125 20126
spec 73 17 5020
spec 20127 5 20128
subst 20106 20107 77 20124 20129
* 20101 1
* 1 20101
= 20131 20132
spec 66 18 1857
spec 20133 1 20134
subst 20103 20104 77 20130 20135
gen 20136
gen 20137
gen 20138
mp 81 20100 20139
intro 20140
* 17 19243
* 17 203
+ 69 20143
= 20142 20144
imp 72 20145
all 20146
* 5 2778
+ 59 5958
= 20148 20149
ind 72
* 17 4341
= 20152 1
= 69 1
+ 59 0
+ 69 0
= 20156 493
refl 20155
law 20158
subst 20157 0 5958 20054 20159
= 1 20156
add0 59
law 20162
subst 20161 20155 59 20163 20159
subst 20154 20155 20149 20160 20164
= 20152 70
refl 20148
law 20167
subst 20166 2778 1 4345 20168
subst 20153 59 20149 20165 20169
mp 20150 20151 20170
* 122 19257
= 20172 1
* 17 9
s 18
* 122 20175
= 20176 1
+ 68 17
* 122 18
+ 20179 122
= 20180 1
+ 71 17
+ 626 158
+ 20183 122
= 20184 1
+ 70 17
+ 69 20186
+ 158 122
+ 626 20188
= 20189 1753
* 122 6
= 1 20191
mulS 17 1
law 20193
refl 20143
law 20195
subst 20192 20143 20186 20194 20196
refl 20187
law 20198
subst 20190 20186 20143 20197 20199
+ 20183 1
+ 626 5328
= 20201 20202
+ 2820 5
+ 20204 1
+ 2820 8
= 20205 20206
all 20207
spec 23 69 1857
spec 20208 70 20209
spec 20203 17 20210
subst 20185 20187 20144 20200 20211
= 20180 8333
refl 20178
law 20214
subst 20213 68 71 1857 20215
subst 20181 20182 20144 20212 20216
mulS 17 8
law 20218
subst 20177 20178 20144 20217 20219
= 20172 555
addS 5 1
law 20222
refl 20142
law 20224
subst 20221 19243 9 20223 20225
subst 20173 20174 20144 20220 20226
intro 20227
gen 20228
mp 20147 20171 20229
gen 20230
gen 20231
mp 75 20141 20232
intro 20233
= 6024 17833
imp 65 20235
all 20236
= 5957 48
ind 65
= 5958 1
subst 5416 48 0 5414 5418
subst 20240 0 48 20241 5961
mp 20238 20239 20242
* 6 17
= 1 20244
spec 62 1 1857
spec 61 5 20246
refl 17833
law 20248
subst 20245 17833 6027 20247 20249
subst 6070 59 64 1857 6072
subst 6026 6027 17833 20250 20251
subst 6030 6023 17833 20252 20073
intro 20253
gen 20254
mp 20237 20243 20255
gen 20256
mp 67 20234 20257
intro 20258
* 6 203
+ 6024 203
= 20260 20261
imp 61 20262
all 20263
+ 5957 0
= 18543 20265
ind 61
= 18547 1
+ 5958 0
= 1 20269
add0 5957
law 20271
refl 20265
law 20273
subst 20270 20265 5957 20272 20274
subst 3035 5957 20265 20275 5964
subst 20268 0 20265 20276 18551
mp 20266 20267 20277
* 178 6
= 20279 1
+ 16661 178
= 20281 1
+ 60 6
+ 69 5
+ 20284 178
= 20285 1
+ 60 5
s 20287
+ 20284 17
s 20289
= 20290 1
+ 6023 1
s 20292
+ 6025 5
s 20294
= 20295 1
+ 6023 203
+ 6025 6
= 20298 19245
refl 20297
law 20300
subst 20299 6023 6024 20074 20301
= 1 20298
addS 6023 1
law 20304
subst 20303 20297 20293 20305 20301
subst 20296 20297 20261 20302 20306
= 20290 203
+ 20284 1
+ 493 5
= 20309 20310
+ 714 1
+ 1753 5
= 20312 20313
all 20314
spec 29 59 1857
spec 20315 1 20316
spec 20311 5 20317
refl 20288
law 20319
subst 20308 20287 20292 20318 20320
subst 20291 20293 20261 20307 20321
addS 60 5
law 20323
subst 20286 20288 20261 20322 20324
= 20281 19249
subst 20326 58 60 1857 18666
subst 20282 20283 20261 20325 20327
mulS 6 1
law 20329
subst 20280 18664 20261 20328 20330
intro 20331
gen 20332
mp 20264 20278 20333
gen 20334
mp 63 20259 20335
intro 20336
* 51 203
= 20338 203
imp 56 20339
all 20340
* 51 0
= 20342 0
ind 56
mul0 51
law 20345
mp 20343 20344 20346
* 51 6
= 20348 1
+ 55 51
+ 236 51
= 20351 1
+ 55 0
s 20353
+ 236 0
s 20355
= 20356 1
subst 4355 55 1 1857 4358
= 20356 203
add0 55
law 20360
refl 20354
law 20362
subst 20359 20353 55 20361 20363
subst 20357 4325 203 20358 20364
addS 55 0
law 20366
subst 20352 20354 203 20365 20367
mulS 51 1
law 20369
subst 20349 20350 203 20368 20370
intro 20371
gen 20372
mp 20341 20347 20373
mp 57 20337 20374
intro 20375
= 5009 1
+ 5957 1
+ 5958 5
= 20379 1
= 20379 13
refl 20378
law 20382
subst 20381 5957 0 5961 20383
subst 20380 2 1 20010 20384
mulS 1 0
law 20386
subst 20377 20378 1 20385 20387
gen 20388
mp 54 20376 20389
intro 20390
* 0 203
= 20392 0
imp 49 20393
all 20394
= 1558 0
ind 49
mp 20396 20397 5166
* 0 6
= 20399 1
+ 48 0
+ 5415 0
= 20402 1
add0 48
law 20404
subst 20403 48 0 1857 20405
mulS 0 1
law 20407
subst 20400 20401 0 20406 20408
intro 20409
gen 20410
mp 20395 20398 20411
mp 50 20391 20412
intro 20413
= 123 25
imp 20415 8862
= 138 8
= 137 5
imp 20417 20418
all 20419
spec 40 17 1857
spec 20420 5 20421
spec 20416 1 20422
= 145 1
= 9924 1
spec 14 5 4335
subst 20425 13 8 20426 1857
subst 20424 42 8 20427 9959
mp 36 20423 20428
intro 20429
gen 20430
gen 20431
gen 20432
mp 47 20414 20433
intro 20434
+ 17 203
= 20436 19243
imp 20437 37
imp 38 20438
all 20439
= 4341 2778
imp 20441 114
ind 38
subst 19990 2778 1 4345 1857
subst 2179 4341 1 20444 19262
intro 20445
mp 20442 20443 20446
= 19300 9
inj 25 8
law 20449
+ 122 6
= 20451 1
subst 20452 19243 9 20223 1857
= 1 20451
addS 17 1
law 20455
refl 20436
law 20457
subst 20454 20436 19300 20456 20458
subst 19303 20436 9 20453 20459
mp 20448 20450 20460
mp 36 1857 20461
intro 20462
intro 20463
gen 20464
mp 20440 20447 20465
gen 20466
gen 20467
mp 41 20435 20468
intro 20469
+ 122 18
= 20471 1
+ 20101 5
= 20473 1
+ 14017 1
+ 17 122
+ 20476 1
= 20477 14691
spec 13967 17 13968
spec 20478 1 20479
= 20473 13
spec 8334 5 8335
refl 19
law 20483
subst 20481 18 14017 20482 20484
subst 20474 20475 31 20480 20485
= 1 20473
+ 20101 1
= 20488 14690
spec 8385 5 8386
spec 20489 1 20490
subst 20487 19 20 20491 20484
subst 20472 19 31 20486 20492
gen 20493
gen 20494
gen 20495
mp 35 20470 20496
intro 20497
+ 17 13
+ 145 17
= 1 20500
spec 8385 1 8386
spec 13966 5 20502
refl 26
law 20504
subst 20501 26 20499 20503 20505
= 20471 123
refl 20
law 20508
subst 20507 8 13 14237 20509
subst 20472 20499 26 20506 20510
subst 20474 20 26 20511 20491
gen 20512
gen 20513
gen 20514
mp 30 20498 20515
intro 20516
+ 18 203
+ 17 19243
= 20518 20519
imp 21 20520
all 20521
+ 8 0
+ 5 2778
= 20523 20524
ind 21
+ 18 0
= 20527 1
= 18 25
= 1 4341
refl 2778
law 20531
subst 20530 2778 1 4345 20532
refl 8
law 20534
subst 20529 1 2778 20533 20535
add0 8
law 20537
subst 20528 8 20524 20536 20538
mp 20525 20526 20539
+ 20101 6
= 20541 1
s 19
s 20473
= 20544 1
s 20
s 20471
= 20547 1
+ 17 9
+ 122 20175
= 20550 123
= 1 19257
subst 20552 19243 9 20223 19273
refl 20549
law 20554
subst 20551 9 19243 20553 20555
= 1 20550
addS 17 8
law 20558
subst 20557 20549 20546 20559 20555
subst 20548 20549 20519 20556 20560
= 20544 203
refl 20543
law 20563
subst 20562 19 20 1857 20564
subst 20545 20546 20519 20561 20565
addS 18 1
law 20567
subst 20542 20543 20519 20566 20568
intro 20569
gen 20570
mp 20522 20540 20571
gen 20572
gen 20573
mp 24 20517 20574
intro 20575
= 19243 16406
imp 14 20577
all 20578
= 2778 2
ind 14
+ 0 5
= 1 20582
refl 2
law 20584
subst 20583 2 1 20010 20585
subst 19988 1 2 20586 4345
mp 20580 20581 20587
= 20175 1
s 13
= 1 16409
spec 11 1 1857
spec 10 5 20592
subst 20591 16406 20590 20593 16455
= 20175 203
refl 9
law 20596
subst 20595 8 13 1857 20597
subst 20589 20590 16406 20594 20598
subst 19258 9 16406 20599 20223
intro 20600
gen 20601
mp 20579 20588 20602
gen 20603
mp 16 20576 20604
intro 20605
+ 6 203
s 19243
= 20607 20608
imp 10 20609
all 20610
+ 203 0
= 20612 4340
ind 10
+ 6 0
= 20615 1
subst 19196 1 2778 20533 19219
add0 203
law 20618
subst 20616 203 4340 20617 20619
mp 20613 20614 20620
+ 178 6
= 20622 1
s 7
s 16412
= 20625 1
s 9
s 20175
= 20628 203
refl 20627
law 20630
subst 20629 9 19243 20553 20631
= 20625 203
refl 20624
law 20634
subst 20633 7 9 1857 20635
subst 20626 20627 20608 20632 20636
addS 6 1
law 20638
subst 20623 20624 20608 20637 20639
intro 20640
gen 20641
mp 20611 20621 20642
gen 20643
mp 12 20606 20644
intro 20645
+ 0 203
= 20647 203
imp 3 20648
all 20649
= 5161 0
ind 3
mp 20651 20652 5163
+ 0 6
= 20654 1
s 2
s 20582
= 20657 203
refl 20656
law 20659
subst 20658 2 1 1857 20660
addS 0 1
law 20662
subst 20655 20656 203 20661 20663
intro 20664
gen 20665
mp 20650 20653 20666
mp 4 20646 20667"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n4) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n4) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n4)))) → False)) → False) → (((∀ n7 : Nat, (((n4 * n7) = n2) → False)) → False) → (((((n4 = 0) → (n5 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n4) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n4) → False)) → False) → ((((n4 * n5) + n7) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))) → False)) → False) → False)) → False) → False)))))))) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → (((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))))))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n4)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n4)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n4))))) → ((∃ n7 : Nat, ((n4 * n7) = n2)) → ((((n4 = 0) → (n5 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n4)) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n4)) ∧ (((n4 * n5) + n7) = n2))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))))) → False)))))))) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) → ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))))))) → False))))))))) :=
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
