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
  peanis_table% "v n4
v n0
+ 0 1
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
z
s 9
+ 10 1
v n1
* 10 12
s 13
= 11 14
imp 15 5
all 16
imp 17 5
v n2
* 1 14
+ 20 9
= 19 21
imp 22 5
all 23
imp 24 5
imp 25 5
imp 18 26
imp 27 5
s 19
+ 29 1
v n8
= 30 31
imp 32 5
all 33
imp 34 5
s 12
+ 36 1
* 29 3
s 38
= 37 39
imp 40 5
all 41
imp 42 5
* 1 39
+ 44 12
= 0 45
imp 46 5
all 47
imp 48 5
imp 49 5
imp 43 50
imp 51 5
* 12 1
v n10
= 53 54
imp 55 5
all 56
imp 57 5
= 53 3
imp 59 5
all 60
imp 61 5
= 1 10
imp 62 63
imp 58 64
all 65
s 36
+ 67 1
s 29
* 69 3
s 70
= 68 71
imp 72 5
all 73
imp 74 5
* 1 71
+ 76 36
= 0 77
imp 78 5
all 79
imp 80 5
imp 81 5
imp 75 82
imp 83 5
imp 66 84
imp 66 5
= 37 71
imp 87 5
all 88
imp 89 5
+ 76 12
= 0 91
imp 92 5
all 93
imp 94 5
imp 95 5
imp 90 96
imp 97 5
imp 86 98
imp 99 5
imp 85 100
imp 101 5
imp 52 102
imp 35 103
all 104
all 105
s 0
+ 107 1
v n6
s 109
* 110 12
s 111
= 108 112
imp 113 5
all 114
imp 115 5
* 1 112
+ 117 0
= 19 118
imp 119 5
all 120
imp 121 5
imp 122 5
imp 116 123
imp 124 5
imp 125 5
imp 106 126
imp 127 5
imp 128 5
imp 28 129
imp 130 5
imp 131 5
all 132
imp 133 5
imp 134 5
all 135
imp 136 5
v n7
= 30 138
imp 139 5
all 140
imp 141 5
imp 142 103
all 143
all 144
s 3
+ 146 1
v n5
s 148
* 149 12
s 150
= 147 151
imp 152 5
all 153
imp 154 5
* 1 151
+ 156 3
= 19 157
imp 158 5
all 159
imp 160 5
imp 161 5
imp 155 162
imp 163 5
imp 164 5
imp 145 165
imp 166 5
imp 167 5
imp 28 168
imp 169 5
imp 170 5
all 171
imp 172 5
imp 173 5
all 174
imp 175 5
+ 19 1
= 177 12
imp 178 5
all 179
imp 180 5
imp 176 181
imp 137 182
imp 8 183
all 184
all 185
all 186
all 187
all 188
= 53 148
imp 190 5
all 191
imp 192 5
= 53 0
imp 194 5
all 195
imp 196 5
imp 197 63
imp 193 198
all 199
imp 193 64
all 201
v n9
= 53 203
imp 204 5
all 205
imp 206 5
imp 207 64
all 208
imp 209 84
imp 209 5
imp 211 98
imp 212 5
imp 210 213
imp 214 5
imp 52 215
imp 142 216
all 217
all 218
imp 219 165
imp 220 5
imp 221 5
imp 28 222
imp 223 5
imp 224 5
all 225
imp 226 5
imp 227 5
all 228
imp 229 5
= 30 109
imp 231 5
all 232
imp 233 5
imp 234 216
all 235
all 236
* 107 12
s 238
= 147 239
imp 240 5
all 241
imp 242 5
* 1 239
+ 244 3
= 19 245
imp 246 5
all 247
imp 248 5
imp 249 5
imp 243 250
imp 251 5
imp 252 5
imp 237 253
imp 254 5
imp 255 5
imp 28 256
imp 257 5
imp 258 5
all 259
imp 260 5
imp 261 5
all 262
imp 263 5
= 19 12
imp 264 265
imp 230 266
imp 202 267
imp 200 268
all 269
all 270
all 271
all 272
imp 189 273"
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
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
+ 51 1
* 51 5
s 217
= 216 218
imp 219 89
all 220
imp 221 89
* 1 218
+ 223 0
= 17 224
imp 225 89
all 226
imp 227 89
imp 228 89
imp 222 229
imp 230 89
v n8
= 169 232
imp 233 89
all 234
imp 235 89
* 168 112
s 237
= 7 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 5
= 127 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
v n10
= 59 252
imp 253 89
all 254
imp 255 89
= 59 112
imp 257 89
all 258
imp 259 89
= 1 51
imp 260 261
imp 256 262
all 263
s 6
+ 265 1
s 168
* 267 112
s 268
= 266 269
imp 270 89
all 271
imp 272 89
* 1 269
+ 274 6
= 127 275
imp 276 89
all 277
imp 278 89
imp 279 89
imp 273 280
imp 281 89
imp 264 282
imp 264 89
= 7 269
imp 285 89
all 286
imp 287 89
+ 274 5
= 127 289
imp 290 89
all 291
imp 292 89
imp 293 89
imp 288 294
imp 295 89
imp 284 296
imp 297 89
imp 283 298
imp 299 89
imp 251 300
imp 236 301
all 302
all 303
s 127
+ 305 1
v n6
s 307
* 308 5
s 309
= 306 310
imp 311 89
all 312
imp 313 89
* 1 310
+ 315 127
= 17 316
imp 317 89
all 318
imp 319 89
imp 320 89
imp 314 321
imp 322 89
imp 323 89
imp 304 324
imp 325 89
imp 326 89
imp 231 327
imp 328 89
imp 329 89
all 330
imp 331 89
imp 332 89
all 333
imp 334 89
v n7
= 169 336
imp 337 89
all 338
imp 339 89
imp 340 301
all 341
all 342
s 112
+ 344 1
v n5
s 346
* 347 5
s 348
= 345 349
imp 350 89
all 351
imp 352 89
* 1 349
+ 354 112
= 17 355
imp 356 89
all 357
imp 358 89
imp 359 89
imp 353 360
imp 361 89
imp 362 89
imp 343 363
imp 364 89
imp 365 89
imp 231 366
imp 367 89
imp 368 89
all 369
imp 370 89
imp 371 89
all 372
imp 373 89
imp 374 108
imp 335 375
imp 132 376
all 377
all 378
all 379
all 380
all 381
imp 382 377
all 383
all 384
all 385
all 386
all 387
= 216 6
imp 389 89
all 390
imp 391 89
all 392
= 216 17
imp 394 89
all 395
imp 396 89
= 216 5
imp 398 89
all 399
imp 400 89
= 216 69
imp 402 89
all 403
imp 404 89
imp 401 405
imp 397 406
all 407
all 408
* 112 1
= 410 17
imp 411 89
all 412
imp 413 89
= 410 69
imp 415 89
all 416
imp 417 89
imp 414 418
all 419
all 420
all 421
imp 173 108
all 423
all 424
= 25 69
imp 426 89
all 427
imp 428 89
imp 401 429
all 430
all 431
= 8 112
imp 433 89
all 434
imp 435 89
= 59 17
imp 437 89
all 438
imp 439 89
imp 436 440
imp 401 441
all 442
imp 121 89
imp 443 444
imp 445 89
imp 446 89
imp 401 447
imp 448 89
imp 449 89
all 450
imp 451 89
all 452
all 453
= 7 344
imp 455 89
all 456
imp 457 89
* 344 1
+ 459 5
= 460 17
imp 461 89
all 462
imp 463 89
imp 464 89
imp 458 465
imp 466 89
imp 467 89
all 468
imp 469 89
all 470
all 471
* 238 1
+ 473 5
= 474 127
imp 475 89
all 476
imp 477 89
imp 478 89
imp 242 479
imp 480 89
imp 481 251
all 482
all 483
all 484
all 485
imp 251 89
all 487
imp 488 89
all 489
all 490
all 491
imp 401 197
all 493
* 5 5
* 5 495
s 496
= 58 497
imp 498 89
all 499
imp 500 89
imp 401 501
all 502
* 112 17
* 504 59
* 148 70
= 505 506
all 507
all 508
all 509
all 510
= 216 127
imp 512 89
all 513
imp 514 89
= 8 127
imp 516 89
all 517
imp 518 89
= 59 346
imp 520 89
all 521
imp 522 89
imp 519 523
imp 401 524
all 525
= 25 112
imp 527 89
all 528
imp 529 89
= 7 17
imp 531 89
all 532
imp 533 89
* 168 346
s 535
* 536 5
* 344 346
s 538
* 539 1
s 540
= 537 541
imp 542 89
all 543
imp 544 89
imp 545 89
all 546
imp 547 89
imp 534 548
imp 530 549
imp 526 550
imp 515 551
all 552
all 553
all 554
all 555
s 70
* 5 557
+ 558 1
* 17 559
s 560
s 69
* 562 557
= 561 563
all 564
all 565
all 566
imp 204 260
imp 401 568
all 569
= 7 112
imp 571 89
all 572
imp 573 89
* 6 127
s 575
* 576 1
* 344 127
s 578
* 579 17
s 580
= 577 581
imp 582 89
all 583
imp 584 89
imp 574 585
all 586
imp 587 89
all 588
imp 589 89
imp 570 590
imp 397 591
all 592
all 593
s 459
+ 504 5
* 595 596
+ 17 597
* 1 596
+ 599 17
* 600 344
+ 601 5
= 598 602
all 603
all 604
all 605
all 606
= 169 579
imp 608 89
all 609
imp 610 89
* 1 579
+ 612 17
= 346 613
imp 614 89
all 615
imp 616 89
imp 617 89
imp 611 618
imp 619 89
* 579 1
= 621 5
imp 622 89
all 623
imp 624 89
+ 346 5
= 626 613
imp 627 89
all 628
imp 629 89
imp 630 89
imp 611 631
imp 632 89
imp 625 633
imp 620 634
all 635
all 636
all 637
all 638
all 639
= 216 112
imp 641 89
all 642
imp 643 89
= 59 127
imp 645 89
all 646
imp 647 89
imp 436 648
imp 401 649
all 650
= 5 613
imp 652 89
all 653
imp 654 89
imp 655 89
imp 611 656
imp 657 89
= 169 346
imp 659 89
all 660
imp 661 89
* 168 307
s 663
= 7 664
imp 665 89
all 666
imp 667 89
* 1 664
+ 669 5
= 336 670
imp 671 89
all 672
imp 673 89
imp 674 89
imp 668 675
imp 676 89
= 112 670
imp 678 89
all 679
imp 680 89
imp 681 89
imp 668 682
imp 683 89
imp 677 684
imp 662 685
all 686
all 687
imp 688 89
imp 658 689
imp 690 89
imp 691 89
all 692
imp 693 89
imp 436 694
imp 651 695
imp 644 696
all 697
all 698
all 699
all 700
imp 251 519
all 702
all 703
all 704
all 705
imp 200 534
all 707
all 708
= 306 347
imp 710 89
all 711
imp 712 89
* 305 5
+ 714 112
= 715 346
* 305 1
+ 717 17
= 718 346
imp 719 204
imp 716 720
imp 713 721
all 722
all 723
all 724
all 725
all 726
all 727
= 169 344
imp 729 89
all 730
imp 731 89
+ 459 17
= 733 127
imp 734 89
all 735
imp 736 89
imp 737 89
imp 732 738
imp 739 89
= 460 127
imp 741 89
all 742
imp 743 89
imp 744 89
imp 458 745
imp 746 89
imp 747 104
imp 740 748
all 749
all 750
all 751
all 752
imp 251 481
all 754
all 755
all 756
all 757
= 7 579
imp 759 89
all 760
imp 761 89
+ 612 5
= 346 763
imp 764 89
all 765
imp 766 89
imp 767 89
imp 762 768
imp 769 89
imp 770 104
imp 620 771
all 772
all 773
all 774
all 775
all 776
= 128 5
imp 778 89
all 779
imp 780 89
* 168 127
s 782
= 7 783
imp 784 89
all 785
imp 786 89
* 1 783
+ 788 5
= 112 789
imp 790 89
all 791
imp 792 89
imp 793 89
imp 787 794
imp 795 89
imp 677 796
imp 662 797
all 798
all 799
imp 800 89
all 801
imp 802 89
imp 781 803
imp 443 804
imp 401 805
all 806
all 807
all 808
all 809
s 714
= 345 811
imp 812 89
all 813
imp 814 89
* 1 811
+ 816 112
= 17 817
imp 818 89
all 819
imp 820 89
imp 821 89
imp 815 822
imp 823 89
= 169 307
imp 825 89
all 826
imp 827 89
* 168 336
s 829
= 7 830
imp 831 89
all 832
imp 833 89
* 1 830
+ 835 5
= 232 836
imp 837 89
all 838
imp 839 89
imp 840 89
imp 834 841
imp 842 89
imp 843 251
imp 828 844
all 845
all 846
imp 847 89
imp 824 848
imp 849 89
imp 850 89
all 851
imp 852 89
imp 853 89
all 854
imp 855 89
all 856
all 857
all 858
all 859
* 168 232
s 861
= 7 862
imp 863 89
all 864
imp 865 89
v n9
* 1 862
+ 868 5
= 867 869
imp 870 89
all 871
imp 872 89
imp 873 89
imp 866 874
imp 875 89
imp 876 677
imp 662 877
all 878
all 879
= 169 112
imp 881 89
all 882
imp 883 89
= 346 789
imp 885 89
all 886
imp 887 89
imp 888 89
imp 787 889
imp 890 89
imp 891 677
imp 884 892
imp 880 893
all 894
all 895
all 896
all 897
all 898
all 899
all 900
= 59 232
imp 902 89
all 903
imp 904 89
imp 905 262
all 906
imp 907 282
imp 907 89
imp 909 296
imp 910 89
imp 908 911
imp 912 89
imp 251 913
imp 828 914
all 915
all 916
imp 824 89
imp 917 918
imp 919 89
imp 920 89
imp 231 921
imp 922 89
imp 923 89
all 924
imp 925 89
imp 926 89
all 927
imp 928 89
imp 648 262
all 930
= 169 308
imp 932 89
all 933
imp 934 89
imp 935 914
all 936
all 937
s 344
+ 939 1
s 305
* 941 5
s 942
= 940 943
imp 944 89
all 945
imp 946 89
* 1 943
+ 948 344
= 17 949
imp 950 89
all 951
imp 952 89
imp 953 89
imp 947 954
imp 955 89
imp 956 89
imp 938 957
imp 958 89
imp 959 89
imp 231 960
imp 961 89
imp 962 89
all 963
imp 964 89
imp 965 89
all 966
imp 967 89
imp 931 968
imp 929 969
all 970
all 971
all 972
= 306 112
imp 974 89
all 975
imp 976 89
= 59 307
imp 978 89
all 979
imp 980 89
imp 523 261
imp 981 982
all 983
imp 374 186
imp 335 985
imp 984 986
imp 977 987
imp 382 988
all 989
all 990
all 991
all 992
all 993
imp 186 89
imp 995 204
all 996
all 997
imp 648 261
imp 523 999
all 1000
imp 523 262
all 1002
= 59 867
imp 1004 89
all 1005
imp 1006 89
imp 1007 262
all 1008
imp 1009 282
imp 1009 89
imp 1011 296
imp 1012 89
imp 1010 1013
imp 1014 89
imp 251 1015
imp 340 1016
all 1017
all 1018
imp 1019 363
imp 1020 89
imp 1021 89
imp 231 1022
imp 1023 89
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
imp 828 1016
all 1031
all 1032
imp 1033 918
imp 1034 89
imp 1035 89
imp 231 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
imp 1044 37
imp 1030 1045
imp 1003 1046
imp 1001 1047
imp 382 1048
all 1049
all 1050
all 1051
all 1052
imp 981 999
all 1054
= 345 310
imp 1056 89
all 1057
imp 1058 89
+ 315 112
= 17 1060
imp 1061 89
all 1062
imp 1063 89
imp 1064 89
imp 1059 1065
imp 1066 89
imp 1067 89
imp 304 1068
imp 1069 89
imp 1070 89
imp 231 1071
imp 1072 89
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
all 1077
imp 1078 89
= 112 17
imp 374 1080
imp 1079 1081
imp 1055 1082
imp 984 1083
imp 382 1084
= 59 336
imp 1086 89
all 1087
imp 1088 89
imp 981 261
imp 1089 1090
all 1091
imp 1089 262
all 1093
= 169 867
imp 1095 89
all 1096
imp 1097 89
v n11
= 59 1099
imp 1100 89
all 1101
imp 1102 89
imp 1103 262
all 1104
imp 1105 282
imp 1105 89
imp 1107 296
imp 1108 89
imp 1106 1109
imp 1110 89
imp 251 1111
imp 1098 1112
all 1113
all 1114
s 336
* 1116 5
s 1117
= 345 1118
imp 1119 89
all 1120
imp 1121 89
* 1 1118
+ 1123 112
= 17 1124
imp 1125 89
all 1126
imp 1127 89
imp 1128 89
imp 1122 1129
imp 1130 89
imp 1131 89
imp 1115 1132
imp 1133 89
imp 1134 89
imp 231 1135
imp 1136 89
imp 1137 89
all 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 828 1112
all 1144
all 1145
imp 1146 918
imp 1147 89
imp 1148 89
imp 231 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
= 127 5
imp 1157 1158
imp 1143 1159
imp 1094 1160
imp 1092 1161
imp 382 1162
all 1163
imp 905 999
all 1165
v n12
= 59 1167
imp 1168 89
all 1169
imp 1170 89
imp 1171 262
all 1172
imp 1173 282
imp 1173 89
imp 1175 296
imp 1176 89
imp 1174 1177
imp 1178 89
imp 251 1179
imp 340 1180
all 1181
all 1182
imp 1183 363
imp 1184 89
imp 1185 89
imp 231 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 828 1180
all 1195
all 1196
imp 1197 918
imp 1198 89
imp 1199 89
imp 231 1200
imp 1201 89
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
all 1206
imp 1207 89
imp 1208 37
imp 1194 1209
imp 907 1210
imp 1166 1211
imp 382 1212
all 1213
all 1214
hyp
spec 1052 112 1216
spec 1215 17 1217
spec 1164 5 1218
spec 1085 1 1219
mp 382 1220 1216
gen 1221
gen 1222
gen 1223
gen 1224
intro 1225
intro 1226
imp 37 89
= 345 17
imp 1229 89
all 1230
imp 1231 89
imp 1232 89
spec 181 1 1216
= 345 127
imp 1235 89
all 1236
imp 1237 89
= 306 349
imp 1239 89
all 1240
imp 1241 89
+ 354 127
= 17 1243
imp 1244 89
all 1245
imp 1246 89
imp 1247 89
imp 1242 1248
imp 1249 89
imp 1250 89
imp 343 1251
imp 1252 89
imp 1253 89
imp 231 1254
imp 1255 89
imp 1256 89
all 1257
imp 1258 89
imp 1259 89
all 1260
imp 1261 89
imp 1079 186
imp 1262 1263
imp 1055 1264
imp 1238 1265
imp 382 1266
= 306 346
imp 1268 89
all 1269
imp 1270 89
imp 1089 982
all 1272
imp 236 1112
all 1274
all 1275
imp 1276 324
imp 1277 89
imp 1278 89
imp 231 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
all 1285
imp 1286 89
imp 1143 186
imp 1287 1288
imp 1273 1289
imp 1271 1290
imp 382 1291
all 1292
+ 347 1
= 1294 112
imp 1295 89
all 1296
imp 1297 89
imp 905 1090
all 1299
imp 1098 1180
all 1301
all 1302
= 306 1118
imp 1304 89
all 1305
imp 1306 89
+ 1123 127
= 17 1308
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
imp 1307 1313
imp 1314 89
imp 1315 89
imp 1303 1316
imp 1317 89
imp 1318 89
imp 231 1319
imp 1320 89
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
imp 1194 186
imp 1327 1328
imp 1300 1329
imp 1298 1330
imp 382 1331
all 1332
all 1333
imp 1007 982
all 1335
v n13
= 59 1337
imp 1338 89
all 1339
imp 1340 89
imp 1341 262
all 1342
imp 1343 282
imp 1343 89
imp 1345 296
imp 1346 89
imp 1344 1347
imp 1348 89
imp 251 1349
imp 236 1350
all 1351
all 1352
imp 1353 324
imp 1354 89
imp 1355 89
imp 231 1356
imp 1357 89
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
all 1362
imp 1363 89
imp 340 1350
all 1365
all 1366
imp 1367 363
imp 1368 89
imp 1369 89
imp 231 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
imp 1378 186
imp 1364 1379
imp 1336 1380
imp 977 1381
imp 382 1382
all 1383
all 1384
all 1385
spec 993 112 1216
spec 1386 5 1387
spec 1334 17 1388
spec 1293 1 1389
spec 1267 1 1390
mp 382 1391 1216
= 5 17
imp 1393 89
= 17 1
imp 1395 89
= 345 5
imp 1397 89
all 1398
imp 1399 89
imp 1396 1400
imp 121 1401
spec 210 5 1216
spec 1402 17 1403
= 306 5
imp 1405 89
all 1406
imp 1407 89
imp 1408 89
imp 1409 519
spec 997 17 1216
spec 1410 5 1411
mp 1233 1412 1216
mp 530 1404 1413
= 1 17
refl 5
law 1416
subst 1415 5 17 1216 1417
mp 37 1216 1418
intro 1419
mp 1394 1414 1420
mp 884 1392 1421
mp 1003 1422 1216
mp 1044 1423 1216
mp 1030 1424 1216
mp 180 1234 1425
intro 1426
dne 1427
mp 37 1216 1428
intro 1429
= 1294 127
imp 1431 89
all 1432
imp 1433 89
imp 1115 1316
imp 1435 89
imp 1436 89
imp 231 1437
imp 1438 89
imp 1439 89
all 1440
imp 1441 89
imp 1442 89
all 1443
imp 1444 89
imp 1276 1068
imp 1446 89
imp 1447 89
imp 231 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
imp 1456 186
imp 1445 1457
imp 1092 1458
imp 1434 1459
imp 382 1460
all 1461
+ 308 1
= 1463 112
imp 1464 89
all 1465
imp 1466 89
imp 1089 261
imp 905 1468
all 1469
= 169 252
imp 1471 89
all 1472
imp 1473 89
imp 1474 1180
all 1475
all 1476
s 232
* 1478 5
s 1479
= 306 1480
imp 1481 89
all 1482
imp 1483 89
* 1 1480
+ 1485 127
= 17 1486
imp 1487 89
all 1488
imp 1489 89
imp 1490 89
imp 1484 1491
imp 1492 89
imp 1493 89
imp 1477 1494
imp 1495 89
imp 1496 89
imp 231 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
imp 1502 89
all 1503
imp 1504 89
imp 1505 1328
imp 1470 1506
imp 1467 1507
imp 382 1508
all 1509
all 1510
spec 1386 17 1387
spec 1511 5 1512
spec 1462 1 1513
spec 989 1 1514
mp 382 1515 1216
mp 1232 1516 1216
mp 1001 1517 1216
mp 1030 1518 1216
mp 1044 1519 1216
mp 180 1234 1520
intro 1521
dne 1522
mp 37 1216 1523
intro 1524
mp 1233 1430 1525
intro 1526
dne 1527
mp 37 1216 1528
intro 1529
mp 37 1216 1216
intro 1531
mp 1228 1530 1532
intro 1533
dne 1534
intro 1535
intro 1536
intro 1537
intro 1538
intro 1539
gen 1540
gen 1541
gen 1542
gen 1543
mp 1053 1227 1544
intro 1545
imp 204 89
spec 708 1 1216
spec 707 5 1548
mp 1547 1549 1216
mp 186 1216 1550
intro 1551
dne 1552
intro 1553
gen 1554
gen 1555
mp 998 1546 1556
intro 1557
= 169 1478
imp 1559 89
all 1560
imp 1561 89
imp 1562 301
all 1563
all 1564
+ 941 1
s 308
* 1567 5
s 1568
= 1566 1569
imp 1570 89
all 1571
imp 1572 89
* 1 1569
+ 1574 305
= 17 1575
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
imp 1573 1580
imp 1581 89
imp 1582 89
imp 1565 1583
imp 1584 89
imp 1585 89
imp 231 1586
imp 1587 89
imp 1588 89
all 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
s 867
= 169 1595
imp 1596 89
all 1597
imp 1598 89
imp 1599 1112
all 1600
all 1601
s 347
+ 1603 1
s 1116
* 1605 5
s 1606
= 1604 1607
imp 1608 89
all 1609
imp 1610 89
* 1 1607
+ 1612 347
= 17 1613
imp 1614 89
all 1615
imp 1616 89
imp 1617 89
imp 1611 1618
imp 1619 89
imp 1620 89
imp 1602 1621
imp 1622 89
imp 1623 89
imp 231 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1456 1400
imp 1632 1633
imp 1434 1634
imp 382 1635
= 1463 346
imp 1637 89
all 1638
imp 1639 89
s 252
= 169 1641
imp 1642 89
all 1643
imp 1644 89
imp 1645 1180
all 1646
all 1647
s 1478
* 1649 5
s 1650
= 306 1651
imp 1652 89
all 1653
imp 1654 89
* 1 1651
+ 1656 127
= 17 1657
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
imp 1655 1662
imp 1663 89
imp 1664 89
imp 1648 1665
imp 1666 89
imp 1667 89
imp 231 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
imp 1303 1132
imp 1677 89
imp 1678 89
imp 231 1679
imp 1680 89
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
all 1685
imp 1686 89
imp 1687 108
imp 1676 1688
imp 1640 1689
imp 382 1690
all 1691
+ 1116 1
= 1693 112
imp 1694 89
all 1695
imp 1696 89
s 1099
= 169 1698
imp 1699 89
all 1700
imp 1701 89
imp 1702 1350
all 1703
all 1704
s 1595
* 1706 5
s 1707
= 306 1708
imp 1709 89
all 1710
imp 1711 89
* 1 1708
+ 1713 127
= 17 1714
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
imp 1712 1719
imp 1720 89
imp 1721 89
imp 1705 1722
imp 1723 89
imp 1724 89
imp 231 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 1378 108
imp 1733 1734
imp 1697 1735
imp 382 1736
all 1737
all 1738
v n14
= 59 1740
imp 1741 89
all 1742
imp 1743 89
imp 1744 262
all 1745
imp 1746 282
imp 1746 89
imp 1748 296
imp 1749 89
imp 1747 1750
imp 1751 89
imp 251 1752
imp 236 1753
all 1754
all 1755
imp 1756 324
imp 1757 89
imp 1758 89
imp 231 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
imp 340 1753
all 1768
all 1769
imp 1770 363
imp 1771 89
imp 1772 89
imp 231 1773
imp 1774 89
imp 1775 89
all 1776
imp 1777 89
imp 1778 89
all 1779
imp 1780 89
imp 1781 108
imp 1767 1782
imp 132 1783
imp 382 1784
all 1785
all 1786
all 1787
spec 387 127 1216
spec 1788 344 1789
spec 1739 17 1790
spec 1692 6 1791
spec 1636 1 1792
mp 382 1793 1216
mp 977 1794 1216
= 940 1607
imp 1796 89
all 1797
imp 1798 89
+ 1612 344
= 17 1800
imp 1801 89
all 1802
imp 1803 89
imp 1804 89
imp 1799 1805
imp 1806 89
imp 1807 89
imp 1602 1808
imp 1809 89
imp 1810 89
imp 231 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
imp 1092 1819
imp 1143 1820
imp 935 1180
all 1822
all 1823
imp 1824 957
imp 1825 89
imp 1826 89
imp 231 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
all 1833
imp 1834 89
imp 907 1835
imp 1208 1836
all 1837
spec 972 127 1216
spec 1838 112 1839
spec 1821 5 1840
mp 335 1841 1216
mp 984 1842 1216
mp 1594 1795 1843
mp 374 1844 1216
intro 1845
intro 1846
intro 1847
intro 1848
intro 1849
gen 1850
gen 1851
gen 1852
gen 1853
gen 1854
mp 994 1558 1855
intro 1856
= 169 1116
imp 1858 89
all 1859
imp 1860 89
imp 1861 1016
all 1862
all 1863
* 1603 5
s 1865
= 1566 1866
imp 1867 89
all 1868
imp 1869 89
* 1 1866
+ 1871 305
= 17 1872
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
imp 1870 1877
imp 1878 89
imp 1879 89
imp 1864 1880
imp 1881 89
imp 1882 89
imp 231 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
= 1604 1569
imp 1892 89
all 1893
imp 1894 89
+ 1574 347
= 17 1896
imp 1897 89
all 1898
imp 1899 89
imp 1900 89
imp 1895 1901
imp 1902 89
imp 1903 89
imp 1565 1904
imp 1905 89
imp 1906 89
imp 231 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
imp 1912 89
all 1913
imp 1914 89
= 7 536
imp 1916 89
all 1917
imp 1918 89
* 1 536
+ 1920 5
= 307 1921
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
imp 1919 1926
imp 1927 89
imp 1928 251
imp 1562 1929
all 1930
all 1931
imp 1932 89
imp 1903 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
all 1939
= 345 1607
imp 1941 89
all 1942
imp 1943 89
+ 1612 112
= 17 1945
imp 1946 89
all 1947
imp 1948 89
imp 1949 89
imp 1944 1950
imp 1951 89
imp 677 251
imp 1599 1953
all 1954
all 1955
imp 1956 89
imp 1952 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
= 867 836
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
imp 834 1970
imp 1971 89
imp 1972 251
imp 828 1973
all 1974
all 1975
imp 1976 89
imp 824 1977
imp 1978 89
imp 1979 89
all 1980
imp 1981 89
imp 1982 89
all 1983
imp 1984 89
all 1985
all 1986
spec 859 5 1216
spec 1987 1 1988
spec 857 344 1989
spec 1965 168 1990
+ 1567 1
= 1992 1607
imp 1993 89
all 1994
imp 1995 89
+ 1612 308
= 17 1997
imp 1998 89
all 1999
imp 2000 89
imp 2001 89
imp 1996 2002
imp 2003 89
imp 2004 89
imp 1602 2005
imp 2006 89
imp 2007 89
imp 231 2008
imp 2009 89
imp 2010 89
all 2011
imp 2012 89
imp 2013 89
all 2014
imp 2015 89
+ 1605 1
= 2017 1651
imp 2018 89
all 2019
imp 2020 89
+ 1656 1116
= 17 2022
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
imp 2021 2027
imp 2028 89
imp 2029 89
imp 1648 2030
imp 2031 89
imp 2032 89
imp 231 2033
imp 2034 89
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
imp 1470 1903
imp 1470 89
= 1294 1569
imp 2044 89
all 2045
imp 2046 89
+ 1574 346
= 17 2048
imp 2049 89
all 2050
imp 2051 89
imp 2052 89
imp 2047 2053
imp 2054 89
imp 2043 2055
imp 2056 89
imp 2042 2057
imp 2058 89
= 112 224
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
imp 222 2064
imp 2065 89
= 346 244
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
imp 242 2071
imp 2072 89
= 346 275
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
imp 273 2078
imp 2079 89
imp 1105 2080
= 346 289
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
imp 288 2086
imp 2087 89
imp 1107 2088
imp 2089 89
imp 2081 2090
imp 2091 89
imp 2073 2092
imp 1599 2093
all 2094
all 2095
= 112 1997
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
imp 1996 2101
imp 2102 89
imp 2103 89
imp 2096 2104
imp 2105 89
imp 2106 89
imp 2066 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
spec 2039 5 1216
spec 2110 1 1216
* 51 112
s 2115
= 216 2116
imp 2117 89
all 2118
imp 2119 89
* 1 2116
+ 2121 0
= 127 2122
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
imp 2120 2127
imp 2128 89
= 216 308
imp 2130 89
all 2131
imp 2132 89
= 216 1116
imp 2134 89
all 2135
imp 2136 89
* 51 127
s 2138
= 7 2139
imp 2140 89
all 2141
imp 2142 89
* 1 2139
+ 2144 5
= 346 2145
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
imp 2143 2150
imp 2151 89
* 51 17
s 2153
= 7 2154
imp 2155 89
all 2156
imp 2157 89
* 1 2154
+ 2159 5
= 112 2160
imp 2161 89
all 2162
imp 2163 89
imp 2164 89
imp 2158 2165
imp 2166 89
imp 2152 2167
imp 2137 2168
spec 1931 0 1216
spec 2169 0 2170
spec 392 346 1216
mp 2133 2171 2172
mp 2129 2173 1216
mp 231 1216 2174
= 5 336
imp 2176 89
* 267 346
s 2178
= 266 2179
imp 2180 89
all 2181
imp 2182 89
* 1 2179
+ 2184 6
= 307 2185
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
imp 2183 2190
imp 2191 89
+ 267 1
= 2193 1478
imp 2194 89
all 2195
imp 2196 89
= 940 1595
imp 2198 89
all 2199
imp 2200 89
* 939 307
s 2202
= 7 2203
imp 2204 89
all 2205
imp 2206 89
* 1 2203
+ 2208 5
= 336 2209
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
imp 2207 2214
imp 2215 89
* 939 127
s 2217
= 7 2218
imp 2219 89
all 2220
imp 2221 89
* 1 2218
+ 2223 5
= 346 2224
imp 2225 89
all 2226
imp 2227 89
imp 2228 89
imp 2222 2229
imp 2230 89
imp 2216 2231
imp 2201 2232
imp 843 1928
imp 1645 2234
all 2235
spec 2236 6 1216
spec 2233 193 2237
= 940 6
imp 2239 89
all 2240
imp 2241 89
imp 1400 2242
spec 175 6 1216
spec 2243 336 2244
mp 236 2245 1216
mp 2197 2238 2246
imp 264 2192
= 7 2179
imp 2249 89
all 2250
imp 2251 89
+ 2184 5
= 307 2253
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
imp 2252 2258
imp 2259 89
imp 284 2260
imp 2261 89
imp 2248 2262
= 345 867
imp 2264 89
all 2265
imp 2266 89
* 344 307
s 2268
= 7 2269
imp 2270 89
all 2271
imp 2272 89
* 1 2269
+ 2274 5
= 336 2275
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
imp 2273 2280
imp 2281 89
imp 1103 999
all 2283
= 266 2203
imp 2285 89
all 2286
imp 2287 89
+ 2208 6
= 336 2289
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
imp 2288 2294
imp 2295 89
imp 2284 2296
imp 2284 89
imp 2298 2216
imp 2299 89
imp 2297 2300
imp 2301 89
imp 2282 2302
imp 2267 2303
* 267 336
s 2305
= 266 2306
imp 2307 89
all 2308
imp 2309 89
* 1 2306
+ 2311 6
= 232 2312
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
imp 2310 2317
imp 2318 89
imp 1173 2319
= 7 2306
imp 2321 89
all 2322
imp 2323 89
+ 2311 5
= 232 2325
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
imp 2324 2330
imp 2331 89
imp 1175 2332
imp 2333 89
imp 2320 2334
imp 2335 89
imp 843 2336
imp 1474 2337
all 2338
spec 2339 5 1216
spec 2304 1 2340
mp 236 2341 1216
all 2236
imp 1702 877
all 2344
all 2345
= 345 1595
imp 2347 89
all 2348
imp 2349 89
imp 770 2282
imp 2350 2351
imp 2346 2352
s 1167
= 169 2354
imp 2355 89
all 2356
imp 2357 89
* 168 867
s 2359
= 7 2360
imp 2361 89
all 2362
imp 2363 89
* 1 2360
+ 2365 5
= 252 2366
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
imp 2364 2371
imp 2372 89
imp 2373 843
imp 2358 2374
all 2375
all 2376
imp 1928 843
imp 1645 2378
imp 2377 2379
all 2380
* 168 252
s 2382
= 7 2383
imp 2384 89
all 2385
imp 2386 89
* 1 2383
+ 2388 5
= 1099 2389
imp 2390 89
all 2391
imp 2392 89
imp 2393 89
imp 2387 2394
imp 2395 89
imp 2396 876
imp 662 2397
all 2398
all 2399
imp 677 876
imp 884 2401
imp 2400 2402
all 2403
all 2404
* 168 1099
s 2406
= 7 2407
imp 2408 89
all 2409
imp 2410 89
* 1 2407
+ 2412 5
= 1167 2413
imp 2414 89
all 2415
imp 2416 89
imp 2417 89
imp 2411 2418
imp 2419 89
= 252 670
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
imp 668 2425
imp 2426 89
imp 2420 2427
imp 662 2428
all 2429
all 2430
= 232 789
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
imp 787 2436
imp 2437 89
imp 2438 2373
imp 884 2439
imp 2431 2440
all 2441
all 2442
all 2443
* 168 1167
s 2445
= 7 2446
imp 2447 89
all 2448
imp 2449 89
* 1 2446
+ 2451 5
= 1337 2452
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
imp 2450 2457
imp 2458 89
imp 2459 677
imp 662 2460
all 2461
all 2462
imp 891 2396
imp 884 2464
imp 2463 2465
all 2466
all 2467
all 2468
all 2469
= 1740 869
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
imp 866 2475
imp 2476 89
imp 2477 677
imp 662 2478
all 2479
all 2480
= 1167 670
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
imp 668 2486
imp 2487 89
imp 891 2488
imp 884 2489
imp 2481 2490
all 2491
all 2492
all 2493
all 2494
all 2495
spec 900 346 1216
spec 2496 127 2497
spec 2470 112 2498
spec 2444 17 2499
spec 2405 1116 2500
spec 2381 5 2501
spec 2353 1 2502
mp 2343 2503 1216
mp 1562 2504 1216
mp 251 2505 1216
mp 1928 2342 2506
mp 2248 1216 1216
intro 2508
intro 2509
mp 2263 2507 2510
intro 2511
dne 2512
mp 264 2513 1216
mp 2192 2247 2514
intro 2515
mp 283 1216 2516
spec 2233 1 2237
mp 2197 2518 2246
mp 2261 1216 1216
intro 2520
intro 2521
mp 2263 2507 2522
intro 2523
dne 2524
mp 284 2525 1216
mp 2260 2519 2526
intro 2527
mp 297 2517 2528
intro 2529
intro 2530
= 25 232
imp 2532 89
all 2533
imp 2534 89
spec 1402 336 1403
= 345 6
imp 2537 89
all 2538
imp 2539 89
imp 2540 121
spec 424 5 1216
spec 2541 336 2542
mp 1562 2543 1216
mp 2535 2536 2544
mp 2177 2545 1216
mp 236 2531 2546
mp 300 1216 2547
intro 2548
imp 440 261
imp 1103 2550
all 2551
* 265 127
s 2553
= 2193 2554
imp 2555 89
all 2556
imp 2557 89
* 1 2554
+ 2559 168
= 346 2560
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
imp 2558 2565
imp 2566 89
imp 2552 2567
imp 2552 89
= 169 2554
imp 2570 89
all 2571
imp 2572 89
+ 2559 17
= 346 2574
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
imp 2573 2579
imp 2580 89
imp 2569 2581
imp 2582 89
imp 2568 2583
imp 2584 89
subst 1415 5 336 1216 1417
imp 256 261
imp 1103 2587
all 2588
* 1706 127
s 2590
= 266 2591
imp 2592 89
all 2593
imp 2594 89
* 1 2591
+ 2596 6
= 346 2597
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
imp 2595 2602
imp 2603 89
imp 2589 2604
imp 2589 89
= 7 2591
imp 2607 89
all 2608
imp 2609 89
+ 2596 5
= 346 2611
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
imp 2610 2616
imp 2617 89
imp 2606 2618
imp 2619 89
imp 2605 2620
imp 2621 89
* 1478 112
s 2623
= 7 2624
imp 2625 89
all 2626
imp 2627 89
* 1 2624
+ 2629 5
= 127 2630
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
imp 2628 2635
imp 2636 89
= 1693 2624
imp 2638 89
all 2639
imp 2640 89
+ 2629 336
= 127 2642
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
imp 2641 2647
imp 2648 89
+ 1478 1
* 1595 127
s 2651
= 2650 2652
imp 2653 89
all 2654
imp 2655 89
* 1 2652
+ 2657 232
= 346 2658
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
imp 2656 2663
imp 2664 89
= 7 2652
imp 2666 89
all 2667
imp 2668 89
+ 2657 5
= 346 2670
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
imp 2669 2675
imp 2676 89
= 336 1
imp 2677 2678
imp 2665 2679
* 1641 346
s 2681
= 169 2682
imp 2683 89
all 2684
imp 2685 89
* 1 2682
+ 2687 17
= 307 2688
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
imp 2686 2693
imp 2694 89
= 7 2682
imp 2696 89
all 2697
imp 2698 89
+ 2687 5
= 307 2700
imp 2701 89
all 2702
imp 2703 89
imp 2704 89
imp 2699 2705
imp 2706 89
imp 2707 104
imp 2695 2708
all 2709
= 169 2269
imp 2711 89
all 2712
imp 2713 89
+ 2274 17
= 336 2715
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
imp 2714 2720
imp 2721 89
imp 2282 104
imp 2722 2723
all 2724
all 2725
= 232 613
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
imp 611 2731
imp 2732 89
= 232 763
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
imp 762 2738
imp 2739 89
imp 2740 104
imp 2733 2741
all 2742
all 2743
all 2744
spec 776 112 1216
spec 2745 17 2746
spec 2726 336 2747
spec 2710 307 2748
spec 2680 1 2749
* 1478 346
s 2751
= 1693 2752
imp 2753 89
all 2754
imp 2755 89
* 1 2752
+ 2757 336
= 307 2758
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
imp 2756 2763
imp 2764 89
= 2650 1478
imp 2766 89
all 2767
imp 2768 89
+ 1595 1
= 2770 1595
imp 2771 89
all 2772
imp 2773 89
* 1595 307
s 2775
= 7 2776
imp 2777 89
all 2778
imp 2779 89
* 1 2776
+ 2781 5
= 336 2782
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
imp 2780 2787
imp 2788 89
imp 2789 2677
imp 2774 2790
spec 2236 336 1216
spec 2791 307 2792
spec 92 1116 1216
mp 2769 2793 2794
mp 2765 2795 1216
mp 2649 2750 2796
= 169 576
imp 2798 89
all 2799
imp 2800 89
* 1 576
+ 2802 17
= 346 2803
imp 2804 89
all 2805
imp 2806 89
imp 2807 89
imp 2801 2808
imp 2809 89
subst 2810 5 336 1216 1216
mp 2637 2797 2811
subst 2622 307 1 2812 1216
subst 2585 336 5 2586 2813
mp 300 1216 2814
intro 2815
mp 2177 2549 2816
intro 2817
dne 2818
intro 2819
intro 2820
gen 2821
gen 2822
mp 1565 1216 2823
mp 1903 2824 1216
intro 2825
mp 1906 2175 2826
intro 2827
mp 1909 2114 2828
intro 2829
mp 2112 2113 2830
intro 2831
intro 2832
intro 1216
mp 2042 1216 2834
mp 1470 1216 1216
intro 2836
dne 2837
intro 2838
mp 2056 2835 2839
intro 2840
mp 2059 2833 2841
intro 2842
mp 1932 1216 1216
intro 2844
intro 2845
mp 1934 1216 2846
intro 2847
dne 2848
mp 1932 2843 2849
intro 2850
mp 1903 1216 1216
intro 2852
intro 2853
mp 1934 1216 2854
intro 2855
dne 2856
mp 1903 2851 2857
intro 2858
mp 1935 2859 1216
mp 2041 1216 2860
intro 2861
gen 2862
mp 1937 1216 2863
intro 2864
dne 2865
mp 2016 1216 2866
intro 2867
gen 2868
mp 1940 1991 2869
intro 2870
dne 2871
intro 2872
mp 824 1216 1216
intro 2874
intro 2875
mp 919 1216 2876
intro 2877
dne 2878
mp 824 2873 2879
intro 2880
mp 917 1216 1216
intro 2882
intro 2883
mp 919 1216 2884
intro 2885
dne 2886
mp 917 2881 2887
intro 2888
mp 920 1216 1216
intro 2890
intro 2891
mp 922 1216 2892
intro 2893
dne 2894
mp 920 2889 2895
intro 2896
mp 231 1216 1216
intro 2898
intro 2899
mp 922 1216 2900
intro 2901
dne 2902
mp 231 2897 2903
intro 2904
mp 923 2905 1216
mp 1915 1216 2906
intro 2907
gen 2908
mp 925 1216 2909
intro 2910
dne 2911
mp 1891 1216 2912
intro 2913
gen 2914
mp 928 1216 2915
intro 2916
dne 2917
intro 2918
intro 2919
gen 2920
gen 2921
gen 2922
mp 973 1857 2923
intro 2924
* 344 336
s 2926
= 7 2927
imp 2928 89
all 2929
imp 2930 89
* 1 2927
+ 2932 5
= 232 2933
imp 2934 89
all 2935
imp 2936 89
imp 2937 89
imp 2931 2938
imp 2939 89
imp 2940 89
all 2941
imp 876 89
all 2943
imp 2944 89
= 252 244
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
imp 242 2950
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
all 2955
spec 491 307 1216
spec 2956 346 2957
spec 2945 5 2958
= 169 2927
imp 2960 89
all 2961
imp 2962 89
+ 2932 17
= 232 2964
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
imp 2963 2969
imp 2970 89
* 305 232
s 2972
= 7 2973
imp 2974 89
all 2975
imp 2976 89
* 1 2973
+ 2978 5
= 867 2979
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
imp 2977 2984
imp 2985 89
= 169 539
imp 2987 89
all 2988
imp 2989 89
* 1 539
+ 2991 17
= 307 2992
imp 2993 89
all 2994
imp 2995 89
imp 2996 89
imp 2990 2997
imp 2998 89
= 7 539
imp 3000 89
all 3001
imp 3002 89
+ 2991 5
= 307 3004
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
imp 3003 3009
imp 3010 89
* 305 307
s 3012
= 169 3013
imp 3014 89
all 3015
imp 3016 89
* 1 3013
+ 3018 17
= 336 3019
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
imp 3017 3024
imp 3025 89
= 7 3013
imp 3027 89
all 3028
imp 3029 89
+ 3018 5
= 336 3031
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
imp 3030 3036
imp 3037 89
imp 3038 104
imp 3026 3039
* 347 336
s 3041
= 169 3042
imp 3043 89
all 3044
imp 3045 89
* 1 3042
+ 3047 17
= 232 3048
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
imp 3046 3053
imp 3054 89
= 7 3042
imp 3056 89
all 3057
imp 3058 89
+ 3047 5
= 232 3060
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
imp 3059 3065
imp 3066 89
imp 3067 104
imp 3055 3068
all 3069
* 344 232
s 3071
= 169 3072
imp 3073 89
all 3074
imp 3075 89
* 1 3072
+ 3077 17
= 867 3078
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
imp 3076 3083
imp 3084 89
= 7 3072
imp 3086 89
all 3087
imp 3088 89
+ 3077 5
= 867 3090
imp 3091 89
all 3092
imp 3093 89
imp 3094 89
imp 3089 3095
imp 3096 89
imp 3097 104
imp 3085 3098
all 3099
all 3100
= 252 613
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
imp 611 3106
imp 3107 89
= 252 763
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
imp 762 3113
imp 3114 89
imp 3115 104
imp 3108 3116
all 3117
all 3118
all 3119
spec 776 346 1216
spec 3120 127 3121
spec 3101 17 3122
spec 3070 1 3123
spec 3040 5 3124
imp 2986 3038
imp 1271 3126
imp 828 2374
all 3128
spec 3129 17 1216
spec 3127 1 3130
mp 1238 3131 1216
mp 2940 3132 1216
mp 3011 3125 3133
mp 2999 3134 1216
subst 2986 1 5 3135 1216
mp 2971 1216 3136
intro 3137
gen 3138
mp 2942 2959 3139
intro 3140
dne 3141
intro 3142
intro 3143
intro 3144
gen 3145
gen 3146
gen 3147
gen 3148
gen 3149
gen 3150
gen 3151
mp 901 2925 3152
intro 3153
imp 519 440
imp 401 3155
all 3156
+ 346 17
+ 3158 1
= 3159 5
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
imp 3157 3164
imp 3165 89
imp 3166 89
imp 401 3167
imp 3168 89
imp 3169 89
all 3170
+ 307 112
+ 3172 1
= 3173 5
imp 3174 89
all 3175
imp 3176 89
imp 3177 89
imp 443 3178
imp 3179 89
imp 3180 89
imp 401 3181
imp 3182 89
imp 3183 89
all 3184
imp 3185 89
spec 453 113 1216
spec 3186 5 3187
imp 876 251
imp 340 3189
all 3190
all 3191
imp 3192 89
imp 1250 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
imp 843 796
imp 828 3202
all 3203
all 3204
imp 3205 89
all 3206
+ 346 1
= 3208 5
imp 3209 89
all 3210
imp 3211 89
= 8 346
imp 3213 89
all 3214
imp 3215 89
imp 3216 440
imp 401 3217
all 3218
+ 307 1
= 3220 5
imp 3221 89
all 3222
imp 3223 89
imp 876 796
imp 340 3225
all 3226
all 3227
imp 3228 89
all 3229
imp 3230 89
imp 3224 3231
imp 3219 3232
imp 401 3233
+ 336 1
= 3235 5
imp 3236 89
all 3237
imp 3238 89
imp 2373 796
imp 662 3240
all 3241
all 3242
imp 3243 89
all 3244
imp 3245 89
imp 3239 3246
imp 443 3247
imp 401 3248
all 3249
+ 232 1
= 3251 5
imp 3252 89
all 3253
imp 3254 89
= 1099 670
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
imp 668 3260
imp 3261 89
imp 3262 796
imp 662 3263
all 3264
all 3265
imp 3266 89
all 3267
imp 3268 89
imp 3255 3269
imp 443 3270
imp 401 3271
all 3272
all 3273
spec 809 127 1216
spec 3274 112 3275
spec 3250 17 3276
spec 3234 1 3277
mp 401 3278 1216
mp 3157 3279 1216
= 3208 3158
imp 3281 89
all 3282
imp 3283 89
= 3220 3172
imp 3285 89
all 3286
imp 3287 89
imp 3177 3224
imp 3288 3289
= 3235 17
imp 3291 89
all 3292
imp 3293 89
imp 108 3239
imp 3294 3295
all 3296
+ 127 5
spec 125 127 1216
spec 3297 3298 3299
spec 3290 1 3300
= 3298 3298
spec 3282 5 1216
refl 3298
law 3304
mp 3302 3303 3305
intro 3306
mp 3284 3301 3307
mp 3163 3308 1216
mp 3212 3280 3309
= 1294 310
imp 3311 89
all 3312
imp 3313 89
+ 315 346
= 17 3315
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
imp 3314 3320
imp 3321 89
imp 2373 251
imp 236 3323
all 3324
all 3325
imp 3326 89
imp 3322 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
all 3333
imp 3334 89
* 347 112
s 3336
= 306 3337
imp 3338 89
all 3339
imp 3340 89
* 1 3337
+ 3342 127
= 5 3343
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
imp 3341 3348
imp 3349 89
= 127 1921
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
imp 1919 3355
imp 3356 89
= 112 1921
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
imp 1919 3362
imp 3363 89
imp 3357 3364
imp 340 3365
all 3366
all 3367
imp 3368 89
imp 3350 3369
imp 3370 89
imp 3371 89
all 3372
imp 3216 260
imp 401 3374
all 3375
= 8 307
imp 3377 89
all 3378
imp 3379 89
imp 3380 648
imp 401 3381
all 3382
* 308 127
s 3384
= 169 3385
imp 3386 89
all 3387
imp 3388 89
* 1 3385
+ 3390 17
= 5 3391
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
imp 3389 3396
imp 3397 89
= 346 670
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
imp 668 3403
imp 3404 89
imp 3405 684
imp 236 3406
all 3407
all 3408
imp 3409 89
imp 3398 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
imp 436 3415
imp 3383 3416
imp 644 3417
imp 436 523
imp 401 3419
all 3420
= 5 2992
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
imp 2990 3426
imp 3427 89
= 307 836
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
imp 834 3433
imp 3434 89
= 112 836
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
imp 834 3440
imp 3441 89
imp 3435 3442
imp 662 3443
all 3444
all 3445
imp 3446 89
imp 3428 3447
imp 3448 89
imp 3449 89
all 3450
imp 3451 89
imp 519 3452
imp 3421 3453
imp 515 3454
all 3455
spec 700 1 1216
spec 699 5 3457
spec 3456 112 3458
spec 3418 17 3459
mp 397 3460 1216
mp 3376 3461 1216
= 3173 17
imp 3463 89
all 3464
imp 3465 89
= 113 3172
imp 3467 89
all 3468
imp 3469 89
+ 336 127
= 128 3471
imp 3472 89
all 3473
imp 3474 89
+ 3471 1
= 3476 5
imp 3477 89
all 3478
imp 3479 89
imp 3480 781
imp 3475 3481
= 3208 17
imp 3483 89
all 3484
imp 3485 89
imp 108 3212
imp 3486 3487
all 3488
spec 125 17 1216
spec 3489 3158 3490
spec 3482 5 3491
+ 17 346
= 3493 3158
spec 3468 346 1216
+ 1 112
= 113 3496
spec 15 17 1216
spec 3497 346 3498
mp 3494 3495 3499
intro 3500
mp 3470 3492 3501
mp 3466 3502 1216
mp 117 3462 3503
= 1463 1118
imp 3505 89
all 3506
imp 3507 89
+ 1123 307
= 17 3509
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
imp 3508 3514
imp 3515 89
imp 2396 251
imp 1098 3517
all 3518
all 3519
imp 3520 89
imp 3516 3521
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
spec 3527 1 1216
imp 876 3364
imp 340 3531
all 3532
all 3533
imp 3534 89
imp 3350 3535
imp 3536 89
spec 3330 17 1216
mp 3350 1216 1216
= 345 232
imp 3540 89
all 3541
imp 3542 89
= 346 2275
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
imp 2273 3548
imp 3549 89
= 127 2275
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
imp 2273 3555
imp 3556 89
imp 3550 3557
imp 3543 3558
= 346 836
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
imp 834 3564
imp 3565 89
imp 3435 3566
imp 1098 3567
all 3568
spec 3569 5 1216
spec 3559 1 3570
mp 340 3571 1216
* 344 867
s 3573
= 7 3574
imp 3575 89
all 3576
imp 3577 89
* 1 3574
+ 3579 5
= 252 3580
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
imp 3578 3585
imp 3586 89
imp 3587 3550
imp 3543 3588
imp 2396 3435
imp 1098 3590
all 3591
spec 3592 5 1216
spec 3589 1 3593
mp 340 3594 1216
mp 876 3595 1216
mp 3357 3572 3596
intro 3597
intro 3598
gen 3599
gen 3600
mp 3534 3539 3601
intro 3602
mp 3537 3538 3603
intro 3604
mp 3332 3530 3605
intro 3606
intro 3607
mp 3368 1216 1216
intro 3609
intro 3610
mp 3370 1216 3611
intro 3612
dne 3613
mp 3368 3608 3614
intro 3615
intro 3539
intro 3617
mp 3370 1216 3618
intro 3619
dne 3620
mp 3350 3616 3621
intro 3622
mp 3371 3623 1216
mp 3529 1216 3624
intro 3625
gen 3626
mp 3373 3504 3627
intro 3628
dne 3629
mp 3335 1216 3630
intro 3631
gen 3632
mp 3207 3310 3633
intro 3634
dne 3635
intro 3636
mp 3163 1216 1216
intro 3638
intro 3639
mp 3165 1216 3640
intro 3641
dne 3642
mp 3163 3637 3643
intro 3644
mp 3157 1216 1216
intro 3646
intro 3647
mp 3165 1216 3648
intro 3649
dne 3650
mp 3157 3645 3651
intro 3652
mp 3166 1216 1216
intro 3654
intro 3655
mp 3168 1216 3656
intro 3657
dne 3658
mp 3166 3653 3659
intro 3660
mp 401 1216 1216
intro 3662
intro 3663
mp 3168 1216 3664
intro 3665
dne 3666
mp 401 3661 3667
intro 3668
mp 3169 3669 1216
mp 3201 1216 3670
intro 3671
gen 3672
mp 3171 3188 3673
intro 3674
dne 3675
gen 3676
gen 3677
gen 3678
gen 3679
mp 860 3154 3680
intro 3681
= 169 127
imp 3683 89
all 3684
imp 3685 89
imp 843 3364
imp 3686 3687
all 3688
all 3689
imp 3690 89
all 3691
imp 3692 89
imp 436 3693
all 3694
= 25 17
imp 3696 89
all 3697
imp 3698 89
spec 3694 5 1216
spec 92 5 1216
mp 3699 3700 3701
intro 3702
= 169 305
imp 3704 89
all 3705
imp 3706 89
imp 3707 3687
all 3708
all 3709
imp 3710 89
all 3711
imp 3712 89
imp 574 3713
imp 3694 3714
all 3715
= 2 17
imp 3717 89
all 3718
imp 3719 89
= 169 0
imp 3721 89
all 3722
imp 3723 89
imp 3724 797
all 3725
all 3726
imp 3727 89
all 3728
imp 3729 89
imp 3720 3730
ind 3694
= 0 244
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
imp 242 3737
imp 3738 89
imp 1928 3739
imp 3724 3740
all 3741
all 3742
spec 3728 0 1216
= 169 17
imp 3745 89
all 3746
imp 3747 89
spec 181 5 1216
= 345 0
imp 3750 89
all 3751
imp 3752 89
imp 97 1400
imp 3753 3754
= 306 17
imp 3756 89
all 3757
imp 3758 89
imp 108 1408
imp 3759 3760
all 3761
spec 125 6 1216
spec 3762 0 3763
spec 3755 5 3764
mp 3724 3765 1216
spec 97 5 1216
mp 3720 3766 3767
mp 3748 3749 3768
intro 3769
dne 3770
intro 3771
intro 3772
gen 3773
gen 3774
mp 3743 3744 3775
intro 3776
intro 3777
mp 3731 3732 3778
mp 436 1216 1216
= 169 347
imp 3781 89
all 3782
imp 3783 89
imp 876 684
imp 3784 3785
all 3786
all 3787
imp 3788 89
all 3789
imp 3790 89
imp 2282 89
all 3792
imp 843 89
all 3794
imp 3795 89
= 867 244
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
imp 242 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
all 3806
spec 491 346 1216
spec 3807 127 3808
spec 3796 5 3809
imp 2373 3442
imp 935 3811
all 3812
all 3813
imp 3814 89
all 3815
imp 3816 89
* 305 346
s 3818
= 169 3819
imp 3820 89
all 3821
imp 3822 89
* 1 3819
+ 3824 17
= 5 3825
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
imp 3823 3830
imp 3831 89
imp 3566 3442
imp 828 3833
all 3834
all 3835
imp 3836 89
imp 3832 3837
imp 3838 89
imp 3839 89
all 3840
= 216 346
imp 3842 89
all 3843
imp 3844 89
imp 3216 981
imp 401 3846
all 3847
* 347 307
s 3849
= 169 3850
imp 3851 89
all 3852
imp 3853 89
* 1 3850
+ 3855 17
= 5 3856
imp 3857 89
all 3858
imp 3859 89
imp 3860 89
imp 3854 3861
imp 3862 89
= 307 869
imp 3864 89
all 3865
imp 3866 89
imp 3867 89
imp 866 3868
imp 3869 89
= 112 869
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
imp 866 3875
imp 3876 89
imp 3870 3877
imp 340 3878
all 3879
all 3880
imp 3881 89
imp 3863 3882
imp 3883 89
imp 3884 89
all 3885
imp 3886 89
imp 3216 3887
imp 3848 3888
imp 3845 3889
= 216 307
imp 3891 89
all 3892
imp 3893 89
imp 436 1089
imp 401 3895
all 3896
= 5 2964
imp 3898 89
all 3899
imp 3900 89
imp 3901 89
imp 2963 3902
imp 3903 89
= 336 2366
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
imp 2364 3909
imp 3910 89
= 112 2366
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
imp 2364 3916
imp 3917 89
imp 3911 3918
imp 662 3919
all 3920
all 3921
imp 3922 89
imp 3904 3923
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
imp 3380 3928
imp 3897 3929
imp 3894 3930
all 3931
= 232 670
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
imp 668 3937
imp 3938 89
imp 3939 684
imp 662 3940
all 3941
all 3942
imp 3943 89
imp 658 3944
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
imp 436 3949
imp 651 3950
imp 644 3951
all 3952
all 3953
spec 700 5 1216
spec 3954 112 3955
spec 3932 17 3956
spec 3890 1 3957
mp 515 3958 1216
= 8 336
imp 3960 89
all 3961
imp 3962 89
imp 3963 981
imp 401 3964
spec 3965 1 1216
mp 401 3966 1216
= 128 307
imp 3968 89
all 3969
imp 3970 89
= 25 346
imp 3972 89
all 3973
imp 3974 89
imp 3212 108
imp 3975 3976
spec 125 1 1216
spec 124 112 3978
spec 3977 346 3979
mp 519 3980 1216
mp 3971 3981 1216
mp 3380 3967 3982
intro 3983
intro 3984
gen 3985
mp 526 3959 3986
= 3235 127
imp 3988 89
all 3989
imp 3990 89
imp 3255 108
imp 2535 3992
spec 124 307 3978
spec 3993 112 3994
* 305 336
s 3996
= 7 3997
imp 3998 89
all 3999
imp 4000 89
* 1 3997
+ 4002 5
= 232 4003
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
imp 4001 4008
imp 4009 89
= 8 232
imp 4011 89
all 4012
imp 4013 89
imp 4010 4014
= 8 867
imp 4016 89
all 4017
imp 4018 89
imp 876 4019
all 4020
= 8 252
imp 4022 89
all 4023
imp 4024 89
imp 2952 4025
all 4026
all 4027
spec 705 307 1216
spec 4028 346 4029
spec 4021 17 4030
spec 4015 1 4031
mp 2282 4032 1216
mp 3963 3995 4033
mp 3991 4034 1216
mp 519 3987 4035
imp 2396 3877
imp 1861 4037
all 4038
all 4039
imp 4040 89
all 4041
imp 4042 89
spec 4041 1 1216
= 5 346
imp 4045 89
= 345 336
imp 4047 89
all 4048
imp 4049 89
= 307 3090
imp 4051 89
all 4052
imp 4053 89
imp 4054 89
imp 3089 4055
imp 4056 89
= 127 3090
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
imp 3089 4062
imp 4063 89
imp 4057 4064
imp 4050 4065
= 346 2366
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
imp 2364 4071
imp 4072 89
imp 3911 4073
imp 236 4074
all 4075
spec 4076 5 1216
spec 4066 1 4077
mp 828 4078 1216
* 344 252
s 4080
= 7 4081
imp 4082 89
all 4083
imp 4084 89
* 1 4081
+ 4086 5
= 1099 4087
imp 4088 89
all 4089
imp 4090 89
imp 4091 89
imp 4085 4092
imp 4093 89
imp 4094 4057
imp 4050 4095
imp 2420 3911
imp 236 4097
all 4098
spec 4099 5 1216
spec 4096 1 4100
mp 828 4101 1216
mp 2373 4102 1216
mp 3566 4079 4103
intro 4104
= 25 307
imp 4106 89
all 4107
imp 4108 89
spec 1402 346 1403
spec 2541 346 2542
mp 935 4111 1216
mp 4109 4110 4112
mp 4046 4113 1216
mp 828 4105 4114
mp 3442 1216 4115
intro 4116
* 6 232
s 4118
= 169 4119
imp 4120 89
all 4121
imp 4122 89
* 1 4119
+ 4124 17
= 127 4125
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
imp 4123 4130
imp 4131 89
subst 1415 5 346 1216 1417
* 308 867
s 4134
= 7 4135
imp 4136 89
all 4137
imp 4138 89
* 1 4135
+ 4140 5
= 252 4141
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
imp 4139 4146
imp 4147 89
* 1116 232
s 4149
= 7 4150
imp 4151 89
all 4152
imp 4153 89
* 1 4150
+ 4155 5
= 127 4156
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
imp 4154 4161
imp 4162 89
= 306 4135
imp 4164 89
all 4165
imp 4166 89
+ 4140 127
= 252 4168
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
imp 4167 4173
imp 4174 89
* 1116 252
s 4176
= 1294 4177
imp 4178 89
all 4179
imp 4180 89
* 1 4177
+ 4182 346
= 1099 4183
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
imp 4181 4188
imp 4189 89
= 7 4177
imp 4191 89
all 4192
imp 4193 89
+ 4182 5
= 1099 4195
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
imp 4194 4200
imp 4201 89
= 127 1
imp 4202 4203
imp 4190 4204
* 1478 1099
s 4206
= 169 4207
imp 4208 89
all 4209
imp 4210 89
* 1 4207
+ 4212 17
= 1167 4213
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
imp 4211 4218
imp 4219 89
= 7 4207
imp 4221 89
all 4222
imp 4223 89
+ 4212 5
= 1167 4225
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
imp 4224 4230
imp 4231 89
imp 4232 104
imp 4220 4233
all 4234
* 344 1167
s 4236
= 169 4237
imp 4238 89
all 4239
imp 4240 89
* 1 4237
+ 4242 17
= 1337 4243
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
imp 4241 4248
imp 4249 89
= 7 4237
imp 4251 89
all 4252
imp 4253 89
+ 4242 5
= 1337 4255
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
imp 4254 4260
imp 4261 89
imp 4262 104
imp 4250 4263
all 4264
all 4265
= 1740 613
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
imp 611 4271
imp 4272 89
= 1740 763
imp 4274 89
all 4275
imp 4276 89
imp 4277 89
imp 762 4278
imp 4279 89
imp 4280 104
imp 4273 4281
all 4282
all 4283
all 4284
spec 776 867 1216
spec 4285 232 4286
spec 4266 346 4287
spec 4235 112 4288
spec 4205 1 4289
mp 4175 4290 1216
mp 4148 4291 1216
subst 4163 112 1 4292 1216
intro 4293
* 6 252
s 4295
= 169 4296
imp 4297 89
all 4298
imp 4299 89
* 1 4296
+ 4301 17
= 1099 4302
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
imp 4300 4307
imp 4308 89
= 1 307
refl 346
law 4311
subst 4310 346 5 4133 4312
subst 4309 5 346 4313 1216
mp 4148 4294 4314
subst 4132 346 5 4133 4315
mp 3442 1216 4316
intro 4317
mp 4046 4117 4318
intro 4319
dne 4320
intro 4321
intro 4322
gen 4323
gen 4324
mp 3814 4044 4325
intro 4326
intro 4327
mp 3836 1216 1216
intro 4329
intro 4330
mp 3838 1216 4331
intro 4332
dne 4333
mp 3836 4328 4334
intro 4335
mp 3832 1216 1216
intro 4337
intro 4338
mp 3838 1216 4339
intro 4340
dne 4341
mp 3832 4336 4342
intro 4343
mp 3839 4344 1216
mp 4043 1216 4345
intro 4346
gen 4347
mp 3841 4036 4348
intro 4349
dne 4350
mp 3817 1216 4351
intro 4352
gen 4353
mp 3793 3810 4354
intro 4355
dne 4356
mp 3791 1216 4357
intro 4358
gen 4359
mp 3692 3780 4360
intro 4361
dne 4362
intro 4363
= 25 168
imp 4365 89
all 4366
imp 4367 89
imp 186 108
imp 4368 4369
spec 124 193 3978
spec 4370 17 4371
spec 102 1 1216
mp 102 4372 4373
mp 574 4374 1216
mp 436 4364 4375
intro 4376
intro 4377
gen 4378
mp 3716 3779 4379
mp 3695 3703 4380
intro 4381
intro 4382
intro 4383
gen 4384
gen 4385
gen 4386
gen 4387
mp 810 3682 4388
intro 4389
+ 621 5
= 4391 346
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
imp 762 4396
imp 4397 89
+ 621 17
= 4399 346
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
imp 611 4404
imp 4405 89
= 345 3819
imp 4407 89
all 4408
imp 4409 89
* 3819 1
+ 4411 112
= 4412 307
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
imp 4410 4417
imp 4418 89
= 7 3819
imp 4420 89
all 4421
imp 4422 89
+ 4411 5
= 4424 307
imp 4425 89
all 4426
imp 4427 89
imp 4428 89
imp 4423 4429
imp 4430 89
imp 4431 1395
imp 4419 4432
* 3850 1
+ 4434 17
= 4435 336
imp 4436 89
all 4437
imp 4438 89
imp 4439 89
imp 3854 4440
imp 4441 89
= 7 3850
imp 4443 89
all 4444
imp 4445 89
+ 4434 5
= 4447 336
imp 4448 89
all 4449
imp 4450 89
imp 4451 89
imp 4446 4452
imp 4453 89
imp 4454 104
imp 4442 4455
all 4456
= 733 232
imp 4458 89
all 4459
imp 4460 89
imp 4461 89
imp 732 4462
imp 4463 89
= 460 232
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
imp 458 4469
imp 4470 89
imp 4471 104
imp 4464 4472
all 4473
all 4474
spec 752 127 1216
spec 4475 237 4476
spec 4457 5 4477
spec 4433 1 4478
+ 3824 5
= 307 4480
imp 4481 89
all 4482
imp 4483 89
imp 4484 89
imp 4423 4485
imp 4486 89
imp 4487 4431
* 664 1
+ 4489 5
= 4490 336
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
imp 668 4495
imp 4496 89
imp 677 4497
all 4498
= 232 244
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
imp 242 4504
imp 4505 89
= 474 232
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
imp 242 4511
imp 4512 89
imp 4506 4513
all 4514
all 4515
spec 757 127 1216
spec 4516 112 4517
spec 4499 17 4518
spec 4488 5 4519
mp 620 4520 1216
mp 4406 4479 4521
spec 4488 1 4519
mp 770 4523 1216
mp 4398 4522 4524
intro 4525
intro 4526
gen 4527
gen 4528
gen 4529
gen 4530
gen 4531
mp 777 4390 4532
intro 4533
mp 242 1216 1216
intro 4535
intro 4536
mp 250 1216 4537
intro 4538
dne 4539
mp 242 1216 4540
mp 248 1216 1216
intro 4542
intro 4543
mp 250 1216 4544
intro 4545
dne 4546
spec 4401 1 1216
* 579 5
+ 4549 17
= 4550 1
= 1 346
refl 127
law 4553
subst 4552 127 244 1216 4554
= 4550 42
= 621 612
spec 66 238 1216
spec 4557 1 4558
refl 474
law 4560
subst 4556 473 243 4559 4561
subst 4551 244 127 4555 4562
mp 475 4548 4563
intro 4564
mp 4403 1216 4565
intro 4566
gen 4567
mp 247 4547 4568
intro 4569
dne 4570
mp 478 4541 4571
intro 4572
intro 4573
gen 4574
gen 4575
gen 4576
gen 4577
mp 758 4534 4578
intro 4579
imp 719 89
all 4581
+ 714 17
= 715 4583
+ 1 127
= 4585 3496
= 127 112
imp 4586 4587
+ 1 346
= 4589 13
= 346 5
imp 4590 4591
all 4592
spec 46 112 1216
spec 4593 17 4594
spec 4588 714 4595
* 347 17
+ 4597 127
= 4598 1
= 307 1
* 347 1
+ 4601 112
+ 4597 112
= 4602 4603
= 1 5
imp 436 1395
imp 121 4606
spec 214 5 1216
spec 4607 1 4608
= 345 347
imp 4610 89
all 4611
imp 4612 89
= 306 308
imp 4614 89
all 4615
imp 4616 89
+ 348 112
= 4618 307
+ 4601 127
= 4620 307
imp 4621 204
imp 4619 4622
imp 4617 4623
= 1294 1116
imp 4625 89
all 4626
imp 4627 89
+ 309 127
= 4629 336
* 308 1
+ 4631 346
= 4632 336
imp 4633 204
imp 4630 4634
imp 4628 4635
all 4636
= 1463 1478
imp 4638 89
all 4639
imp 4640 89
+ 1117 346
= 4642 232
* 1116 1
+ 4644 17
= 4645 232
imp 4646 204
imp 4643 4647
imp 4641 4648
all 4649
all 4650
= 306 1595
imp 4652 89
all 4653
imp 4654 89
+ 1479 112
= 4656 867
* 1478 1
+ 4658 17
= 4659 867
imp 4660 204
imp 4657 4661
imp 4655 4662
all 4663
all 4664
all 4665
= 715 252
= 718 252
imp 4668 204
imp 4667 4669
imp 713 4670
all 4671
all 4672
all 4673
all 4674
spec 727 346 1216
spec 4675 127 4676
spec 4666 17 4677
spec 4651 112 4678
spec 4637 1 4679
spec 4624 5 4680
mp 4613 4681 1216
mp 719 4682 1216
mp 716 4683 1216
mp 108 4609 4684
= 1294 308
imp 4686 89
all 4687
imp 4688 89
= 4598 307
= 4602 307
imp 4691 436
imp 4690 4692
imp 4689 4693
= 1463 1116
imp 4695 89
all 4696
imp 4697 89
+ 309 346
= 4699 336
+ 4631 127
= 4701 336
imp 4702 204
imp 4700 4703
imp 4698 4704
all 4705
= 1693 1478
imp 4707 89
all 4708
imp 4709 89
+ 1117 307
= 4711 232
imp 4712 4647
imp 4710 4713
all 4714
all 4715
spec 4666 112 4677
spec 4716 17 4717
spec 4706 5 4718
spec 4694 1 4719
mp 713 4720 1216
mp 716 4721 1216
mp 719 4722 1216
mp 204 4685 4723
subst 1415 5 1 4724 1417
refl 1
law 4726
subst 4605 1 5 4725 4727
refl 4583
law 4729
subst 4604 5 1 4728 4730
= 1 4618
refl 718
law 4733
subst 4732 718 346 1216 4734
subst 4600 718 4583 4731 4735
subst 4599 346 4583 4736 1216
mp 4584 4596 4737
mp 1080 1216 4738
intro 4739
gen 4740
mp 4582 1216 4741
intro 4742
dne 4743
mp 37 1216 4744
intro 4745
gen 4746
mp 736 1216 4747
intro 4748
dne 4749
intro 4750
mp 744 1216 1216
intro 4752
intro 4753
mp 746 1216 4754
intro 4755
dne 4756
mp 744 4751 4757
intro 4758
mp 458 1216 1216
intro 4760
intro 4761
mp 746 1216 4762
intro 4763
dne 4764
mp 458 4759 4765
intro 4766
mp 747 4767 1216
intro 4768
mp 737 1216 1216
intro 4770
intro 4771
mp 739 1216 4772
intro 4773
dne 4774
mp 737 4769 4775
intro 4776
mp 732 1216 1216
intro 4778
intro 4779
mp 739 1216 4780
intro 4781
dne 4782
mp 732 4777 4783
intro 4784
mp 740 4785 1216
intro 4786
intro 4787
gen 4788
gen 4789
gen 4790
gen 4791
mp 753 4580 4792
intro 4793
s 4598
+ 4795 1
= 4796 4598
imp 4797 89
all 4798
imp 4799 89
spec 181 715 1216
+ 4618 1
= 4802 4598
imp 4803 89
all 4804
imp 4805 89
= 4796 4618
imp 4807 89
all 4808
imp 4809 89
* 308 112
+ 4811 346
s 4812
+ 4813 1
* 308 17
+ 4815 127
= 4814 4816
imp 4817 89
all 4818
imp 4819 89
+ 4816 1
= 4821 5
imp 4822 89
all 4823
imp 4824 89
= 4814 5
imp 4826 89
all 4827
imp 4828 89
imp 4825 4829
imp 4820 4830
* 1116 127
+ 4832 307
s 4833
+ 4834 1
= 4835 17
imp 4836 89
all 4837
imp 4838 89
= 4835 5
imp 4840 89
all 4841
imp 4842 89
imp 108 4843
imp 4839 4844
all 4845
s 715
spec 125 4847 1216
spec 4846 718 4848
spec 4831 715 4849
+ 4597 347
+ 4851 1
= 4852 4618
imp 4853 89
all 4854
imp 4855 89
= 4796 4851
imp 4857 89
all 4858
imp 4859 89
+ 4811 308
= 4814 4861
imp 4862 89
all 4863
imp 4864 89
+ 4861 1
= 4866 5
imp 4867 89
all 4868
imp 4869 89
imp 4870 4829
imp 4865 4871
+ 714 305
spec 4846 4873 4848
spec 4872 718 4874
+ 4597 305
+ 4876 1
= 4877 4851
imp 4878 89
all 4879
imp 4880 89
= 4796 4876
imp 4882 89
all 4883
imp 4884 89
+ 4811 347
= 4814 4886
imp 4887 89
all 4888
imp 4889 89
+ 4886 1
= 4891 5
imp 4892 89
all 4893
imp 4894 89
imp 4895 4829
imp 4890 4896
+ 714 344
spec 4846 4898 4848
spec 4897 4873 4899
= 4847 4898
= 4795 1
imp 4902 4829
spec 110 4847 1216
spec 4903 4898 4904
= 1 4876
addS 714 112
law 4907
refl 4898
law 4909
subst 4906 4898 4847 4908 4910
mp 4901 4905 4911
mp 4885 4900 4912
+ 4597 1
= 4914 4597
imp 4915 89
all 4916
imp 4917 89
+ 4811 1
= 4919 4811
imp 4920 89
all 4921
imp 4922 89
= 1294 5
imp 4924 89
all 4925
imp 4926 89
+ 4811 5
= 4891 4928
imp 4929 89
all 4930
imp 4931 89
imp 4927 4932
imp 4923 4933
+ 4832 1
= 4935 4832
imp 4936 89
all 4937
imp 4938 89
+ 4832 17
+ 4940 1
+ 4832 5
= 4941 4942
imp 4943 89
all 4944
imp 4945 89
imp 108 4946
imp 4939 4947
all 4948
+ 2751 1
= 4950 112
imp 4951 89
all 4952
imp 4953 89
+ 2751 17
+ 4955 1
= 4956 135
imp 4957 89
all 4958
imp 4959 89
imp 108 4960
imp 4954 4961
all 4962
all 4963
spec 144 714 1216
spec 4964 714 4965
spec 4949 344 4966
spec 4934 305 4967
spec 92 714 1216
mp 4918 4968 4969
mp 713 4970 1216
mp 4881 4913 4971
mp 4860 4875 4972
+ 348 1
= 4974 4618
imp 4975 89
all 4976
imp 4977 89
= 4852 348
imp 4979 89
all 4980
imp 4981 89
= 4866 4815
imp 4983 89
all 4984
imp 4985 89
+ 4815 1
= 4987 5
imp 4988 89
all 4989
imp 4990 89
imp 4991 4870
imp 4986 4992
+ 4832 1116
+ 4994 1
= 4995 17
imp 4996 89
all 4997
imp 4998 89
= 4995 5
imp 5000 89
all 5001
imp 5002 89
imp 108 5003
imp 4999 5004
all 5005
spec 125 4873 1216
spec 5006 717 5007
spec 4993 718 5008
* 347 168
+ 5010 1
= 5011 348
imp 5012 89
all 5013
imp 5014 89
= 4852 5010
imp 5016 89
all 5017
imp 5018 89
* 308 344
= 4866 5020
imp 5021 89
all 5022
imp 5023 89
+ 5020 1
= 5025 5
imp 5026 89
all 5027
imp 5028 89
imp 5029 4870
imp 5024 5030
* 305 6
spec 5006 5032 5007
spec 5031 717 5033
= 4873 5032
= 4851 1
imp 5036 4870
spec 110 4873 1216
spec 5037 5032 5038
= 1 5010
mulS 305 5
law 5041
refl 5032
law 5043
subst 5040 5032 4873 5042 5044
mp 5035 5039 5045
mp 5019 5034 5046
= 1294 347
imp 5048 89
all 5049
imp 5050 89
= 1463 308
imp 5052 89
all 5053
imp 5054 89
= 5025 309
imp 5056 89
all 5057
imp 5058 89
imp 1400 5059
imp 5055 5060
= 1693 1116
imp 5062 89
all 5063
imp 5064 89
* 1116 17
+ 5066 1
= 5067 1117
imp 5068 89
all 5069
imp 5070 89
imp 108 5071
imp 5065 5072
all 5073
= 2650 112
imp 5075 89
all 5076
imp 5077 89
* 1478 17
+ 5079 1
= 5080 148
imp 5081 89
all 5082
imp 5083 89
imp 108 5084
imp 5078 5085
all 5086
all 5087
spec 157 305 1216
spec 5088 305 5089
spec 5074 6 5090
spec 5061 1 5091
spec 92 305 1216
mp 5051 5092 5093
mp 186 5094 1216
mp 5015 5047 5095
mp 4982 5009 5096
= 718 718
spec 4976 17 1216
mp 5098 5099 4734
intro 5100
mp 4978 5097 5101
mp 4856 4973 5102
mp 4810 4850 5103
= 718 715
= 4618 1
imp 5106 4825
spec 110 718 1216
spec 5107 715 5108
= 1 4598
refl 715
law 5111
subst 5110 715 346 1216 5112
subst 5106 346 715 5113 1216
mp 5105 5109 5114
mp 4806 5104 5115
mp 4800 4801 5116
intro 5117
mp 186 5118 1550
intro 5119
dne 5120
intro 5121
intro 5122
intro 5123
gen 5124
gen 5125
gen 5126
gen 5127
gen 5128
gen 5129
mp 728 4794 5130
intro 5131
imp 4605 89
spec 210 1 1216
spec 209 5 5134
imp 444 436
spec 206 5 1216
spec 5136 1 5137
mp 200 5138 1216
mp 204 5135 5139
imp 1395 121
spec 110 5 1216
spec 5141 1 5142
subst 4605 1 5 1216 4727
mp 104 5143 5144
mp 108 1216 5145
intro 5146
mp 5133 5140 5147
intro 5148
gen 5149
gen 5150
mp 709 5132 5151
intro 5152
+ 5 243
= 5154 127
spec 3973 243 1216
* 5 579
+ 17 5157
= 5158 1
= 25 42
spec 15 5 1216
spec 5160 243 5161
subst 5159 244 127 4555 5162
mp 5155 5156 5163
intro 5164
mp 3975 1216 5165
intro 5166
gen 5167
mp 247 4547 5168
intro 5169
dne 5170
intro 5171
gen 5172
gen 5173
gen 5174
gen 5175
mp 706 5153 5176
intro 5177
= 7 127
imp 5179 89
all 5180
imp 5181 89
* 6 346
s 5183
* 5184 1
* 3819 17
s 5186
= 5185 5187
imp 5188 89
all 5189
imp 5190 89
imp 5182 5191
all 5192
imp 5193 89
all 5194
imp 204 523
imp 401 5196
all 5197
* 6 307
s 5199
* 5200 1
* 2269 17
s 5202
= 5201 5203
imp 5204 89
all 5205
imp 5206 89
imp 574 5207
all 5208
imp 5209 89
all 5210
imp 5211 89
imp 5198 5212
imp 515 5213
spec 593 17 1216
spec 5214 5 5215
mp 644 5216 1216
mp 651 5217 1216
+ 3824 112
= 5 5219
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
imp 4410 5224
imp 5225 89
imp 843 3442
imp 828 5227
all 5228
all 5229
imp 5230 89
imp 5226 5231
imp 5232 89
imp 5233 89
all 5234
imp 5235 89
s 4549
* 578 346
+ 5238 17
* 5237 5239
+ 346 5240
= 5241 613
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
imp 611 5246
imp 5247 89
* 3850 112
s 5249
* 3849 336
+ 5251 127
* 5250 5252
+ 336 5253
= 5254 670
imp 5255 89
all 5256
imp 5257 89
imp 5258 89
imp 668 5259
imp 5260 89
imp 677 5261
imp 662 5262
all 5263
all 5264
imp 5265 89
imp 5248 5266
imp 5267 89
s 473
* 237 127
+ 5270 5
* 5269 5271
+ 127 5272
spec 5234 5273 1216
= 25 578
imp 5275 89
all 5276
imp 5277 89
imp 121 2540
spec 175 5 1216
spec 5279 237 5280
= 128 578
imp 5282 89
all 5283
imp 5284 89
= 25 127
imp 5286 89
all 5287
imp 5288 89
= 113 346
imp 5290 89
all 5291
imp 5292 89
imp 3212 121
imp 5293 5294
= 128 17
imp 5296 89
all 5297
imp 5298 89
imp 108 781
imp 5299 5300
all 5301
spec 125 5 1216
spec 5302 112 5303
spec 5295 237 5304
mp 5289 5305 1216
+ 2138 1
= 5307 578
imp 5308 89
all 5309
imp 5310 89
= 128 2138
imp 5312 89
all 5313
imp 5314 89
* 51 346
= 3208 5316
imp 5317 89
all 5318
imp 5319 89
+ 5316 1
= 5321 5
imp 5322 89
all 5323
imp 5324 89
imp 5325 3212
imp 5320 5326
= 3220 17
imp 5328 89
all 5329
imp 5330 89
imp 108 3224
imp 5331 5332
all 5333
spec 125 112 1216
spec 5334 2115 5335
spec 5327 237 5336
= 112 2115
imp 4203 3212
spec 110 112 1216
spec 5339 2115 5340
= 1 2138
spec 56 112 1216
refl 2115
law 5344
subst 5342 2115 112 5343 5345
mp 5338 5341 5346
mp 5315 5337 5347
= 128 127
imp 5349 89
all 5350
imp 5351 89
= 216 344
imp 5353 89
all 5354
imp 5355 89
= 216 305
imp 5357 89
all 5358
imp 5359 89
= 5321 714
imp 5361 89
all 5362
imp 5363 89
imp 3212 5364
imp 5360 5365
= 216 347
imp 5367 89
all 5368
imp 5369 89
+ 2153 1
= 5371 348
imp 5372 89
all 5373
imp 5374 89
imp 108 5375
imp 5370 5376
all 5377
= 5371 148
imp 5379 89
all 5380
imp 5381 89
imp 108 5382
imp 644 5383
all 5384
all 5385
spec 157 51 1216
spec 5386 168 5387
spec 5378 112 5388
spec 5366 112 5389
spec 392 17 1216
mp 5356 5390 5391
spec 92 112 1216
mp 5352 5392 5393
mp 5311 5348 5394
mp 5285 5306 5395
mp 5278 5281 5396
mp 611 1216 5397
* 1 5271
+ 5399 127
* 5400 238
+ 5401 5
= 5273 5402
spec 5243 5400 1216
s 621
* 5405 5239
+ 346 5406
* 1 5239
+ 5408 346
* 5409 579
+ 5410 17
= 5407 5411
s 4411
* 3818 307
+ 5414 5
* 5413 5415
+ 307 5416
* 1 5415
+ 5418 307
* 5419 3819
+ 5420 5
= 5417 5421
all 5422
s 4434
* 3849 17
+ 5425 5
* 5424 5426
+ 17 5427
* 1 5426
+ 5429 17
* 5430 3850
+ 5431 5
= 5428 5432
all 5433
all 5434
spec 606 237 1216
spec 5435 127 5436
spec 5423 5 5437
spec 5412 1 5438
mp 5403 5404 5439
intro 5440
mp 5245 5398 5441
intro 5442
mp 5248 1216 5443
= 4489 5253
imp 5445 89
all 5446
imp 5447 89
* 2927 1
= 5449 5
imp 5450 89
all 5451
imp 5452 89
+ 232 5
= 5454 2964
imp 5455 89
all 5456
imp 5457 89
imp 5458 89
imp 2963 5459
imp 5460 89
imp 5453 5461
imp 2971 5462
+ 5414 112
* 5187 5464
= 169 2973
imp 5466 89
all 5467
imp 5468 89
+ 2978 17
= 867 5470
imp 5471 89
all 5472
imp 5473 89
imp 5474 89
imp 5469 5475
imp 5476 89
* 2973 1
= 5478 5
imp 5479 89
all 5480
imp 5481 89
+ 867 5
= 5483 5470
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
imp 5469 5488
imp 5489 89
imp 5482 5490
imp 5477 5491
all 5492
= 169 3574
imp 5494 89
all 5495
imp 5496 89
+ 3579 17
= 252 5498
imp 5499 89
all 5500
imp 5501 89
imp 5502 89
imp 5497 5503
imp 5504 89
* 3574 1
= 5506 5
imp 5507 89
all 5508
imp 5509 89
+ 252 5
= 5511 5498
imp 5512 89
all 5513
imp 5514 89
imp 5515 89
imp 5497 5516
imp 5517 89
imp 5510 5518
imp 5505 5519
all 5520
all 5521
= 1099 613
imp 5523 89
all 5524
imp 5525 89
imp 5526 89
imp 611 5527
imp 5528 89
+ 1099 5
= 5530 613
imp 5531 89
all 5532
imp 5533 89
imp 5534 89
imp 611 5535
imp 5536 89
imp 625 5537
imp 5529 5538
all 5539
all 5540
all 5541
spec 639 307 1216
spec 5542 346 5543
spec 5522 5 5544
spec 5493 1 5545
spec 5463 5465 5546
mp 677 5547 1216
= 4489 5250
imp 5549 89
all 5550
imp 5551 89
* 308 336
s 5553
* 5554 127
s 5555
= 5449 5556
imp 5557 89
all 5558
imp 5559 89
* 5556 5
= 5449 5561
imp 5562 89
all 5563
imp 5564 89
imp 5560 5565
= 5478 17
imp 5567 89
all 5568
imp 5569 89
= 5478 69
imp 5571 89
all 5572
imp 5573 89
imp 5570 5574
all 5575
spec 421 5184 1216
spec 5576 5187 5577
spec 5566 5464 5578
= 7 307
imp 5580 89
all 5581
imp 5582 89
* 6 336
s 5584
* 5585 1
= 5586 5556
imp 5587 89
all 5588
imp 5589 89
imp 5583 5590
spec 5591 5 1216
mp 662 5592 1216
mp 5552 5579 5593
mp 5448 5548 5594
intro 5595
intro 5596
gen 5597
gen 5598
mp 5265 5444 5599
intro 5600
mp 5268 5274 5601
intro 5602
mp 5236 1216 5603
intro 5604
gen 5605
mp 5195 5218 5606
intro 5607
dne 5608
intro 5609
intro 5610
intro 5611
gen 5612
gen 5613
gen 5614
gen 5615
mp 701 5178 5616
intro 5617
mp 611 1216 1216
intro 5619
intro 5620
mp 619 1216 5621
intro 5622
dne 5623
mp 611 1216 5624
mp 617 1216 1216
intro 5626
intro 5627
mp 619 1216 5628
intro 5629
dne 5630
+ 307 17
= 5632 5219
imp 5633 89
all 5634
imp 5635 89
= 4411 17
imp 5637 89
all 5638
+ 336 112
+ 3855 127
= 5640 5641
imp 5642 89
all 5643
imp 5644 89
* 8 3819
+ 5646 112
= 5632 5647
spec 5643 8 1216
* 18 3850
+ 5650 127
= 3496 5651
* 5 3819
+ 5653 112
= 1 336
refl 307
law 5656
subst 5655 307 5654 1216 5657
* 17 3850
+ 5659 127
+ 5660 1
= 5661 5651
= 1 112
* 3850 5
= 1 5664
refl 4411
law 5666
subst 5665 4411 17 1216 5667
refl 17
law 5669
subst 5663 17 4411 5668 5670
+ 5660 5664
= 5672 1
* 127 346
* 1 5674
* 1 346
* 5 5674
* 5 346
+ 5678 112
+ 5677 5679
+ 5 5680
+ 5676 5681
+ 5675 5682
+ 1 5683
= 1 5651
= 5651 1
+ 5677 5678
+ 5 5687
+ 5676 5688
+ 5675 5689
+ 1 5690
+ 5691 112
* 346 307
* 5 5693
* 5 307
* 17 5693
* 17 307
+ 5696 5697
+ 17 5698
+ 5695 5699
+ 5694 5700
+ 5 5701
+ 5702 127
= 5703 1
+ 5690 112
+ 1 5705
+ 5701 127
+ 5 5707
= 5708 8
= 5707 1
+ 5689 112
+ 5675 5711
+ 5700 127
+ 5694 5713
+ 5694 1
= 5714 5715
= 5713 1
+ 5688 112
+ 5676 5718
+ 5699 127
+ 5695 5720
+ 5695 1
= 5721 5722
= 5720 1
+ 5687 112
+ 5 5725
+ 5698 127
+ 17 5727
= 5728 25
+ 5698 1
+ 5697 1
+ 5696 5731
= 5730 5732
* 307 336
* 112 5734
+ 5735 5
+ 5736 1
+ 5735 8
= 5737 5738
all 5739
spec 23 5677 1216
spec 5740 5678 5741
spec 5733 112 5742
refl 5726
law 5744
subst 5729 5725 5680 5743 5745
+ 5699 1
+ 17 5730
= 5747 5748
+ 112 8
= 159 5750
all 5751
spec 23 5 1216
spec 5752 5687 5753
spec 5749 112 5754
subst 5724 5726 5681 5746 5755
refl 5719
law 5757
subst 5723 5718 5681 5756 5758
+ 5700 1
+ 5695 5747
= 5760 5761
* 17 336
+ 5763 5
+ 5764 1
+ 5763 8
= 5765 5766
all 5767
spec 23 5676 1216
spec 5768 5688 5769
spec 5762 112 5770
subst 5717 5719 5682 5759 5771
refl 5712
law 5773
subst 5716 5711 5682 5772 5774
+ 5701 1
+ 5694 5760
= 5776 5777
* 17 5734
+ 5779 5
+ 5780 1
+ 5779 8
= 5781 5782
all 5783
spec 23 5675 1216
spec 5784 5689 5785
spec 5778 112 5786
subst 5710 5712 5683 5775 5787
refl 5706
law 5789
subst 5709 5705 5683 5788 5790
+ 5702 1
+ 5 5776
= 5792 5793
spec 23 1 1216
spec 22 5690 5795
spec 5794 112 5796
subst 5704 5706 5684 5791 5797
= 5651 4585
= 5650 1
+ 5674 346
+ 51 5801
* 13 5802
+ 5 17
+ 5693 307
+ 51 5805
* 5804 5806
= 5807 1
+ 5675 5676
+ 1 5809
+ 5810 5688
+ 5694 5695
+ 5 5812
+ 5813 5699
= 5814 1
+ 5809 5688
+ 1 5816
+ 5812 5699
+ 5 5818
= 5819 8
+ 5812 1
+ 5694 5722
= 5821 5822
spec 5784 5676 5785
spec 5823 5688 5824
refl 5817
law 5826
subst 5820 5816 5690 5825 5827
+ 5813 1
+ 5 5821
= 5829 5830
spec 22 5809 5795
spec 5831 5688 5832
subst 5815 5817 5691 5828 5833
* 1 5802
* 5 5802
+ 5835 5836
* 5 5806
* 17 5806
+ 5838 5839
= 5840 1
+ 5810 5836
+ 5813 5839
= 5843 5829
= 5839 1
* 5 51
* 5 5801
+ 5846 5847
* 17 51
* 17 5805
+ 5849 5850
= 5851 1
+ 5 5847
+ 17 5850
= 5854 25
+ 5693 1
* 17 5856
+ 5696 70
= 5857 5858
* 112 8
+ 148 410
= 5860 5861
all 5862
spec 74 5 1216
spec 5863 5674 5864
spec 5859 346 5865
refl 5853
law 5867
subst 5855 5847 5687 5866 5868
+ 1 5850
= 5851 5870
spec 53 5 1216
refl 5848
law 5873
subst 5871 5846 5 5872 5874
subst 5852 5853 5688 5869 5875
* 17 216
+ 5849 70
= 5877 5878
spec 5863 51 5864
spec 5879 5801 5880
subst 5845 5848 5688 5876 5881
refl 5842
law 5883
subst 5844 5836 5688 5882 5884
+ 1 5839
= 5840 5886
= 5838 1
* 1 5801
+ 52 5889
* 5 5805
+ 5846 5891
= 5892 1
+ 1 5889
+ 5 5891
= 5895 8
* 5 5856
+ 5694 59
= 5897 5898
spec 74 1 1216
spec 73 5674 5900
spec 5899 346 5901
refl 5894
law 5903
subst 5896 5889 5809 5902 5904
+ 1 5891
= 5892 5906
spec 53 1 1216
refl 5890
law 5909
subst 5907 52 1 5908 5910
subst 5893 5894 5810 5905 5911
* 5 216
+ 5846 59
= 5913 5914
spec 73 51 5900
spec 5915 5801 5916
subst 5888 5890 5810 5912 5917
refl 5837
law 5919
subst 5887 5835 5810 5918 5920
subst 5841 5842 5811 5885 5921
* 5804 1
+ 59 70
= 5923 5924
spec 80 1 1216
spec 79 5 5926
spec 5925 5802 5927
subst 5808 5837 5811 5922 5928
subst 5808 5811 5691 5834 5929
* 13 3819
* 5804 3850
= 5932 5923
= 3850 1
+ 5801 51
+ 5805 51
= 5936 1
+ 51 346
+ 5674 5938
+ 5693 216
+ 51 5856
= 5940 5941
+ 5734 8
+ 5734 1
+ 5 5944
= 5943 5945
all 5946
spec 34 5674 1216
spec 5947 51 5948
spec 5942 346 5949
+ 346 51
+ 5674 5951
+ 307 51
+ 5693 5953
= 5954 5856
+ 1 307
= 3220 5956
spec 15 346 1216
spec 5957 51 5958
refl 5952
law 5960
subst 5955 5951 5938 5959 5961
+ 5805 1
+ 5693 3220
= 5963 5964
+ 5734 5
+ 5966 1
= 5967 5943
all 5968
spec 23 5674 1216
spec 5969 346 5970
spec 5965 51 5971
subst 5937 5952 5939 5962 5972
subst 5937 5939 5802 5950 5973
s 5801
= 1 5936
+ 5801 0
s 5977
+ 5805 0
s 5979
= 5980 193
add0 5801
law 5982
refl 5978
law 5984
subst 5981 5977 5801 5983 5985
addS 5801 0
law 5987
subst 5937 5978 5975 5986 5988
refl 5935
law 5990
subst 5976 5935 5975 5989 5991
= 3850 193
= 3849 1
+ 51 127
* 5995 346
* 5938 307
= 5997 1
+ 346 5674
spec 5957 5674 5958
+ 5316 5674
* 51 307
+ 6002 5693
+ 1 5693
= 6003 6004
spec 56 346 1216
refl 6001
law 6007
subst 6005 5316 346 6006 6008
* 5938 1
* 346 1
+ 55 6011
= 6010 6012
+ 51 5
* 6014 1
+ 55 59
= 6015 6016
all 6017
spec 80 51 1216
spec 6018 127 6019
spec 6013 346 6020
subst 5998 6001 5999 6009 6021
subst 5998 5999 5801 6000 6022
* 1 307
= 3849 6024
= 347 1
+ 127 51
= 3208 4589
spec 15 127 1216
spec 6028 51 6029
= 1 5951
= 5951 1
+ 127 0
s 6033
+ 346 0
s 6035
= 6036 193
add0 127
law 6038
refl 6034
law 6040
subst 6037 6033 127 6039 6041
addS 127 0
law 6043
subst 6032 6034 305 6042 6044
refl 6027
law 6046
subst 6031 6027 305 6045 6047
subst 6026 6027 5995 6030 6048
refl 3818
law 6050
subst 6025 305 5995 6049 6051
subst 5994 5996 5801 6023 6052
refl 3819
law 6054
subst 5993 3818 5801 6053 6055
subst 5934 5975 5935 5992 6056
subst 5934 5935 5802 5974 6057
refl 5931
law 6059
subst 5933 3819 5802 6058 6060
= 5650 3855
spec 5160 1 5161
refl 5646
law 6064
subst 6062 8 13 6063 6065
subst 5800 5931 5803 6061 6066
subst 5800 5803 5691 5930 6067
refl 5647
law 6069
subst 5799 5646 5691 6068 6070
subst 5686 5692 5684 5798 6071
subst 5685 5647 5684 6072 6070
+ 5681 5810
+ 5697 127
+ 5696 6075
+ 17 6076
+ 6077 5813
= 6078 1
+ 5676 5680
+ 5675 6080
+ 1 6081
+ 5 6082
+ 5695 6076
+ 5694 6084
+ 5 6085
+ 17 6086
= 6087 1
+ 5 6081
+ 1 6089
+ 17 6085
+ 5 6091
= 6092 8
= 6091 1
+ 5 6080
+ 5675 6095
+ 17 6084
+ 5694 6097
= 6098 5715
+ 17 5722
+ 5695 25
= 6100 6101
+ 5 113
= 5750 6103
all 6104
spec 34 5 1216
spec 6105 5676 6106
spec 6102 5680 6107
refl 6096
law 6109
subst 6099 6095 5682 6108 6110
+ 17 5715
+ 5694 25
= 6112 6113
spec 6105 5675 6106
spec 6114 6080 6115
subst 6094 6096 5683 6111 6116
refl 6090
law 6118
subst 6093 6089 5683 6117 6119
spec 6105 1 6106
spec 32 6081 6121
subst 6088 6090 5684 6120 6122
+ 5680 5810
+ 5 6124
+ 6076 5813
+ 17 6126
= 6127 25
= 6126 1
+ 5676 5679
+ 5675 6130
+ 1 6131
+ 5677 6132
+ 5695 6075
+ 5694 6134
+ 5 6135
+ 5696 6136
= 6137 1
+ 5677 6131
+ 1 6139
+ 5696 6135
+ 5 6141
= 6142 8
= 6141 1
+ 5677 6130
+ 5675 6145
+ 5696 6134
+ 5694 6147
= 6148 5715
+ 5696 5722
+ 5696 1
+ 5695 6151
= 6150 6152
+ 5735 1
+ 5 6154
= 5738 6155
all 6156
spec 34 5677 1216
spec 6157 5676 6158
spec 6153 5679 6159
refl 6146
law 6161
subst 6149 6145 6080 6160 6162
+ 5696 5715
+ 5694 6151
= 6164 6165
spec 6157 5675 6158
spec 6166 6130 6167
subst 6144 6146 6081 6163 6168
refl 6140
law 6170
subst 6143 6139 6081 6169 6171
+ 5696 8
+ 5 6151
= 6173 6174
spec 6157 1 6158
spec 6175 6131 6176
subst 6138 6140 6082 6172 6177
+ 5679 5810
+ 5677 6179
+ 6075 5813
+ 5696 6181
= 6182 6151
= 6181 1
+ 5676 112
+ 5675 6185
+ 1 6186
+ 5678 6187
+ 5695 127
+ 5694 6189
+ 5 6190
+ 5697 6191
= 6192 1
+ 5678 6186
+ 1 6194
+ 5697 6190
+ 5 6196
= 6197 8
= 6196 1
+ 5678 6185
+ 5675 6200
+ 5697 6189
+ 5694 6202
= 6203 5715
+ 5697 5722
+ 5695 5731
= 6205 6206
* 112 336
+ 6208 8
+ 6208 1
+ 5 6210
= 6209 6211
all 6212
spec 34 5678 1216
spec 6213 5676 6214
spec 6207 112 6215
refl 6201
law 6217
subst 6204 6200 6130 6216 6218
+ 5697 5715
+ 5694 5731
= 6220 6221
spec 6213 5675 6214
spec 6222 6185 6223
subst 6199 6201 6131 6219 6224
refl 6195
law 6226
subst 6198 6194 6131 6225 6227
+ 5697 8
+ 5 5731
= 6229 6230
spec 6213 1 6214
spec 6231 6186 6232
subst 6193 6195 6132 6228 6233
+ 112 5810
+ 5678 6235
+ 127 5813
+ 5697 6237
= 6238 5731
= 6237 1
+ 112 5809
+ 1 6241
+ 127 5812
+ 5 6243
= 6244 8
= 6243 1
+ 112 5676
+ 5675 6247
+ 127 5695
+ 5694 6249
= 6250 5715
= 128 4585
spec 15 112 1216
spec 6252 5676 6253
refl 6248
law 6255
subst 6251 6247 6185 6254 6256
+ 127 5715
+ 5694 128
= 6258 6259
+ 346 8
+ 5 3208
= 6261 6262
all 6263
spec 34 112 1216
spec 6264 5675 6265
spec 6260 5676 6266
subst 6246 6248 6186 6257 6267
refl 6242
law 6269
subst 6245 6241 6186 6268 6270
+ 127 8
+ 5 128
= 6272 6273
spec 6264 1 6265
spec 6274 5809 6275
subst 6240 6242 6187 6271 6276
refl 6236
law 6278
subst 6239 6235 6187 6277 6279
+ 6075 1
+ 5697 128
= 6281 6282
+ 6208 5
+ 6284 1
= 6285 6209
all 6286
spec 23 5678 1216
spec 6287 112 6288
spec 6283 5810 6289
subst 6184 6236 6188 6280 6290
subst 6184 6188 6132 6234 6291
refl 6180
law 6293
subst 6183 6179 6132 6292 6294
+ 6076 1
+ 5696 6281
= 6296 6297
spec 5740 5679 5741
spec 6298 5810 6299
subst 6129 6180 6133 6295 6300
subst 6129 6133 6082 6178 6301
refl 6125
law 6303
subst 6128 6124 6082 6302 6304
+ 6077 1
+ 17 6296
= 6306 6307
spec 5752 5680 5753
spec 6308 5810 6309
subst 6079 6125 6083 6305 6310
subst 6079 6083 5684 6123 6311
+ 5681 4411
+ 6077 5664
= 6314 6306
= 5664 1
* 5802 1
* 5806 5
= 6318 1
* 5801 1
+ 55 6320
* 5805 5
+ 217 6322
= 6323 1
+ 1 6320
+ 5 6322
= 6326 8
= 6322 1
* 5674 1
+ 6329 6011
* 5693 5
* 307 5
+ 6331 6332
= 6333 1
+ 5675 6011
+ 5694 6332
= 6336 5715
* 307 1
= 6338 6024
spec 66 346 1216
spec 6339 1 6340
refl 6335
law 6342
subst 6337 6011 5676 6341 6343
+ 1 6332
= 6333 6345
= 6331 1
* 127 5676
* 346 5695
= 6349 1
* 1 127
* 6351 346
* 5678 1
* 5 6011
= 6353 6354
spec 86 1 1216
spec 85 127 6356
spec 6355 346 6357
* 127 1
* 6359 346
* 346 5
* 6361 307
= 6362 6024
= 6011 5676
spec 66 127 1216
spec 6364 1 6365
refl 6360
law 6367
subst 6363 6359 6351 6366 6368
= 1 6362
* 6361 1
* 346 59
= 6371 6372
* 6332 1
* 307 59
= 6374 6375
all 6376
spec 86 127 1216
spec 6377 1 6378
spec 6373 346 6379
subst 6370 6360 6348 6380 6368
subst 6350 6360 6352 6369 6381
subst 6350 6352 5675 6358 6382
* 127 6011
* 346 6332
= 6385 6011
refl 6384
law 6387
subst 6386 6011 5676 6341 6388
* 5693 1
* 346 6338
= 6390 6391
spec 6377 346 6378
spec 6392 1 6393
subst 6347 6384 6348 6389 6394
subst 6347 6348 5675 6383 6395
refl 6330
law 6397
subst 6346 6329 5675 6396 6398
subst 6334 6335 5809 6344 6399
* 5805 1
+ 6390 6338
= 6401 6402
* 5966 1
* 5734 1
+ 6405 59
= 6404 6406
all 6407
spec 80 5674 1216
spec 6408 346 6409
spec 6403 1 6410
subst 6328 6330 5809 6400 6411
refl 6325
law 6413
subst 6327 6320 5809 6412 6414
+ 1 6322
= 6323 6416
spec 56 1 1216
refl 6321
law 6419
subst 6417 55 1 6418 6420
subst 6324 6325 5810 6415 6421
* 5806 1
+ 55 6401
= 6423 6424
spec 6018 5801 6019
spec 6425 1 6426
subst 6319 6321 5810 6422 6427
= 5664 64
subst 6429 3819 5802 6058 5667
subst 6316 6317 5810 6428 6430
refl 6313
law 6432
subst 6315 4411 5810 6431 6433
+ 1 5664
= 5672 6435
= 5660 1
= 5660 4585
= 5659 1
= 5659 70
refl 5653
law 6441
subst 6440 3819 5802 6058 6442
subst 6439 5836 5688 5882 6443
refl 5654
law 6445
subst 6438 5653 5688 6444 6446
subst 6437 5718 5681 5756 6447
+ 5654 4411
refl 6449
law 6450
subst 6436 5654 5681 6448 6451
subst 5673 6313 6074 6434 6452
subst 5673 6074 5684 6312 6453
subst 5673 5684 5647 6073 6454
subst 5662 4411 17 5671 6455
subst 5652 5654 307 5658 6456
mp 5648 5649 6457
intro 6458
mp 5645 1216 6459
intro 6460
gen 6461
mp 5639 1216 6462
intro 6463
dne 6464
mp 5636 1216 6465
intro 6466
gen 6467
mp 616 5631 6468
intro 6469
dne 6470
mp 630 5625 6471
intro 6472
intro 6473
intro 6474
gen 6475
gen 6476
gen 6477
gen 6478
gen 6479
mp 640 5618 6480
intro 6481
* 127 112
+ 6483 17
* 811 6484
+ 112 6485
= 6486 1
* 5 112
* 1 6488
* 17 112
* 1 6490
* 112 112
* 17 6492
* 1 6493
+ 17 6490
+ 5 6495
+ 6494 6496
+ 6491 6497
+ 6489 6498
+ 64 6499
* 5 6484
+ 6501 112
* 6502 305
+ 6503 17
= 1 6504
= 6504 1
+ 6494 6495
+ 6491 6507
+ 6489 6508
+ 64 6509
+ 6510 5
* 5 17
* 17 127
* 5 6513
* 112 127
* 5 6515
* 127 127
* 112 6517
* 5 6518
+ 112 6515
+ 6519 6520
+ 6516 6521
+ 6514 6522
+ 6512 6523
+ 6524 17
= 6525 1
+ 6509 5
+ 64 6527
+ 6523 17
+ 6512 6529
+ 6512 1
= 6530 6531
= 6529 1
+ 6508 5
+ 6489 6534
+ 6522 17
+ 6514 6536
+ 6514 1
= 6537 6538
= 6536 1
+ 6507 5
+ 6491 6541
+ 6521 17
+ 6516 6543
+ 6516 1
= 6544 6545
= 6543 1
+ 6495 5
+ 6494 6548
+ 6520 17
+ 6519 6550
+ 6519 1
= 6551 6552
= 6550 1
+ 5 6490
+ 17 6555
+ 112 25
+ 17 113
= 6557 6558
all 6274
spec 34 17 1216
spec 6560 5 6561
spec 6559 6490 6562
+ 6490 5
+ 17 6564
+ 6515 17
+ 112 6566
= 6567 113
+ 6515 1
+ 1 6515
= 6569 6570
spec 15 6490 1216
spec 6571 5 6572
refl 6565
law 6574
subst 6568 6564 6555 6573 6575
+ 6520 1
+ 112 6569
= 6577 6578
+ 3298 1
= 6580 6272
all 6581
spec 23 17 1216
spec 6582 6490 6583
spec 6579 5 6584
subst 6554 6565 6556 6576 6585
subst 6554 6556 6496 6563 6586
refl 6549
law 6588
subst 6553 6548 6496 6587 6589
+ 6521 1
+ 6519 6577
= 6591 6592
* 346 346
* 127 6594
* 17 6595
+ 6596 5
+ 6597 1
+ 6596 8
= 6598 6599
all 6600
spec 23 6494 1216
spec 6601 6495 6602
spec 6593 5 6603
subst 6547 6549 6497 6590 6604
refl 6542
law 6606
subst 6546 6541 6497 6605 6607
+ 6522 1
+ 6516 6591
= 6609 6610
* 17 5674
+ 6612 5
+ 6613 1
+ 6612 8
= 6614 6615
all 6616
spec 23 6491 1216
spec 6617 6507 6618
spec 6611 5 6619
subst 6540 6542 6498 6608 6620
refl 6535
law 6622
subst 6539 6534 6498 6621 6623
+ 6523 1
+ 6514 6609
= 6625 6626
* 112 346
* 17 6628
+ 6629 5
+ 6630 1
+ 6629 8
= 6631 6632
all 6633
spec 23 6489 1216
spec 6634 6508 6635
spec 6627 5 6636
subst 6533 6535 6499 6624 6637
refl 6528
law 6639
subst 6532 6527 6499 6638 6640
+ 6524 1
+ 6512 6625
= 6642 6643
+ 6564 1
+ 6490 8
= 6645 6646
all 6647
spec 23 64 1216
spec 6648 6509 6649
spec 6644 5 6650
subst 6526 6528 6500 6641 6651
= 6504 42
= 6503 1
+ 6491 17
+ 64 6655
+ 51 112
* 6656 6657
+ 6516 112
+ 6512 6659
* 6660 5995
= 6661 1
+ 64 6489
+ 6663 6508
+ 6512 6514
+ 6665 1
+ 6512 6538
= 6666 6667
spec 6648 6489 6649
spec 6668 6508 6669
* 64 6657
* 6655 6657
+ 6671 6672
* 6512 5995
* 6659 5995
+ 6674 6675
= 6676 1
+ 6663 6672
+ 6665 6675
= 6679 6666
= 6675 1
+ 6491 6494
+ 6682 6495
+ 6516 6519
+ 6684 1
+ 6516 6552
= 6685 6686
spec 6617 6494 6618
spec 6687 6495 6688
* 6491 6657
* 17 6657
+ 6690 6691
* 6516 5995
* 112 5995
+ 6693 6694
= 6695 1
+ 6682 6691
+ 6684 6694
= 6698 6685
= 6694 1
+ 5849 6490
* 112 51
+ 6702 6515
= 6703 6570
spec 53 17 1216
refl 6701
law 6706
subst 6704 5849 17 6705 6707
* 112 216
+ 6702 410
= 6709 6710
* 127 8
* 127 5
+ 6713 6359
= 6712 6714
all 6715
spec 74 17 1216
spec 6716 51 6717
spec 6711 112 6718
subst 6700 6701 6495 6708 6719
refl 6697
law 6721
subst 6699 6691 6495 6720 6722
+ 1 6694
= 6695 6724
= 6693 1
* 6491 51
* 6491 112
+ 6727 6728
* 6516 51
* 6516 127
+ 6730 6731
= 6732 1
+ 6491 6728
+ 6516 6731
= 6735 6545
= 6731 1
* 6490 112
* 1 6738
* 6515 127
* 5 6740
= 6741 59
* 6515 1
* 112 6359
= 6743 6744
* 6713 1
* 127 59
= 6746 6747
all 6748
spec 86 17 1216
spec 6749 112 6750
spec 6745 112 6751
refl 6739
law 6753
subst 6742 6738 6493 6752 6754
* 6516 1
* 5 6743
= 6756 6757
spec 85 6490 6356
spec 6758 112 6759
subst 6737 6739 6494 6755 6760
refl 6734
law 6762
subst 6736 6728 6494 6761 6763
+ 1 6731
= 6732 6765
spec 53 6491 1216
refl 6729
law 6768
subst 6766 6727 6491 6767 6769
subst 6733 6734 6682 6764 6770
* 6516 216
+ 6730 6756
= 6772 6773
* 6612 8
* 6612 5
* 6612 1
+ 6776 6777
= 6775 6778
all 6779
spec 74 6491 1216
spec 6780 51 6781
spec 6774 112 6782
subst 6726 6729 6682 6771 6783
refl 6692
law 6785
subst 6725 6690 6682 6784 6786
subst 6696 6697 6683 6723 6787
* 6659 1
+ 6756 410
= 6789 6790
* 6613 1
+ 6777 59
= 6792 6793
all 6794
spec 80 6491 1216
spec 6795 17 6796
spec 6791 6657 6797
subst 6681 6692 6683 6788 6798
subst 6681 6683 6508 6689 6799
refl 6678
law 6801
subst 6680 6672 6508 6800 6802
+ 1 6675
= 6676 6804
= 6674 1
* 64 51
* 64 112
+ 6807 6808
* 6512 51
* 6512 127
+ 6810 6811
= 6812 1
+ 64 6808
+ 6512 6811
= 6815 6531
* 6512 1
* 5 70
= 6817 6818
spec 85 5 6356
spec 6819 112 6820
refl 6814
law 6822
subst 6816 6808 6489 6821 6823
+ 1 6811
= 6812 6825
spec 53 64 1216
refl 6809
law 6828
subst 6826 6807 64 6827 6829
subst 6813 6814 6663 6824 6830
* 6512 216
+ 6810 6817
= 6832 6833
* 6490 8
* 6490 5
* 6490 1
+ 6836 6837
= 6835 6838
all 6839
spec 74 64 1216
spec 6840 51 6841
spec 6834 112 6842
subst 6806 6809 6663 6831 6843
refl 6673
law 6845
subst 6805 6671 6663 6844 6846
subst 6677 6678 6664 6803 6847
* 6660 1
+ 6817 6789
= 6849 6850
* 6564 1
+ 6837 59
= 6852 6853
all 6854
spec 80 64 1216
spec 6855 6655 6856
spec 6851 6657 6857
subst 6662 6673 6664 6848 6858
subst 6662 6664 6510 6670 6859
* 6656 344
* 6660 305
= 6862 6849
= 305 1
+ 112 51
spec 6252 51 6253
= 1 6027
= 6027 1
+ 112 0
s 6869
= 6034 193
add0 112
law 6872
refl 6870
law 6874
subst 6871 6869 112 6873 6875
addS 112 0
law 6877
subst 6868 6870 344 6876 6878
refl 6865
law 6880
subst 6867 6865 344 6879 6881
subst 6864 6865 6657 6866 6882
refl 6861
law 6884
subst 6863 344 6657 6883 6885
* 1 305
= 6503 6887
= 6502 1
+ 64 6491
+ 6890 17
+ 6512 6516
+ 6892 1
+ 6512 6545
= 6893 6894
spec 6648 6491 6649
spec 6895 17 6896
= 6502 3496
= 6501 1
* 1 6555
* 5 25
+ 6512 59
= 6901 6902
spec 73 5 5900
spec 6903 6490 6904
= 6501 59
= 6484 1
= 6484 42
= 6359 6351
spec 66 112 1216
spec 6909 17 6910
refl 596
law 6912
subst 6908 504 6490 6911 6913
subst 6907 6564 6555 6573 6914
refl 599
law 6916
subst 6906 596 6555 6915 6917
subst 6899 6900 6890 6905 6918
refl 600
law 6920
subst 6898 599 6890 6919 6921
subst 6889 6891 6656 6897 6922
refl 601
law 6924
subst 6888 600 6656 6923 6925
subst 6654 6861 6658 6886 6926
subst 6654 6658 6510 6860 6927
refl 602
law 6929
subst 6653 601 6510 6928 6930
subst 6506 6511 6500 6652 6931
subst 6505 602 6500 6932 6930
+ 6494 6555
+ 6491 6934
+ 6489 6935
+ 64 6936
+ 17 6937
+ 17 6515
+ 6519 6939
+ 6516 6940
+ 6514 6941
+ 6512 6942
+ 112 6943
= 6944 1
+ 17 6936
+ 64 6946
+ 112 6942
+ 6512 6948
= 6949 6531
= 6948 1
+ 17 6935
+ 6489 6952
+ 112 6941
+ 6514 6954
= 6955 6538
= 6954 1
+ 17 6934
+ 6491 6958
+ 112 6940
+ 6516 6960
= 6961 6545
= 6960 1
+ 6494 6556
+ 112 6939
+ 6519 6965
= 6966 6552
refl 6964
law 6968
subst 6967 6556 6496 6563 6969
+ 112 6552
+ 6519 113
= 6971 6972
spec 6560 6494 6561
spec 6973 6555 6974
subst 6963 6964 6497 6970 6975
refl 6959
law 6977
subst 6962 6958 6497 6976 6978
+ 112 6545
+ 6516 113
= 6980 6981
spec 6560 6491 6561
spec 6982 6934 6983
subst 6957 6959 6498 6979 6984
refl 6953
law 6986
subst 6956 6952 6498 6985 6987
+ 112 6538
+ 6514 113
= 6989 6990
spec 6560 6489 6561
spec 6991 6935 6992
subst 6951 6953 6499 6988 6993
refl 6947
law 6995
subst 6950 6946 6499 6994 6996
+ 112 6531
+ 6512 113
= 6998 6999
spec 6560 64 6561
spec 7000 6936 7001
subst 6945 6947 6500 6997 7002
= 6486 113
= 6485 1
* 1 112
+ 1 7006
+ 51 7007
* 7008 6555
* 5 127
+ 5 7010
+ 51 7011
* 7012 6939
= 7013 1
+ 6489 6682
+ 64 7015
+ 6555 7016
+ 6514 6684
+ 6512 7018
+ 6939 7019
= 7020 1
+ 6494 6490
+ 6491 7022
+ 6489 7023
+ 64 7024
+ 5 7025
+ 6519 6515
+ 6516 7027
+ 6514 7028
+ 6512 7029
+ 17 7030
= 7031 1
+ 5 7024
+ 64 7033
+ 17 7029
+ 6512 7035
= 7036 6531
= 7035 1
+ 5 7023
+ 6489 7039
+ 17 7028
+ 6514 7041
= 7042 6538
= 7041 1
+ 5 7022
+ 6491 7045
+ 17 7027
+ 6516 7047
= 7048 6545
+ 17 6552
+ 6519 25
= 7050 7051
spec 6105 6494 6106
spec 7052 6490 7053
refl 7046
law 7055
subst 7049 7045 6934 7054 7056
+ 17 6545
+ 6516 25
= 7058 7059
spec 6105 6491 6106
spec 7060 7022 7061
subst 7044 7046 6935 7057 7062
refl 7040
law 7064
subst 7043 7039 6935 7063 7065
+ 17 6538
+ 6514 25
= 7067 7068
spec 6105 6489 6106
spec 7069 7023 7070
subst 7038 7040 6936 7066 7071
refl 7034
law 7073
subst 7037 7033 6936 7072 7074
+ 17 6531
+ 6512 25
= 7076 7077
spec 6105 64 6106
spec 7078 7024 7079
subst 7032 7034 6937 7075 7080
+ 6490 7016
+ 5 7082
+ 6515 7019
+ 17 7084
= 7085 25
= 7084 1
+ 6490 7015
+ 64 7088
+ 6515 7018
+ 6512 7090
= 7091 6531
= 7090 1
+ 6490 6682
+ 6489 7094
+ 6515 6684
+ 6514 7096
= 7097 6538
= 7096 1
+ 6490 6494
+ 6491 7100
+ 6515 6519
+ 6516 7102
= 7103 6545
spec 6571 6494 6572
refl 7101
law 7106
subst 7104 7100 7022 7105 7107
+ 6515 6545
+ 6516 6569
= 7109 7110
+ 5674 8
+ 5674 1
+ 5 7113
= 7112 7114
all 7115
spec 34 6490 1216
spec 7116 6491 7117
spec 7111 6494 7118
subst 7099 7101 7023 7108 7119
refl 7095
law 7121
subst 7098 7094 7023 7120 7122
+ 6515 6538
+ 6514 6569
= 7124 7125
spec 7116 6489 7117
spec 7126 6682 7127
subst 7093 7095 7024 7123 7128
refl 7089
law 7130
subst 7092 7088 7024 7129 7131
+ 6515 6531
+ 6512 6569
= 7133 7134
spec 7116 64 7117
spec 7135 7015 7136
subst 7087 7089 7025 7132 7137
refl 7083
law 7139
subst 7086 7082 7025 7138 7140
+ 6939 1
+ 17 6569
= 7142 7143
spec 5752 6490 5753
spec 7144 7016 7145
subst 7021 7083 7026 7141 7146
subst 7021 7026 6937 7081 7147
* 51 6555
* 7007 6555
+ 7149 7150
* 51 6939
* 7011 6939
+ 7152 7153
= 7154 1
+ 6555 7150
+ 6939 7153
= 7157 7142
= 7153 1
+ 6489 6494
+ 6890 7160
+ 6514 6519
+ 6892 7162
= 7163 1
+ 6491 7160
+ 64 7165
+ 6516 7162
+ 6512 7167
= 7168 6531
+ 6516 6538
+ 6514 6545
= 7170 7171
+ 6612 1
+ 5 7173
= 6615 7174
all 7175
spec 34 6491 1216
spec 7176 6489 7177
spec 7172 6494 7178
refl 7166
law 7180
subst 7169 7165 7015 7179 7181
spec 6895 7160 6896
subst 7164 7166 7016 7182 7183
* 7006 6555
+ 6900 7185
* 5 6939
* 7010 6939
+ 7187 7188
= 7189 1
+ 6890 7185
+ 6892 7188
= 7192 6893
= 7188 1
* 7006 5
* 7006 6490
+ 7195 7196
* 7010 17
* 7010 6515
+ 7198 7199
= 7200 1
+ 6489 7196
+ 6514 7199
= 7203 6538
= 7199 1
* 112 6490
* 1 7206
* 127 6515
* 5 7208
= 7209 59
= 7208 1
* 504 112
* 6483 127
= 7213 6351
refl 7212
law 7215
subst 7214 504 6490 6911 7216
= 1 7213
* 6483 1
* 127 410
= 7219 7220
all 6373
spec 86 112 1216
spec 7222 17 7223
spec 7221 112 7224
subst 7218 7212 7206 7225 7216
subst 7211 7212 6738 7217 7226
subst 7211 6738 6493 6752 7227
refl 7207
law 7229
subst 7210 7206 6493 7228 7230
* 7010 1
* 5 6359
= 7232 7233
spec 85 112 6356
spec 7234 6490 7235
subst 7205 7207 6494 7231 7236
refl 7202
law 7238
subst 7204 7196 6494 7237 7239
+ 1 7199
= 7200 7241
= 7198 1
* 1 148
* 5 146
= 7245 59
spec 6909 5 6910
refl 7244
law 7248
subst 7246 148 6488 7247 7249
spec 7234 5 7235
subst 7243 7244 6489 7250 7251
refl 7197
law 7253
subst 7242 7195 6489 7252 7254
subst 7201 7202 7160 7240 7255
* 7010 25
+ 7198 7232
= 7257 7258
* 17 346
* 7260 8
* 7260 5
* 7260 1
+ 7262 7263
= 7261 7264
all 7265
spec 74 7006 1216
spec 7266 5 7267
spec 7259 6490 7268
subst 7194 7197 7160 7256 7269
refl 7191
law 7271
subst 7193 7185 7160 7270 7272
+ 1 7188
= 7189 7274
refl 7186
law 7276
subst 7275 6900 6890 6905 7277
subst 7190 7191 7161 7273 7278
* 7011 1
+ 59 7232
= 7280 7281
spec 79 7006 5926
spec 7282 6555 7283
subst 7159 7186 7161 7279 7284
subst 7159 7161 7016 7184 7285
refl 7156
law 7287
subst 7158 7150 7016 7286 7288
+ 1 7153
= 7154 7290
= 7152 1
* 51 6490
+ 217 7293
* 51 6515
+ 2153 7295
= 7296 1
+ 5 7293
+ 17 7295
= 7299 25
spec 56 6490 1216
refl 7298
law 7302
subst 7300 7293 6490 7301 7303
+ 1 7295
= 7296 7305
spec 56 5 1216
refl 7294
law 7308
subst 7306 217 5 7307 7309
subst 7297 7298 6555 7304 7310
* 51 25
+ 2153 55
= 7312 7313
* 51 8
+ 217 55
= 7315 7316
all 7317
spec 74 51 1216
spec 7318 5 7319
spec 7314 6490 7320
subst 7292 7294 6555 7311 7321
refl 7151
law 7323
subst 7291 7149 6555 7322 7324
subst 7155 7156 7017 7289 7325
* 7012 1
+ 55 7280
= 7327 7328
spec 6018 7007 6019
spec 7329 6555 7330
subst 7014 7151 7017 7326 7331
subst 7014 7017 6937 7148 7332
* 7008 596
* 7012 6484
= 7335 7327
refl 7334
law 7337
subst 7336 596 6555 6915 7338
* 1 6484
= 6485 7340
= 811 1
+ 7007 51
+ 7011 51
= 7344 1
+ 51 7006
+ 1 7346
+ 5 216
+ 51 8
= 7348 7349
spec 34 1 1216
spec 33 51 7351
spec 7350 7006 7352
+ 7006 51
+ 1 7354
+ 7010 51
+ 5 7356
= 7357 8
+ 7010 1
+ 1 7010
= 7359 7360
spec 15 7006 1216
spec 7361 51 7362
refl 7355
law 7364
subst 7358 7354 7346 7363 7365
+ 7011 1
+ 5 7359
= 7367 7368
spec 22 7006 5795
spec 7369 51 7370
subst 7345 7355 7347 7366 7371
subst 7345 7347 7008 7353 7372
s 7007
= 1 7344
+ 7007 0
s 7376
+ 7011 0
s 7378
= 7379 193
add0 7007
law 7381
refl 7377
law 7383
subst 7380 7376 7007 7382 7384
addS 7007 0
law 7386
subst 7345 7377 7374 7385 7387
refl 7343
law 7389
subst 7375 7343 7374 7388 7390
= 811 193
= 714 1
* 6657 1
* 5995 5
= 7395 1
+ 55 410
+ 217 6713
= 7398 1
+ 1 410
+ 5 6713
= 7401 8
spec 6909 1 6910
refl 7400
law 7404
subst 7402 410 7006 7403 7405
+ 1 6713
= 7398 7407
refl 7397
law 7409
subst 7408 55 1 6418 7410
subst 7399 7400 7007 7406 7411
* 5995 1
+ 55 6359
= 7413 7414
spec 6018 112 6019
spec 7415 1 7416
subst 7396 7397 7007 7412 7417
= 714 64
refl 459
law 7420
subst 7419 344 6657 6883 7421
subst 7393 7394 7007 7418 7422
refl 595
law 7424
subst 7392 459 7007 7423 7425
subst 7342 7374 7343 7391 7426
subst 7342 7343 7008 7373 7427
refl 597
law 7429
subst 7341 595 7008 7428 7430
subst 7005 7334 7009 7339 7431
subst 7005 7009 6937 7333 7432
refl 598
law 7434
subst 7004 597 6937 7433 7435
subst 6487 6938 6500 7003 7436
subst 6487 6500 602 6933 7437
gen 7438
gen 7439
gen 7440
gen 7441
mp 607 6482 7442
intro 7443
imp 574 5191
all 7445
imp 7446 89
all 7447
imp 7448 89
imp 204 7449
all 7450
spec 7450 1 1216
spec 92 1 1216
mp 92 7452 7453
intro 7454
imp 458 5191
all 7456
imp 7457 89
all 7458
imp 7459 89
imp 534 7460
imp 7450 7461
all 7462
= 7 0
imp 7464 89
all 7465
imp 7466 89
imp 7467 585
all 7468
imp 7469 89
all 7470
imp 7471 89
imp 97 7472
ind 7450
* 6 112
s 7475
* 7476 1
* 238 0
s 7478
= 7477 7479
imp 7480 89
all 7481
imp 7482 89
imp 7467 7483
all 7484
spec 7470 0 1216
imp 97 186
imp 3724 7487
imp 108 1400
imp 1232 7489
all 7490
spec 125 193 1216
spec 7491 0 7492
spec 7488 1 7493
mp 7467 7494 1216
spec 97 1 1216
mp 97 7495 7496
mp 180 1234 7497
intro 7498
dne 7499
intro 7500
gen 7501
mp 7485 7486 7502
intro 7503
intro 7504
mp 7473 7474 7505
spec 4370 5 4371
mp 102 7507 4373
mp 534 7508 1216
mp 204 1216 7509
= 7 305
imp 7511 89
all 7512
imp 7513 89
* 3850 17
s 7515
= 5201 7516
imp 7517 89
all 7518
imp 7519 89
imp 7514 7520
all 7521
imp 7522 89
all 7523
imp 7524 89
* 539 5
= 7526 5413
imp 7527 89
all 7528
imp 7529 89
imp 7530 89
all 7531
= 113 112
imp 7533 89
all 7534
imp 7535 89
* 664 5
= 7537 5424
imp 7538 89
all 7539
imp 7540 89
imp 7541 89
all 7542
imp 7543 89
imp 5182 7544
imp 5352 7545
imp 3848 7546
imp 3845 7547
imp 3380 1089
imp 401 7549
all 7550
* 830 5
s 5449
= 7552 7553
imp 7554 89
all 7555
imp 7556 89
imp 7557 89
all 7558
imp 7559 89
imp 534 7560
imp 3975 7561
imp 7551 7562
imp 3894 7563
all 7564
= 216 336
imp 7566 89
all 7567
imp 7568 89
imp 519 905
imp 401 7570
all 7571
* 862 5
* 3072 1
s 7574
= 7573 7575
imp 7576 89
all 7577
imp 7578 89
imp 7579 89
all 7580
imp 7581 89
imp 534 7582
imp 530 7583
imp 7572 7584
imp 7569 7585
all 7586
all 7587
spec 555 112 1216
spec 7588 17 7589
spec 7565 17 7590
spec 7548 5 7591
mp 515 7592 1216
mp 526 7593 1216
spec 92 17 1216
mp 7536 7594 7595
mp 884 7596 1216
= 7 347
imp 7598 89
all 7599
imp 7600 89
* 5554 17
s 7602
= 5586 7603
imp 7604 89
all 7605
imp 7606 89
imp 7601 7607
all 7608
imp 7609 89
all 7610
imp 7611 89
= 7 308
imp 7613 89
all 7614
imp 7615 89
* 4119 1
* 4150 17
s 7618
= 7617 7619
imp 7620 89
all 7621
imp 7622 89
imp 7616 7623
all 7624
imp 7625 89
all 7626
imp 7627 89
* 127 7603
+ 7629 17
* 5554 7630
s 7631
= 5586 7632
imp 7633 89
all 7634
imp 7635 89
imp 7601 7636
all 7637
* 17 5413
+ 7639 1
spec 7626 7640 1216
* 862 1
= 7642 5
imp 7643 89
all 7644
imp 7645 89
s 5664
* 5250 7647
* 112 7647
+ 7649 5
* 3850 7650
s 7651
= 1 7632
* 5554 1
s 7654
* 127 7655
+ 7656 1
* 5554 7657
s 7658
* 5556 7655
= 7659 7660
* 4150 1
s 7662
* 5 7663
+ 7664 1
* 4150 7665
s 7666
* 4150 5
s 7668
* 7669 7663
= 7667 7670
all 7671
spec 566 3850 1216
spec 7672 112 7673
spec 7661 5 7674
refl 7652
law 7676
subst 7653 7652 7648 7675 7677
= 1 127
imp 7679 89
* 5556 7603
= 5586 7681
imp 7682 89
all 7683
imp 7684 89
* 4150 346
s 7686
= 7642 7687
imp 7688 89
all 7689
imp 7690 89
* 7687 5
= 7642 7692
imp 7693 89
all 7694
imp 7695 89
imp 7691 7696
= 5506 17
imp 7698 89
all 7699
imp 7700 89
= 5506 69
imp 7702 89
all 7703
imp 7704 89
imp 7701 7705
all 7706
* 193 307
s 7708
spec 421 7709 1216
spec 7707 5250 7710
spec 7697 7647 7711
= 7 346
imp 7713 89
all 7714
imp 7715 89
= 7617 7687
imp 7717 89
all 7718
imp 7719 89
imp 5583 7720
spec 7721 1 1216
spec 209 127 5134
spec 424 1 1216
spec 423 127 7724
mp 7601 7725 1216
mp 3216 7723 7726
mp 7680 7727 1216
mp 7716 7722 7728
mp 5590 7712 7729
mp 7685 1216 7730
intro 7731
* 4150 112
s 7733
* 7687 7734
= 7617 7735
imp 7736 89
all 7737
imp 7738 89
subst 4605 1 127 1216 4727
* 308 232
s 7741
* 7742 1
= 7743 5
imp 7744 89
all 7745
imp 7746 89
* 7647 5250
= 1 7681
* 5556 1
* 1 5556
= 7750 7751
spec 66 5250 1216
spec 7752 7647 7753
refl 7648
law 7755
subst 7749 7648 7748 7754 7756
* 3042 1
= 7758 7603
imp 7759 89
all 7760
imp 7761 89
= 7743 7734
imp 7763 89
all 7764
imp 7765 89
* 7734 5
= 7743 7767
imp 7768 89
all 7769
imp 7770 89
imp 7766 7771
* 1116 867
s 7773
* 7774 1
= 7775 17
imp 7776 89
all 7777
imp 7778 89
= 7775 69
imp 7780 89
all 7781
imp 7782 89
imp 7779 7783
all 7784
spec 421 3013 1216
spec 7785 7647 7786
spec 7772 5250 7787
* 3013 17
= 7789 7647
spec 7760 17 1216
mp 7790 7791 1216
intro 7792
mp 7762 7788 7793
subst 7747 7748 7648 7757 7794
subst 7739 127 1 7740 7795
mp 7685 1216 7796
intro 7797
mp 7680 7732 7798
intro 7799
dne 7800
subst 7646 7648 7652 7678 7801
intro 7802
gen 7803
mp 7638 7641 7804
intro 7805
mp 7628 1216 7806
intro 7807
gen 7808
mp 7529 1216 7809
intro 7810
dne 7811
mp 7612 1216 7812
intro 7813
gen 7814
mp 7532 7597 7815
intro 7816
dne 7817
mp 7525 1216 7818
intro 7819
gen 7820
mp 7448 7510 7821
intro 7822
dne 7823
intro 7824
intro 7825
gen 7826
mp 7463 7506 7827
mp 7451 7455 7828
intro 7829
intro 7830
gen 7831
gen 7832
mp 594 7444 7833
intro 7834
s 148
* 17 7836
+ 7837 5
* 112 7838
s 7839
= 7840 1
* 17 17
* 5 7842
* 1 7843
* 1 17
+ 7845 6512
+ 7844 7846
+ 51 7847
s 504
* 7849 7836
= 1 7850
= 7850 1
+ 51 6512
+ 51 7845
* 7853 7854
+ 51 6490
+ 51 6488
* 7856 7857
= 7858 1
+ 7844 6512
+ 7854 7860
* 5 6493
+ 7862 6490
+ 7857 7863
= 7864 1
+ 7845 7860
+ 51 7866
+ 6488 7863
+ 51 7868
= 7869 216
+ 7862 1
+ 6488 7871
+ 6488 1
+ 7862 7873
= 7872 7874
+ 6513 8
+ 6513 1
+ 5 7877
= 7876 7878
all 7879
spec 34 7845 1216
spec 7880 7844 7881
spec 7875 6512 7882
refl 7867
law 7884
subst 7870 7866 7847 7883 7885
+ 7857 1
+ 51 7873
= 7887 7888
+ 6014 1
= 7890 7349
all 7891
spec 23 51 1216
spec 7892 7845 7893
spec 7889 7860 7894
subst 7865 7867 7848 7886 7895
* 51 7854
* 6512 7854
+ 7897 7898
* 51 7857
* 6490 7857
+ 7900 7901
= 7902 1
+ 7854 7898
+ 7857 7901
= 7905 7887
= 7901 1
+ 6512 7844
+ 6490 1
+ 1 6490
= 7909 7910
spec 15 6512 1216
spec 7911 7844 7912
* 6512 7845
+ 6810 7914
* 6490 51
* 6490 6488
+ 7916 7917
= 7918 1
+ 6512 7914
+ 6490 7917
= 7921 7909
= 7917 1
* 1 7842
* 5 7924
* 5 6492
* 17 7926
= 7927 1
* 64 7842
spec 6819 7842 6820
* 59 7842
* 69 6492
* 1 6492
= 7932 7933
= 70 7845
spec 66 5 1216
spec 7935 1 7936
refl 7931
law 7938
subst 7934 59 64 7937 7939
= 1 7932
* 148 1
* 112 59
= 7942 7943
all 7944
spec 86 5 1216
spec 7945 1 7946
spec 84 7842 7947
subst 7941 7931 7925 7948 7939
subst 7928 7931 7929 7940 7949
subst 7928 7929 7844 7930 7950
* 17 7845
* 5 7952
* 112 6488
* 17 7954
= 7955 70
= 7954 1
* 7845 17
* 6488 1
* 5 410
= 7959 7960
spec 85 17 6356
spec 7961 17 7962
* 70 17
* 148 112
= 7965 7006
= 410 7006
spec 66 17 1216
spec 7967 1 7968
refl 7964
law 7970
subst 7966 70 7845 7969 7971
= 1 7965
spec 6749 1 6750
spec 7944 17 7974
subst 7973 7964 7952 7975 7971
subst 7957 7964 7958 7972 7976
subst 7957 7958 7924 7963 7977
refl 7953
law 7979
subst 7956 7952 7924 7978 7980
* 17 410
= 6837 7982
spec 7945 17 7946
spec 7983 7845 7984
subst 7923 7953 7925 7981 7985
subst 7923 7925 7844 7951 7986
refl 7920
law 7988
subst 7922 7914 7844 7987 7989
+ 1 7917
= 7918 7991
spec 53 6512 1216
refl 7915
law 7994
subst 7992 6810 6512 7993 7995
subst 7919 7920 7908 7990 7996
* 6490 216
+ 7916 6837
= 7998 7999
* 6515 8
* 6515 5
+ 8002 6743
= 8001 8003
all 8004
spec 74 6512 1216
spec 8005 51 8006
spec 8000 7845 8007
subst 7907 7915 7908 7997 8008
subst 7907 7908 7860 7913 8009
refl 7904
law 8011
subst 7906 7898 7860 8010 8012
+ 1 7901
= 7902 8014
= 7900 1
* 51 51
* 51 7845
+ 8017 8018
* 51 6488
+ 8017 8020
= 8021 1
+ 51 8018
+ 51 8020
= 8024 216
spec 56 7845 1216
refl 8023
law 8027
subst 8025 8018 7845 8026 8028
+ 1 8020
= 8021 8030
spec 56 51 1216
refl 8019
law 8033
subst 8031 8017 51 8032 8034
subst 8022 8023 7854 8029 8035
* 51 216
+ 8017 55
= 8037 8038
spec 7318 51 7319
spec 8039 7845 8040
subst 8016 8019 7854 8036 8041
refl 7899
law 8043
subst 8015 7897 7854 8042 8044
subst 7903 7904 7861 8013 8045
* 7856 1
+ 55 6837
= 8047 8048
spec 6018 6512 6019
spec 8049 7854 8050
subst 7859 7899 7861 8046 8051
subst 7859 7861 7848 7896 8052
* 7853 557
* 7856 7836
= 8055 8047
= 7836 1
+ 7845 51
+ 1 6488
= 7873 8059
spec 15 7845 1216
spec 8060 51 8061
s 7845
+ 6488 51
= 1 8064
= 8064 1
+ 7845 0
s 8067
+ 6488 0
s 8069
= 8070 193
add0 7845
law 8072
refl 8068
law 8074
subst 8071 8067 7845 8073 8075
addS 7845 0
law 8077
subst 8066 8068 8063 8076 8078
refl 8058
law 8080
subst 8065 8058 8063 8079 8081
= 7836 193
refl 557
law 8084
subst 8083 70 7845 7969 8085
subst 8057 8063 8058 8082 8086
subst 8057 8058 7854 8062 8087
refl 8054
law 8089
subst 8056 557 7854 8088 8090
* 1 7836
= 7850 8092
= 7849 1
+ 6512 51
spec 7911 51 7912
s 6512
+ 6490 51
= 1 8098
= 8098 1
+ 6512 0
s 8101
+ 6490 0
s 8103
= 8104 193
add0 6512
law 8106
refl 8102
law 8108
subst 8105 8101 6512 8107 8109
addS 6512 0
law 8111
subst 8100 8102 8097 8110 8112
refl 8095
law 8114
subst 8099 8095 8097 8113 8115
= 7849 193
spec 7967 5 7968
refl 562
law 8119
subst 8117 69 6512 8118 8120
subst 8094 8097 8095 8116 8121
subst 8094 8095 7853 8096 8122
refl 563
law 8124
subst 8093 562 7853 8123 8125
subst 7852 8054 7855 8091 8126
subst 7852 7855 7848 8053 8127
subst 7851 563 7848 8128 8125
+ 7847 51
+ 6488 6490
+ 7862 8131
+ 8132 51
= 8133 1
+ 51 7846
+ 7844 8135
+ 7862 216
+ 51 7871
= 8137 8138
* 17 6518
+ 8140 8
+ 8140 1
+ 5 8142
= 8141 8143
all 8144
spec 34 7844 1216
spec 8145 51 8146
spec 8139 7846 8147
+ 7846 51
+ 7844 8149
+ 8131 51
+ 7862 8151
= 8152 7871
= 8151 1
+ 7845 7853
+ 6488 216
= 8156 7888
spec 7880 51 7881
spec 8157 6512 8158
+ 7845 8095
+ 6488 8098
= 8161 7873
refl 8160
law 8163
subst 8162 8095 7853 8096 8164
+ 8131 1
+ 6488 7909
= 8166 8167
+ 6513 5
+ 8169 1
= 8170 7876
all 8171
spec 23 7845 1216
spec 8172 6512 8173
spec 8168 51 8174
subst 8154 8160 8155 8165 8175
subst 8154 8155 8135 8159 8176
refl 8150
law 8178
subst 8153 8149 8135 8177 8179
+ 8132 1
+ 7862 8166
= 8181 8182
+ 8140 5
+ 8184 1
= 8185 8141
all 8186
spec 23 7844 1216
spec 8187 7846 8188
spec 8183 51 8189
subst 8134 8150 8136 8180 8190
subst 8134 8136 7848 8148 8191
s 7847
= 1 8133
+ 7847 0
s 8195
+ 8132 0
s 8197
= 8198 193
add0 7847
law 8200
refl 8196
law 8202
subst 8199 8195 7847 8201 8203
addS 7847 0
law 8205
subst 8134 8196 8193 8204 8206
refl 8130
law 8208
subst 8194 8130 8193 8207 8209
= 7840 193
= 7839 1
* 1 6512
+ 8213 5
+ 1 8214
* 17 8215
* 5 6490
+ 8217 17
+ 5 8218
* 112 8219
= 8220 1
* 17 8214
+ 70 8222
* 112 8218
+ 148 8224
= 8225 1
+ 7845 8222
+ 6488 8224
= 8228 7873
= 8224 1
* 17 8213
+ 8231 69
* 112 8217
+ 8233 504
= 8234 1
+ 7844 69
+ 7862 504
= 8237 7871
refl 8236
law 8239
subst 8238 69 6512 8118 8240
+ 1 504
= 8234 8242
= 8233 1
* 17 6512
* 1 8245
* 5 7206
= 8247 59
= 7206 1
* 6512 17
spec 7983 17 7984
* 69 17
= 7212 7006
refl 8252
law 8254
subst 8253 69 6512 8118 8255
= 1 7212
* 504 1
* 112 70
= 8258 8259
spec 6749 5 6750
spec 8260 17 8261
subst 8257 8252 8245 8262 8255
subst 8249 8252 8250 8256 8263
subst 8249 8250 7843 8251 8264
refl 8246
law 8266
subst 8248 8245 7843 8265 8267
* 7845 6512
spec 7961 6512 7962
* 70 6512
* 148 6490
= 8272 6491
refl 8271
law 8274
subst 8273 70 7845 7969 8275
= 1 8272
spec 7944 6512 7974
subst 8277 8271 8231 8278 8275
subst 8244 8271 8269 8276 8279
subst 8244 8269 8246 8270 8280
subst 8244 8246 7844 8268 8281
refl 8232
law 8283
subst 8243 8231 7844 8282 8284
subst 8235 8236 7860 8241 8285
+ 8217 1
* 112 8287
+ 8233 410
= 8288 8289
spec 6716 8213 6717
spec 8290 5 8291
subst 8230 8232 7860 8286 8292
refl 8227
law 8294
subst 8229 8222 7860 8293 8295
+ 1 8224
= 8225 8297
refl 8223
law 8299
subst 8298 70 7845 7969 8300
subst 8226 8227 7866 8296 8301
spec 6716 1 6717
spec 5862 8214 8303
subst 8221 8223 7866 8302 8304
subst 8221 7866 7847 7883 8305
= 7839 410
= 7838 1
+ 8214 1
+ 8218 5
= 8310 1
+ 8213 13
+ 8217 8
+ 5 8287
= 8313 8314
* 17 6515
+ 8316 8
+ 8316 1
+ 5 8318
= 8317 8319
all 8320
spec 34 8213 1216
spec 8321 1 8322
spec 8315 5 8323
+ 8213 8
+ 8217 18
= 8326 8287
refl 8325
law 8328
subst 8327 8 13 6063 8329
+ 8218 1
+ 8217 25
= 8331 8332
+ 8316 5
+ 8334 1
= 8335 8317
all 8336
spec 23 8213 1216
spec 8337 5 8338
spec 8333 1 8339
subst 8311 8325 8312 8330 8340
subst 8311 8312 8215 8324 8341
= 7838 13
= 7837 1
* 5 7854
* 17 7857
= 8346 1
+ 5 8213
spec 5160 8213 5161
* 5 7845
+ 5846 8350
* 17 6488
+ 5849 8352
= 8353 1
+ 5 8350
+ 17 8352
= 8356 25
= 8352 1
* 64 17
spec 6819 17 6820
* 59 17
* 69 112
= 8362 7006
refl 8361
law 8364
subst 8363 59 64 7937 8365
= 1 8362
spec 84 17 7947
subst 8367 8361 8350 8368 8365
subst 8358 8361 8359 8366 8369
subst 8358 8359 8213 8360 8370
refl 8355
law 8372
subst 8357 8350 8213 8371 8373
+ 1 8352
= 8353 8375
refl 8351
law 8377
subst 8376 5846 5 5872 8378
subst 8354 8355 8348 8374 8379
spec 5879 7845 5880
subst 8347 8351 8348 8380 8381
subst 8347 8348 8214 8349 8382
= 7837 70
refl 558
law 8385
subst 8384 557 7854 8088 8386
subst 8344 8345 8214 8383 8387
refl 559
law 8389
subst 8343 558 8214 8388 8390
subst 8308 8309 8215 8342 8391
refl 560
law 8393
subst 8307 559 8215 8392 8394
subst 8212 8216 7847 8306 8395
refl 561
law 8397
subst 8211 560 7847 8396 8398
subst 7841 8193 8130 8210 8399
subst 7841 8130 7848 8192 8400
subst 7841 7848 563 8129 8401
gen 8402
gen 8403
gen 8404
mp 567 7835 8405
intro 8406
* 2269 5
* 3013 1
s 8409
= 8408 8410
imp 8411 89
all 8412
imp 8413 89
imp 8414 89
all 8415
imp 8416 89
= 58 346
imp 8418 89
all 8419
spec 3847 193 1216
spec 392 1 1216
mp 392 8421 8422
= 113 127
imp 8424 89
all 8425
imp 8426 89
imp 781 186
imp 3686 8428
spec 7491 17 7492
spec 8429 112 8430
+ 193 5
= 8432 17
spec 572 5 1216
+ 6 17
= 8435 1
+ 51 13
+ 168 5
= 1 8438
= 8438 1
+ 51 17
+ 8441 5
= 8442 1
+ 51 18
= 8444 216
refl 7349
law 8446
subst 8445 8 13 6063 8447
+ 8441 1
+ 51 25
= 8449 8450
spec 7892 5 7893
spec 8451 1 8452
subst 8443 7349 8437 8448 8453
= 8438 13
= 168 1
+ 5 51
spec 5160 51 5161
+ 17 51
= 1 8459
= 8459 1
+ 5 0
s 8462
+ 17 0
s 8464
= 8465 193
add0 5
law 8467
refl 8463
law 8469
subst 8466 8462 5 8468 8470
addS 5 0
law 8472
subst 8461 8463 6 8471 8473
refl 8457
law 8475
subst 8460 8457 6 8474 8476
subst 8456 8457 6014 8458 8477
refl 7
law 8479
subst 8455 6 6014 8478 8480
subst 8440 7890 8437 8454 8481
subst 8439 7 8437 8482 8480
+ 216 5
spec 7892 1 7893
spec 7891 5 8485
= 8435 42
= 6 1
+ 1 51
spec 15 1 1216
spec 14 51 8490
= 1 8457
= 8457 1
+ 1 0
s 8494
= 8463 193
add0 1
law 8497
refl 8495
law 8499
subst 8496 8494 1 8498 8500
addS 1 0
law 8502
subst 8493 8495 193 8501 8503
refl 8489
law 8505
subst 8492 8489 193 8504 8506
subst 8488 8489 216 8491 8507
refl 8432
law 8509
subst 8487 193 216 8508 8510
subst 8436 8484 8437 8486 8511
subst 8436 8437 7 8483 8512
subst 8436 7 17 1216 8513
mp 8433 8434 8514
intro 8515
mp 574 8431 8516
mp 8427 8517 1216
mp 5182 8423 8518
* 3997 5
s 7758
= 8520 8521
imp 8522 89
all 8523
imp 8524 89
imp 8525 89
all 8526
imp 8527 89
* 2269 1
* 2268 2268
* 2268 8530
s 8531
= 8529 8532
imp 8533 89
all 8534
= 216 2268
imp 8536 89
all 8537
imp 8538 89
spec 502 535 1216
= 216 714
imp 8541 89
all 8542
imp 8543 89
imp 401 8544
imp 5360 8545
spec 408 168 1216
spec 8546 346 8547
mp 5356 8548 5391
mp 3894 8549 1216
mp 8539 8540 8550
* 347 232
s 8552
* 8553 5
s 7743
= 8554 8555
imp 8556 89
all 8557
imp 8558 89
imp 8559 89
all 8560
imp 8561 89
* 305 17
* 305 3996
* 8563 8564
+ 8565 5
* 3997 8566
= 8567 8521
imp 8568 89
all 8569
imp 8570 89
* 344 5
* 344 2268
* 8572 8573
+ 8574 1
spec 8560 8575 1216
* 2269 8575
* 3013 8574
s 8578
= 8577 8579
spec 8569 8574 1216
= 8567 1
* 2269 8574
+ 8583 8529
* 3997 8565
+ 8585 8520
= 8586 1
+ 8583 8532
* 3996 3996
* 3996 8589
s 8590
+ 8585 8591
= 8592 1
* 663 8574
s 8594
+ 8583 8595
* 2926 8565
s 8597
+ 8585 8598
= 8599 1
+ 2269 663
* 8601 8574
s 8602
+ 3997 2926
* 8604 8565
s 8605
* 1 8565
s 8607
= 8606 8608
= 1 3042
= 3042 1
+ 344 168
* 8612 307
s 8613
+ 305 344
* 8615 336
s 8616
= 8617 1
+ 2268 663
s 8619
= 1 8604
+ 3997 1
+ 3996 1
s 8623
= 8622 8624
spec 11 2268 1216
spec 8625 663 8626
refl 8601
law 8628
subst 8621 8601 8620 8627 8629
= 8617 193
* 8615 1
+ 717 459
= 8632 8633
+ 347 5
* 8635 1
+ 4601 59
= 8636 8637
all 8638
spec 80 344 1216
spec 8639 168 8640
spec 8634 307 8641
refl 8614
law 8643
subst 8631 8613 8619 8642 8644
subst 8618 8620 8601 8630 8645
* 1 336
s 8647
= 3042 8648
+ 344 17
s 8650
= 1 8615
addS 344 17
law 8653
refl 8612
law 8655
subst 8652 8612 8651 8654 8656
= 347 193
+ 305 112
= 1 8659
refl 8650
law 8661
subst 8660 8650 127 1216 8662
refl 305
law 8664
subst 8658 127 8650 8663 8665
subst 6026 8651 8612 8657 8666
refl 3013
law 8668
subst 8649 305 8612 8667 8669
subst 8611 8614 8601 8646 8670
subst 8610 3013 8601 8671 8669
refl 8603
law 8673
subst 8609 8601 3013 8672 8674
+ 8583 8594
s 8676
+ 8585 8597
s 8678
= 8679 193
= 1 8605
* 8604 1
* 3997 1
* 2926 1
+ 8683 8684
= 8682 8685
+ 8553 5
* 8687 1
* 8553 1
+ 8689 59
= 8688 8690
all 8691
spec 80 2269 1216
spec 8692 663 8693
spec 8686 8574 8694
refl 8602
law 8696
subst 8681 8602 8676 8695 8697
refl 8677
law 8699
subst 8680 8676 8602 8698 8700
addS 8583 8594
law 8702
subst 8600 8677 8603 8701 8703
subst 8600 8603 8579 8675 8704
+ 8585 193
= 8592 8706
= 1 8597
= 8597 1
* 168 8572
* 307 8573
* 8710 8711
* 336 8564
* 1 8713
= 8714 8590
* 344 8563
= 1 8716
= 8716 1
* 168 5
* 344 8719
* 344 17
* 305 8721
= 8722 717
refl 8720
law 8724
subst 8723 8719 307 1216 8725
+ 8217 6488
+ 6512 8727
+ 5 8728
= 1 8722
= 8722 1
+ 5 6512
* 6657 8732
* 5995 6495
= 8734 1
+ 8732 8727
+ 6495 1
+ 17 7909
= 8737 8738
spec 5752 6512 5753
spec 8739 8727 8740
* 51 8732
* 112 8732
+ 8742 8743
* 51 6495
* 127 6495
+ 8745 8746
= 8747 1
+ 8732 8743
+ 6495 8746
= 8750 8737
= 8746 1
+ 6488 8217
+ 1 6513
= 7877 8754
spec 15 6488 1216
spec 8755 8217 8756
* 112 6512
+ 148 8758
* 127 6490
+ 146 8760
= 8761 1
+ 6488 8758
+ 6513 8760
= 8764 7877
= 8760 1
* 5 504
* 17 6483
= 8768 70
refl 8767
law 8770
subst 8769 504 6490 6911 8771
* 6488 17
* 6513 1
* 17 6359
= 8774 8775
spec 7945 112 7946
spec 8776 17 8777
* 148 17
* 146 112
= 8780 7006
refl 8779
law 8782
subst 8781 148 6488 7247 8783
= 1 8780
* 146 1
* 127 70
= 8786 8787
spec 7222 5 7223
spec 8788 17 8789
subst 8785 8779 8758 8790 8783
subst 8766 8779 8773 8784 8791
subst 8766 8773 8767 8778 8792
subst 8766 8767 8217 8772 8793
refl 8763
law 8795
subst 8765 8758 8217 8794 8796
+ 1 8760
= 8761 8798
refl 8759
law 8800
subst 8799 148 6488 7247 8801
subst 8762 8763 8753 8797 8802
* 127 25
+ 146 6359
= 8804 8805
* 346 8
+ 6361 6011
= 8807 8808
all 8809
spec 74 112 1216
spec 8810 5 8811
spec 8806 6512 8812
subst 8752 8759 8753 8803 8813
subst 8752 8753 8727 8757 8814
refl 8749
law 8816
subst 8751 8743 8727 8815 8817
+ 1 8746
= 8747 8819
= 8745 1
* 51 6512
+ 217 8822
+ 2153 7293
= 8824 1
+ 5 8822
+ 17 7293
= 8827 25
spec 56 6512 1216
refl 8826
law 8830
subst 8828 8822 6512 8829 8831
+ 1 7293
= 8824 8833
refl 8823
law 8835
subst 8834 217 5 7307 8836
subst 8825 8826 8732 8832 8837
spec 7314 6512 7320
subst 8821 8823 8732 8838 8839
refl 8744
law 8841
subst 8820 8742 8732 8840 8842
subst 8748 8749 8736 8818 8843
spec 7415 8732 7416
subst 8735 8744 8736 8844 8845
subst 8735 8736 8729 8741 8846
* 6657 8719
* 5995 8721
= 8849 7413
= 8721 1
* 8441 5
* 6657 17
= 8853 1
+ 217 69
+ 2153 504
= 8856 1
+ 5 69
+ 17 504
= 8859 25
refl 8858
law 8861
subst 8860 69 6512 8118 8862
= 8856 8242
refl 8855
law 8865
subst 8864 217 5 7307 8866
subst 8857 8858 8732 8863 8867
= 7394 7397
spec 6018 17 6019
spec 8869 5 8870
subst 8854 8855 8732 8868 8871
= 8721 7845
= 344 1
spec 3497 51 3498
= 1 6865
= 6865 1
= 6870 193
add0 17
law 8879
refl 8465
law 8881
subst 8878 8464 17 8880 8882
addS 17 0
law 8884
subst 8877 8465 168 8883 8885
refl 8459
law 8887
subst 8876 8459 168 8886 8888
subst 8874 8459 8441 8875 8889
refl 8719
law 8891
subst 8873 168 8441 8890 8892
subst 8851 8852 8732 8872 8893
refl 8848
law 8895
subst 8850 8719 8732 8894 8896
* 1 8721
= 8722 8898
subst 8899 344 6657 6883 8725
subst 8731 8848 8733 8897 8900
subst 8731 8733 8729 8847 8901
subst 8730 8720 8729 8902 8725
+ 5 6488
* 8441 8904
+ 17 6513
* 6657 8906
= 8907 1
+ 6512 8217
+ 8904 8909
+ 6490 8316
+ 8906 8911
= 8912 1
+ 6488 8909
+ 5 8914
+ 6513 8911
+ 17 8916
= 8917 25
= 8916 1
+ 6512 8753
+ 6513 8316
+ 6490 8921
= 8922 7909
refl 8920
law 8924
subst 8923 8753 8727 8757 8925
+ 6513 7909
+ 6490 7877
= 8927 8928
+ 6628 8
+ 6628 1
+ 5 8931
= 8930 8932
all 8933
spec 34 6488 1216
spec 8934 6512 8935
spec 8929 8217 8936
subst 8919 8920 8728 8926 8937
refl 8915
law 8939
subst 8918 8914 8728 8938 8940
+ 8906 1
+ 17 7877
= 8942 8943
spec 5752 6488 5753
spec 8944 8909 8945
subst 8913 8915 8729 8941 8946
* 51 8904
* 17 8904
+ 8948 8949
* 51 8906
* 112 8906
+ 8951 8952
= 8953 1
+ 8904 8949
+ 8906 8952
= 8956 8942
= 8952 1
+ 69 8352
* 112 6513
+ 504 8960
= 8961 1
+ 6512 8352
+ 6490 8960
= 8964 7909
= 8960 1
* 6512 112
spec 7983 112 7984
* 504 127
= 8969 6351
refl 8362
law 8971
subst 8970 69 6512 8118 8972
= 1 8969
spec 8260 112 8261
subst 8974 8362 8352 8975 8972
subst 8966 8362 8967 8973 8976
subst 8966 8967 8217 8968 8977
refl 8963
law 8979
subst 8965 8352 8217 8978 8980
+ 1 8960
= 8961 8982
refl 8959
law 8984
subst 8983 69 6512 8118 8985
subst 8962 8963 8909 8981 8986
* 112 25
+ 504 410
= 8988 8989
spec 6716 5 6717
spec 8990 6488 8991
subst 8958 8959 8909 8987 8992
refl 8955
law 8994
subst 8957 8949 8909 8993 8995
+ 1 8952
= 8953 8997
= 8951 1
+ 217 8020
* 51 6513
+ 2153 9001
= 9002 1
+ 5 8020
+ 17 9001
= 9005 25
spec 56 6488 1216
refl 9004
law 9008
subst 9006 8020 6488 9007 9009
+ 1 9001
= 9002 9011
refl 9000
law 9013
subst 9012 217 5 7307 9014
subst 9003 9004 8904 9010 9015
spec 7314 6488 7320
subst 8999 9000 8904 9016 9017
refl 8950
law 9019
subst 8998 8948 8904 9018 9020
subst 8954 8955 8910 8996 9021
spec 8869 8904 8870
subst 8908 8950 8910 9022 9023
subst 8908 8910 8729 8947 9024
* 8441 8572
* 6657 8563
= 9027 7394
= 8563 1
* 6657 5
* 5995 17
= 9031 1
+ 217 148
+ 2153 146
= 9034 1
+ 5 148
+ 17 146
= 9037 25
refl 9036
law 9039
subst 9038 148 6488 7247 9040
+ 1 146
= 9034 9042
refl 9033
law 9044
subst 9043 217 5 7307 9045
subst 9035 9036 8904 9041 9046
spec 7415 5 7416
subst 9032 9033 8904 9047 9048
= 8563 7845
refl 8572
law 9051
subst 9050 344 6657 6883 9052
subst 9029 9030 8904 9049 9053
refl 9026
law 9055
subst 9028 8572 8904 9054 9056
* 1 8563
= 8716 9058
refl 8710
law 9060
subst 9059 168 8441 8890 9061
subst 8718 9026 8905 9057 9062
subst 8718 8905 8729 9025 9063
subst 8718 8729 8720 8903 9064
subst 8718 8720 2268 8726 9065
subst 8717 8710 2268 9066 9061
* 3996 1
= 9068 8590
= 1 8713
= 8713 1
* 307 344
* 9072 2268
* 336 305
* 9074 3996
* 1 3996
= 9075 9076
* 336 1
= 9078 8647
spec 66 307 1216
spec 9079 344 9080
refl 9073
law 9082
subst 9077 9072 2268 9081 9083
= 1 9075
* 9074 1
* 336 717
= 9086 9087
* 232 5
* 9089 1
* 232 59
= 9090 9091
all 9092
spec 86 307 1216
spec 9093 344 9094
spec 9088 2268 9095
subst 9085 9073 8711 9096 9083
subst 9071 9073 8530 9084 9097
refl 8711
law 9099
subst 9070 8711 8530 9098 9100
refl 8531
law 9102
subst 9069 8530 8711 9101 9103
subst 8715 2268 8710 9067 9104
* 8563 1
* 2926 9106
* 8716 9078
= 9107 9108
* 2972 59
* 232 1
* 714 9111
= 9110 9112
all 9113
* 4597 59
* 348 70
= 9115 9116
all 9117
all 9118
spec 510 168 1216
spec 9119 307 9120
spec 9114 8572 9121
spec 9109 8573 9122
subst 8709 8712 8531 9105 9123
refl 8594
law 9125
subst 8708 8594 8531 9124 9126
refl 8588
law 9128
subst 8707 8531 8594 9127 9129
subst 8593 8596 8579 8705 9130
+ 8585 1
= 8586 9132
refl 8584
law 9134
subst 9133 8529 8532 1216 9135
subst 8587 8588 8579 9131 9136
+ 8565 1
* 3997 9138
+ 8585 8683
= 9139 9140
* 8553 8
+ 8554 8689
= 9142 9143
all 9144
spec 74 2269 1216
spec 9145 8574 9146
spec 9141 1 9147
subst 8582 8584 8579 9137 9148
mp 8580 8581 9149
intro 9150
mp 8571 8576 9151
intro 9152
mp 8562 1216 9153
intro 9154
gen 9155
mp 8535 8551 9156
intro 9157
dne 9158
mp 8528 1216 9159
intro 9160
gen 9161
mp 8420 8519 9162
intro 9163
dne 9164
mp 8417 1216 9165
intro 9166
gen 9167
mp 533 1216 9168
intro 9169
dne 9170
intro 9171
intro 9172
intro 9173
intro 9174
gen 9175
gen 9176
gen 9177
gen 9178
mp 556 8407 9179
intro 9180
* 6483 69
= 9182 1
* 112 83
* 112 69
* 127 9185
= 9186 1
* 112 6818
* 146 148
= 1 9189
spec 8788 70 8789
refl 506
law 9192
subst 9190 506 9188 9191 9193
= 9186 6359
= 9185 1
* 17 148
= 1 9197
= 9197 1
= 9197 70
refl 6818
law 9201
subst 9200 70 7845 7969 9202
subst 9199 8350 8213 8371 9203
subst 9198 6818 8213 9204 9202
* 17 64
= 8758 1
* 1 69
= 8767 59
refl 9208
law 9210
subst 9209 69 6512 8118 9211
* 7845 5
spec 7961 5 7962
* 70 5
= 8779 7845
refl 9215
law 9217
subst 9216 70 7845 7969 9218
= 1 8779
spec 7944 5 7974
subst 9220 9215 9206 9221 9218
subst 9207 9215 9213 9219 9222
subst 9207 9213 9208 9214 9223
subst 9207 9208 8213 9212 9224
= 9185 410
refl 83
law 9227
subst 9226 59 64 7937 9228
subst 9196 9206 8213 9225 9229
subst 9196 8213 6818 9205 9230
refl 9184
law 9232
subst 9195 83 6818 9231 9233
subst 9187 9188 506 9194 9234
spec 7221 59 7224
subst 9183 9184 506 9235 9236
gen 9237
gen 9238
gen 9239
gen 9240
mp 511 9181 9241
intro 9242
spec 493 1 1216
mp 401 9244 1216
* 168 1
* 17 7842
s 9247
= 9246 9248
imp 9249 89
all 9250
imp 9251 89
s 59
* 6 9253
= 9254 497
spec 9250 9253 1216
s 64
* 193 9257
* 1 1
* 1 9259
s 9260
= 9258 9261
subst 1415 5 193 1216 1417
* 6 5
s 9264
* 265 9265
= 9266 1
+ 9259 9260
+ 9259 9268
+ 9259 9269
+ 1 9270
+ 1 9271
+ 1 9272
+ 51 9273
+ 51 9274
* 193 193
* 193 9276
s 9277
* 6 6
* 6 9279
s 9280
= 1 9281
= 9281 1
+ 9274 51
+ 495 496
+ 495 9285
+ 495 9286
+ 5 9287
+ 5 9288
+ 5 9289
+ 51 9290
+ 9291 51
= 9292 1
+ 9273 51
+ 51 9294
+ 9290 51
+ 51 9296
= 9297 216
= 9296 1
+ 51 9272
+ 1 9300
spec 7350 9272 7352
+ 9272 51
+ 1 9303
+ 9289 51
+ 5 9305
= 9306 8
= 9305 1
+ 51 9271
+ 1 9309
spec 7350 9271 7352
+ 9271 51
+ 1 9312
+ 9288 51
+ 5 9314
= 9315 8
= 9314 1
+ 51 9270
+ 1 9318
spec 7350 9270 7352
+ 9270 51
+ 1 9321
+ 9287 51
+ 5 9323
= 9324 8
= 9323 1
+ 51 9269
+ 9259 9327
+ 495 216
+ 495 1
+ 51 9330
= 9329 9331
+ 7842 8
+ 7842 1
+ 5 9334
= 9333 9335
all 9336
spec 34 9259 1216
spec 9337 51 9338
spec 9332 9269 9339
+ 9269 51
+ 9259 9341
+ 9286 51
+ 495 9343
= 9344 9330
= 9343 1
+ 51 9268
+ 9259 9347
spec 9332 9268 9339
+ 9268 51
+ 9259 9350
+ 9285 51
+ 495 9352
= 9353 9330
= 9352 1
+ 51 9260
+ 9259 9356
spec 9332 9260 9339
+ 9260 51
+ 9259 9359
+ 496 51
+ 495 9361
= 9362 9330
+ 496 1
+ 1 496
= 9364 9365
spec 15 9260 1216
spec 9366 51 9367
refl 9360
law 9369
subst 9363 9359 9356 9368 9370
+ 9285 1
+ 495 9364
= 9372 9373
+ 7842 5
+ 9375 1
= 9376 9333
all 9377
spec 23 9259 1216
spec 9378 9260 9379
spec 9374 51 9380
subst 9355 9360 9357 9371 9381
subst 9355 9357 9347 9358 9382
refl 9351
law 9384
subst 9354 9350 9347 9383 9385
+ 9286 1
+ 495 9372
= 9387 9388
spec 9378 9268 9379
spec 9389 51 9390
subst 9346 9351 9348 9386 9391
subst 9346 9348 9327 9349 9392
refl 9342
law 9394
subst 9345 9341 9327 9393 9395
+ 9287 1
+ 495 9387
= 9397 9398
spec 9378 9269 9379
spec 9399 51 9400
subst 9326 9342 9328 9396 9401
subst 9326 9328 9318 9340 9402
refl 9322
law 9404
subst 9325 9321 9318 9403 9405
+ 9288 1
+ 5 9397
= 9407 9408
spec 22 9270 5795
spec 9409 51 9410
subst 9317 9322 9319 9406 9411
subst 9317 9319 9309 9320 9412
refl 9313
law 9414
subst 9316 9312 9309 9413 9415
+ 9289 1
+ 5 9407
= 9417 9418
spec 22 9271 5795
spec 9419 51 9420
subst 9308 9313 9310 9416 9421
subst 9308 9310 9300 9311 9422
refl 9304
law 9424
subst 9307 9303 9300 9423 9425
+ 9290 1
+ 5 9417
= 9427 9428
spec 22 9272 5795
spec 9429 51 9430
subst 9299 9304 9301 9426 9431
subst 9299 9301 9274 9302 9432
refl 9295
law 9434
subst 9298 9294 9274 9433 9435
+ 9291 1
+ 51 9427
= 9437 9438
spec 7892 9273 7893
spec 9439 51 9440
subst 9293 9295 9275 9436 9441
s 9274
= 1 9292
+ 9274 0
s 9445
+ 9291 0
s 9447
= 9448 193
add0 9274
law 9450
refl 9446
law 9452
subst 9449 9445 9274 9451 9453
addS 9274 0
law 9455
subst 9293 9446 9443 9454 9456
refl 9284
law 9458
subst 9444 9284 9443 9457 9459
= 9281 193
= 9280 1
+ 1 9259
+ 1 9463
+ 51 9464
* 216 9465
+ 5 495
+ 5 9467
+ 51 9468
* 6014 9469
= 9470 1
+ 1 9269
+ 9465 9472
+ 5 9286
+ 9469 9474
= 9475 1
+ 9464 9472
+ 51 9477
+ 9468 9474
+ 51 9479
= 9480 216
= 9479 1
+ 9463 9472
+ 1 9483
+ 9467 9474
+ 5 9485
= 9486 8
= 9485 1
+ 9259 9472
+ 1 9489
+ 495 9474
+ 5 9491
= 9492 8
+ 495 8
+ 5 9330
= 9494 9495
spec 9337 1 9338
spec 9496 9269 9497
refl 9490
law 9499
subst 9493 9489 9271 9498 9500
+ 9467 1
= 9502 9495
spec 22 9259 5795
spec 9503 9472 9504
subst 9488 9490 9272 9501 9505
refl 9484
law 9507
subst 9487 9483 9272 9506 9508
+ 9468 1
+ 5 9502
= 9510 9511
spec 22 9463 5795
spec 9512 9472 9513
subst 9482 9484 9273 9509 9514
refl 9478
law 9516
subst 9481 9477 9273 9515 9517
+ 9469 1
+ 51 9510
= 9519 9520
spec 7892 9464 7893
spec 9521 9472 9522
subst 9476 9478 9274 9518 9523
* 51 9465
* 1 9465
+ 9525 9526
* 51 9469
* 5 9469
+ 9528 9529
= 9530 1
+ 9465 9526
+ 9469 9529
= 9533 9519
= 9529 1
* 1 9464
+ 52 9536
* 5 9468
+ 5846 9538
= 9539 1
+ 1 9536
+ 5 9538
= 9542 8
= 9538 1
* 1 9463
+ 9259 9545
* 5 9467
+ 495 9547
= 9548 9330
* 5 8
+ 495 59
= 9550 9551
spec 73 1 5900
spec 9552 9259 9553
refl 9546
law 9555
subst 9549 9545 9268 9554 9556
spec 9552 9463 9553
subst 9544 9546 9269 9557 9558
refl 9541
law 9560
subst 9543 9536 9269 9559 9561
+ 1 9538
= 9539 9563
refl 9537
law 9565
subst 9564 52 1 5908 9566
subst 9540 9541 9472 9562 9567
spec 5915 9464 5916
subst 9535 9537 9472 9568 9569
refl 9532
law 9571
subst 9534 9526 9472 9570 9572
+ 1 9529
= 9530 9574
= 9528 1
* 51 9464
+ 8017 9577
* 51 9468
+ 8017 9579
= 9580 1
+ 51 9577
+ 51 9579
= 9583 216
= 9579 1
* 51 9463
+ 55 9586
* 51 9467
+ 217 9588
= 9589 1
+ 1 9586
+ 5 9588
= 9592 8
= 9588 1
* 51 9259
+ 55 9595
* 51 495
+ 217 9597
= 9598 1
+ 1 9595
+ 5 9597
= 9601 8
spec 56 9259 1216
refl 9600
law 9604
subst 9602 9595 9259 9603 9605
+ 1 9597
= 9598 9607
refl 9596
law 9609
subst 9608 55 1 6418 9610
subst 9599 9600 9463 9606 9611
spec 7318 1 7319
spec 7317 9259 9613
subst 9594 9596 9463 9612 9614
refl 9591
law 9616
subst 9593 9586 9463 9615 9617
+ 1 9588
= 9589 9619
refl 9587
law 9621
subst 9620 55 1 6418 9622
subst 9590 9591 9464 9618 9623
spec 7317 9463 9613
subst 9585 9587 9464 9624 9625
refl 9582
law 9627
subst 9584 9577 9464 9626 9628
+ 1 9579
= 9580 9630
refl 9578
law 9632
subst 9631 8017 51 8032 9633
subst 9581 9582 9465 9629 9634
spec 8039 9464 8040
subst 9576 9578 9465 9635 9636
refl 9527
law 9638
subst 9575 9525 9465 9637 9639
subst 9531 9532 9473 9573 9640
spec 6018 1 6019
spec 6017 9465 9642
subst 9471 9527 9473 9641 9643
subst 9471 9473 9274 9524 9644
* 216 9276
* 6014 9279
= 9647 6015
= 9279 1
* 216 216
* 6014 6014
= 9651 1
+ 216 9463
spec 7891 9463 8485
* 1 216
+ 8037 9655
* 51 6014
* 5 6014
+ 9657 9658
= 9659 1
+ 216 9655
+ 6014 9658
= 9662 7890
= 9658 1
+ 52 9259
+ 5846 495
+ 1 495
= 9666 9667
refl 9665
law 9669
subst 9668 52 1 5908 9670
spec 5915 1 5916
subst 9664 9665 9463 9671 9672
refl 9661
law 9674
subst 9663 9655 9463 9673 9675
+ 1 9658
= 9659 9677
= 9657 1
+ 8017 217
= 9680 1
+ 51 55
+ 51 217
= 9683 216
refl 9682
law 9685
subst 9684 55 1 6418 9686
+ 1 217
= 9680 9688
refl 8038
law 9690
subst 9689 8017 51 8032 9691
subst 9681 9682 216 9687 9692
spec 8039 1 8040
subst 9679 8038 216 9693 9694
refl 9656
law 9696
subst 9678 8037 216 9695 9697
subst 9660 9661 9653 9676 9698
spec 6017 216 9642
subst 9652 9656 9653 9699 9700
subst 9652 9653 9465 9654 9701
* 216 193
* 6014 6
= 9704 6015
refl 9703
law 9706
subst 9705 193 216 8508 9707
* 1 6
= 9279 9709
refl 9276
law 9711
subst 9710 193 216 8508 9712
subst 9649 9703 9650 9708 9713
subst 9649 9650 9465 9702 9714
refl 9646
law 9716
subst 9648 9276 9465 9715 9717
* 1 9279
= 9280 9719
refl 9277
law 9721
subst 9720 193 216 8508 9722
subst 9462 9646 9466 9718 9723
subst 9462 9466 9274 9645 9724
refl 9278
law 9726
subst 9461 9277 9274 9725 9727
subst 9283 9443 9284 9460 9728
subst 9283 9284 9275 9442 9729
subst 9282 9278 9275 9730 9727
+ 51 216
+ 51 9463
* 9732 9733
+ 51 6014
+ 51 9467
* 9735 9736
= 9737 1
+ 1 9472
+ 51 9739
+ 9733 9740
+ 5 9474
+ 51 9742
+ 9736 9743
= 9744 1
+ 9463 9740
+ 51 9746
+ 9467 9743
+ 51 9748
= 9749 216
= 9748 1
+ 9259 9740
+ 1 9752
+ 495 9743
+ 5 9754
= 9755 8
= 9754 1
+ 9259 9739
+ 51 9758
+ 495 9742
+ 51 9760
= 9761 216
= 9760 1
spec 9496 9472 9497
subst 9763 9490 9272 9501 9764
refl 9759
law 9766
subst 9762 9758 9272 9765 9767
spec 9332 9739 9339
subst 9757 9759 9300 9768 9769
refl 9753
law 9771
subst 9756 9752 9300 9770 9772
spec 9503 9740 9504
subst 9751 9753 9301 9773 9774
subst 9751 9301 9274 9302 9775
refl 9747
law 9777
subst 9750 9746 9274 9776 9778
+ 9736 1
+ 51 9502
= 9780 9781
spec 7892 9463 7893
spec 9782 9740 9783
subst 9745 9747 9275 9779 9784
* 51 9733
* 216 9733
+ 9786 9787
* 51 9736
* 6014 9736
+ 9789 9790
= 9791 1
+ 9733 9787
+ 9736 9790
= 9794 9780
= 9790 1
+ 1 9268
+ 9733 9797
+ 5 9285
+ 9736 9799
= 9800 1
+ 9463 9797
+ 51 9802
+ 9467 9799
+ 51 9804
= 9805 216
= 9804 1
+ 9259 9797
+ 1 9808
+ 495 9799
+ 5 9810
= 9811 8
spec 9496 9268 9497
refl 9809
law 9814
subst 9812 9808 9472 9813 9815
spec 9503 9797 9504
subst 9807 9809 9739 9816 9817
refl 9803
law 9819
subst 9806 9802 9739 9818 9820
spec 9782 9797 9783
subst 9801 9803 9740 9821 9822
* 1 9733
+ 9786 9824
* 5 9736
+ 9789 9826
= 9827 1
+ 9733 9824
+ 9736 9826
= 9830 9780
= 9826 1
+ 52 9545
+ 5846 9547
= 9834 1
+ 1 9545
+ 5 9547
= 9837 8
refl 9836
law 9839
subst 9838 9545 9268 9554 9840
+ 1 9547
= 9834 9842
refl 9833
law 9844
subst 9843 52 1 5908 9845
subst 9835 9836 9797 9841 9846
spec 5915 9463 5916
subst 9832 9833 9797 9847 9848
refl 9829
law 9850
subst 9831 9824 9797 9849 9851
+ 1 9826
= 9827 9853
= 9789 1
+ 8017 9586
+ 8017 9588
= 9857 1
+ 51 9586
+ 51 9588
= 9860 216
refl 9859
law 9862
subst 9861 9586 9463 9615 9863
= 9857 9619
refl 9856
law 9866
subst 9865 8017 51 8032 9867
subst 9858 9859 9733 9864 9868
spec 8039 9463 8040
subst 9855 9856 9733 9869 9870
refl 9825
law 9872
subst 9854 9786 9733 9871 9873
subst 9828 9829 9798 9852 9874
spec 6017 9733 9642
subst 9796 9825 9798 9875 9876
subst 9796 9798 9740 9823 9877
refl 9793
law 9879
subst 9795 9787 9740 9878 9880
+ 1 9790
= 9791 9882
refl 9788
law 9884
subst 9883 9786 9733 9871 9885
subst 9792 9793 9741 9881 9886
* 9735 1
+ 55 6015
= 9888 9889
spec 6018 216 6019
spec 9890 9733 9891
subst 9738 9788 9741 9887 9892
subst 9738 9741 9275 9785 9893
* 193 1
s 9895
* 9732 9896
* 9735 9265
= 9898 9888
= 9265 1
+ 9463 51
+ 9467 51
= 9902 1
+ 51 9259
+ 1 9904
spec 7350 9259 7352
+ 9259 51
+ 1 9907
+ 495 51
+ 5 9909
= 9910 8
= 9330 9667
spec 15 9259 1216
spec 9912 51 9913
refl 9908
law 9915
subst 9911 9907 9904 9914 9916
spec 9503 51 9504
subst 9903 9908 9905 9917 9918
subst 9903 9905 9733 9906 9919
s 9463
= 1 9902
+ 9463 0
s 9923
+ 9467 0
s 9925
= 9926 193
add0 9463
law 9928
refl 9924
law 9930
subst 9927 9923 9463 9929 9931
addS 9463 0
law 9933
subst 9903 9924 9921 9932 9934
refl 9901
law 9936
subst 9922 9901 9921 9935 9937
= 9265 193
= 9264 1
* 216 1
* 6014 5
= 9942 1
+ 55 9259
+ 217 495
= 9945 9667
refl 9944
law 9947
subst 9946 55 1 6418 9948
spec 6017 1 9642
subst 9943 9944 9463 9949 9950
= 9264 64
refl 9895
law 9953
subst 9952 193 216 8508 9954
subst 9940 9941 9463 9951 9955
refl 9896
law 9957
subst 9939 9895 9463 9956 9958
subst 9900 9921 9901 9938 9959
subst 9900 9901 9733 9920 9960
refl 9897
law 9962
subst 9899 9896 9733 9961 9963
* 1 9265
= 9266 9965
s 193
= 265 1
+ 216 51
+ 6014 51
= 9970 1
+ 51 8489
+ 51 8457
= 9973 216
refl 9972
law 9975
subst 9974 8489 216 8491 9976
spec 7891 51 8485
subst 9971 9972 9732 9977 9978
s 216
= 1 9970
+ 216 0
s 9982
+ 6014 0
s 9984
= 9985 193
add0 216
law 9987
refl 9983
law 9989
subst 9986 9982 216 9988 9990
addS 216 0
law 9992
subst 9971 9983 9980 9991 9993
refl 9969
law 9995
subst 9981 9969 9980 9994 9996
= 265 193
refl 9967
law 9999
subst 9998 193 216 8508 10000
subst 9968 9980 9969 9997 10001
subst 9968 9969 9732 9979 10002
* 9967 9896
refl 10004
law 10005
subst 9966 9967 9732 10003 10006
subst 9267 9897 9734 9964 10007
subst 9267 9734 9275 9894 10008
subst 9267 9275 9278 9731 10009
subst 9262 193 5 9263 10010
mp 9255 9256 10011
intro 10012
mp 9252 1216 10013
intro 10014
gen 10015
mp 196 9245 10016
intro 10017
dne 10018
intro 10019
gen 10020
mp 503 9243 10021
intro 10022
spec 198 1 1216
= 0 1
imp 10025 89
imp 401 10026
spec 189 0 1216
spec 10027 1 10028
mp 401 10029 1216
subst 4605 1 0 1216 4727
mp 10025 10030 10031
intro 10032
mp 192 10024 10033
intro 10034
gen 10035
mp 494 10023 10036
intro 10037
imp 481 89
all 10039
= 4391 17
imp 10041 89
all 10042
imp 10043 89
imp 10044 89
imp 762 10045
imp 10046 89
imp 10047 89
all 10048
imp 10049 89
* 193 5
spec 471 10051 1216
spec 10050 17 10052
imp 770 89
all 10054
imp 10055 89
spec 10054 1 1216
imp 4398 770
* 536 1
+ 10059 5
= 10060 307
imp 10061 89
all 10062
imp 10063 89
imp 10064 89
imp 1919 10065
imp 10066 89
imp 10067 1928
all 10068
= 474 336
imp 10070 89
all 10071
imp 10072 89
imp 10073 89
imp 242 10074
imp 10075 89
= 336 244
imp 10077 89
all 10078
imp 10079 89
imp 10080 89
imp 242 10081
imp 10082 89
imp 10076 10083
all 10084
all 10085
spec 485 112 1216
spec 10086 17 10087
spec 10069 5 10088
spec 10058 1 10089
mp 481 10090 1216
mp 251 10057 10091
intro 10092
mp 10056 1216 10093
intro 10094
gen 10095
mp 10040 10053 10096
intro 10097
dne 10098
gen 10099
gen 10100
gen 10101
mp 492 10038 10102
intro 10103
mp 480 1216 4537
intro 10105
dne 10106
mp 242 1216 10107
mp 478 1216 1216
intro 10109
intro 10110
mp 480 1216 10111
intro 10112
dne 10113
spec 615 1 1216
= 346 1
= 1 4550
subst 10117 474 127 1216 4561
subst 10116 474 244 4562 10118
mp 245 10115 10119
intro 10120
mp 617 1216 10121
intro 10122
gen 10123
mp 477 10114 10124
intro 10125
dne 10126
mp 248 10108 10127
intro 10128
intro 10129
gen 10130
gen 10131
gen 10132
gen 10133
mp 486 10104 10134
intro 10135
= 460 168
imp 10137 89
all 10138
imp 10139 89
imp 10140 89
imp 458 10141
imp 10142 89
imp 10143 89
all 10144
imp 10145 89
imp 470 10146
all 10147
= 7 168
imp 10149 89
all 10150
imp 10151 89
+ 9246 5
= 10153 0
imp 10154 89
all 10155
imp 10156 89
imp 10157 89
imp 10152 10158
imp 10159 89
imp 10160 89
all 10161
imp 10162 89
ind 470
+ 58 0
= 10165 0
imp 10166 89
all 10167
imp 10168 89
imp 10169 89
imp 392 10170
imp 10171 89
spec 10161 0 1216
mp 392 1216 8422
* 193 0
+ 10175 0
= 10176 0
spec 10167 0 1216
* 6 0
+ 10179 0
= 10180 1
mul0 193
law 10182
add0 10175
law 10184
subst 10181 10175 0 10183 10185
mp 10177 10178 10186
intro 10187
mp 10169 10174 10188
intro 10189
mp 10172 10173 10190
intro 10191
mp 10163 10164 10192
+ 717 5
= 10194 344
imp 10195 89
all 10196
imp 10197 89
imp 10198 89
imp 7514 10199
imp 10200 89
imp 10201 89
all 10202
imp 10203 89
mp 464 1216 1216
intro 10205
intro 10206
mp 466 1216 10207
intro 10208
dne 10209
+ 4601 5
= 10211 305
imp 10212 89
all 10213
imp 10214 89
imp 10215 89
imp 7601 10216
imp 10217 89
imp 10218 89
all 10219
imp 10220 89
= 6 344
imp 10222 89
= 2193 305
imp 10224 89
all 10225
imp 10226 89
+ 717 168
= 10228 344
imp 10229 89
all 10230
imp 10231 89
imp 10232 89
imp 10227 10233
imp 10234 89
spec 10219 6 1216
imp 8456 89
= 940 5
imp 10238 89
all 10239
imp 10240 89
imp 10237 10241
imp 1400 10242
spec 210 6 1216
spec 10243 344 10244
mp 3707 10245 1216
mp 10223 10246 1216
mp 10227 1216 10247
+ 459 6
= 10249 168
spec 10230 1 1216
+ 714 168
= 10252 1
s 460
s 4583
= 10255 193
refl 10254
law 10257
subst 10256 460 17 1216 10258
addS 459 5
law 10260
subst 10253 10254 168 10259 10261
mp 10250 10251 10262
intro 10263
mp 10232 10248 10264
intro 10265
mp 10235 10236 10266
intro 10267
mp 10221 1216 10268
intro 10269
+ 717 0
= 10271 344
imp 10272 89
all 10273
imp 10274 89
imp 10275 89
imp 5360 10276
imp 10277 89
spec 10219 0 1216
spec 392 112 1216
mp 5360 1216 10280
* 344 193
+ 10282 0
= 10283 168
spec 10273 193 1216
+ 5032 0
= 10286 1
+ 459 344
= 4873 1
+ 64 1
+ 64 168
= 10290 10291
= 1 305
= 1 168
refl 6
law 10295
subst 10294 6 344 1216 10296
refl 344
law 10298
subst 10293 344 6 10297 10299
+ 58 6
refl 10301
law 10302
subst 10292 6 344 10300 10303
subst 10289 10249 168 10262 10304
mulS 344 1
law 10306
add0 10282
law 10308
subst 10287 10282 10288 10307 10309
subst 10287 10288 168 10305 10310
mp 10284 10285 10311
intro 10312
mp 10275 10281 10313
intro 10314
mp 10278 10279 10315
intro 10316
mp 10221 1216 10317
intro 10318
mp 10223 10270 10319
intro 10320
dne 10321
mp 10221 1216 10322
intro 10323
gen 10324
mp 463 10210 10325
intro 10326
dne 10327
intro 10328
mp 466 1216 4762
intro 10330
dne 10331
mp 458 10329 10332
mp 10204 1216 10333
intro 10334
gen 10335
mp 469 1216 10336
intro 10337
dne 10338
intro 10339
gen 10340
mp 10148 10193 10341
gen 10342
mp 472 10136 10343
intro 10344
= 8 344
imp 10346 89
all 10347
imp 10348 89
imp 10349 440
imp 401 10350
all 10351
imp 10352 444
imp 10353 89
imp 10354 89
imp 401 10355
imp 10356 89
imp 10357 89
all 10358
imp 10359 89
imp 452 10360
all 10361
= 8 0
imp 10363 89
all 10364
imp 10365 89
imp 10366 440
imp 401 10367
all 10368
imp 10369 200
imp 10370 89
imp 10371 89
imp 401 10372
imp 10373 89
imp 10374 89
all 10375
imp 10376 89
ind 452
= 59 168
imp 10379 89
all 10380
imp 10381 89
imp 10366 10382
imp 401 10383
all 10384
imp 102 89
imp 10385 10386
imp 10387 89
imp 10388 89
imp 392 10389
imp 10390 89
spec 10375 193 1216
= 216 0
imp 10393 89
all 10394
imp 10395 89
spec 181 0 1216
imp 108 401
imp 397 10398
all 10399
spec 125 51 1216
spec 10400 1 10401
spec 10399 0 10402
mp 401 10403 1216
mp 10366 10404 1216
mp 10396 10397 10405
intro 10406
dne 10407
intro 10408
intro 10409
gen 10410
mp 10385 1216 10411
mp 102 10412 4373
intro 10413
mp 10388 10174 10414
intro 10415
mp 10391 10392 10416
intro 10417
mp 10377 10378 10418
= 8 305
imp 10420 89
all 10421
imp 10422 89
imp 10423 440
imp 401 10424
all 10425
imp 781 89
imp 10426 10427
imp 10428 89
imp 10429 89
imp 401 10430
imp 10431 89
imp 10432 89
all 10433
imp 10434 89
* 5 168
= 216 10436
imp 10437 89
all 10438
imp 10439 89
* 17 344
= 59 10441
imp 10442 89
all 10443
imp 10444 89
imp 10349 10445
imp 401 10446
all 10447
= 113 10436
imp 10449 89
all 10450
imp 10451 89
imp 10452 89
imp 10448 10453
imp 10454 89
imp 10455 89
imp 10440 10456
imp 10457 89
spec 10433 9709 1216
= 216 168
imp 10460 89
all 10461
imp 10462 89
spec 408 1 1216
spec 407 6 10464
mp 401 10465 1216
spec 392 5 1216
mp 10463 10466 10467
mp 10440 1216 10468
imp 10294 89
= 70 112
imp 10471 89
all 10472
imp 10473 89
= 70 148
imp 10475 89
all 10476
imp 10477 89
imp 10474 10478
spec 421 1 1216
spec 420 5 10480
spec 10479 168 10481
imp 519 260
imp 401 10483
spec 10484 1 1216
mp 401 10485 1216
spec 423 17 7724
spec 209 168 5134
mp 10349 10488 1216
mp 10470 10489 1216
mp 458 10487 10490
mp 436 10486 10491
mp 440 10482 10492
mp 10445 1216 10493
intro 10494
= 64 10436
spec 10443 5 1216
= 7845 10441
subst 4605 1 168 1216 4727
* 1 344
= 459 10500
spec 66 168 1216
spec 10501 5 10502
subst 10498 168 1 10499 10503
mp 10496 10497 10504
intro 10505
mp 10445 1216 10506
intro 10507
mp 10470 10495 10508
intro 10509
dne 10510
intro 10511
intro 10512
gen 10513
mp 10448 1216 10514
= 8 10436
imp 10516 89
all 10517
imp 10518 89
spec 3489 1 3490
spec 5301 9709 10520
mp 121 10521 1216
spec 431 1 1216
spec 430 6 10523
mp 10463 10524 10467
mp 10519 10522 10525
mp 10452 10515 10526
intro 10527
mp 10455 10469 10528
intro 10529
mp 10458 10459 10530
intro 10531
intro 10532
mp 121 1216 1216
intro 10534
intro 10535
mp 445 1216 10536
intro 10537
dne 10538
mp 121 10533 10539
intro 10540
mp 443 1216 1216
intro 10542
intro 10543
mp 445 1216 10544
intro 10545
dne 10546
mp 443 10541 10547
intro 10548
mp 446 1216 1216
intro 10550
intro 10551
mp 448 1216 10552
intro 10553
dne 10554
mp 446 10549 10555
intro 10556
mp 448 1216 3664
intro 10558
dne 10559
mp 401 10557 10560
intro 10561
mp 449 10562 1216
mp 10435 1216 10563
intro 10564
gen 10565
mp 451 1216 10566
intro 10567
dne 10568
intro 10569
gen 10570
mp 10362 10419 10571
gen 10572
mp 454 10345 10573
intro 10574
+ 5849 1
= 10576 69
imp 10577 89
all 10578
imp 10579 89
= 25 5849
imp 10581 89
all 10582
imp 10583 89
= 113 6702
imp 10585 89
all 10586
imp 10587 89
+ 6702 1
= 10589 5
imp 10590 89
all 10591
imp 10592 89
imp 10593 121
imp 10588 10594
spec 5302 5846 5303
spec 10595 59 10596
= 5 5846
spec 5141 5846 5142
= 1 5849
refl 5846
law 10601
subst 10600 5846 5 5872 10602
mp 10598 10599 10603
mp 10584 10597 10604
= 10589 148
imp 10606 89
all 10607
imp 10608 89
imp 401 10609
imp 7536 10610
= 147 6713
imp 10612 89
all 10613
imp 10614 89
imp 108 10615
imp 5352 10616
all 10617
= 3208 112
imp 10619 89
all 10620
imp 10621 89
* 346 17
+ 10623 1
= 10624 148
imp 10625 89
all 10626
imp 10627 89
imp 108 10628
imp 10622 10629
all 10630
all 10631
spec 157 5 1216
spec 10632 5 10633
spec 10618 51 10634
spec 10611 1 10635
mp 3699 10636 3701
mp 401 10637 1216
mp 10580 10605 10638
intro 10639
gen 10640
gen 10641
mp 432 10575 10642
intro 10643
+ 8459 1
= 10645 8457
imp 10646 89
all 10647
imp 10648 89
= 6580 18
imp 10650 89
all 10651
imp 10652 89
imp 10653 5299
all 10654
spec 166 5 1216
spec 10655 1 10656
spec 164 51 10657
= 169 8457
imp 10659 89
all 10660
imp 10661 89
= 10645 168
imp 10663 89
all 10664
imp 10665 89
+ 6865 1
= 10667 344
imp 10668 89
all 10669
imp 10670 89
= 10667 5
imp 10672 89
all 10673
imp 10674 89
imp 1400 10675
imp 10671 10676
+ 6027 1
= 10678 17
imp 10679 89
all 10680
imp 10681 89
= 10678 5
imp 10683 89
all 10684
imp 10685 89
imp 108 10686
imp 10682 10687
all 10688
spec 125 8457 1216
spec 10689 6 10690
spec 10677 8489 10691
= 8457 6
imp 8461 10675
spec 110 8457 1216
spec 10694 6 10695
subst 10294 6 6014 8478 10296
subst 8461 6014 6 10697 8458
mp 10693 10696 10698
mp 10666 10692 10699
= 7 8457
imp 10701 89
all 10702
imp 10703 89
= 345 168
imp 10705 89
all 10706
imp 10707 89
imp 186 1400
imp 10708 10709
spec 3762 193 3763
spec 10710 8489 10711
mp 173 10712 1216
= 193 8489
imp 8488 186
spec 110 193 1216
spec 10715 8489 10716
subst 8492 8489 216 8491 8506
subst 8488 216 8489 10718 8508
mp 10714 10717 10719
mp 10704 10713 10720
mp 10662 10700 10721
mp 10649 10658 10722
intro 10723
gen 10724
gen 10725
mp 425 10644 10726
intro 10727
= 6359 504
imp 10729 89
all 10730
imp 10731 89
* 112 64
= 10733 69
spec 10730 64 1216
* 127 6512
= 10736 1
* 410 5
* 6713 17
= 10739 7845
refl 10738
law 10741
subst 10740 410 17 1216 10742
= 1 10739
spec 7222 1 7223
spec 6748 5 10745
subst 10744 10738 10733 10746 10742
subst 10737 10738 69 10743 10747
mp 10734 10735 10748
intro 10749
mp 10732 1216 10750
intro 10751
gen 10752
mp 413 1216 10753
intro 10754
dne 10755
intro 10756
gen 10757
gen 10758
gen 10759
mp 422 10728 10760
intro 10761
+ 8017 1
= 10763 69
imp 10764 89
all 10765
imp 10766 89
= 216 8017
imp 10768 89
all 10769
imp 10770 89
= 10763 5
imp 10772 89
all 10773
imp 10774 89
imp 10775 401
imp 10771 10776
spec 10400 8017 10401
spec 10777 59 10778
= 51 8017
= 51 1
imp 10781 401
spec 110 51 1216
spec 10782 8017 10783
= 1 8017
refl 8017
law 10786
subst 10785 8017 51 8032 10787
mp 10780 10784 10788
mp 10771 10779 10789
= 10763 148
imp 10791 89
all 10792
imp 10793 89
imp 401 10794
imp 644 10795
= 5371 6713
imp 10797 89
all 10798
imp 10799 89
imp 108 10800
imp 515 10801
all 10802
spec 5386 5 5387
spec 10803 51 10804
spec 10796 1 10805
mp 397 10806 1216
mp 401 10807 1216
mp 10767 10790 10808
intro 10809
intro 10810
gen 10811
gen 10812
mp 409 10762 10813
intro 10814
imp 97 392
spec 175 0 1216
spec 10816 1 10817
mp 97 10818 7496
gen 10819
mp 393 10815 10820
intro 10821
= 3208 127
imp 10823 89
all 10824
imp 10825 89
= 1294 1118
imp 10827 89
all 10828
imp 10829 89
+ 1123 346
= 17 10831
imp 10832 89
all 10833
imp 10834 89
imp 10835 89
imp 10830 10836
imp 10837 89
imp 10838 89
imp 1115 10839
imp 10840 89
imp 10841 89
imp 231 10842
imp 10843 89
imp 10844 89
all 10845
imp 10846 89
imp 10847 89
all 10848
imp 10849 89
imp 1456 121
imp 10850 10851
imp 10826 10852
= 3220 346
imp 10854 89
all 10855
imp 10856 89
imp 1505 1688
imp 10857 10858
all 10859
= 3235 112
imp 10861 89
all 10862
imp 10863 89
= 169 1099
imp 10865 89
all 10866
imp 10867 89
imp 10868 1350
all 10869
all 10870
* 1595 5
s 10872
= 306 10873
imp 10874 89
all 10875
imp 10876 89
* 1 10873
+ 10878 127
= 17 10879
imp 10880 89
all 10881
imp 10882 89
imp 10883 89
imp 10877 10884
imp 10885 89
imp 10886 89
imp 10871 10887
imp 10888 89
imp 10889 89
imp 231 10890
imp 10891 89
imp 10892 89
all 10893
imp 10894 89
imp 10895 89
all 10896
imp 10897 89
imp 10898 1734
imp 10864 10899
all 10900
all 10901
all 1784
all 10903
all 10904
spec 381 127 1216
spec 10905 112 10906
spec 10902 17 10907
spec 10860 5 10908
spec 10853 1 10909
intro 10910
gen 10911
gen 10912
gen 10913
gen 10914
gen 10915
mp 388 10822 10916
intro 10917
spec 3762 1 3763
spec 7490 5 10919
spec 1402 1 1403
mp 108 10921 1216
mp 187 10922 1216
mp 186 10920 10923
mp 204 10924 1216
mp 3748 3749 10925
intro 10926
dne 10927
intro 10928
intro 10929
gen 10930
gen 10931
mp 215 10918 10932
intro 10933
mp 192 10024 1216
spec 975 1 1216
+ 305 5
= 10937 1
= 1 133
refl 135
law 10940
subst 10939 135 17 1216 10941
subst 5663 17 135 10942 5670
= 10937 128
+ 51 3496
+ 112 193
+ 127 6
= 1 10947
= 10947 1
+ 112 216
+ 127 6014
= 10951 1
+ 51 113
+ 51 3298
= 10954 216
spec 6252 1 6253
refl 10953
law 10957
subst 10955 113 3496 10956 10958
+ 127 216
+ 51 128
= 10960 10961
spec 6264 51 6265
spec 10962 1 10963
subst 10952 10953 10945 10959 10964
= 10947 128
refl 10946
law 10967
subst 10966 193 216 8508 10968
subst 10949 10950 10945 10965 10969
subst 10948 10946 10945 10970 10968
+ 6657 1
+ 5995 5
= 10973 1
+ 5995 1
= 10975 10961
spec 7892 112 7893
spec 10976 1 10977
subst 10974 10953 10945 10959 10978
= 10937 13
refl 345
law 10981
subst 10980 344 6657 6883 10982
subst 10938 10972 10945 10979 10983
subst 10938 10945 10946 10971 10984
subst 10944 193 5 9263 10985
subst 10938 135 17 10943 10986
mp 1229 10936 10987
intro 10988
mp 977 1216 10989
intro 10990
gen 10991
mp 196 10935 10992
intro 10993
dne 10994
mp 1232 1216 10995
intro 10996
= 112 1
= 112 113
= 1 6869
refl 8464
law 11001
subst 11000 8464 17 8880 11002
subst 10999 0 1 10031 11003
subst 10998 25 5 1216 11004
mp 37 1216 11005
intro 11006
dne 11007
mp 1232 1216 11008
intro 11009
mp 192 10997 11010
intro 11011
dne 11012
mp 1232 1216 11013
intro 11014
gen 11015
mp 107 1216 11016
intro 11017
dne 11018
intro 11019
intro 11020
gen 11021
gen 11022
mp 211 10934 11023
intro 11024
= 8 168
imp 11026 89
all 11027
imp 11028 89
imp 995 11029
all 11030
imp 206 11031
all 11032
imp 97 89
imp 11034 10366
all 11035
ind 206
mp 97 1216 7496
intro 11038
dne 11039
intro 11040
gen 11041
mp 11036 11037 11042
= 25 344
imp 11044 89
all 11045
imp 11046 89
spec 175 1 1216
spec 174 17 11048
imp 10427 519
spec 11050 1 1216
= 306 6
imp 11052 89
all 11053
imp 11054 89
imp 781 11055
spec 175 17 1216
spec 11056 1 11057
mp 121 11058 1216
subst 1408 193 5 9263 11059
mp 1232 1216 11060
intro 11061
mp 444 11051 11062
mp 436 11049 11063
subst 10423 193 5 9263 11064
mp 11047 1216 11065
intro 11066
gen 11067
mp 196 10935 11068
intro 11069
dne 11070
mp 11029 1216 11071
intro 11072
spec 97 6 1216
subst 10349 0 1 10031 11074
mp 11029 1216 11075
intro 11076
mp 192 11073 11077
intro 11078
dne 11079
intro 11080
gen 11081
intro 11082
gen 11083
mp 11033 11043 11084
mp 207 11025 11085
intro 11086
= 193 0
imp 11088 89
= 6 193
imp 11090 89
all 11091
imp 11092 89
imp 11089 11093
imp 198 11094
all 11095
= 0 0
imp 11097 89
= 0 193
imp 11099 89
all 11100
imp 11101 89
imp 11098 11102
ind 198
refl 0
law 11105
mp 11097 1216 11106
intro 11107
dne 11108
intro 11109
mp 11103 11104 11110
= 193 193
spec 11091 1 1216
refl 193
law 11114
mp 11112 11113 11115
intro 11116
intro 11117
intro 11118
gen 11119
mp 11096 11111 11120
mp 199 11087 11121
intro 11122
mp 186 10920 1216
spec 110 1 1216
spec 109 5 11125
subst 1415 5 1 1216 1417
mp 4605 11126 11127
mp 204 11124 11128
mp 3748 3749 11129
intro 11130
intro 11131
gen 11132
gen 11133
mp 190 11123 11134
intro 11135
nz 1
law 11137
+ 5 193
= 11139 8462
+ 1 6
= 11141 8494
= 6 0
imp 11142 11143
+ 1 168
= 11145 13
= 168 5
imp 11146 11147
all 11148
spec 46 193 1216
spec 11149 0 11150
spec 11144 5 11151
+ 17 6
= 11153 1
= 1 8464
refl 8462
law 11156
subst 11155 8462 5 8468 11157
subst 8440 5 8462 11158 1216
+ 17 6014
= 11160 1
+ 17 216
= 11162 8450
spec 6105 51 6106
spec 11163 1 11164
subst 11161 7349 8437 8448 11165
= 11153 25
refl 11139
law 11168
subst 11167 193 216 8508 11169
subst 11154 7348 8437 11166 11170
subst 11154 8437 7 8483 11171
subst 11154 7 8462 11159 11172
mp 11140 11152 11173
mp 11088 11138 11174
mp 89 1216 11175
intro 11176
gen 11177
mp 179 1216 11178
intro 11179
dne 11180
intro 11181
gen 11182
mp 182 11136 11183
intro 11184
spec 10706 1 1216
+ 344 5
= 11187 193
= 1 135
refl 25
law 11190
subst 11189 25 5 1216 11191
subst 1415 5 25 11192 1417
= 11187 1
+ 51 42
s 25
s 135
= 1 11197
= 11197 1
+ 42 51
+ 5 112
+ 11201 51
= 11202 1
+ 1 8441
spec 7350 17 7352
+ 1 8459
+ 5 6865
= 11207 8
refl 11206
law 11209
subst 11208 8459 8441 8875 11210
+ 11201 1
= 11212 6103
spec 22 17 5795
spec 11213 51 11214
subst 11203 11206 11204 11211 11215
subst 11203 11204 11195 11205 11216
s 42
= 1 11202
+ 42 0
s 11220
+ 11201 0
s 11222
= 11223 193
add0 42
law 11225
refl 11221
law 11227
subst 11224 11220 42 11226 11228
addS 42 0
law 11230
subst 11203 11221 11218 11229 11231
refl 11200
law 11233
subst 11219 11200 11218 11232 11234
= 11197 193
spec 3497 1 3498
refl 11196
law 11238
subst 11236 25 42 11237 11239
subst 11199 11218 11200 11235 11240
subst 11199 11200 11195 11217 11241
subst 11198 11196 11195 11242 11239
+ 6657 5
= 11244 1
+ 51 135
= 11246 216
refl 8450
law 11248
subst 11247 25 42 11237 11249
= 10972 10953
spec 7892 17 7893
spec 11251 1 11252
subst 11245 8450 11195 11250 11253
= 11187 13
refl 169
law 11256
subst 11255 168 8441 8890 11257
subst 11194 8449 11195 11254 11258
subst 11194 11195 11196 11243 11259
subst 11188 25 5 11193 11260
mp 170 11186 11261
intro 11262
mp 10708 1216 11263
intro 11264
gen 11265
mp 107 1216 11266
intro 11267
dne 11268
intro 11269
gen 11270
gen 11271
mp 176 11185 11272
intro 11273
spec 130 1 1216
+ 113 5
= 11276 18
= 6580 113
= 3298 112
imp 11278 11279
= 3159 8
= 3158 5
imp 11281 11282
all 11283
spec 40 113 1216
spec 11284 17 11285
spec 11280 5 11286
+ 3298 17
= 11288 1
+ 1 11201
+ 133 5
= 1 11291
= 11291 1
+ 17 127
+ 11294 5
= 11295 1
+ 5 3496
spec 32 112 6121
+ 17 3298
= 11299 25
refl 6103
law 11301
subst 11300 113 3496 10956 11302
+ 11294 1
+ 17 128
= 11304 11305
spec 5752 112 5753
spec 11306 1 11307
subst 11296 6103 11297 11303 11308
subst 11296 11297 11290 11298 11309
= 11291 13
spec 6252 5 6253
refl 159
law 11313
subst 11311 135 11201 11312 11314
subst 11293 11212 11290 11310 11315
subst 11292 159 11290 11316 11314
+ 3496 5
+ 5 127
+ 11319 17
= 11320 1
+ 1 135
+ 5 133
= 11323 8
refl 11322
law 11325
subst 11324 135 11201 11312 11326
+ 11319 1
= 11328 6273
spec 22 112 5795
spec 11329 5 11330
subst 11321 11322 11290 11327 11331
= 11288 42
refl 11276
law 11334
subst 11333 113 3496 10956 11335
subst 11289 11318 11290 11332 11336
subst 11289 11290 159 11317 11337
subst 11289 159 18 1216 11338
mp 11277 11287 11339
mp 114 11275 11340
intro 11341
mp 132 1216 11342
intro 11343
gen 11344
mp 162 1216 11345
intro 11346
dne 11347
intro 11348
gen 11349
gen 11350
gen 11351
mp 167 11274 11352
intro 11353
* 346 112
+ 11355 1
= 11356 146
imp 11357 89
all 11358
imp 11359 89
* 307 127
+ 11361 1
= 11362 11355
imp 11363 89
all 11364
imp 11365 89
+ 6488 6359
+ 11355 11367
= 11368 146
spec 11364 11367 1216
+ 6513 64
+ 11361 11371
= 11372 7006
= 1 5632
refl 626
law 11375
subst 11374 626 127 1216 11376
subst 4552 127 626 11377 4554
* 5632 5
+ 6513 11379
+ 11361 11380
* 5632 1
= 11381 11382
= 1 3298
refl 113
law 11385
subst 11384 113 17 1216 11386
subst 5663 17 113 11387 5670
= 11381 1
+ 6488 6628
+ 5676 11390
+ 64 11391
* 626 113
* 5632 3298
= 1 11394
= 11394 1
+ 5 346
* 11397 3496
+ 17 307
* 11399 11319
= 11400 1
+ 64 6488
+ 5676 6628
+ 11402 11403
+ 6512 6513
* 127 307
+ 5695 11406
+ 11405 11407
= 11408 1
+ 6488 11403
+ 64 11410
+ 6513 11407
+ 6512 11412
= 11413 6531
+ 6513 5722
+ 5695 7877
= 11415 11416
spec 8934 5676 8935
spec 11417 6628 11418
refl 11411
law 11420
subst 11414 11410 11391 11419 11421
+ 11405 1
+ 6512 7877
= 11423 11424
spec 6648 6488 6649
spec 11425 11403 11426
subst 11409 11411 11392 11422 11427
* 5 3496
* 346 3496
+ 11429 11430
* 17 11319
* 307 11319
+ 11432 11433
= 11434 1
+ 11402 11430
+ 11405 11433
= 11437 11423
= 11433 1
+ 6011 11355
+ 6332 11361
= 11441 1
+ 5676 11355
+ 5695 11361
= 11444 5722
spec 6339 112 6340
refl 11443
law 11447
subst 11445 11355 6628 11446 11448
+ 1 11361
= 11441 11450
refl 11440
law 11452
subst 11451 6011 5676 6341 11453
subst 11442 11443 11403 11449 11454
* 307 8
+ 6332 6338
= 11456 11457
* 336 8
* 336 5
+ 11460 9078
= 11459 11461
all 11462
spec 74 346 1216
spec 11463 1 11464
spec 11458 112 11465
subst 11439 11440 11403 11455 11466
refl 11436
law 11468
subst 11438 11430 11403 11467 11469
+ 1 11433
= 11434 11471
= 11432 1
+ 59 6488
+ 69 6513
= 11475 8754
refl 11474
law 11477
subst 11476 59 64 7937 11478
spec 5863 1 5864
spec 72 112 11480
subst 11473 11474 11402 11479 11481
refl 11431
law 11483
subst 11472 11429 11402 11482 11484
subst 11435 11436 11404 11470 11485
* 11399 1
+ 70 6338
= 11487 11488
* 135 1
+ 410 59
= 11490 11491
all 11492
spec 80 5 1216
spec 11493 346 11494
spec 11489 3496 11495
subst 11401 11431 11404 11486 11496
subst 11401 11404 11392 11428 11497
* 11397 113
* 11399 3298
= 11500 11487
refl 11499
law 11502
subst 11501 113 3496 10956 11503
* 1 3298
= 11394 11505
spec 5957 5 5958
refl 11393
law 11508
subst 11506 626 11397 11507 11509
subst 11396 11499 11398 11504 11510
subst 11396 11398 11392 11498 11511
subst 11395 11393 11392 11512 11509
+ 5676 6488
+ 64 11514
+ 6628 11515
+ 5695 6513
+ 6512 11517
+ 11406 11518
= 11519 1
+ 6628 11514
+ 64 11521
+ 11406 11517
+ 6512 11523
= 11524 6531
= 11523 1
+ 6628 6488
+ 5676 11527
+ 11406 6513
+ 5695 11529
= 11530 5722
+ 11406 1
+ 1 11406
= 11532 11533
spec 15 6628 1216
spec 11534 6488 11535
refl 11528
law 11537
subst 11531 11527 11390 11536 11538
+ 11406 5722
+ 5695 11532
= 11540 11541
* 346 336
+ 11543 8
+ 11543 1
+ 5 11545
= 11544 11546
all 11547
spec 34 6628 1216
spec 11548 5676 11549
spec 11542 6488 11550
subst 11526 11528 11391 11539 11551
refl 11522
law 11553
subst 11525 11521 11391 11552 11554
+ 11406 6531
+ 6512 11532
= 11556 11557
spec 11548 64 11549
spec 11558 11514 11559
subst 11520 11522 11392 11555 11560
* 626 1
+ 6488 11562
+ 6628 11563
+ 11406 11380
= 11565 11532
= 11380 1
+ 64 5676
+ 6488 11568
+ 6512 5695
+ 6513 11570
= 11571 1
+ 6488 5676
+ 64 11573
+ 6513 5695
+ 6512 11575
= 11576 6531
spec 8755 5676 8756
refl 11574
law 11579
subst 11577 11573 11514 11578 11580
+ 6513 6531
= 11582 11424
spec 8934 64 8935
spec 11583 5676 11584
subst 11572 11574 11515 11581 11585
= 11380 7877
= 11379 1
* 11397 1
* 11399 5
= 11590 1
+ 59 6011
+ 69 6332
= 11593 1
+ 64 6011
+ 6512 6332
= 11596 6531
refl 11595
law 11598
subst 11597 6011 5676 6341 11599
= 11593 6345
refl 11592
law 11602
subst 11601 59 64 7937 11603
subst 11594 11595 11568 11600 11604
spec 11489 1 11495
subst 11591 11592 11568 11605 11606
= 11379 64
refl 11562
law 11609
subst 11608 626 11397 11507 11610
subst 11588 11589 11568 11607 11611
refl 11563
law 11613
subst 11587 11562 11568 11612 11614
subst 11567 11569 11515 11586 11615
refl 11564
law 11617
subst 11566 11563 11515 11616 11618
+ 1 11380
= 11381 11620
+ 11355 11563
refl 11622
law 11623
subst 11621 11355 6628 11446 11624
subst 11389 11564 11516 11619 11625
subst 11389 11516 11392 11561 11626
subst 11389 11392 11393 11513 11627
subst 11383 113 17 11388 11628
subst 11373 626 127 11378 11629
mp 11369 11370 11630
intro 11631
mp 11366 1216 11632
intro 11633
gen 11634
mp 116 1216 11635
intro 11636
dne 11637
mp 11360 1216 11638
intro 11639
gen 11640
mp 131 1216 11641
intro 11642
dne 11643
intro 11644
intro 11645
gen 11646
gen 11647
gen 11648
gen 11649
mp 158 11354 11650
intro 11651
+ 346 112
+ 11653 1
= 11654 133
imp 11655 89
all 11656
imp 11657 89
+ 307 127
+ 11659 1
= 11660 11653
imp 11661 89
all 11662
imp 11663 89
+ 11653 8
= 11665 133
spec 11662 8 1216
+ 11659 18
= 11668 3496
+ 5632 1
= 11668 11670
= 11668 1
+ 112 346
+ 5 11673
+ 1 11674
+ 626 113
+ 5632 3298
= 1 11677
= 11677 1
+ 11397 3496
+ 11399 11319
= 11681 1
+ 1 11673
+ 5 11683
spec 32 11673 6121
+ 346 3496
+ 5 11686
+ 307 11319
+ 17 11688
= 11689 25
= 11688 1
+ 1 11653
+ 5 11659
= 11693 8
spec 5957 112 5958
refl 11692
law 11696
subst 11694 11653 11673 11695 11697
+ 307 8
+ 5 3220
= 11699 11700
+ 336 8
+ 5 3235
= 11702 11703
all 11704
spec 34 346 1216
spec 11705 1 11706
spec 11701 112 11707
subst 11691 11692 11683 11698 11708
refl 11687
law 11710
subst 11690 11686 11683 11709 11711
+ 11399 1
+ 17 3220
= 11713 11714
spec 5752 346 5753
spec 11715 3496 11716
subst 11682 11687 11684 11712 11717
subst 11682 11684 11675 11685 11718
+ 11397 113
+ 11399 3298
= 11721 11713
refl 11720
law 11723
subst 11722 113 3496 10956 11724
+ 1 3298
= 11677 11726
refl 11676
law 11728
subst 11727 626 11397 11507 11729
subst 11679 11720 11680 11725 11730
subst 11679 11680 11675 11719 11731
subst 11678 11676 11675 11732 11729
+ 11673 13
+ 127 307
+ 11735 5804
= 11736 1
+ 1 11397
+ 112 11738
+ 5 11399
+ 127 11740
= 11741 1
+ 112 11397
+ 1 11743
+ 127 11399
+ 5 11745
= 11746 8
+ 127 25
= 11748 11305
spec 6264 5 6265
spec 11749 346 11750
refl 11744
law 11752
subst 11747 11743 11674 11751 11753
spec 6274 11397 6275
subst 11742 11744 11675 11754 11755
+ 346 13
+ 112 11757
+ 307 5804
+ 127 11759
= 11760 128
= 11759 1
+ 1 626
+ 5 5632
= 11764 8
refl 11763
law 11766
subst 11765 626 11397 11507 11767
spec 11701 5 11707
subst 11762 11763 11738 11768 11769
refl 11758
law 11771
subst 11761 11757 11738 11770 11772
+ 11735 1
+ 127 3220
= 11774 11775
+ 626 1
= 11777 6261
all 11778
spec 23 112 1216
spec 11779 346 11780
spec 11776 13 11781
subst 11737 11758 11739 11773 11782
subst 11737 11739 11675 11756 11783
+ 11673 8
+ 11735 18
= 11786 11774
refl 11785
law 11788
subst 11787 8 13 6063 11789
+ 1 18
= 11668 11791
refl 11665
law 11793
subst 11792 11653 11673 11695 11794
subst 11672 11785 11734 11790 11795
subst 11672 11734 11675 11784 11796
subst 11672 11675 11676 11733 11797
subst 11671 113 17 11388 11798
subst 11669 626 127 11378 11799
mp 11666 11667 11800
intro 11801
mp 11664 1216 11802
intro 11803
gen 11804
mp 116 1216 11805
intro 11806
dne 11807
mp 11658 1216 11808
intro 11809
gen 11810
mp 131 1216 11811
intro 11812
dne 11813
intro 11814
intro 11815
gen 11816
gen 11817
gen 11818
gen 11819
mp 145 11652 11820
intro 11821
= 6272 17
spec 10620 8 1216
+ 346 18
= 11825 1
= 11825 13
= 1 3158
subst 11828 3298 112 1216 3305
refl 112
law 11830
subst 7679 112 3298 11829 11831
+ 1 11319
+ 3158 5
= 1 11834
= 11834 1
+ 3493 5
= 11837 1
+ 5 4585
spec 32 127 6121
+ 17 626
= 11841 25
spec 6028 1 6029
refl 6273
law 11844
subst 11842 128 4585 11843 11845
+ 3493 1
+ 17 3208
= 11847 11848
spec 5752 127 5753
spec 11849 1 11850
subst 11838 6273 11839 11846 11851
subst 11838 11839 11833 11840 11852
= 11834 13
spec 6028 5 6029
refl 6580
law 11856
subst 11854 3298 11319 11855 11857
subst 11836 11328 11833 11853 11858
subst 11835 6580 11833 11859 11857
+ 127 13
+ 346 5804
= 11862 1
+ 5 3158
= 11864 8
refl 11726
law 11866
subst 11865 3298 11319 11855 11867
all 11701
spec 34 127 1216
spec 11869 1 11870
spec 6263 5 11871
subst 11863 11726 11833 11868 11872
= 11825 3208
refl 6272
law 11875
subst 11874 8 13 6063 11876
subst 11826 11861 11833 11873 11877
subst 11826 11833 6580 11860 11878
subst 11827 3298 112 11832 11879
subst 11826 113 17 11388 11880
mp 11823 11824 11881
intro 11882
mp 10622 1216 11883
intro 11884
gen 11885
mp 116 1216 11886
intro 11887
dne 11888
mp 5299 1216 11889
intro 11890
gen 11891
mp 116 1216 11892
intro 11893
dne 11894
intro 11895
intro 11896
gen 11897
gen 11898
gen 11899
mp 126 11822 11900
intro 11901
= 8462 1
spec 106 0 1216
= 8464 1
subst 11905 5 1 1216 8468
mp 11903 11904 11906
intro 11907
intro 11908
gen 11909
gen 11910
mp 111 11902 11911
intro 11912
= 8489 193
spec 100 51 1216
= 1 6
subst 11916 193 216 8508 11115
subst 8493 216 193 11917 8491
mp 11914 11915 11918
intro 11919
gen 11920
mp 103 11913 11921
intro 11922
spec 95 1 1216
spec 3 1 1216
mp 3 11924 11925
intro 11926
gen 11927
mp 98 11923 11928
intro 11929
= 8494 1
spec 90 0 1216
mp 11931 11932 8498
intro 11933
gen 11934
mp 93 11930 11935
intro 11936
* 69 193
* 5 193
* 17 11939
= 11938 11940
imp 84 11941
all 11942
* 59 0
* 1 0
* 5 11945
= 11944 11946
ind 84
* 69 0
= 11949 1
* 5 0
* 17 0
= 11952 70
= 1 11951
mul0 1
law 11955
refl 11945
law 11957
subst 11954 11945 0 11956 11958
refl 11951
law 11960
subst 11953 0 11945 11959 11961
= 1 11952
mul0 5
law 11964
subst 11963 11951 0 11965 11961
subst 10025 11951 11946 11962 11966
mul0 59
law 11968
subst 11950 0 11946 11967 11969
mp 11947 11948 11970
* 504 6
= 11972 1
+ 82 69
* 504 5
+ 11975 504
= 11976 1
+ 83 69
+ 9185 504
= 11979 1
+ 59 5
* 17 11981
+ 69 17
* 112 11983
= 11984 410
* 17 6
= 1 11986
mulS 5 1
law 11988
refl 11939
law 11990
subst 11987 11939 11981 11989 11991
refl 11982
law 11993
subst 11985 11981 11939 11992 11994
= 1 11984
+ 69 1
* 112 11997
+ 9185 410
= 11998 11999
spec 6716 59 6717
spec 12000 5 12001
subst 11996 11982 11978 12002 11994
subst 11980 11982 11940 11995 12003
= 11976 8242
refl 11974
law 12006
subst 12005 82 83 1216 12007
subst 11977 11978 11940 12004 12008
mulS 69 1
law 12010
subst 11973 11974 11940 12009 12011
intro 12012
gen 12013
mp 11943 11971 12014
gen 12015
gen 12016
mp 87 11937 12017
intro 12018
+ 112 17
* 12020 5
= 12021 1
* 1 18
* 5 12020
= 12024 1
+ 7845 64
+ 6488 6512
= 12027 1
+ 70 64
+ 148 6512
+ 148 1
= 12030 12031
spec 66 1 1216
spec 65 5 12033
refl 12029
law 12035
subst 12032 64 59 12034 12036
+ 1 6512
= 12027 12038
spec 65 17 12033
refl 12026
law 12041
subst 12039 7845 70 12040 12042
subst 12028 12029 77 12037 12043
* 5 113
+ 6488 59
= 12045 12046
spec 73 17 5900
spec 12047 5 12048
subst 12025 12026 77 12044 12049
* 12020 1
* 1 12020
= 12051 12052
spec 66 18 1216
spec 12053 1 12054
subst 12022 12023 77 12050 12055
gen 12056
gen 12057
gen 12058
mp 81 12019 12059
intro 12060
* 17 11139
* 17 193
+ 69 12063
= 12062 12064
imp 72 12065
all 12066
* 5 8494
+ 59 11951
= 12068 12069
ind 72
* 17 8462
= 12072 1
= 69 1
+ 59 0
+ 69 0
= 12076 11997
refl 12075
law 12078
subst 12077 0 11951 11966 12079
= 1 12076
add0 59
law 12082
subst 12081 12075 59 12083 12079
subst 12074 12075 12069 12080 12084
= 12072 70
refl 12068
law 12087
subst 12086 8494 1 8498 12088
subst 12073 59 12069 12085 12089
mp 12070 12071 12090
* 112 11153
= 12092 1
* 17 9
s 18
* 112 12095
= 12096 1
+ 68 17
* 112 18
+ 12099 112
= 12100 1
+ 71 17
+ 504 148
+ 12103 112
= 12104 1
+ 70 17
+ 69 12106
+ 148 112
+ 504 12108
+ 504 1
= 12109 12110
* 112 6
= 1 12112
mulS 17 1
law 12114
refl 12063
law 12116
subst 12113 12063 12106 12115 12117
refl 12107
law 12119
subst 12111 12106 12063 12118 12120
+ 12103 1
+ 504 12031
= 12122 12123
+ 6483 5
+ 12125 1
+ 6483 8
= 12126 12127
all 12128
spec 23 69 1216
spec 12129 70 12130
spec 12124 17 12131
subst 12105 12107 12064 12121 12132
= 12100 3496
refl 12098
law 12135
subst 12134 68 71 1216 12136
subst 12101 12102 12064 12133 12137
mulS 17 8
law 12139
subst 12097 12098 12064 12138 12140
= 12092 410
addS 5 1
law 12143
refl 12062
law 12145
subst 12142 11139 9 12144 12146
subst 12093 12094 12064 12141 12147
intro 12148
gen 12149
mp 12067 12091 12150
gen 12151
gen 12152
mp 75 12061 12153
intro 12154
= 11939 10051
imp 65 12156
all 12157
= 11945 48
ind 65
= 11951 1
* 0 5
= 1 12162
spec 49 1 1216
refl 48
law 12165
subst 12163 48 0 12164 12166
subst 12161 0 48 12167 11956
mp 12159 12160 12168
= 11986 1
= 11983 1
+ 64 5
* 6 17
= 1 12173
spec 62 1 1216
spec 61 5 12175
refl 10051
law 12177
subst 12174 10051 12172 12176 12178
= 11983 42
refl 11981
law 12181
subst 12180 59 64 1216 12182
subst 12171 12172 10051 12179 12183
subst 12170 11981 10051 12184 11989
intro 12185
gen 12186
mp 12158 12169 12187
gen 12188
mp 67 12155 12189
intro 12190
* 6 193
+ 11939 193
= 12192 12193
imp 61 12194
all 12195
+ 11945 0
= 10175 12197
ind 61
= 10179 1
+ 11951 0
= 1 12201
add0 11945
law 12203
refl 12197
law 12205
subst 12202 12197 11945 12204 12206
subst 10025 11945 12197 12207 11959
subst 12200 0 12197 12208 10183
mp 12198 12199 12209
* 168 6
= 12211 1
+ 8719 168
= 12213 1
+ 60 6
+ 69 5
+ 12216 168
= 12217 1
+ 60 5
s 12219
+ 12216 17
s 12221
= 12222 1
+ 11981 1
s 12224
+ 11983 5
s 12226
= 12227 1
+ 11981 193
+ 11983 6
= 12230 11141
refl 12229
law 12232
subst 12231 11981 11939 11992 12233
= 1 12230
addS 11981 1
law 12236
subst 12235 12229 12225 12237 12233
subst 12228 12229 12193 12234 12238
= 12222 193
+ 12216 1
+ 11997 5
= 12241 12242
+ 596 1
+ 12110 5
= 12244 12245
all 12246
spec 29 59 1216
spec 12247 1 12248
spec 12243 5 12249
refl 12220
law 12251
subst 12240 12219 12224 12250 12252
subst 12223 12225 12193 12239 12253
addS 60 5
law 12255
subst 12218 12220 12193 12254 12256
= 12213 11145
subst 12258 58 60 1216 10303
subst 12214 12215 12193 12257 12259
mulS 6 1
law 12261
subst 12212 10301 12193 12260 12262
intro 12263
gen 12264
mp 12196 12210 12265
gen 12266
mp 63 12191 12267
intro 12268
* 51 193
= 12270 193
imp 56 12271
all 12272
* 51 0
= 12274 0
ind 56
mul0 51
law 12277
mp 12275 12276 12278
* 51 6
= 12280 1
+ 55 51
+ 217 51
= 12283 1
+ 55 0
s 12285
+ 217 0
s 12287
= 12288 1
s 55
= 218 193
refl 12290
law 12292
subst 12291 55 1 1216 12293
= 12288 193
add0 55
law 12296
refl 12286
law 12298
subst 12295 12285 55 12297 12299
subst 12289 12290 193 12294 12300
addS 55 0
law 12302
subst 12284 12286 193 12301 12303
mulS 51 1
law 12305
subst 12281 12282 193 12304 12306
intro 12307
gen 12308
mp 12273 12279 12309
mp 57 12269 12310
intro 12311
= 5846 1
+ 11945 1
+ 11951 5
= 12315 1
= 12315 13
refl 12314
law 12318
subst 12317 11945 0 11956 12319
subst 12316 2 1 11925 12320
mulS 1 0
law 12322
subst 12313 12314 1 12321 12323
gen 12324
mp 54 12312 12325
intro 12326
* 0 193
= 12328 0
imp 49 12329
all 12330
* 0 0
= 12332 0
ind 49
mul0 0
law 12335
mp 12333 12334 12336
* 0 6
= 12338 1
+ 48 0
+ 12162 0
= 12341 1
add0 48
law 12343
subst 12342 48 0 1216 12344
mulS 0 1
law 12346
subst 12339 12340 0 12345 12347
intro 12348
gen 12349
mp 12331 12337 12350
mp 50 12327 12351
intro 12352
= 113 25
imp 12354 1080
= 128 8
imp 12356 1158
all 12357
spec 40 17 1216
spec 12358 5 12359
spec 12355 1 12360
= 135 1
= 11201 1
spec 14 5 8490
subst 12363 13 8 12364 1216
subst 12362 42 8 12365 11237
mp 36 12361 12366
intro 12367
gen 12368
gen 12369
gen 12370
mp 47 12353 12371
intro 12372
+ 17 193
= 12374 11139
imp 12375 37
imp 38 12376
all 12377
= 8462 8494
imp 12379 104
ind 38
subst 11905 8494 1 8498 1216
subst 1395 8462 1 12382 11158
intro 12383
mp 12380 12381 12384
= 11196 9
inj 25 8
law 12387
+ 112 6
= 12389 1
subst 12390 11139 9 12144 1216
= 1 12389
addS 17 1
law 12393
refl 12374
law 12395
subst 12392 12374 11196 12394 12396
subst 11199 12374 9 12391 12397
mp 12386 12388 12398
mp 36 1216 12399
intro 12400
intro 12401
gen 12402
mp 12378 12385 12403
gen 12404
gen 12405
mp 41 12373 12406
intro 12407
+ 112 18
= 12409 1
+ 12020 5
= 12411 1
+ 5804 1
+ 17 112
+ 12414 1
= 12415 6558
spec 5752 17 5753
spec 12416 1 12417
= 12411 13
spec 3497 5 3498
refl 19
law 12421
subst 12419 18 5804 12420 12422
subst 12412 12413 31 12418 12423
= 1 12411
+ 12020 1
= 12426 6557
spec 6582 5 6583
spec 12427 1 12428
subst 12425 19 20 12429 12422
subst 12410 19 31 12424 12430
gen 12431
gen 12432
gen 12433
mp 35 12408 12434
intro 12435
+ 17 13
+ 135 17
= 1 12438
spec 6582 1 6583
spec 5751 5 12440
refl 26
law 12442
subst 12439 26 12437 12441 12443
= 12409 113
refl 20
law 12446
subst 12445 8 13 6063 12447
subst 12410 12437 26 12444 12448
subst 12412 20 26 12449 12429
gen 12450
gen 12451
gen 12452
mp 30 12436 12453
intro 12454
+ 18 193
+ 17 11139
= 12456 12457
imp 21 12458
all 12459
+ 8 0
+ 5 8494
= 12461 12462
ind 21
+ 18 0
= 12465 1
= 18 25
= 1 8462
refl 8494
law 12469
subst 12468 8494 1 8498 12470
refl 8
law 12472
subst 12467 1 8494 12471 12473
add0 8
law 12475
subst 12466 8 12462 12474 12476
mp 12463 12464 12477
+ 12020 6
= 12479 1
s 19
s 12411
= 12482 1
s 20
s 12409
= 12485 1
+ 17 9
+ 112 12095
= 12488 113
= 1 11153
subst 12490 11139 9 12144 11169
refl 12487
law 12492
subst 12489 9 11139 12491 12493
= 1 12488
addS 17 8
law 12496
subst 12495 12487 12484 12497 12493
subst 12486 12487 12457 12494 12498
= 12482 193
refl 12481
law 12501
subst 12500 19 20 1216 12502
subst 12483 12484 12457 12499 12503
addS 18 1
law 12505
subst 12480 12481 12457 12504 12506
intro 12507
gen 12508
mp 12460 12478 12509
gen 12510
gen 12511
mp 24 12455 12512
intro 12513
= 11139 8432
imp 14 12515
all 12516
= 8494 2
ind 14
+ 0 5
= 1 12520
refl 2
law 12522
subst 12521 2 1 11925 12523
subst 11903 1 2 12524 8498
mp 12518 12519 12525
= 12095 1
s 13
= 1 8435
spec 11 1 1216
spec 10 5 12530
subst 12529 8432 12528 12531 8510
= 12095 193
refl 9
law 12534
subst 12533 8 13 1216 12535
subst 12527 12528 8432 12532 12536
subst 11154 9 8432 12537 12144
intro 12538
gen 12539
mp 12517 12526 12540
gen 12541
mp 16 12514 12542
intro 12543
+ 6 193
s 11139
= 12545 12546
imp 10 12547
all 12548
+ 193 0
= 12550 8495
ind 10
+ 6 0
= 12553 1
subst 11090 1 8494 12471 11115
add0 193
law 12556
subst 12554 193 8495 12555 12557
mp 12551 12552 12558
+ 168 6
= 12560 1
s 7
s 8438
= 12563 1
s 9
s 12095
= 12566 193
refl 12565
law 12568
subst 12567 9 11139 12491 12569
= 12563 193
refl 12562
law 12572
subst 12571 7 9 1216 12573
subst 12564 12565 12546 12570 12574
addS 6 1
law 12576
subst 12561 12562 12546 12575 12577
intro 12578
gen 12579
mp 12549 12559 12580
gen 12581
mp 12 12544 12582
intro 12583
+ 0 193
= 12585 193
imp 3 12586
all 12587
+ 0 0
= 12589 0
ind 3
add0 0
law 12592
mp 12590 12591 12593
+ 0 6
= 12595 1
s 2
s 12520
= 12598 193
refl 12597
law 12600
subst 12599 2 1 1216 12601
addS 0 1
law 12603
subst 12596 12597 193 12602 12604
intro 12605
gen 12606
mp 12588 12594 12607
mp 4 12584 12608"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n0) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8))) → False)) → False) → False)) → False)) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n0) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n0) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8))) → False)) → False) → False)) → False)) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n0) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (n4 = (Nat.succ 0))))) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (n4 = (Nat.succ 0))))) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = n2)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, ((n1 + n5) = n2)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n0)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8)))))) ∧ (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n0)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → False) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n0)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8)))))) ∧ (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n0)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → False) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, ((n3 + n5) = n4)))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → (n4 = (Nat.succ 0))))) → ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n2)) → (n4 = (Nat.succ 0))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (n1 = n2)))))))))) :=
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
