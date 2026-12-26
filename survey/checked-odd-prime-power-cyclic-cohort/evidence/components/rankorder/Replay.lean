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
v n5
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
v n6
= 30 31
imp 32 6
all 33
imp 34 6
s 12
+ 36 2
v n3
* 29 38
s 39
= 37 40
imp 41 6
all 42
imp 43 6
v n4
* 2 40
+ 46 12
= 45 47
imp 48 6
all 49
imp 50 6
imp 51 6
imp 44 52
imp 53 6
v n12
* 12 55
s 56
+ 57 2
s 29
* 59 38
s 60
= 58 61
imp 62 6
all 63
imp 64 6
* 2 61
+ 66 56
= 45 67
imp 68 6
all 69
imp 70 6
imp 71 6
imp 65 72
imp 73 6
imp 54 74
imp 35 75
all 76
all 77
s 38
+ 79 2
s 45
* 81 12
s 82
= 80 83
imp 84 6
all 85
imp 86 6
* 2 83
+ 88 38
= 19 89
imp 90 6
all 91
imp 92 6
imp 93 6
imp 87 94
imp 95 6
imp 96 6
imp 78 97
imp 98 6
imp 99 6
imp 28 100
imp 101 6
imp 102 6
all 103
imp 104 6
imp 105 6
all 106
imp 107 6
v n10
* 109 12
+ 19 110
* 109 2
+ 1 112
= 111 113
imp 114 6
all 115
imp 116 6
imp 117 6
all 118
imp 119 6
imp 120 6
imp 108 121
imp 122 6
imp 123 6
all 124
imp 125 6
* 31 2
= 127 12
imp 128 6
all 129
imp 130 6
imp 126 131
imp 131 126
imp 133 6
imp 132 134
imp 135 6
all 136
imp 137 6
imp 9 138
imp 139 6
+ 81 2
= 141 4
imp 142 6
all 143
imp 144 6
= 80 4
imp 146 6
all 147
imp 148 6
v n8
= 30 150
imp 151 6
all 152
imp 153 6
* 12 109
s 155
+ 156 2
= 157 61
imp 158 6
all 159
imp 160 6
+ 66 155
= 45 162
imp 163 6
all 164
imp 165 6
imp 166 6
imp 161 167
imp 168 6
imp 54 169
imp 154 170
all 171
all 172
s 31
* 174 12
s 175
= 141 176
imp 177 6
all 178
imp 179 6
* 2 176
+ 181 45
= 19 182
imp 183 6
all 184
imp 185 6
imp 186 6
imp 180 187
imp 188 6
imp 189 6
imp 173 190
imp 191 6
imp 192 6
imp 28 193
imp 194 6
imp 195 6
all 196
imp 197 6
imp 198 6
all 199
imp 200 6
v n7
= 30 202
imp 203 6
all 204
imp 205 6
imp 206 170
all 207
all 208
s 4
* 210 12
s 211
= 80 212
imp 213 6
all 214
imp 215 6
* 2 212
+ 217 38
= 19 218
imp 219 6
all 220
imp 221 6
imp 222 6
imp 216 223
imp 224 6
imp 225 6
imp 209 226
imp 227 6
imp 228 6
imp 28 229
imp 230 6
imp 231 6
all 232
imp 233 6
imp 234 6
all 235
imp 236 6
* 150 12
+ 38 238
* 150 2
+ 19 240
= 239 241
imp 242 6
all 243
imp 244 6
imp 245 6
all 246
imp 247 6
= 38 19
imp 248 249
imp 237 250
imp 201 251
imp 149 252
imp 145 253
imp 140 254
all 255
all 256
all 257
all 258
all 259
all 260
all 261"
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
= 7 17
imp 246 89
all 247
imp 248 89
imp 215 249
all 250
all 251
imp 201 89
imp 253 219
all 254
all 255
* 142 5
+ 127 257
* 142 1
+ 17 259
= 258 260
imp 261 89
all 262
imp 263 89
imp 264 89
all 265
imp 266 89
+ 17 257
+ 127 259
= 268 269
imp 270 89
all 271
imp 272 89
imp 273 89
all 274
imp 275 89
imp 267 276
all 277
all 278
all 279
s 51
+ 281 1
* 51 5
s 283
= 282 284
imp 285 89
all 286
imp 287 89
* 1 284
+ 289 51
= 17 290
imp 291 89
all 292
imp 293 89
imp 294 89
imp 288 295
imp 296 89
= 184 0
imp 298 89
all 299
imp 300 89
* 183 127
s 302
= 7 303
imp 304 89
all 305
imp 306 89
* 1 303
+ 308 5
= 142 309
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
v n5
* 5 317
s 318
+ 319 1
s 183
* 321 127
s 322
= 320 323
imp 324 89
all 325
imp 326 89
* 1 323
+ 328 318
= 142 329
imp 330 89
all 331
imp 332 89
imp 333 89
imp 327 334
imp 335 89
imp 316 336
imp 301 337
all 338
all 339
imp 297 89
imp 340 341
imp 342 89
imp 343 89
imp 297 344
imp 345 89
imp 346 89
all 347
imp 348 89
imp 349 89
all 350
imp 351 89
all 352
+ 51 1
= 354 6
imp 355 89
all 356
imp 357 89
all 358
= 354 17
imp 360 89
all 361
imp 362 89
= 354 5
imp 364 89
all 365
imp 366 89
= 354 69
imp 368 89
all 369
imp 370 89
imp 367 371
imp 363 372
all 373
all 374
* 127 1
= 376 17
imp 377 89
all 378
imp 379 89
= 376 69
imp 381 89
all 382
imp 383 89
imp 380 384
all 385
all 386
all 387
imp 188 123
all 389
all 390
= 25 69
imp 392 89
all 393
imp 394 89
imp 367 395
all 396
all 397
= 8 127
imp 399 89
all 400
imp 401 89
= 59 17
imp 403 89
all 404
imp 405 89
imp 402 406
imp 367 407
all 408
imp 136 89
imp 409 410
imp 411 89
imp 412 89
imp 367 413
imp 414 89
imp 415 89
all 416
imp 417 89
all 418
all 419
s 127
= 7 421
imp 422 89
all 423
imp 424 89
* 421 1
+ 426 5
= 427 17
imp 428 89
all 429
imp 430 89
imp 431 89
imp 425 432
imp 433 89
imp 434 89
all 435
imp 436 89
all 437
all 438
* 303 1
+ 440 5
= 441 142
imp 442 89
all 443
imp 444 89
imp 445 89
imp 307 446
imp 447 89
imp 448 316
all 449
all 450
all 451
all 452
imp 316 89
all 454
imp 455 89
all 456
all 457
all 458
imp 367 212
all 460
* 5 5
* 5 462
s 463
= 58 464
imp 465 89
all 466
imp 467 89
imp 367 468
all 469
* 127 17
* 471 59
* 163 70
= 472 473
all 474
all 475
all 476
all 477
= 354 142
imp 479 89
all 480
imp 481 89
= 8 142
imp 483 89
all 484
imp 485 89
= 59 317
imp 487 89
all 488
imp 489 89
imp 486 490
imp 367 491
all 492
= 25 127
imp 494 89
all 495
imp 496 89
* 183 317
s 498
* 499 5
* 421 317
s 501
* 502 1
s 503
= 500 504
imp 505 89
all 506
imp 507 89
imp 508 89
all 509
imp 510 89
imp 249 511
imp 497 512
imp 493 513
imp 482 514
all 515
all 516
all 517
all 518
s 70
* 5 520
+ 521 1
* 17 522
s 523
s 69
* 525 520
= 524 526
all 527
all 528
all 529
= 59 127
imp 531 89
all 532
imp 533 89
imp 219 534
imp 367 535
all 536
= 7 127
imp 538 89
all 539
imp 540 89
* 6 142
s 542
* 543 1
* 421 142
s 545
* 546 17
s 547
= 544 548
imp 549 89
all 550
imp 551 89
imp 541 552
all 553
imp 554 89
all 555
imp 556 89
imp 537 557
imp 363 558
all 559
all 560
s 426
+ 471 5
* 562 563
+ 17 564
* 1 563
+ 566 17
* 567 421
+ 568 5
= 565 569
all 570
all 571
all 572
all 573
= 184 546
imp 575 89
all 576
imp 577 89
* 1 546
+ 579 17
= 317 580
imp 581 89
all 582
imp 583 89
imp 584 89
imp 578 585
imp 586 89
* 546 1
= 588 5
imp 589 89
all 590
imp 591 89
+ 317 5
= 593 580
imp 594 89
all 595
imp 596 89
imp 597 89
imp 578 598
imp 599 89
imp 592 600
imp 587 601
all 602
all 603
all 604
all 605
all 606
= 354 127
imp 608 89
all 609
imp 610 89
= 59 142
imp 612 89
all 613
imp 614 89
imp 402 615
imp 367 616
all 617
= 5 580
imp 619 89
all 620
imp 621 89
imp 622 89
imp 578 623
imp 624 89
= 184 317
imp 626 89
all 627
imp 628 89
v n6
* 183 630
s 631
= 7 632
imp 633 89
all 634
imp 635 89
v n7
* 1 632
+ 638 5
= 637 639
imp 640 89
all 641
imp 642 89
imp 643 89
imp 636 644
imp 645 89
= 127 639
imp 647 89
all 648
imp 649 89
imp 650 89
imp 636 651
imp 652 89
imp 646 653
imp 629 654
all 655
all 656
imp 657 89
imp 625 658
imp 659 89
imp 660 89
all 661
imp 662 89
imp 402 663
imp 618 664
imp 611 665
all 666
all 667
all 668
all 669
imp 316 486
all 671
all 672
all 673
all 674
s 142
+ 676 1
s 317
= 677 678
imp 679 89
all 680
imp 681 89
* 676 5
+ 683 127
= 684 317
* 676 1
+ 686 17
= 687 317
imp 688 219
imp 685 689
imp 682 690
all 691
all 692
all 693
all 694
all 695
all 696
= 184 421
imp 698 89
all 699
imp 700 89
+ 426 17
= 702 142
imp 703 89
all 704
imp 705 89
imp 706 89
imp 701 707
imp 708 89
= 427 142
imp 710 89
all 711
imp 712 89
imp 713 89
imp 425 714
imp 715 89
imp 716 119
imp 709 717
all 718
all 719
all 720
all 721
imp 316 448
all 723
all 724
all 725
all 726
= 7 546
imp 728 89
all 729
imp 730 89
+ 579 5
= 317 732
imp 733 89
all 734
imp 735 89
imp 736 89
imp 731 737
imp 738 89
imp 739 119
imp 587 740
all 741
all 742
all 743
all 744
all 745
= 143 5
imp 747 89
all 748
imp 749 89
* 183 142
s 751
= 7 752
imp 753 89
all 754
imp 755 89
* 1 752
+ 757 5
= 127 758
imp 759 89
all 760
imp 761 89
imp 762 89
imp 756 763
imp 764 89
imp 646 765
imp 629 766
all 767
all 768
imp 769 89
all 770
imp 771 89
imp 750 772
imp 409 773
imp 367 774
all 775
all 776
all 777
all 778
+ 421 1
s 683
= 780 781
imp 782 89
all 783
imp 784 89
* 1 781
+ 786 127
= 17 787
imp 788 89
all 789
imp 790 89
imp 791 89
imp 785 792
imp 793 89
= 184 630
imp 795 89
all 796
imp 797 89
* 183 637
s 799
= 7 800
imp 801 89
all 802
imp 803 89
v n8
* 1 800
+ 806 5
= 805 807
imp 808 89
all 809
imp 810 89
imp 811 89
imp 804 812
imp 813 89
imp 814 316
imp 798 815
all 816
all 817
imp 818 89
imp 794 819
imp 820 89
imp 821 89
all 822
imp 823 89
imp 824 89
all 825
imp 826 89
all 827
all 828
all 829
all 830
* 183 805
s 832
= 7 833
imp 834 89
all 835
imp 836 89
v n9
* 1 833
+ 839 5
= 838 840
imp 841 89
all 842
imp 843 89
imp 844 89
imp 837 845
imp 846 89
imp 847 646
imp 629 848
all 849
all 850
= 184 127
imp 852 89
all 853
imp 854 89
= 317 758
imp 856 89
all 857
imp 858 89
imp 859 89
imp 756 860
imp 861 89
imp 862 646
imp 855 863
imp 851 864
all 865
all 866
all 867
all 868
all 869
all 870
all 871
* 5 637
s 873
+ 874 1
= 875 323
imp 876 89
all 877
imp 878 89
+ 328 873
= 142 880
imp 881 89
all 882
imp 883 89
imp 884 89
imp 879 885
imp 886 89
imp 316 887
imp 798 888
all 889
all 890
imp 794 89
imp 891 892
imp 893 89
imp 894 89
imp 297 895
imp 896 89
imp 897 89
all 898
imp 899 89
imp 900 89
all 901
imp 902 89
s 630
= 184 904
imp 905 89
all 906
imp 907 89
imp 908 888
all 909
all 910
* 127 317
s 912
+ 913 1
s 676
* 915 5
s 916
= 914 917
imp 918 89
all 919
imp 920 89
* 1 917
+ 922 912
= 17 923
imp 924 89
all 925
imp 926 89
imp 927 89
imp 921 928
imp 929 89
imp 930 89
imp 911 931
imp 932 89
imp 933 89
imp 297 934
imp 935 89
imp 936 89
all 937
imp 938 89
imp 939 89
all 940
imp 941 89
imp 903 942
all 943
all 944
all 945
imp 903 89
all 947
imp 948 89
all 949
all 950
* 5 630
s 952
+ 953 1
= 954 323
imp 955 89
all 956
imp 957 89
+ 328 952
= 142 959
imp 960 89
all 961
imp 962 89
imp 963 89
imp 958 964
imp 965 89
imp 316 966
imp 301 967
all 968
all 969
= 780 284
imp 971 89
all 972
imp 973 89
+ 289 127
= 17 975
imp 976 89
all 977
imp 978 89
imp 979 89
imp 974 980
imp 981 89
imp 982 89
imp 970 983
imp 984 89
imp 985 89
imp 297 986
imp 987 89
imp 988 89
all 989
imp 990 89
imp 991 89
all 992
imp 993 89
= 1 51
imp 994 995
all 996
all 997
= 780 917
imp 999 89
all 1000
imp 1001 89
+ 922 127
= 17 1003
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
imp 1002 1008
imp 1009 89
imp 1010 89
imp 911 1011
imp 1012 89
imp 1013 89
imp 297 1014
imp 1015 89
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
= 184 637
imp 1023 89
all 1024
imp 1025 89
* 5 805
s 1027
+ 1028 1
= 1029 323
imp 1030 89
all 1031
imp 1032 89
+ 328 1027
= 142 1034
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
imp 1033 1039
imp 1040 89
imp 316 1041
imp 1026 1042
all 1043
all 1044
* 678 5
s 1046
= 780 1047
imp 1048 89
all 1049
imp 1050 89
* 1 1047
+ 1052 127
= 17 1053
imp 1054 89
all 1055
imp 1056 89
imp 1057 89
imp 1051 1058
imp 1059 89
imp 1060 89
imp 1045 1061
imp 1062 89
imp 1063 89
imp 297 1064
imp 1065 89
imp 1066 89
all 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
* 1 127
= 5 1073
imp 1074 89
imp 1072 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
imp 1022 1080
all 1081
all 1082
all 1083
= 677 1047
imp 1085 89
all 1086
imp 1087 89
+ 1052 142
= 17 1089
imp 1090 89
all 1091
imp 1092 89
imp 1093 89
imp 1088 1094
imp 1095 89
imp 1096 89
imp 1045 1097
imp 1098 89
imp 1099 89
imp 297 1100
imp 1101 89
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
imp 1072 119
imp 1108 1109
all 1110
all 1111
all 1112
all 1113
* 5 838
s 1115
+ 1116 1
= 1117 323
imp 1118 89
all 1119
imp 1120 89
+ 328 1115
= 142 1122
imp 1123 89
all 1124
imp 1125 89
imp 1126 89
imp 1121 1127
imp 1128 89
imp 316 1129
imp 798 1130
all 1131
all 1132
imp 1133 892
imp 1134 89
imp 1135 89
imp 297 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
+ 805 630
= 184 1145
imp 1146 89
all 1147
imp 1148 89
imp 1149 1130
all 1150
all 1151
* 317 127
s 1153
+ 1154 1
+ 630 142
s 1156
* 1157 5
s 1158
= 1155 1159
imp 1160 89
all 1161
imp 1162 89
* 1 1159
+ 1164 1153
= 17 1165
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
imp 1163 1170
imp 1171 89
imp 1172 89
imp 1152 1173
imp 1174 89
imp 1175 89
imp 297 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
imp 1144 1184
all 1185
all 1186
imp 903 1187
all 1188
all 1189
all 1190
= 70 5
imp 1192 89
all 1193
imp 1194 89
imp 207 123
imp 1195 1196
all 1197
all 1198
imp 231 89
all 1200
imp 1201 89
imp 1202 206
all 1203
= 376 18
imp 1205 89
all 1206
imp 1207 89
= 376 5
imp 1209 89
all 1210
imp 1211 89
imp 1208 1212
imp 380 1213
all 1214
all 1215
all 1216
imp 1208 380
imp 1212 1218
all 1219
all 1220
all 1221
+ 17 163
+ 0 376
= 1223 1224
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
all 1229
imp 1230 89
imp 1231 1195
all 1232
all 1233
+ 17 142
* 317 5
+ 1235 1236
+ 17 127
* 317 1
+ 1238 1239
= 1237 1240
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
+ 142 1236
+ 127 1239
= 1248 1249
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
all 1254
imp 1255 89
imp 1247 1256
all 1257
all 1258
all 1259
all 1260
imp 1256 1247
all 1262
all 1263
all 1264
all 1265
imp 1195 1231
all 1267
all 1268
+ 127 17
+ 1270 259
= 258 1271
imp 1272 89
all 1273
imp 1274 89
imp 1275 89
all 1276
imp 1277 89
imp 1278 1212
imp 1212 1278
imp 1280 89
imp 1279 1281
imp 1282 89
all 1283
all 1284
all 1285
= 259 5
imp 1287 89
all 1288
imp 1289 89
imp 1256 1290
imp 1290 1256
imp 1292 89
imp 1291 1293
imp 1294 89
imp 120 1295
all 1296
all 1297
all 1298
all 1299
* 630 5
+ 912 1301
* 127 142
* 630 1
+ 1303 1304
= 1302 1305
imp 1306 89
all 1307
imp 1308 89
imp 1309 89
all 1310
imp 1311 89
= 1304 163
imp 1313 89
all 1314
imp 1315 89
imp 1316 1195
all 1317
+ 317 69
+ 142 70
= 1319 1320
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
imp 1318 1327
imp 1312 1328
all 1329
all 1330
all 1331
all 1332
all 1333
imp 406 406
imp 102 1335
all 1336
imp 1337 89
imp 92 1338
imp 1339 89
imp 1340 89
imp 102 1341
imp 1342 89
all 1343
+ 69 1
= 1345 127
imp 1346 89
imp 541 1347
imp 1348 89
imp 1349 89
all 1350
imp 1351 89
imp 1352 89
all 1353
imp 1354 89
imp 367 1355
all 1356
all 1357
= 17 0
= 1 127
imp 1359 1360
+ 376 5
= 1362 142
imp 1363 89
all 1364
imp 1365 89
imp 1366 89
imp 541 1367
imp 1368 89
imp 611 1369
imp 1370 89
imp 1361 1371
imp 1372 89
imp 1349 1373
all 1374
all 1375
all 1376
all 1377
= 5 0
= 1 17
imp 1379 1380
+ 70 5
= 1382 127
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
imp 249 1387
imp 1388 89
imp 363 1389
imp 1390 89
imp 1381 1391
imp 1392 89
imp 1393 89
all 1394
imp 1395 89
all 1396
all 1397
imp 534 406
imp 615 1399
all 1400
imp 1401 89
imp 406 1402
imp 1403 89
imp 1404 89
imp 534 1405
imp 1406 89
imp 615 406
imp 534 1408
all 1409
imp 1410 89
imp 534 1411
imp 1412 89
imp 1413 89
imp 406 1414
imp 1415 89
imp 1407 1416
all 1417
all 1418
all 1419
+ 127 1236
+ 17 1239
= 1421 1422
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
all 1427
imp 1428 89
= 1248 1422
imp 1430 89
all 1431
imp 1432 89
imp 1433 89
all 1434
imp 1435 89
imp 1429 1436
imp 1256 1437
all 1438
all 1439
all 1440
all 1441
= 259 127
imp 1443 89
all 1444
imp 1445 89
imp 267 1429
imp 1446 1447
all 1448
all 1449
all 1450
all 1451
imp 490 406
imp 615 1453
all 1454
imp 1455 89
imp 615 1456
imp 1457 89
imp 1458 89
imp 534 1459
imp 1460 89
imp 534 1453
all 1462
imp 1463 89
imp 615 1464
imp 1465 89
imp 1466 89
imp 406 1467
imp 1468 89
imp 1461 1469
imp 1256 1470
all 1471
all 1472
all 1473
all 1474
imp 1359 1379
= 7 142
imp 1477 89
all 1478
imp 1479 89
+ 471 1
= 1481 142
imp 1482 89
imp 1480 1483
imp 1484 89
imp 1485 89
all 1486
imp 1487 89
imp 611 1488
imp 1489 89
imp 1476 1490
imp 1491 89
imp 1349 1492
all 1493
all 1494
all 1495
all 1496
imp 1379 206
imp 363 1352
imp 1499 89
imp 1498 1500
imp 1501 89
imp 1502 89
all 1503
imp 1504 89
all 1505
all 1506
= 780 317
imp 1508 89
all 1509
imp 1510 89
* 142 127
+ 1512 17
= 1513 317
imp 1514 89
imp 1511 1515
imp 1516 89
= 7 317
imp 1518 89
all 1519
imp 1520 89
+ 257 1
= 1522 317
imp 1523 89
imp 1521 1524
imp 1525 89
= 127 5
= 17 1
imp 1528 89
imp 1527 1529
imp 1530 89
imp 1526 1531
imp 1517 1532
all 1533
all 1534
all 1535
all 1536
all 1537
all 1538
imp 1373 1349
imp 1492 1540
imp 611 1541
all 1542
all 1543
all 1544
all 1545
imp 1373 1346
imp 1492 1547
all 1548
all 1549
all 1550
all 1551
+ 142 376
= 1223 1553
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
all 1558
imp 1559 89
imp 1393 1560
all 1561
all 1562
all 1563
= 127 0
= 5 17
imp 1565 1566
= 184 142
imp 1568 89
all 1569
imp 1570 89
+ 259 17
= 1572 127
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
imp 1571 1577
imp 1578 89
imp 482 1579
imp 1580 89
imp 1567 1581
imp 1582 89
imp 490 1408
all 1584
imp 1585 89
imp 534 1586
imp 1587 89
imp 1588 89
imp 615 1589
imp 1590 89
imp 1469 1591
imp 1583 1592
all 1593
all 1594
all 1595
all 1596
imp 1407 89
all 1598
imp 1599 89
imp 497 1600
all 1601
all 1602
all 1603
all 1600
all 1605
imp 1195 1212
imp 380 1607
all 1608
all 1609
all 1610
* 471 1
= 1612 163
imp 1613 89
all 1614
imp 1615 89
imp 1195 1616
all 1617
all 1618
all 1619
imp 1359 89
imp 1616 1195
imp 1621 1622
all 1623
all 1624
all 1625
= 376 317
imp 1627 89
all 1628
imp 1629 89
= 376 142
imp 1631 89
all 1632
imp 1633 89
= 59 630
imp 1635 89
all 1636
imp 1637 89
imp 490 615
imp 1638 1639
all 1640
imp 1641 89
imp 1634 1642
imp 1643 89
imp 1644 89
imp 1630 1645
imp 1646 89
* 17 317
= 59 1648
imp 1649 89
all 1650
imp 1651 89
* 17 142
= 59 1653
imp 1654 89
all 1655
imp 1656 89
* 17 127
= 59 1658
imp 1659 89
all 1660
imp 1661 89
imp 1657 1662
imp 1652 1663
imp 1647 1664
all 1665
all 1666
all 1667
all 1668
all 1669
imp 119 1195
all 1671
all 1672
imp 406 995
imp 534 1674
all 1675
= 55 17
imp 1677 89
all 1678
imp 1679 89
= 59 51
imp 1681 89
all 1682
imp 1683 89
imp 406 1684
imp 534 1685
all 1686
imp 1687 89
imp 97 1688
imp 1689 89
imp 1690 89
imp 1680 1691
imp 1692 89
imp 1676 1693
all 1694
all 1695
imp 534 995
imp 406 1697
all 1698
= 59 471
imp 1700 89
all 1701
imp 1702 89
imp 1703 534
imp 534 1703
imp 1705 89
imp 1704 1706
imp 1707 89
imp 1699 1708
all 1709
all 1710
all 1711
imp 490 1674
all 1713
+ 1653 1236
+ 1658 1239
= 1715 1716
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
all 1721
imp 1722 89
imp 1723 1256
imp 1714 1724
all 1725
all 1726
all 1727
all 1728
imp 1676 1699
all 1730
all 1731
= 48 5
imp 1733 89
all 1734
imp 1735 89
imp 1736 206
all 1737
imp 406 119
imp 1195 1739
all 1740
all 1741
imp 1684 995
all 1743
+ 1303 69
+ 51 70
= 1745 1746
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
all 1751
imp 1752 89
imp 1753 1676
all 1754
all 1755
all 1756
= 184 805
imp 1758 89
all 1759
imp 1760 89
imp 1761 1130
all 1762
all 1763
* 904 5
s 1765
= 780 1766
imp 1767 89
all 1768
imp 1769 89
* 1 1766
+ 1771 127
= 17 1772
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
imp 1770 1777
imp 1778 89
imp 1779 89
imp 1764 1780
imp 1781 89
imp 1782 89
imp 297 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
all 1789
imp 1790 89
* 637 5
+ 17 1792
* 637 1
+ 51 1794
= 1793 1795
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
all 1800
imp 1801 89
imp 1802 89
imp 1791 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
imp 798 1042
all 1809
all 1810
imp 1811 892
imp 1812 89
imp 1813 89
imp 297 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
imp 1638 1674
all 1823
imp 1822 1824
imp 497 1825
imp 1808 1826
all 1827
all 1828
all 1829
all 1830
all 1831
= 354 317
imp 1833 89
all 1834
imp 1835 89
v n12
* 5 1837
s 1838
+ 1839 1
= 1840 323
imp 1841 89
all 1842
imp 1843 89
+ 328 1838
= 142 1845
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
imp 1844 1850
imp 1851 89
imp 316 1852
imp 798 1853
all 1854
all 1855
imp 1856 892
imp 1857 89
imp 1858 89
imp 297 1859
imp 1860 89
imp 1861 89
all 1862
imp 1863 89
imp 1864 89
all 1865
imp 1866 89
v n10
* 1868 5
+ 17 1869
* 1868 1
+ 51 1871
= 1870 1872
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
imp 1879 89
imp 1867 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
= 1304 5
imp 1886 89
all 1887
imp 1888 89
imp 1885 1889
imp 1889 1885
imp 1891 89
imp 1890 1892
imp 1893 89
all 1894
imp 1895 89
imp 1836 1896
imp 1897 89
= 677 317
imp 1899 89
all 1900
imp 1901 89
* 5 1868
s 1903
+ 1904 1
= 1905 323
imp 1906 89
all 1907
imp 1908 89
+ 328 1903
= 142 1910
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
imp 1909 1915
imp 1916 89
imp 316 1917
imp 1761 1918
all 1919
all 1920
= 677 1766
imp 1922 89
all 1923
imp 1924 89
+ 1771 142
= 17 1926
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
imp 1925 1931
imp 1932 89
imp 1933 89
imp 1921 1934
imp 1935 89
imp 1936 89
imp 297 1937
imp 1938 89
imp 1939 89
all 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1026 1918
all 1946
all 1947
imp 1948 1061
imp 1949 89
imp 1950 89
imp 297 1951
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
* 805 5
+ 127 1960
* 805 1
+ 17 1962
= 1961 1963
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
= 127 17
imp 1970 1971
imp 1959 1972
imp 1945 1973
imp 1511 1974
imp 1902 1975
imp 1898 1976
all 1977
all 1978
all 1979
all 1980
all 1981
all 1982
all 1983
hyp
intro 1985
imp 1971 89
= 677 127
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
= 780 142
imp 1993 89
all 1994
imp 1995 89
+ 17 1960
+ 127 1962
= 1997 1998
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
all 2003
imp 2004 89
= 128 142
imp 2006 89
all 2007
= 128 421
imp 2009 89
all 2010
imp 2011 89
= 143 676
imp 2013 89
all 2014
imp 2015 89
= 677 5
imp 2017 89
all 2018
imp 2019 89
imp 2020 750
imp 2016 2021
+ 317 1
= 2023 17
imp 2024 89
all 2025
imp 2026 89
= 2023 5
imp 2028 89
all 2029
imp 2030 89
imp 123 2031
imp 2027 2032
all 2033
spec 140 17 1985
spec 2034 183 2035
spec 2022 127 2036
spec 117 17 1985
mp 2012 2037 2038
mp 1996 2039 1985
imp 1867 89
all 2041
v n13
* 5 2043
s 2044
+ 2045 1
= 2046 323
imp 2047 89
all 2048
imp 2049 89
+ 328 2044
= 142 2051
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
imp 2050 2056
imp 2057 89
imp 316 2058
imp 798 2059
all 2060
all 2061
imp 2062 892
imp 2063 89
imp 2064 89
imp 297 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
all 2074
imp 2075 89
spec 950 630 1985
spec 2076 1 2077
= 70 127
= 184 17
imp 2080 89
all 2081
imp 2082 89
spec 196 5 1985
+ 637 1
= 2085 17
imp 2086 89
all 2087
imp 2088 89
= 780 805
imp 2090 89
all 2091
imp 2092 89
+ 805 1
= 2094 5
imp 2095 89
all 2096
imp 2097 89
= 780 5
imp 2099 89
all 2100
imp 2101 89
imp 2098 2102
imp 2093 2103
= 677 17
imp 2105 89
all 2106
imp 2107 89
imp 123 2020
imp 2108 2109
all 2110
spec 140 6 1985
spec 2111 630 2112
spec 2104 5 2113
+ 904 1
= 2115 637
imp 2116 89
all 2117
imp 2118 89
s 637
= 780 2120
imp 2121 89
all 2122
imp 2123 89
+ 2120 1
= 2125 5
imp 2126 89
all 2127
imp 2128 89
imp 2129 2102
imp 2124 2130
spec 2111 678 2112
spec 2131 630 2132
= 25 630
imp 2134 89
all 2135
imp 2136 89
= 780 6
imp 2138 89
all 2139
imp 2140 89
imp 136 2141
spec 190 5 1985
spec 2142 317 2143
+ 5 142
= 2145 317
spec 2135 142 1985
+ 17 317
= 2148 1
+ 142 5
+ 317 17
= 1 2151
+ 1 317
= 2023 2153
spec 15 142 1985
spec 2154 5 2155
refl 2150
law 2157
subst 2152 2150 2145 2156 2158
subst 2149 2150 317 1985 2159
mp 2146 2147 2160
intro 2161
mp 2137 2144 2162
mp 908 2133 2163
mp 2119 2164 1985
mp 1026 2114 2165
imp 1379 89
= 1794 17
imp 2168 89
all 2169
imp 2170 89
= 1962 5
imp 2172 89
all 2173
imp 2174 89
imp 207 2098
imp 2175 2176
spec 1198 630 1985
spec 2177 5 2178
imp 1026 2059
all 2180
all 2181
imp 2182 1061
imp 2183 89
imp 2184 89
imp 297 2185
imp 2186 89
imp 2187 89
all 2188
imp 2189 89
imp 2190 89
all 2191
imp 2192 89
v n11
* 2194 5
+ 17 2195
* 2194 1
+ 51 2197
= 2196 2198
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
imp 2193 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
imp 2211 2171
imp 2171 2211
imp 2213 89
imp 2212 2214
v n14
* 5 2216
s 2217
+ 2218 1
= 2219 323
imp 2220 89
all 2221
imp 2222 89
+ 328 2217
= 142 2224
imp 2225 89
all 2226
imp 2227 89
imp 2228 89
imp 2223 2229
imp 2230 89
imp 316 2231
imp 798 2232
all 2233
all 2234
imp 2235 892
imp 2236 89
imp 2237 89
imp 297 2238
imp 2239 89
imp 2240 89
all 2241
imp 2242 89
imp 2243 89
all 2244
imp 2245 89
* 1837 5
+ 17 2247
* 1837 1
+ 51 2249
= 2248 2250
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
imp 2246 2258
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
imp 2263 2175
imp 2175 2263
imp 2265 89
imp 2264 2266
imp 2267 89
= 354 637
imp 2269 89
all 2270
imp 2271 89
all 2268
imp 2273 89
imp 2272 2274
mp 2273 1985 1985
intro 2276
intro 2277
mp 2275 1985 2278
intro 2279
dne 2280
spec 2268 5 2281
mp 2212 1985 1985
intro 2283
intro 2284
mp 2215 2282 2285
intro 2286
dne 2287
spec 2209 1 1985
mp 1867 1985 1985
+ 161 1869
* 142 51
+ 2292 1871
= 2291 2293
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
= 59 1868
imp 2301 89
all 2302
imp 2303 89
imp 615 995
imp 2304 2305
all 2306
= 59 2194
imp 2308 89
all 2309
imp 2310 89
imp 2311 1674
all 2312
+ 1658 2195
* 17 51
+ 2315 2197
= 2314 2316
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
all 2321
imp 2322 89
+ 127 2195
= 2324 2198
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
imp 2323 2331
imp 2313 2332
= 59 1837
imp 2334 89
all 2335
imp 2336 89
imp 2337 1674
all 2338
+ 1653 2247
+ 1658 2249
= 2340 2341
imp 2342 89
all 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
+ 142 2247
+ 127 2249
= 2349 2350
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
all 2355
imp 2356 89
imp 2348 2357
imp 2339 2358
all 2359
= 59 2043
imp 2361 89
all 2362
imp 2363 89
imp 2364 1674
all 2365
* 2043 5
+ 1653 2367
* 2043 1
+ 1658 2369
= 2368 2370
imp 2371 89
all 2372
imp 2373 89
imp 2374 89
all 2375
imp 2376 89
+ 142 2367
+ 127 2369
= 2378 2379
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 2377 2386
imp 2366 2387
all 2388
all 2389
spec 1728 805 1985
spec 2390 1 2391
spec 2360 51 2392
spec 2333 17 2393
= 184 838
imp 2395 89
all 2396
imp 2397 89
imp 2398 1853
all 2399
all 2400
+ 678 1
* 2120 5
s 2403
= 2402 2404
imp 2405 89
all 2406
imp 2407 89
* 1 2404
+ 2409 317
= 17 2410
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
imp 2408 2415
imp 2416 89
imp 2417 89
imp 2401 2418
imp 2419 89
imp 2420 89
imp 297 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
= 2023 637
imp 2430 89
all 2431
imp 2432 89
= 184 1837
imp 2434 89
all 2435
imp 2436 89
imp 2437 2059
all 2438
all 2439
s 1868
* 2441 5
s 2442
= 780 2443
imp 2444 89
all 2445
imp 2446 89
* 1 2443
+ 2448 127
= 17 2449
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
imp 2447 2454
imp 2455 89
imp 2456 89
imp 2440 2457
imp 2458 89
imp 2459 89
imp 297 2460
imp 2461 89
imp 2462 89
all 2463
imp 2464 89
imp 2465 89
all 2466
imp 2467 89
imp 2468 2206
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
= 184 2043
imp 2474 89
all 2475
imp 2476 89
imp 2477 2232
all 2478
all 2479
s 2194
* 2481 5
s 2482
= 780 2483
imp 2484 89
all 2485
imp 2486 89
* 1 2483
+ 2488 127
= 17 2489
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
imp 2487 2494
imp 2495 89
imp 2496 89
imp 2480 2497
imp 2498 89
imp 2499 89
imp 297 2500
imp 2501 89
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
all 2506
imp 2507 89
imp 2508 2258
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
+ 630 1
= 2514 805
imp 2515 89
all 2516
imp 2517 89
= 184 1868
imp 2519 89
all 2520
imp 2521 89
imp 2522 2059
all 2523
all 2524
s 805
* 2526 5
s 2527
= 780 2528
imp 2529 89
all 2530
imp 2531 89
* 1 2528
+ 2533 127
= 17 2534
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
imp 2532 2539
imp 2540 89
imp 2541 89
imp 2525 2542
imp 2543 89
imp 2544 89
imp 297 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
imp 2553 2313
imp 2518 2554
imp 2513 2555
= 184 2216
imp 2557 89
all 2558
imp 2559 89
v n15
* 5 2561
s 2562
+ 2563 1
= 2564 323
imp 2565 89
all 2566
imp 2567 89
+ 328 2562
= 142 2569
imp 2570 89
all 2571
imp 2572 89
imp 2573 89
imp 2568 2574
imp 2575 89
imp 316 2576
imp 2560 2577
all 2578
all 2579
s 1837
* 2581 5
s 2582
= 780 2583
imp 2584 89
all 2585
imp 2586 89
* 1 2583
+ 2588 127
= 17 2589
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
imp 2587 2594
imp 2595 89
imp 2596 89
imp 2580 2597
imp 2598 89
imp 2599 89
imp 297 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
+ 17 2367
+ 51 2369
= 2609 2610
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
imp 2617 89
imp 2608 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
= 25 838
imp 2624 89
all 2625
imp 2626 89
imp 2246 2339
imp 2627 2628
imp 2623 2629
all 2630
v n16
* 5 2632
s 2633
+ 2634 1
= 2635 323
imp 2636 89
all 2637
imp 2638 89
+ 328 2633
= 142 2640
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
imp 2639 2645
imp 2646 89
imp 316 2647
imp 1761 2648
all 2649
all 2650
imp 2651 1780
imp 2652 89
imp 2653 89
imp 297 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
* 2216 5
+ 17 2663
* 2216 1
+ 51 2665
= 2664 2666
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
imp 2662 2674
imp 2675 89
imp 2676 89
all 2677
imp 2678 89
imp 798 2577
all 2680
all 2681
imp 2682 892
imp 2683 89
imp 2684 89
imp 297 2685
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
imp 2690 89
all 2691
imp 2692 89
imp 2693 2366
imp 497 2694
imp 2679 2695
all 2696
all 2697
* 2561 5
+ 17 2699
* 2561 1
+ 51 2701
= 2700 2702
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
imp 1791 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
= 59 2216
imp 2716 89
all 2717
imp 2718 89
imp 2719 1674
all 2720
imp 1822 2721
imp 497 2722
imp 2715 2723
all 2724
all 2725
all 2726
spec 1831 805 1985
spec 2727 637 2728
spec 2698 630 2729
spec 2631 142 2730
spec 2556 17 2731
= 1794 637
imp 2733 89
all 2734
imp 2735 89
imp 2473 2736
imp 2736 2473
imp 2738 89
imp 2737 2739
spec 2268 630 2281
mp 2738 1985 1985
intro 2742
intro 2743
mp 2740 2741 2744
intro 2745
dne 2746
spec 92 630 1985
mp 2736 2747 2748
mp 2473 2732 2749
= 2402 637
imp 2751 89
all 2752
imp 2753 89
= 2023 678
imp 2755 89
all 2756
imp 2757 89
= 2514 904
imp 2759 89
all 2760
imp 2761 89
= 2115 5
imp 2763 89
all 2764
imp 2765 89
= 2514 5
imp 2767 89
all 2768
imp 2769 89
imp 2766 2770
imp 2762 2771
= 2085 5
imp 2773 89
all 2774
imp 2775 89
imp 123 2776
imp 2089 2777
all 2778
spec 140 142 1985
spec 2779 676 2780
spec 2772 630 2781
spec 117 142 1985
mp 2758 2782 2783
mp 2754 2784 1985
mp 2433 2750 2785
mp 2429 2786 1985
mp 2307 2394 2787
+ 1153 2195
+ 17 2197
= 2789 2790
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
* 127 51
= 1 2798
spec 53 17 1985
refl 2315
law 2801
subst 2799 2315 17 2800 2802
+ 317 2197
= 2196 2804
imp 2805 89
all 2806
imp 2807 89
imp 2808 89
all 2809
imp 2810 89
= 1 163
refl 70
law 2813
subst 2812 70 127 1985 2814
+ 142 1869
+ 317 1871
= 2816 2817
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
+ 317 2195
= 2825 2790
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 2832 2811
+ 127 2247
+ 17 2249
= 2834 2835
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
= 2248 2350
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
imp 2842 2849
all 2850
spec 279 805 1985
spec 2851 17 2852
spec 2833 127 2853
mp 2824 2854 1985
subst 2811 127 70 2815 2855
subst 2797 17 2315 2803 2856
mp 2300 2788 2857
mp 1879 2290 2858
intro 2859
mp 1882 2289 2860
intro 2861
mp 2211 2288 2862
mp 2171 2179 2863
= 0 5
= 0 1
imp 2866 89
imp 367 2867
spec 204 0 1985
spec 2868 5 2869
imp 2865 89
= 2 17
imp 2872 89
all 2873
imp 2874 89
imp 2867 367
imp 112 2876
spec 225 0 1985
spec 2877 5 2878
spec 112 5 1985
mp 2875 2879 2880
= 142 317
= 2402 630
imp 2883 89
all 2884
imp 2885 89
= 317 1
imp 2887 89
imp 2766 2888
spec 204 142 1985
spec 2889 317 2890
mp 2886 2891 1985
= 2023 317
refl 5
law 2894
subst 1380 5 0 1985 2895
add0 142
law 2897
subst 2893 0 5 2896 2898
subst 2152 2150 142 2899 2158
subst 2887 2150 317 1985 2900
mp 2882 2892 2901
intro 2902
mp 2871 2881 2903
mp 363 2870 2904
mp 2865 2905 2896
intro 2906
mp 2167 2864 2907
mp 2089 2166 2908
mp 2083 2084 2909
intro 2910
imp 2522 1853
all 2912
all 2913
= 2115 2528
imp 2915 89
all 2916
imp 2917 89
+ 2533 630
= 17 2919
imp 2920 89
all 2921
imp 2922 89
imp 2923 89
imp 2918 2924
imp 2925 89
imp 2926 89
imp 2914 2927
imp 2928 89
imp 2929 89
imp 297 2930
imp 2931 89
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
= 1155 2528
imp 2939 89
all 2940
imp 2941 89
+ 2533 1153
= 17 2943
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
imp 2942 2948
imp 2949 89
imp 2950 89
imp 2914 2951
imp 2952 89
imp 2953 89
imp 297 2954
imp 2955 89
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
= 184 2194
imp 2963 89
all 2964
imp 2965 89
imp 2966 2059
all 2967
all 2968
* 630 142
s 2970
+ 2971 1
s 838
* 2973 5
s 2974
= 2972 2975
imp 2976 89
all 2977
imp 2978 89
* 1 2975
+ 2980 2970
= 17 2981
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
imp 2979 2986
imp 2987 89
imp 2988 89
imp 2969 2989
imp 2990 89
imp 2991 89
imp 297 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
= 780 2975
imp 3001 89
all 3002
imp 3003 89
+ 2980 127
= 17 3005
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
imp 3004 3010
imp 3011 89
imp 3012 89
imp 2969 3013
imp 3014 89
imp 3015 89
imp 297 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
= 163 1
imp 3024 3025
imp 3000 3026
imp 2437 2232
all 3028
all 3029
= 677 2443
imp 3031 89
all 3032
imp 3033 89
+ 2448 142
= 17 3035
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
imp 3034 3040
imp 3041 89
imp 3042 89
imp 3030 3043
imp 3044 89
imp 3045 89
imp 297 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 3030 2457
imp 3055 89
imp 3056 89
imp 297 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
imp 3065 119
imp 3054 3066
all 3067
imp 1026 2577
all 3069
all 3070
imp 3071 1097
imp 3072 89
imp 3073 89
imp 297 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
imp 3071 1061
imp 3083 89
imp 3084 89
imp 297 3085
imp 3086 89
imp 3087 89
all 3088
imp 3089 89
imp 3090 89
all 3091
imp 3092 89
imp 3093 119
imp 3082 3094
all 3095
all 3096
spec 1113 637 1985
spec 3097 317 3098
spec 3068 70 3099
spec 3027 127 3100
imp 629 2059
all 3102
all 3103
* 421 5
s 3105
= 2972 3106
imp 3107 89
all 3108
imp 3109 89
* 1 3106
+ 3111 2970
= 17 3112
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
imp 3110 3117
imp 3118 89
imp 3119 89
imp 3104 3120
imp 3121 89
imp 3122 89
imp 297 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
+ 1868 637
= 184 3132
imp 3133 89
all 3134
imp 3135 89
imp 3136 2059
all 3137
all 3138
* 630 127
s 3140
+ 3141 1
+ 805 317
s 3143
* 3144 5
s 3145
= 3142 3146
imp 3147 89
all 3148
imp 3149 89
* 1 3146
+ 3151 3140
= 17 3152
imp 3153 89
all 3154
imp 3155 89
imp 3156 89
imp 3150 3157
imp 3158 89
imp 3159 89
imp 3139 3160
imp 3161 89
imp 3162 89
imp 297 3163
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
imp 2193 3171
+ 2194 630
= 184 3173
imp 3174 89
all 3175
imp 3176 89
imp 3177 2232
all 3178
all 3179
* 637 127
s 3181
+ 3182 1
+ 838 142
s 3184
* 3185 5
s 3186
= 3183 3187
imp 3188 89
all 3189
imp 3190 89
* 1 3187
+ 3192 3181
= 17 3193
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
imp 3191 3198
imp 3199 89
imp 3200 89
imp 3180 3201
imp 3202 89
imp 3203 89
imp 297 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
imp 2246 3212
all 3213
+ 1837 630
= 184 3215
imp 3216 89
all 3217
imp 3218 89
imp 3219 2577
all 3220
all 3221
+ 1868 142
s 3223
* 3224 5
s 3225
= 1155 3226
imp 3227 89
all 3228
imp 3229 89
* 1 3226
+ 3231 1153
= 17 3232
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
imp 3230 3237
imp 3238 89
imp 3239 89
imp 3222 3240
imp 3241 89
imp 3242 89
imp 297 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
imp 2693 3251
all 3252
all 3253
imp 2553 3254
imp 798 2648
all 3256
all 3257
imp 3258 892
imp 3259 89
imp 3260 89
imp 297 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
imp 1149 2648
all 3270
all 3271
imp 3272 1173
imp 3273 89
imp 3274 89
imp 297 3275
imp 3276 89
imp 3277 89
all 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
imp 3269 3283
all 3284
all 3285
imp 2246 3286
all 3287
spec 1190 637 1985
spec 3288 142 3289
spec 3255 17 3290
mp 2429 3291 1985
spec 3214 5 3292
spec 3172 1 3293
mp 1867 3294 1985
subst 3131 2150 317 1985 3295
mp 2962 3101 3296
mp 2938 3297 1985
mp 2079 2911 3298
mp 89 1985 3299
intro 3300
gen 3301
mp 2042 2078 3302
intro 3303
dne 3304
mp 89 1985 3305
intro 3306
gen 3307
mp 2008 2040 3308
intro 3309
dne 3310
intro 3311
* 838 5
+ 142 3313
* 838 1
+ 17 3315
= 3314 3316
imp 3317 89
all 3318
imp 3319 89
imp 3320 89
all 3321
imp 3322 89
+ 17 3313
+ 142 3315
= 3324 3325
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
imp 3323 3332
+ 127 1869
+ 17 1871
= 3334 3335
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
+ 127 1871
= 1870 3343
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
imp 3342 3350
all 3351
spec 279 630 1985
spec 3352 5 3353
spec 3333 1 3354
mp 1970 3355 1985
mp 2005 3312 3356
intro 3357
= 17 127
imp 3359 89
imp 2008 89
= 127 1
imp 3362 89
imp 3363 2020
imp 750 3364
spec 225 17 1985
spec 3365 127 3366
= 2402 5
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
= 8 317
imp 3373 89
all 3374
imp 3375 89
imp 3372 3376
spec 255 127 1985
spec 3377 17 3378
mp 1992 3379 1985
mp 3361 3367 3380
refl 17
law 3382
subst 1360 17 127 1985 3383
mp 1971 1985 3384
intro 3385
mp 3360 3381 3386
mp 1996 3358 3387
intro 3388
dne 3389
mp 1971 1985 3390
intro 3391
imp 3371 2031
imp 2758 3393
= 2514 17
imp 3395 89
all 3396
imp 3397 89
imp 123 2770
imp 3398 3399
all 3400
spec 140 127 1985
spec 3401 421 3402
spec 3394 17 3403
spec 117 127 1985
mp 2016 3404 3405
mp 1991 3406 1985
= 184 678
imp 3408 89
all 3409
imp 3410 89
= 780 904
imp 3412 89
all 3413
imp 3414 89
imp 2766 2102
imp 3415 3416
spec 2111 676 2112
spec 3417 630 3418
= 25 317
imp 3420 89
all 3421
imp 3422 89
spec 2142 142 2143
+ 5 317
= 3425 142
spec 3421 317 1985
+ 17 630
= 3428 1
+ 630 17
= 1 3430
+ 1 630
= 2514 3432
spec 15 317 1985
spec 3433 5 3434
refl 593
law 3436
subst 3431 593 3425 3435 3437
subst 3429 593 142 1985 3438
mp 3426 3427 3439
intro 3440
mp 3423 3424 3441
mp 3411 3419 3442
mp 2754 3443 1985
mp 1026 2114 3444
* 317 17
+ 3446 1869
* 317 51
+ 3448 1871
= 3447 3449
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
imp 490 995
imp 2304 3457
all 3458
spec 2333 127 2393
= 2514 637
imp 3461 89
all 3462
imp 3463 89
= 2085 805
imp 3465 89
all 3466
imp 3467 89
imp 3024 2313
imp 3468 3469
imp 2513 3470
spec 2631 317 2730
spec 3471 127 3472
mp 2473 3473 2749
= 2085 2120
imp 3475 89
all 3476
imp 3477 89
imp 2129 2776
imp 3478 3479
= 2094 17
imp 3481 89
all 3482
imp 3483 89
imp 123 2098
imp 3484 3485
all 3486
spec 140 317 1985
spec 3487 678 3488
spec 3480 630 3489
spec 117 317 1985
mp 2762 3490 3491
mp 2119 3492 1985
mp 3464 3474 3493
mp 2938 3494 1985
mp 3459 3460 3495
+ 3140 2195
= 3497 2790
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
= 1 2292
spec 53 127 1985
refl 2798
law 3507
subst 3505 2798 127 3506 3508
+ 630 2197
= 2196 3510
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
= 1 257
refl 376
law 3519
subst 3518 376 17 1985 3520
+ 317 1869
+ 142 1871
= 3522 3523
imp 3524 89
all 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
+ 630 2195
= 3531 2790
imp 3532 89
all 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
imp 3538 3517
spec 2851 127 2852
spec 3539 17 3540
mp 3530 3541 1985
subst 3517 17 376 3521 3542
subst 3504 127 2798 3509 3543
mp 3456 3496 3544
mp 1879 2290 3545
intro 3546
mp 1882 2289 3547
intro 3548
mp 2211 2288 3549
mp 2171 2179 3550
= 317 142
= 2115 317
imp 3553 89
all 3554
imp 3555 89
= 630 1
imp 3557 89
imp 2129 3558
spec 204 317 1985
spec 3559 142 3560
mp 3556 3561 1985
= 2514 630
add0 317
law 3564
subst 3563 0 5 2896 3565
subst 3431 593 317 3566 3437
subst 3557 593 142 1985 3567
mp 3552 3562 3568
intro 3569
mp 2871 2881 3570
mp 363 2870 3571
mp 2865 3572 2896
intro 3573
mp 2167 3551 3574
mp 2089 3445 3575
mp 2083 2084 3576
intro 3577
= 3142 2404
imp 3579 89
all 3580
imp 3581 89
+ 2409 3140
= 17 3583
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
imp 3582 3588
imp 3589 89
imp 3590 89
imp 2401 3591
imp 3592 89
imp 3593 89
imp 297 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
* 637 142
s 3603
+ 3604 1
= 3605 2528
imp 3606 89
all 3607
imp 3608 89
+ 2533 3603
= 17 3610
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
imp 3609 3615
imp 3616 89
imp 3617 89
imp 2525 3618
imp 3619 89
imp 3620 89
imp 297 3621
imp 3622 89
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
= 257 1
imp 2553 3630
imp 3629 3631
imp 2966 2232
all 3633
all 3634
= 677 2975
imp 3636 89
all 3637
imp 3638 89
+ 2980 142
= 17 3640
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
imp 3639 3645
imp 3646 89
imp 3647 89
imp 3635 3648
imp 3649 89
imp 3650 89
imp 297 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
imp 3635 3013
imp 3660 89
imp 3661 89
imp 297 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
imp 3670 119
imp 3659 3671
all 3672
spec 3097 142 3098
spec 3673 376 3674
spec 3632 17 3675
= 3605 3106
imp 3677 89
all 3678
imp 3679 89
+ 3111 3603
= 17 3681
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
imp 3680 3686
imp 3687 89
imp 3688 89
imp 3104 3689
imp 3690 89
imp 3691 89
imp 297 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
all 3698
imp 3699 89
+ 2194 637
= 184 3701
imp 3702 89
all 3703
imp 3704 89
imp 3705 2059
all 3706
all 3707
+ 838 317
s 3709
* 3710 5
s 3711
= 3183 3712
imp 3713 89
all 3714
imp 3715 89
* 1 3712
+ 3717 3181
= 17 3718
imp 3719 89
all 3720
imp 3721 89
imp 3722 89
imp 3716 3723
imp 3724 89
imp 3725 89
imp 3708 3726
imp 3727 89
imp 3728 89
imp 297 3729
imp 3730 89
imp 3731 89
all 3732
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
imp 2193 3737
imp 3219 2232
all 3739
all 3740
* 805 127
s 3742
+ 3743 1
= 3744 3226
imp 3745 89
all 3746
imp 3747 89
+ 3231 3742
= 17 3749
imp 3750 89
all 3751
imp 3752 89
imp 3753 89
imp 3748 3754
imp 3755 89
imp 3756 89
imp 3741 3757
imp 3758 89
imp 3759 89
imp 297 3760
imp 3761 89
imp 3762 89
all 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
imp 2246 3768
all 3769
+ 2043 630
= 184 3771
imp 3772 89
all 3773
imp 3774 89
imp 3775 2577
all 3776
all 3777
+ 2194 142
s 3779
* 3780 5
s 3781
= 1155 3782
imp 3783 89
all 3784
imp 3785 89
* 1 3782
+ 3787 1153
= 17 3788
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
imp 3786 3793
imp 3794 89
imp 3795 89
imp 3778 3796
imp 3797 89
imp 3798 89
imp 297 3799
imp 3800 89
imp 3801 89
all 3802
imp 3803 89
imp 3804 89
all 3805
imp 3806 89
imp 2693 3807
all 3808
all 3809
imp 3024 3810
spec 3288 317 3289
spec 3811 127 3812
mp 2938 3813 1985
spec 3770 5 3814
spec 3738 1 3815
mp 1867 3816 1985
subst 3700 593 142 1985 3817
mp 3602 3676 3818
mp 2429 3819 1985
mp 377 3578 3820
mp 89 1985 3821
intro 3822
gen 3823
mp 2042 2078 3824
intro 3825
dne 3826
mp 89 1985 3827
intro 3828
gen 3829
mp 146 3407 3830
intro 3831
dne 3832
intro 3833
dne 3834
mp 1971 1985 3835
intro 3836
mp 1992 3392 3837
intro 3838
dne 3839
mp 1971 1985 3840
intro 3841
mp 1971 1985 1985
intro 3843
mp 1987 3842 3844
intro 3845
dne 3846
intro 3847
intro 3848
intro 3849
intro 3850
intro 3851
intro 3852
gen 3853
gen 3854
gen 3855
gen 3856
gen 3857
gen 3858
gen 3859
mp 1984 1986 3860
intro 3861
= 59 637
imp 3863 89
all 3864
imp 3865 89
imp 3866 1697
all 3867
imp 2398 1918
all 3869
all 3870
= 780 2404
imp 3872 89
all 3873
imp 3874 89
+ 2409 127
= 17 3876
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
imp 3875 3881
imp 3882 89
imp 3883 89
imp 3871 3884
imp 3885 89
imp 3886 89
imp 297 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
+ 51 1962
= 1997 3896
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
imp 3895 3904
imp 3905 89
imp 3906 89
all 3907
= 59 805
imp 3909 89
all 3910
imp 3911 89
imp 3912 2305
all 3913
* 5 2194
s 3915
+ 3916 1
= 3917 323
imp 3918 89
all 3919
imp 3920 89
+ 328 3915
= 142 3922
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
imp 3921 3927
imp 3928 89
imp 316 3929
imp 1026 3930
all 3931
all 3932
imp 3933 1061
imp 3934 89
imp 3935 89
imp 297 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
imp 3941 89
all 3942
imp 3943 89
imp 3944 89
all 3945
imp 2042 89
spec 950 317 1985
spec 3947 5 3948
= 59 838
imp 3950 89
all 3951
imp 3952 89
imp 3953 3457
all 3954
imp 3953 995
imp 490 3956
all 3957
imp 1638 995
imp 406 3959
all 3960
imp 1824 3961
spec 1731 127 1985
spec 3962 637 3963
+ 3446 3313
+ 51 3315
= 3965 3966
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
+ 3140 69
= 3974 1746
imp 3975 89
all 3976
imp 3977 89
imp 3978 89
all 3979
imp 3980 89
imp 3981 1824
spec 1756 1 1985
spec 1755 127 3983
spec 3982 637 3984
subst 3518 376 5 1985 3520
subst 1879 5 376 3986 1985
mp 3973 3985 3987
mp 3958 3964 3988
intro 3989
imp 2522 3930
all 3991
all 3992
= 677 2528
imp 3994 89
all 3995
imp 3996 89
+ 2533 142
= 17 3998
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
imp 3997 4003
imp 4004 89
imp 4005 89
imp 3993 4006
imp 4007 89
imp 4008 89
imp 297 4009
imp 4010 89
imp 4011 89
all 4012
imp 4013 89
imp 4014 89
all 4015
imp 4016 89
= 3142 2528
imp 4018 89
all 4019
imp 4020 89
+ 2533 3140
= 17 4022
imp 4023 89
all 4024
imp 4025 89
imp 4026 89
imp 4021 4027
imp 4028 89
imp 4029 89
imp 3993 4030
imp 4031 89
imp 4032 89
imp 297 4033
imp 4034 89
imp 4035 89
all 4036
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
imp 2966 1853
all 4042
all 4043
= 3605 2975
imp 4045 89
all 4046
imp 4047 89
+ 2980 3603
= 17 4049
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
imp 4048 4054
imp 4055 89
imp 4056 89
imp 4044 4057
imp 4058 89
imp 4059 89
imp 297 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
imp 4065 89
all 4066
imp 4067 89
imp 4044 3013
imp 4069 89
imp 4070 89
imp 297 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
imp 4079 3630
imp 4068 4080
imp 2440 3043
imp 4082 89
imp 4083 89
imp 297 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
imp 2468 119
imp 4092 4093
all 4094
imp 1026 2232
all 4096
all 4097
imp 4098 1097
imp 4099 89
imp 4100 89
imp 297 4101
imp 4102 89
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
all 4107
imp 4108 89
imp 4098 1061
imp 4110 89
imp 4111 89
imp 297 4112
imp 4113 89
imp 4114 89
all 4115
imp 4116 89
imp 4117 89
all 4118
imp 4119 89
imp 4120 119
imp 4109 4121
all 4122
all 4123
spec 1113 630 1985
spec 4124 317 4125
spec 4095 376 4126
spec 4081 5 4127
imp 629 1853
all 4129
all 4130
imp 4131 3689
imp 4132 89
imp 4133 89
imp 297 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
imp 1761 1853
all 4143
all 4144
imp 4145 1780
imp 4146 89
imp 4147 89
imp 297 4148
imp 4149 89
imp 4150 89
all 4151
imp 4152 89
imp 4153 89
all 4154
imp 4155 89
+ 1868 805
= 184 4157
imp 4158 89
all 4159
imp 4160 89
imp 4161 1853
all 4162
all 4163
s 1145
* 4165 5
s 4166
= 3183 4167
imp 4168 89
all 4169
imp 4170 89
* 1 4167
+ 4172 3181
= 17 4173
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
imp 4171 4178
imp 4179 89
imp 4180 89
imp 4164 4181
imp 4182 89
imp 4183 89
imp 297 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
imp 4156 4192
imp 3177 2059
all 4194
all 4195
= 3744 3187
imp 4197 89
all 4198
imp 4199 89
+ 3192 3742
= 17 4201
imp 4202 89
all 4203
imp 4204 89
imp 4205 89
imp 4200 4206
imp 4207 89
imp 4208 89
imp 4196 4209
imp 4210 89
imp 4211 89
imp 297 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
all 4218
imp 4219 89
imp 2073 4220
all 4221
imp 2398 3930
all 4223
all 4224
= 2115 2404
imp 4226 89
all 4227
imp 4228 89
+ 2409 630
= 17 4230
imp 4231 89
all 4232
imp 4233 89
imp 4234 89
imp 4229 4235
imp 4236 89
imp 4237 89
imp 4225 4238
imp 4239 89
imp 4240 89
imp 297 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
imp 2914 2542
imp 4250 89
imp 4251 89
imp 297 4252
imp 4253 89
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
imp 3741 3240
imp 4261 89
imp 4262 89
imp 297 4263
imp 4264 89
imp 4265 89
all 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
imp 2246 4271
all 4272
all 4273
imp 4260 4274
imp 1149 2577
all 4276
all 4277
imp 4278 1173
imp 4279 89
imp 4280 89
imp 297 4281
imp 4282 89
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
imp 2693 4289
all 4290
all 4291
imp 2073 4292
all 4293
spec 1190 630 1985
spec 4294 142 4295
spec 4275 127 4296
mp 4249 4297 1985
spec 4222 17 4298
spec 4193 1 4299
mp 3944 4300 1985
subst 4142 148 317 1985 4301
mp 4041 4128 4302
mp 4017 4303 1985
mp 1209 3990 4304
mp 3955 1985 4305
intro 4306
gen 4307
mp 3946 3949 4308
intro 4309
dne 4310
intro 4311
mp 3903 1985 1985
intro 4313
intro 4314
mp 3905 1985 4315
intro 4316
dne 4317
mp 3903 4312 4318
intro 4319
mp 3895 1985 1985
intro 4321
intro 4322
mp 3905 1985 4323
intro 4324
dne 4325
mp 3895 4320 4326
intro 4327
mp 3906 4328 1985
mp 3914 1985 4329
intro 4330
gen 4331
mp 3908 1985 4332
intro 4333
dne 4334
mp 3868 1985 4335
intro 4336
gen 4337
mp 496 1985 4338
intro 4339
dne 4340
intro 4341
intro 4342
intro 4343
gen 4344
gen 4345
gen 4346
gen 4347
gen 4348
mp 1832 3862 4349
intro 4350
spec 1743 1 1985
+ 51 69
+ 0 70
= 4353 4354
imp 4355 89
all 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
spec 1233 1 1985
spec 1232 51 4362
* 142 317
+ 4364 69
= 4365 4354
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
+ 4364 70
= 4353 4373
imp 4374 89
all 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
+ 51 163
* 317 630
+ 4382 376
= 4381 4383
imp 4384 89
all 4385
imp 4386 89
imp 4387 89
all 4388
imp 4389 89
+ 4382 163
+ 17 376
= 4391 4392
imp 4393 89
all 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
= 4381 4392
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
imp 4399 4406
imp 4390 4407
+ 51 257
= 4409 269
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
= 4409 260
imp 4417 89
all 4418
imp 4419 89
imp 4420 89
all 4421
imp 4422 89
imp 267 4423
imp 4416 4424
all 4425
spec 1441 1 1985
spec 1440 51 4427
spec 4426 1658 4428
spec 4408 0 4429
= 4365 1746
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
all 4435
imp 4436 89
= 1223 4383
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 4399 4444
spec 279 1 1985
spec 278 1658 4446
spec 4445 51 4447
+ 4364 163
+ 51 376
= 4449 4450
imp 4451 89
all 4452
imp 4453 89
imp 4454 89
all 4455
imp 4456 89
imp 2079 89
all 4458
imp 4459 89
+ 4382 257
= 4461 260
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
imp 4468 4399
imp 4460 4469
imp 1429 267
imp 1634 4471
all 4472
spec 1451 1 1985
spec 1450 5 4474
spec 4473 1658 4475
spec 4470 51 4476
mp 406 4477 1985
mp 4457 4478 1985
mp 4437 4448 4479
mp 4380 4430 4480
= 59 1303
imp 4482 89
all 4483
imp 4484 89
spec 1268 1 1985
spec 1267 1658 4486
= 70 142
imp 4488 89
all 4489
imp 4490 89
= 70 257
imp 4492 89
all 4493
imp 4494 89
imp 4491 4495
spec 387 1 1985
spec 386 17 4497
spec 4496 127 4498
mp 534 4499 1985
mp 4485 4487 4500
mp 4372 4481 4501
mp 4361 4363 4502
mp 1684 4352 4503
intro 4504
intro 4505
gen 4506
intro 4507
gen 4508
gen 4509
gen 4510
mp 1757 4351 4511
intro 4512
spec 1741 1 1985
spec 1740 51 4514
mp 1684 4515 1985
spec 97 1 1985
mp 97 4516 4517
intro 4518
gen 4519
mp 1744 4513 4520
intro 4521
imp 402 1528
imp 136 4523
spec 229 5 1985
spec 4524 1 4525
imp 207 136
imp 1212 4527
spec 1198 5 1985
spec 4528 1 4529
mp 1195 4530 1985
mp 207 4531 1985
mp 123 4526 4532
spec 1198 1 1985
spec 1197 5 4534
mp 406 4535 1985
mp 2167 4536 1985
mp 219 4533 4537
mp 119 1985 4538
intro 4539
= 1 5
subst 119 0 5 2896 1985
intro 4542
= 48 17
imp 4544 89
all 4545
imp 4546 89
spec 1737 5 1985
subst 534 1 0 1985 1985
mp 4547 4548 4549
mp 1379 4543 4550
refl 1
law 4552
subst 4541 1 5 4551 4553
mp 119 1985 4554
intro 4555
mp 207 4540 4556
intro 4557
dne 4558
mp 119 1985 4559
intro 4560
subst 4541 1 0 1985 4553
subst 1528 0 1 4562 1985
intro 4563
spec 1737 1 1985
subst 406 5 0 1985 1985
mp 1736 4565 4566
mp 206 4564 4567
mp 119 1985 4568
intro 4569
mp 2167 4561 4570
intro 4571
dne 4572
intro 4573
intro 4574
gen 4575
gen 4576
mp 1742 4522 4577
intro 4578
spec 49 1 1985
* 0 5
= 1 4581
refl 48
law 4583
subst 4582 48 5 1985 4584
subst 1528 48 0 4580 4585
mp 1379 1985 4586
intro 4587
gen 4588
mp 1735 1985 4589
intro 4590
dne 4591
intro 4592
gen 4593
mp 1738 4579 4594
intro 4595
imp 615 1697
spec 4597 1 1985
mp 534 4598 1985
mp 406 4599 1985
intro 4600
intro 4601
gen 4602
intro 4603
gen 4604
gen 4605
mp 1732 4596 4606
intro 4607
= 1239 69
imp 4609 89
all 4610
imp 4611 89
= 1239 5
imp 4613 89
all 4614
imp 4615 89
imp 4612 4616
all 4617
* 127 630
+ 4619 1792
+ 912 1794
= 4620 4621
imp 4622 89
all 4623
imp 4624 89
imp 4625 89
all 4626
imp 4627 89
= 1794 163
imp 4629 89
all 4630
imp 4631 89
imp 4632 1195
all 4633
+ 630 69
+ 317 70
= 4635 4636
imp 4637 89
all 4638
imp 4639 89
imp 4640 89
all 4641
imp 4642 89
imp 4634 4643
imp 4628 4644
all 4645
* 127 637
+ 4647 1960
+ 1303 1962
= 4648 4649
imp 4650 89
all 4651
imp 4652 89
imp 4653 89
all 4654
imp 4655 89
= 1962 163
imp 4657 89
all 4658
imp 4659 89
imp 4660 1195
all 4661
+ 637 69
= 4663 1320
imp 4664 89
all 4665
imp 4666 89
imp 4667 89
all 4668
imp 4669 89
imp 4662 4670
imp 4656 4671
all 4672
all 4673
+ 912 3313
+ 1303 3315
= 4675 4676
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
all 4681
imp 4682 89
= 3315 163
imp 4684 89
all 4685
imp 4686 89
imp 4687 1195
all 4688
imp 4689 1327
imp 4683 4690
all 4691
all 4692
all 4693
spec 1333 127 1985
spec 4694 17 4695
spec 4674 5 4696
spec 4646 1 4697
spec 1329 127 4698
mp 1723 4699 1985
* 5 17
= 1239 4701
imp 4702 89
all 4703
imp 4704 89
imp 4705 4616
imp 4616 4705
imp 4707 89
imp 4706 4708
imp 1638 1697
all 4710
imp 406 2305
all 4712
imp 1662 406
imp 406 1662
imp 4715 89
imp 4714 4716
imp 4717 89
imp 4713 4718
spec 1711 1 1985
spec 1710 5 4720
spec 4719 142 4721
mp 4711 4722 1985
mp 4706 1985 1985
intro 4724
intro 4725
mp 4709 4723 4726
intro 4727
dne 4728
* 1 17
= 70 4730
spec 66 5 1985
spec 4731 1 4732
subst 1889 59 64 4733 1985
mp 4705 4729 4734
intro 4735
gen 4736
mp 4618 4700 4737
intro 4738
intro 4739
gen 4740
gen 4741
gen 4742
gen 4743
mp 1729 4608 4744
intro 4745
= 59 163
imp 4747 89
all 4748
imp 4749 89
imp 534 1684
imp 406 4751
all 4752
imp 4753 89
imp 1680 4754
imp 4755 89
imp 4756 89
imp 97 4757
imp 4758 89
= 55 127
imp 4760 89
all 4761
imp 4762 89
imp 615 1684
imp 534 4764
all 4765
imp 4766 89
imp 4763 4767
imp 4768 89
imp 4769 89
imp 1680 4770
imp 4771 89
= 59 161
imp 4773 89
all 4774
imp 4775 89
= 59 1512
imp 4777 89
all 4778
imp 4779 89
= 59 2292
imp 4781 89
all 4782
imp 4783 89
imp 4780 4784
imp 4776 4785
imp 4772 4786
= 55 142
imp 4788 89
all 4789
imp 4790 89
imp 490 1684
imp 615 4792
all 4793
imp 4794 89
imp 4791 4795
imp 4796 89
imp 4797 89
imp 4763 4798
imp 4799 89
= 59 2315
imp 4801 89
all 4802
imp 4803 89
imp 1657 4804
imp 1662 4805
imp 4800 4806
all 4807
imp 1638 615
imp 490 4809
all 4810
imp 4811 89
imp 1630 4812
imp 4813 89
imp 4814 89
imp 1634 4815
imp 4816 89
imp 1652 1662
imp 1657 4818
imp 4817 4819
all 4820
all 4821
spec 1669 1 1985
spec 1668 5 4823
spec 4822 51 4824
spec 4808 17 4825
spec 4787 1 4826
spec 1695 1 1985
spec 1694 5 4828
mp 1699 4829 1985
mp 4759 4827 4830
= 4730 70
spec 4748 17 1985
= 376 1073
spec 66 17 1985
spec 4834 1 4835
subst 2812 70 4730 4836 2814
mp 4832 4833 4837
intro 4838
mp 4750 4831 4839
mp 1703 4840 1985
subst 1195 2315 17 2800 4841
intro 4842
mp 1704 1985 4843
spec 4496 5 4498
mp 534 4845 1985
intro 4846
mp 1705 4844 4847
intro 4848
intro 4849
gen 4850
gen 4851
gen 4852
mp 1712 4746 4853
intro 4854
spec 97 5 1985
mp 1680 1985 4856
mp 97 1985 4517
spec 1672 1 1985
spec 1671 51 4859
mp 995 4860 4600
intro 4861
intro 4862
gen 4863
mp 1687 4858 4864
intro 4865
mp 1690 4857 4866
intro 4867
intro 4868
gen 4869
gen 4870
mp 1696 4855 4871
intro 4872
spec 92 5 1985
subst 1212 5 1 1985 4874
intro 4875
gen 4876
gen 4877
mp 1673 4873 4878
intro 4879
= 59 4619
imp 4881 89
all 4882
imp 4883 89
= 59 912
imp 4885 89
all 4886
imp 4887 89
* 142 637
= 59 4889
imp 4890 89
all 4891
imp 4892 89
* 142 630
= 59 4894
imp 4895 89
all 4896
imp 4897 89
imp 4898 406
imp 4893 4899
all 4900
imp 4901 89
imp 4888 4902
imp 4903 89
imp 4904 89
imp 4884 4905
imp 4906 89
imp 4907 89
all 4908
* 317 805
= 59 4910
imp 4911 89
all 4912
imp 4913 89
imp 4914 1399
all 4915
imp 4916 89
imp 406 4917
imp 4918 89
imp 4919 89
imp 4893 4920
imp 4921 89
imp 4922 89
all 4923
imp 4924 89
* 5 127
* 5 142
spec 1605 4927 1985
spec 4925 4926 4928
= 70 1303
imp 4930 89
all 4931
imp 4932 89
= 376 912
imp 4934 89
all 4935
imp 4936 89
= 376 4619
imp 4938 89
all 4939
imp 4940 89
mp 4904 1985 1985
intro 4942
intro 4943
mp 4906 1985 4944
intro 4945
dne 4946
mp 4901 1985 1985
intro 4948
intro 4949
mp 4903 4947 4950
intro 4951
dne 4952
spec 4900 17 4953
= 1648 1648
spec 4939 317 1985
refl 1648
law 4957
mp 4955 4956 4958
intro 4959
mp 4941 4954 4960
= 1653 1653
spec 4935 142 1985
refl 1653
law 4964
mp 4962 4963 4965
intro 4966
mp 4937 4961 4967
= 376 4364
imp 4969 89
all 4970
imp 4971 89
= 70 4364
imp 4973 89
all 4974
imp 4975 89
imp 1212 1290
imp 1446 4977
= 1239 17
imp 4979 89
all 4980
imp 4981 89
imp 1195 4616
imp 4982 4983
all 4984
spec 1610 17 1985
spec 4985 5 4986
spec 4978 1303 4987
= 376 4894
imp 4989 89
all 4990
imp 4991 89
= 376 4889
imp 4993 89
all 4994
imp 4995 89
* 317 637
= 59 4997
imp 4998 89
all 4999
imp 5000 89
imp 5001 534
imp 4914 5002
= 70 4894
imp 5004 89
all 5005
imp 5006 89
all 5003
imp 5008 89
imp 5007 5009
= 70 4889
imp 5011 89
all 5012
imp 5013 89
imp 5010 89
imp 5015 89
imp 5014 5016
mp 5015 1985 1985
intro 5018
intro 5019
mp 5017 1985 5020
intro 5021
dne 5022
mp 5008 1985 1985
intro 5024
intro 5025
mp 5010 5023 5026
intro 5027
dne 5028
spec 5003 17 5029
mp 4996 5030 1985
mp 4992 5031 1985
mp 380 4988 5032
= 59 4382
imp 5034 89
all 5035
imp 5036 89
* 3446 1
= 5038 1236
imp 5039 89
all 5040
imp 5041 89
imp 1195 5042
* 630 17
* 5044 1
= 5045 1301
imp 5046 89
all 5047
imp 5048 89
imp 1195 5049
all 5050
spec 1619 127 1985
spec 5051 1 5052
spec 5043 142 5053
imp 3866 1638
imp 3912 5055
= 1239 630
imp 5057 89
all 5058
imp 5059 89
all 5056
imp 5061 89
imp 5060 5062
= 1239 637
imp 5064 89
all 5065
imp 5066 89
imp 5063 89
imp 5068 89
imp 5067 5069
mp 5068 1985 1985
intro 5071
intro 5072
mp 5070 1985 5073
intro 5074
dne 5075
mp 5061 1985 1985
intro 5077
intro 5078
mp 5063 5076 5079
intro 5080
dne 5081
spec 5056 1 5082
* 257 1
= 5084 4889
imp 5085 89
all 5086
imp 5087 89
imp 1565 89
= 142 0
imp 5090 89
imp 5042 1195
imp 5091 5092
= 317 0
imp 5094 89
imp 5049 1195
imp 5095 5096
all 5097
spec 1625 127 1985
spec 5098 1 5099
spec 5093 630 5100
mp 5089 5101 1985
mp 5014 1985 1985
intro 5103
intro 5104
mp 5017 1985 5105
intro 5106
dne 5107
subst 4914 5 376 3986 5108
mp 5088 5102 5109
mp 3866 5083 5110
= 5084 4894
imp 5112 89
all 5113
imp 5114 89
spec 5093 317 5100
mp 5089 5116 1985
mp 5007 1985 1985
intro 5118
intro 5119
mp 5010 5023 5120
intro 5121
dne 5122
subst 5001 5 376 3986 5123
mp 5115 5117 5124
mp 1638 5111 5125
mp 490 5054 5126
subst 5037 376 5 1985 5127
mp 4976 5033 5128
mp 4972 1985 5129
intro 5130
gen 5131
mp 1211 4968 5132
intro 5133
dne 5134
mp 4933 1985 5135
intro 5136
gen 5137
mp 4909 4929 5138
intro 5139
dne 5140
mp 1662 1985 5141
intro 5142
= 1 1658
= 1073 0
spec 49 17 1985
subst 5145 0 5 2896 5146
refl 4701
law 5148
subst 5144 4701 0 5147 5149
spec 102 1 1985
subst 1195 0 4701 5150 5151
mp 1662 1985 5152
intro 5153
mp 2167 5143 5154
intro 5155
dne 5156
intro 5157
intro 5158
intro 5159
gen 5160
gen 5161
gen 5162
gen 5163
gen 5164
mp 1670 4880 5165
intro 5166
spec 378 1 1985
= 142 208
imp 5169 89
all 5170
spec 213 127 1985
mp 5089 5172 1985
= 163 17
* 163 208
= 5175 235
* 161 208
* 127 208
= 5177 5178
= 161 127
imp 5179 5180
* 1153 208
= 5182 236
= 1153 5
imp 5183 5184
all 5185
spec 244 163 1985
spec 5186 17 5187
spec 5181 1 5188
* 161 1
= 5190 376
* 161 317
= 5192 1
* 1512 5
* 317 142
* 5195 17
= 5196 1
* 1 317
= 1239 5198
spec 66 142 1985
spec 5199 17 5200
subst 5197 161 1653 5201 1985
* 5 1303
= 1 5196
* 1303 5
* 4364 17
= 5206 1
* 127 4927
* 142 1648
= 5209 1
* 4926 142
* 1653 1
* 17 259
= 5212 5213
* 163 1
* 127 59
= 5215 5216
all 5217
spec 86 5 1985
spec 5218 127 5219
spec 5214 142 5220
* 163 142
= 5192 5198
* 1 142
= 259 5224
spec 66 127 1985
spec 5225 5 5226
refl 5222
law 5228
subst 5223 163 4926 5227 5229
= 1 5192
* 142 70
= 5190 5232
* 1236 1
* 317 59
= 5234 5235
all 5236
spec 86 127 1985
spec 5237 5 5238
spec 5233 142 5239
subst 5231 5222 5208 5240 5229
subst 5210 5222 5211 5230 5241
subst 5210 5211 5203 5221 5242
* 127 257
* 142 3446
= 5245 259
spec 5199 5 5200
refl 5244
law 5248
subst 5246 257 4927 5247 5249
* 4364 1
* 142 1239
= 5251 5252
spec 5237 142 5238
spec 5253 5 5254
subst 5207 5244 5208 5250 5255
subst 5207 5208 5203 5243 5256
= 5196 4730
spec 5199 127 5200
refl 5194
law 5260
subst 5258 1512 1303 5259 5261
subst 5197 5205 5203 5257 5262
subst 5204 5194 5203 5263 5261
subst 5193 5211 5203 5221 5230
subst 5193 5203 5194 5264 5265
subst 5193 5194 1653 5202 5266
subst 5191 142 208 1985 5267
mp 5176 5189 5268
mp 5174 1985 5269
intro 5270
gen 5271
mp 5171 5173 5272
intro 5273
dne 5274
mp 1192 5168 5275
intro 5276
mp 380 1985 5277
intro 5278
gen 5279
mp 1615 1985 5280
intro 5281
dne 5282
intro 5283
intro 5284
gen 5285
gen 5286
gen 5287
mp 1626 5167 5288
intro 5289
* 1512 1
= 5291 161
imp 5292 89
all 5293
imp 5294 89
spec 5293 1 1985
= 5194 1
* 127 70
* 142 163
= 5299 259
refl 5298
law 5301
subst 5300 70 5 1985 5302
* 1 1658
= 1 5299
= 5299 1
* 127 4730
* 142 4926
= 5308 1
* 1 471
* 5 1512
= 5311 59
spec 5225 17 5226
refl 5310
law 5314
subst 5312 471 1658 5313 5315
* 1073 17
* 4927 1
* 5 259
= 5318 5319
spec 86 1 1985
spec 85 127 5321
spec 5320 17 5322
* 376 17
* 257 127
= 5325 1073
spec 5225 1 5226
refl 5324
law 5328
subst 5326 376 1073 5327 5329
= 1 5325
* 142 59
= 5084 5332
spec 5237 1 5238
spec 5333 17 5334
subst 5331 5324 5307 5335 5329
subst 5309 5324 5317 5330 5336
subst 5309 5317 5310 5323 5337
subst 5309 5310 5304 5316 5338
subst 5300 70 4730 4836 5302
subst 5306 5307 5304 5339 5340
subst 5305 5298 5304 5341 5302
* 1658 1
= 5205 1
* 17 1073
= 5208 1
* 4730 127
* 4926 1
* 5 376
= 5348 5349
spec 85 17 5321
spec 5350 127 5351
* 70 127
= 5222 5224
refl 5353
law 5355
subst 5354 70 4730 4836 5356
= 1 5222
all 5333
spec 86 17 1985
spec 5359 1 5360
spec 5217 127 5361
subst 5358 5353 5345 5362 5356
subst 5346 5353 5347 5357 5363
subst 5346 5347 5304 5352 5364
* 17 376
= 5244 376
refl 5366
law 5368
subst 5367 376 1073 5327 5369
* 1303 1
* 127 259
= 5371 5372
spec 5359 127 5360
spec 5373 1 5374
subst 5344 5366 5345 5370 5375
subst 5344 5345 5304 5365 5376
= 5194 64
refl 1612
law 5379
subst 5378 471 1658 5313 5380
subst 5297 5343 5304 5377 5381
subst 5297 5304 5298 5342 5382
subst 5297 5298 163 5303 5383
mp 1613 5296 5384
intro 5385
mp 5295 1985 5386
intro 5387
gen 5388
mp 1194 1985 5389
intro 5390
dne 5391
intro 5392
gen 5393
gen 5394
gen 5395
mp 1620 5290 5396
intro 5397
= 259 17
imp 5399 89
all 5400
imp 5401 89
= 1239 127
imp 5403 89
all 5404
imp 5405 89
= 5332 17
spec 5404 59 1985
* 317 69
= 5409 1
* 3446 5
= 5411 1
= 5411 64
refl 5084
law 5414
subst 5413 257 127 1985 5415
subst 5412 376 17 1985 5416
= 1 5411
* 317 70
= 5038 5419
* 1301 1
* 630 59
= 5421 5422
all 5423
spec 86 142 1985
spec 5424 5 5425
spec 5420 1 5426
subst 5418 5084 5332 5427 5415
subst 5410 5084 17 5417 5428
mp 5407 5408 5429
intro 5430
mp 5406 1985 5431
intro 5432
gen 5433
mp 379 1985 5434
intro 5435
dne 5436
mp 5402 1985 5437
intro 5438
gen 5439
mp 379 1985 5440
intro 5441
dne 5442
intro 5443
intro 5444
gen 5445
gen 5446
gen 5447
mp 1611 5398 5448
intro 5449
= 25 17
imp 5451 89
all 5452
imp 5453 89
= 128 127
imp 5455 89
all 5456
imp 5457 89
imp 490 1399
all 5459
imp 5460 89
imp 406 5461
imp 5462 89
imp 5463 89
imp 615 5464
imp 5465 89
imp 5466 89
all 5467
imp 5468 89
imp 5458 5469
= 25 142
imp 5471 89
all 5472
imp 5473 89
imp 5474 1600
all 5475
spec 1603 5 1985
spec 5476 5 5477
spec 5470 1 5478
spec 107 5 1985
mp 5454 5479 5480
gen 5481
gen 5482
mp 1606 5450 5483
intro 5484
= 25 421
imp 5486 89
all 5487
imp 5488 89
imp 5489 1600
all 5490
all 5491
imp 1603 5492
all 5493
= 25 0
imp 5495 89
all 5496
imp 5497 89
imp 5498 1600
all 5499
all 5500
ind 1603
imp 534 1335
all 5503
imp 5504 89
imp 92 5505
imp 5506 89
imp 5507 89
imp 406 5508
imp 5509 89
spec 1598 1 1985
= 70 17
imp 5512 89
all 5513
imp 5514 89
imp 534 534
imp 406 5516
all 5517
imp 5518 89
imp 5515 5519
imp 5520 89
imp 5521 89
imp 1195 5522
imp 5523 89
spec 1203 5 1985
mp 5498 5525 1985
subst 1380 5 0 5526 2895
spec 1343 1 1985
subst 5524 0 5 5527 5528
mp 5510 5511 5529
intro 5530
intro 5531
gen 5532
gen 5533
mp 5501 5502 5534
imp 1359 4541
= 1362 17
imp 5537 89
all 5538
imp 5539 89
imp 5540 89
imp 541 5541
imp 5542 89
imp 611 5543
imp 5544 89
imp 5536 5545
imp 5546 89
imp 5547 89
all 5548
spec 1397 1 1985
spec 1396 5 5550
imp 1591 89
all 5552
imp 5553 89
imp 1469 89
all 5555
imp 3423 1600
imp 2137 1600
all 5558
spec 5559 1 1985
spec 5557 17 5560
= 7 676
imp 5562 89
all 5563
imp 5564 89
spec 390 1 1985
spec 389 127 5566
= 128 676
imp 5568 89
all 5569
imp 5570 89
imp 750 201
imp 1571 5572
= 780 17
imp 5574 89
all 5575
imp 5576 89
imp 123 2102
imp 5577 5578
all 5579
spec 140 208 1985
spec 5580 17 5581
spec 5573 421 5582
mp 5544 1985 1985
intro 5584
intro 5585
mp 5546 1985 5586
intro 5587
dne 5588
= 0 17
imp 5590 89
= 2 127
imp 5592 89
all 5593
imp 5594 89
spec 2877 17 2878
spec 112 17 1985
mp 5595 5596 5597
refl 0
law 5599
subst 206 0 17 1985 5600
mp 1359 1985 5601
intro 5602
mp 5591 5598 5603
mp 611 5589 5604
mp 541 1985 1985
intro 5606
intro 5607
mp 5542 5605 5608
intro 5609
dne 5610
mp 541 5583 5611
mp 5571 5612 1985
mp 5565 5567 5613
mp 486 5561 5614
imp 1638 1453
all 5616
imp 5617 89
imp 615 5618
imp 5619 89
imp 5620 89
imp 490 5621
imp 5622 89
imp 5623 89
all 5624
imp 5625 89
spec 5624 1 1985
imp 5090 3359
+ 1239 127
= 5629 142
imp 5630 89
all 5631
imp 5632 89
imp 5633 89
imp 1511 5634
imp 5635 89
imp 1836 5636
imp 5637 89
imp 5628 5638
imp 5639 89
imp 1638 406
imp 615 5641
all 5642
imp 5643 89
imp 490 5644
imp 5645 89
imp 5646 89
imp 534 5647
imp 5648 89
imp 5649 5623
imp 5640 5650
= 5 142
imp 5094 5652
= 354 630
imp 5654 89
all 5655
imp 5656 89
+ 1304 17
= 5658 317
imp 5659 89
all 5660
imp 5661 89
imp 5662 89
imp 798 5663
imp 5664 89
imp 5657 5665
imp 5666 89
imp 5653 5667
imp 5668 89
imp 3866 406
imp 534 5670
all 5671
imp 5672 89
imp 1638 5673
imp 5674 89
imp 5675 89
imp 406 5676
imp 5677 89
imp 3866 5641
all 5679
imp 5680 89
imp 490 5681
imp 5682 89
imp 5683 89
imp 1638 5684
imp 5685 89
imp 5678 5686
imp 5669 5687
all 5688
= 630 0
imp 5690 1566
+ 1794 17
= 5692 127
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
imp 1026 5697
imp 5698 89
imp 2272 5699
imp 5700 89
imp 5691 5701
imp 5702 89
imp 3912 406
imp 534 5704
all 5705
imp 5706 89
imp 3866 5707
imp 5708 89
imp 5709 89
imp 406 5710
imp 5711 89
imp 3912 1408
all 5713
imp 5714 89
imp 534 5715
imp 5716 89
imp 5717 89
imp 3866 5718
imp 5719 89
imp 5712 5720
imp 5703 5721
all 5722
all 5723
spec 1596 127 1985
spec 5724 17 5725
spec 5689 5 5726
spec 5651 1 5727
mp 1583 5728 1985
mp 1469 5729 1985
mp 1591 5627 5730
intro 5731
mp 5626 1985 5732
intro 5733
gen 5734
mp 5556 5615 5735
intro 5736
dne 5737
mp 5554 1985 5738
intro 5739
gen 5740
mp 5549 5551 5741
intro 5742
dne 5743
mp 1600 1985 5744
intro 5745
subst 5524 0 5 2896 5528
mp 5510 5511 5747
intro 5748
mp 1600 1985 5749
intro 5750
mp 2167 5746 5751
intro 5752
dne 5753
intro 5754
gen 5755
gen 5756
intro 5757
gen 5758
mp 5494 5535 5759
mp 1604 5485 5760
intro 5761
imp 490 5641
all 5763
imp 5764 89
imp 490 5765
imp 5766 89
imp 5767 89
imp 615 5768
imp 5769 89
imp 5770 5623
imp 1638 1399
all 5772
imp 5773 89
imp 406 5774
imp 5775 89
imp 5776 89
imp 490 5777
imp 5778 89
imp 534 5641
all 5780
imp 5781 89
imp 490 5782
imp 5783 89
imp 5784 89
imp 406 5785
imp 5786 89
imp 5779 5787
all 5788
spec 1419 17 1985
spec 5789 127 5790
spec 5771 1 5791
+ 142 1239
= 1421 5793
imp 5794 89
all 5795
imp 5796 89
imp 5797 89
all 5798
imp 5799 89
+ 142 1301
+ 317 1304
= 5801 5802
imp 5803 89
all 5804
imp 5805 89
imp 5806 89
all 5807
imp 5808 89
imp 5649 5770
imp 5809 5810
+ 317 1792
+ 127 1794
= 5812 5813
imp 5814 89
all 5815
imp 5816 89
imp 5817 89
all 5818
imp 5819 89
imp 490 5670
all 5821
imp 5822 89
imp 1638 5823
imp 5824 89
imp 5825 89
imp 615 5826
imp 5827 89
imp 5828 5678
imp 5820 5829
all 5830
+ 142 1960
= 5832 1998
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
all 5837
imp 5838 89
imp 615 5704
all 5840
imp 5841 89
imp 3866 5842
imp 5843 89
imp 5844 89
imp 534 5845
imp 5846 89
imp 5847 5712
imp 5839 5848
all 5849
all 5850
spec 1474 127 1985
spec 5851 5 5852
spec 5831 17 5853
spec 5811 1 5854
imp 5090 1360
+ 1239 5
= 5857 142
imp 5858 89
all 5859
imp 5860 89
imp 5861 89
imp 1521 5862
imp 5863 89
imp 1836 5864
imp 5865 89
imp 5856 5866
imp 5867 89
+ 17 1301
= 5869 5802
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
imp 5868 5876
= 1 142
imp 1379 5878
= 1382 317
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
imp 249 5884
imp 5885 89
imp 363 5886
imp 5887 89
imp 5879 5888
imp 5889 89
+ 630 376
= 1223 5891
imp 5892 89
all 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
imp 5890 5898
all 5899
spec 1563 17 1985
spec 5900 127 5901
spec 5877 5 5902
mp 1583 5903 1985
mp 5800 5855 5904
mp 1469 5905 1985
mp 1461 5792 5906
intro 5907
intro 5908
gen 5909
gen 5910
gen 5911
gen 5912
mp 1597 5762 5913
intro 5914
imp 1359 206
+ 163 1
= 5917 142
imp 5918 89
imp 1480 5919
imp 5920 89
imp 5921 89
all 5922
imp 5923 89
imp 611 5924
imp 5925 89
imp 5916 5926
imp 5927 89
imp 5928 89
all 5929
= 1345 317
imp 5931 89
imp 541 5932
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
imp 363 5937
imp 5938 89
imp 1498 5939
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
spec 1506 17 1985
spec 5944 5 5945
+ 317 259
= 258 5947
imp 5948 89
all 5949
imp 5950 89
imp 5951 89
all 5952
imp 5953 89
spec 5952 1 1985
+ 5 70
* 17 0
+ 127 5957
= 5956 5958
spec 1555 0 1985
= 1223 1
+ 163 17
= 5962 1
* 127 0
+ 142 5964
= 1 5965
= 5965 1
+ 127 0
add0 127
law 5969
= 5965 143
mul0 17
law 5972
refl 5958
law 5974
subst 5971 5957 0 5973 5975
subst 5967 5968 127 5970 5976
subst 5966 5958 127 5977 5975
= 5 127
imp 1359 5979
+ 376 17
= 5981 142
imp 5982 89
all 5983
imp 5984 89
imp 5985 89
imp 855 5986
imp 5987 89
imp 611 5988
imp 5989 89
imp 5980 5990
imp 5991 89
imp 1565 1379
= 162 317
imp 5994 89
imp 1521 5995
imp 5996 89
imp 5997 89
all 5998
imp 5999 89
imp 482 6000
imp 6001 89
imp 5993 6002
imp 6003 89
imp 1565 5878
+ 259 5
= 6006 317
imp 6007 89
all 6008
imp 6009 89
imp 6010 89
imp 1480 6011
imp 6012 89
imp 482 6013
imp 6014 89
imp 6005 6015
imp 6016 89
imp 6017 5918
imp 6004 6018
imp 5090 1379
= 7 630
imp 6021 89
all 6022
imp 6023 89
+ 3446 1
= 6025 630
imp 6026 89
imp 6024 6027
imp 6028 89
imp 6029 89
all 6030
imp 6031 89
imp 1836 6032
imp 6033 89
imp 6020 6034
imp 6035 89
= 1 317
imp 5090 6037
= 5857 630
imp 6039 89
all 6040
imp 6041 89
imp 6042 89
imp 1521 6043
imp 6044 89
imp 1836 6045
imp 6046 89
imp 6038 6047
imp 6048 89
imp 6049 1523
imp 6036 6050
all 6051
= 1481 637
imp 6053 89
imp 1480 6054
imp 6055 89
imp 6056 89
all 6057
imp 6058 89
imp 611 6059
imp 6060 89
imp 1476 6061
imp 6062 89
= 1 630
imp 1359 6064
= 1362 637
imp 6066 89
all 6067
imp 6068 89
imp 6069 89
imp 541 6070
imp 6071 89
imp 611 6072
imp 6073 89
imp 6065 6074
imp 6075 89
= 1345 630
imp 6076 6077
imp 6063 6078
all 6079
all 6080
spec 1551 127 1985
spec 6081 17 6082
spec 6052 1 6083
spec 6019 5 6084
mp 5928 6085 1985
mp 5992 6086 1985
subst 5963 127 5958 5978 6087
+ 4730 5
= 1 5962
= 5962 42
refl 1382
law 6092
subst 6091 70 4730 4836 6093
subst 6090 1382 6089 6094 6093
+ 5 4730
= 25 42
spec 15 5 1985
spec 6097 4730 6098
= 1223 25
refl 5956
law 6101
subst 6100 70 4730 4836 6102
subst 5961 6096 6089 6099 6103
subst 5961 6089 1382 6095 6104
subst 5961 1382 5958 6088 6105
mp 5959 5960 6106
intro 6107
mp 1557 5955 6108
intro 6109
mp 5954 1985 6110
intro 6111
gen 6112
mp 5930 5946 6113
intro 6114
dne 6115
intro 6116
gen 6117
gen 6118
gen 6119
mp 1564 5915 6120
intro 6121
imp 1565 1359
+ 1512 1
= 6124 317
imp 6125 89
imp 1521 6126
imp 6127 89
imp 6128 89
all 6129
imp 6130 89
imp 482 6131
imp 6132 89
imp 6123 6133
imp 6134 89
imp 6017 1485
imp 6135 6136
imp 482 6137
imp 6049 1526
imp 6036 6139
imp 1836 6140
all 6141
imp 6077 89
imp 541 6143
imp 6144 89
imp 6076 6145
imp 6063 6146
imp 611 6147
all 6148
all 6149
spec 1545 127 1985
spec 6150 17 6151
spec 6142 5 6152
spec 6138 1 6153
mp 611 6154 5604
mp 1492 6155 1985
mp 1373 6156 1985
mp 1346 1985 1985
intro 6158
intro 6159
mp 1348 6157 6160
intro 6161
dne 6162
mp 1346 1985 6163
intro 6164
= 563 1
mp 1361 1985 1985
intro 6167
intro 6168
mp 1372 1985 6169
intro 6170
dne 6171
mp 1359 6172 1985
spec 3 1 1985
= 563 13
= 471 1
spec 49 5 1985
= 471 4730
refl 69
law 6179
subst 6178 17 0 1985 6180
subst 6176 4581 0 6177 6181
refl 1345
law 6183
subst 6175 69 0 6182 6184
subst 6166 2 1 6174 6185
subst 6166 1 127 6173 6186
mp 1346 1985 6187
intro 6188
mp 1621 6165 6189
intro 6190
dne 6191
intro 6192
intro 6193
gen 6194
gen 6195
gen 6196
gen 6197
mp 1552 6122 6198
intro 6199
mp 1489 1985 1985
intro 6201
intro 6202
mp 1491 1985 6203
intro 6204
dne 6205
mp 611 6206 1985
= 563 142
imp 6208 89
imp 1571 6209
imp 6210 89
= 1572 317
imp 6212 89
all 6213
imp 6214 89
imp 6215 89
imp 1571 6216
imp 6217 89
imp 1511 6213
imp 6219 89
+ 5195 1
= 6221 630
imp 6222 89
imp 6024 6223
imp 6224 89
imp 1566 89
imp 3362 6226
+ 1512 5
= 6228 317
imp 6229 89
imp 629 6230
imp 6231 89
= 780 630
imp 6233 89
all 6234
imp 6235 89
+ 5195 17
= 6237 630
imp 6238 89
imp 6236 6239
imp 6240 89
+ 1236 1
= 6242 630
imp 6243 89
imp 6024 6244
imp 6245 89
= 142 5
imp 6247 1529
imp 6248 89
imp 6246 6249
imp 6241 6250
= 677 637
imp 6252 89
all 6253
imp 6254 89
* 630 317
+ 6256 127
= 6257 637
imp 6258 89
imp 6255 6259
imp 6260 89
= 7 637
imp 6262 89
all 6263
imp 6264 89
+ 1301 1
= 6266 637
imp 6267 89
imp 6265 6268
imp 6269 89
= 317 5
imp 6271 3363
imp 6272 89
imp 6270 6273
imp 6261 6274
all 6275
* 637 630
+ 6277 17
= 6278 805
imp 6279 89
imp 2093 6280
imp 6281 89
= 7 805
imp 6283 89
all 6284
imp 6285 89
+ 1792 1
= 6287 805
imp 6288 89
imp 6286 6289
imp 6290 89
= 630 5
imp 6292 1529
imp 6293 89
imp 6291 6294
imp 6282 6295
all 6296
all 6297
= 780 838
imp 6299 89
all 6300
imp 6301 89
+ 3742 17
= 6303 838
imp 6304 89
imp 6302 6305
imp 6306 89
= 7 838
imp 6308 89
all 6309
imp 6310 89
+ 1960 1
= 6312 838
imp 6313 89
imp 6311 6314
imp 6315 89
imp 6316 1531
imp 6307 6317
all 6318
all 6319
all 6320
= 1513 1868
imp 6322 89
imp 1511 6323
imp 6324 89
= 1522 1868
imp 6326 89
imp 1521 6327
imp 6328 89
imp 6329 1531
imp 6325 6330
all 6331
all 6332
all 6333
all 6334
spec 1538 317 1985
spec 6335 142 6336
spec 6321 127 6337
spec 6298 5 6338
spec 6276 1 6339
spec 6251 17 6340
mp 6232 6341 1985
mp 6220 6342 1985
mp 1566 1985 1985
intro 6344
intro 6345
mp 6227 6343 6346
intro 6347
dne 6348
subst 6225 5 17 6349 1985
intro 6350
mp 1511 1985 1985
mp 6212 6352 1985
intro 6353
mp 6220 6351 6354
mp 1517 1985 6355
intro 6356
gen 6357
mp 6214 1985 6358
intro 6359
dne 6360
intro 6361
mp 6215 1985 1985
intro 6363
intro 6364
mp 6217 1985 6365
intro 6366
dne 6367
mp 6215 6362 6368
intro 6369
mp 1571 1985 1985
intro 6371
intro 6372
mp 6217 1985 6373
intro 6374
dne 6375
mp 1571 6370 6376
intro 6377
imp 1565 5652
imp 482 6218
imp 6380 89
imp 6379 6381
mp 6380 1985 1985
intro 6383
intro 6384
mp 6382 1985 6385
intro 6386
dne 6387
mp 482 6388 1985
mp 6218 6378 6389
intro 6390
mp 1482 1985 1985
intro 6392
intro 6393
mp 1484 1985 6394
intro 6395
dne 6396
mp 1482 6391 6397
intro 6398
mp 1480 1985 1985
intro 6400
intro 6401
mp 1484 1985 6402
intro 6403
dne 6404
mp 1480 6399 6405
intro 6406
mp 1485 6407 1985
mp 6211 1985 6408
intro 6409
gen 6410
mp 1487 6207 6411
intro 6412
dne 6413
intro 6414
intro 6415
intro 6416
gen 6417
gen 6418
gen 6419
gen 6420
mp 1546 6200 6421
intro 6422
= 317 208
imp 6424 89
all 6425
spec 460 142 1985
= 354 421
imp 6428 89
all 6429
imp 6430 89
= 354 676
imp 6432 89
all 6433
imp 6434 89
imp 2020 367
imp 6435 6436
imp 123 367
imp 363 6438
all 6439
spec 140 51 1985
spec 6440 183 6441
spec 6437 142 6442
imp 112 358
spec 190 0 1985
spec 6444 17 6445
mp 5595 6446 5597
mp 6431 6443 6447
intro 6352
intro 6449
mp 1516 1985 6450
intro 6451
dne 6452
mp 1511 6448 6453
mp 1836 6427 6454
= 142 17
imp 1527 89
imp 6456 6457
imp 6458 89
= 677 6
imp 6460 89
all 6461
imp 6462 89
* 208 142
+ 6464 127
= 6465 630
imp 6466 89
imp 6463 6467
imp 6468 89
* 208 17
+ 6470 5
= 6471 630
imp 6472 89
imp 188 6473
imp 6474 89
= 128 317
imp 6476 89
all 6477
imp 6478 89
= 2023 127
imp 6480 89
all 6481
imp 6482 89
= 8 630
imp 6484 89
all 6485
imp 6486 89
imp 6487 2887
imp 2770 6488
spec 229 142 1985
spec 6489 17 6490
= 780 183
imp 6492 89
all 6493
imp 6494 89
* 6 127
+ 6496 17
= 6497 637
+ 58 142
= 6499 637
imp 6500 486
imp 6498 6501
imp 6495 6502
= 677 421
imp 6504 89
all 6505
imp 6506 89
* 183 5
+ 6508 127
= 6509 805
* 183 1
+ 6511 317
= 6512 805
imp 6513 219
imp 6510 6514
imp 6507 6515
all 6516
= 2402 676
imp 6518 89
all 6519
imp 6520 89
+ 3105 142
= 6522 838
= 702 838
imp 6524 219
imp 6523 6525
imp 6521 6526
all 6527
all 6528
= 684 1868
= 687 1868
imp 6531 219
imp 6530 6532
imp 682 6533
all 6534
all 6535
all 6536
= 684 2194
= 687 2194
imp 6539 219
imp 6538 6540
imp 682 6541
all 6542
all 6543
all 6544
all 6545
spec 696 630 1985
spec 6546 1 6547
spec 6537 5 6548
spec 6529 127 6549
spec 6517 17 6550
spec 6503 142 6551
mp 188 6552 1985
mp 6472 6553 1985
mp 6466 6554 1985
mp 6483 6491 6555
= 2402 183
imp 6557 89
all 6558
imp 6559 89
* 6 317
+ 6561 142
= 6562 637
+ 58 17
= 6564 637
imp 6565 6487
imp 6563 6566
imp 6560 6567
= 2115 421
imp 6569 89
all 6570
imp 6571 89
+ 6508 317
= 6573 805
+ 6511 127
= 6575 805
imp 6576 219
imp 6574 6577
imp 6572 6578
all 6579
= 2125 676
imp 6581 89
all 6582
imp 6583 89
+ 3105 630
= 6585 838
imp 6586 6525
imp 6584 6587
all 6588
all 6589
spec 6537 127 6548
spec 6590 5 6591
spec 6580 142 6592
spec 6568 17 6593
mp 6463 6594 1985
mp 6466 6595 1985
mp 6472 6596 1985
mp 6479 6556 6597
mp 6456 1985 6598
+ 6464 5
= 6465 6600
+ 1 142
= 6602 42
imp 6603 6456
= 2153 13
imp 6605 6271
all 6606
spec 46 127 1985
spec 6607 5 6608
spec 6604 6464 6609
= 6562 1
= 637 1
= 6497 6564
refl 142
law 6614
subst 6037 142 17 6598 6615
refl 6471
law 6617
subst 6613 17 142 6616 6618
= 1 6497
subst 6620 6471 630 1985 6618
subst 6612 6471 6600 6619 6621
subst 6611 630 6600 6622 1985
mp 6601 6610 6623
mp 1527 6599 6624
intro 6625
intro 6626
mp 6472 1985 1985
intro 6628
intro 6629
mp 6474 1985 6630
intro 6631
dne 6632
mp 6472 6627 6633
intro 6634
mp 188 1985 1985
intro 6636
intro 6637
mp 6474 1985 6638
intro 6639
dne 6640
mp 188 6635 6641
intro 6642
+ 1073 17
= 6644 637
imp 6645 89
imp 2102 6646
imp 6647 89
subst 6648 317 208 1985 1985
mp 6475 6643 6649
intro 6650
mp 6466 1985 1985
intro 6652
intro 6653
mp 6468 1985 6654
intro 6655
dne 6656
mp 6466 6651 6657
intro 6658
mp 6463 1985 1985
intro 6660
intro 6661
mp 6468 1985 6662
intro 6663
dne 6664
mp 6463 6659 6665
intro 6666
+ 5198 142
= 6668 637
imp 6669 89
imp 3371 6670
imp 6671 89
subst 6672 317 208 1985 1985
mp 6469 6667 6673
mp 6459 1985 6674
intro 6675
gen 6676
mp 6426 6455 6677
intro 6678
dne 6679
intro 6680
intro 6681
gen 6682
gen 6683
gen 6684
gen 6685
gen 6686
gen 6687
mp 1539 6423 6688
intro 6689
= 1345 142
imp 6691 89
imp 541 6692
imp 6693 89
imp 6694 89
all 6695
imp 6696 89
imp 6697 89
all 6698
imp 6699 89
imp 367 6700
spec 1357 5 1985
spec 6701 1 6702
spec 2877 1 2878
spec 112 1 1985
mp 112 6704 6705
subst 206 0 1 1985 5600
mp 206 1985 6707
intro 6708
mp 2867 6706 6709
mp 367 6703 6710
imp 5930 89
imp 1565 206
imp 1526 89
all 6714
imp 6715 89
imp 482 6716
imp 6717 89
imp 6713 6718
imp 6719 89
imp 6720 89
all 6721
imp 6722 89
spec 6721 5 1985
imp 1485 6135
imp 1526 6036
all 6726
imp 6145 6063
all 6728
all 6729
spec 1496 127 1985
spec 6730 17 6731
spec 6727 5 6732
spec 6725 1 6733
mp 1349 6734 1985
mp 1492 6724 6735
intro 6736
mp 6723 1985 6737
intro 6738
gen 6739
mp 1351 1985 6740
intro 6741
dne 6742
mp 6712 1985 6743
intro 6744
gen 6745
mp 1354 6711 6746
intro 6747
dne 6748
mp 1505 1985 6749
intro 6750
= 0 0
imp 206 6752
* 5 0
+ 6754 1
= 6755 17
imp 6756 89
imp 249 6757
imp 6758 89
imp 6759 89
all 6760
imp 6761 89
imp 367 6762
imp 6763 89
imp 6753 6764
imp 6765 89
spec 1503 0 1985
intro 5600
mp 6753 1985 6768
spec 2868 1 2869
mp 367 6770 1985
mp 2866 6771 4562
intro 6772
dne 6773
intro 6774
mp 6763 6769 6775
intro 6776
mp 6766 6767 6777
intro 6778
mp 1505 1985 6779
intro 6780
mp 207 6751 6781
intro 6782
dne 6783
gen 6784
gen 6785
mp 1507 6690 6786
intro 6787
spec 2868 17 2869
= 354 183
imp 6790 89
all 6791
imp 6792 89
imp 201 367
imp 6793 6794
spec 6440 208 6441
spec 6795 17 6796
spec 6444 1 6445
mp 112 6798 6705
mp 358 6797 6799
mp 1348 1985 5608
intro 6801
dne 6802
mp 541 6800 6803
mp 611 6789 6804
subst 1360 17 0 1985 3383
mp 5590 6805 6806
intro 6807
dne 6808
intro 6809
mp 1476 1985 6810
spec 1486 1 1985
mp 1349 6812 1985
intro 6813
intro 6814
mp 1489 6811 6815
intro 6816
intro 6817
gen 6818
gen 6819
gen 6820
gen 6821
mp 1497 6788 6822
intro 6823
+ 127 69
= 6825 4354
imp 6826 89
all 6827
imp 6828 89
imp 6829 89
all 6830
imp 6831 89
spec 1232 5 4362
+ 142 69
= 6834 4354
imp 6835 89
all 6836
imp 6837 89
imp 6838 89
all 6839
imp 6840 89
= 6825 1320
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
all 6846
imp 6847 89
+ 142 163
+ 317 376
= 6849 6850
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
all 6855
imp 6856 89
+ 317 163
= 6858 4392
imp 6859 89
all 6860
imp 6861 89
imp 6862 89
all 6863
imp 6864 89
= 6849 4392
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
all 6870
imp 6871 89
imp 6865 6872
imp 6857 6873
+ 317 257
= 6875 269
imp 6876 89
all 6877
imp 6878 89
imp 6879 89
all 6880
imp 6881 89
= 6875 260
imp 6883 89
all 6884
imp 6885 89
imp 6886 89
all 6887
imp 6888 89
imp 267 6889
imp 6882 6890
all 6891
spec 1440 5 4427
spec 6892 17 6893
spec 6874 0 6894
+ 127 70
= 6834 6896
imp 6897 89
all 6898
imp 6899 89
imp 6900 89
all 6901
imp 6902 89
= 1223 6850
imp 6904 89
all 6905
imp 6906 89
imp 6907 89
all 6908
imp 6909 89
imp 6865 6910
spec 278 17 4446
spec 6911 5 6912
= 70 317
imp 6914 89
all 6915
imp 6916 89
+ 317 1301
+ 17 1304
= 6918 6919
imp 6920 89
all 6921
imp 6922 89
imp 6923 89
all 6924
imp 6925 89
imp 6926 6865
imp 6917 6927
= 376 630
imp 6929 89
all 6930
imp 6931 89
+ 127 1792
+ 17 1794
= 6933 6934
imp 6935 89
all 6936
imp 6937 89
imp 6938 89
all 6939
imp 6940 89
imp 6941 267
imp 6932 6942
all 6943
spec 1450 127 4474
spec 6944 17 6945
spec 6928 5 6946
mp 1458 1985 1985
intro 6948
intro 6949
mp 1460 1985 6950
intro 6951
dne 6952
mp 615 1985 1985
intro 6954
intro 6955
mp 1457 6953 6956
intro 6957
dne 6958
mp 615 6947 6959
mp 1256 6960 1985
mp 6903 6913 6961
mp 6848 6895 6962
spec 1267 17 4486
mp 534 1985 1985
intro 6965
intro 6966
mp 1460 1985 6967
intro 6968
dne 6969
mp 534 6964 6970
mp 6841 6963 6971
mp 6832 6833 6972
mp 406 1985 6973
mp 615 1985 6959
imp 1638 534
imp 490 6976
all 6977
imp 6978 89
imp 6917 6979
imp 6980 89
imp 6981 89
imp 4491 6982
mp 6981 1985 1985
intro 6984
intro 6985
mp 6983 1985 6986
intro 6987
dne 6988
mp 6978 1985 1985
intro 6990
intro 6991
mp 6980 6989 6992
intro 6993
dne 6994
spec 6977 1 6995
= 1319 4354
imp 6997 89
all 6998
imp 6999 89
imp 7000 89
all 7001
imp 7002 89
spec 1232 127 4362
+ 630 163
= 7005 6850
imp 7006 89
all 7007
imp 7008 89
imp 7009 89
all 7010
imp 7011 89
= 7005 4392
imp 7013 89
all 7014
imp 7015 89
imp 7016 89
all 7017
imp 7018 89
imp 6865 7019
imp 7012 7020
+ 637 257
= 7022 269
imp 7023 89
all 7024
imp 7025 89
imp 7026 89
all 7027
imp 7028 89
= 7022 260
imp 7030 89
all 7031
imp 7032 89
imp 7033 89
all 7034
imp 7035 89
imp 267 7036
imp 7029 7037
all 7038
spec 1440 127 4427
spec 7039 17 7040
spec 7021 0 7041
= 6834 4636
imp 7043 89
all 7044
imp 7045 89
imp 7046 89
all 7047
imp 7048 89
spec 6911 127 6912
= 70 630
imp 7051 89
all 7052
imp 7053 89
= 5812 6934
imp 7055 89
all 7056
imp 7057 89
imp 7058 89
all 7059
imp 7060 89
imp 7061 6865
imp 7054 7062
= 376 637
imp 7064 89
all 7065
imp 7066 89
imp 1970 267
imp 7067 7068
all 7069
spec 1450 142 4474
spec 7070 17 7071
spec 7063 127 7072
mp 490 7073 1985
+ 142 1304
= 6918 7075
imp 7076 89
all 7077
imp 7078 89
imp 7079 89
all 7080
imp 7081 89
+ 630 1792
= 7083 6934
imp 7084 89
all 7085
imp 7086 89
imp 7087 89
all 7088
imp 7089 89
+ 630 1794
= 1793 7091
imp 7092 89
all 7093
imp 7094 89
imp 7095 89
all 7096
imp 7097 89
imp 7090 7098
imp 1970 2005
all 7100
spec 279 142 1985
spec 7101 127 7102
spec 7099 17 7103
mp 7082 7104 1985
mp 5809 7074 7105
mp 7049 7050 7106
mp 1327 7042 7107
mp 534 6964 1985
mp 6841 7108 7109
mp 7003 7004 7110
mp 615 6996 7111
mp 490 7112 1985
intro 7113
intro 7114
gen 7115
mp 1463 6975 7116
intro 7117
mp 1466 6974 7118
intro 7119
intro 7120
intro 7121
gen 7122
gen 7123
gen 7124
gen 7125
mp 1475 6824 7126
intro 7127
+ 127 1304
= 5801 7129
imp 7130 89
all 7131
imp 7132 89
imp 7133 89
all 7134
imp 7135 89
+ 142 1794
= 5812 7137
imp 7138 89
all 7139
imp 7140 89
imp 7141 89
all 7142
imp 7143 89
+ 630 1960
+ 317 1962
= 7145 7146
imp 7147 89
all 7148
imp 7149 89
imp 7150 89
all 7151
imp 7152 89
* 637 471
+ 317 7154
= 7155 7137
imp 7156 89
all 7157
imp 7158 89
spec 7151 69 1985
* 630 69
+ 142 7161
* 630 70
+ 127 7163
= 7162 7164
spec 7157 70 1985
= 7155 1
* 5044 5
+ 142 7168
* 3181 17
+ 317 7170
= 7171 1
+ 317 5044
= 7173 1
= 5801 1
+ 127 5045
* 3181 5
+ 142 7177
= 7178 1
* 17 630
* 1 7180
+ 7181 127
* 637 163
+ 142 7183
= 1 7184
= 7184 1
+ 127 7181
= 143 6602
spec 15 127 1985
spec 7188 7181 7189
= 7184 143
= 7183 1
* 630 4730
* 637 4926
= 7194 1
* 1 5044
* 5 3181
= 7197 59
* 1 637
= 1794 7199
spec 66 630 1985
spec 7200 17 7201
refl 7196
law 7203
subst 7198 5044 7180 7202 7204
* 1 630
* 7206 17
* 873 1
* 5 1794
= 7208 7209
spec 85 630 5321
spec 7210 17 7211
* 1304 17
* 1792 127
= 7214 1073
spec 7200 1 7201
refl 7213
law 7217
subst 7215 1304 7206 7216 7218
= 1 7214
* 1792 1
* 637 59
= 7221 7222
* 1960 1
* 805 59
= 7224 7225
all 7226
spec 86 630 1985
spec 7227 1 7228
spec 7223 17 7229
subst 7220 7213 7193 7230 7218
subst 7195 7213 7207 7219 7231
subst 7195 7207 7196 7212 7232
subst 7195 7196 7181 7205 7233
= 7183 1794
refl 7163
law 7236
subst 7235 70 4730 4836 7237
subst 7192 7193 7181 7234 7238
refl 7164
law 7240
subst 7191 7163 7181 7239 7241
subst 7186 7187 7182 7190 7242
subst 7185 7164 7182 7243 7241
= 7178 143
= 7177 1
* 7180 1
* 4647 5
= 7248 1
* 17 7206
* 127 873
= 7251 1
* 4730 630
spec 5350 630 5351
* 70 630
* 163 637
= 7256 7199
refl 7255
law 7258
subst 7257 70 4730 4836 7259
= 1 7256
spec 5217 630 5361
subst 7261 7255 7250 7262 7259
subst 7252 7255 7253 7260 7263
subst 7252 7253 7181 7254 7264
* 17 1304
* 127 1792
= 7267 376
refl 7266
law 7269
subst 7268 1304 7206 7216 7270
* 4647 1
* 127 1794
= 7272 7273
spec 5359 630 5360
spec 7274 1 7275
subst 7249 7266 7250 7271 7276
subst 7249 7250 7181 7265 7277
= 7177 64
refl 5045
law 7280
subst 7279 5044 7180 7202 7281
subst 7246 7247 7181 7278 7282
refl 7176
law 7284
subst 7245 5045 7181 7283 7285
subst 7179 7187 7182 7190 7286
subst 7179 7182 7164 7244 7287
+ 142 64
= 5801 7289
= 1 3181
refl 5044
law 7292
subst 7291 5044 317 1985 7293
refl 1249
law 7295
subst 7290 317 5044 7294 7296
subst 7175 7176 7164 7288 7297
subst 7174 1249 7164 7298 1985
+ 317 4730
= 7171 7300
refl 7169
law 7302
subst 7301 5044 317 1985 7303
subst 7172 1248 7164 7299 7304
* 5 7180
+ 7306 142
= 1 7171
+ 142 7306
spec 2154 7306 2155
= 7171 2023
= 7170 1
* 7180 5
* 4647 17
= 7314 1
* 17 952
* 17 637
* 127 7317
= 7318 1
* 4701 630
= 5343 5366
spec 5218 17 5219
spec 7321 630 7322
* 69 630
* 471 637
= 7325 7199
spec 4834 5 4835
refl 7324
law 7328
subst 7326 69 4701 7327 7329
= 1 7325
= 1612 5298
spec 5359 5 5360
spec 7332 630 7333
subst 7331 7324 7316 7334 7329
subst 7319 7324 7320 7330 7335
subst 7319 7320 7306 7323 7336
* 17 1301
* 637 17
* 127 7339
= 7340 376
spec 7200 5 7201
refl 7338
law 7343
subst 7341 1301 952 7342 7344
spec 7274 5 7275
subst 7315 7338 7316 7345 7346
subst 7315 7316 7306 7337 7347
= 7170 4730
refl 7168
law 7350
subst 7349 5044 7180 7202 7351
subst 7312 7313 7306 7348 7352
subst 7311 7168 7306 7353 7303
subst 7172 7309 7307 7310 7354
subst 7308 7169 7307 7355 7303
= 7155 2023
= 7154 1
* 630 4701
* 637 1658
= 7360 1
* 5 5044
* 17 3181
= 7363 70
refl 7362
law 7365
subst 7364 5044 7180 7202 7366
* 952 17
* 7317 1
* 17 1794
= 7369 7370
spec 5218 630 5219
spec 7371 17 7372
* 1301 17
* 7339 127
= 7375 1073
refl 7374
law 7377
subst 7376 1301 952 7342 7378
= 1 7375
* 7339 1
* 637 70
= 7381 7382
spec 7227 5 7228
spec 7383 17 7384
subst 7380 7374 7359 7385 7378
subst 7361 7374 7368 7379 7386
subst 7361 7368 7362 7373 7387
subst 7361 7362 7306 7367 7388
= 7154 1794
refl 7161
law 7391
subst 7390 69 4701 7327 7392
subst 7358 7359 7306 7389 7393
refl 7162
law 7395
subst 7357 7161 7306 7394 7396
subst 7167 7309 7307 7310 7397
subst 7167 7307 7169 7356 7398
subst 7167 7169 7164 7305 7399
mp 7165 7166 7400
intro 7401
mp 7159 7160 7402
intro 7403
mp 7153 1985 7404
intro 7405
gen 7406
mp 1252 1985 7407
intro 7408
dne 7409
mp 7144 1985 7410
intro 7411
gen 7412
mp 1255 1985 7413
intro 7414
dne 7415
mp 7136 1985 7416
intro 7417
gen 7418
mp 1445 1985 7419
intro 7420
dne 7421
intro 7422
intro 7423
gen 7424
gen 7425
gen 7426
gen 7427
mp 1452 7128 7428
intro 7429
= 6918 7129
imp 7431 89
all 7432
imp 7433 89
imp 7434 89
all 7435
imp 7436 89
= 7083 7137
imp 7438 89
all 7439
imp 7440 89
imp 7441 89
all 7442
imp 7443 89
+ 637 1960
= 7445 7146
imp 7446 89
all 7447
imp 7448 89
imp 7449 89
all 7450
imp 7451 89
+ 805 3313
+ 630 3315
= 7453 7454
imp 7455 89
all 7456
imp 7457 89
imp 7458 89
all 7459
imp 7460 89
* 805 148
+ 637 7462
= 7463 7146
imp 7464 89
all 7465
imp 7466 89
spec 7459 150 1985
* 637 150
+ 630 7469
* 637 25
+ 142 7471
= 7470 7472
spec 7465 25 1985
= 7463 1
+ 630 3181
+ 7476 1792
* 805 142
+ 637 7478
* 805 17
+ 7479 7480
= 7481 1
+ 317 7339
+ 7483 1792
+ 630 3742
+ 7485 7480
= 7486 1
+ 5812 7339
+ 630 7480
+ 7489 3742
= 7490 1
+ 7137 7339
+ 317 1960
+ 7493 3742
= 7494 1
+ 7317 142
+ 7199 7496
* 805 150
+ 317 7498
= 1 7499
= 7499 1
+ 7199 7317
+ 142 7502
* 127 805
+ 1027 7504
+ 317 7505
= 7506 1
+ 142 7317
+ 7199 7508
+ 317 7504
+ 1027 7510
+ 1027 1
= 7511 7512
spec 2154 7317 2155
refl 7509
law 7515
subst 7513 7508 7496 7514 7516
+ 317 7512
+ 1027 2023
= 7518 7519
+ 630 8
+ 5 2514
= 7521 7522
all 7523
spec 34 142 1985
spec 7524 7199 7525
spec 7520 7317 7526
subst 7507 7509 7497 7517 7527
= 7499 2023
= 7498 1
* 637 42
+ 5 127
* 805 7532
= 7533 1
+ 1794 7339
+ 1960 3742
= 7536 1
+ 7199 7339
+ 1027 3742
= 7539 7512
* 1 805
= 1962 7541
spec 66 637 1985
spec 7542 17 7543
refl 7538
law 7545
subst 7540 7339 7317 7544 7546
+ 1 3742
= 7536 7548
spec 7542 1 7543
refl 7535
law 7551
subst 7549 1794 7199 7550 7552
subst 7537 7538 7502 7547 7553
* 805 8
+ 1960 1962
= 7555 7556
* 838 8
+ 3313 3315
= 7558 7559
all 7560
spec 74 637 1985
spec 7561 1 7562
spec 7557 17 7563
subst 7534 7535 7502 7554 7564
= 7498 1962
+ 1 127
= 128 7567
spec 15 17 1985
spec 7568 1 7569
refl 7471
law 7571
subst 7566 25 42 7570 7572
subst 7530 7531 7502 7565 7573
refl 7472
law 7575
subst 7529 7471 7502 7574 7576
subst 7501 7503 7497 7528 7577
subst 7500 7472 7497 7578 7576
+ 7199 142
+ 7580 7317
+ 1027 317
+ 7582 7504
= 7583 1
+ 7582 1
= 7585 7519
* 17 838
+ 7587 5
+ 7588 1
+ 7587 8
= 7589 7590
all 7591
spec 23 7199 1985
spec 7592 142 7593
spec 7586 7317 7594
subst 7584 7509 7497 7517 7595
+ 7580 7339
+ 7582 3742
= 7598 7585
refl 7597
law 7600
subst 7599 7339 7317 7544 7601
= 7494 7548
= 7493 1
+ 142 7199
spec 2154 7199 2155
= 7493 2023
refl 7137
law 7608
subst 7607 1794 7199 7550 7609
subst 7604 7605 7580 7606 7610
refl 7492
law 7612
subst 7603 7137 7580 7611 7613
subst 7495 7597 7581 7602 7614
subst 7495 7581 7497 7596 7615
subst 7495 7497 7472 7579 7616
= 7490 7548
refl 7488
law 7619
subst 7618 5812 7137 1985 7620
subst 7491 7492 7472 7617 7621
+ 7317 317
+ 873 7623
= 1 7490
+ 873 317
+ 7626 7317
* 17 805
+ 7628 630
+ 7629 7504
= 7630 1
+ 317 7317
+ 873 7632
+ 630 7504
+ 7628 7634
+ 7628 1
= 7635 7636
spec 3433 7317 3434
refl 7633
law 7639
subst 7637 7632 7623 7638 7640
+ 7629 1
+ 7628 2514
= 7642 7643
* 127 838
+ 7645 5
+ 7646 1
+ 7645 8
= 7647 7648
all 7649
spec 23 873 1985
spec 7650 317 7651
spec 7644 7317 7652
subst 7631 7633 7624 7641 7653
+ 7626 7339
+ 7629 3742
= 7656 7642
refl 7655
law 7658
subst 7657 7339 7317 7544 7659
= 7489 1
+ 317 873
spec 3433 873 3434
= 7489 2514
spec 7542 5 7543
refl 5812
law 7666
subst 7664 1792 873 7665 7667
subst 7661 7662 7626 7663 7668
subst 7618 5812 7626 7669 7620
subst 7491 7655 7627 7660 7670
subst 7491 7627 7624 7654 7671
subst 7625 7488 7624 7672 7620
+ 7623 873
+ 7504 630
+ 7675 7628
= 7676 1
+ 7317 7626
+ 7504 7636
+ 7504 1
+ 7628 7680
= 7679 7681
* 142 838
+ 7683 8
+ 7683 1
+ 5 7685
= 7684 7686
all 7687
spec 34 7317 1985
spec 7688 873 7689
spec 7682 317 7690
+ 7317 7662
+ 630 7628
+ 7504 7693
= 7694 7680
refl 7692
law 7696
subst 7695 7662 7626 7663 7697
+ 7675 1
+ 7504 2514
= 7699 7700
+ 7683 5
+ 7702 1
= 7703 7684
all 7704
spec 23 7317 1985
spec 7705 317 7706
spec 7701 873 7707
subst 7677 7692 7678 7698 7708
subst 7677 7678 7624 7691 7709
+ 7623 1792
+ 7675 7480
= 7712 7699
refl 7711
law 7714
subst 7713 1792 873 7665 7715
+ 1 7480
= 7486 7717
= 7485 1
= 7485 2514
refl 7483
law 7721
subst 7720 7339 7317 7544 7722
subst 7719 7632 7623 7638 7723
refl 7484
law 7725
subst 7718 7483 7623 7724 7726
subst 7487 7711 7674 7716 7727
subst 7487 7674 7624 7710 7728
subst 7487 7624 7488 7673 7729
subst 7487 7488 7472 7622 7730
= 7481 7717
refl 7477
law 7733
subst 7732 7476 7483 1985 7734
subst 7482 7484 7472 7731 7735
+ 4647 630
+ 873 7737
= 1 7481
+ 7737 873
* 142 805
+ 7741 637
+ 7742 7628
= 7743 1
+ 873 630
+ 4647 7745
+ 7741 7636
+ 7741 1
+ 7628 7748
= 7747 7749
* 317 838
+ 7751 8
+ 7751 1
+ 5 7753
= 7752 7754
all 7755
spec 34 4647 1985
spec 7756 873 7757
spec 7750 630 7758
+ 630 873
+ 4647 7760
+ 637 7628
+ 7741 7762
= 7763 7748
+ 1 637
= 2085 7765
spec 15 630 1985
spec 7766 873 7767
refl 7761
law 7769
subst 7764 7760 7745 7768 7770
+ 7742 1
+ 7741 2085
= 7772 7773
+ 7751 5
+ 7775 1
= 7776 7752
all 7777
spec 23 4647 1985
spec 7778 630 7779
spec 7774 873 7780
subst 7744 7761 7746 7771 7781
subst 7744 7746 7738 7759 7782
+ 7737 1792
+ 7742 7480
= 7785 7772
refl 7784
law 7787
subst 7786 1792 873 7665 7788
= 7479 1
+ 630 4647
spec 7766 4647 7767
= 7479 2085
spec 7542 127 7543
refl 7476
law 7795
subst 7793 3181 4647 7794 7796
subst 7790 7791 7737 7792 7797
subst 7732 7476 7737 7798 7734
subst 7482 7784 7740 7789 7799
subst 7482 7740 7738 7783 7800
subst 7739 7477 7738 7801 7734
+ 873 4647
+ 630 7803
+ 7628 7741
+ 637 7805
= 7806 1
+ 873 7791
+ 637 7741
+ 7628 7809
= 7810 7636
refl 7808
law 7812
subst 7811 7791 7737 7792 7813
+ 637 7636
+ 7628 2085
= 7815 7816
+ 805 8
+ 5 2094
= 7818 7819
all 7820
spec 34 630 1985
spec 7821 873 7822
spec 7817 4647 7823
subst 7807 7808 7738 7814 7824
= 7463 2085
= 7462 1
* 637 7532
* 805 1235
= 7829 1
+ 1792 3181
+ 7480 7478
= 7832 1
+ 873 3181
+ 7628 7478
= 7835 7636
refl 7834
law 7837
subst 7836 3181 4647 7794 7838
+ 1 7478
= 7832 7840
refl 7831
law 7842
subst 7841 1792 873 7665 7843
subst 7833 7834 7803 7839 7844
* 805 25
+ 7480 1962
= 7846 7847
spec 7561 5 7562
spec 7848 127 7849
subst 7830 7831 7803 7845 7850
= 7462 1962
spec 7188 5 7189
refl 7469
law 7854
subst 7852 150 7532 7853 7855
subst 7827 7828 7803 7851 7856
refl 7470
law 7858
subst 7826 7469 7803 7857 7859
subst 7475 7804 7738 7825 7860
subst 7475 7738 7477 7802 7861
subst 7475 7477 7472 7736 7862
mp 7473 7474 7863
intro 7864
mp 7467 7468 7865
intro 7866
mp 7461 1985 7867
intro 7868
gen 7869
mp 7140 1985 7870
intro 7871
dne 7872
mp 7452 1985 7873
intro 7874
gen 7875
mp 7143 1985 7876
intro 7877
dne 7878
mp 7444 1985 7879
intro 7880
gen 7881
mp 1252 1985 7882
intro 7883
dne 7884
mp 7437 1985 7885
intro 7886
gen 7887
mp 1255 1985 7888
intro 7889
dne 7890
intro 7891
intro 7892
gen 7893
gen 7894
gen 7895
gen 7896
mp 1442 7430 7897
intro 7898
mp 1404 1985 1985
intro 7900
intro 7901
mp 1406 1985 7902
intro 7903
dne 7904
mp 406 1985 1985
intro 7906
intro 7907
mp 1403 7905 7908
intro 7909
dne 7910
mp 406 1985 7911
mp 1406 1985 6967
intro 7913
dne 7914
mp 534 1985 7915
imp 615 534
imp 490 7917
all 7918
imp 7919 89
imp 4460 7920
imp 7921 89
imp 7922 89
imp 4491 7923
mp 7922 1985 1985
intro 7925
intro 7926
mp 7924 1985 7927
intro 7928
dne 7929
mp 7919 1985 1985
intro 7931
intro 7932
mp 7921 7930 7933
intro 7934
dne 7935
spec 7918 1 7936
mp 615 7937 1985
mp 534 7938 1985
intro 7939
intro 7940
gen 7941
mp 1410 7916 7942
intro 7943
mp 1413 7912 7944
intro 7945
intro 7946
gen 7947
gen 7948
gen 7949
mp 1420 7899 7950
intro 7951
imp 1373 89
all 7953
imp 7954 89
imp 6017 89
all 7956
imp 7957 89
spec 7956 1 1985
imp 1485 6017
imp 1526 6049
all 7961
imp 6145 6076
all 7963
all 7964
spec 1377 127 1985
spec 7965 17 7966
spec 7962 5 7967
spec 7960 1 7968
mp 1349 7969 1985
mp 1373 7959 7970
intro 7971
mp 7958 1985 7972
intro 7973
gen 7974
mp 1351 1985 7975
intro 7976
dne 7977
mp 7955 1985 7978
intro 7979
gen 7980
mp 1354 6711 7981
intro 7982
dne 7983
mp 1396 1985 7984
intro 7985
= 5 5
imp 206 7987
+ 59 17
= 7989 17
imp 7990 89
all 7991
imp 7992 89
imp 7993 89
imp 201 7994
imp 7995 89
imp 367 7996
imp 7997 89
imp 7988 7998
imp 7999 89
spec 1394 5 1985
intro 2895
mp 7988 1985 8002
mp 7997 8003 6775
intro 8004
mp 8000 8001 8005
intro 8006
mp 1396 1985 8007
intro 8008
mp 207 7986 8009
intro 8010
dne 8011
gen 8012
gen 8013
mp 1398 7952 8014
intro 8015
mp 1361 1985 6810
mp 541 1985 6803
spec 1364 5 1985
mp 1348 1985 6160
intro 8020
dne 8021
mp 1346 8019 8022
intro 8023
mp 1366 8018 8024
intro 8025
intro 8026
mp 1370 8017 8027
intro 8028
intro 8029
gen 8030
gen 8031
gen 8032
gen 8033
mp 1378 8016 8034
intro 8035
spec 460 1 1985
mp 367 8037 1985
imp 5924 89
all 8039
imp 8040 89
imp 5937 89
all 8042
imp 8043 89
subst 1380 5 208 1985 2895
= 7 183
imp 8046 89
all 8047
imp 8048 89
+ 6511 5
= 8050 142
imp 8051 89
all 8052
imp 8053 89
imp 8054 89
imp 8049 8055
imp 8056 89
imp 8057 89
all 8058
spec 438 1 1985
spec 437 17 8060
+ 3105 1
= 8062 317
imp 8063 89
imp 5565 8064
imp 8065 89
imp 8066 89
all 8067
imp 8068 89
imp 8069 89
all 8070
imp 8071 89
= 7 678
imp 8073 89
all 8074
imp 8075 89
+ 683 1
= 8077 630
imp 8078 89
imp 8076 8079
imp 8080 89
imp 8081 89
all 8082
imp 8083 89
imp 8084 89
all 8085
imp 8086 89
spec 8085 1 1985
imp 701 8052
imp 8089 89
spec 8067 5 1985
mp 701 1985 1985
mp 8051 8092 1985
intro 8093
mp 8090 8091 8094
intro 8095
mp 8069 8088 8096
intro 8097
mp 8087 1985 8098
intro 8099
gen 8100
mp 8053 1985 8101
intro 8102
dne 8103
intro 8104
mp 8054 1985 1985
intro 8106
intro 8107
mp 8056 1985 8108
intro 8109
dne 8110
mp 8054 8105 8111
intro 8112
mp 8049 1985 1985
intro 8114
intro 8115
mp 8056 1985 8116
intro 8117
dne 8118
mp 8049 8113 8119
intro 8120
mp 8057 8121 1985
mp 8072 1985 8122
intro 8123
gen 8124
mp 8059 8061 8125
intro 8126
dne 8127
subst 8044 208 5 8045 8128
mp 8041 1985 8129
intro 8130
gen 8131
mp 211 8038 8132
intro 8133
dne 8134
intro 8135
gen 8136
gen 8137
mp 1358 8036 8138
intro 8139
mp 102 1985 5151
spec 92 1 1985
mp 92 1985 8142
intro 1986
gen 8144
mp 1337 8143 8145
intro 8146
mp 1340 8141 8147
intro 8148
gen 8149
mp 1344 8140 8150
intro 8151
imp 147 89
imp 2031 89
imp 8154 3376
spec 221 127 1985
spec 8155 17 8156
mp 8153 8157 1985
= 6858 5891
imp 8159 89
all 8160
imp 8161 89
imp 8162 89
all 8163
imp 8164 89
imp 8165 1195
imp 1195 8165
imp 8167 89
imp 8166 8168
= 143 317
+ 630 257
+ 637 259
= 8171 8172
imp 8173 89
all 8174
imp 8175 89
imp 8176 89
all 8177
imp 8178 89
imp 8179 1212
imp 1212 8179
imp 8181 89
imp 8180 8182
imp 8183 89
imp 8170 8184
+ 637 1236
= 8186 1249
imp 8187 89
all 8188
imp 8189 89
imp 8190 89
all 8191
imp 8192 89
imp 8193 1290
imp 1290 8193
imp 8195 89
imp 8194 8196
imp 8197 89
imp 2028 8198
all 8199
imp 7136 4616
imp 4616 7136
imp 8202 89
imp 8201 8203
imp 8204 89
imp 120 8205
all 8206
all 8207
spec 1299 5 1985
spec 8208 127 8209
spec 8200 142 8210
spec 8185 1 8211
mp 2006 8212 1985
mp 8167 1985 1985
intro 8214
intro 8215
mp 8169 8213 8216
intro 8217
dne 8218
= 1794 257
imp 8220 89
all 8221
imp 8222 89
imp 8223 1212
spec 8224 1 1985
+ 4364 1792
+ 4894 1794
= 8226 8227
imp 8228 89
all 8229
imp 8230 89
imp 8231 89
all 8232
imp 8233 89
imp 8234 1316
imp 1316 8234
imp 8236 89
imp 8235 8237
+ 1658 70
= 8239 1653
+ 1303 1
= 8241 912
+ 4382 1960
+ 4997 1962
= 8243 8244
imp 8245 89
all 8246
imp 8247 89
imp 8248 89
all 8249
imp 8250 89
= 1794 5
imp 8252 89
all 8253
imp 8254 89
imp 8251 8255
imp 8255 8251
imp 8257 89
imp 8256 8258
imp 8259 89
imp 8242 8260
+ 4364 1
= 8262 5
* 630 637
+ 8264 3313
+ 127 3315
= 8265 8266
imp 8267 89
all 8268
imp 8269 89
imp 8270 89
all 8271
imp 8272 89
imp 8273 2175
imp 2175 8273
imp 8275 89
imp 8274 8276
imp 8277 89
imp 8263 8278
all 8279
= 2816 3343
imp 8281 89
all 8282
imp 8283 89
imp 8284 89
all 8285
imp 8286 89
= 3315 5
imp 8288 89
all 8289
imp 8290 89
imp 8287 8291
imp 8291 8287
imp 8293 89
imp 8292 8294
imp 8295 89
imp 120 8296
all 8297
all 8298
spec 1299 317 1985
spec 8299 1658 8300
spec 8280 1653 8301
spec 8261 70 8302
+ 1303 163
= 8304 1
* 17 128
* 127 2150
= 8307 376
refl 8306
law 8309
subst 8308 128 142 1985 8310
+ 4730 1658
= 1 8307
= 8307 1
* 17 7567
* 127 2145
= 8316 1
+ 70 1658
+ 163 1303
+ 1 1303
= 8319 8320
refl 8318
law 8322
subst 8321 70 4730 4836 8323
* 127 8
+ 163 376
= 8325 8326
* 142 8
+ 257 259
= 8328 8329
all 8330
spec 74 17 1985
spec 8331 1 8332
spec 8327 127 8333
subst 8317 8318 8312 8324 8334
spec 7188 1 7189
subst 8308 128 7567 8336 8310
subst 8314 8315 8312 8335 8337
subst 8313 8306 8312 8338 8310
+ 1658 4730
= 8241 8320
spec 15 1658 1985
spec 8341 4730 8342
= 8304 8241
refl 8239
law 8345
subst 8344 70 4730 4836 8346
subst 8305 8340 8312 8343 8347
subst 8305 8312 8306 8339 8348
subst 8305 8306 1653 8311 8349
mp 8240 8303 8350
mp 8235 1985 1985
intro 8352
intro 8353
mp 8238 8351 8354
intro 8355
dne 8356
+ 4894 1792
+ 4364 1794
= 8358 8359
imp 8360 89
all 8361
imp 8362 89
imp 8363 89
all 8364
imp 8365 89
+ 4997 1960
= 8367 1963
imp 8368 89
all 8369
imp 8370 89
imp 8371 89
all 8372
imp 8373 89
= 1997 8244
imp 8375 89
all 8376
imp 8377 89
imp 8378 89
all 8379
imp 8380 89
imp 8374 8381
+ 127 3313
= 8383 3316
imp 8384 89
all 8385
imp 8386 89
imp 8387 89
all 8388
imp 8389 89
= 3324 8266
imp 8391 89
all 8392
imp 8393 89
imp 8394 89
all 8395
imp 8396 89
imp 8390 8397
all 8398
spec 279 317 1985
spec 8399 1653 8400
spec 8382 1658 8401
mp 8366 8402 1985
mp 8234 8357 8403
mp 1316 8225 8404
mp 1195 8219 8405
mp 8165 1985 8406
intro 8407
gen 8408
mp 2008 8158 8409
intro 8410
dne 8411
mp 7049 7050 8412
mp 1327 1985 8413
intro 8414
imp 7012 1195
imp 1195 7012
imp 8417 89
imp 8416 8418
= 2023 142
+ 630 259
= 7022 8421
imp 8422 89
all 8423
imp 8424 89
imp 8425 89
all 8426
imp 8427 89
imp 8428 1212
imp 1212 8428
imp 8430 89
imp 8429 8431
imp 8432 89
imp 8420 8433
+ 805 1236
= 8435 1249
imp 8436 89
all 8437
imp 8438 89
imp 8439 89
all 8440
imp 8441 89
imp 8442 1290
imp 1290 8442
imp 8444 89
imp 8443 8445
imp 8446 89
imp 2767 8447
all 8448
spec 8208 142 8209
spec 8449 127 8450
spec 8434 1 8451
mp 144 8452 1985
mp 8417 1985 1985
intro 8454
intro 8455
mp 8419 8453 8456
intro 8457
dne 8458
imp 8366 1316
imp 1316 8366
imp 8461 89
imp 8460 8462
+ 1653 70
= 8464 1658
+ 912 1
= 8466 1303
+ 4382 1962
= 8367 8468
imp 8469 89
all 8470
imp 8471 89
imp 8472 89
all 8473
imp 8474 89
imp 8475 8255
imp 8255 8475
imp 8477 89
imp 8476 8478
imp 8479 89
imp 8467 8480
+ 4894 1
= 8482 5
* 630 805
+ 8484 3313
= 8485 8266
imp 8486 89
all 8487
imp 8488 89
imp 8489 89
all 8490
imp 8491 89
imp 8492 2175
imp 2175 8492
imp 8494 89
imp 8493 8495
imp 8496 89
imp 8483 8497
all 8498
spec 8299 1653 8300
spec 8499 1658 8500
spec 8481 70 8501
+ 912 163
= 8503 1
* 17 143
* 127 593
= 8506 376
refl 8505
law 8508
subst 8507 143 127 1985 8509
+ 4730 1653
= 1 8506
= 8506 1
* 17 6602
* 127 3425
= 8515 1
+ 70 1653
+ 163 912
+ 1 912
= 8518 8519
refl 8517
law 8521
subst 8520 70 4730 4836 8522
spec 8327 142 8333
subst 8516 8517 8511 8523 8524
spec 2154 1 2155
subst 8507 143 6602 8526 8509
subst 8513 8514 8511 8525 8527
subst 8512 8505 8511 8528 8509
+ 1653 4730
= 8466 8519
spec 15 1653 1985
spec 8531 4730 8532
= 8503 8466
refl 8464
law 8535
subst 8534 70 4730 4836 8536
subst 8504 8530 8511 8533 8537
subst 8504 8511 8505 8529 8538
subst 8504 8505 1658 8510 8539
mp 8465 8502 8540
mp 8460 1985 1985
intro 8542
intro 8543
mp 8463 8541 8544
intro 8545
dne 8546
mp 8366 8547 1985
mp 1316 8225 8548
mp 1195 8459 8549
mp 7012 1985 8550
intro 8551
gen 8552
mp 146 1985 8553
intro 8554
dne 8555
mp 1327 1985 8556
intro 8557
mp 8153 8415 8558
intro 8559
dne 8560
intro 8561
intro 8562
gen 8563
gen 8564
gen 8565
gen 8566
gen 8567
mp 1334 8152 8568
intro 8569
+ 148 1239
= 1248 8571
imp 8572 89
all 8573
imp 8574 89
imp 8575 89
all 8576
imp 8577 89
imp 8578 1290
imp 1290 8578
imp 8580 89
imp 8579 8581
+ 2151 1304
= 6918 8583
imp 8584 89
all 8585
imp 8586 89
imp 8587 89
all 8588
imp 8589 89
imp 8590 4616
imp 4616 8590
imp 8592 89
imp 8591 8593
imp 8594 89
+ 1270 1794
= 6933 8596
imp 8597 89
all 8598
imp 8599 89
imp 8600 89
all 8601
imp 8602 89
imp 8603 1889
imp 1889 8603
imp 8605 89
imp 8604 8606
imp 8607 89
all 8608
spec 1285 127 1985
spec 8609 17 8610
spec 8595 1 8611
mp 8579 1985 1985
intro 8613
intro 8614
mp 8582 8612 8615
intro 8616
dne 8617
= 1 150
refl 25
law 8620
subst 8619 25 5 1985 8621
subst 6926 5 25 8622 1985
mp 8578 8618 8623
intro 8624
mp 1291 1985 8625
mp 8580 1985 1985
intro 8627
intro 8628
mp 8582 8612 8629
intro 8630
dne 8631
mp 1290 8632 1985
subst 6926 25 5 1985 8633
intro 8634
mp 1292 8626 8635
intro 8636
intro 8637
gen 8638
gen 8639
gen 8640
gen 8641
mp 1300 8570 8642
intro 8643
+ 0 259
= 268 8645
imp 8646 89
all 8647
imp 8648 89
imp 8649 89
all 8650
imp 8651 89
+ 17 1236
+ 0 1239
= 8653 8654
imp 8655 89
all 8656
imp 8657 89
imp 8658 89
all 8659
imp 8660 89
imp 8661 1290
spec 1233 17 1985
spec 8662 1 8663
+ 1270 257
+ 5968 259
= 8665 8666
imp 8667 89
all 8668
imp 8669 89
imp 8670 89
all 8671
imp 8672 89
+ 1238 1236
+ 17 0
+ 8675 1239
= 8674 8676
imp 8677 89
all 8678
imp 8679 89
imp 8680 89
all 8681
imp 8682 89
= 1421 8654
imp 8684 89
all 8685
imp 8686 89
imp 8687 89
all 8688
imp 8689 89
imp 8683 8690
+ 1235 1301
+ 1238 1304
= 8692 8693
imp 8694 89
all 8695
imp 8696 89
imp 8697 89
all 8698
imp 8699 89
imp 8700 7136
all 8701
+ 1235 1792
+ 1238 1794
= 8703 8704
imp 8705 89
all 8706
imp 8707 89
imp 8708 89
all 8709
imp 8710 89
+ 142 1792
= 8712 5813
imp 8713 89
all 8714
imp 8715 89
imp 8716 89
all 8717
imp 8718 89
imp 8711 8719
all 8720
all 8721
spec 1260 17 1985
spec 8722 1 8723
spec 8702 0 8724
spec 8691 5 8725
+ 142 127
+ 8727 1236
= 8728 1422
imp 8729 89
all 8730
imp 8731 89
imp 8732 89
all 8733
imp 8734 89
+ 5 0
= 1 8675
add0 5
law 8738
refl 8736
law 8740
subst 8737 8736 5 8739 8741
= 8653 5793
imp 8743 89
all 8744
imp 8745 89
imp 8746 89
all 8747
imp 8748 89
refl 8
law 8750
imp 1436 8749
+ 127 1301
= 8753 6919
imp 8754 89
all 8755
imp 8756 89
imp 8757 89
all 8758
imp 8759 89
= 5869 7129
imp 8761 89
all 8762
imp 8763 89
imp 8764 89
all 8765
imp 8766 89
imp 8760 8767
all 8768
spec 279 17 1985
spec 8769 5 8770
spec 8752 8 8771
mp 1278 8772 1985
subst 8749 8 8 8751 8773
subst 8735 5 8736 8742 8774
mp 8673 8726 8775
mp 8652 8664 8776
intro 8777
mp 1279 1985 8778
= 8665 269
imp 8780 89
all 8781
imp 8782 89
imp 8783 89
all 8784
imp 8785 89
+ 8727 1239
= 8653 8787
imp 8788 89
all 8789
imp 8790 89
imp 8791 89
all 8792
imp 8793 89
imp 8735 8794
spec 8769 8 8770
spec 8795 5 8796
+ 142 0
+ 8798 1239
= 8653 8799
imp 8800 89
all 8801
imp 8802 89
imp 8803 89
all 8804
imp 8805 89
imp 8690 8683
imp 7136 8700
all 8808
imp 8719 8711
all 8810
all 8811
spec 1265 17 1985
spec 8812 1 8813
spec 8809 0 8814
spec 8807 5 8815
imp 1290 8661
spec 1268 17 1985
spec 8817 1 8818
mp 1212 8819 1985
mp 8652 8816 8820
subst 8806 8 8 8751 8821
subst 8735 8736 5 8739 8822
mp 8786 8797 8823
intro 8824
mp 1280 8779 8825
intro 8826
gen 8827
gen 8828
gen 8829
mp 1286 8644 8830
intro 8831
= 258 8645
imp 8833 89
all 8834
imp 8835 89
imp 8836 89
all 8837
imp 8838 89
+ 17 5964
= 8840 1224
imp 8841 89
all 8842
imp 8843 89
spec 8837 0 1985
+ 5 5957
= 8846 4354
spec 8842 1 1985
= 8840 1
+ 0 163
= 1 8850
= 8850 1
+ 0 4730
spec 3 4730 1985
= 8850 2
refl 4354
law 8856
subst 8855 70 4730 4836 8857
subst 8852 8853 4730 8854 8858
subst 8851 4354 4730 8859 8857
subst 3025 4730 4354 8860 4836
subst 2812 70 5 1985 2814
subst 1528 70 4354 8861 8862
= 8840 25
refl 8846
law 8865
subst 8864 5957 0 5973 8866
subst 8849 8736 5 8739 8867
subst 8849 5 4354 8863 8868
mp 8847 8848 8869
intro 8870
mp 8844 8845 8871
intro 8872
mp 8839 1985 8873
intro 8874
gen 8875
mp 1194 1985 8876
intro 8877
dne 8878
intro 8879
gen 8880
gen 8881
mp 1269 8832 8882
intro 8883
+ 127 317
+ 8885 1301
+ 127 142
+ 8887 1304
= 8886 8888
imp 8889 89
all 8890
imp 8891 89
imp 8892 89
all 8893
imp 8894 89
+ 142 630
+ 8896 1792
+ 142 317
+ 8898 1794
= 8897 8899
imp 8900 89
all 8901
imp 8902 89
imp 8903 89
all 8904
imp 8905 89
+ 8885 5044
= 8907 8888
imp 8908 89
all 8909
imp 8910 89
spec 8904 5 1985
spec 8909 1 1985
= 8907 1
+ 17 1248
+ 127 7173
= 8916 1
+ 17 1249
+ 127 5801
= 8919 1
+ 5198 1238
+ 8887 1301
= 1 8922
= 8922 1
+ 1238 5198
+ 8887 952
= 8926 1
+ 5198 127
+ 17 8928
+ 952 1
+ 127 8930
+ 952 128
= 8931 8932
+ 142 8
+ 5 143
= 8934 8935
all 8936
spec 34 17 1985
spec 8937 5198 8938
spec 8933 127 8939
+ 127 5198
+ 17 8941
+ 142 952
+ 127 8943
= 8944 128
spec 7188 5198 7189
refl 8942
law 8947
subst 8945 8941 8928 8946 8948
+ 8887 1
+ 127 143
= 8950 8951
+ 2150 1
= 8953 8934
all 8954
spec 23 17 1985
spec 8955 127 8956
spec 8952 5198 8957
subst 8927 8942 8929 8949 8958
subst 8927 8929 8921 8940 8959
= 8922 8950
= 1304 7206
spec 66 317 1985
spec 8962 1 8963
refl 1240
law 8965
subst 8961 1239 5198 8964 8966
subst 8924 8925 8921 8960 8967
subst 8923 1240 8921 8968 8966
= 8919 128
= 5801 143
subst 8971 1239 5198 8964 7296
subst 7175 8941 8928 8946 8972
refl 8918
law 8974
subst 8970 1249 8928 8973 8975
subst 8920 8929 8921 8940 8976
subst 8920 8921 1240 8969 8977
= 8916 128
refl 8915
law 8980
subst 8979 1248 1249 1985 8981
subst 8917 8918 1240 8978 8982
+ 318 1235
= 1 8916
+ 318 142
+ 17 8986
+ 7180 1
+ 127 8988
+ 7180 128
= 8989 8990
spec 8937 318 8938
spec 8991 142 8992
+ 142 318
spec 2154 318 2155
= 7173 2023
spec 8962 5 8963
refl 1248
law 8998
subst 8996 1236 318 8997 8999
subst 7174 8994 8986 8995 9000
subst 8979 1248 8986 9001 8981
subst 8917 8987 8984 8993 9002
subst 8985 8915 8984 9003 8981
+ 1235 318
+ 8885 7180
= 9006 1
+ 17 8994
+ 317 7180
+ 127 9009
= 9010 128
refl 9008
law 9012
subst 9011 8994 8986 8995 9013
+ 8885 1
+ 127 2023
= 9015 9016
spec 8955 142 8956
spec 9017 318 9018
subst 9007 9008 8987 9014 9019
subst 9007 8987 8984 8993 9020
= 8907 9015
refl 1237
law 9023
subst 9022 1236 318 8997 9024
subst 8914 9005 8984 9021 9025
subst 8914 8984 8915 9004 9026
subst 8914 8915 1240 8983 9027
mp 1241 8913 9028
intro 9029
mp 8911 8912 9030
intro 9031
mp 8906 1985 9032
intro 9033
gen 9034
mp 1252 1985 9035
intro 9036
dne 9037
mp 8895 1985 9038
intro 9039
gen 9040
mp 1255 1985 9041
intro 9042
dne 9043
intro 9044
gen 9045
gen 9046
gen 9047
gen 9048
mp 1266 8884 9049
intro 9050
+ 317 1794
= 7083 9052
imp 9053 89
all 9054
imp 9055 89
imp 9056 89
all 9057
imp 9058 89
= 7173 7075
imp 9060 89
all 9061
imp 9062 89
spec 9057 5 1985
spec 9061 1 1985
= 8915 8918
+ 1 7173
+ 1 5801
= 9067 9068
= 7173 5801
imp 9069 9070
+ 1 7476
= 9072 13
= 7476 5
imp 9073 9074
all 9075
spec 46 1248 1985
spec 9076 1249 9077
spec 9071 17 9078
= 1 8919
subst 9080 8918 8921 8977 8975
subst 8924 8921 8918 9081 8968
subst 8914 1240 8918 9082 1985
= 1 8907
subst 9084 1237 8984 9026 9024
subst 8917 8984 1237 9085 9003
subst 8917 1237 8918 9083 9086
mp 9066 9079 9087
mp 1250 9065 9088
intro 9089
mp 9063 9064 9090
intro 9091
mp 9059 1985 9092
intro 9093
gen 9094
mp 1243 1985 9095
intro 9096
dne 9097
mp 7082 1985 9098
intro 9099
gen 9100
mp 1246 1985 9101
intro 9102
dne 9103
intro 9104
gen 9105
gen 9106
gen 9107
gen 9108
mp 1261 9051 9109
intro 9110
+ 127 161
= 259 9112
imp 9113 89
all 9114
imp 9115 89
= 259 161
imp 9117 89
all 9118
imp 9119 89
= 1239 2150
imp 9121 89
all 9122
imp 9123 89
= 1239 142
imp 9125 89
all 9126
imp 9127 89
imp 9124 9128
imp 4616 9129
= 1304 18
imp 9131 89
all 9132
imp 9133 89
= 1304 17
imp 9135 89
all 9136
imp 9137 89
imp 9134 9138
imp 1889 9139
all 9140
spec 1221 127 1985
spec 9141 17 9142
spec 9130 163 9143
= 163 163
spec 9118 5 1985
refl 163
law 9147
mp 9145 9146 9148
intro 9149
mp 9120 9144 9150
= 376 1223
spec 9114 1 1985
= 1 9112
refl 1223
law 9155
subst 9154 1223 1224 1985 9156
+ 0 257
= 1 9158
= 9158 1
+ 0 1073
spec 3 1073 1985
= 9158 2
refl 1224
law 9164
subst 9163 376 1073 5327 9165
subst 9160 9161 1073 9162 9166
subst 9159 1224 1073 9167 9165
subst 3630 1073 1224 9168 5327
subst 3630 1224 1223 9157 9169
mp 9152 9153 9170
intro 9171
mp 9116 9151 9172
mp 1446 1985 9173
intro 9174
gen 9175
mp 1227 1985 9176
intro 9177
dne 9178
mp 380 1985 9179
intro 9180
gen 9181
mp 1230 1985 9182
intro 9183
dne 9184
intro 9185
gen 9186
gen 9187
mp 1234 9111 9188
intro 9189
+ 5 17
= 376 9191
imp 9192 89
all 9193
imp 9194 89
= 259 18
imp 9196 89
all 9197
imp 9198 89
imp 9199 1290
imp 5402 9200
= 1239 18
imp 9202 89
all 9203
imp 9204 89
imp 9205 4616
imp 4982 9206
all 9207
spec 1216 17 1985
spec 9208 1 9209
spec 9201 5 9210
mp 1212 9211 1985
spec 6097 1 6098
subst 1290 8 13 9213 1985
mp 9195 9212 9214
intro 9215
intro 9216
gen 9217
gen 9218
gen 9219
mp 1222 9190 9220
intro 9221
= 259 1270
imp 9223 89
all 9224
+ 8727 1
= 9226 142
imp 9227 89
all 9228
imp 9229 89
spec 102 142 1985
subst 1889 0 17 6806 9231
intro 9232
= 128 0
imp 9234 89
all 9235
imp 9236 89
spec 1203 17 1985
+ 0 142
= 8950 9239
imp 9240 89
all 9241
imp 9242 89
+ 0 5
= 8953 9244
imp 9245 89
all 9246
imp 9247 89
= 143 0
imp 9249 89
all 9250
imp 9251 89
imp 9248 9252
+ 593 1
= 9254 18
imp 9255 89
all 9256
imp 9257 89
imp 9258 2027
all 9259
spec 181 17 1985
spec 9260 0 9261
spec 9253 127 9262
= 9226 9239
imp 9264 89
all 9265
imp 9266 89
= 8950 8727
imp 9268 89
all 9269
imp 9270 89
+ 8898 1
+ 317 142
= 9272 9273
imp 9274 89
all 9275
imp 9276 89
+ 9273 1
= 9278 5
imp 9279 89
all 9280
imp 9281 89
= 9272 5
imp 9283 89
all 9284
imp 9285 89
imp 9282 9286
imp 9277 9287
+ 0 127
+ 317 630
+ 9290 1
= 9291 17
imp 9292 89
all 9293
imp 9294 89
= 9291 5
imp 9296 89
all 9297
imp 9298 89
imp 123 9299
imp 9295 9300
all 9301
spec 140 1238 1985
spec 9302 1270 9303
spec 9288 9289 9304
= 1238 1270
= 8887 1
imp 9307 9286
spec 125 1238 1985
spec 9308 1270 9309
= 1 8727
spec 7188 17 7189
refl 1270
law 9313
subst 9311 1270 1238 9312 9314
mp 9306 9310 9315
mp 9271 9305 9316
= 143 9239
imp 9318 89
all 9319
imp 9320 89
= 9278 317
imp 9322 89
all 9323
imp 9324 89
imp 2031 9282
imp 9325 9326
+ 630 317
+ 9328 1
= 9329 17
imp 9330 89
all 9331
imp 9332 89
= 9329 5
imp 9334 89
all 9335
imp 9336 89
imp 123 9337
imp 9333 9338
all 9339
spec 140 1270 1985
spec 9340 127 9341
spec 9327 9289 9342
mp 9230 9343 1985
= 127 9289
= 142 1
imp 9346 2031
spec 125 127 1985
spec 9347 9289 9348
= 1 9239
spec 3 127 1985
refl 9289
law 9352
subst 9350 9289 127 9351 9353
mp 9345 9349 9354
mp 9321 9344 9355
mp 9267 9317 9356
mp 9243 9263 9357
mp 9237 9238 9358
mp 1359 9233 9359
intro 9360
= 6242 142
imp 9362 89
all 9363
imp 9364 89
= 9226 1236
imp 9366 89
all 9367
imp 9368 89
= 9278 5044
imp 9370 89
all 9371
imp 9372 89
+ 5044 1
= 9374 5
imp 9375 89
all 9376
imp 9377 89
imp 9378 9282
imp 9373 9379
spec 9340 259 9341
spec 9380 127 9381
= 1270 259
= 8727 1
imp 9384 9282
spec 125 1270 1985
spec 9385 259 9386
= 1 1236
refl 259
law 9389
subst 9388 259 1270 1985 9390
mp 9383 9387 9391
mp 9369 9382 9392
= 6025 142
imp 9394 89
all 9395
imp 9396 89
= 6242 3446
imp 9398 89
all 9399
imp 9400 89
= 9374 3140
imp 9402 89
all 9403
imp 9404 89
+ 3140 1
= 9406 5
imp 9407 89
all 9408
imp 9409 89
imp 9410 9378
imp 9405 9411
+ 3181 1
= 9413 17
imp 9414 89
all 9415
imp 9416 89
= 9413 5
imp 9418 89
all 9419
imp 9420 89
imp 123 9421
imp 9417 9422
all 9423
spec 140 259 1985
spec 9424 257 9425
spec 9412 127 9426
imp 2893 89
all 9428
imp 9429 89
imp 3563 89
all 9431
imp 9432 89
= 9374 1301
imp 9434 89
all 9435
imp 9436 89
imp 123 9437
imp 9433 9438
= 2085 637
imp 9440 89
all 9441
imp 9442 89
+ 7339 1
= 9444 1792
imp 9445 89
all 9446
imp 9447 89
imp 123 9448
imp 9443 9449
all 9450
= 2094 127
imp 9452 89
all 9453
imp 9454 89
+ 7480 1
= 9456 163
imp 9457 89
all 9458
imp 9459 89
imp 123 9460
imp 9455 9461
all 9462
all 9463
spec 172 142 1985
spec 9464 142 9465
spec 9451 1 9466
spec 9439 5 9467
spec 107 142 1985
mp 9430 9468 9469
imp 410 402
spec 221 5 1985
spec 9471 1 9472
mp 215 9473 1985
mp 219 9470 9474
mp 9401 9427 9475
= 257 127
= 3446 1
imp 9478 9410
spec 125 257 1985
spec 9479 127 9480
mp 9477 9481 1985
mp 9397 9476 9482
mp 9365 9393 9483
mp 9230 9361 9484
mp 5406 1985 9485
intro 9486
= 1304 142
imp 9488 89
all 9489
imp 9490 89
spec 9489 1 1985
= 5793 8727
+ 1 1301
= 9494 6602
= 1301 142
imp 9495 9496
+ 1 7339
= 9498 13
= 7339 5
imp 9499 9500
all 9501
spec 46 1239 1985
spec 9502 127 9503
spec 9497 142 9504
= 6918 1
+ 3446 1239
+ 3140 1301
= 9508 1
* 317 25
* 630 150
= 9511 1
= 9511 1304
refl 9510
law 9514
subst 9513 25 5 1985 9515
subst 9512 1236 8727 1985 9516
= 1 9511
* 630 128
+ 3140 1304
= 9519 9520
* 637 8
+ 1792 1794
= 9522 9523
all 9524
spec 74 317 1985
spec 9525 17 9526
spec 9521 1 9527
subst 9518 9510 9507 9528 9515
subst 9509 9510 8727 9517 9529
= 6918 9494
= 1 3140
refl 3446
law 9533
subst 9532 3446 142 1985 9534
refl 5793
law 9536
subst 9531 142 3446 9535 9537
subst 9506 9507 8727 9530 9538
mp 9493 9505 9539
mp 5403 9492 9540
intro 9541
mp 9491 1985 9542
intro 9543
gen 9544
mp 122 1985 9545
intro 9546
dne 9547
mp 5406 1985 9548
intro 9549
mp 215 9487 9550
intro 9551
dne 9552
mp 5406 1985 9553
intro 9554
gen 9555
mp 9225 1985 9556
intro 9557
dne 9558
mp 5402 1985 9559
intro 9560
gen 9561
mp 379 1985 9562
intro 9563
dne 9564
intro 9565
intro 9566
gen 9567
gen 9568
gen 9569
mp 1217 9222 9570
intro 9571
spec 229 1 1985
spec 228 0 9573
mp 1202 9574 1985
mp 112 9575 6705
intro 9576
gen 9577
mp 1204 9572 9578
intro 9579
= 5917 17
imp 9581 89
all 9582
imp 9583 89
= 128 163
imp 9585 89
all 9586
imp 9587 89
= 143 161
imp 9589 89
all 9590
imp 9591 89
= 162 5
imp 9593 89
all 9594
imp 9595 89
imp 9596 750
imp 9592 9597
spec 2034 70 2035
spec 9598 5 9599
= 143 257
imp 9601 89
all 9602
imp 9603 89
imp 367 9604
spec 397 17 1985
spec 9605 1 9606
mp 367 9607 6710
mp 9588 9600 9608
imp 3025 9596
spec 125 70 1985
spec 9610 5 9611
mp 1192 9612 1985
mp 9584 9609 9613
intro 9614
= 163 376
subst 9616 1 0 1985 2814
subst 3025 5957 0 5973 9617
subst 1528 70 0 9618 8862
mp 1379 1985 9619
intro 9620
mp 207 9615 9621
mp 132 1985 9622
intro 9623
gen 9624
mp 1194 1985 9625
intro 9626
dne 9627
intro 9628
intro 9629
gen 9630
gen 9631
mp 1199 9580 9632
intro 9633
imp 908 1130
all 9635
all 9636
imp 9637 1011
imp 9638 89
imp 9639 89
imp 297 9640
imp 9641 89
imp 9642 89
all 9643
imp 9644 89
imp 9645 89
all 9646
imp 9647 89
+ 805 904
= 184 9649
imp 9650 89
all 9651
imp 9652 89
imp 9653 1130
all 9654
all 9655
+ 630 676
s 9657
* 9658 5
s 9659
= 1155 9660
imp 9661 89
all 9662
imp 9663 89
* 1 9660
+ 9665 1153
= 17 9666
imp 9667 89
all 9668
imp 9669 89
imp 9670 89
imp 9664 9671
imp 9672 89
imp 9673 89
imp 9656 9674
imp 9675 89
imp 9676 89
imp 297 9677
imp 9678 89
imp 9679 89
all 9680
imp 9681 89
imp 9682 89
all 9683
imp 9684 89
imp 9648 9685
all 9686
imp 1186 9687
all 9688
imp 301 1042
all 9690
all 9691
imp 9692 983
imp 9693 89
imp 9694 89
imp 297 9695
imp 9696 89
imp 9697 89
all 9698
imp 9699 89
imp 9700 89
all 9701
imp 9702 89
+ 637 0
= 184 9704
imp 9705 89
all 9706
imp 9707 89
imp 9708 1042
all 9709
all 9710
s 1512
+ 9712 1
+ 317 0
s 9714
* 9715 5
s 9716
= 9713 9717
imp 9718 89
all 9719
imp 9720 89
* 1 9717
+ 9722 1512
= 17 9723
imp 9724 89
all 9725
imp 9726 89
imp 9727 89
imp 9721 9728
imp 9729 89
imp 9730 89
imp 9711 9731
imp 9732 89
imp 9733 89
imp 297 9734
imp 9735 89
imp 9736 89
all 9737
imp 9738 89
imp 9739 89
all 9740
imp 9741 89
imp 9703 9742
all 9743
ind 1186
+ 805 0
= 184 9746
imp 9747 89
all 9748
imp 9749 89
imp 9750 1130
all 9751
all 9752
+ 630 0
s 9754
* 9755 5
s 9756
= 780 9757
imp 9758 89
all 9759
imp 9760 89
* 1 9757
+ 9762 127
= 17 9763
imp 9764 89
all 9765
imp 9766 89
imp 9767 89
imp 9761 9768
imp 9769 89
imp 9770 89
imp 9753 9771
imp 9772 89
imp 9773 89
imp 297 9774
imp 9775 89
imp 9776 89
all 9777
imp 9778 89
imp 9779 89
all 9780
imp 9781 89
= 1 69
imp 301 1130
all 9784
all 9785
imp 9786 983
imp 9787 89
imp 9788 89
imp 297 9789
imp 9790 89
imp 9791 89
all 9792
imp 9793 89
imp 9794 89
all 9795
imp 9796 89
imp 9797 995
spec 997 127 1985
spec 9798 1 9799
mp 9703 9800 1985
subst 4541 1 51 9801 4553
spec 53 5 1985
subst 5512 51 1 9802 9803
refl 59
law 9805
subst 9783 59 5 9804 9806
imp 629 1130
all 9808
all 9809
= 2402 3106
imp 9811 89
all 9812
imp 9813 89
+ 3111 317
= 17 9815
imp 9816 89
all 9817
imp 9818 89
imp 9819 89
imp 9814 9820
imp 9821 89
imp 9822 89
imp 9810 9823
imp 9824 89
imp 9825 89
imp 297 9826
imp 9827 89
imp 9828 89
all 9829
imp 9830 89
imp 9831 89
all 9832
imp 9833 89
= 1 5968
add0 17
law 9836
refl 8675
law 9838
subst 9835 8675 17 9837 9839
subst 9834 17 8675 9840 1985
subst 9782 5 59 9807 9841
intro 9842
gen 9843
mp 9744 9745 9844
= 5 5198
imp 9846 89
imp 1959 9847
imp 9848 89
imp 9849 89
all 9850
= 184 2120
imp 9852 89
all 9853
imp 9854 89
imp 9855 1918
all 9856
all 9857
s 678
* 9859 5
s 9860
= 780 9861
imp 9862 89
all 9863
imp 9864 89
* 1 9861
+ 9866 127
= 17 9867
imp 9868 89
all 9869
imp 9870 89
imp 9871 89
imp 9865 9872
imp 9873 89
imp 9874 89
imp 9858 9875
imp 9876 89
imp 9877 89
imp 297 9878
imp 9879 89
imp 9880 89
all 9881
imp 9882 89
imp 9883 89
all 9884
imp 9885 89
imp 1761 3930
all 9887
all 9888
imp 9889 1780
imp 9890 89
imp 9891 89
imp 297 9892
imp 9893 89
imp 9894 89
all 9895
imp 9896 89
imp 9897 89
all 9898
imp 9899 89
= 5 7206
imp 9901 89
imp 9900 9902
imp 9903 89
imp 9904 89
all 9905
imp 9906 89
imp 9886 9907
imp 908 3930
all 9909
all 9910
imp 9911 1011
imp 9912 89
imp 9913 89
imp 297 9914
imp 9915 89
imp 9916 89
all 9917
imp 9918 89
imp 9919 89
all 9920
imp 9921 89
imp 1026 1853
all 9923
all 9924
imp 9925 1061
imp 9926 89
imp 9927 89
imp 297 9928
imp 9929 89
imp 9930 89
all 9931
imp 9932 89
imp 9933 89
all 9934
imp 9935 89
= 5 7199
imp 9937 89
imp 9936 9938
imp 9939 89
imp 9940 89
all 9941
imp 9942 89
imp 9922 9943
all 9944
spec 1083 142 1985
spec 9945 5 9946
spec 9908 1 9947
mp 9648 9948 1985
+ 838 2120
= 184 9950
imp 9951 89
all 9952
imp 9953 89
imp 9954 1918
all 9955
all 9956
+ 637 678
s 9958
* 9959 5
s 9960
= 2972 9961
imp 9962 89
all 9963
imp 9964 89
* 1 9961
+ 9966 2970
= 17 9967
imp 9968 89
all 9969
imp 9970 89
imp 9971 89
imp 9965 9972
imp 9973 89
imp 9974 89
imp 9957 9975
imp 9976 89
imp 9977 89
imp 297 9978
imp 9979 89
imp 9980 89
all 9981
imp 9982 89
imp 9983 89
all 9984
imp 9985 89
+ 1868 2526
= 184 9987
imp 9988 89
all 9989
imp 9990 89
imp 9991 3930
all 9992
all 9993
s 9649
* 9995 5
s 9996
= 780 9997
imp 9998 89
all 9999
imp 10000 89
* 1 9997
+ 10002 127
= 17 10003
imp 10004 89
all 10005
imp 10006 89
imp 10007 89
imp 10001 10008
imp 10009 89
imp 10010 89
imp 9994 10011
imp 10012 89
imp 10013 89
imp 297 10014
imp 10015 89
imp 10016 89
all 10017
imp 10018 89
imp 10019 89
all 10020
imp 10021 89
* 376 317
* 257 630
= 10024 1
* 127 5198
* 142 952
= 10027 259
subst 1380 5 5198 1985 2895
refl 10026
law 10030
subst 10028 5198 5 10029 10031
* 1 912
= 1 10027
= 10027 1
* 1073 317
spec 5320 317 5322
= 10024 7206
refl 10023
law 10039
subst 10038 376 1073 5327 10040
= 1 10024
spec 5333 317 5334
subst 10042 10023 10026 10043 10040
subst 10035 10023 10036 10041 10044
subst 10035 10036 10033 10037 10045
subst 10034 10026 10033 10046 10031
subst 10025 10036 10033 10037 10041
subst 10025 10033 10026 10047 10048
subst 10025 10026 163 10032 10049
imp 629 3930
all 10051
all 10052
* 3603 838
s 10054
+ 10055 1
= 10056 3106
imp 10057 89
all 10058
imp 10059 89
+ 3111 10054
= 17 10061
imp 10062 89
all 10063
imp 10064 89
imp 10065 89
imp 10060 10066
imp 10067 89
imp 10068 89
imp 10053 10069
imp 10070 89
imp 10071 89
imp 297 10072
imp 10073 89
imp 10074 89
all 10075
imp 10076 89
imp 10077 89
all 10078
imp 10079 89
s 148
+ 142 183
+ 317 127
s 10083
= 10084 1
+ 51 1235
+ 317 421
= 1 10087
= 10087 1
+ 51 17
+ 142 10090
+ 51 127
+ 317 10092
= 10093 1
+ 51 148
+ 51 10083
= 10096 354
spec 2154 17 2155
refl 10095
law 10099
subst 10097 148 1235 10098 10100
+ 317 354
+ 51 2023
= 10102 10103
spec 7524 51 7525
spec 10104 17 10105
subst 10094 10095 10086 10101 10106
= 10087 2023
= 421 1
+ 17 51
spec 7568 51 7569
+ 127 51
= 1 10112
= 10112 1
s 8675
s 5968
= 10116 208
refl 10115
law 10118
subst 10117 8675 17 9837 10119
addS 17 0
law 10121
subst 10114 10115 183 10120 10122
refl 10110
law 10124
subst 10113 10110 183 10123 10125
subst 10109 10110 10090 10111 10126
refl 10082
law 10128
subst 10108 183 10090 10127 10129
subst 10089 10091 10086 10107 10130
subst 10088 10082 10086 10131 10129
+ 1235 51
+ 8885 51
= 10134 1
+ 51 142
+ 17 10136
+ 127 354
+ 51 128
= 10138 10139
spec 8937 51 8938
spec 10140 142 10141
+ 142 51
+ 17 10143
+ 317 51
+ 127 10145
= 10146 128
spec 2154 51 2155
refl 10144
law 10149
subst 10147 10143 10136 10148 10150
spec 9017 51 9018
subst 10135 10144 10137 10151 10152
subst 10135 10137 10086 10142 10153
s 1235
= 1 10134
+ 1235 0
s 10157
+ 8885 0
s 10159
= 10160 208
add0 1235
law 10162
refl 10158
law 10164
subst 10161 10157 1235 10163 10165
addS 1235 0
law 10167
subst 10135 10158 10155 10166 10168
refl 10133
law 10170
subst 10156 10133 10155 10169 10171
= 10084 208
refl 10081
law 10174
subst 10173 148 1235 10098 10175
subst 10085 10155 10133 10172 10176
subst 10085 10133 10086 10154 10177
subst 10085 10086 10082 10132 10178
+ 838 637
= 184 10180
imp 10181 89
all 10182
imp 10183 89
imp 10184 1918
all 10185
all 10186
+ 637 317
s 10188
* 10189 5
s 10190
= 3142 10191
imp 10192 89
all 10193
imp 10194 89
* 1 10191
+ 10196 3140
= 17 10197
imp 10198 89
all 10199
imp 10200 89
imp 10201 89
imp 10195 10202
imp 10203 89
imp 10204 89
imp 10187 10205
imp 10206 89
imp 10207 89
imp 297 10208
imp 10209 89
imp 10210 89
all 10211
imp 10212 89
imp 10213 89
all 10214
imp 10215 89
imp 4161 3930
all 10217
all 10218
= 780 4167
imp 10220 89
all 10221
imp 10222 89
+ 4172 127
= 17 10224
imp 10225 89
all 10226
imp 10227 89
imp 10228 89
imp 10223 10229
imp 10230 89
imp 10231 89
imp 10219 10232
imp 10233 89
imp 10234 89
imp 297 10235
imp 10236 89
imp 10237 89
all 10238
imp 10239 89
imp 10240 89
all 10241
imp 10242 89
s 4157
= 184 10244
imp 10245 89
all 10246
imp 10247 89
imp 10248 3930
all 10249
all 10250
s 7645
+ 10252 1
s 4165
* 10254 5
s 10255
= 10253 10256
imp 10257 89
all 10258
imp 10259 89
* 1 10256
+ 10261 7645
= 17 10262
imp 10263 89
all 10264
imp 10265 89
imp 10266 89
imp 10260 10267
imp 10268 89
imp 10269 89
imp 10251 10270
imp 10271 89
imp 10272 89
imp 297 10273
imp 10274 89
imp 10275 89
all 10276
imp 10277 89
imp 10278 89
all 10279
imp 10280 89
imp 10243 10281
imp 908 1853
all 10283
all 10284
* 127 1868
s 10286
+ 10287 1
= 10288 917
imp 10289 89
all 10290
imp 10291 89
+ 922 10286
= 17 10293
imp 10294 89
all 10295
imp 10296 89
imp 10297 89
imp 10292 10298
imp 10299 89
imp 10300 89
imp 10285 10301
imp 10302 89
imp 10303 89
imp 297 10304
imp 10305 89
imp 10306 89
all 10307
imp 10308 89
imp 10309 89
all 10310
imp 10311 89
imp 1867 10312
all 10313
spec 945 317 1985
spec 10314 148 10315
spec 10282 376 10316
imp 10219 4181
imp 10318 89
imp 10319 89
imp 297 10320
imp 10321 89
imp 10322 89
all 10323
imp 10324 89
imp 10325 89
all 10326
imp 10327 89
imp 9900 10328
spec 10329 1 1985
mp 1959 10330 1985
mp 10216 10317 10331
subst 10080 10081 10082 10179 10332
subst 10022 10023 163 10050 10333
intro 10334
mp 9846 1985 1985
intro 10336
intro 10337
mp 9848 1985 10338
intro 10339
dne 10340
mp 9846 10335 10341
intro 10342
mp 1959 1985 1985
intro 10344
intro 10345
mp 9848 1985 10346
intro 10347
dne 10348
mp 1959 10343 10349
intro 10350
mp 9849 10351 1985
mp 9986 1985 10352
intro 10353
gen 10354
mp 9851 9949 10355
intro 10356
dne 10357
intro 10358
gen 10359
intro 10360
gen 10361
mp 9689 9845 10362
intro 10363
gen 10364
gen 10365
gen 10366
mp 1191 9634 10367
intro 10368
imp 9855 1042
all 10370
all 10371
= 677 9861
imp 10373 89
all 10374
imp 10375 89
+ 9866 142
= 17 10377
imp 10378 89
all 10379
imp 10380 89
imp 10381 89
imp 10376 10382
imp 10383 89
imp 10384 89
imp 10372 10385
imp 10386 89
imp 10387 89
imp 297 10388
imp 10389 89
imp 10390 89
all 10391
imp 10392 89
imp 10393 89
all 10394
imp 10395 89
imp 10372 9875
imp 10397 89
imp 10398 89
imp 297 10399
imp 10400 89
imp 10401 89
all 10402
imp 10403 89
imp 10404 89
all 10405
imp 10406 89
imp 10407 119
imp 10396 10408
all 10409
all 10410
imp 1112 10411
all 10412
imp 301 888
all 10414
all 10415
= 677 284
imp 10417 89
all 10418
imp 10419 89
+ 289 142
= 17 10421
imp 10422 89
all 10423
imp 10424 89
imp 10425 89
imp 10420 10426
imp 10427 89
imp 10428 89
imp 10416 10429
imp 10430 89
imp 10431 89
imp 297 10432
imp 10433 89
imp 10434 89
all 10435
imp 10436 89
imp 10437 89
all 10438
imp 10439 89
imp 10416 983
imp 10441 89
imp 10442 89
imp 297 10443
imp 10444 89
imp 10445 89
all 10446
imp 10447 89
imp 10448 89
all 10449
imp 10450 89
imp 10451 119
imp 10440 10452
all 10453
all 10454
ind 1112
imp 9703 995
spec 997 17 1985
spec 10457 1 10458
mp 10451 10459 1985
subst 4541 1 51 10460 4553
spec 10457 5 10458
mp 10440 10462 1985
subst 1528 51 1 10461 10463
intro 10464
intro 10465
gen 10466
gen 10467
mp 10455 10456 10468
= 17 5224
imp 10470 89
imp 1791 10471
imp 10472 89
imp 10473 89
all 10474
= 184 2526
imp 10476 89
all 10477
imp 10478 89
imp 10479 1130
all 10480
all 10481
s 904
* 10483 5
s 10484
= 780 10485
imp 10486 89
all 10487
imp 10488 89
* 1 10485
+ 10490 127
= 17 10491
imp 10492 89
all 10493
imp 10494 89
imp 10495 89
imp 10489 10496
imp 10497 89
imp 10498 89
imp 10482 10499
imp 10500 89
imp 10501 89
imp 297 10502
imp 10503 89
imp 10504 89
all 10505
imp 10506 89
imp 10507 89
all 10508
imp 10509 89
imp 3895 9847
imp 10511 89
imp 10512 89
all 10513
imp 10514 89
imp 10510 10515
imp 908 1918
all 10517
all 10518
imp 10519 1011
imp 10520 89
imp 10521 89
imp 297 10522
imp 10523 89
imp 10524 89
all 10525
imp 10526 89
imp 10527 89
all 10528
imp 10529 89
imp 3944 9902
imp 10531 89
imp 10532 89
all 10533
imp 10534 89
imp 10530 10535
all 10536
spec 1083 127 1985
spec 10537 17 10538
spec 10516 5 10539
mp 10396 10540 1985
= 17 5198
imp 10542 89
imp 3895 10543
imp 10544 89
imp 10545 89
all 10546
= 677 10485
imp 10548 89
all 10549
imp 10550 89
+ 10490 142
= 17 10552
imp 10553 89
all 10554
imp 10555 89
imp 10556 89
imp 10551 10557
imp 10558 89
imp 10559 89
imp 10482 10560
imp 10561 89
imp 10562 89
imp 297 10563
imp 10564 89
imp 10565 89
all 10566
imp 10567 89
imp 10568 89
all 10569
imp 10570 89
= 184 2973
imp 10572 89
all 10573
imp 10574 89
imp 10575 1918
all 10576
all 10577
s 2120
* 10579 5
s 10580
= 780 10581
imp 10582 89
all 10583
imp 10584 89
* 1 10581
+ 10586 127
= 17 10587
imp 10588 89
all 10589
imp 10590 89
imp 10591 89
imp 10585 10592
imp 10593 89
imp 10594 89
imp 10578 10595
imp 10596 89
imp 10597 89
imp 297 10598
imp 10599 89
imp 10600 89
all 10601
imp 10602 89
imp 10603 89
all 10604
imp 10605 89
imp 3993 2542
imp 10607 89
imp 10608 89
imp 297 10609
imp 10610 89
imp 10611 89
all 10612
imp 10613 89
imp 10614 89
all 10615
imp 10616 89
imp 10617 9902
imp 10618 89
imp 10619 89
all 10620
imp 10621 89
imp 10606 10622
spec 9945 127 9946
spec 10623 5 10624
mp 10571 10625 1985
= 7180 1
mp 10542 1985 1985
intro 10628
intro 10629
mp 10544 1985 10630
intro 10631
dne 10632
subst 1360 17 5198 10633 3383
= 7180 7206
= 677 2404
imp 10636 89
all 10637
imp 10638 89
+ 2409 142
= 17 10640
imp 10641 89
all 10642
imp 10643 89
imp 10644 89
imp 10639 10645
imp 10646 89
imp 10647 89
imp 3871 10648
imp 10649 89
imp 10650 89
imp 297 10651
imp 10652 89
imp 10653 89
all 10654
imp 10655 89
imp 10656 89
all 10657
imp 10658 89
= 2402 2528
imp 10660 89
all 10661
imp 10662 89
+ 2533 317
= 17 10664
imp 10665 89
all 10666
imp 10667 89
imp 10668 89
imp 10663 10669
imp 10670 89
imp 10671 89
imp 3993 10672
imp 10673 89
imp 10674 89
imp 297 10675
imp 10676 89
imp 10677 89
all 10678
imp 10679 89
imp 10680 89
all 10681
imp 10682 89
imp 10617 1528
imp 10683 10684
imp 4044 3648
imp 10686 89
imp 10687 89
imp 297 10688
imp 10689 89
imp 10690 89
all 10691
imp 10692 89
imp 10693 89
all 10694
imp 10695 89
imp 4079 119
imp 10696 10697
all 10698
spec 10699 5 1985
spec 10685 1 10700
= 127 318
imp 10702 89
imp 10659 10703
mp 10659 1985 1985
intro 10705
intro 10706
mp 10704 1985 10707
intro 10708
dne 10709
mp 10659 10701 10710
mp 10544 1985 4323
intro 10712
dne 10713
mp 3895 10711 10714
refl 318
law 10716
subst 10635 5 1 10715 10717
subst 10627 5198 17 10634 10718
mp 10702 1985 1985
intro 10720
intro 10721
mp 10704 1985 10722
intro 10723
dne 10724
subst 9346 318 17 10719 10725
mp 1971 1985 10726
intro 10727
gen 10728
mp 10547 10626 10729
intro 10730
dne 10731
mp 37 1985 10732
intro 10733
gen 10734
mp 10475 10541 10735
intro 10736
dne 10737
intro 10738
intro 10739
gen 10740
gen 10741
intro 10742
gen 10743
mp 10413 10469 10744
gen 10745
mp 1114 10369 10746
intro 10747
imp 10475 89
= 127 5198
imp 10750 89
imp 3895 10751
imp 10752 89
imp 10753 89
all 10754
imp 10755 89
* 678 17
s 10757
= 7 10758
imp 10759 89
all 10760
imp 10761 89
* 1 10758
+ 10763 5
= 127 10764
imp 10765 89
all 10766
imp 10767 89
imp 10768 89
imp 10762 10769
imp 10770 89
imp 10771 89
all 10772
= 317 309
imp 10774 89
all 10775
imp 10776 89
imp 10777 89
imp 307 10778
imp 10779 89
imp 10780 89
all 10781
imp 10782 89
all 10783
spec 458 5 1985
spec 10784 1 10785
spec 456 127 10786
= 142 7206
imp 10788 89
imp 10617 10789
imp 10790 89
imp 10791 89
all 10792
imp 10793 89
spec 10792 1 1985
= 142 290
imp 10796 89
all 10797
imp 10798 89
imp 10799 89
imp 288 10800
imp 10801 89
= 630 309
imp 10803 89
all 10804
imp 10805 89
imp 10806 89
imp 307 10807
imp 10808 89
= 630 1122
imp 10810 89
all 10811
imp 10812 89
imp 10813 89
imp 1121 10814
imp 10815 89
imp 10809 10816
imp 1761 10817
all 10818
all 10819
= 184 1766
imp 10821 89
all 10822
imp 10823 89
+ 1771 17
= 142 10825
imp 10826 89
all 10827
imp 10828 89
imp 10829 89
imp 10824 10830
imp 10831 89
imp 10832 89
imp 10820 10833
imp 10834 89
imp 10835 89
imp 10802 10836
imp 10837 89
imp 10838 89
all 10839
imp 10840 89
spec 3893 17 1985
* 51 17
s 10843
= 282 10844
imp 10845 89
all 10846
imp 10847 89
* 1 10844
+ 10849 51
= 127 10850
imp 10851 89
all 10852
imp 10853 89
imp 10854 89
imp 10848 10855
imp 10856 89
* 321 142
s 10858
= 1029 10859
imp 10860 89
all 10861
imp 10862 89
* 1 10859
+ 10864 1027
= 317 10865
imp 10866 89
all 10867
imp 10868 89
imp 10869 89
imp 10863 10870
imp 10871 89
imp 862 10872
imp 1026 10873
all 10874
all 10875
imp 10876 10772
imp 10877 89
imp 10878 89
imp 10857 10879
imp 10880 89
spec 10839 5 1985
mp 10857 1985 1985
= 780 2526
imp 10884 89
all 10885
imp 10886 89
= 7 502
imp 10888 89
all 10889
imp 10890 89
* 1 502
+ 10892 5
= 630 10893
imp 10894 89
all 10895
imp 10896 89
imp 10897 89
imp 10891 10898
imp 10899 89
s 421
* 10901 317
s 10902
= 1117 10903
imp 10904 89
all 10905
imp 10906 89
* 1 10903
+ 10908 1115
= 630 10909
imp 10910 89
all 10911
imp 10912 89
imp 10913 89
imp 10907 10914
imp 10915 89
imp 10900 10916
imp 10887 10917
* 321 630
s 10919
= 1905 10920
imp 10921 89
all 10922
imp 10923 89
* 1 10920
+ 10925 1903
= 637 10926
imp 10927 89
all 10928
imp 10929 89
imp 10930 89
imp 10924 10931
imp 10932 89
imp 646 10933
imp 10575 10934
all 10935
spec 10936 5 1985
spec 10918 1 10937
spec 2104 904 2113
mp 1026 10939 1985
spec 117 630 1985
mp 3478 10940 10941
mp 9855 10938 10942
mp 862 10943 1985
intro 10944
intro 10945
gen 10946
gen 10947
mp 10876 1985 10948
mp 10771 10949 1985
intro 10950
mp 10878 10883 10951
intro 10952
mp 10881 10882 10953
intro 10954
mp 10841 10842 10955
intro 10956
mp 3895 1985 10957
* 9859 17
s 10959
= 954 10960
imp 10961 89
all 10962
imp 10963 89
* 1 10960
+ 10965 952
= 127 10966
imp 10967 89
all 10968
imp 10969 89
imp 10970 89
imp 10964 10971
imp 10972 89
= 677 10960
imp 10974 89
all 10975
imp 10976 89
+ 10965 142
= 127 10978
imp 10979 89
all 10980
imp 10981 89
imp 10982 89
imp 10977 10983
imp 10984 89
* 10483 127
s 10986
= 2402 10987
imp 10988 89
all 10989
imp 10990 89
* 1 10987
+ 10992 317
= 142 10993
imp 10994 89
all 10995
imp 10996 89
imp 10997 89
imp 10991 10998
imp 10999 89
= 7 10987
imp 11001 89
all 11002
imp 11003 89
+ 10992 5
= 142 11005
imp 11006 89
all 11007
imp 11008 89
imp 11009 89
imp 11004 11010
imp 11011 89
imp 11012 9346
imp 11000 11013
* 10579 142
s 11015
= 184 11016
imp 11017 89
all 11018
imp 11019 89
* 1 11016
+ 11021 17
= 317 11022
imp 11023 89
all 11024
imp 11025 89
imp 11026 89
imp 11020 11027
imp 11028 89
= 7 11016
imp 11030 89
all 11031
imp 11032 89
+ 11021 5
= 317 11034
imp 11035 89
all 11036
imp 11037 89
imp 11038 89
imp 11033 11039
imp 11040 89
imp 11041 119
imp 11029 11042
all 11043
= 184 502
imp 11045 89
all 11046
imp 11047 89
+ 10892 17
= 630 11049
imp 11050 89
all 11051
imp 11052 89
imp 11053 89
imp 11048 11054
imp 11055 89
imp 10900 119
imp 11056 11057
all 11058
all 11059
= 637 580
imp 11061 89
all 11062
imp 11063 89
imp 11064 89
imp 578 11065
imp 11066 89
= 637 732
imp 11068 89
all 11069
imp 11070 89
imp 11071 89
imp 731 11072
imp 11073 89
imp 11074 119
imp 11067 11075
all 11076
all 11077
all 11078
spec 745 17 1985
spec 11079 5 11080
spec 11060 676 11081
spec 11044 127 11082
spec 11014 5198 11083
mp 10985 11084 1985
= 2402 678
imp 11086 89
all 11087
imp 11088 89
= 2115 904
imp 11090 89
all 11091
imp 11092 89
* 904 127
s 11094
= 7 11095
imp 11096 89
all 11097
imp 11098 89
* 1 11095
+ 11100 5
= 142 11101
imp 11102 89
all 11103
imp 11104 89
imp 11105 89
imp 11099 11106
imp 11107 89
= 875 10987
imp 11109 89
all 11110
imp 11111 89
+ 10992 873
= 142 11113
imp 11114 89
all 11115
imp 11116 89
imp 11117 89
imp 11112 11118
imp 11119 89
imp 11108 11120
imp 11093 11121
imp 9855 10873
all 11123
spec 11124 142 1985
spec 11122 1 11125
spec 107 676 1985
mp 11089 11126 11127
mp 10771 11128 1985
mp 10973 11085 11129
mp 10750 10958 11130
intro 11131
mp 10753 10795 11132
intro 11133
mp 10794 1985 11134
intro 11135
gen 11136
mp 10773 10787 11137
intro 11138
dne 11139
intro 11140
mp 1010 1985 1985
intro 11142
intro 11143
mp 1012 1985 11144
intro 11145
dne 11146
mp 1010 11141 11147
intro 11148
mp 911 1985 1985
intro 11150
intro 11151
mp 1012 1985 11152
intro 11153
dne 11154
mp 911 11149 11155
intro 11156
mp 1013 1985 1985
intro 11158
intro 11159
mp 1015 1985 11160
intro 11161
dne 11162
mp 1013 11157 11163
intro 11164
mp 297 1985 1985
intro 11166
intro 11167
mp 1015 1985 11168
intro 11169
dne 11170
mp 297 11165 11171
intro 11172
mp 1016 11173 1985
mp 10756 1985 11174
intro 11175
gen 11176
mp 1018 1985 11177
intro 11178
dne 11179
mp 10749 1985 11180
intro 11181
gen 11182
mp 1021 1985 11183
intro 11184
dne 11185
intro 11186
gen 11187
gen 11188
gen 11189
mp 1084 10748 11190
intro 11191
= 5 51
= 17 51
= 677 10844
imp 11195 89
all 11196
imp 11197 89
+ 10849 142
= 127 11199
imp 11200 89
all 11201
imp 11202 89
imp 11203 89
imp 11198 11204
imp 11205 89
= 7 10844
imp 11207 89
all 11208
imp 11209 89
+ 10849 5
= 127 11211
imp 11212 89
all 11213
imp 11214 89
imp 11215 89
imp 11210 11216
imp 11217 89
imp 11218 3362
imp 11206 11219
* 51 127
s 11221
= 184 11222
imp 11223 89
all 11224
imp 11225 89
* 1 11222
+ 11227 17
= 142 11228
imp 11229 89
all 11230
imp 11231 89
imp 11232 89
imp 11226 11233
imp 11234 89
= 7 11222
imp 11236 89
all 11237
imp 11238 89
+ 11227 5
= 142 11240
imp 11241 89
all 11242
imp 11243 89
imp 11244 89
imp 11239 11245
imp 11246 89
imp 11247 119
imp 11235 11248
all 11249
= 630 580
imp 11251 89
all 11252
imp 11253 89
imp 11254 89
imp 578 11255
imp 11256 89
= 630 732
imp 11258 89
all 11259
imp 11260 89
imp 11261 89
imp 731 11262
imp 11263 89
imp 11264 119
imp 11257 11265
all 11266
all 11267
all 11268
spec 745 5 1985
spec 11269 1 11270
spec 743 0 11271
spec 11250 17 11272
spec 11220 51 11273
mp 982 11274 1985
mp 297 11275 1985
intro 11276
mp 982 1985 1985
intro 11278
intro 11279
mp 984 1985 11280
intro 11281
dne 11282
mp 982 11277 11283
intro 11284
mp 970 1985 1985
intro 11286
intro 11287
mp 984 1985 11288
intro 11289
dne 11290
mp 970 11285 11291
intro 11292
mp 985 1985 1985
intro 11294
intro 11295
mp 987 1985 11296
intro 11297
dne 11298
mp 985 11293 11299
intro 11300
mp 987 1985 11168
intro 11302
dne 11303
mp 297 11301 11304
intro 11305
mp 988 11306 1985
mp 11194 1985 11307
intro 11308
gen 11309
mp 990 1985 11310
intro 11311
dne 11312
mp 11193 1985 11313
intro 11314
gen 11315
mp 993 1985 11316
intro 11317
dne 11318
intro 11319
gen 11320
gen 11321
mp 998 11192 11322
intro 11323
imp 1022 89
all 11325
imp 11326 89
imp 949 11327
all 11328
imp 994 89
all 11330
imp 11331 89
ind 949
spec 11330 51 1985
spec 352 1 1985
mp 352 11334 11335
intro 11336
mp 11332 11333 11337
imp 10407 89
all 11339
imp 11340 89
spec 11339 4730 1985
s 4619
+ 11343 1
= 11344 9861
imp 11345 89
all 11346
imp 11347 89
+ 9866 4619
= 17 11349
imp 11350 89
all 11351
imp 11352 89
imp 11353 89
imp 11348 11354
imp 11355 89
imp 11356 89
imp 10372 11357
imp 11358 89
imp 11359 89
imp 297 11360
imp 11361 89
imp 11362 89
all 11363
imp 11364 89
imp 11365 89
all 11366
imp 11367 89
imp 1072 11368
s 4647
+ 11370 1
= 11371 917
imp 11372 89
all 11373
imp 11374 89
+ 922 4647
= 17 11376
imp 11377 89
all 11378
imp 11379 89
imp 11380 89
imp 11375 11381
imp 11382 89
imp 11383 89
imp 9637 11384
imp 11385 89
imp 11386 89
imp 297 11387
imp 11388 89
imp 11389 89
all 11390
imp 11391 89
imp 11392 89
all 11393
imp 11394 89
imp 1144 11395
all 11396
spec 945 17 1985
spec 11397 5 11398
spec 11369 1 11399
mp 903 11400 1985
mp 942 11342 11401
intro 11402
mp 11341 1985 11403
intro 11404
gen 11405
mp 948 1985 11406
intro 11407
dne 11408
intro 11409
gen 11410
mp 11329 11338 11411
gen 11412
mp 951 11324 11413
intro 11414
s 4894
+ 11416 1
= 11417 9861
imp 11418 89
all 11419
imp 11420 89
+ 9866 4894
= 17 11422
imp 11423 89
all 11424
imp 11425 89
imp 11426 89
imp 11421 11427
imp 11428 89
imp 11429 89
imp 10372 11430
imp 11431 89
imp 11432 89
imp 297 11433
imp 11434 89
imp 11435 89
all 11436
imp 11437 89
imp 11438 89
all 11439
imp 11440 89
s 4997
+ 11442 1
= 11443 10485
imp 11444 89
all 11445
imp 11446 89
+ 10490 4997
= 17 11448
imp 11449 89
all 11450
imp 11451 89
imp 11452 89
imp 11447 11453
imp 11454 89
imp 11455 89
imp 10482 11456
imp 11457 89
imp 11458 89
imp 297 11459
imp 11460 89
imp 11461 89
all 11462
imp 11463 89
imp 11464 89
all 11465
imp 11466 89
= 7 499
imp 11468 89
all 11469
imp 11470 89
* 1 499
+ 11472 5
= 630 11473
imp 11474 89
all 11475
imp 11476 89
imp 11477 89
imp 11471 11478
imp 11479 89
imp 11480 316
imp 10479 11481
all 11482
all 11483
imp 11484 89
imp 11455 11485
imp 11486 89
imp 11487 89
all 11488
imp 11489 89
imp 11490 89
all 11491
imp 646 316
imp 10575 11493
all 11494
all 11495
imp 11496 89
imp 10594 11497
imp 11498 89
imp 11499 89
all 11500
imp 11501 89
imp 11502 89
all 11503
imp 11504 89
= 838 807
imp 11506 89
all 11507
imp 11508 89
imp 11509 89
imp 804 11510
imp 11511 89
imp 11512 316
imp 798 11513
all 11514
all 11515
imp 11516 89
imp 794 11517
imp 11518 89
imp 11519 89
all 11520
imp 11521 89
imp 11522 89
all 11523
imp 11524 89
all 11525
all 11526
spec 830 5 1985
spec 11527 1 11528
spec 828 421 11529
spec 11505 1653 11530
s 8484
+ 11532 1
= 11533 10581
imp 11534 89
all 11535
imp 11536 89
+ 10586 8484
= 17 11538
imp 11539 89
all 11540
imp 11541 89
imp 11542 89
imp 11537 11543
imp 11544 89
imp 11545 89
imp 10578 11546
imp 11547 89
imp 11548 89
imp 297 11549
imp 11550 89
imp 11551 89
all 11552
imp 11553 89
imp 11554 89
all 11555
imp 11556 89
= 184 2441
imp 11558 89
all 11559
imp 11560 89
imp 11561 3930
all 11562
all 11563
* 637 838
s 11565
+ 11566 1
s 2526
* 11568 5
s 11569
= 11567 11570
imp 11571 89
all 11572
imp 11573 89
* 1 11570
+ 11575 11565
= 17 11576
imp 11577 89
all 11578
imp 11579 89
imp 11580 89
imp 11574 11581
imp 11582 89
imp 11583 89
imp 11564 11584
imp 11585 89
imp 11586 89
imp 297 11587
imp 11588 89
imp 11589 89
all 11590
imp 11591 89
imp 11592 89
all 11593
imp 11594 89
= 127 290
imp 11596 89
all 11597
imp 11598 89
imp 11599 89
imp 288 11600
imp 11601 89
= 317 1910
imp 11603 89
all 11604
imp 11605 89
imp 11606 89
imp 1909 11607
imp 11608 89
imp 10780 11609
imp 10575 11610
all 11611
all 11612
= 127 11538
imp 11614 89
all 11615
imp 11616 89
imp 11617 89
imp 11537 11618
imp 11619 89
imp 11620 89
imp 11613 11621
imp 11622 89
imp 11623 89
imp 11602 11624
imp 11625 89
imp 11626 89
all 11627
imp 11628 89
spec 11593 5 1985
spec 11627 1 1985
= 282 11222
imp 11632 89
all 11633
imp 11634 89
+ 11227 51
= 142 11636
imp 11637 89
all 11638
imp 11639 89
imp 11640 89
imp 11635 11641
imp 11642 89
= 354 904
imp 11644 89
all 11645
imp 11646 89
= 354 2120
imp 11648 89
all 11649
imp 11650 89
* 51 142
s 11652
= 7 11653
imp 11654 89
all 11655
imp 11656 89
* 1 11653
+ 11658 5
= 317 11659
imp 11660 89
all 11661
imp 11662 89
imp 11663 89
imp 11657 11664
imp 11665 89
imp 11666 11218
imp 11651 11667
spec 11483 0 1985
spec 11668 51 11669
spec 358 317 1985
mp 11647 11670 11671
mp 11643 11672 1985
mp 297 1985 11673
= 5 637
imp 11675 89
* 321 317
s 11677
= 1117 11678
imp 11679 89
all 11680
imp 11681 89
* 1 11678
+ 11683 1115
= 630 11684
imp 11685 89
all 11686
imp 11687 89
imp 11688 89
imp 11682 11689
imp 11690 89
+ 321 1
= 11692 2526
imp 11693 89
all 11694
imp 11695 89
+ 10901 1
= 11697 2973
imp 11698 89
all 11699
imp 11700 89
* 10901 630
s 11702
= 7 11703
imp 11704 89
all 11705
imp 11706 89
* 1 11703
+ 11708 5
= 637 11709
imp 11710 89
all 11711
imp 11712 89
imp 11713 89
imp 11707 11714
imp 11715 89
* 10901 142
s 11717
= 7 11718
imp 11719 89
all 11720
imp 11721 89
* 1 11718
+ 11723 5
= 317 11724
imp 11725 89
all 11726
imp 11727 89
imp 11728 89
imp 11722 11729
imp 11730 89
imp 11716 11731
imp 11701 11732
imp 814 11480
imp 11561 11734
all 11735
spec 11736 6 1985
spec 11733 7541 11737
= 11697 6
imp 11739 89
all 11740
imp 11741 89
imp 2102 11742
spec 190 6 1985
spec 11743 637 11744
mp 1761 11745 1985
mp 11696 11738 11746
* 421 630
s 11748
= 7 11749
imp 11750 89
all 11751
imp 11752 89
* 1 11749
+ 11754 5
= 637 11755
imp 11756 89
all 11757
imp 11758 89
imp 11759 89
imp 11753 11760
imp 11761 89
= 1905 11703
imp 11763 89
all 11764
imp 11765 89
+ 11708 1903
= 637 11767
imp 11768 89
all 11769
imp 11770 89
imp 11771 89
imp 11766 11772
imp 11773 89
imp 11762 11774
imp 6302 11775
* 321 637
s 11777
= 3917 11778
imp 11779 89
all 11780
imp 11781 89
* 1 11778
+ 11783 3915
= 805 11784
imp 11785 89
all 11786
imp 11787 89
imp 11788 89
imp 11782 11789
imp 11790 89
imp 814 11791
imp 2522 11792
all 11793
spec 11794 5 1985
spec 11776 1 11795
mp 1761 11796 1985
all 11736
= 184 2481
imp 11799 89
all 11800
imp 11801 89
imp 11802 848
all 11803
all 11804
= 780 2973
imp 11806 89
all 11807
imp 11808 89
imp 739 11762
imp 11809 11810
imp 11805 11811
= 184 2581
imp 11813 89
all 11814
imp 11815 89
* 183 838
s 11817
= 7 11818
imp 11819 89
all 11820
imp 11821 89
* 1 11818
+ 11823 5
= 1868 11824
imp 11825 89
all 11826
imp 11827 89
imp 11828 89
imp 11822 11829
imp 11830 89
imp 11831 814
imp 11816 11832
all 11833
all 11834
imp 11480 814
imp 11561 11836
imp 11835 11837
all 11838
* 183 1868
s 11840
= 7 11841
imp 11842 89
all 11843
imp 11844 89
* 1 11841
+ 11846 5
= 2194 11847
imp 11848 89
all 11849
imp 11850 89
imp 11851 89
imp 11845 11852
imp 11853 89
imp 11854 847
imp 629 11855
all 11856
all 11857
imp 646 847
imp 855 11859
imp 11858 11860
all 11861
all 11862
* 183 2194
s 11864
= 7 11865
imp 11866 89
all 11867
imp 11868 89
* 1 11865
+ 11870 5
= 1837 11871
imp 11872 89
all 11873
imp 11874 89
imp 11875 89
imp 11869 11876
imp 11877 89
= 1868 639
imp 11879 89
all 11880
imp 11881 89
imp 11882 89
imp 636 11883
imp 11884 89
imp 11878 11885
imp 629 11886
all 11887
all 11888
= 805 758
imp 11890 89
all 11891
imp 11892 89
imp 11893 89
imp 756 11894
imp 11895 89
imp 11896 11831
imp 855 11897
imp 11889 11898
all 11899
all 11900
all 11901
* 183 1837
s 11903
= 7 11904
imp 11905 89
all 11906
imp 11907 89
* 1 11904
+ 11909 5
= 2043 11910
imp 11911 89
all 11912
imp 11913 89
imp 11914 89
imp 11908 11915
imp 11916 89
imp 11917 646
imp 629 11918
all 11919
all 11920
imp 862 11854
imp 855 11922
imp 11921 11923
all 11924
all 11925
all 11926
all 11927
= 2216 840
imp 11929 89
all 11930
imp 11931 89
imp 11932 89
imp 837 11933
imp 11934 89
imp 11935 646
imp 629 11936
all 11937
all 11938
= 1837 639
imp 11940 89
all 11941
imp 11942 89
imp 11943 89
imp 636 11944
imp 11945 89
imp 862 11946
imp 855 11947
imp 11939 11948
all 11949
all 11950
all 11951
all 11952
all 11953
spec 871 317 1985
spec 11954 142 11955
spec 11928 127 11956
spec 11902 17 11957
spec 11863 2120 11958
spec 11839 5 11959
spec 11812 1 11960
mp 11798 11961 1985
mp 10479 11962 1985
mp 316 11963 1985
mp 11480 11797 11964
mp 11691 11747 11965
intro 11966
= 25 805
imp 11968 89
all 11969
imp 11970 89
imp 1529 2102
imp 136 11972
spec 225 5 1985
spec 11973 637 11974
imp 2141 136
spec 390 5 1985
spec 11976 637 11977
mp 10479 11978 1985
mp 11971 11975 11979
mp 11676 11980 1985
mp 1761 11967 11981
mp 1129 1985 11982
intro 11983
* 17 1868
s 11985
+ 11986 1
s 6
* 11988 142
s 11989
= 11987 11990
imp 11991 89
all 11992
imp 11993 89
* 1 11990
+ 11995 11985
= 317 11996
imp 11997 89
all 11998
imp 11999 89
imp 12000 89
imp 11994 12001
imp 12002 89
subst 1380 5 637 1985 2895
s 2973
* 12005 142
s 12006
= 1905 12007
imp 12008 89
all 12009
imp 12010 89
* 1 12007
+ 12012 1903
= 317 12013
imp 12014 89
all 12015
imp 12016 89
imp 12017 89
imp 12011 12018
imp 12019 89
* 2526 127
s 12021
= 7 12022
imp 12023 89
all 12024
imp 12025 89
* 1 12022
+ 12027 5
= 142 12028
imp 12029 89
all 12030
imp 12031 89
imp 12032 89
imp 12026 12033
imp 12034 89
= 2125 12022
imp 12036 89
all 12037
imp 12038 89
+ 12027 637
= 142 12040
imp 12041 89
all 12042
imp 12043 89
imp 12044 89
imp 12039 12045
imp 12046 89
+ 2526 1
* 2973 142
s 12049
= 12048 12050
imp 12051 89
all 12052
imp 12053 89
* 1 12050
+ 12055 805
= 317 12056
imp 12057 89
all 12058
imp 12059 89
imp 12060 89
imp 12054 12061
imp 12062 89
= 7 12050
imp 12064 89
all 12065
imp 12066 89
+ 12055 5
= 317 12068
imp 12069 89
all 12070
imp 12071 89
imp 12072 89
imp 12067 12073
imp 12074 89
imp 12075 6612
imp 12063 12076
* 2441 317
s 12078
= 184 12079
imp 12080 89
all 12081
imp 12082 89
* 1 12079
+ 12084 17
= 630 12085
imp 12086 89
all 12087
imp 12088 89
imp 12089 89
imp 12083 12090
imp 12091 89
= 7 12079
imp 12093 89
all 12094
imp 12095 89
+ 12084 5
= 630 12097
imp 12098 89
all 12099
imp 12100 89
imp 12101 89
imp 12096 12102
imp 12103 89
imp 12104 119
imp 12092 12105
all 12106
= 184 11749
imp 12108 89
all 12109
imp 12110 89
+ 11754 17
= 637 12112
imp 12113 89
all 12114
imp 12115 89
imp 12116 89
imp 12111 12117
imp 12118 89
imp 11762 119
imp 12119 12120
all 12121
all 12122
= 805 580
imp 12124 89
all 12125
imp 12126 89
imp 12127 89
imp 578 12128
imp 12129 89
= 805 732
imp 12131 89
all 12132
imp 12133 89
imp 12134 89
imp 731 12135
imp 12136 89
imp 12137 119
imp 12130 12138
all 12139
all 12140
all 12141
spec 745 127 1985
spec 12142 17 12143
spec 12123 637 12144
spec 12107 630 12145
spec 12077 1 12146
* 2526 317
s 12148
= 2125 12149
imp 12150 89
all 12151
imp 12152 89
* 1 12149
+ 12154 637
= 630 12155
imp 12156 89
all 12157
imp 12158 89
imp 12159 89
imp 12153 12160
imp 12161 89
= 12048 2526
imp 12163 89
all 12164
imp 12165 89
+ 2973 1
= 12167 2973
imp 12168 89
all 12169
imp 12170 89
* 2973 630
s 12172
= 7 12173
imp 12174 89
all 12175
imp 12176 89
* 1 12173
+ 12178 5
= 637 12179
imp 12180 89
all 12181
imp 12182 89
imp 12183 89
imp 12177 12184
imp 12185 89
imp 12186 12075
imp 12171 12187
spec 11736 637 1985
spec 12188 630 12189
spec 107 2120 1985
mp 12166 12190 12191
mp 12162 12192 1985
mp 12047 12147 12193
= 184 543
imp 12195 89
all 12196
imp 12197 89
* 1 543
+ 12199 17
= 317 12200
imp 12201 89
all 12202
imp 12203 89
imp 12204 89
imp 12198 12205
imp 12206 89
subst 12207 5 637 1985 1985
mp 12035 12194 12208
subst 12020 630 1 12209 1985
subst 12003 637 5 12004 12210
mp 1129 1985 12211
intro 12212
mp 11676 11984 12213
intro 12214
dne 12215
intro 12216
intro 12217
gen 12218
gen 12219
mp 10482 1985 12220
mp 11455 12221 1985
intro 12222
mp 11458 11674 12223
intro 12224
mp 11461 11631 12225
intro 12226
mp 11629 11630 12227
intro 12228
intro 12229
mp 11484 1985 1985
intro 12231
intro 12232
mp 11486 1985 12233
intro 12234
dne 12235
mp 11484 12230 12236
intro 12237
mp 11455 1985 1985
intro 12239
intro 12240
mp 11486 1985 12241
intro 12242
dne 12243
mp 11455 12238 12244
intro 12245
mp 11487 12246 1985
mp 11595 1985 12247
intro 12248
gen 12249
mp 11489 1985 12250
intro 12251
dne 12252
mp 11557 1985 12253
intro 12254
gen 12255
mp 11492 11531 12256
intro 12257
dne 12258
intro 12259
mp 794 1985 1985
intro 12261
intro 12262
mp 893 1985 12263
intro 12264
dne 12265
mp 794 12260 12266
intro 12267
mp 891 1985 1985
intro 12269
intro 12270
mp 893 1985 12271
intro 12272
dne 12273
mp 891 12268 12274
intro 12275
mp 894 1985 1985
intro 12277
intro 12278
mp 896 1985 12279
intro 12280
dne 12281
mp 894 12276 12282
intro 12283
mp 896 1985 11168
intro 12285
dne 12286
mp 297 12284 12287
intro 12288
mp 897 12289 1985
mp 11467 1985 12290
intro 12291
gen 12292
mp 899 1985 12293
intro 12294
dne 12295
mp 11441 1985 12296
intro 12297
gen 12298
mp 902 1985 12299
intro 12300
dne 12301
intro 12302
gen 12303
gen 12304
gen 12305
mp 946 11415 12306
intro 12307
* 421 637
s 12309
= 7 12310
imp 12311 89
all 12312
imp 12313 89
* 1 12310
+ 12315 5
= 805 12316
imp 12317 89
all 12318
imp 12319 89
imp 12320 89
imp 12314 12321
imp 12322 89
imp 12323 89
all 12324
imp 847 89
all 12326
imp 12327 89
= 1868 309
imp 12329 89
all 12330
imp 12331 89
imp 12332 89
imp 307 12333
imp 12334 89
imp 12335 89
all 12336
imp 12337 89
all 12338
spec 458 630 1985
spec 12339 317 12340
spec 12328 5 12341
= 184 12310
imp 12343 89
all 12344
imp 12345 89
+ 12315 17
= 805 12347
imp 12348 89
all 12349
imp 12350 89
imp 12351 89
imp 12346 12352
imp 12353 89
* 676 805
s 12355
= 7 12356
imp 12357 89
all 12358
imp 12359 89
* 1 12356
+ 12361 5
= 838 12362
imp 12363 89
all 12364
imp 12365 89
imp 12366 89
imp 12360 12367
imp 12368 89
* 676 630
s 12370
= 184 12371
imp 12372 89
all 12373
imp 12374 89
* 1 12371
+ 12376 17
= 637 12377
imp 12378 89
all 12379
imp 12380 89
imp 12381 89
imp 12375 12382
imp 12383 89
= 7 12371
imp 12385 89
all 12386
imp 12387 89
+ 12376 5
= 637 12389
imp 12390 89
all 12391
imp 12392 89
imp 12393 89
imp 12388 12394
imp 12395 89
imp 12396 119
imp 12384 12397
* 678 637
s 12399
= 184 12400
imp 12401 89
all 12402
imp 12403 89
* 1 12400
+ 12405 17
= 805 12406
imp 12407 89
all 12408
imp 12409 89
imp 12410 89
imp 12404 12411
imp 12412 89
= 7 12400
imp 12414 89
all 12415
imp 12416 89
+ 12405 5
= 805 12418
imp 12419 89
all 12420
imp 12421 89
imp 12422 89
imp 12417 12423
imp 12424 89
imp 12425 119
imp 12413 12426
all 12427
* 421 805
s 12429
= 184 12430
imp 12431 89
all 12432
imp 12433 89
* 1 12430
+ 12435 17
= 838 12436
imp 12437 89
all 12438
imp 12439 89
imp 12440 89
imp 12434 12441
imp 12442 89
= 7 12430
imp 12444 89
all 12445
imp 12446 89
+ 12435 5
= 838 12448
imp 12449 89
all 12450
imp 12451 89
imp 12452 89
imp 12447 12453
imp 12454 89
imp 12455 119
imp 12443 12456
all 12457
all 12458
= 1868 580
imp 12460 89
all 12461
imp 12462 89
imp 12463 89
imp 578 12464
imp 12465 89
= 1868 732
imp 12467 89
all 12468
imp 12469 89
imp 12470 89
imp 731 12471
imp 12472 89
imp 12473 119
imp 12466 12474
all 12475
all 12476
all 12477
spec 745 317 1985
spec 12478 142 12479
spec 12459 17 12480
spec 12428 1 12481
spec 12398 5 12482
imp 12369 12396
imp 1902 12484
imp 798 11832
all 12486
spec 12487 17 1985
spec 12485 1 12488
mp 1996 12489 1985
mp 12323 12490 1985
mp 10900 12483 12491
mp 11056 12492 1985
subst 12369 1 5 12493 1985
mp 12354 1985 12494
intro 12495
gen 12496
mp 12325 12342 12497
intro 12498
dne 12499
intro 12500
intro 12501
intro 12502
gen 12503
gen 12504
gen 12505
gen 12506
gen 12507
gen 12508
gen 12509
mp 872 12308 12510
intro 12511
imp 486 406
imp 367 12513
all 12514
+ 2151 1
= 12516 5
imp 12517 89
all 12518
imp 12519 89
imp 12520 89
imp 12515 12521
imp 12522 89
imp 12523 89
imp 367 12524
imp 12525 89
imp 12526 89
all 12527
+ 630 127
+ 12529 1
= 12530 5
imp 12531 89
all 12532
imp 12533 89
imp 12534 89
imp 409 12535
imp 12536 89
imp 12537 89
imp 367 12538
imp 12539 89
imp 12540 89
all 12541
imp 12542 89
spec 419 128 1985
spec 12543 5 12544
imp 847 316
imp 1026 12546
all 12547
all 12548
imp 12549 89
imp 1096 12550
imp 12551 89
imp 12552 89
all 12553
imp 12554 89
imp 12555 89
all 12556
imp 12557 89
imp 814 765
imp 798 12559
all 12560
all 12561
imp 12562 89
all 12563
imp 3376 406
imp 367 12565
all 12566
imp 847 765
imp 1026 12568
all 12569
all 12570
imp 12571 89
all 12572
imp 12573 89
imp 2770 12574
imp 12567 12575
imp 367 12576
imp 11831 765
imp 629 12578
all 12579
all 12580
imp 12581 89
all 12582
imp 12583 89
imp 2776 12584
imp 409 12585
imp 367 12586
all 12587
= 2194 639
imp 12589 89
all 12590
imp 12591 89
imp 12592 89
imp 636 12593
imp 12594 89
imp 12595 765
imp 629 12596
all 12597
all 12598
imp 12599 89
all 12600
imp 12601 89
imp 2098 12602
imp 409 12603
imp 367 12604
all 12605
all 12606
spec 778 142 1985
spec 12607 127 12608
spec 12588 17 12609
spec 12577 1 12610
mp 367 12611 1985
mp 12515 12612 1985
= 2023 2151
imp 12614 89
all 12615
imp 12616 89
= 2514 12529
imp 12618 89
all 12619
imp 12620 89
imp 12534 2770
imp 12621 12622
spec 2779 2150 2780
spec 12623 1 12624
= 2150 2150
spec 12615 5 1985
mp 12626 12627 2158
intro 12628
mp 12617 12625 12629
mp 12520 12630 1985
mp 2031 12613 12631
= 2402 1766
imp 12633 89
all 12634
imp 12635 89
+ 1771 317
= 17 12637
imp 12638 89
all 12639
imp 12640 89
imp 12641 89
imp 12636 12642
imp 12643 89
imp 11831 316
imp 1761 12645
all 12646
all 12647
imp 12648 89
imp 12644 12649
imp 12650 89
imp 12651 89
all 12652
imp 12653 89
imp 12654 89
all 12655
imp 12656 89
* 678 127
s 12658
= 677 12659
imp 12660 89
all 12661
imp 12662 89
* 1 12659
+ 12664 142
= 5 12665
imp 12666 89
all 12667
imp 12668 89
imp 12669 89
imp 12663 12670
imp 12671 89
= 142 11473
imp 12673 89
all 12674
imp 12675 89
imp 12676 89
imp 11471 12677
imp 12678 89
= 127 11473
imp 12680 89
all 12681
imp 12682 89
imp 12683 89
imp 11471 12684
imp 12685 89
imp 12679 12686
imp 1026 12687
all 12688
all 12689
imp 12690 89
imp 12672 12691
imp 12692 89
imp 12693 89
all 12694
imp 3376 534
imp 367 12696
all 12697
imp 6487 615
imp 367 12699
all 12700
* 904 142
s 12702
= 184 12703
imp 12704 89
all 12705
imp 12706 89
* 1 12703
+ 12708 17
= 5 12709
imp 12710 89
all 12711
imp 12712 89
imp 12713 89
imp 12707 12714
imp 12715 89
= 317 639
imp 12717 89
all 12718
imp 12719 89
imp 12720 89
imp 636 12721
imp 12722 89
imp 12723 653
imp 1761 12724
all 12725
all 12726
imp 12727 89
imp 12716 12728
imp 12729 89
imp 12730 89
all 12731
imp 12732 89
imp 402 12733
imp 12701 12734
imp 611 12735
imp 402 490
imp 367 12737
all 12738
= 5 11049
imp 12740 89
all 12741
imp 12742 89
imp 12743 89
imp 11048 12744
imp 12745 89
= 630 807
imp 12747 89
all 12748
imp 12749 89
imp 12750 89
imp 804 12751
imp 12752 89
= 127 807
imp 12754 89
all 12755
imp 12756 89
imp 12757 89
imp 804 12758
imp 12759 89
imp 12753 12760
imp 629 12761
all 12762
all 12763
imp 12764 89
imp 12746 12765
imp 12766 89
imp 12767 89
all 12768
imp 12769 89
imp 486 12770
imp 12739 12771
imp 482 12772
all 12773
spec 669 1 1985
spec 668 5 12775
spec 12774 127 12776
spec 12736 17 12777
mp 363 12778 1985
mp 12698 12779 1985
= 12530 17
imp 12781 89
all 12782
imp 12783 89
= 128 12529
imp 12785 89
all 12786
imp 12787 89
+ 637 142
= 143 12789
imp 12790 89
all 12791
imp 12792 89
+ 12789 1
= 12794 5
imp 12795 89
all 12796
imp 12797 89
imp 12798 750
imp 12793 12799
spec 2034 2151 2035
spec 12800 5 12801
= 2148 2151
spec 12786 317 1985
spec 7568 317 7569
mp 12803 12804 12805
intro 12806
mp 12788 12802 12807
mp 12784 12808 1985
mp 132 12780 12809
imp 11854 316
imp 2398 12811
all 12812
all 12813
imp 12814 89
imp 4237 12815
imp 12816 89
imp 12817 89
all 12818
imp 12819 89
imp 12820 89
all 12821
imp 12822 89
spec 12821 1 1985
imp 847 12686
imp 1026 12825
all 12826
all 12827
imp 12828 89
imp 12672 12829
imp 12830 89
spec 12652 17 1985
mp 12672 1985 1985
= 317 11755
imp 12834 89
all 12835
imp 12836 89
imp 12837 89
imp 11753 12838
imp 12839 89
= 142 11755
imp 12841 89
all 12842
imp 12843 89
imp 12844 89
imp 11753 12845
imp 12846 89
imp 12840 12847
imp 2093 12848
= 317 807
imp 12850 89
all 12851
imp 12852 89
imp 12853 89
imp 804 12854
imp 12855 89
imp 12753 12856
imp 2398 12857
all 12858
spec 12859 5 1985
spec 12849 1 12860
mp 1026 12861 1985
* 421 838
s 12863
= 7 12864
imp 12865 89
all 12866
imp 12867 89
* 1 12864
+ 12869 5
= 1868 12870
imp 12871 89
all 12872
imp 12873 89
imp 12874 89
imp 12868 12875
imp 12876 89
imp 12877 12840
imp 2093 12878
imp 11854 12753
imp 2398 12880
all 12881
spec 12882 5 1985
spec 12879 1 12883
mp 1026 12884 1985
mp 847 12885 1985
mp 12679 12862 12886
intro 12887
intro 12888
gen 12889
gen 12890
mp 12828 12833 12891
intro 12892
mp 12831 12832 12893
intro 12894
mp 12654 12824 12895
intro 12896
intro 12897
mp 12690 1985 1985
intro 12899
intro 12900
mp 12692 1985 12901
intro 12902
dne 12903
mp 12690 12898 12904
intro 12905
intro 12833
intro 12907
mp 12692 1985 12908
intro 12909
dne 12910
mp 12672 12906 12911
intro 12912
mp 12693 12913 1985
mp 12823 1985 12914
intro 12915
gen 12916
mp 12695 12810 12917
intro 12918
dne 12919
mp 12657 1985 12920
intro 12921
gen 12922
mp 12564 12632 12923
intro 12924
dne 12925
intro 12926
mp 12520 1985 1985
intro 12928
intro 12929
mp 12522 1985 12930
intro 12931
dne 12932
mp 12520 12927 12933
intro 12934
mp 12515 1985 1985
intro 12936
intro 12937
mp 12522 1985 12938
intro 12939
dne 12940
mp 12515 12935 12941
intro 12942
mp 12523 1985 1985
intro 12944
intro 12945
mp 12525 1985 12946
intro 12947
dne 12948
mp 12523 12943 12949
intro 12950
mp 367 1985 1985
intro 12952
intro 12953
mp 12525 1985 12954
intro 12955
dne 12956
mp 367 12951 12957
intro 12958
mp 12526 12959 1985
mp 12558 1985 12960
intro 12961
gen 12962
mp 12528 12545 12963
intro 12964
dne 12965
gen 12966
gen 12967
gen 12968
gen 12969
mp 831 12512 12970
intro 12971
imp 814 12686
imp 1571 12973
all 12974
all 12975
imp 12976 89
all 12977
imp 12978 89
imp 402 12979
all 12980
spec 12980 5 1985
mp 5454 12982 5480
intro 12983
= 184 676
imp 12985 89
all 12986
imp 12987 89
imp 12988 12973
all 12989
all 12990
imp 12991 89
all 12992
imp 12993 89
imp 541 12994
imp 12980 12995
all 12996
imp 301 766
all 12998
all 12999
imp 13000 89
all 13001
imp 13002 89
imp 2875 13003
ind 12980
= 0 309
imp 13006 89
all 13007
imp 13008 89
imp 13009 89
imp 307 13010
imp 13011 89
imp 11480 13012
imp 301 13013
all 13014
all 13015
spec 13001 0 1985
= 780 0
imp 13018 89
all 13019
imp 13020 89
imp 112 2102
imp 13021 13022
spec 2111 0 2112
spec 13023 5 13024
mp 301 13025 1985
mp 2875 13026 2880
mp 2083 2084 13027
intro 13028
dne 13029
intro 13030
intro 13031
gen 13032
gen 13033
mp 13016 13017 13034
intro 13035
intro 13036
mp 13004 13005 13037
mp 402 1985 1985
imp 847 653
imp 3411 13040
all 13041
all 13042
imp 13043 89
all 13044
imp 13045 89
imp 11762 89
all 13047
imp 814 89
all 13049
imp 13050 89
= 838 309
imp 13052 89
all 13053
imp 13054 89
imp 13055 89
imp 307 13056
imp 13057 89
imp 13058 89
all 13059
imp 13060 89
all 13061
spec 458 317 1985
spec 13062 142 13063
spec 13051 5 13064
imp 11831 12760
imp 908 13066
all 13067
all 13068
imp 13069 89
all 13070
imp 13071 89
* 676 317
s 13073
= 184 13074
imp 13075 89
all 13076
imp 13077 89
* 1 13074
+ 13079 17
= 5 13080
imp 13081 89
all 13082
imp 13083 89
imp 13084 89
imp 13078 13085
imp 13086 89
imp 12856 12760
imp 798 13088
all 13089
all 13090
imp 13091 89
imp 13087 13092
imp 13093 89
imp 13094 89
all 13095
imp 3376 1638
imp 367 13097
all 13098
* 678 630
s 13100
= 184 13101
imp 13102 89
all 13103
imp 13104 89
* 1 13101
+ 13106 17
= 5 13107
imp 13108 89
all 13109
imp 13110 89
imp 13111 89
imp 13105 13112
imp 13113 89
= 630 840
imp 13115 89
all 13116
imp 13117 89
imp 13118 89
imp 837 13119
imp 13120 89
= 127 840
imp 13122 89
all 13123
imp 13124 89
imp 13125 89
imp 837 13126
imp 13127 89
imp 13121 13128
imp 1026 13129
all 13130
all 13131
imp 13132 89
imp 13114 13133
imp 13134 89
imp 13135 89
all 13136
imp 13137 89
imp 3376 13138
imp 13099 13139
imp 1836 13140
imp 402 3866
imp 367 13142
all 13143
= 5 12347
imp 13145 89
all 13146
imp 13147 89
imp 13148 89
imp 12346 13149
imp 13150 89
= 637 11824
imp 13152 89
all 13153
imp 13154 89
imp 13155 89
imp 11822 13156
imp 13157 89
= 127 11824
imp 13159 89
all 13160
imp 13161 89
imp 13162 89
imp 11822 13163
imp 13164 89
imp 13158 13165
imp 629 13166
all 13167
all 13168
imp 13169 89
imp 13151 13170
imp 13171 89
imp 13172 89
all 13173
imp 13174 89
imp 6487 13175
imp 13144 13176
imp 5657 13177
all 13178
= 805 639
imp 13180 89
all 13181
imp 13182 89
imp 13183 89
imp 636 13184
imp 13185 89
imp 13186 653
imp 629 13187
all 13188
all 13189
imp 13190 89
imp 625 13191
imp 13192 89
imp 13193 89
all 13194
imp 13195 89
imp 402 13196
imp 618 13197
imp 611 13198
all 13199
all 13200
spec 669 5 1985
spec 13201 127 13202
spec 13179 17 13203
spec 13141 1 13204
mp 482 13205 1985
= 8 637
imp 13207 89
all 13208
imp 13209 89
imp 13210 1638
imp 367 13211
spec 13212 1 1985
mp 367 13213 1985
= 143 630
imp 13215 89
all 13216
imp 13217 89
imp 2031 123
imp 3423 13219
spec 140 1 1985
spec 139 127 13221
spec 13220 317 13222
mp 486 13223 1985
mp 13218 13224 1985
mp 6487 13214 13225
intro 13226
intro 13227
gen 13228
mp 493 13206 13229
= 2085 142
imp 13231 89
all 13232
imp 13233 89
imp 2098 123
imp 11971 13235
spec 139 630 13221
spec 13236 127 13237
* 676 637
s 13239
= 7 13240
imp 13241 89
all 13242
imp 13243 89
* 1 13240
+ 13245 5
= 805 13246
imp 13247 89
all 13248
imp 13249 89
imp 13250 89
imp 13244 13251
imp 13252 89
= 8 805
imp 13254 89
all 13255
imp 13256 89
imp 13253 13257
= 8 838
imp 13259 89
all 13260
imp 13261 89
imp 847 13262
all 13263
= 8 1868
imp 13265 89
all 13266
imp 13267 89
imp 12335 13268
all 13269
all 13270
spec 674 630 1985
spec 13271 317 13272
spec 13264 17 13273
spec 13258 1 13274
mp 11762 13275 1985
mp 13210 13238 13276
mp 13234 13277 1985
mp 486 13230 13278
imp 11854 13128
imp 9855 13280
all 13281
all 13282
imp 13283 89
all 13284
imp 13285 89
spec 13284 1 1985
= 5 317
imp 13288 89
= 780 637
imp 13290 89
all 13291
imp 13292 89
= 630 12448
imp 13294 89
all 13295
imp 13296 89
imp 13297 89
imp 12447 13298
imp 13299 89
= 142 12448
imp 13301 89
all 13302
imp 13303 89
imp 13304 89
imp 12447 13305
imp 13306 89
imp 13300 13307
imp 13293 13308
= 317 11824
imp 13310 89
all 13311
imp 13312 89
imp 13313 89
imp 11822 13314
imp 13315 89
imp 13158 13316
imp 1761 13317
all 13318
spec 13319 5 1985
spec 13309 1 13320
mp 798 13321 1985
* 421 1868
s 13323
= 7 13324
imp 13325 89
all 13326
imp 13327 89
* 1 13324
+ 13329 5
= 2194 13330
imp 13331 89
all 13332
imp 13333 89
imp 13334 89
imp 13328 13335
imp 13336 89
imp 13337 13300
imp 13293 13338
imp 11878 13158
imp 1761 13340
all 13341
spec 13342 5 1985
spec 13339 1 13343
mp 798 13344 1985
mp 11831 13345 1985
mp 12856 13322 13346
intro 13347
spec 11973 317 11974
spec 11976 317 11977
mp 908 13350 1985
mp 2137 13349 13351
mp 13289 13352 1985
mp 798 13348 13353
mp 12760 1985 13354
intro 13355
* 6 805
s 13357
= 184 13358
imp 13359 89
all 13360
imp 13361 89
* 1 13358
+ 13363 17
= 142 13364
imp 13365 89
all 13366
imp 13367 89
imp 13368 89
imp 13362 13369
imp 13370 89
subst 1380 5 317 1985 2895
* 904 838
s 13373
= 7 13374
imp 13375 89
all 13376
imp 13377 89
* 1 13374
+ 13379 5
= 1868 13380
imp 13381 89
all 13382
imp 13383 89
imp 13384 89
imp 13378 13385
imp 13386 89
* 2120 805
s 13388
= 7 13389
imp 13390 89
all 13391
imp 13392 89
* 1 13389
+ 13394 5
= 142 13395
imp 13396 89
all 13397
imp 13398 89
imp 13399 89
imp 13393 13400
imp 13401 89
= 677 13374
imp 13403 89
all 13404
imp 13405 89
+ 13379 142
= 1868 13407
imp 13408 89
all 13409
imp 13410 89
imp 13411 89
imp 13406 13412
imp 13413 89
* 2120 1868
s 13415
= 2402 13416
imp 13417 89
all 13418
imp 13419 89
* 1 13416
+ 13421 317
= 2194 13422
imp 13423 89
all 13424
imp 13425 89
imp 13426 89
imp 13420 13427
imp 13428 89
= 7 13416
imp 13430 89
all 13431
imp 13432 89
+ 13421 5
= 2194 13434
imp 13435 89
all 13436
imp 13437 89
imp 13438 89
imp 13433 13439
imp 13440 89
imp 13441 9346
imp 13429 13442
* 2526 2194
s 13444
= 184 13445
imp 13446 89
all 13447
imp 13448 89
* 1 13445
+ 13450 17
= 1837 13451
imp 13452 89
all 13453
imp 13454 89
imp 13455 89
imp 13449 13456
imp 13457 89
= 7 13445
imp 13459 89
all 13460
imp 13461 89
+ 13450 5
= 1837 13463
imp 13464 89
all 13465
imp 13466 89
imp 13467 89
imp 13462 13468
imp 13469 89
imp 13470 119
imp 13458 13471
all 13472
* 421 1837
s 13474
= 184 13475
imp 13476 89
all 13477
imp 13478 89
* 1 13475
+ 13480 17
= 2043 13481
imp 13482 89
all 13483
imp 13484 89
imp 13485 89
imp 13479 13486
imp 13487 89
= 7 13475
imp 13489 89
all 13490
imp 13491 89
+ 13480 5
= 2043 13493
imp 13494 89
all 13495
imp 13496 89
imp 13497 89
imp 13492 13498
imp 13499 89
imp 13500 119
imp 13488 13501
all 13502
all 13503
= 2216 580
imp 13505 89
all 13506
imp 13507 89
imp 13508 89
imp 578 13509
imp 13510 89
= 2216 732
imp 13512 89
all 13513
imp 13514 89
imp 13515 89
imp 731 13516
imp 13517 89
imp 13518 119
imp 13511 13519
all 13520
all 13521
all 13522
spec 745 838 1985
spec 13523 805 13524
spec 13504 317 13525
spec 13473 127 13526
spec 13443 1 13527
mp 13414 13528 1985
mp 13387 13529 1985
subst 13402 127 1 13530 1985
intro 13531
* 6 1868
s 13533
= 184 13534
imp 13535 89
all 13536
imp 13537 89
* 1 13534
+ 13539 17
= 2194 13540
imp 13541 89
all 13542
imp 13543 89
imp 13544 89
imp 13538 13545
imp 13546 89
refl 317
law 13548
subst 6064 317 5 13372 13549
subst 13547 5 317 13550 1985
mp 13387 13532 13551
subst 13371 317 5 13372 13552
mp 12760 1985 13553
intro 13554
mp 13289 13356 13555
intro 13556
dne 13557
intro 13558
intro 13559
gen 13560
gen 13561
mp 13069 13287 13562
intro 13563
intro 13564
mp 13091 1985 1985
intro 13566
intro 13567
mp 13093 1985 13568
intro 13569
dne 13570
mp 13091 13565 13571
intro 13572
mp 13087 1985 1985
intro 13574
intro 13575
mp 13093 1985 13576
intro 13577
dne 13578
mp 13087 13573 13579
intro 13580
mp 13094 13581 1985
mp 13286 1985 13582
intro 13583
gen 13584
mp 13096 13279 13585
intro 13586
dne 13587
mp 13072 1985 13588
intro 13589
gen 13590
mp 13048 13065 13591
intro 13592
dne 13593
mp 13046 1985 13594
intro 13595
gen 13596
mp 12978 13039 13597
intro 13598
dne 13599
intro 13600
= 25 183
imp 13602 89
all 13603
imp 13604 89
imp 201 123
imp 13605 13606
spec 139 208 13221
spec 13607 17 13608
spec 117 1 1985
mp 117 13609 13610
mp 541 13611 1985
mp 402 13601 13612
intro 13613
intro 13614
gen 13615
mp 12997 13038 13616
mp 12981 12984 13617
intro 13618
intro 13619
intro 13620
gen 13621
gen 13622
gen 13623
gen 13624
mp 779 12972 13625
intro 13626
+ 588 5
= 13628 317
imp 13629 89
all 13630
imp 13631 89
imp 13632 89
imp 731 13633
imp 13634 89
+ 588 17
= 13636 317
imp 13637 89
all 13638
imp 13639 89
imp 13640 89
imp 578 13641
imp 13642 89
= 780 13074
imp 13644 89
all 13645
imp 13646 89
* 13074 1
+ 13648 127
= 13649 630
imp 13650 89
all 13651
imp 13652 89
imp 13653 89
imp 13647 13654
imp 13655 89
= 7 13074
imp 13657 89
all 13658
imp 13659 89
+ 13648 5
= 13661 630
imp 13662 89
all 13663
imp 13664 89
imp 13665 89
imp 13660 13666
imp 13667 89
imp 13668 1528
imp 13656 13669
* 13101 1
+ 13671 17
= 13672 637
imp 13673 89
all 13674
imp 13675 89
imp 13676 89
imp 13105 13677
imp 13678 89
= 7 13101
imp 13680 89
all 13681
imp 13682 89
+ 13671 5
= 13684 637
imp 13685 89
all 13686
imp 13687 89
imp 13688 89
imp 13683 13689
imp 13690 89
imp 13691 119
imp 13679 13692
all 13693
= 702 805
imp 13695 89
all 13696
imp 13697 89
imp 13698 89
imp 701 13699
imp 13700 89
= 427 805
imp 13702 89
all 13703
imp 13704 89
imp 13705 89
imp 425 13706
imp 13707 89
imp 13708 119
imp 13701 13709
all 13710
all 13711
spec 721 142 1985
spec 13712 302 13713
spec 13694 5 13714
spec 13670 1 13715
+ 13079 5
= 630 13717
imp 13718 89
all 13719
imp 13720 89
imp 13721 89
imp 13660 13722
imp 13723 89
imp 13724 13668
* 632 1
+ 13726 5
= 13727 637
imp 13728 89
all 13729
imp 13730 89
imp 13731 89
imp 636 13732
imp 13733 89
imp 646 13734
all 13735
= 805 309
imp 13737 89
all 13738
imp 13739 89
imp 13740 89
imp 307 13741
imp 13742 89
= 441 805
imp 13744 89
all 13745
imp 13746 89
imp 13747 89
imp 307 13748
imp 13749 89
imp 13743 13750
all 13751
all 13752
spec 726 142 1985
spec 13753 127 13754
spec 13736 17 13755
spec 13725 5 13756
mp 587 13757 1985
mp 13643 13716 13758
spec 13725 1 13756
mp 739 13760 1985
mp 13635 13759 13761
intro 13762
intro 13763
gen 13764
gen 13765
gen 13766
gen 13767
gen 13768
mp 746 13627 13769
intro 13770
mp 307 1985 1985
intro 13772
intro 13773
mp 315 1985 13774
intro 13775
dne 13776
mp 307 1985 13777
mp 313 1985 1985
intro 13779
intro 13780
mp 315 1985 13781
intro 13782
dne 13783
spec 13638 1 1985
* 546 5
+ 13786 17
= 13787 1
subst 6037 142 309 1985 6615
= 13787 42
= 588 579
spec 66 303 1985
spec 13791 1 13792
refl 441
law 13794
subst 13790 440 308 13793 13795
subst 13788 309 142 13789 13796
mp 442 13785 13797
intro 13798
mp 13640 1985 13799
intro 13800
gen 13801
mp 312 13784 13802
intro 13803
dne 13804
mp 445 13778 13805
intro 13806
intro 13807
gen 13808
gen 13809
gen 13810
gen 13811
mp 727 13771 13812
intro 13813
imp 688 89
all 13815
+ 683 17
= 684 13817
= 6602 7567
= 142 127
imp 13819 13820
spec 6607 17 6608
spec 13821 683 13822
+ 10757 142
= 13824 1
* 678 1
+ 13826 127
+ 10757 127
= 13827 13828
= 780 678
imp 13830 89
all 13831
imp 13832 89
= 677 904
imp 13834 89
all 13835
imp 13836 89
+ 1046 127
= 13838 630
+ 13826 142
= 13840 630
imp 13841 219
imp 13839 13842
imp 13837 13843
= 2402 2120
imp 13845 89
all 13846
imp 13847 89
+ 1765 142
= 13849 637
* 904 1
+ 13851 317
= 13852 637
imp 13853 219
imp 13850 13854
imp 13848 13855
all 13856
= 2115 2526
imp 13858 89
all 13859
imp 13860 89
+ 2403 317
= 13862 805
* 2120 1
+ 13864 17
= 13865 805
imp 13866 219
imp 13863 13867
imp 13861 13868
all 13869
all 13870
= 677 2973
imp 13872 89
all 13873
imp 13874 89
+ 2527 127
= 13876 838
* 2526 1
+ 13878 17
= 13879 838
imp 13880 219
imp 13877 13881
imp 13875 13882
all 13883
all 13884
all 13885
all 6537
spec 696 317 1985
spec 13887 142 13888
spec 13886 17 13889
spec 13871 127 13890
spec 13857 1 13891
spec 13844 5 13892
mp 13833 13893 1985
mp 688 13894 1985
mp 685 13895 1985
mp 123 4526 13896
= 2402 904
imp 13898 89
all 13899
imp 13900 89
= 13824 630
= 13827 630
imp 13903 402
imp 13902 13904
imp 13901 13905
= 2115 2120
imp 13907 89
all 13908
imp 13909 89
+ 1765 317
= 13911 637
+ 13851 142
= 13913 637
imp 13914 219
imp 13912 13915
imp 13910 13916
all 13917
= 2125 2526
imp 13919 89
all 13920
imp 13921 89
+ 2403 630
= 13923 805
imp 13924 13867
imp 13922 13925
all 13926
all 13927
spec 13886 127 13889
spec 13928 17 13929
spec 13918 5 13930
spec 13906 1 13931
mp 682 13932 1985
mp 685 13933 1985
mp 688 13934 1985
mp 219 13897 13935
subst 1380 5 1 13936 2895
subst 4541 1 5 13937 4553
refl 13817
law 13939
subst 13829 5 1 13938 13940
= 1 13838
refl 687
law 13943
subst 13942 687 317 1985 13944
subst 3557 687 13817 13941 13945
subst 13825 317 13817 13946 1985
mp 13818 13823 13947
mp 1971 1985 13948
intro 13949
gen 13950
mp 13816 1985 13951
intro 13952
dne 13953
mp 37 1985 13954
intro 13955
gen 13956
mp 705 1985 13957
intro 13958
dne 13959
intro 13960
mp 713 1985 1985
intro 13962
intro 13963
mp 715 1985 13964
intro 13965
dne 13966
mp 713 13961 13967
intro 13968
mp 425 1985 1985
intro 13970
intro 13971
mp 715 1985 13972
intro 13973
dne 13974
mp 425 13969 13975
intro 13976
mp 716 13977 1985
intro 13978
mp 706 1985 1985
intro 13980
intro 13981
mp 708 1985 13982
intro 13983
dne 13984
mp 706 13979 13985
intro 13986
intro 8092
intro 13988
mp 708 1985 13989
intro 13990
dne 13991
mp 701 13987 13992
intro 13993
mp 709 13994 1985
intro 13995
intro 13996
gen 13997
gen 13998
gen 13999
gen 14000
mp 722 13814 14001
intro 14002
s 13824
+ 14004 1
= 14005 13824
imp 14006 89
all 14007
imp 14008 89
spec 196 684 1985
+ 13838 1
= 14011 13824
imp 14012 89
all 14013
imp 14014 89
= 14005 13838
imp 14016 89
all 14017
imp 14018 89
+ 11094 317
s 14020
+ 14021 1
* 904 17
+ 14023 142
= 14022 14024
imp 14025 89
all 14026
imp 14027 89
+ 14024 1
= 14029 5
imp 14030 89
all 14031
imp 14032 89
= 14022 5
imp 14034 89
all 14035
imp 14036 89
imp 14033 14037
imp 14028 14038
* 2120 142
+ 14040 630
s 14041
+ 14042 1
= 14043 17
imp 14044 89
all 14045
imp 14046 89
= 14043 5
imp 14048 89
all 14049
imp 14050 89
imp 123 14051
imp 14047 14052
all 14053
s 684
spec 140 14055 1985
spec 14054 687 14056
spec 14039 684 14057
+ 10757 678
+ 14059 1
= 14060 13838
imp 14061 89
all 14062
imp 14063 89
= 14005 14059
imp 14065 89
all 14066
imp 14067 89
+ 11094 904
= 14022 14069
imp 14070 89
all 14071
imp 14072 89
+ 14069 1
= 14074 5
imp 14075 89
all 14076
imp 14077 89
imp 14078 14037
imp 14073 14079
+ 683 676
spec 14054 14081 14056
spec 14080 687 14082
+ 10757 676
+ 14084 1
= 14085 14059
imp 14086 89
all 14087
imp 14088 89
= 14005 14084
imp 14090 89
all 14091
imp 14092 89
+ 11094 678
= 14022 14094
imp 14095 89
all 14096
imp 14097 89
+ 14094 1
= 14099 5
imp 14100 89
all 14101
imp 14102 89
imp 14103 14037
imp 14098 14104
+ 683 421
spec 14054 14106 14056
spec 14105 14081 14107
= 14055 14106
= 14004 1
imp 14110 14037
spec 125 14055 1985
spec 14111 14106 14112
= 1 14084
addS 683 127
law 14115
refl 14106
law 14117
subst 14114 14106 14055 14116 14118
mp 14109 14113 14119
mp 14093 14108 14120
+ 10757 1
= 14122 10757
imp 14123 89
all 14124
imp 14125 89
+ 11094 1
= 14127 11094
imp 14128 89
all 14129
imp 14130 89
+ 11094 5
= 14099 14132
imp 14133 89
all 14134
imp 14135 89
imp 3371 14136
imp 14131 14137
+ 14040 1
= 14139 14040
imp 14140 89
all 14141
imp 14142 89
+ 14040 17
+ 14144 1
+ 14040 5
= 14145 14146
imp 14147 89
all 14148
imp 14149 89
imp 123 14150
imp 14143 14151
all 14152
+ 12148 1
= 14154 127
imp 14155 89
all 14156
imp 14157 89
+ 12148 17
+ 14159 1
= 14160 150
imp 14161 89
all 14162
imp 14163 89
imp 123 14164
imp 14158 14165
all 14166
all 14167
spec 159 683 1985
spec 14168 683 14169
spec 14153 421 14170
spec 14138 676 14171
spec 107 683 1985
mp 14126 14172 14173
mp 682 14174 1985
mp 14089 14121 14175
mp 14068 14083 14176
+ 1046 1
= 14178 13838
imp 14179 89
all 14180
imp 14181 89
= 14060 1046
imp 14183 89
all 14184
imp 14185 89
= 14074 14023
imp 14187 89
all 14188
imp 14189 89
+ 14023 1
= 14191 5
imp 14192 89
all 14193
imp 14194 89
imp 14195 14078
imp 14190 14196
+ 14040 2120
+ 14198 1
= 14199 17
imp 14200 89
all 14201
imp 14202 89
= 14199 5
imp 14204 89
all 14205
imp 14206 89
imp 123 14207
imp 14203 14208
all 14209
spec 140 14081 1985
spec 14210 686 14211
spec 14197 687 14212
* 678 183
+ 14214 1
= 14215 1046
imp 14216 89
all 14217
imp 14218 89
= 14060 14214
imp 14220 89
all 14221
imp 14222 89
* 904 421
= 14074 14224
imp 14225 89
all 14226
imp 14227 89
+ 14224 1
= 14229 5
imp 14230 89
all 14231
imp 14232 89
imp 14233 14078
imp 14228 14234
* 676 6
spec 14210 14236 14211
spec 14235 686 14237
= 14081 14236
= 14059 1
imp 14240 14078
spec 125 14081 1985
spec 14241 14236 14242
= 1 14214
mulS 676 5
law 14245
refl 14236
law 14247
subst 14244 14236 14081 14246 14248
mp 14239 14243 14249
mp 14223 14238 14250
= 14229 1765
imp 14252 89
all 14253
imp 14254 89
imp 2102 14255
imp 11093 14256
= 2125 2120
imp 14258 89
all 14259
imp 14260 89
* 2120 17
+ 14262 1
= 14263 2403
imp 14264 89
all 14265
imp 14266 89
imp 123 14267
imp 14261 14268
all 14269
= 12048 127
imp 14271 89
all 14272
imp 14273 89
* 2526 17
+ 14275 1
= 14276 163
imp 14277 89
all 14278
imp 14279 89
imp 123 14280
imp 14274 14281
all 14282
all 14283
spec 172 676 1985
spec 14284 676 14285
spec 14270 6 14286
spec 14257 1 14287
mp 11089 14288 11127
mp 201 14289 1985
mp 14219 14251 14290
mp 14186 14213 14291
= 687 687
spec 14180 17 1985
mp 14293 14294 13944
intro 14295
mp 14182 14292 14296
mp 14064 14177 14297
mp 14019 14058 14298
= 687 684
= 13838 1
imp 14301 14033
spec 125 687 1985
spec 14302 684 14303
= 1 13824
refl 684
law 14306
subst 14305 684 317 1985 14307
subst 14301 317 684 14308 1985
mp 14300 14304 14309
mp 14015 14299 14310
mp 14009 14010 14311
intro 14312
imp 219 89
spec 251 1 1985
spec 250 5 14315
mp 14314 14316 1985
mp 201 14313 14317
intro 14318
dne 14319
intro 14320
intro 14321
intro 14322
gen 14323
gen 14324
gen 14325
gen 14326
gen 14327
gen 14328
mp 697 14003 14329
intro 14330
+ 5 308
= 14332 142
spec 3421 308 1985
* 5 546
+ 17 14335
= 14336 1
spec 6097 308 6098
subst 14337 309 142 13789 14338
mp 14333 14334 14339
intro 14340
mp 3423 1985 14341
intro 14342
gen 14343
mp 312 13784 14344
intro 14345
dne 14346
intro 14347
gen 14348
gen 14349
gen 14350
gen 14351
mp 675 14331 14352
intro 14353
s 6561
* 14355 1
* 13074 17
s 14357
= 14356 14358
imp 14359 89
all 14360
imp 14361 89
imp 1480 14362
all 14363
imp 14364 89
all 14365
imp 219 490
imp 367 14367
all 14368
* 6 630
s 14370
* 14371 1
* 11749 17
s 14373
= 14372 14374
imp 14375 89
all 14376
imp 14377 89
imp 541 14378
all 14379
imp 14380 89
all 14381
imp 14382 89
imp 14369 14383
imp 482 14384
spec 560 17 1985
spec 14385 5 14386
mp 611 14387 1985
mp 618 14388 1985
+ 13079 127
= 5 14390
imp 14391 89
all 14392
imp 14393 89
imp 14394 89
imp 13647 14395
imp 14396 89
imp 814 12760
imp 798 14398
all 14399
all 14400
imp 14401 89
imp 14397 14402
imp 14403 89
imp 14404 89
all 14405
imp 14406 89
s 13786
* 545 317
+ 14409 17
* 14408 14410
+ 317 14411
= 14412 580
imp 14413 89
all 14414
imp 14415 89
imp 14416 89
imp 578 14417
imp 14418 89
* 13101 127
s 14420
* 13100 637
+ 14422 142
* 14421 14423
+ 637 14424
= 14425 639
imp 14426 89
all 14427
imp 14428 89
imp 14429 89
imp 636 14430
imp 14431 89
imp 646 14432
imp 629 14433
all 14434
all 14435
imp 14436 89
imp 14419 14437
imp 14438 89
s 440
* 302 142
+ 14441 5
* 14440 14442
+ 142 14443
spec 14405 14444 1985
= 25 545
imp 14446 89
all 14447
imp 14448 89
spec 2142 302 2143
= 143 545
imp 14451 89
all 14452
imp 14453 89
imp 2031 136
imp 6479 14455
= 143 17
imp 14457 89
all 14458
imp 14459 89
imp 123 750
imp 14460 14461
all 14462
spec 140 5 1985
spec 14463 127 14464
spec 14456 302 14465
mp 5474 14466 1985
+ 11652 1
= 14468 545
imp 14469 89
all 14470
imp 14471 89
= 143 11652
imp 14473 89
all 14474
imp 14475 89
* 51 317
= 2023 14477
imp 14478 89
all 14479
imp 14480 89
+ 14477 1
= 14482 5
imp 14483 89
all 14484
imp 14485 89
imp 14486 2031
imp 14481 14487
spec 3401 11221 3402
spec 14488 302 14489
= 127 11221
spec 9347 11221 9348
= 1 11652
spec 56 127 1985
refl 11221
law 14495
subst 14493 11221 127 14494 14496
mp 14491 14492 14497
mp 14476 14490 14498
= 143 142
imp 14500 89
all 14501
imp 14502 89
= 14482 683
imp 14504 89
all 14505
imp 14506 89
imp 2031 14507
imp 6435 14508
= 354 678
imp 14510 89
all 14511
imp 14512 89
+ 10843 1
= 14514 1046
imp 14515 89
all 14516
imp 14517 89
imp 123 14518
imp 14513 14519
all 14520
= 14514 163
imp 14522 89
all 14523
imp 14524 89
imp 123 14525
imp 611 14526
all 14527
all 14528
spec 172 51 1985
spec 14529 183 14530
spec 14521 127 14531
spec 14509 127 14532
spec 358 17 1985
mp 6431 14533 14534
spec 107 127 1985
mp 14503 14535 14536
mp 14472 14499 14537
mp 14454 14467 14538
mp 14449 14450 14539
mp 578 1985 14540
* 1 14442
+ 14542 142
* 14543 303
+ 14544 5
= 14444 14545
spec 14414 14543 1985
s 588
* 14548 14410
+ 317 14549
* 1 14410
+ 14551 317
* 14552 546
+ 14553 17
= 14550 14554
s 13648
* 13073 630
+ 14557 5
* 14556 14558
+ 630 14559
* 1 14558
+ 14561 630
* 14562 13074
+ 14563 5
= 14560 14564
all 14565
s 13671
* 13100 17
+ 14568 5
* 14567 14569
+ 17 14570
* 1 14569
+ 14572 17
* 14573 13101
+ 14574 5
= 14571 14575
all 14576
all 14577
spec 573 302 1985
spec 14578 142 14579
spec 14566 5 14580
spec 14555 1 14581
mp 14546 14547 14582
intro 14583
mp 14416 14541 14584
intro 14585
mp 14419 1985 14586
= 13726 14424
imp 14588 89
all 14589
imp 14590 89
* 12310 1
= 14592 5
imp 14593 89
all 14594
imp 14595 89
+ 805 5
= 14597 12347
imp 14598 89
all 14599
imp 14600 89
imp 14601 89
imp 12346 14602
imp 14603 89
imp 14596 14604
imp 12354 14605
+ 14557 127
* 14358 14607
= 184 12356
imp 14609 89
all 14610
imp 14611 89
+ 12361 17
= 838 14613
imp 14614 89
all 14615
imp 14616 89
imp 14617 89
imp 14612 14618
imp 14619 89
* 12356 1
= 14621 5
imp 14622 89
all 14623
imp 14624 89
+ 838 5
= 14626 14613
imp 14627 89
all 14628
imp 14629 89
imp 14630 89
imp 14612 14631
imp 14632 89
imp 14625 14633
imp 14620 14634
all 14635
= 184 12864
imp 14637 89
all 14638
imp 14639 89
+ 12869 17
= 1868 14641
imp 14642 89
all 14643
imp 14644 89
imp 14645 89
imp 14640 14646
imp 14647 89
* 12864 1
= 14649 5
imp 14650 89
all 14651
imp 14652 89
+ 1868 5
= 14654 14641
imp 14655 89
all 14656
imp 14657 89
imp 14658 89
imp 14640 14659
imp 14660 89
imp 14653 14661
imp 14648 14662
all 14663
all 14664
= 2194 580
imp 14666 89
all 14667
imp 14668 89
imp 14669 89
imp 578 14670
imp 14671 89
+ 2194 5
= 14673 580
imp 14674 89
all 14675
imp 14676 89
imp 14677 89
imp 578 14678
imp 14679 89
imp 592 14680
imp 14672 14681
all 14682
all 14683
all 14684
spec 606 630 1985
spec 14685 317 14686
spec 14665 5 14687
spec 14636 1 14688
spec 14606 14608 14689
mp 646 14690 1985
= 13726 14421
imp 14692 89
all 14693
imp 14694 89
* 904 637
s 14696
* 14697 142
s 14698
= 14592 14699
imp 14700 89
all 14701
imp 14702 89
* 14699 5
= 14592 14704
imp 14705 89
all 14706
imp 14707 89
imp 14703 14708
= 14621 17
imp 14710 89
all 14711
imp 14712 89
= 14621 69
imp 14714 89
all 14715
imp 14716 89
imp 14713 14717
all 14718
spec 387 14355 1985
spec 14719 14358 14720
spec 14709 14607 14721
* 6 637
s 14723
* 14724 1
= 14725 14699
imp 14726 89
all 14727
imp 14728 89
imp 6024 14729
spec 14730 5 1985
mp 629 14731 1985
mp 14695 14722 14732
mp 14591 14691 14733
intro 14734
intro 14735
gen 14736
gen 14737
mp 14436 14587 14738
intro 14739
mp 14439 14445 14740
intro 14741
mp 14407 1985 14742
intro 14743
gen 14744
mp 14366 14389 14745
intro 14746
dne 14747
intro 14748
intro 14749
intro 14750
gen 14751
gen 14752
gen 14753
gen 14754
mp 670 14354 14755
intro 14756
mp 578 1985 1985
intro 14758
intro 14759
mp 586 1985 14760
intro 14761
dne 14762
mp 578 1985 14763
mp 584 1985 1985
intro 14765
intro 14766
mp 586 1985 14767
intro 14768
dne 14769
= 3430 14390
imp 14771 89
all 14772
imp 14773 89
= 13648 17
imp 14775 89
all 14776
+ 637 127
+ 13106 142
= 14778 14779
imp 14780 89
all 14781
imp 14782 89
* 8 13074
+ 14784 127
= 3430 14785
spec 14781 8 1985
* 18 13101
+ 14788 142
= 7567 14789
* 5 13074
+ 14791 127
= 1 637
refl 630
law 14794
subst 14793 630 14792 1985 14795
* 17 13101
+ 14797 142
+ 14798 1
= 14799 14789
* 13101 5
= 1 14801
refl 13648
law 14803
subst 14802 13648 17 1985 14804
subst 1360 17 13648 14805 3383
+ 14798 14801
= 14807 1
* 1 4364
* 5 4364
+ 318 127
+ 14810 14811
+ 5 14812
+ 5198 14813
+ 14809 14814
+ 1 14815
= 1 14789
= 14789 1
+ 14810 318
+ 5 14819
+ 5198 14820
+ 14809 14821
+ 1 14822
+ 14823 127
* 5 4382
* 17 4382
+ 14826 7180
+ 17 14827
+ 952 14828
+ 14825 14829
+ 5 14830
+ 14831 142
= 14832 1
+ 14822 127
+ 1 14834
+ 14830 142
+ 5 14836
= 14837 8
= 14836 1
+ 14821 127
+ 14809 14840
+ 14829 142
+ 14825 14842
+ 14825 1
= 14843 14844
= 14842 1
+ 14820 127
+ 5198 14847
+ 14828 142
+ 952 14849
= 14850 8930
= 14849 1
+ 14819 127
+ 5 14853
+ 14827 142
+ 17 14855
= 14856 25
+ 14827 1
+ 14826 8988
= 14858 14859
* 127 8264
+ 14861 5
+ 14862 1
+ 14861 8
= 14863 14864
all 14865
spec 23 14810 1985
spec 14866 318 14867
spec 14860 127 14868
refl 14854
law 14870
subst 14857 14853 14812 14869 14871
+ 14828 1
+ 17 14858
= 14873 14874
+ 127 8
= 174 14876
all 14877
spec 23 5 1985
spec 14878 14819 14879
spec 14875 127 14880
subst 14852 14854 14813 14872 14881
refl 14848
law 14883
subst 14851 14847 14813 14882 14884
+ 14829 1
+ 952 14873
= 14886 14887
+ 7317 5
+ 14889 1
+ 7317 8
= 14890 14891
all 14892
spec 23 5198 1985
spec 14893 14820 14894
spec 14888 127 14895
subst 14846 14848 14814 14885 14896
refl 14841
law 14898
subst 14845 14840 14814 14897 14899
+ 14830 1
+ 14825 14886
= 14901 14902
* 17 8264
+ 14904 5
+ 14905 1
+ 14904 8
= 14906 14907
all 14908
spec 23 14809 1985
spec 14909 14821 14910
spec 14903 127 14911
subst 14839 14841 14815 14900 14912
refl 14835
law 14914
subst 14838 14834 14815 14913 14915
+ 14831 1
+ 5 14901
= 14917 14918
spec 23 1 1985
spec 22 14822 14920
spec 14919 127 14921
subst 14833 14835 14816 14916 14922
= 14789 6602
= 14788 1
+ 4364 317
+ 51 14926
* 13 14927
+ 4382 630
+ 51 14929
* 9191 14930
= 14931 1
+ 14809 5198
+ 1 14933
+ 14934 14820
+ 14825 952
+ 5 14936
+ 14937 14828
= 14938 1
+ 14933 14820
+ 1 14940
+ 14936 14828
+ 5 14942
= 14943 8
+ 14936 1
+ 14825 8930
= 14945 14946
spec 14909 5198 14910
spec 14947 14820 14948
refl 14941
law 14950
subst 14944 14940 14822 14949 14951
+ 14937 1
+ 5 14945
= 14953 14954
spec 22 14933 14920
spec 14955 14820 14956
subst 14939 14941 14823 14952 14957
* 1 14927
* 5 14927
+ 14959 14960
* 5 14930
* 17 14930
+ 14962 14963
= 14964 1
+ 14934 14960
+ 14937 14963
= 14967 14953
= 14963 1
* 5 51
* 5 14926
+ 14970 14971
* 17 14929
+ 2315 14973
= 14974 1
+ 5 14971
+ 17 14973
= 14977 25
+ 4382 1
* 17 14979
+ 14826 70
= 14980 14981
all 8327
spec 74 5 1985
spec 14983 4364 14984
spec 14982 317 14985
refl 14976
law 14987
subst 14978 14971 14819 14986 14988
+ 1 14973
= 14974 14990
refl 14972
law 14992
subst 14991 14970 5 9803 14993
subst 14975 14976 14820 14989 14994
* 17 354
+ 2315 70
= 14996 14997
spec 14983 51 14984
spec 14998 14926 14999
subst 14969 14972 14820 14995 15000
refl 14966
law 15002
subst 14968 14960 14820 15001 15003
+ 1 14963
= 14964 15005
= 14962 1
* 1 14926
+ 52 15008
* 5 14929
+ 14970 15010
= 15011 1
+ 1 15008
+ 5 15010
= 15014 8
* 5 14979
+ 14825 59
= 15016 15017
spec 74 1 1985
spec 73 4364 15019
spec 15018 317 15020
refl 15013
law 15022
subst 15015 15008 14933 15021 15023
+ 1 15010
= 15011 15025
spec 53 1 1985
refl 15009
law 15028
subst 15026 52 1 15027 15029
subst 15012 15013 14934 15024 15030
* 5 354
+ 14970 59
= 15032 15033
spec 73 51 15019
spec 15034 14926 15035
subst 15007 15009 14934 15031 15036
refl 14961
law 15038
subst 15006 14959 14934 15037 15039
subst 14965 14966 14935 15004 15040
* 9191 1
+ 59 70
= 15042 15043
spec 80 1 1985
spec 79 5 15045
spec 15044 14927 15046
subst 14932 14961 14935 15041 15047
subst 14932 14935 14823 14958 15048
* 13 13074
* 9191 13101
= 15051 15042
= 13101 1
+ 14926 51
+ 14929 51
= 15055 1
+ 51 317
+ 4364 15057
+ 4382 354
+ 51 14979
= 15059 15060
+ 8264 8
+ 8264 1
+ 5 15063
= 15062 15064
all 15065
spec 34 4364 1985
spec 15066 51 15067
spec 15061 317 15068
+ 4364 10145
+ 630 51
+ 4382 15071
= 15072 14979
spec 3433 51 3434
refl 15070
law 15075
subst 15073 10145 15057 15074 15076
+ 14929 1
+ 4382 2514
= 15078 15079
+ 8264 5
+ 15081 1
= 15082 15062
all 15083
spec 23 4364 1985
spec 15084 317 15085
spec 15080 51 15086
subst 15056 15070 15058 15077 15087
subst 15056 15058 14927 15069 15088
s 14926
= 1 15055
+ 14926 0
s 15092
+ 14929 0
s 15094
= 15095 208
add0 14926
law 15097
refl 15093
law 15099
subst 15096 15092 14926 15098 15100
addS 14926 0
law 15102
subst 15056 15093 15090 15101 15103
refl 15054
law 15105
subst 15091 15054 15090 15104 15106
= 13101 208
= 13100 1
* 10136 317
* 15057 630
= 15111 1
+ 317 4364
spec 3433 4364 3434
+ 14477 4364
* 51 630
+ 15116 4382
+ 1 4382
= 15117 15118
spec 56 317 1985
refl 15115
law 15121
subst 15119 14477 317 15120 15122
* 15057 1
+ 55 1239
= 15124 15125
+ 51 5
* 15127 1
+ 55 59
= 15128 15129
all 15130
spec 80 51 1985
spec 15131 142 15132
spec 15126 317 15133
subst 15112 15115 15113 15123 15134
subst 15112 15113 14926 15114 15135
= 13100 7206
= 678 1
= 1 10145
= 10145 1
s 8798
= 9715 208
refl 15141
law 15143
subst 15142 8798 142 2898 15144
addS 142 0
law 15146
subst 15140 15141 676 15145 15147
refl 10143
law 15149
subst 15139 10143 676 15148 15150
subst 15138 10143 10136 10148 15151
refl 13073
law 15153
subst 15137 676 10136 15152 15154
subst 15109 15110 14926 15136 15155
refl 13074
law 15157
subst 15108 13073 14926 15156 15158
subst 15053 15090 15054 15107 15159
subst 15053 15054 14927 15089 15160
refl 15050
law 15162
subst 15052 13074 14927 15161 15163
= 14788 13106
refl 14784
law 15166
subst 15165 8 13 9213 15167
subst 14925 15050 14928 15164 15168
subst 14925 14928 14823 15049 15169
refl 14785
law 15171
subst 14924 14784 14823 15170 15172
subst 14818 14824 14816 14923 15173
subst 14817 14785 14816 15174 15172
+ 14813 14934
+ 7180 142
+ 14826 15177
+ 17 15178
+ 15179 14937
= 15180 1
+ 5198 14812
+ 14809 15182
+ 1 15183
+ 5 15184
+ 952 15178
+ 14825 15186
+ 5 15187
+ 17 15188
= 15189 1
+ 5 15183
+ 1 15191
+ 17 15187
+ 5 15193
= 15194 8
= 15193 1
+ 5 15182
+ 14809 15197
+ 17 15186
+ 14825 15199
= 15200 14844
+ 17 8930
+ 952 25
= 15202 15203
+ 5 128
= 14876 15205
all 15206
spec 34 5 1985
spec 15207 5198 15208
spec 15204 14812 15209
refl 15198
law 15211
subst 15201 15197 14814 15210 15212
+ 17 14844
+ 14825 25
= 15214 15215
spec 15207 14809 15208
spec 15216 15182 15217
subst 15196 15198 14815 15213 15218
refl 15192
law 15220
subst 15195 15191 14815 15219 15221
spec 15207 1 15208
spec 32 15183 15223
subst 15190 15192 14816 15222 15224
+ 14812 14934
+ 5 15226
+ 15178 14937
+ 17 15228
= 15229 25
= 15228 1
+ 5198 14811
+ 14809 15232
+ 1 15233
+ 14810 15234
+ 952 15177
+ 14825 15236
+ 5 15237
+ 14826 15238
= 15239 1
+ 14810 15233
+ 1 15241
+ 14826 15237
+ 5 15243
= 15244 8
= 15243 1
+ 14810 15232
+ 14809 15247
+ 14826 15236
+ 14825 15249
= 15250 14844
+ 14826 8930
+ 14826 1
+ 952 15253
= 15252 15254
+ 14861 1
+ 5 15256
= 14864 15257
all 15258
spec 34 14810 1985
spec 15259 5198 15260
spec 15255 14811 15261
refl 15248
law 15263
subst 15251 15247 15182 15262 15264
+ 14826 14844
+ 14825 15253
= 15266 15267
spec 15259 14809 15260
spec 15268 15232 15269
subst 15246 15248 15183 15265 15270
refl 15242
law 15272
subst 15245 15241 15183 15271 15273
+ 14826 8
+ 5 15253
= 15275 15276
spec 15259 1 15260
spec 15277 15233 15278
subst 15240 15242 15184 15274 15279
+ 14811 14934
+ 14810 15281
+ 15177 14937
+ 14826 15283
= 15284 15253
= 15283 1
+ 14809 8928
+ 1 15287
+ 318 15288
+ 952 142
+ 14825 15290
+ 5 15291
+ 7180 15292
= 15293 1
+ 318 15287
+ 1 15295
+ 7180 15291
+ 5 15297
= 15298 8
= 15297 1
+ 318 8928
+ 14809 15301
+ 7180 15290
+ 14825 15303
= 15304 14844
+ 7180 8930
+ 952 8988
= 15306 15307
+ 4647 8
+ 4647 1
+ 5 15310
= 15309 15311
all 15312
spec 34 318 1985
spec 15313 5198 15314
spec 15308 127 15315
refl 15302
law 15317
subst 15305 15301 15232 15316 15318
+ 7180 14844
+ 14825 8988
= 15320 15321
spec 15313 14809 15314
spec 15322 8928 15323
subst 15300 15302 15233 15319 15324
refl 15296
law 15326
subst 15299 15295 15233 15325 15327
+ 7180 8
+ 5 8988
= 15329 15330
spec 15313 1 15314
spec 15331 15287 15332
subst 15294 15296 15234 15328 15333
+ 127 14934
+ 318 15335
+ 142 14937
+ 7180 15337
= 15338 8988
= 15337 1
+ 127 14933
+ 1 15341
+ 142 14936
+ 5 15343
= 15344 8
= 15343 1
+ 14809 8941
+ 14825 8943
= 15348 14844
refl 15347
law 15350
subst 15349 8941 8928 8946 15351
+ 142 14844
+ 14825 143
= 15353 15354
+ 317 8
+ 5 2023
= 15356 15357
all 15358
spec 34 127 1985
spec 15359 14809 15360
spec 15355 5198 15361
subst 15346 15347 15287 15352 15362
refl 15342
law 15364
subst 15345 15341 15287 15363 15365
spec 15359 1 15360
spec 8936 14933 15367
subst 15340 15342 15288 15366 15368
refl 15336
law 15370
subst 15339 15335 15288 15369 15371
+ 15177 1
+ 7180 143
= 15373 15374
+ 4647 5
+ 15376 1
= 15377 15309
all 15378
spec 23 318 1985
spec 15379 127 15380
spec 15375 14934 15381
subst 15286 15336 15289 15372 15382
subst 15286 15289 15234 15334 15383
refl 15282
law 15385
subst 15285 15281 15234 15384 15386
+ 15178 1
+ 14826 15373
= 15388 15389
spec 14866 14811 14867
spec 15390 14934 15391
subst 15231 15282 15235 15387 15392
subst 15231 15235 15184 15280 15393
refl 15227
law 15395
subst 15230 15226 15184 15394 15396
+ 15179 1
+ 17 15388
= 15398 15399
spec 14878 14812 14879
spec 15400 14934 15401
subst 15181 15227 15185 15397 15402
subst 15181 15185 14816 15225 15403
+ 14813 13648
+ 15179 14801
= 15406 15398
= 14801 1
* 14927 1
* 14930 5
= 15410 1
* 14926 1
+ 55 15412
* 14929 5
+ 283 15414
= 15415 1
+ 1 15412
+ 5 15414
= 15418 8
= 15414 1
+ 5251 1239
* 4382 5
+ 15422 1301
= 15423 1
+ 14809 1239
+ 14825 1301
= 15426 14844
refl 15425
law 15428
subst 15427 1239 5198 8964 15429
= 15423 9494
= 15422 1
* 142 5198
* 317 952
= 15434 1
* 5224 317
* 318 1
* 5 1239
= 15437 15438
spec 85 142 5321
spec 15439 317 15440
* 259 317
* 1236 630
= 15443 7206
spec 5199 1 5200
refl 15442
law 15446
subst 15444 259 5224 15445 15447
= 1 15443
spec 5424 1 5425
spec 5236 317 15450
subst 15449 15442 15433 15451 15447
subst 15435 15442 15436 15448 15452
subst 15435 15436 14809 15441 15453
* 317 1301
= 15455 1239
refl 5252
law 15457
subst 15456 1239 5198 8964 15458
* 4382 1
* 317 1304
= 15460 15461
spec 5424 317 5425
spec 15462 1 15463
subst 15432 5252 15433 15459 15464
subst 15432 15433 14809 15454 15465
refl 15421
law 15467
subst 15431 5251 14809 15466 15468
subst 15424 15425 14933 15430 15469
* 14929 1
+ 15460 1304
= 15471 15472
* 15081 1
* 8264 1
+ 15475 59
= 15474 15476
all 15477
spec 80 4364 1985
spec 15478 317 15479
spec 15473 1 15480
subst 15420 15421 14933 15470 15481
refl 15417
law 15483
subst 15419 15412 14933 15482 15484
+ 1 15414
= 15415 15486
spec 56 1 1985
refl 15413
law 15489
subst 15487 55 1 15488 15490
subst 15416 15417 14934 15485 15491
* 14930 1
+ 55 15471
= 15493 15494
spec 15131 14926 15132
spec 15495 1 15496
subst 15411 15413 14934 15492 15497
= 14801 64
subst 15499 13074 14927 15161 14804
subst 15408 15409 14934 15498 15500
refl 15405
law 15502
subst 15407 13648 14934 15501 15503
+ 1 14801
= 14807 15505
= 14798 1
= 14798 6602
= 14797 1
= 14797 70
refl 14791
law 15511
subst 15510 13074 14927 15161 15512
subst 15509 14960 14820 15001 15513
refl 14792
law 15515
subst 15508 14791 14820 15514 15516
subst 15507 14847 14813 14882 15517
+ 14792 13648
refl 15519
law 15520
subst 15506 14792 14813 15518 15521
subst 14808 15405 15176 15504 15522
subst 14808 15176 14816 15404 15523
subst 14808 14816 14785 15175 15524
subst 14800 13648 17 14806 15525
subst 14790 14792 630 14796 15526
mp 14786 14787 15527
intro 15528
mp 14783 1985 15529
intro 15530
gen 15531
mp 14777 1985 15532
intro 15533
dne 15534
mp 14774 1985 15535
intro 15536
gen 15537
mp 583 14770 15538
intro 15539
dne 15540
mp 597 14764 15541
intro 15542
intro 15543
intro 15544
gen 15545
gen 15546
gen 15547
gen 15548
gen 15549
mp 607 14757 15550
intro 15551
* 781 1513
+ 127 15553
= 15554 1
* 1 4926
* 127 127
* 17 15557
* 1 15558
+ 17 1658
+ 5 15560
+ 15559 15561
+ 5304 15562
+ 15556 15563
+ 64 15564
* 5 1513
+ 15566 127
* 15567 676
+ 15568 17
= 1 15569
= 15569 1
+ 15559 15560
+ 5304 15572
+ 15556 15573
+ 64 15574
+ 15575 5
* 5 1653
* 142 142
* 127 15578
* 5 15579
+ 127 1303
+ 15580 15581
+ 5203 15582
+ 15577 15583
+ 4701 15584
+ 15585 17
= 15586 1
+ 15574 5
+ 64 15588
+ 15584 17
+ 4701 15590
+ 4701 1
= 15591 15592
= 15590 1
+ 15573 5
+ 15556 15595
+ 15583 17
+ 15577 15597
+ 15577 1
= 15598 15599
= 15597 1
+ 15572 5
+ 5304 15602
+ 15582 17
+ 5203 15604
+ 5203 1
= 15605 15606
= 15604 1
+ 15560 5
+ 15559 15609
+ 15581 17
+ 15580 15611
+ 15580 1
= 15612 15613
= 15611 1
+ 5 1658
+ 17 15616
+ 127 25
+ 17 128
= 15618 15619
spec 8937 5 8938
spec 15620 1658 15621
+ 1658 5
+ 17 15623
+ 1303 17
+ 127 15625
= 15626 128
spec 8341 5 8342
refl 15624
law 15629
subst 15627 15623 15616 15628 15630
+ 15581 1
+ 127 8241
= 15632 15633
spec 8955 1658 8956
spec 15634 5 15635
subst 15615 15624 15617 15631 15636
subst 15615 15617 15561 15622 15637
refl 15610
law 15639
subst 15614 15609 15561 15638 15640
+ 15582 1
+ 15580 15632
= 15642 15643
* 317 317
* 142 15645
* 17 15646
+ 15647 5
+ 15648 1
+ 15647 8
= 15649 15650
all 15651
spec 23 15559 1985
spec 15652 15560 15653
spec 15644 5 15654
subst 15608 15610 15562 15641 15655
refl 15603
law 15657
subst 15607 15602 15562 15656 15658
+ 15583 1
+ 5203 15642
= 15660 15661
* 17 4364
+ 15663 5
+ 15664 1
+ 15663 8
= 15665 15666
all 15667
spec 23 5304 1985
spec 15668 15572 15669
spec 15662 5 15670
subst 15601 15603 15563 15659 15671
refl 15596
law 15673
subst 15600 15595 15563 15672 15674
+ 15584 1
+ 15577 15660
= 15676 15677
* 17 912
+ 15679 5
+ 15680 1
+ 15679 8
= 15681 15682
all 15683
spec 23 15556 1985
spec 15684 15573 15685
spec 15678 5 15686
subst 15594 15596 15564 15675 15687
refl 15589
law 15689
subst 15593 15588 15564 15688 15690
+ 15585 1
+ 4701 15676
= 15692 15693
+ 15623 1
+ 1658 8
= 15695 15696
all 15697
spec 23 64 1985
spec 15698 15574 15699
spec 15694 5 15700
subst 15587 15589 15565 15691 15701
= 15569 42
= 15568 1
+ 5304 17
+ 64 15705
* 15706 10092
+ 5203 127
+ 4701 15708
* 15709 10136
= 15710 1
+ 64 15556
+ 15712 15573
+ 4701 15577
+ 15714 1
+ 4701 15599
= 15715 15716
spec 15698 15556 15699
spec 15717 15573 15718
* 64 10092
* 15705 10092
+ 15720 15721
* 4701 10136
* 15708 10136
+ 15723 15724
= 15725 1
+ 15712 15721
+ 15714 15724
= 15728 15715
= 15724 1
+ 5304 15559
+ 15731 15560
+ 5203 15580
+ 15733 1
+ 5203 15613
= 15734 15735
spec 15668 15559 15669
spec 15736 15560 15737
* 5304 10092
* 17 10092
+ 15739 15740
* 5203 10136
* 127 10136
+ 15742 15743
= 15744 1
+ 15731 15740
+ 15733 15743
= 15747 15734
= 15743 1
+ 2315 1658
+ 2798 1303
= 15751 8320
refl 15750
law 15753
subst 15752 2315 17 2800 15754
* 127 354
+ 2798 376
= 15756 15757
spec 8331 51 8332
spec 15758 127 15759
subst 15749 15750 15560 15755 15760
refl 15746
law 15762
subst 15748 15740 15560 15761 15763
+ 1 15743
= 15744 15765
= 15742 1
* 5304 51
* 5304 127
+ 15768 15769
* 5203 51
* 5203 142
+ 15771 15772
= 15773 1
+ 5304 15769
+ 5203 15772
= 15776 15606
= 15772 1
* 1658 127
* 1 15779
* 1303 142
* 5 15781
= 15782 59
spec 5373 127 5374
refl 15780
law 15785
subst 15783 15779 15558 15784 15786
* 5203 1
* 5 5371
= 15788 15789
spec 85 1658 5321
spec 15790 127 15791
subst 15778 15780 15559 15787 15792
refl 15775
law 15794
subst 15777 15769 15559 15793 15795
+ 1 15772
= 15773 15797
spec 53 5304 1985
refl 15770
law 15800
subst 15798 15768 5304 15799 15801
subst 15774 15775 15731 15796 15802
* 5203 354
+ 15771 15788
= 15804 15805
* 15663 8
* 15663 5
* 15663 1
+ 15808 15809
= 15807 15810
all 15811
spec 74 5304 1985
spec 15812 51 15813
spec 15806 127 15814
subst 15767 15770 15731 15803 15815
refl 15741
law 15817
subst 15766 15739 15731 15816 15818
subst 15745 15746 15732 15764 15819
* 15708 1
+ 15788 376
= 15821 15822
* 15664 1
+ 15809 59
= 15824 15825
all 15826
spec 80 5304 1985
spec 15827 17 15828
spec 15823 10092 15829
subst 15730 15741 15732 15820 15830
subst 15730 15732 15573 15738 15831
refl 15727
law 15833
subst 15729 15721 15573 15832 15834
+ 1 15724
= 15725 15836
= 15723 1
* 64 51
* 64 127
+ 15839 15840
* 4701 51
* 4701 142
+ 15842 15843
= 15844 1
+ 64 15840
+ 4701 15843
= 15847 15592
* 4701 1
* 5 70
= 15849 15850
spec 85 5 5321
spec 15851 127 15852
refl 15846
law 15854
subst 15848 15840 15556 15853 15855
+ 1 15843
= 15844 15857
spec 53 64 1985
refl 15841
law 15860
subst 15858 15839 64 15859 15861
subst 15845 15846 15712 15856 15862
* 4701 354
+ 15842 15849
= 15864 15865
* 1658 8
* 1658 5
+ 15868 5343
= 15867 15869
all 15870
spec 74 64 1985
spec 15871 51 15872
spec 15866 127 15873
subst 15838 15841 15712 15863 15874
refl 15722
law 15876
subst 15837 15720 15712 15875 15877
subst 15726 15727 15713 15835 15878
* 15709 1
+ 15849 15821
= 15880 15881
* 15623 1
+ 5343 59
= 15883 15884
all 15885
spec 80 64 1985
spec 15886 15705 15887
spec 15882 10092 15888
subst 15711 15722 15713 15879 15889
subst 15711 15713 15575 15719 15890
* 15706 421
* 15709 676
= 15893 15880
= 676 1
spec 7188 51 7189
= 1 10143
= 10143 1
= 15141 208
refl 10116
law 15900
subst 15899 5968 127 5970 15901
addS 127 0
law 15903
subst 15898 10116 421 15902 15904
refl 10112
law 15906
subst 15897 10112 421 15905 15907
subst 15895 10112 10092 15896 15908
refl 15892
law 15910
subst 15894 421 10092 15909 15911
* 1 676
= 15568 15913
= 15567 1
+ 64 5304
+ 15916 17
+ 4701 5203
+ 15918 1
+ 4701 15606
= 15919 15920
spec 15698 5304 15699
spec 15921 17 15922
= 15567 7567
= 15566 1
* 1 15616
* 5 25
+ 4701 59
= 15927 15928
spec 73 5 15019
spec 15929 1658 15930
= 15566 59
= 1513 1
= 1513 42
refl 563
law 15935
subst 15934 471 1658 5313 15936
subst 15933 15623 15616 15628 15937
refl 566
law 15939
subst 15932 563 15616 15938 15940
subst 15925 15926 15916 15931 15941
refl 567
law 15943
subst 15924 566 15916 15942 15944
subst 15915 15917 15706 15923 15945
refl 568
law 15947
subst 15914 567 15706 15946 15948
subst 15704 15892 15707 15912 15949
subst 15704 15707 15575 15891 15950
refl 569
law 15952
subst 15703 568 15575 15951 15953
subst 15571 15576 15565 15702 15954
subst 15570 569 15565 15955 15953
+ 15559 15616
+ 5304 15957
+ 15556 15958
+ 64 15959
+ 17 15960
+ 17 1303
+ 15580 15962
+ 5203 15963
+ 15577 15964
+ 4701 15965
+ 127 15966
= 15967 1
+ 17 15959
+ 64 15969
+ 127 15965
+ 4701 15971
= 15972 15592
= 15971 1
+ 17 15958
+ 15556 15975
+ 127 15964
+ 15577 15977
= 15978 15599
= 15977 1
+ 17 15957
+ 5304 15981
+ 127 15963
+ 5203 15983
= 15984 15606
= 15983 1
+ 15559 15617
+ 127 15962
+ 15580 15988
= 15989 15613
refl 15987
law 15991
subst 15990 15617 15561 15622 15992
+ 127 15613
+ 15580 128
= 15994 15995
spec 8937 15559 8938
spec 15996 15616 15997
subst 15986 15987 15562 15993 15998
refl 15982
law 16000
subst 15985 15981 15562 15999 16001
+ 127 15606
+ 5203 128
= 16003 16004
spec 8937 5304 8938
spec 16005 15957 16006
subst 15980 15982 15563 16002 16007
refl 15976
law 16009
subst 15979 15975 15563 16008 16010
+ 127 15599
+ 15577 128
= 16012 16013
spec 8937 15556 8938
spec 16014 15958 16015
subst 15974 15976 15564 16011 16016
refl 15970
law 16018
subst 15973 15969 15564 16017 16019
+ 127 15592
+ 4701 128
= 16021 16022
spec 8937 64 8938
spec 16023 15959 16024
subst 15968 15970 15565 16020 16025
= 15554 128
= 15553 1
+ 1 1073
+ 51 16029
* 16030 15616
+ 5 4927
+ 51 16032
* 16033 15962
= 16034 1
+ 15556 15731
+ 64 16036
+ 15616 16037
+ 15577 15733
+ 4701 16039
+ 15962 16040
= 16041 1
+ 15559 1658
+ 5304 16043
+ 15556 16044
+ 64 16045
+ 5 16046
+ 15580 1303
+ 5203 16048
+ 15577 16049
+ 4701 16050
+ 17 16051
= 16052 1
+ 5 16045
+ 64 16054
+ 17 16050
+ 4701 16056
= 16057 15592
= 16056 1
+ 5 16044
+ 15556 16060
+ 17 16049
+ 15577 16062
= 16063 15599
= 16062 1
+ 5 16043
+ 5304 16066
+ 17 16048
+ 5203 16068
= 16069 15606
+ 17 15613
+ 15580 25
= 16071 16072
spec 15207 15559 15208
spec 16073 1658 16074
refl 16067
law 16076
subst 16070 16066 15957 16075 16077
+ 17 15606
+ 5203 25
= 16079 16080
spec 15207 5304 15208
spec 16081 16043 16082
subst 16065 16067 15958 16078 16083
refl 16061
law 16085
subst 16064 16060 15958 16084 16086
+ 17 15599
+ 15577 25
= 16088 16089
spec 15207 15556 15208
spec 16090 16044 16091
subst 16059 16061 15959 16087 16092
refl 16055
law 16094
subst 16058 16054 15959 16093 16095
+ 17 15592
+ 4701 25
= 16097 16098
spec 15207 64 15208
spec 16099 16045 16100
subst 16053 16055 15960 16096 16101
+ 1658 16037
+ 5 16103
+ 1303 16040
+ 17 16105
= 16106 25
= 16105 1
+ 1658 16036
+ 64 16109
+ 1303 16039
+ 4701 16111
= 16112 15592
= 16111 1
+ 1658 15731
+ 15556 16115
+ 1303 15733
+ 15577 16117
= 16118 15599
= 16117 1
+ 1658 15559
+ 5304 16121
+ 1303 15580
+ 5203 16123
= 16124 15606
spec 8341 15559 8342
refl 16122
law 16127
subst 16125 16121 16043 16126 16128
+ 1303 15606
+ 5203 8241
= 16130 16131
+ 4364 8
+ 5 8262
= 16133 16134
all 16135
spec 34 1658 1985
spec 16136 5304 16137
spec 16132 15559 16138
subst 16120 16122 16044 16129 16139
refl 16116
law 16141
subst 16119 16115 16044 16140 16142
+ 1303 15599
+ 15577 8241
= 16144 16145
spec 16136 15556 16137
spec 16146 15731 16147
subst 16114 16116 16045 16143 16148
refl 16110
law 16150
subst 16113 16109 16045 16149 16151
+ 1303 15592
+ 4701 8241
= 16153 16154
spec 16136 64 16137
spec 16155 16036 16156
subst 16108 16110 16046 16152 16157
refl 16104
law 16159
subst 16107 16103 16046 16158 16160
+ 15962 1
+ 17 8241
= 16162 16163
spec 14878 1658 14879
spec 16164 16037 16165
subst 16042 16104 16047 16161 16166
subst 16042 16047 15960 16102 16167
* 51 15616
* 16029 15616
+ 16169 16170
* 51 15962
* 16032 15962
+ 16172 16173
= 16174 1
+ 15616 16170
+ 15962 16173
= 16177 16162
= 16173 1
+ 15556 15559
+ 15916 16180
+ 15577 15580
+ 15918 16182
= 16183 1
+ 5304 16180
+ 64 16185
+ 5203 16182
+ 4701 16187
= 16188 15592
+ 5203 15599
+ 15577 15606
= 16190 16191
+ 15663 1
+ 5 16193
= 15666 16194
all 16195
spec 34 5304 1985
spec 16196 15556 16197
spec 16192 15559 16198
refl 16186
law 16200
subst 16189 16185 16036 16199 16201
spec 15921 16180 15922
subst 16184 16186 16037 16202 16203
* 1073 15616
+ 15926 16205
* 5 15962
* 4927 15962
+ 16207 16208
= 16209 1
+ 15916 16205
+ 15918 16208
= 16212 15919
= 16208 1
* 1073 5
* 1073 1658
+ 16215 16216
* 4927 17
* 4927 1303
+ 16218 16219
= 16220 1
+ 15556 16216
+ 15577 16219
= 16223 15599
= 16219 1
* 127 1658
* 1 16226
* 142 1303
* 5 16228
= 16229 59
= 16228 1
* 471 127
* 1512 142
= 16233 5224
refl 16232
law 16235
subst 16234 471 1658 5313 16236
= 1 16233
* 142 376
= 5291 16239
spec 5237 17 5238
spec 16240 127 16241
subst 16238 16232 16226 16242 16236
subst 16231 16232 15779 16237 16243
subst 16231 15779 15558 15784 16244
refl 16227
law 16246
subst 16230 16226 15558 16245 16247
spec 5320 1658 5322
subst 16225 16227 15559 16248 16249
refl 16222
law 16251
subst 16224 16216 15559 16250 16252
+ 1 16219
= 16220 16254
= 16218 1
* 1 163
* 5 161
= 16258 59
refl 16257
law 16260
subst 16259 163 4926 5227 16261
spec 5320 5 5322
subst 16256 16257 15556 16262 16263
refl 16217
law 16265
subst 16255 16215 15556 16264 16266
subst 16221 16222 16180 16253 16267
* 4927 25
+ 16218 5318
= 16269 16270
* 1648 8
* 1648 5
* 1648 1
+ 16273 16274
= 16272 16275
all 16276
spec 74 1073 1985
spec 16277 5 16278
spec 16271 1658 16279
subst 16214 16217 16180 16268 16280
refl 16211
law 16282
subst 16213 16205 16180 16281 16283
+ 1 16208
= 16209 16285
refl 16206
law 16287
subst 16286 15926 15916 15931 16288
subst 16210 16211 16181 16284 16289
* 16032 1
+ 59 5318
= 16291 16292
spec 79 1073 15045
spec 16293 15616 16294
subst 16179 16206 16181 16290 16295
subst 16179 16181 16037 16204 16296
refl 16176
law 16298
subst 16178 16170 16037 16297 16299
+ 1 16173
= 16174 16301
= 16172 1
* 51 1658
+ 283 16304
* 51 1303
+ 10843 16306
= 16307 1
+ 5 16304
+ 17 16306
= 16310 25
spec 56 1658 1985
refl 16309
law 16313
subst 16311 16304 1658 16312 16314
+ 1 16306
= 16307 16316
spec 56 5 1985
refl 16305
law 16319
subst 16317 283 5 16318 16320
subst 16308 16309 15616 16315 16321
* 51 25
+ 10843 55
= 16323 16324
* 51 8
+ 283 55
= 16326 16327
all 16328
spec 74 51 1985
spec 16329 5 16330
spec 16325 1658 16331
subst 16303 16305 15616 16322 16332
refl 16171
law 16334
subst 16302 16169 15616 16333 16335
subst 16175 16176 16038 16300 16336
* 16033 1
+ 55 16291
= 16338 16339
spec 15131 16029 15132
spec 16340 15616 16341
subst 16035 16171 16038 16337 16342
subst 16035 16038 15960 16168 16343
* 16030 563
* 16033 1513
= 16346 16338
refl 16345
law 16348
subst 16347 563 15616 15938 16349
* 1 1513
= 15553 16351
= 781 1
+ 16029 51
+ 16032 51
= 16355 1
+ 51 1073
+ 1 16357
+ 5 354
+ 51 8
= 16359 16360
spec 34 1 1985
spec 33 51 16362
spec 16361 1073 16363
+ 1073 51
+ 1 16365
+ 4927 51
+ 5 16367
= 16368 8
+ 4927 1
+ 1 4927
= 16370 16371
spec 15 1073 1985
spec 16372 51 16373
refl 16366
law 16375
subst 16369 16365 16357 16374 16376
+ 16032 1
+ 5 16370
= 16378 16379
spec 22 1073 14920
spec 16380 51 16381
subst 16356 16366 16358 16377 16382
subst 16356 16358 16030 16364 16383
s 16029
= 1 16355
+ 16029 0
s 16387
+ 16032 0
s 16389
= 16390 208
add0 16029
law 16392
refl 16388
law 16394
subst 16391 16387 16029 16393 16395
addS 16029 0
law 16397
subst 16356 16388 16385 16396 16398
refl 16354
law 16400
subst 16386 16354 16385 16399 16401
= 781 208
= 683 1
* 10092 1
* 10136 5
= 16406 1
+ 55 376
+ 283 257
= 16409 1
+ 1 376
+ 5 257
= 16412 8
refl 16411
law 16414
subst 16413 376 1073 5327 16415
+ 1 257
= 16409 16417
refl 16408
law 16419
subst 16418 55 1 15488 16420
subst 16410 16411 16029 16416 16421
* 10136 1
+ 55 259
= 16423 16424
spec 15131 127 15132
spec 16425 1 16426
subst 16407 16408 16029 16422 16427
= 683 64
refl 426
law 16430
subst 16429 421 10092 15909 16431
subst 16404 16405 16029 16428 16432
refl 562
law 16434
subst 16403 426 16029 16433 16435
subst 16353 16385 16354 16402 16436
subst 16353 16354 16030 16384 16437
refl 564
law 16439
subst 16352 562 16030 16438 16440
subst 16028 16345 16031 16350 16441
subst 16028 16031 15960 16344 16442
refl 565
law 16444
subst 16027 564 15960 16443 16445
subst 15555 15961 15565 16026 16446
subst 15555 15565 569 15956 16447
gen 16448
gen 16449
gen 16450
gen 16451
mp 574 15552 16452
intro 16453
imp 541 14362
all 16455
imp 16456 89
all 16457
imp 16458 89
imp 219 16459
all 16460
spec 16460 1 1985
spec 107 1 1985
mp 107 16462 16463
intro 16464
imp 425 14362
all 16466
imp 16467 89
all 16468
imp 16469 89
imp 249 16470
imp 16460 16471
all 16472
= 7 0
imp 16474 89
all 16475
imp 16476 89
imp 16477 552
all 16478
imp 16479 89
all 16480
imp 16481 89
imp 112 16482
ind 16460
s 6496
* 16485 1
* 303 0
s 16487
= 16486 16488
imp 16489 89
all 16490
imp 16491 89
imp 16477 16492
all 16493
spec 16480 0 1985
spec 196 1 1985
imp 112 201
imp 301 16497
spec 5580 0 5581
spec 16498 1 16499
mp 16477 16500 1985
mp 112 16501 6705
mp 195 16496 16502
intro 16503
dne 16504
intro 16505
gen 16506
mp 16494 16495 16507
intro 16508
intro 16509
mp 16483 16484 16510
spec 13607 5 13608
mp 117 16512 13610
mp 249 16513 1985
mp 219 1985 16514
* 13101 17
s 16516
= 14372 16517
imp 16518 89
all 16519
imp 16520 89
imp 5565 16521
all 16522
imp 16523 89
all 16524
imp 16525 89
* 502 5
= 16527 14556
imp 16528 89
all 16529
imp 16530 89
imp 16531 89
all 16532
* 632 5
= 16534 14567
imp 16535 89
all 16536
imp 16537 89
imp 16538 89
all 16539
imp 16540 89
imp 1480 16541
imp 14503 16542
imp 13099 16543
imp 1836 16544
imp 6487 3866
imp 367 16546
all 16547
* 800 5
s 14592
= 16549 16550
imp 16551 89
all 16552
imp 16553 89
imp 16554 89
all 16555
imp 16556 89
imp 249 16557
imp 3423 16558
imp 16548 16559
imp 5657 16560
all 16561
imp 486 3912
imp 367 16563
all 16564
* 833 5
* 12430 1
s 16567
= 16566 16568
imp 16569 89
all 16570
imp 16571 89
imp 16572 89
all 16573
imp 16574 89
imp 249 16575
imp 497 16576
imp 16565 16577
imp 2272 16578
all 16579
all 16580
spec 518 127 1985
spec 16581 17 16582
spec 16562 17 16583
spec 16545 5 16584
mp 482 16585 1985
mp 493 16586 1985
spec 107 17 1985
mp 5458 16587 16588
mp 855 16589 1985
* 14697 17
s 16591
= 14725 16592
imp 16593 89
all 16594
imp 16595 89
imp 8076 16596
all 16597
imp 16598 89
all 16599
imp 16600 89
= 7 904
imp 16602 89
all 16603
imp 16604 89
* 13358 1
* 13389 17
s 16607
= 16606 16608
imp 16609 89
all 16610
imp 16611 89
imp 16605 16612
all 16613
imp 16614 89
all 16615
imp 16616 89
* 142 16592
+ 16618 17
* 14697 16619
s 16620
= 14725 16621
imp 16622 89
all 16623
imp 16624 89
imp 8076 16625
all 16626
* 17 14556
+ 16628 1
spec 16615 16629 1985
* 833 1
= 16631 5
imp 16632 89
all 16633
imp 16634 89
s 14801
* 14421 16636
* 127 16636
+ 16638 5
* 13101 16639
s 16640
= 1 16621
* 14697 1
s 16643
* 142 16644
+ 16645 1
* 14697 16646
s 16647
* 14699 16644
= 16648 16649
* 13389 1
s 16651
* 5 16652
+ 16653 1
* 13389 16654
s 16655
* 13389 5
s 16657
* 16658 16652
= 16656 16659
all 16660
spec 529 13101 1985
spec 16661 127 16662
spec 16650 5 16663
refl 16641
law 16665
subst 16642 16641 16637 16664 16666
imp 5878 89
* 14699 16592
= 14725 16669
imp 16670 89
all 16671
imp 16672 89
* 13389 317
s 16674
= 16631 16675
imp 16676 89
all 16677
imp 16678 89
* 16675 5
= 16631 16680
imp 16681 89
all 16682
imp 16683 89
imp 16679 16684
= 14649 17
imp 16686 89
all 16687
imp 16688 89
= 14649 69
imp 16690 89
all 16691
imp 16692 89
imp 16689 16693
all 16694
* 208 630
s 16696
spec 387 16697 1985
spec 16695 14421 16698
spec 16685 16636 16699
= 16606 16675
imp 16701 89
all 16702
imp 16703 89
imp 6024 16704
spec 16705 1 1985
spec 225 1 1985
spec 224 142 16707
spec 389 142 5566
mp 8076 16709 1985
mp 3376 16708 16710
mp 16668 16711 1985
mp 1521 16706 16712
mp 14729 16700 16713
mp 16673 1985 16714
intro 16715
* 13389 127
s 16717
* 16675 16718
= 16606 16719
imp 16720 89
all 16721
imp 16722 89
subst 4541 1 142 1985 4553
* 904 805
s 16725
* 16726 1
= 16727 5
imp 16728 89
all 16729
imp 16730 89
* 16636 14421
= 1 16669
* 14699 1
* 1 14699
= 16734 16735
spec 66 14421 1985
spec 16736 16636 16737
refl 16637
law 16739
subst 16733 16637 16732 16738 16740
* 12400 1
= 16742 16592
imp 16743 89
all 16744
imp 16745 89
= 16727 16718
imp 16747 89
all 16748
imp 16749 89
* 16718 5
= 16727 16751
imp 16752 89
all 16753
imp 16754 89
imp 16750 16755
* 2120 838
s 16757
* 16758 1
= 16759 17
imp 16760 89
all 16761
imp 16762 89
= 16759 69
imp 16764 89
all 16765
imp 16766 89
imp 16763 16767
all 16768
spec 387 12371 1985
spec 16769 16636 16770
spec 16756 14421 16771
* 12371 17
= 16773 16636
spec 16744 17 1985
mp 16774 16775 1985
intro 16776
mp 16746 16772 16777
subst 16731 16732 16637 16741 16778
subst 16723 142 1 16724 16779
mp 16673 1985 16780
intro 16781
mp 16668 16716 16782
intro 16783
dne 16784
subst 16635 16637 16641 16667 16785
intro 16786
gen 16787
mp 16627 16630 16788
intro 16789
mp 16617 1985 16790
intro 16791
gen 16792
mp 16530 1985 16793
intro 16794
dne 16795
mp 16601 1985 16796
intro 16797
gen 16798
mp 16533 16590 16799
intro 16800
dne 16801
mp 16526 1985 16802
intro 16803
gen 16804
mp 16458 16515 16805
intro 16806
dne 16807
intro 16808
intro 16809
gen 16810
mp 16473 16511 16811
mp 16461 16465 16812
intro 16813
intro 16814
gen 16815
gen 16816
mp 561 16454 16817
intro 16818
s 163
* 17 16820
+ 16821 5
* 127 16822
s 16823
= 16824 1
* 17 17
* 5 16826
* 1 16827
+ 4730 4701
+ 16828 16829
+ 51 16830
s 471
* 16832 16820
= 1 16833
= 16833 1
+ 51 4701
+ 51 4730
* 16836 16837
+ 51 1658
+ 51 4926
* 16839 16840
= 16841 1
+ 16828 4701
+ 16837 16843
* 5 15558
+ 16845 1658
+ 16840 16846
= 16847 1
+ 4730 16843
+ 51 16849
+ 4926 16846
+ 51 16851
= 16852 354
+ 16845 1
+ 4926 16854
+ 4926 1
+ 16845 16856
= 16855 16857
+ 1653 8
+ 1653 1
+ 5 16860
= 16859 16861
all 16862
spec 34 4730 1985
spec 16863 16828 16864
spec 16858 4701 16865
refl 16850
law 16867
subst 16853 16849 16830 16866 16868
+ 16840 1
+ 51 16856
= 16870 16871
+ 15127 1
= 16873 16360
all 16874
spec 23 51 1985
spec 16875 4730 16876
spec 16872 16843 16877
subst 16848 16850 16831 16869 16878
* 51 16837
* 4701 16837
+ 16880 16881
* 51 16840
* 1658 16840
+ 16883 16884
= 16885 1
+ 16837 16881
+ 16840 16884
= 16888 16870
= 16884 1
+ 4701 16828
+ 1658 1
+ 1 1658
= 16892 16893
spec 15 4701 1985
spec 16894 16828 16895
* 4701 4730
+ 15842 16897
* 1658 51
* 1658 4926
+ 16899 16900
= 16901 1
+ 4701 16897
+ 1658 16900
= 16904 16892
= 16900 1
* 1 16826
* 5 16907
* 5 15557
* 17 16909
= 16910 1
* 64 16826
spec 15851 16826 15852
* 59 16826
* 69 15557
* 1 15557
= 16915 16916
refl 16914
law 16918
subst 16917 59 64 4733 16919
= 1 16915
spec 5218 1 5219
spec 84 16826 16922
subst 16921 16914 16908 16923 16919
subst 16911 16914 16912 16920 16924
subst 16911 16912 16828 16913 16925
* 17 4730
* 5 16927
* 127 4926
* 17 16929
= 16930 70
= 16929 1
* 4730 17
spec 5350 17 5351
* 70 17
* 163 127
= 16936 1073
refl 16935
law 16938
subst 16937 70 4730 4836 16939
= 1 16936
spec 5217 17 5361
subst 16941 16935 16927 16942 16939
subst 16932 16935 16933 16940 16943
subst 16932 16933 16907 16934 16944
refl 16928
law 16946
subst 16931 16927 16907 16945 16947
spec 7321 4730 7322
subst 16906 16928 16908 16948 16949
subst 16906 16908 16828 16926 16950
refl 16903
law 16952
subst 16905 16897 16828 16951 16953
+ 1 16900
= 16901 16955
spec 53 4701 1985
refl 16898
law 16958
subst 16956 15842 4701 16957 16959
subst 16902 16903 16891 16954 16960
* 1658 354
+ 16899 5343
= 16962 16963
* 1303 8
+ 5205 5371
= 16965 16966
all 16967
spec 74 4701 1985
spec 16968 51 16969
spec 16964 4730 16970
subst 16890 16898 16891 16961 16971
subst 16890 16891 16843 16896 16972
refl 16887
law 16974
subst 16889 16881 16843 16973 16975
+ 1 16884
= 16885 16977
= 16883 1
* 51 51
* 51 4730
+ 16980 16981
* 51 4926
+ 16980 16983
= 16984 1
+ 51 16981
+ 51 16983
= 16987 354
spec 56 4730 1985
refl 16986
law 16990
subst 16988 16981 4730 16989 16991
+ 1 16983
= 16984 16993
spec 56 51 1985
refl 16982
law 16996
subst 16994 16980 51 16995 16997
subst 16985 16986 16837 16992 16998
* 51 354
+ 16980 55
= 17000 17001
spec 16329 51 16330
spec 17002 4730 17003
subst 16979 16982 16837 16999 17004
refl 16882
law 17006
subst 16978 16880 16837 17005 17007
subst 16886 16887 16844 16976 17008
* 16839 1
+ 55 5343
= 17010 17011
spec 15131 4701 15132
spec 17012 16837 17013
subst 16842 16882 16844 17009 17014
subst 16842 16844 16831 16879 17015
* 16836 520
* 16839 16820
= 17018 17010
= 16820 1
+ 4730 51
+ 1 4926
= 16856 17022
spec 15 4730 1985
spec 17023 51 17024
s 4730
+ 4926 51
= 1 17027
= 17027 1
+ 4730 0
s 17030
+ 4926 0
s 17032
= 17033 208
add0 4730
law 17035
refl 17031
law 17037
subst 17034 17030 4730 17036 17038
addS 4730 0
law 17040
subst 17029 17031 17026 17039 17041
refl 17021
law 17043
subst 17028 17021 17026 17042 17044
= 16820 208
refl 520
law 17047
subst 17046 70 4730 4836 17048
subst 17020 17026 17021 17045 17049
subst 17020 17021 16837 17025 17050
refl 17017
law 17052
subst 17019 520 16837 17051 17053
* 1 16820
= 16833 17055
= 16832 1
+ 4701 51
spec 16894 51 16895
s 4701
+ 1658 51
= 1 17061
= 17061 1
+ 4701 0
s 17064
+ 1658 0
s 17066
= 17067 208
add0 4701
law 17069
refl 17065
law 17071
subst 17068 17064 4701 17070 17072
addS 4701 0
law 17074
subst 17063 17065 17060 17073 17075
refl 17058
law 17077
subst 17062 17058 17060 17076 17078
= 16832 208
refl 525
law 17081
subst 17080 69 4701 7327 17082
subst 17057 17060 17058 17079 17083
subst 17057 17058 16836 17059 17084
refl 526
law 17086
subst 17056 525 16836 17085 17087
subst 16835 17017 16838 17054 17088
subst 16835 16838 16831 17016 17089
subst 16834 526 16831 17090 17087
+ 16830 51
+ 4926 1658
+ 16845 17093
+ 17094 51
= 17095 1
+ 51 16829
+ 16828 17097
+ 16845 354
+ 51 16854
= 17099 17100
* 17 15579
+ 17102 8
+ 17102 1
+ 5 17104
= 17103 17105
all 17106
spec 34 16828 1985
spec 17107 51 17108
spec 17101 16829 17109
+ 16829 51
+ 16828 17111
+ 17093 51
+ 16845 17113
= 17114 16854
= 17113 1
+ 4730 16836
+ 4926 354
= 17118 16871
spec 16863 51 16864
spec 17119 4701 17120
+ 4730 17058
+ 4926 17061
= 17123 16856
refl 17122
law 17125
subst 17124 17058 16836 17059 17126
+ 17093 1
+ 4926 16892
= 17128 17129
+ 1653 5
+ 17131 1
= 17132 16859
all 17133
spec 23 4730 1985
spec 17134 4701 17135
spec 17130 51 17136
subst 17116 17122 17117 17127 17137
subst 17116 17117 17097 17121 17138
refl 17112
law 17140
subst 17115 17111 17097 17139 17141
+ 17094 1
+ 16845 17128
= 17143 17144
+ 17102 5
+ 17146 1
= 17147 17103
all 17148
spec 23 16828 1985
spec 17149 16829 17150
spec 17145 51 17151
subst 17096 17112 17098 17142 17152
subst 17096 17098 16831 17110 17153
s 16830
= 1 17095
+ 16830 0
s 17157
+ 17094 0
s 17159
= 17160 208
add0 16830
law 17162
refl 17158
law 17164
subst 17161 17157 16830 17163 17165
addS 16830 0
law 17167
subst 17096 17158 17155 17166 17168
refl 17092
law 17170
subst 17156 17092 17155 17169 17171
= 16824 208
= 16823 1
* 1 4701
+ 17175 5
+ 1 17176
* 17 17177
* 5 1658
+ 17179 17
+ 5 17180
* 127 17181
= 17182 1
* 17 17176
+ 70 17184
* 127 17180
+ 163 17186
= 17187 1
+ 4730 17184
+ 4926 17186
= 17190 16856
= 17186 1
* 17 17175
+ 17193 69
* 127 17179
+ 17195 471
= 17196 1
+ 16828 69
+ 16845 471
= 17199 16854
refl 17198
law 17201
subst 17200 69 4701 7327 17202
+ 1 471
= 17196 17204
= 17195 1
* 17 4701
* 1 17207
* 5 16226
= 17209 59
= 16226 1
* 4701 17
spec 7321 17 7322
* 69 17
= 16232 1073
refl 17214
law 17216
subst 17215 69 4701 7327 17217
= 1 16232
spec 7332 17 7333
subst 17219 17214 17207 17220 17217
subst 17211 17214 17212 17218 17221
subst 17211 17212 16827 17213 17222
refl 17208
law 17224
subst 17210 17207 16827 17223 17225
* 4730 4701
spec 5350 4701 5351
* 70 4701
* 163 1658
= 17230 5304
refl 17229
law 17232
subst 17231 70 4730 4836 17233
= 1 17230
spec 5217 4701 5361
subst 17235 17229 17193 17236 17233
subst 17206 17229 17227 17234 17237
subst 17206 17227 17208 17228 17238
subst 17206 17208 16828 17226 17239
refl 17194
law 17241
subst 17205 17193 16828 17240 17242
subst 17197 17198 16843 17203 17243
+ 17179 1
* 127 17245
+ 17195 376
= 17246 17247
spec 8331 17175 8332
spec 17248 5 17249
subst 17192 17194 16843 17244 17250
refl 17189
law 17252
subst 17191 17184 16843 17251 17253
+ 1 17186
= 17187 17255
refl 17185
law 17257
subst 17256 70 4730 4836 17258
subst 17188 17189 16849 17254 17259
spec 8327 17176 8333
subst 17183 17185 16849 17260 17261
subst 17183 16849 16830 16866 17262
= 16823 376
= 16822 1
+ 17176 1
+ 17180 5
= 17267 1
+ 17175 13
+ 17179 8
+ 5 17245
= 17270 17271
* 17 1303
+ 17273 8
+ 17273 1
+ 5 17275
= 17274 17276
all 17277
spec 34 17175 1985
spec 17278 1 17279
spec 17272 5 17280
+ 17175 8
+ 17179 18
= 17283 17245
refl 17282
law 17285
subst 17284 8 13 9213 17286
+ 17180 1
+ 17179 25
= 17288 17289
+ 17273 5
+ 17291 1
= 17292 17274
all 17293
spec 23 17175 1985
spec 17294 5 17295
spec 17290 1 17296
subst 17268 17282 17269 17287 17297
subst 17268 17269 17177 17281 17298
= 16822 13
= 16821 1
* 5 16837
* 17 16840
= 17303 1
+ 5 17175
spec 6097 17175 6098
* 5 4730
+ 14970 17307
* 17 4926
+ 2315 17309
= 17310 1
+ 5 17307
+ 17 17309
= 17313 25
= 17309 1
* 64 17
spec 15851 17 15852
* 59 17
* 69 127
= 17319 1073
refl 17318
law 17321
subst 17320 59 64 4733 17322
= 1 17319
spec 84 17 16922
subst 17324 17318 17307 17325 17322
subst 17315 17318 17316 17323 17326
subst 17315 17316 17175 17317 17327
refl 17312
law 17329
subst 17314 17307 17175 17328 17330
+ 1 17309
= 17310 17332
refl 17308
law 17334
subst 17333 14970 5 9803 17335
subst 17311 17312 17305 17331 17336
spec 14998 4730 14999
subst 17304 17308 17305 17337 17338
subst 17304 17305 17176 17306 17339
= 16821 70
refl 521
law 17342
subst 17341 520 16837 17051 17343
subst 17301 17302 17176 17340 17344
refl 522
law 17346
subst 17300 521 17176 17345 17347
subst 17265 17266 17177 17299 17348
refl 523
law 17350
subst 17264 522 17177 17349 17351
subst 17174 17178 16830 17263 17352
refl 524
law 17354
subst 17173 523 16830 17353 17355
subst 16825 17155 17092 17172 17356
subst 16825 17092 16831 17154 17357
subst 16825 16831 526 17091 17358
gen 17359
gen 17360
gen 17361
mp 530 16819 17362
intro 17363
* 11749 5
* 12371 1
s 17366
= 17365 17367
imp 17368 89
all 17369
imp 17370 89
imp 17371 89
all 17372
imp 17373 89
= 58 317
imp 17375 89
all 17376
spec 13098 208 1985
spec 358 1 1985
mp 358 17378 17379
spec 5573 127 5582
+ 208 5
= 17382 17
spec 539 5 1985
+ 6 17
= 17385 1
+ 51 13
+ 183 5
= 1 17388
= 17388 1
+ 10090 5
= 17391 1
+ 51 18
= 17393 354
refl 16360
law 17395
subst 17394 8 13 9213 17396
+ 10090 1
+ 51 25
= 17398 17399
spec 16875 5 16876
spec 17400 1 17401
subst 17392 16360 17387 17397 17402
= 17388 13
= 183 1
+ 5 51
spec 6097 51 6098
= 1 10110
= 10110 1
s 8736
= 10115 208
refl 17410
law 17412
subst 17411 8736 5 8739 17413
addS 5 0
law 17415
subst 17409 17410 6 17414 17416
refl 17406
law 17418
subst 17408 17406 6 17417 17419
subst 17405 17406 15127 17407 17420
refl 7
law 17422
subst 17404 6 15127 17421 17423
subst 17390 16873 17387 17403 17424
subst 17389 7 17387 17425 17423
+ 354 5
spec 16875 1 16876
spec 16874 5 17428
= 17385 42
= 6 1
+ 1 51
spec 15 1 1985
spec 14 51 17433
= 1 17406
= 17406 1
+ 1 0
s 17437
= 17410 208
add0 1
law 17440
refl 17438
law 17442
subst 17439 17437 1 17441 17443
addS 1 0
law 17445
subst 17436 17438 208 17444 17446
refl 17432
law 17448
subst 17435 17432 208 17447 17449
subst 17431 17432 354 17434 17450
refl 17382
law 17452
subst 17430 208 354 17451 17453
subst 17386 17427 17387 17429 17454
subst 17386 17387 7 17426 17455
subst 17386 7 17 1985 17456
mp 17383 17384 17457
intro 17458
mp 541 17381 17459
mp 3361 17460 1985
mp 1480 17380 17461
* 13240 5
s 16742
= 17463 17464
imp 17465 89
all 17466
imp 17467 89
imp 17468 89
all 17469
imp 17470 89
* 11749 1
* 11748 11748
* 11748 17473
s 17474
= 17472 17475
imp 17476 89
all 17477
= 354 11748
imp 17479 89
all 17480
imp 17481 89
spec 469 498 1985
= 354 683
imp 17484 89
all 17485
imp 17486 89
imp 367 17487
imp 6435 17488
spec 374 183 1985
spec 17489 317 17490
mp 6431 17491 14534
mp 5657 17492 1985
mp 17482 17483 17493
* 678 805
s 17495
* 17496 5
s 16727
= 17497 17498
imp 17499 89
all 17500
imp 17501 89
imp 17502 89
all 17503
imp 17504 89
* 676 17
* 676 13239
* 17506 17507
+ 17508 5
* 13240 17509
= 17510 17464
imp 17511 89
all 17512
imp 17513 89
* 421 11748
* 3105 17515
+ 17516 1
spec 17503 17517 1985
* 11749 17517
* 12371 17516
s 17520
= 17519 17521
spec 17512 17516 1985
= 17510 1
* 11749 17516
+ 17525 17472
* 13240 17508
+ 17527 17463
= 17528 1
+ 17525 17475
* 13239 13239
* 13239 17531
s 17532
+ 17527 17533
= 17534 1
* 631 17516
s 17536
+ 17525 17537
* 12309 17508
s 17539
+ 17527 17540
= 17541 1
+ 11749 631
* 17543 17516
s 17544
+ 13240 12309
* 17546 17508
s 17547
* 1 17508
s 17549
= 17548 17550
= 1 12400
= 12400 1
+ 421 183
* 17554 630
s 17555
+ 676 421
* 17557 637
s 17558
= 17559 1
+ 11748 631
s 17561
= 1 17546
+ 13240 1
+ 13239 1
s 17565
= 17564 17566
spec 11 11748 1985
spec 17567 631 17568
refl 17543
law 17570
subst 17563 17543 17562 17569 17571
= 17559 208
* 17557 1
+ 686 426
= 17574 17575
+ 678 5
* 17577 1
+ 13826 59
= 17578 17579
all 17580
spec 80 421 1985
spec 17581 183 17582
spec 17576 630 17583
refl 17556
law 17585
subst 17573 17555 17561 17584 17586
subst 17560 17562 17543 17572 17587
s 7199
= 12400 17589
+ 421 17
s 17591
= 1 17557
addS 421 17
law 17594
refl 17554
law 17596
subst 17593 17554 17592 17595 17597
= 678 208
+ 676 127
= 1 17600
refl 17591
law 17602
subst 17601 17591 142 1985 17603
refl 676
law 17605
subst 17599 142 17591 17604 17606
subst 15138 17592 17554 17598 17607
refl 12371
law 17609
subst 17590 676 17554 17608 17610
subst 17553 17556 17543 17588 17611
subst 17552 12371 17543 17612 17610
refl 17545
law 17614
subst 17551 17543 12371 17613 17615
+ 17525 17536
s 17617
+ 17527 17539
s 17619
= 17620 208
= 1 17547
* 17546 1
* 13240 1
* 12309 1
+ 17624 17625
= 17623 17626
+ 17496 5
* 17628 1
* 17496 1
+ 17630 59
= 17629 17631
all 17632
spec 80 11749 1985
spec 17633 631 17634
spec 17627 17516 17635
refl 17544
law 17637
subst 17622 17544 17617 17636 17638
refl 17618
law 17640
subst 17621 17617 17544 17639 17641
addS 17525 17536
law 17643
subst 17542 17618 17545 17642 17644
subst 17542 17545 17521 17616 17645
+ 17527 208
= 17534 17647
= 1 17539
= 17539 1
* 183 3105
* 630 17515
* 17651 17652
* 637 17507
* 1 17654
= 17655 17532
* 421 17506
= 1 17657
= 17657 1
* 421 6508
* 421 17
* 676 17661
= 17662 686
refl 17660
law 17664
subst 17663 6508 630 1985 17665
+ 17179 4926
+ 4701 17667
+ 5 17668
= 1 17662
= 17662 1
+ 5 4701
* 10092 17672
* 10136 15560
= 17674 1
+ 17672 17667
+ 15560 1
+ 17 16892
= 17677 17678
spec 14878 4701 14879
spec 17679 17667 17680
* 51 17672
* 127 17672
+ 17682 17683
* 51 15560
* 142 15560
+ 17685 17686
= 17687 1
+ 17672 17683
+ 15560 17686
= 17690 17677
= 17686 1
+ 4926 17179
+ 1 1653
= 16860 17694
spec 15 4926 1985
spec 17695 17179 17696
* 127 4701
+ 163 17698
* 142 1658
+ 161 17700
= 17701 1
+ 4926 17698
+ 1653 17700
= 17704 16860
= 17700 1
* 5 471
* 17 1512
= 17708 70
refl 17707
law 17710
subst 17709 471 1658 5313 17711
* 4926 17
spec 5214 17 5220
* 163 17
* 161 127
= 17716 1073
refl 17715
law 17718
subst 17717 163 4926 5227 17719
= 1 17716
spec 5233 17 5239
subst 17721 17715 17698 17722 17719
subst 17706 17715 17713 17720 17723
subst 17706 17713 17707 17714 17724
subst 17706 17707 17179 17712 17725
refl 17703
law 17727
subst 17705 17698 17179 17726 17728
+ 1 17700
= 17701 17730
refl 17699
law 17732
subst 17731 163 4926 5227 17733
subst 17702 17703 17693 17729 17734
* 142 25
+ 161 259
= 17736 17737
* 317 8
+ 1236 1239
= 17739 17740
all 17741
spec 74 127 1985
spec 17742 5 17743
spec 17738 4701 17744
subst 17692 17699 17693 17735 17745
subst 17692 17693 17667 17697 17746
refl 17689
law 17748
subst 17691 17683 17667 17747 17749
+ 1 17686
= 17687 17751
= 17685 1
* 51 4701
+ 283 17754
+ 10843 16304
= 17756 1
+ 5 17754
+ 17 16304
= 17759 25
spec 56 4701 1985
refl 17758
law 17762
subst 17760 17754 4701 17761 17763
+ 1 16304
= 17756 17765
refl 17755
law 17767
subst 17766 283 5 16318 17768
subst 17757 17758 17672 17764 17769
spec 16325 4701 16331
subst 17753 17755 17672 17770 17771
refl 17684
law 17773
subst 17752 17682 17672 17772 17774
subst 17688 17689 17676 17750 17775
spec 16425 17672 16426
subst 17675 17684 17676 17776 17777
subst 17675 17676 17669 17681 17778
* 10092 6508
* 10136 17661
= 17781 16423
= 17661 1
* 10090 5
* 10092 17
= 17785 1
+ 283 69
+ 10843 471
= 17788 1
+ 5 69
+ 17 471
= 17791 25
refl 17790
law 17793
subst 17792 69 4701 7327 17794
= 17788 17204
refl 17787
law 17797
subst 17796 283 5 16318 17798
subst 17789 17790 17672 17795 17799
= 16405 16408
spec 15131 17 15132
spec 17801 5 17802
subst 17786 17787 17672 17800 17803
= 17661 4730
refl 6508
law 17806
subst 17805 183 10090 10127 17807
subst 17783 17784 17672 17804 17808
refl 17780
law 17810
subst 17782 6508 17672 17809 17811
* 1 17661
= 17662 17813
subst 17814 421 10092 15909 17665
subst 17671 17780 17673 17812 17815
subst 17671 17673 17669 17779 17816
subst 17670 17660 17669 17817 17665
+ 5 4926
* 10090 17819
+ 17 1653
* 10092 17821
= 17822 1
+ 4701 17179
+ 17819 17824
+ 1658 17273
+ 17821 17826
= 17827 1
+ 4926 17824
+ 5 17829
+ 1653 17826
+ 17 17831
= 17832 25
= 17831 1
+ 4701 17693
+ 1653 17273
+ 1658 17836
= 17837 16892
refl 17835
law 17839
subst 17838 17693 17667 17697 17840
+ 1653 16892
+ 1658 16860
= 17842 17843
+ 912 8
+ 5 8466
= 17845 17846
all 17847
spec 34 4926 1985
spec 17848 4701 17849
spec 17844 17179 17850
subst 17834 17835 17668 17841 17851
refl 17830
law 17853
subst 17833 17829 17668 17852 17854
+ 17821 1
+ 17 16860
= 17856 17857
spec 14878 4926 14879
spec 17858 17824 17859
subst 17828 17830 17669 17855 17860
* 51 17819
* 17 17819
+ 17862 17863
* 51 17821
* 127 17821
+ 17865 17866
= 17867 1
+ 17819 17863
+ 17821 17866
= 17870 17856
= 17866 1
+ 69 17309
* 127 1653
+ 471 17874
= 17875 1
+ 4701 17309
+ 1658 17874
= 17878 16892
= 17874 1
* 4701 127
spec 7321 127 7322
* 471 142
= 17883 5224
refl 17319
law 17885
subst 17884 69 4701 7327 17886
= 1 17883
spec 7332 127 7333
subst 17888 17319 17309 17889 17886
subst 17880 17319 17881 17887 17890
subst 17880 17881 17179 17882 17891
refl 17877
law 17893
subst 17879 17309 17179 17892 17894
+ 1 17874
= 17875 17896
refl 17873
law 17898
subst 17897 69 4701 7327 17899
subst 17876 17877 17824 17895 17900
* 127 25
+ 471 376
= 17902 17903
spec 8331 5 8332
spec 17904 4926 17905
subst 17872 17873 17824 17901 17906
refl 17869
law 17908
subst 17871 17863 17824 17907 17909
+ 1 17866
= 17867 17911
= 17865 1
+ 283 16983
* 51 1653
+ 10843 17915
= 17916 1
+ 5 16983
+ 17 17915
= 17919 25
spec 56 4926 1985
refl 17918
law 17922
subst 17920 16983 4926 17921 17923
+ 1 17915
= 17916 17925
refl 17914
law 17927
subst 17926 283 5 16318 17928
subst 17917 17918 17819 17924 17929
spec 16325 4926 16331
subst 17913 17914 17819 17930 17931
refl 17864
law 17933
subst 17912 17862 17819 17932 17934
subst 17868 17869 17825 17910 17935
spec 17801 17819 17802
subst 17823 17864 17825 17936 17937
subst 17823 17825 17669 17861 17938
* 10090 3105
* 10092 17506
= 17941 16405
= 17506 1
* 10092 5
* 10136 17
= 17945 1
+ 283 163
+ 10843 161
= 17948 1
+ 5 163
+ 17 161
= 17951 25
refl 17950
law 17953
subst 17952 163 4926 5227 17954
+ 1 161
= 17948 17956
refl 17947
law 17958
subst 17957 283 5 16318 17959
subst 17949 17950 17819 17955 17960
spec 16425 5 16426
subst 17946 17947 17819 17961 17962
= 17506 4730
refl 3105
law 17965
subst 17964 421 10092 15909 17966
subst 17943 17944 17819 17963 17967
refl 17940
law 17969
subst 17942 3105 17819 17968 17970
* 1 17506
= 17657 17972
refl 17651
law 17974
subst 17973 183 10090 10127 17975
subst 17659 17940 17820 17971 17976
subst 17659 17820 17669 17939 17977
subst 17659 17669 17660 17818 17978
subst 17659 17660 11748 17666 17979
subst 17658 17651 11748 17980 17975
* 13239 1
= 17982 17532
= 1 17654
= 17654 1
* 630 421
* 17986 11748
* 637 676
* 17988 13239
* 1 13239
= 17989 17990
spec 7200 421 7201
refl 17987
law 17993
subst 17991 17986 11748 17992 17994
= 1 17989
* 17988 1
* 637 686
= 17997 17998
spec 7227 421 7228
spec 17999 11748 18000
subst 17996 17987 17652 18001 17994
subst 17985 17987 17473 17995 18002
refl 17652
law 18004
subst 17984 17652 17473 18003 18005
refl 17474
law 18007
subst 17983 17473 17652 18006 18008
subst 17656 11748 17651 17981 18009
* 17506 1
* 12309 18011
* 17657 1794
= 18012 18013
* 12355 59
* 683 1962
= 18015 18016
all 18017
* 10757 59
* 1046 70
= 18019 18020
all 18021
all 18022
spec 477 183 1985
spec 18023 630 18024
spec 18018 3105 18025
spec 18014 17515 18026
subst 17650 17653 17474 18010 18027
refl 17536
law 18029
subst 17649 17536 17474 18028 18030
refl 17530
law 18032
subst 17648 17474 17536 18031 18033
subst 17535 17538 17521 17646 18034
+ 17527 1
= 17528 18036
refl 17526
law 18038
subst 18037 17472 17475 1985 18039
subst 17529 17530 17521 18035 18040
+ 17508 1
* 13240 18042
+ 17527 17624
= 18043 18044
* 17496 8
+ 17497 17630
= 18046 18047
all 18048
spec 74 11749 1985
spec 18049 17516 18050
spec 18045 1 18051
subst 17524 17526 17521 18041 18052
mp 17522 17523 18053
intro 18054
mp 17514 17518 18055
intro 18056
mp 17505 1985 18057
intro 18058
gen 18059
mp 17478 17494 18060
intro 18061
dne 18062
mp 17471 1985 18063
intro 18064
gen 18065
mp 17377 17462 18066
intro 18067
dne 18068
mp 17374 1985 18069
intro 18070
gen 18071
mp 248 1985 18072
intro 18073
dne 18074
intro 18075
intro 18076
intro 18077
intro 18078
gen 18079
gen 18080
gen 18081
gen 18082
mp 519 17364 18083
intro 18084
* 1512 69
= 18086 1
* 127 83
* 127 69
* 142 18089
= 18090 1
* 127 15850
* 161 163
= 1 18093
spec 5233 70 5239
refl 473
law 18096
subst 18094 473 18092 18095 18097
= 18090 259
= 18089 1
* 17 163
= 1 18101
= 18101 1
= 18101 70
refl 15850
law 18105
subst 18104 70 4730 4836 18106
subst 18103 17307 17175 17328 18107
subst 18102 15850 17175 18108 18106
* 17 64
= 17698 1
* 1 69
= 17707 59
refl 18112
law 18114
subst 18113 69 4701 7327 18115
* 4730 5
spec 5350 5 5351
* 70 5
= 17715 4730
refl 18119
law 18121
subst 18120 70 4730 4836 18122
= 1 17715
spec 5217 5 5361
subst 18124 18119 18110 18125 18122
subst 18111 18119 18117 18123 18126
subst 18111 18117 18112 18118 18127
subst 18111 18112 17175 18116 18128
= 18089 376
refl 83
law 18131
subst 18130 59 64 4733 18132
subst 18100 18110 17175 18129 18133
subst 18100 17175 15850 18109 18134
refl 18088
law 18136
subst 18099 83 15850 18135 18137
subst 18091 18092 473 18098 18138
spec 16240 59 16241
subst 18087 18088 473 18139 18140
gen 18141
gen 18142
gen 18143
gen 18144
mp 478 18085 18145
intro 18146
* 17 16826
s 18148
= 6511 18149
imp 18150 89
all 18151
imp 18152 89
s 59
* 6 18154
= 18155 464
spec 18151 18154 1985
s 64
* 208 18158
* 1 1
* 1 18160
s 18161
= 18159 18162
* 6 5
s 18164
* 11988 18165
= 18166 1
+ 18160 18161
+ 18160 18168
+ 18160 18169
+ 1 18170
+ 1 18171
+ 1 18172
+ 51 18173
+ 51 18174
* 208 208
* 208 18176
s 18177
* 6 6
* 6 18179
s 18180
= 1 18181
= 18181 1
+ 18174 51
+ 462 463
+ 462 18185
+ 462 18186
+ 5 18187
+ 5 18188
+ 5 18189
+ 51 18190
+ 18191 51
= 18192 1
+ 18173 51
+ 51 18194
+ 18190 51
+ 51 18196
= 18197 354
= 18196 1
+ 51 18172
+ 1 18200
spec 16361 18172 16363
+ 18172 51
+ 1 18203
+ 18189 51
+ 5 18205
= 18206 8
= 18205 1
+ 51 18171
+ 1 18209
spec 16361 18171 16363
+ 18171 51
+ 1 18212
+ 18188 51
+ 5 18214
= 18215 8
= 18214 1
+ 51 18170
+ 1 18218
spec 16361 18170 16363
+ 18170 51
+ 1 18221
+ 18187 51
+ 5 18223
= 18224 8
= 18223 1
+ 51 18169
+ 18160 18227
+ 462 354
+ 462 1
+ 51 18230
= 18229 18231
+ 16826 8
+ 16826 1
+ 5 18234
= 18233 18235
all 18236
spec 34 18160 1985
spec 18237 51 18238
spec 18232 18169 18239
+ 18169 51
+ 18160 18241
+ 18186 51
+ 462 18243
= 18244 18230
= 18243 1
+ 51 18168
+ 18160 18247
spec 18232 18168 18239
+ 18168 51
+ 18160 18250
+ 18185 51
+ 462 18252
= 18253 18230
= 18252 1
+ 51 18161
+ 18160 18256
spec 18232 18161 18239
+ 18161 51
+ 18160 18259
+ 463 51
+ 462 18261
= 18262 18230
+ 463 1
+ 1 463
= 18264 18265
spec 15 18161 1985
spec 18266 51 18267
refl 18260
law 18269
subst 18263 18259 18256 18268 18270
+ 18185 1
+ 462 18264
= 18272 18273
+ 16826 5
+ 18275 1
= 18276 18233
all 18277
spec 23 18160 1985
spec 18278 18161 18279
spec 18274 51 18280
subst 18255 18260 18257 18271 18281
subst 18255 18257 18247 18258 18282
refl 18251
law 18284
subst 18254 18250 18247 18283 18285
+ 18186 1
+ 462 18272
= 18287 18288
spec 18278 18168 18279
spec 18289 51 18290
subst 18246 18251 18248 18286 18291
subst 18246 18248 18227 18249 18292
refl 18242
law 18294
subst 18245 18241 18227 18293 18295
+ 18187 1
+ 462 18287
= 18297 18298
spec 18278 18169 18279
spec 18299 51 18300
subst 18226 18242 18228 18296 18301
subst 18226 18228 18218 18240 18302
refl 18222
law 18304
subst 18225 18221 18218 18303 18305
+ 18188 1
+ 5 18297
= 18307 18308
spec 22 18170 14920
spec 18309 51 18310
subst 18217 18222 18219 18306 18311
subst 18217 18219 18209 18220 18312
refl 18213
law 18314
subst 18216 18212 18209 18313 18315
+ 18189 1
+ 5 18307
= 18317 18318
spec 22 18171 14920
spec 18319 51 18320
subst 18208 18213 18210 18316 18321
subst 18208 18210 18200 18211 18322
refl 18204
law 18324
subst 18207 18203 18200 18323 18325
+ 18190 1
+ 5 18317
= 18327 18328
spec 22 18172 14920
spec 18329 51 18330
subst 18199 18204 18201 18326 18331
subst 18199 18201 18174 18202 18332
refl 18195
law 18334
subst 18198 18194 18174 18333 18335
+ 18191 1
+ 51 18327
= 18337 18338
spec 16875 18173 16876
spec 18339 51 18340
subst 18193 18195 18175 18336 18341
s 18174
= 1 18192
+ 18174 0
s 18345
+ 18191 0
s 18347
= 18348 208
add0 18174
law 18350
refl 18346
law 18352
subst 18349 18345 18174 18351 18353
addS 18174 0
law 18355
subst 18193 18346 18343 18354 18356
refl 18184
law 18358
subst 18344 18184 18343 18357 18359
= 18181 208
= 18180 1
+ 1 18160
+ 1 18363
+ 51 18364
* 354 18365
+ 5 462
+ 5 18367
+ 51 18368
* 15127 18369
= 18370 1
+ 1 18169
+ 18365 18372
+ 5 18186
+ 18369 18374
= 18375 1
+ 18364 18372
+ 51 18377
+ 18368 18374
+ 51 18379
= 18380 354
= 18379 1
+ 18363 18372
+ 1 18383
+ 18367 18374
+ 5 18385
= 18386 8
= 18385 1
+ 18160 18372
+ 1 18389
+ 462 18374
+ 5 18391
= 18392 8
+ 462 8
+ 5 18230
= 18394 18395
spec 18237 1 18238
spec 18396 18169 18397
refl 18390
law 18399
subst 18393 18389 18171 18398 18400
+ 18367 1
= 18402 18395
spec 22 18160 14920
spec 18403 18372 18404
subst 18388 18390 18172 18401 18405
refl 18384
law 18407
subst 18387 18383 18172 18406 18408
+ 18368 1
+ 5 18402
= 18410 18411
spec 22 18363 14920
spec 18412 18372 18413
subst 18382 18384 18173 18409 18414
refl 18378
law 18416
subst 18381 18377 18173 18415 18417
+ 18369 1
+ 51 18410
= 18419 18420
spec 16875 18364 16876
spec 18421 18372 18422
subst 18376 18378 18174 18418 18423
* 51 18365
* 1 18365
+ 18425 18426
* 51 18369
* 5 18369
+ 18428 18429
= 18430 1
+ 18365 18426
+ 18369 18429
= 18433 18419
= 18429 1
* 1 18364
+ 52 18436
* 5 18368
+ 14970 18438
= 18439 1
+ 1 18436
+ 5 18438
= 18442 8
= 18438 1
* 1 18363
+ 18160 18445
* 5 18367
+ 462 18447
= 18448 18230
* 5 8
+ 462 59
= 18450 18451
spec 73 1 15019
spec 18452 18160 18453
refl 18446
law 18455
subst 18449 18445 18168 18454 18456
spec 18452 18363 18453
subst 18444 18446 18169 18457 18458
refl 18441
law 18460
subst 18443 18436 18169 18459 18461
+ 1 18438
= 18439 18463
refl 18437
law 18465
subst 18464 52 1 15027 18466
subst 18440 18441 18372 18462 18467
spec 15034 18364 15035
subst 18435 18437 18372 18468 18469
refl 18432
law 18471
subst 18434 18426 18372 18470 18472
+ 1 18429
= 18430 18474
= 18428 1
* 51 18364
+ 16980 18477
* 51 18368
+ 16980 18479
= 18480 1
+ 51 18477
+ 51 18479
= 18483 354
= 18479 1
* 51 18363
+ 55 18486
* 51 18367
+ 283 18488
= 18489 1
+ 1 18486
+ 5 18488
= 18492 8
= 18488 1
* 51 18160
+ 55 18495
* 51 462
+ 283 18497
= 18498 1
+ 1 18495
+ 5 18497
= 18501 8
spec 56 18160 1985
refl 18500
law 18504
subst 18502 18495 18160 18503 18505
+ 1 18497
= 18498 18507
refl 18496
law 18509
subst 18508 55 1 15488 18510
subst 18499 18500 18363 18506 18511
spec 16329 1 16330
spec 16328 18160 18513
subst 18494 18496 18363 18512 18514
refl 18491
law 18516
subst 18493 18486 18363 18515 18517
+ 1 18488
= 18489 18519
refl 18487
law 18521
subst 18520 55 1 15488 18522
subst 18490 18491 18364 18518 18523
spec 16328 18363 18513
subst 18485 18487 18364 18524 18525
refl 18482
law 18527
subst 18484 18477 18364 18526 18528
+ 1 18479
= 18480 18530
refl 18478
law 18532
subst 18531 16980 51 16995 18533
subst 18481 18482 18365 18529 18534
spec 17002 18364 17003
subst 18476 18478 18365 18535 18536
refl 18427
law 18538
subst 18475 18425 18365 18537 18539
subst 18431 18432 18373 18473 18540
spec 15131 1 15132
spec 15130 18365 18542
subst 18371 18427 18373 18541 18543
subst 18371 18373 18174 18424 18544
* 354 18176
* 15127 18179
= 18547 15128
= 18179 1
* 354 354
* 15127 15127
= 18551 1
+ 354 18363
spec 16874 18363 17428
* 1 354
+ 17000 18555
* 51 15127
* 5 15127
+ 18557 18558
= 18559 1
+ 354 18555
+ 15127 18558
= 18562 16873
= 18558 1
+ 52 18160
+ 14970 462
+ 1 462
= 18566 18567
refl 18565
law 18569
subst 18568 52 1 15027 18570
spec 15034 1 15035
subst 18564 18565 18363 18571 18572
refl 18561
law 18574
subst 18563 18555 18363 18573 18575
+ 1 18558
= 18559 18577
= 18557 1
+ 16980 283
= 18580 1
+ 51 55
+ 51 283
= 18583 354
refl 18582
law 18585
subst 18584 55 1 15488 18586
+ 1 283
= 18580 18588
refl 17001
law 18590
subst 18589 16980 51 16995 18591
subst 18581 18582 354 18587 18592
spec 17002 1 17003
subst 18579 17001 354 18593 18594
refl 18556
law 18596
subst 18578 17000 354 18595 18597
subst 18560 18561 18553 18576 18598
spec 15130 354 18542
subst 18552 18556 18553 18599 18600
subst 18552 18553 18365 18554 18601
* 354 208
* 15127 6
= 18604 15128
refl 18603
law 18606
subst 18605 208 354 17451 18607
* 1 6
= 18179 18609
refl 18176
law 18611
subst 18610 208 354 17451 18612
subst 18549 18603 18550 18608 18613
subst 18549 18550 18365 18602 18614
refl 18546
law 18616
subst 18548 18176 18365 18615 18617
* 1 18179
= 18180 18619
refl 18177
law 18621
subst 18620 208 354 17451 18622
subst 18362 18546 18366 18618 18623
subst 18362 18366 18174 18545 18624
refl 18178
law 18626
subst 18361 18177 18174 18625 18627
subst 18183 18343 18184 18360 18628
subst 18183 18184 18175 18342 18629
subst 18182 18178 18175 18630 18627
+ 51 354
+ 51 18363
* 18632 18633
+ 51 15127
+ 51 18367
* 18635 18636
= 18637 1
+ 1 18372
+ 51 18639
+ 18633 18640
+ 5 18374
+ 51 18642
+ 18636 18643
= 18644 1
+ 18363 18640
+ 51 18646
+ 18367 18643
+ 51 18648
= 18649 354
= 18648 1
+ 18160 18640
+ 1 18652
+ 462 18643
+ 5 18654
= 18655 8
= 18654 1
+ 18160 18639
+ 51 18658
+ 462 18642
+ 51 18660
= 18661 354
= 18660 1
spec 18396 18372 18397
subst 18663 18390 18172 18401 18664
refl 18659
law 18666
subst 18662 18658 18172 18665 18667
spec 18232 18639 18239
subst 18657 18659 18200 18668 18669
refl 18653
law 18671
subst 18656 18652 18200 18670 18672
spec 18403 18640 18404
subst 18651 18653 18201 18673 18674
subst 18651 18201 18174 18202 18675
refl 18647
law 18677
subst 18650 18646 18174 18676 18678
+ 18636 1
+ 51 18402
= 18680 18681
spec 16875 18363 16876
spec 18682 18640 18683
subst 18645 18647 18175 18679 18684
* 51 18633
* 354 18633
+ 18686 18687
* 51 18636
* 15127 18636
+ 18689 18690
= 18691 1
+ 18633 18687
+ 18636 18690
= 18694 18680
= 18690 1
+ 1 18168
+ 18633 18697
+ 5 18185
+ 18636 18699
= 18700 1
+ 18363 18697
+ 51 18702
+ 18367 18699
+ 51 18704
= 18705 354
= 18704 1
+ 18160 18697
+ 1 18708
+ 462 18699
+ 5 18710
= 18711 8
spec 18396 18168 18397
refl 18709
law 18714
subst 18712 18708 18372 18713 18715
spec 18403 18697 18404
subst 18707 18709 18639 18716 18717
refl 18703
law 18719
subst 18706 18702 18639 18718 18720
spec 18682 18697 18683
subst 18701 18703 18640 18721 18722
* 1 18633
+ 18686 18724
* 5 18636
+ 18689 18726
= 18727 1
+ 18633 18724
+ 18636 18726
= 18730 18680
= 18726 1
+ 52 18445
+ 14970 18447
= 18734 1
+ 1 18445
+ 5 18447
= 18737 8
refl 18736
law 18739
subst 18738 18445 18168 18454 18740
+ 1 18447
= 18734 18742
refl 18733
law 18744
subst 18743 52 1 15027 18745
subst 18735 18736 18697 18741 18746
spec 15034 18363 15035
subst 18732 18733 18697 18747 18748
refl 18729
law 18750
subst 18731 18724 18697 18749 18751
+ 1 18726
= 18727 18753
= 18689 1
+ 16980 18486
+ 16980 18488
= 18757 1
+ 51 18486
+ 51 18488
= 18760 354
refl 18759
law 18762
subst 18761 18486 18363 18515 18763
= 18757 18519
refl 18756
law 18766
subst 18765 16980 51 16995 18767
subst 18758 18759 18633 18764 18768
spec 17002 18363 17003
subst 18755 18756 18633 18769 18770
refl 18725
law 18772
subst 18754 18686 18633 18771 18773
subst 18728 18729 18698 18752 18774
spec 15130 18633 18542
subst 18696 18725 18698 18775 18776
subst 18696 18698 18640 18723 18777
refl 18693
law 18779
subst 18695 18687 18640 18778 18780
+ 1 18690
= 18691 18782
refl 18688
law 18784
subst 18783 18686 18633 18771 18785
subst 18692 18693 18641 18781 18786
* 18635 1
+ 55 15128
= 18788 18789
spec 15131 354 15132
spec 18790 18633 18791
subst 18638 18688 18641 18787 18792
subst 18638 18641 18175 18685 18793
* 208 1
s 18795
* 18632 18796
* 18635 18165
= 18798 18788
= 18165 1
+ 18363 51
+ 18367 51
= 18802 1
+ 51 18160
+ 1 18804
spec 16361 18160 16363
+ 18160 51
+ 1 18807
+ 462 51
+ 5 18809
= 18810 8
= 18230 18567
spec 15 18160 1985
spec 18812 51 18813
refl 18808
law 18815
subst 18811 18807 18804 18814 18816
spec 18403 51 18404
subst 18803 18808 18805 18817 18818
subst 18803 18805 18633 18806 18819
s 18363
= 1 18802
+ 18363 0
s 18823
+ 18367 0
s 18825
= 18826 208
add0 18363
law 18828
refl 18824
law 18830
subst 18827 18823 18363 18829 18831
addS 18363 0
law 18833
subst 18803 18824 18821 18832 18834
refl 18801
law 18836
subst 18822 18801 18821 18835 18837
= 18165 208
= 18164 1
* 354 1
* 15127 5
= 18842 1
+ 55 18160
+ 283 462
= 18845 18567
refl 18844
law 18847
subst 18846 55 1 15488 18848
spec 15130 1 18542
subst 18843 18844 18363 18849 18850
= 18164 64
refl 18795
law 18853
subst 18852 208 354 17451 18854
subst 18840 18841 18363 18851 18855
refl 18796
law 18857
subst 18839 18795 18363 18856 18858
subst 18800 18821 18801 18838 18859
subst 18800 18801 18633 18820 18860
refl 18797
law 18862
subst 18799 18796 18633 18861 18863
* 1 18165
= 18166 18865
s 208
= 11988 1
+ 354 51
+ 15127 51
= 18870 1
+ 51 17432
+ 51 17406
= 18873 354
refl 18872
law 18875
subst 18874 17432 354 17434 18876
spec 16874 51 17428
subst 18871 18872 18632 18877 18878
s 354
= 1 18870
+ 354 0
s 18882
+ 15127 0
s 18884
= 18885 208
add0 354
law 18887
refl 18883
law 18889
subst 18886 18882 354 18888 18890
addS 354 0
law 18892
subst 18871 18883 18880 18891 18893
refl 18869
law 18895
subst 18881 18869 18880 18894 18896
= 11988 208
refl 18867
law 18899
subst 18898 208 354 17451 18900
subst 18868 18880 18869 18897 18901
subst 18868 18869 18632 18879 18902
* 18867 18796
refl 18904
law 18905
subst 18866 18867 18632 18903 18906
subst 18167 18797 18634 18864 18907
subst 18167 18634 18175 18794 18908
subst 18167 18175 18178 18631 18909
subst 18163 208 5 8045 18910
mp 18156 18157 18911
intro 18912
mp 18153 1985 18913
intro 18914
gen 18915
mp 211 8038 18916
intro 18917
dne 18918
intro 18919
gen 18920
mp 470 18147 18921
intro 18922
spec 213 1 1985
mp 207 18924 6773
intro 18925
gen 18926
mp 461 18923 18927
intro 18928
imp 448 89
all 18930
= 13628 17
imp 18932 89
all 18933
imp 18934 89
imp 18935 89
imp 731 18936
imp 18937 89
imp 18938 89
all 18939
imp 18940 89
* 208 5
spec 438 18942 1985
spec 18941 17 18943
imp 739 89
all 18945
imp 18946 89
spec 18945 1 1985
imp 13635 739
* 499 1
+ 18950 5
= 18951 630
imp 18952 89
all 18953
imp 18954 89
imp 18955 89
imp 11471 18956
imp 18957 89
imp 18958 11480
all 18959
= 441 637
imp 18961 89
all 18962
imp 18963 89
imp 18964 89
imp 307 18965
imp 18966 89
= 637 309
imp 18968 89
all 18969
imp 18970 89
imp 18971 89
imp 307 18972
imp 18973 89
imp 18967 18974
all 18975
all 18976
spec 452 127 1985
spec 18977 17 18978
spec 18960 5 18979
spec 18949 1 18980
mp 448 18981 1985
mp 316 18948 18982
intro 18983
mp 18947 1985 18984
intro 18985
gen 18986
mp 18931 18944 18987
intro 18988
dne 18989
gen 18990
gen 18991
gen 18992
mp 459 18929 18993
intro 18994
mp 447 1985 13774
intro 18996
dne 18997
mp 307 1985 18998
mp 445 1985 1985
intro 19000
intro 19001
mp 447 1985 19002
intro 19003
dne 19004
spec 582 1 1985
= 1 13787
subst 19007 441 142 1985 13795
subst 2887 441 309 13796 19008
mp 310 19006 19009
intro 19010
mp 584 1985 19011
intro 19012
gen 19013
mp 444 19005 19014
intro 19015
dne 19016
mp 313 18999 19017
intro 19018
intro 19019
gen 19020
gen 19021
gen 19022
gen 19023
mp 453 18995 19024
intro 19025
= 427 183
imp 19027 89
all 19028
imp 19029 89
imp 19030 89
imp 425 19031
imp 19032 89
imp 19033 89
all 19034
imp 19035 89
imp 437 19036
all 19037
= 8050 0
imp 19039 89
all 19040
imp 19041 89
imp 19042 89
imp 8049 19043
imp 19044 89
imp 19045 89
all 19046
imp 19047 89
ind 437
+ 58 0
= 19050 0
imp 19051 89
all 19052
imp 19053 89
imp 19054 89
imp 358 19055
imp 19056 89
spec 19046 0 1985
mp 358 1985 17379
* 208 0
+ 19060 0
= 19061 0
spec 19052 0 1985
* 6 0
+ 19064 0
= 19065 1
mul0 208
law 19067
add0 19060
law 19069
subst 19066 19060 0 19068 19070
mp 19062 19063 19071
intro 19072
mp 19054 19059 19073
intro 19074
mp 19057 19058 19075
intro 19076
mp 19048 19049 19077
+ 686 5
= 19079 421
imp 19080 89
all 19081
imp 19082 89
imp 19083 89
imp 5565 19084
imp 19085 89
imp 19086 89
all 19087
imp 19088 89
mp 431 1985 1985
intro 19090
intro 19091
mp 433 1985 19092
intro 19093
dne 19094
+ 13826 5
= 19096 676
imp 19097 89
all 19098
imp 19099 89
imp 19100 89
imp 8076 19101
imp 19102 89
imp 19103 89
all 19104
imp 19105 89
= 6 421
imp 19107 89
= 11692 676
imp 19109 89
all 19110
imp 19111 89
+ 686 183
= 19113 421
imp 19114 89
all 19115
imp 19116 89
imp 19117 89
imp 19112 19118
imp 19119 89
spec 19104 6 1985
imp 17405 89
= 11697 5
imp 19123 89
all 19124
imp 19125 89
imp 19122 19126
imp 2102 19127
spec 225 6 1985
spec 19128 421 19129
mp 12988 19130 1985
mp 19108 19131 1985
mp 19112 1985 19132
+ 426 6
= 19134 183
spec 19115 1 1985
+ 683 183
= 19137 1
s 427
s 13817
= 19140 208
refl 19139
law 19142
subst 19141 427 17 1985 19143
addS 426 5
law 19145
subst 19138 19139 183 19144 19146
mp 19135 19136 19147
intro 19148
mp 19117 19133 19149
intro 19150
mp 19120 19121 19151
intro 19152
mp 19106 1985 19153
intro 19154
+ 686 0
= 19156 421
imp 19157 89
all 19158
imp 19159 89
imp 19160 89
imp 6435 19161
imp 19162 89
spec 19104 0 1985
spec 358 127 1985
mp 6435 1985 19165
* 421 208
+ 19167 0
= 19168 183
spec 19158 208 1985
+ 14236 0
= 19171 1
+ 426 421
= 14081 1
+ 64 1
+ 64 183
= 19175 19176
= 1 676
= 1 183
refl 6
law 19180
subst 19179 6 421 1985 19181
refl 421
law 19183
subst 19178 421 6 19182 19184
+ 58 6
refl 19186
law 19187
subst 19177 6 421 19185 19188
subst 19174 19134 183 19147 19189
mulS 421 1
law 19191
add0 19167
law 19193
subst 19172 19167 19173 19192 19194
subst 19172 19173 183 19190 19195
mp 19169 19170 19196
intro 19197
mp 19160 19166 19198
intro 19199
mp 19163 19164 19200
intro 19201
mp 19106 1985 19202
intro 19203
mp 19108 19155 19204
intro 19205
dne 19206
mp 19106 1985 19207
intro 19208
gen 19209
mp 430 19095 19210
intro 19211
dne 19212
intro 19213
mp 433 1985 13972
intro 19215
dne 19216
mp 425 19214 19217
mp 19089 1985 19218
intro 19219
gen 19220
mp 436 1985 19221
intro 19222
dne 19223
intro 19224
gen 19225
mp 19038 19078 19226
gen 19227
mp 439 19026 19228
intro 19229
= 8 421
imp 19231 89
all 19232
imp 19233 89
imp 19234 406
imp 367 19235
all 19236
imp 19237 410
imp 19238 89
imp 19239 89
imp 367 19240
imp 19241 89
imp 19242 89
all 19243
imp 19244 89
imp 418 19245
all 19246
imp 1202 406
imp 367 19248
all 19249
imp 19250 215
imp 19251 89
imp 19252 89
imp 367 19253
imp 19254 89
imp 19255 89
all 19256
imp 19257 89
ind 418
= 59 183
imp 19260 89
all 19261
imp 19262 89
imp 1202 19263
imp 367 19264
all 19265
imp 117 89
imp 19266 19267
imp 19268 89
imp 19269 89
imp 358 19270
imp 19271 89
spec 19256 208 1985
= 354 0
imp 19274 89
all 19275
imp 19276 89
spec 196 0 1985
spec 6440 1 6441
spec 6439 0 19279
mp 367 19280 1985
mp 1202 19281 1985
mp 19277 19278 19282
intro 19283
dne 19284
intro 19285
intro 19286
gen 19287
mp 19266 1985 19288
mp 117 19289 13610
intro 19290
mp 19269 19059 19291
intro 19292
mp 19272 19273 19293
intro 19294
mp 19258 19259 19295
= 8 676
imp 19297 89
all 19298
imp 19299 89
imp 19300 406
imp 367 19301
all 19302
imp 750 89
imp 19303 19304
imp 19305 89
imp 19306 89
imp 367 19307
imp 19308 89
imp 19309 89
all 19310
imp 19311 89
* 5 183
= 354 19313
imp 19314 89
all 19315
imp 19316 89
* 17 421
= 59 19318
imp 19319 89
all 19320
imp 19321 89
imp 19234 19322
imp 367 19323
all 19324
= 128 19313
imp 19326 89
all 19327
imp 19328 89
imp 19329 89
imp 19325 19330
imp 19331 89
imp 19332 89
imp 19317 19333
imp 19334 89
spec 19310 18609 1985
spec 374 1 1985
spec 373 6 19337
mp 367 19338 1985
spec 358 5 1985
mp 6793 19339 19340
mp 19317 1985 19341
imp 19179 89
= 70 163
imp 19344 89
all 19345
imp 19346 89
imp 4460 19347
spec 386 5 4497
spec 19348 183 19349
imp 486 534
imp 367 19351
spec 19352 1 1985
mp 367 19353 1985
spec 389 17 5566
spec 224 183 16707
mp 19234 19356 1985
mp 19343 19357 1985
mp 425 19355 19358
mp 402 19354 19359
mp 406 19350 19360
mp 19322 1985 19361
intro 19362
= 64 19313
spec 19320 5 1985
= 4730 19318
subst 4541 1 183 1985 4553
* 1 421
= 426 19368
spec 66 183 1985
spec 19369 5 19370
subst 19366 183 1 19367 19371
mp 19364 19365 19372
intro 19373
mp 19322 1985 19374
intro 19375
mp 19343 19363 19376
intro 19377
dne 19378
intro 19379
intro 19380
gen 19381
mp 19325 1985 19382
= 8 19313
imp 19384 89
all 19385
imp 19386 89
spec 2034 1 2035
spec 14462 18609 19388
mp 136 19389 1985
spec 397 1 1985
spec 396 6 19391
mp 6793 19392 19340
mp 19387 19390 19393
mp 19329 19383 19394
intro 19395
mp 19332 19342 19396
intro 19397
mp 19335 19336 19398
intro 19399
intro 19400
mp 136 1985 1985
intro 19402
intro 19403
mp 411 1985 19404
intro 19405
dne 19406
mp 136 19401 19407
intro 19408
mp 409 1985 1985
intro 19410
intro 19411
mp 411 1985 19412
intro 19413
dne 19414
mp 409 19409 19415
intro 19416
mp 412 1985 1985
intro 19418
intro 19419
mp 414 1985 19420
intro 19421
dne 19422
mp 412 19417 19423
intro 19424
mp 414 1985 12954
intro 19426
dne 19427
mp 367 19425 19428
intro 19429
mp 415 19430 1985
mp 19312 1985 19431
intro 19432
gen 19433
mp 417 1985 19434
intro 19435
dne 19436
intro 19437
gen 19438
mp 19247 19296 19439
gen 19440
mp 420 19230 19441
intro 19442
+ 2315 1
= 19444 69
imp 19445 89
all 19446
imp 19447 89
= 25 2315
imp 19449 89
all 19450
imp 19451 89
= 128 2798
imp 19453 89
all 19454
imp 19455 89
+ 2798 1
= 19457 5
imp 19458 89
all 19459
imp 19460 89
imp 19461 136
imp 19456 19462
spec 14463 14970 14464
spec 19463 59 19464
= 5 14970
imp 1528 136
spec 125 5 1985
spec 19467 14970 19468
= 1 2315
refl 14970
law 19471
subst 19470 14970 5 9803 19472
mp 19466 19469 19473
mp 19452 19465 19474
= 19457 163
imp 19476 89
all 19477
imp 19478 89
imp 367 19479
imp 5458 19480
= 162 257
imp 19482 89
all 19483
imp 19484 89
imp 123 19485
imp 14503 19486
all 19487
= 6025 163
imp 19489 89
all 19490
imp 19491 89
imp 123 19492
imp 6483 19493
all 19494
all 19495
spec 172 5 1985
spec 19496 5 19497
spec 19488 51 19498
spec 19481 1 19499
mp 5454 19500 5480
mp 367 19501 1985
mp 19448 19475 19502
intro 19503
gen 19504
gen 19505
mp 398 19443 19506
intro 19507
+ 10110 1
= 19509 17406
imp 19510 89
all 19511
imp 19512 89
= 8953 18
imp 19514 89
all 19515
imp 19516 89
imp 19517 14460
all 19518
spec 181 5 1985
spec 19519 1 19520
spec 179 51 19521
= 184 17406
imp 19523 89
all 19524
imp 19525 89
= 19509 183
imp 19527 89
all 19528
imp 19529 89
+ 10112 1
= 19531 421
imp 19532 89
all 19533
imp 19534 89
= 19531 5
imp 19536 89
all 19537
imp 19538 89
imp 2102 19539
imp 19535 19540
+ 10143 1
= 19542 17
imp 19543 89
all 19544
imp 19545 89
= 19542 5
imp 19547 89
all 19548
imp 19549 89
imp 123 19550
imp 19546 19551
all 19552
spec 140 17406 1985
spec 19553 6 19554
spec 19541 17432 19555
= 17406 6
imp 17409 19539
spec 125 17406 1985
spec 19558 6 19559
subst 19179 6 15127 17421 19181
subst 17409 15127 6 19561 17407
mp 19557 19560 19562
mp 19530 19556 19563
= 7 17406
imp 19565 89
all 19566
imp 19567 89
imp 201 2102
imp 6495 19569
spec 2111 208 2112
spec 19570 17432 19571
mp 188 19572 1985
= 208 17432
imp 17431 201
spec 125 208 1985
spec 19575 17432 19576
subst 17435 17432 354 17434 17449
subst 17431 354 17432 19578 17451
mp 19574 19577 19579
mp 19568 19573 19580
mp 19526 19564 19581
mp 19513 19522 19582
intro 19583
gen 19584
gen 19585
mp 391 19508 19586
intro 19587
= 259 471
imp 19589 89
all 19590
imp 19591 89
* 127 64
= 19593 69
spec 19590 64 1985
* 142 4701
= 19596 1
* 376 5
* 257 17
= 19599 4730
refl 19598
law 19601
subst 19600 376 17 1985 19602
= 1 19599
spec 5333 5 5334
subst 19604 19598 19593 19605 19602
subst 19597 19598 69 19603 19606
mp 19594 19595 19607
intro 19608
mp 19592 1985 19609
intro 19610
gen 19611
mp 379 1985 19612
intro 19613
dne 19614
intro 19615
gen 19616
gen 19617
gen 19618
mp 388 19588 19619
intro 19620
+ 16980 1
= 19622 69
imp 19623 89
all 19624
imp 19625 89
= 354 16980
imp 19627 89
all 19628
imp 19629 89
= 19622 5
imp 19631 89
all 19632
imp 19633 89
imp 19634 367
imp 19630 19635
spec 6440 16980 6441
spec 19636 59 19637
= 51 16980
= 51 1
imp 19640 367
spec 125 51 1985
spec 19641 16980 19642
= 1 16980
refl 16980
law 19645
subst 19644 16980 51 16995 19646
mp 19639 19643 19647
mp 19630 19638 19648
= 19622 163
imp 19650 89
all 19651
imp 19652 89
imp 367 19653
imp 611 19654
= 14514 257
imp 19656 89
all 19657
imp 19658 89
imp 123 19659
imp 482 19660
all 19661
spec 14529 5 14530
spec 19662 51 19663
spec 19655 1 19664
mp 363 19665 1985
mp 367 19666 1985
mp 19626 19649 19667
intro 19668
intro 19669
gen 19670
gen 19671
mp 375 19621 19672
intro 19673
gen 6799
mp 359 19674 19675
intro 19676
= 51 290
imp 19678 89
all 19679
imp 19680 89
imp 19681 89
imp 288 19682
imp 19683 89
= 51 309
imp 19685 89
all 19686
imp 19687 89
imp 19688 89
imp 307 19689
imp 19690 89
s 4927
+ 19692 1
= 19693 323
imp 19694 89
all 19695
imp 19696 89
+ 328 4927
= 51 19698
imp 19699 89
all 19700
imp 19701 89
imp 19702 89
imp 19697 19703
imp 19704 89
imp 19691 19705
imp 301 19706
all 19707
all 19708
imp 19684 89
imp 19709 19710
imp 19711 89
imp 19712 89
imp 19684 19713
imp 19714 89
imp 19715 89
all 19716
imp 19717 89
spec 350 51 1985
s 16980
= 282 19720
imp 19721 89
all 19722
imp 19723 89
* 1 19720
+ 19725 51
= 51 19726
imp 19727 89
all 19728
imp 19729 89
imp 19730 89
imp 19724 19731
imp 19732 89
* 183 51
s 19734
= 7 19735
imp 19736 89
all 19737
imp 19738 89
* 1 19735
+ 19740 5
= 51 19741
imp 19742 89
all 19743
imp 19744 89
imp 19745 89
imp 19739 19746
imp 19747 89
s 4926
+ 19749 1
* 321 51
s 19751
= 19750 19752
imp 19753 89
all 19754
imp 19755 89
* 1 19752
+ 19757 4926
= 51 19758
imp 19759 89
all 19760
imp 19761 89
imp 19762 89
imp 19756 19763
imp 19764 89
imp 19748 19765
imp 301 19766
all 19767
all 19768
imp 19733 89
imp 19769 19770
imp 19771 89
imp 19772 89
imp 19733 19773
imp 19774 89
spec 19716 51 1985
+ 281 0
= 19777 19720
spec 19722 0 1985
= 19777 1
+ 51 51
= 1 19720
= 19720 1
= 1 19781
= 19781 1
+ 51 0
s 19786
= 19787 208
add0 51
law 19789
refl 19787
law 19791
subst 19788 19786 51 19790 19792
addS 51 0
law 19794
subst 19785 19787 281 19793 19795
refl 19781
law 19797
subst 19784 19781 281 19796 19798
= 19720 208
refl 19720
law 19801
subst 19800 16980 51 16995 19802
subst 19783 281 19781 19799 19803
subst 19782 19720 19781 19804 19802
+ 19781 0
add0 19781
law 19807
= 19777 17437
refl 19777
law 19810
subst 19809 281 19781 19799 19811
subst 19780 19806 19781 19808 19812
subst 19780 19781 19720 19805 19813
mp 19778 19779 19814
intro 19815
mp 19724 1985 19816
* 0 19720
+ 19818 51
= 51 19819
spec 19728 0 1985
= 1 19819
= 19819 1
+ 0 51
spec 3 51 1985
= 19819 17432
= 19818 1
* 0 19781
spec 49 19781 1985
= 19818 48
refl 19818
law 19831
subst 19830 19720 19781 19804 19832
subst 19827 19828 0 19829 19833
refl 19819
law 19835
subst 19826 19818 0 19834 19836
subst 19823 19824 51 19825 19837
subst 19822 19819 51 19838 19836
mp 19820 19821 19839
intro 19840
mp 19730 19817 19841
intro 19842
mp 19733 1985 19843
mp 19769 1985 13034
mp 19733 19845 19843
intro 19846
mp 19772 19844 19847
intro 19848
mp 19775 19776 19849
intro 19850
mp 19718 19719 19851
intro 19852
gen 19853
mp 353 19677 19854
intro 19855
spec 5807 1 1985
= 260 258
spec 5795 5 1985
+ 142 3446
= 1 19860
refl 258
law 19862
subst 19861 258 260 1985 19863
mp 19858 19859 19864
intro 19865
mp 5797 19857 19866
intro 19867
mp 5809 1985 19868
intro 19869
gen 19870
mp 263 1985 19871
intro 19872
dne 19873
mp 5800 1985 19874
intro 19875
gen 19876
mp 266 1985 19877
intro 19878
dne 19879
intro 19880
gen 19881
gen 19882
gen 19883
mp 280 19856 19884
intro 19885
mp 201 1985 14317
intro 19887
dne 19888
intro 19889
gen 19890
gen 19891
mp 256 19886 19892
intro 19893
imp 4541 89
spec 224 5 16707
mp 219 19896 9474
spec 19467 1 19468
subst 4541 1 5 1985 4553
mp 119 19898 19899
mp 123 1985 19900
intro 19901
mp 19895 19897 19902
intro 19903
gen 19904
gen 19905
mp 252 19894 19906
intro 19907
imp 132 89
= 236 235
= 235 5178
imp 19911 3359
imp 3361 19912
= 5178 236
imp 19914 1527
imp 14460 19915
all 19916
spec 241 5 1985
spec 19917 17 19918
spec 19913 1 19919
imp 19304 486
spec 221 17 1985
spec 19921 5 19922
mp 19909 19923 1985
mp 497 19920 19924
* 127 6
= 1 19926
refl 235
law 19928
subst 19927 235 236 1985 19929
mp 19910 19925 19930
subst 1380 5 17 19931 2895
mp 37 1985 19932
intro 19933
= 5178 235
imp 19935 1971
imp 147 19936
* 142 208
= 19938 236
imp 19939 6247
imp 2027 19940
all 19941
spec 241 17 1985
spec 19942 5 19943
spec 19937 1 19944
mp 132 19945 1985
mp 237 19946 1985
mp 37 1985 19947
intro 19948
mp 19909 19934 19949
intro 19950
dne 19951
intro 19952
gen 19953
gen 19954
gen 19955
mp 245 19908 19956
intro 19957
= 18609 0
= 142 143
= 1 8798
refl 5968
law 19962
subst 19961 5968 127 5970 19963
subst 19960 0 1 4562 19964
subst 9346 128 17 1985 19965
intro 19966
= 19175 0
= 15592 0
imp 19969 206
spec 233 64 1985
spec 19970 1 19971
+ 4701 5
= 19973 1
= 1 19313
mulS 1 5
law 19976
refl 18609
law 19978
subst 19975 18609 19175 19977 19979
subst 19974 18609 0 1985 19980
mp 19968 19972 19981
mp 206 19967 19982
intro 19983
+ 19926 18609
+ 19926 0
= 19985 19986
+ 1 19313
= 19988 17437
= 19313 0
imp 19989 19990
+ 1 19318
= 19992 13
= 19318 5
imp 19993 19994
all 19995
spec 46 18609 1985
spec 19996 0 19997
spec 19991 19926 19998
* 142 183
+ 20000 19313
= 20001 1
* 128 6
* 2150 183
= 20004 1
* 17 6
* 127 183
= 20007 1
+ 20000 0
= 1 20009
add0 19926
law 20011
refl 19986
law 20013
subst 20010 19986 19926 20012 20014
= 1 20000
refl 19926
law 20017
subst 20016 19926 20006 1985 20018
subst 20008 19926 19986 20015 20019
* 1 183
= 20004 20021
refl 20003
law 20023
subst 20022 128 17 1985 20024
subst 20005 20006 19986 20020 20025
+ 4926 127
+ 64 20027
+ 1 20028
= 1 20004
* 7567 15127
* 2145 10090
= 20032 1
+ 1 64
+ 20034 20027
+ 17672 1
+ 5 15592
= 20036 20037
spec 22 64 14920
spec 20038 20027 20039
* 1 15127
* 127 15127
+ 20041 20042
* 5 10090
* 142 10090
+ 20044 20045
= 20046 1
+ 20034 20042
+ 17672 20045
= 20049 20036
= 20045 1
+ 127 4926
spec 7188 4926 7189
+ 2798 163
+ 2292 161
= 20055 1
+ 127 163
+ 142 161
= 20058 143
refl 20057
law 20060
subst 20059 163 4926 5227 20061
= 20055 17956
refl 20054
law 20064
subst 20063 2798 127 3506 20065
subst 20056 20057 20052 20062 20066
* 142 354
+ 2292 259
= 20068 20069
spec 17742 51 17743
spec 20070 5 20071
subst 20051 20054 20052 20067 20072
subst 20051 20052 20027 20053 20073
refl 20048
law 20075
subst 20050 20042 20027 20074 20076
+ 1 20045
= 20046 20078
= 20044 1
+ 52 64
+ 14970 4701
+ 1 4701
= 20082 20083
refl 20081
law 20085
subst 20084 52 1 15027 20086
spec 15034 5 15035
subst 20080 20081 20034 20087 20088
refl 20043
law 20090
subst 20079 20041 20034 20089 20091
subst 20047 20048 20035 20077 20092
* 2145 1
+ 59 259
= 20094 20095
spec 79 127 15045
spec 20096 15127 20097
subst 20033 20043 20035 20093 20098
subst 20033 20035 20029 20040 20099
* 7567 6
* 2145 183
= 20102 20094
refl 20101
law 20104
subst 20103 6 15127 17421 20105
subst 20022 128 7567 8336 20024
subst 20005 20101 20031 20106 20107
subst 20005 20031 20029 20100 20108
subst 20030 20003 20029 20109 20024
+ 20027 20034
+ 1653 142
+ 20112 17672
= 20113 1
+ 64 127
+ 1 20115
+ 4926 20116
+ 4701 142
+ 5 20118
+ 1653 20119
= 20120 1
+ 4926 20115
+ 1 20122
+ 1653 20118
+ 5 20124
= 20125 8
+ 1653 15592
+ 4701 16860
= 20127 20128
spec 17848 64 17849
spec 20129 127 20130
refl 20123
law 20132
subst 20126 20122 20028 20131 20133
spec 17848 1 17849
spec 16862 20115 20135
subst 20121 20123 20029 20134 20136
+ 127 20034
+ 4926 20138
+ 142 17672
+ 1653 20140
= 20141 16860
= 20140 1
+ 127 64
+ 1 20144
+ 142 4701
+ 5 20146
= 20147 8
spec 7188 64 7189
refl 20145
law 20150
subst 20148 20144 20115 20149 20151
spec 8936 64 15367
subst 20143 20145 20116 20152 20153
refl 20139
law 20155
subst 20142 20138 20116 20154 20156
+ 20112 1
+ 1653 143
= 20158 20159
+ 912 5
+ 20161 1
= 20162 17845
all 20163
spec 23 4926 1985
spec 20164 127 20165
spec 20160 20034 20166
subst 20114 20139 20117 20157 20167
subst 20114 20117 20029 20137 20168
+ 20027 18609
+ 20112 19313
= 20171 20158
= 19313 1
= 19313 59
subst 20174 6 15127 17421 19979
subst 20173 20041 20034 20089 20175
refl 20170
law 20177
subst 20172 18609 20034 20176 20178
= 20001 19988
= 20000 1
= 20000 259
subst 20182 6 15127 17421 20018
subst 20181 20042 20027 20074 20183
refl 19985
law 20185
subst 20180 19926 20027 20184 20186
subst 20002 20170 20111 20179 20187
subst 20002 20111 20029 20169 20188
subst 20002 20029 20003 20110 20189
subst 20002 20003 19986 20026 20190
mp 19987 19999 20191
mp 19959 19984 20192
mp 1971 1985 20193
intro 20194
gen 20195
mp 131 1985 20196
intro 20197
dne 20198
intro 20199
intro 20200
gen 20201
gen 20202
gen 20203
mp 242 19958 20204
intro 20205
+ 5 208
= 20207 0
= 208 0
imp 20208 20209
imp 232 20210
all 20211
= 17437 0
imp 20213 6752
ind 232
mp 20214 20215 6768
= 9 0
nz 8
law 20218
s 18
= 20220 1
+ 17 6
= 1 20222
addS 5 1
law 20224
refl 20207
law 20226
subst 20223 20207 9 20225 20227
subst 20221 20207 0 1985 20228
mp 20217 20219 20229
intro 20230
dne 20231
intro 20232
intro 20233
gen 20234
mp 20212 20216 20235
gen 20236
mp 234 20206 20237
intro 20238
spec 2111 1 2112
spec 5579 5 20240
spec 11973 1 11974
mp 123 20242 1985
mp 202 20243 1985
mp 201 20241 20244
mp 219 20245 1985
mp 2083 2084 20246
intro 20247
dne 20248
intro 20249
intro 20250
gen 20251
gen 20252
mp 230 20239 20253
intro 20254
mp 207 18924 1985
spec 1989 1 1985
+ 676 5
= 20258 1
= 1 148
refl 150
law 20261
subst 20260 150 17 1985 20262
subst 1360 17 150 20263 3383
= 20258 143
+ 51 7567
+ 127 208
+ 142 6
= 1 20268
= 20268 1
+ 142 15127
= 20271 1
+ 51 2150
= 20273 354
refl 10139
law 20275
subst 20274 128 7567 8336 20276
+ 142 354
+ 51 143
= 20278 20279
spec 15359 51 15360
spec 20280 1 20281
subst 20272 10139 20266 20277 20282
= 20268 143
refl 20267
law 20285
subst 20284 208 354 17451 20286
subst 20270 10138 20266 20283 20287
subst 20269 20267 20266 20288 20286
+ 10092 1
+ 10136 5
= 20291 1
+ 10136 1
= 20293 20279
spec 16875 127 16876
spec 20294 1 20295
subst 20292 10139 20266 20277 20296
= 20258 13
refl 780
law 20299
subst 20298 421 10092 15909 20300
subst 20259 20290 20266 20297 20301
subst 20259 20266 20267 20289 20302
subst 20265 208 5 8045 20303
subst 20259 150 17 20264 20304
mp 5574 20257 20305
intro 20306
mp 1991 1985 20307
intro 20308
gen 20309
mp 211 20256 20310
intro 20311
dne 20312
mp 5577 1985 20313
intro 20314
= 127 128
subst 20316 0 1 4562 9840
subst 3362 25 5 1985 20317
mp 37 1985 20318
intro 20319
dne 20320
mp 5577 1985 20321
intro 20322
mp 207 20315 20323
intro 20324
dne 20325
mp 5577 1985 20326
intro 20327
gen 20328
mp 122 1985 20329
intro 20330
dne 20331
intro 20332
intro 20333
gen 20334
gen 20335
mp 226 20255 20336
intro 20337
= 8 183
imp 20339 89
all 20340
imp 20341 89
imp 253 20342
all 20343
imp 221 20344
all 20345
imp 112 89
imp 20347 1202
all 20348
ind 221
mp 112 1985 6705
intro 20351
dne 20352
intro 20353
gen 20354
mp 20349 20350 20355
spec 190 1 1985
spec 189 17 20357
spec 19921 1 1985
imp 750 6463
spec 190 17 1985
spec 20360 1 20361
mp 136 20362 1985
subst 2020 208 5 8045 20363
mp 5577 1985 20364
intro 20365
mp 410 20359 20366
mp 402 20358 20367
subst 19300 208 5 8045 20368
mp 5489 1985 20369
intro 20370
gen 20371
mp 211 20256 20372
intro 20373
dne 20374
mp 20342 1985 20375
intro 20376
spec 112 6 1985
subst 19234 0 1 4562 20378
mp 20342 1985 20379
intro 20380
mp 207 20377 20381
intro 20382
dne 20383
intro 20384
gen 20385
intro 20386
gen 20387
mp 20346 20356 20388
mp 222 20338 20389
intro 20390
imp 20209 89
= 6 208
imp 20393 89
all 20394
imp 20395 89
imp 20392 20396
imp 213 20397
all 20398
imp 6752 89
= 0 208
imp 20401 89
all 20402
imp 20403 89
imp 20400 20404
ind 213
mp 6752 1985 5600
intro 20407
dne 20408
intro 20409
mp 20405 20406 20410
= 208 208
spec 20394 1 1985
refl 208
law 20414
mp 20412 20413 20415
intro 20416
intro 20417
intro 20418
gen 20419
mp 20399 20411 20420
mp 214 20391 20421
intro 20422
mp 201 20241 1985
spec 125 1 1985
spec 124 5 20425
subst 1380 5 1 1985 2895
mp 4541 20426 20427
mp 219 20424 20428
mp 2083 2084 20429
intro 20430
intro 20431
gen 20432
gen 20433
mp 205 20423 20434
intro 20435
nz 1
law 20437
= 20207 8736
+ 1 6
= 20440 17437
= 6 0
imp 20441 20442
+ 1 183
= 20444 13
= 183 5
imp 20445 20446
all 20447
spec 46 208 1985
spec 20448 0 20449
spec 20443 5 20450
= 20222 1
subst 17390 5 8736 8742 1985
+ 17 15127
= 20454 1
+ 17 354
= 20456 17399
spec 15207 51 15208
spec 20457 1 20458
subst 20455 16360 17387 17397 20459
= 20222 25
subst 20461 208 354 17451 20227
subst 20452 16359 17387 20460 20462
subst 20452 17387 7 17426 20463
subst 20452 7 8736 20453 20464
mp 20439 20451 20465
mp 20209 20438 20466
mp 89 1985 20467
intro 20468
gen 20469
mp 194 1985 20470
intro 20471
dne 20472
intro 20473
gen 20474
mp 197 20436 20475
intro 20476
spec 6493 1 1985
+ 421 5
= 20479 208
subst 1380 5 25 8622 2895
= 20479 1
+ 51 42
s 25
s 150
= 1 20485
= 20485 1
+ 42 51
+ 7532 51
= 20489 1
+ 1 10090
spec 16361 17 16363
+ 1 10110
+ 5 10112
= 20494 8
refl 20493
law 20496
subst 20495 10110 10090 10111 20497
+ 7532 1
= 20499 15205
spec 22 17 14920
spec 20500 51 20501
subst 20490 20493 20491 20498 20502
subst 20490 20491 20483 20492 20503
s 42
= 1 20489
+ 42 0
s 20507
+ 7532 0
s 20509
= 20510 208
add0 42
law 20512
refl 20508
law 20514
subst 20511 20507 42 20513 20515
addS 42 0
law 20517
subst 20490 20508 20505 20516 20518
refl 20488
law 20520
subst 20506 20488 20505 20519 20521
= 20485 208
refl 20484
law 20524
subst 20523 25 42 7570 20525
subst 20487 20505 20488 20522 20526
subst 20487 20488 20483 20504 20527
subst 20486 20484 20483 20528 20525
+ 10092 5
= 20530 1
+ 51 150
= 20532 354
refl 17399
law 20534
subst 20533 25 42 7570 20535
= 20290 10139
spec 16875 17 16876
spec 20537 1 20538
subst 20531 17399 20483 20536 20539
= 20479 13
refl 184
law 20542
subst 20541 183 10090 10127 20543
subst 20482 17398 20483 20540 20544
subst 20482 20483 20484 20529 20545
subst 20480 25 5 20481 20546
mp 185 20478 20547
intro 20548
mp 6495 1985 20549
intro 20550
gen 20551
mp 122 1985 20552
intro 20553
dne 20554
intro 20555
gen 20556
gen 20557
mp 191 20477 20558
intro 20559
spec 145 1 1985
+ 128 5
= 20562 18
= 8953 128
= 2150 127
imp 20564 20565
= 12516 8
= 2151 5
imp 20567 20568
all 20569
spec 40 128 1985
spec 20570 17 20571
spec 20566 5 20572
+ 2150 17
= 20574 1
+ 1 7532
+ 148 5
= 1 20577
= 20577 1
+ 1235 5
= 20580 1
+ 5 7567
spec 32 127 15223
+ 17 2150
= 20584 25
refl 15205
law 20586
subst 20585 128 7567 8336 20587
+ 1235 1
+ 17 143
= 20589 20590
spec 14878 127 14879
spec 20591 1 20592
subst 20581 15205 20582 20588 20593
subst 20581 20582 20576 20583 20594
= 20577 13
refl 174
law 20597
subst 20596 150 7532 7853 20598
subst 20579 20499 20576 20595 20599
subst 20578 174 20576 20600 20598
+ 7567 5
+ 2145 17
= 20603 1
+ 1 150
+ 5 148
= 20606 8
refl 20605
law 20608
subst 20607 150 7532 7853 20609
+ 2145 1
= 20611 8935
spec 22 127 14920
spec 20612 5 20613
subst 20604 20605 20576 20610 20614
= 20574 42
refl 20562
law 20617
subst 20616 128 7567 8336 20618
subst 20575 20602 20576 20615 20619
subst 20575 20576 174 20601 20620
subst 20575 174 18 1985 20621
mp 20563 20573 20622
mp 129 20561 20623
intro 20624
mp 147 1985 20625
intro 20626
gen 20627
mp 177 1985 20628
intro 20629
dne 20630
intro 20631
gen 20632
gen 20633
gen 20634
mp 182 20560 20635
intro 20636
+ 1153 1
= 20638 161
imp 20639 89
all 20640
imp 20641 89
+ 2970 1
= 20643 1153
imp 20644 89
all 20645
imp 20646 89
+ 4926 259
+ 1153 20648
= 20649 161
spec 20645 20648 1985
+ 1653 64
+ 2970 20652
= 20653 1073
subst 3431 593 142 1985 3437
subst 6037 142 593 20655 6615
* 3430 5
+ 1653 20657
+ 2970 20658
* 3430 1
= 20659 20660
= 1 2150
refl 128
law 20663
subst 20662 128 17 1985 20664
subst 1360 17 128 20665 3383
= 20659 1
+ 4926 912
+ 5198 20668
+ 64 20669
* 593 128
* 3430 2150
= 1 20672
= 20672 1
* 3425 7567
* 3428 2145
= 20676 1
+ 64 4926
+ 5198 912
+ 20678 20679
+ 4701 1653
+ 952 4894
+ 20681 20682
= 20683 1
+ 4926 20679
+ 64 20685
+ 1653 20682
+ 4701 20687
= 20688 15592
+ 1653 8930
+ 952 16860
= 20690 20691
spec 17848 5198 17849
spec 20692 912 20693
refl 20686
law 20695
subst 20689 20685 20669 20694 20696
+ 20681 1
= 20698 20128
spec 15698 4926 15699
spec 20699 20679 20700
subst 20684 20686 20670 20697 20701
* 5 7567
* 317 7567
+ 20703 20704
* 17 2145
* 630 2145
+ 20706 20707
= 20708 1
+ 20678 20704
+ 20681 20707
= 20711 20698
= 20707 1
+ 1239 1153
+ 1301 2970
= 20715 1
+ 5198 1153
+ 952 2970
= 20718 8930
spec 8962 127 8963
refl 20717
law 20721
subst 20719 1153 912 20720 20722
+ 1 2970
= 20715 20724
refl 20714
law 20726
subst 20725 1239 5198 8964 20727
subst 20716 20717 20679 20723 20728
* 630 8
+ 1301 1304
= 20730 20731
spec 9525 1 9526
spec 20732 127 20733
subst 20713 20714 20679 20729 20734
refl 20710
law 20736
subst 20712 20704 20679 20735 20737
+ 1 20707
= 20708 20739
= 20706 1
+ 59 4926
+ 69 1653
= 20743 17694
refl 20742
law 20745
subst 20744 59 64 4733 20746
spec 14983 1 14984
spec 72 127 20748
subst 20741 20742 20678 20747 20749
refl 20705
law 20751
subst 20740 20703 20678 20750 20752
subst 20709 20710 20680 20738 20753
* 3428 1
+ 70 1304
= 20755 20756
* 150 1
+ 376 59
= 20758 20759
all 20760
spec 80 5 1985
spec 20761 317 20762
spec 20757 7567 20763
subst 20677 20705 20680 20754 20764
subst 20677 20680 20670 20702 20765
* 3425 128
* 3428 2150
= 20768 20755
refl 20767
law 20770
subst 20769 128 7567 8336 20771
* 1 2150
= 20672 20773
refl 20671
law 20775
subst 20774 593 3425 3435 20776
subst 20674 20767 20675 20772 20777
subst 20674 20675 20670 20766 20778
subst 20673 20671 20670 20779 20776
+ 5198 4926
+ 64 20781
+ 912 20782
+ 952 1653
+ 4701 20784
+ 4894 20785
= 20786 1
+ 912 20781
+ 64 20788
+ 4894 20784
+ 4701 20790
= 20791 15592
= 20790 1
+ 912 4926
+ 5198 20794
+ 4894 1653
+ 952 20796
= 20797 8930
+ 1 4894
= 8482 20799
spec 15 912 1985
spec 20800 4926 20801
refl 20795
law 20803
subst 20798 20794 20668 20802 20804
+ 4894 8930
+ 952 8482
= 20806 20807
+ 4997 8
+ 4997 1
+ 5 20810
= 20809 20811
all 20812
spec 34 912 1985
spec 20813 5198 20814
spec 20808 4926 20815
subst 20793 20795 20669 20805 20816
refl 20789
law 20818
subst 20792 20788 20669 20817 20819
+ 4894 15592
+ 4701 8482
= 20821 20822
spec 20813 64 20814
spec 20823 20781 20824
subst 20787 20789 20670 20820 20825
* 593 1
+ 4926 20827
+ 912 20828
+ 4894 20658
= 20830 8482
= 20658 1
+ 64 5198
+ 4926 20833
+ 4701 952
+ 1653 20835
= 20836 1
+ 4926 5198
+ 64 20838
+ 1653 952
+ 4701 20840
= 20841 15592
spec 17695 5198 17696
refl 20839
law 20844
subst 20842 20838 20781 20843 20845
spec 20129 5198 20130
subst 20837 20839 20782 20846 20847
= 20658 16860
= 20657 1
* 3425 1
* 3428 5
= 20852 1
+ 59 1239
+ 69 1301
= 20855 1
+ 64 1239
+ 4701 1301
= 20858 15592
refl 20857
law 20860
subst 20859 1239 5198 8964 20861
= 20855 9494
refl 20854
law 20864
subst 20863 59 64 4733 20865
subst 20856 20857 20833 20862 20866
spec 20757 1 20763
subst 20853 20854 20833 20867 20868
= 20657 64
refl 20827
law 20871
subst 20870 593 3425 3435 20872
subst 20850 20851 20833 20869 20873
refl 20828
law 20875
subst 20849 20827 20833 20874 20876
subst 20832 20834 20782 20848 20877
refl 20829
law 20879
subst 20831 20828 20782 20878 20880
+ 1 20658
= 20659 20882
+ 1153 20828
refl 20884
law 20885
subst 20883 1153 912 20720 20886
subst 20667 20829 20783 20881 20887
subst 20667 20783 20670 20826 20888
subst 20667 20670 20671 20780 20889
subst 20661 128 17 20666 20890
subst 20654 593 142 20656 20891
mp 20650 20651 20892
intro 20893
mp 20647 1985 20894
intro 20895
gen 20896
mp 131 1985 20897
intro 20898
dne 20899
mp 20642 1985 20900
intro 20901
gen 20902
mp 146 1985 20903
intro 20904
dne 20905
intro 20906
intro 20907
gen 20908
gen 20909
gen 20910
gen 20911
mp 173 20637 20912
intro 20913
+ 10083 1
= 20915 148
imp 20916 89
all 20917
imp 20918 89
+ 1156 1
= 20920 10083
imp 20921 89
all 20922
imp 20923 89
+ 10083 8
= 20925 148
spec 20922 8 1985
+ 1156 18
= 20928 7567
+ 3430 1
= 20928 20930
= 20928 1
+ 5 8885
+ 1 20933
+ 593 128
+ 3430 2150
= 1 20936
= 20936 1
+ 3425 7567
+ 3428 2145
= 20940 1
+ 1 8885
+ 5 20942
spec 32 8885 15223
+ 317 7567
+ 5 20945
+ 630 2145
+ 17 20947
= 20948 25
= 20947 1
+ 1 10083
+ 5 1156
= 20952 8
spec 3433 127 3434
refl 20951
law 20955
subst 20953 10083 8885 20954 20956
+ 637 8
+ 5 2085
= 20958 20959
all 20960
spec 34 317 1985
spec 20961 1 20962
spec 7523 127 20963
subst 20950 20951 20942 20957 20964
refl 20946
law 20966
subst 20949 20945 20942 20965 20967
+ 3428 1
+ 17 2514
= 20969 20970
spec 14878 317 14879
spec 20971 7567 20972
subst 20941 20946 20943 20968 20973
subst 20941 20943 20934 20944 20974
+ 3425 128
+ 3428 2150
= 20977 20969
refl 20976
law 20979
subst 20978 128 7567 8336 20980
+ 1 2150
= 20936 20982
refl 20935
law 20984
subst 20983 593 3425 3435 20985
subst 20938 20976 20939 20981 20986
subst 20938 20939 20934 20975 20987
subst 20937 20935 20934 20988 20985
+ 8885 13
+ 8896 9191
= 20991 1
+ 1 3425
+ 127 20993
+ 5 3428
+ 142 20995
= 20996 1
+ 127 3425
+ 1 20998
+ 142 3428
+ 5 21000
= 21001 8
+ 142 25
= 21003 20590
spec 15359 5 15360
spec 21004 317 21005
refl 20999
law 21007
subst 21002 20998 20933 21006 21008
spec 8936 3425 15367
subst 20997 20999 20934 21009 21010
+ 317 13
+ 127 21012
+ 630 9191
+ 142 21014
= 21015 143
= 21014 1
+ 1 593
+ 5 3430
= 21019 8
refl 21018
law 21021
subst 21020 593 3425 3435 21022
spec 7523 5 20963
subst 21017 21018 20993 21023 21024
refl 21013
law 21026
subst 21016 21012 20993 21025 21027
+ 8896 1
+ 142 2514
= 21029 21030
= 9254 15356
all 21032
spec 23 127 1985
spec 21033 317 21034
spec 21031 13 21035
subst 20992 21013 20994 21028 21036
subst 20992 20994 20934 21011 21037
+ 8885 8
+ 8896 18
= 21040 21029
refl 21039
law 21042
subst 21041 8 13 9213 21043
+ 1 18
= 20928 21045
refl 20925
law 21047
subst 21046 10083 8885 20954 21048
subst 20932 21039 20990 21044 21049
subst 20932 20990 20934 21038 21050
subst 20932 20934 20935 20989 21051
subst 20931 128 17 20666 21052
subst 20929 593 142 20656 21053
mp 20926 20927 21054
intro 21055
mp 20924 1985 21056
intro 21057
gen 21058
mp 131 1985 21059
intro 21060
dne 21061
mp 20919 1985 21062
intro 21063
gen 21064
mp 146 1985 21065
intro 21066
dne 21067
intro 21068
intro 21069
gen 21070
gen 21071
gen 21072
gen 21073
mp 160 20914 21074
intro 21075
= 8934 17
spec 6481 8 1985
+ 317 18
= 21079 1
= 21079 13
subst 2152 2150 127 1985 2158
refl 127
law 21083
subst 5878 127 2150 21082 21084
+ 1 2145
+ 2151 5
= 1 21087
= 21087 1
+ 2148 5
= 21090 1
+ 5 6602
spec 32 142 15223
+ 17 593
= 21094 25
refl 8935
law 21096
subst 21095 143 6602 8526 21097
+ 2148 1
+ 17 2023
= 21099 21100
spec 14878 142 14879
spec 21101 1 21102
subst 21091 8935 21092 21098 21103
subst 21091 21092 21086 21093 21104
= 21087 13
refl 8953
law 21107
subst 21106 2150 2145 2156 21108
subst 21089 20611 21086 21105 21109
subst 21088 8953 21086 21110 21108
+ 142 13
+ 317 9191
= 21113 1
+ 5 2151
= 21115 8
refl 20982
law 21117
subst 21116 2150 2145 2156 21118
spec 7524 1 7525
spec 15358 5 21120
subst 21114 20982 21086 21119 21121
= 21079 2023
refl 8934
law 21124
subst 21123 8 13 9213 21125
subst 21080 21112 21086 21122 21126
subst 21080 21086 8953 21111 21127
subst 21081 2150 127 21085 21128
subst 21080 128 17 20666 21129
mp 21077 21078 21130
intro 21131
mp 6483 1985 21132
intro 21133
gen 21134
mp 131 1985 21135
intro 21136
dne 21137
mp 14460 1985 21138
intro 21139
gen 21140
mp 131 1985 21141
intro 21142
dne 21143
intro 21144
intro 21145
gen 21146
gen 21147
gen 21148
mp 141 21076 21149
intro 21150
= 8736 1
spec 121 0 1985
= 8675 1
subst 21154 5 1 1985 8739
mp 21152 21153 21155
intro 21156
intro 21157
gen 21158
gen 21159
mp 126 21151 21160
intro 21161
= 17432 208
spec 115 51 1985
= 1 6
subst 21165 208 354 17451 20415
subst 17436 354 208 21166 17434
mp 21163 21164 21167
intro 21168
gen 21169
mp 118 21162 21170
intro 21171
spec 110 1 1985
mp 3 21173 6174
intro 21174
gen 21175
mp 113 21172 21176
intro 21177
= 17437 1
spec 105 0 1985
mp 21179 21180 17441
intro 21181
gen 21182
mp 108 21178 21183
intro 21184
* 1 0
= 21186 0
spec 100 0 1985
mul0 1
law 21189
mp 21187 21188 21190
intro 21191
gen 21192
mp 103 21185 21193
intro 21194
spec 95 1 1985
mp 56 21196 15488
intro 21197
gen 21198
mp 98 21195 21199
intro 21200
spec 90 51 1985
mp 53 21202 15027
intro 21203
gen 21204
mp 93 21201 21205
intro 21206
* 69 208
* 17 236
= 21208 21209
imp 84 21210
all 21211
* 59 0
* 5 21186
= 21213 21214
ind 84
* 69 0
= 21217 1
= 5957 70
= 1 6754
refl 21186
law 21221
subst 21220 21186 0 21190 21222
refl 6754
law 21224
subst 21219 0 21186 21223 21225
= 1 5957
mul0 5
law 21228
subst 21227 6754 0 21229 21225
subst 2866 6754 21214 21226 21230
mul0 59
law 21232
subst 21218 0 21214 21231 21233
mp 21215 21216 21234
* 471 6
= 21236 1
+ 82 69
* 471 5
+ 21239 471
= 21240 1
+ 83 69
+ 18089 471
= 21243 1
+ 59 5
* 17 21245
+ 69 17
* 127 21247
= 21248 376
= 1 20006
mulS 5 1
law 21251
refl 236
law 21253
subst 21250 236 21245 21252 21254
refl 21246
law 21256
subst 21249 21245 236 21255 21257
= 1 21248
* 127 1345
+ 18089 376
= 21260 21261
spec 8331 59 8332
spec 21262 5 21263
subst 21259 21246 21242 21264 21257
subst 21244 21246 21209 21258 21265
= 21240 17204
refl 21238
law 21268
subst 21267 82 83 1985 21269
subst 21241 21242 21209 21266 21270
mulS 69 1
law 21272
subst 21237 21238 21209 21271 21273
intro 21274
gen 21275
mp 21212 21235 21276
gen 21277
gen 21278
mp 87 21207 21279
intro 21280
* 1270 5
= 21282 1
* 1 18
* 5 1270
= 21285 1
+ 4730 64
+ 4926 4701
= 21288 1
+ 70 64
+ 163 4701
= 21291 5917
spec 66 1 1985
spec 65 5 21293
refl 21290
law 21295
subst 21292 64 59 21294 21296
= 21288 20083
spec 65 17 21293
refl 21287
law 21300
subst 21298 4730 70 21299 21301
subst 21289 21290 77 21297 21302
* 5 128
+ 4926 59
= 21304 21305
spec 73 17 15019
spec 21306 5 21307
subst 21286 21287 77 21303 21308
* 1270 1
* 1 1270
= 21310 21311
spec 66 18 1985
spec 21312 1 21313
subst 21283 21284 77 21309 21314
gen 21315
gen 21316
gen 21317
mp 81 21281 21318
intro 21319
* 17 20207
+ 69 235
= 21321 21322
imp 72 21323
all 21324
* 5 17437
+ 59 6754
= 21326 21327
ind 72
* 17 8736
= 21330 1
= 69 1
+ 59 0
+ 69 0
= 21334 1345
refl 21333
law 21336
subst 21335 0 6754 21230 21337
= 1 21334
add0 59
law 21340
subst 21339 21333 59 21341 21337
subst 21332 21333 21327 21338 21342
= 21330 70
refl 21326
law 21345
subst 21344 17437 1 17441 21346
subst 21331 59 21327 21343 21347
mp 21328 21329 21348
* 127 20222
= 21350 1
* 17 9
* 127 20220
= 21353 1
+ 68 17
* 127 18
+ 21356 127
= 21357 1
+ 71 17
+ 471 163
+ 21360 127
= 21361 1
+ 70 17
+ 69 21363
+ 163 127
+ 471 21365
= 21366 1481
mulS 17 1
law 21368
subst 19927 235 21363 21369 19929
refl 21364
law 21371
subst 21367 21363 235 21370 21372
+ 21360 1
+ 471 5917
= 21374 21375
+ 6228 1
+ 1512 8
= 21377 21378
all 21379
spec 23 69 1985
spec 21380 70 21381
spec 21376 17 21382
subst 21362 21364 21322 21373 21383
= 21357 7567
refl 21355
law 21386
subst 21385 68 71 1985 21387
subst 21358 21359 21322 21384 21388
mulS 17 8
law 21390
subst 21354 21355 21322 21389 21391
= 21350 376
refl 21321
law 21394
subst 21393 20207 9 20225 21395
subst 21351 21352 21322 21392 21396
intro 21397
gen 21398
mp 21325 21349 21399
gen 21400
gen 21401
mp 75 21320 21402
intro 21403
= 236 18942
imp 65 21405
all 21406
= 21186 48
ind 65
= 6754 1
subst 4582 48 0 4580 4584
subst 21410 0 48 21411 21190
mp 21408 21409 21412
= 20006 1
= 21247 1
+ 64 5
* 6 17
= 1 21417
spec 62 1 1985
spec 61 5 21419
refl 18942
law 21421
subst 21418 18942 21416 21420 21422
= 21247 42
refl 21245
law 21425
subst 21424 59 64 1985 21426
subst 21415 21416 18942 21423 21427
subst 21414 21245 18942 21428 21252
intro 21429
gen 21430
mp 21407 21413 21431
gen 21432
mp 67 21404 21433
intro 21434
* 6 208
+ 236 208
= 21436 21437
imp 61 21438
all 21439
+ 21186 0
= 19060 21441
ind 61
= 19064 1
+ 6754 0
= 1 21445
add0 21186
law 21447
refl 21441
law 21449
subst 21446 21441 21186 21448 21450
subst 2866 21186 21441 21451 21223
subst 21444 0 21441 21452 19068
mp 21442 21443 21453
* 183 6
= 21455 1
+ 6508 183
= 21457 1
+ 60 6
+ 69 5
+ 21460 183
= 21461 1
+ 60 5
s 21463
+ 21460 17
s 21465
= 21466 1
+ 21245 1
s 21468
+ 21247 5
s 21470
= 21471 1
+ 21245 208
+ 21247 6
= 21474 20440
refl 21473
law 21476
subst 21475 21245 236 21255 21477
= 1 21474
addS 21245 1
law 21480
subst 21479 21473 21469 21481 21477
subst 21472 21473 21437 21478 21482
= 21466 208
+ 21460 1
+ 1345 5
= 21485 21486
+ 563 1
+ 1481 5
= 21488 21489
all 21490
spec 29 59 1985
spec 21491 1 21492
spec 21487 5 21493
refl 21464
law 21495
subst 21484 21463 21468 21494 21496
subst 21467 21469 21437 21483 21497
addS 60 5
law 21499
subst 21462 21464 21437 21498 21500
= 21457 20444
subst 21502 58 60 1985 19188
subst 21458 21459 21437 21501 21503
mulS 6 1
law 21505
subst 21456 19186 21437 21504 21506
intro 21507
gen 21508
mp 21440 21454 21509
gen 21510
mp 63 21435 21511
intro 21512
* 51 208
= 21514 208
imp 56 21515
all 21516
* 51 0
= 21518 0
ind 56
mul0 51
law 21521
mp 21519 21520 21522
* 51 6
= 21524 1
+ 55 51
+ 283 51
= 21527 1
+ 55 0
s 21529
+ 283 0
s 21531
= 21532 1
s 55
= 284 208
refl 21534
law 21536
subst 21535 55 1 1985 21537
= 21532 208
add0 55
law 21540
refl 21530
law 21542
subst 21539 21529 55 21541 21543
subst 21533 21534 208 21538 21544
addS 55 0
law 21546
subst 21528 21530 208 21545 21547
mulS 51 1
law 21549
subst 21525 21526 208 21548 21550
intro 21551
gen 21552
mp 21517 21523 21553
mp 57 21513 21554
intro 21555
= 14970 1
+ 21186 1
+ 6754 5
= 21559 1
= 21559 13
refl 21558
law 21562
subst 21561 21186 0 21190 21563
subst 21560 2 1 6174 21564
mulS 1 0
law 21566
subst 21557 21558 1 21565 21567
gen 21568
mp 54 21556 21569
intro 21570
* 0 208
= 21572 0
imp 49 21573
all 21574
* 0 0
= 21576 0
ind 49
mul0 0
law 21579
mp 21577 21578 21580
* 0 6
= 21582 1
+ 48 0
+ 4581 0
= 21585 1
add0 48
law 21587
subst 21586 48 0 1985 21588
mulS 0 1
law 21590
subst 21583 21584 0 21589 21591
intro 21592
gen 21593
mp 21575 21581 21594
mp 50 21571 21595
intro 21596
= 128 25
imp 21598 1971
= 143 8
imp 21600 6247
all 21601
spec 40 17 1985
spec 21602 5 21603
spec 21599 1 21604
= 150 1
= 7532 1
spec 14 5 17433
subst 21607 13 8 21608 1985
subst 21606 42 8 21609 7570
mp 36 21605 21610
intro 21611
gen 21612
gen 21613
gen 21614
mp 47 21597 21615
intro 21616
+ 17 208
= 21618 20207
imp 21619 37
imp 38 21620
all 21621
= 8736 17437
imp 21623 119
ind 38
subst 21154 17437 1 17441 1985
subst 1528 8736 1 21626 8742
intro 21627
mp 21624 21625 21628
= 20484 9
inj 25 8
law 21631
+ 127 6
= 21633 1
subst 21634 20207 9 20225 1985
= 1 21633
addS 17 1
law 21637
refl 21618
law 21639
subst 21636 21618 20484 21638 21640
subst 20487 21618 9 21635 21641
mp 21630 21632 21642
mp 36 1985 21643
intro 21644
intro 21645
gen 21646
mp 21622 21629 21647
gen 21648
gen 21649
mp 41 21617 21650
intro 21651
+ 127 18
= 21653 1
+ 1270 5
= 21655 1
+ 9191 1
+ 1238 1
= 21658 15619
spec 14878 17 14879
spec 21659 1 21660
= 21655 13
spec 7568 5 7569
refl 19
law 21664
subst 21662 18 9191 21663 21665
subst 21656 21657 31 21661 21666
= 1 21655
+ 1270 1
= 21669 15618
spec 8955 5 8956
spec 21670 1 21671
subst 21668 19 20 21672 21665
subst 21654 19 31 21667 21673
gen 21674
gen 21675
gen 21676
mp 35 21652 21677
intro 21678
+ 17 13
+ 150 17
= 1 21681
spec 8955 1 8956
spec 14877 5 21683
refl 26
law 21685
subst 21682 26 21680 21684 21686
= 21653 128
refl 20
law 21689
subst 21688 8 13 9213 21690
subst 21654 21680 26 21687 21691
subst 21656 20 26 21692 21672
gen 21693
gen 21694
gen 21695
mp 30 21679 21696
intro 21697
+ 18 208
+ 17 20207
= 21699 21700
imp 21 21701
all 21702
+ 8 0
+ 5 17437
= 21704 21705
ind 21
+ 18 0
= 21708 1
= 18 25
= 1 8736
refl 17437
law 21712
subst 21711 17437 1 17441 21713
subst 21710 1 17437 21714 8751
add0 8
law 21716
subst 21709 8 21705 21715 21717
mp 21706 21707 21718
+ 1270 6
= 21720 1
s 19
s 21655
= 21723 1
s 20
s 21653
= 21726 1
+ 17 9
+ 127 20220
= 21729 128
refl 21728
law 21731
subst 21730 9 20207 20228 21732
= 1 21729
addS 17 8
law 21735
subst 21734 21728 21725 21736 21732
subst 21727 21728 21700 21733 21737
= 21723 208
refl 21722
law 21740
subst 21739 19 20 1985 21741
subst 21724 21725 21700 21738 21742
addS 18 1
law 21744
subst 21721 21722 21700 21743 21745
intro 21746
gen 21747
mp 21703 21719 21748
gen 21749
gen 21750
mp 24 21698 21751
intro 21752
= 20207 17382
imp 14 21754
all 21755
= 17437 2
ind 14
= 1 9244
refl 2
law 21760
subst 21759 2 1 6174 21761
subst 21152 1 2 21762 17441
mp 21757 21758 21763
s 13
= 1 17385
spec 11 1 1985
spec 10 5 21767
subst 21766 17382 21765 21768 17453
= 20220 208
refl 9
law 21771
subst 21770 8 13 1985 21772
subst 20221 21765 17382 21769 21773
subst 20452 9 17382 21774 20225
intro 21775
gen 21776
mp 21756 21764 21777
gen 21778
mp 16 21753 21779
intro 21780
+ 6 208
s 20207
= 21782 21783
imp 10 21784
all 21785
+ 208 0
= 21787 17438
ind 10
+ 6 0
= 21790 1
subst 20393 1 17437 21714 20415
add0 208
law 21793
subst 21791 208 17438 21792 21794
mp 21788 21789 21795
+ 183 6
= 21797 1
s 7
s 17388
= 21800 1
s 9
s 20220
= 21803 208
refl 21802
law 21805
subst 21804 9 20207 20228 21806
= 21800 208
refl 21799
law 21809
subst 21808 7 9 1985 21810
subst 21801 21802 21783 21807 21811
addS 6 1
law 21813
subst 21798 21799 21783 21812 21814
intro 21815
gen 21816
mp 21786 21796 21817
gen 21818
mp 12 21781 21819
intro 21820
+ 0 208
= 21822 208
imp 3 21823
all 21824
+ 0 0
= 21826 0
ind 3
add0 0
law 21829
mp 21827 21828 21830
+ 0 6
= 21832 1
s 2
s 9244
= 21835 208
refl 21834
law 21837
subst 21836 2 1 1985 21838
addS 0 1
law 21840
subst 21833 21834 208 21839 21841
intro 21842
gen 21843
mp 21825 21831 21844
mp 4 21821 21845"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n7) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n1)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n7) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n9 : Nat, (((∀ n10 : Nat, (((n8 + (n0 * n9)) = ((Nat.succ 0) + (n0 * n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((n2 * n8) = n7) → False)) → False)) → ((((∀ n8 : Nat, (((n2 * n8) = n7) → False)) → False) → ((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n7) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n1)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n7) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n9 : Nat, (((∀ n10 : Nat, (((n8 + (n0 * n9)) = ((Nat.succ 0) + (n0 * n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n3) + n7) = n2) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n2) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n5 + (n0 * n7)) = (n6 + (n0 * n8))) → False)) → False) → False)) → False) → (n3 = n4)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = n2)) ∧ (∀ n7 : Nat, (((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n7)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n1)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n1))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n7) * n10))) + n8)))))))) ∧ (∃ n9 : Nat, (∃ n10 : Nat, ((n8 + (n0 * n9)) = ((Nat.succ 0) + (n0 * n10))))))) → (∃ n8 : Nat, ((n2 * n8) = n7))) ∧ ((∃ n8 : Nat, ((n2 * n8) = n7)) → (∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n7)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n1)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n1))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n7) * n10))) + n8)))))))) ∧ (∃ n9 : Nat, (∃ n10 : Nat, ((n8 + (n0 * n9)) = ((Nat.succ 0) + (n0 * n10))))))))))) → ((∃ n7 : Nat, (((Nat.succ n3) + n7) = n2)) → ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n2)) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, ((n5 + (n0 * n7)) = (n6 + (n0 * n8))))) → (n3 = n4)))))))))))))) :=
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
