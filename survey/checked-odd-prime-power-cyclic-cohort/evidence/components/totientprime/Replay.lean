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
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n5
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
* 5 3
v n3
= 27 28
imp 29 7
all 30
imp 31 7
imp 32 7
+ 1 3
* 1 11
s 35
= 34 36
imp 37 7
all 38
imp 39 7
v n2
* 3 36
+ 42 0
= 41 43
imp 44 7
all 45
imp 46 7
imp 47 7
imp 40 48
imp 49 7
s 41
+ 51 3
v n7
= 52 53
imp 54 7
all 55
imp 56 7
s 11
+ 58 3
* 51 28
s 60
= 59 61
imp 62 7
all 63
imp 64 7
* 3 61
+ 66 11
= 5 67
imp 68 7
all 69
imp 70 7
imp 71 7
imp 65 72
imp 73 7
v n8
= 12 75
imp 76 7
all 77
imp 78 7
= 12 28
imp 80 7
all 81
imp 82 7
imp 83 18
imp 79 84
all 85
s 58
+ 87 3
s 51
* 89 28
s 90
= 88 91
imp 92 7
all 93
imp 94 7
* 3 91
+ 96 58
= 5 97
imp 98 7
all 99
imp 100 7
imp 101 7
imp 95 102
imp 103 7
imp 86 104
imp 86 7
= 59 91
imp 107 7
all 108
imp 109 7
+ 96 11
= 5 111
imp 112 7
all 113
imp 114 7
imp 115 7
imp 110 116
imp 117 7
imp 106 118
imp 119 7
imp 105 120
imp 121 7
imp 74 122
imp 57 123
all 124
all 125
s 5
+ 127 3
s 13
* 129 11
s 130
= 128 131
imp 132 7
all 133
imp 134 7
* 3 131
+ 136 5
= 41 137
imp 138 7
all 139
imp 140 7
imp 141 7
imp 135 142
imp 143 7
imp 144 7
imp 126 145
imp 146 7
imp 147 7
imp 50 148
imp 149 7
imp 150 7
all 151
imp 152 7
imp 153 7
all 154
imp 155 7
s 3
= 157 28
* 75 53
= 52 159
imp 160 7
all 161
imp 162 7
v n9
* 164 75
= 12 165
imp 166 7
all 167
imp 168 7
imp 169 84
all 170
imp 171 104
imp 171 7
imp 173 118
imp 174 7
imp 172 175
imp 176 7
imp 74 177
imp 163 178
all 179
all 180
* 28 5
s 182
+ 183 3
v n6
* 185 13
s 186
* 187 11
s 188
= 184 189
imp 190 7
all 191
imp 192 7
* 3 189
+ 194 182
= 41 195
imp 196 7
all 197
imp 198 7
imp 199 7
imp 193 200
imp 201 7
imp 202 7
imp 181 203
imp 204 7
imp 205 7
imp 50 206
imp 207 7
imp 208 7
all 209
imp 210 7
imp 211 7
all 212
imp 213 7
imp 158 214
imp 156 215
imp 33 216
imp 26 217
all 218
all 219
all 220
all 221"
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
* 51 5
s 247
= 246 248
imp 249 89
all 250
imp 251 89
* 1 248
+ 253 0
= 17 254
imp 255 89
all 256
imp 257 89
imp 258 89
imp 252 259
imp 260 89
= 184 0
imp 262 89
all 263
imp 264 89
* 183 127
s 266
= 7 267
imp 268 89
all 269
imp 270 89
* 1 267
+ 272 5
= 142 273
imp 274 89
all 275
imp 276 89
imp 277 89
imp 271 278
imp 279 89
v n6
= 59 281
imp 282 89
all 283
imp 284 89
= 59 127
imp 286 89
all 287
imp 288 89
= 1 51
imp 289 290
imp 285 291
all 292
s 6
+ 294 1
s 183
* 296 127
s 297
= 295 298
imp 299 89
all 300
imp 301 89
* 1 298
+ 303 6
= 142 304
imp 305 89
all 306
imp 307 89
imp 308 89
imp 302 309
imp 310 89
imp 293 311
imp 293 89
= 7 298
imp 314 89
all 315
imp 316 89
+ 303 5
= 142 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 317 323
imp 324 89
imp 313 325
imp 326 89
imp 312 327
imp 328 89
imp 280 329
imp 265 330
all 331
all 332
imp 261 89
imp 333 334
imp 335 89
imp 336 89
imp 261 337
imp 338 89
imp 339 89
all 340
imp 341 89
imp 342 89
all 343
imp 344 89
all 345
= 246 6
imp 347 89
all 348
imp 349 89
all 350
= 246 17
imp 352 89
all 353
imp 354 89
= 246 5
imp 356 89
all 357
imp 358 89
= 246 69
imp 360 89
all 361
imp 362 89
imp 359 363
imp 355 364
all 365
all 366
* 127 1
= 368 17
imp 369 89
all 370
imp 371 89
= 368 69
imp 373 89
all 374
imp 375 89
imp 372 376
all 377
all 378
all 379
imp 188 123
all 381
all 382
= 25 69
imp 384 89
all 385
imp 386 89
imp 359 387
all 388
all 389
= 8 127
imp 391 89
all 392
imp 393 89
= 59 17
imp 395 89
all 396
imp 397 89
imp 394 398
imp 359 399
all 400
imp 136 89
imp 401 402
imp 403 89
imp 404 89
imp 359 405
imp 406 89
imp 407 89
all 408
imp 409 89
all 410
all 411
s 127
= 7 413
imp 414 89
all 415
imp 416 89
* 413 1
+ 418 5
= 419 17
imp 420 89
all 421
imp 422 89
imp 423 89
imp 417 424
imp 425 89
imp 426 89
all 427
imp 428 89
all 429
all 430
* 267 1
+ 432 5
= 433 142
imp 434 89
all 435
imp 436 89
imp 437 89
imp 271 438
imp 439 89
imp 440 280
all 441
all 442
all 443
all 444
imp 280 89
all 446
imp 447 89
all 448
all 449
all 450
imp 359 212
all 452
* 5 5
* 5 454
s 455
= 58 456
imp 457 89
all 458
imp 459 89
imp 359 460
all 461
* 127 17
* 463 59
* 163 70
= 464 465
all 466
all 467
all 468
all 469
= 246 142
imp 471 89
all 472
imp 473 89
= 8 142
imp 475 89
all 476
imp 477 89
v n5
= 59 479
imp 480 89
all 481
imp 482 89
imp 478 483
imp 359 484
all 485
= 25 127
imp 487 89
all 488
imp 489 89
= 7 17
imp 491 89
all 492
imp 493 89
* 183 479
s 495
* 496 5
* 413 479
s 498
* 499 1
s 500
= 497 501
imp 502 89
all 503
imp 504 89
imp 505 89
all 506
imp 507 89
imp 494 508
imp 490 509
imp 486 510
imp 474 511
all 512
all 513
all 514
all 515
s 70
* 5 517
+ 518 1
* 17 519
s 520
s 69
* 522 517
= 521 523
all 524
all 525
all 526
imp 219 289
imp 359 528
all 529
= 7 127
imp 531 89
all 532
imp 533 89
* 6 142
s 535
* 536 1
* 413 142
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
imp 355 551
all 552
all 553
s 418
+ 463 5
* 555 556
+ 17 557
* 1 556
+ 559 17
* 560 413
+ 561 5
= 558 562
all 563
all 564
all 565
all 566
= 184 539
imp 568 89
all 569
imp 570 89
* 1 539
+ 572 17
= 479 573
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
+ 479 5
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
= 246 127
imp 601 89
all 602
imp 603 89
= 59 142
imp 605 89
all 606
imp 607 89
imp 394 608
imp 359 609
all 610
= 5 573
imp 612 89
all 613
imp 614 89
imp 615 89
imp 571 616
imp 617 89
= 184 479
imp 619 89
all 620
imp 621 89
* 183 281
s 623
= 7 624
imp 625 89
all 626
imp 627 89
v n7
* 1 624
+ 630 5
= 629 631
imp 632 89
all 633
imp 634 89
imp 635 89
imp 628 636
imp 637 89
= 127 631
imp 639 89
all 640
imp 641 89
imp 642 89
imp 628 643
imp 644 89
imp 638 645
imp 622 646
all 647
all 648
imp 649 89
imp 618 650
imp 651 89
imp 652 89
all 653
imp 654 89
imp 394 655
imp 611 656
imp 604 657
all 658
all 659
all 660
all 661
imp 280 478
all 663
all 664
all 665
all 666
imp 215 494
all 668
all 669
s 142
+ 671 1
s 479
= 672 673
imp 674 89
all 675
imp 676 89
* 671 5
+ 678 127
= 679 479
* 671 1
+ 681 17
= 682 479
imp 683 219
imp 680 684
imp 677 685
all 686
all 687
all 688
all 689
all 690
all 691
= 184 413
imp 693 89
all 694
imp 695 89
+ 418 17
= 697 142
imp 698 89
all 699
imp 700 89
imp 701 89
imp 696 702
imp 703 89
= 419 142
imp 705 89
all 706
imp 707 89
imp 708 89
imp 417 709
imp 710 89
imp 711 119
imp 704 712
all 713
all 714
all 715
all 716
imp 280 440
all 718
all 719
all 720
all 721
= 7 539
imp 723 89
all 724
imp 725 89
+ 572 5
= 479 727
imp 728 89
all 729
imp 730 89
imp 731 89
imp 726 732
imp 733 89
imp 734 119
imp 580 735
all 736
all 737
all 738
all 739
all 740
= 143 5
imp 742 89
all 743
imp 744 89
* 183 142
s 746
= 7 747
imp 748 89
all 749
imp 750 89
* 1 747
+ 752 5
= 127 753
imp 754 89
all 755
imp 756 89
imp 757 89
imp 751 758
imp 759 89
imp 638 760
imp 622 761
all 762
all 763
imp 764 89
all 765
imp 766 89
imp 745 767
imp 401 768
imp 359 769
all 770
all 771
all 772
all 773
+ 413 1
s 678
= 775 776
imp 777 89
all 778
imp 779 89
* 1 776
+ 781 127
= 17 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 780 787
imp 788 89
= 184 281
imp 790 89
all 791
imp 792 89
* 183 629
s 794
= 7 795
imp 796 89
all 797
imp 798 89
v n8
* 1 795
+ 801 5
= 800 802
imp 803 89
all 804
imp 805 89
imp 806 89
imp 799 807
imp 808 89
imp 809 280
imp 793 810
all 811
all 812
imp 813 89
imp 789 814
imp 815 89
imp 816 89
all 817
imp 818 89
imp 819 89
all 820
imp 821 89
all 822
all 823
all 824
all 825
* 183 800
s 827
= 7 828
imp 829 89
all 830
imp 831 89
v n9
* 1 828
+ 834 5
= 833 835
imp 836 89
all 837
imp 838 89
imp 839 89
imp 832 840
imp 841 89
imp 842 638
imp 622 843
all 844
all 845
= 184 127
imp 847 89
all 848
imp 849 89
= 479 753
imp 851 89
all 852
imp 853 89
imp 854 89
imp 751 855
imp 856 89
imp 857 638
imp 850 858
imp 846 859
all 860
all 861
all 862
all 863
all 864
all 865
all 866
= 59 800
imp 868 89
all 869
imp 870 89
imp 871 291
all 872
imp 873 311
imp 873 89
imp 875 325
imp 876 89
imp 874 877
imp 878 89
imp 280 879
imp 793 880
all 881
all 882
imp 789 89
imp 883 884
imp 885 89
imp 886 89
imp 261 887
imp 888 89
imp 889 89
all 890
imp 891 89
imp 892 89
all 893
imp 894 89
imp 608 291
all 896
imp 897 89
s 281
= 184 899
imp 900 89
all 901
imp 902 89
imp 903 880
all 904
all 905
s 671
* 907 5
s 908
= 775 909
imp 910 89
all 911
imp 912 89
* 1 909
+ 914 127
= 17 915
imp 916 89
all 917
imp 918 89
imp 919 89
imp 913 920
imp 921 89
imp 922 89
imp 906 923
imp 924 89
imp 925 89
imp 261 926
imp 927 89
imp 928 89
all 929
imp 930 89
imp 931 89
all 932
imp 933 89
imp 898 934
imp 895 935
all 936
all 937
all 938
s 413
+ 940 1
= 941 909
imp 942 89
all 943
imp 944 89
+ 914 413
= 17 946
imp 947 89
all 948
imp 949 89
imp 950 89
imp 945 951
imp 952 89
imp 953 89
imp 906 954
imp 955 89
imp 956 89
imp 261 957
imp 958 89
imp 959 89
all 960
imp 961 89
imp 962 89
all 963
imp 964 89
imp 897 965
imp 895 966
all 967
all 968
all 969
imp 895 89
all 971
imp 972 89
all 973
all 974
= 59 629
imp 976 89
all 977
imp 978 89
imp 979 291
all 980
imp 981 311
imp 981 89
imp 983 325
imp 984 89
imp 982 985
imp 986 89
imp 280 987
imp 265 988
all 989
all 990
= 775 248
imp 992 89
all 993
imp 994 89
+ 253 127
= 17 996
imp 997 89
all 998
imp 999 89
imp 1000 89
imp 995 1001
imp 1002 89
imp 1003 89
imp 991 1004
imp 1005 89
imp 1006 89
imp 261 1007
imp 1008 89
imp 1009 89
all 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
imp 1015 206
all 1016
all 1017
= 184 629
imp 1019 89
all 1020
imp 1021 89
= 59 833
imp 1023 89
all 1024
imp 1025 89
imp 1026 291
all 1027
imp 1028 311
imp 1028 89
imp 1030 325
imp 1031 89
imp 1029 1032
imp 1033 89
imp 280 1034
imp 1022 1035
all 1036
all 1037
* 673 5
s 1039
= 775 1040
imp 1041 89
all 1042
imp 1043 89
* 1 1040
+ 1045 127
= 17 1046
imp 1047 89
all 1048
imp 1049 89
imp 1050 89
imp 1044 1051
imp 1052 89
imp 1053 89
imp 1038 1054
imp 1055 89
imp 1056 89
imp 261 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
imp 608 290
imp 483 1066
all 1067
imp 1068 209
imp 1068 89
imp 1070 119
imp 1071 89
imp 1069 1072
imp 1073 89
imp 1074 89
imp 1065 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
imp 934 1080
all 1081
all 1082
all 1083
= 672 1040
imp 1085 89
all 1086
imp 1087 89
+ 1045 142
= 17 1089
imp 1090 89
all 1091
imp 1092 89
imp 1093 89
imp 1088 1094
imp 1095 89
imp 1096 89
imp 1038 1097
imp 1098 89
imp 1099 89
imp 261 1100
imp 1101 89
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
imp 1065 119
imp 1108 1109
all 1110
all 1111
all 1112
all 1113
s 629
= 184 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 1035
all 1120
all 1121
s 673
* 1123 5
s 1124
= 775 1125
imp 1126 89
all 1127
imp 1128 89
* 1 1125
+ 1130 127
= 17 1131
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
imp 1129 1136
imp 1137 89
imp 1138 89
imp 1122 1139
imp 1140 89
imp 1141 89
imp 261 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
= 1 6
imp 1068 1151
= 1 5
imp 1070 1153
imp 1154 89
imp 1152 1155
imp 1156 89
imp 1150 1157
imp 1108 1158
all 1159
all 1160
all 1161
all 1162
= 70 5
imp 1164 89
all 1165
imp 1166 89
= 368 5
imp 1168 89
all 1169
imp 1170 89
imp 1167 1171
imp 372 1172
all 1173
all 1174
all 1175
imp 398 290
imp 289 1177
all 1178
imp 608 1177
all 1180
imp 1179 1181
imp 372 1182
all 1183
all 1184
all 1185
imp 398 291
all 1187
imp 1179 1188
all 1189
all 1190
imp 231 89
all 1192
imp 1193 89
imp 1194 206
all 1195
imp 398 398
imp 102 1197
all 1198
imp 1199 89
imp 92 1200
imp 1201 89
imp 1202 89
imp 102 1203
imp 1204 89
all 1205
+ 69 1
= 1207 127
imp 1208 89
imp 534 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
imp 359 1217
all 1218
all 1219
= 17 0
= 1 127
imp 1221 1222
+ 368 5
= 1224 142
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
imp 534 1229
imp 1230 89
imp 604 1231
imp 1232 89
imp 1223 1233
imp 1234 89
imp 1211 1235
all 1236
all 1237
all 1238
all 1239
= 5 0
= 1 17
imp 1241 1242
+ 70 5
= 1244 127
imp 1245 89
all 1246
imp 1247 89
imp 1248 89
imp 494 1249
imp 1250 89
imp 355 1251
imp 1252 89
imp 1243 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
all 1258
all 1259
imp 289 398
imp 608 1261
all 1262
imp 1263 89
imp 398 1264
imp 1265 89
imp 1266 89
imp 289 1267
imp 1268 89
imp 608 398
imp 289 1270
all 1271
imp 1272 89
imp 289 1273
imp 1274 89
imp 1275 89
imp 398 1276
imp 1277 89
imp 1269 1278
all 1279
all 1280
all 1281
= 368 18
imp 1283 89
all 1284
imp 1285 89
imp 1286 1171
imp 372 1287
all 1288
all 1289
all 1290
imp 1286 372
imp 1171 1292
all 1293
all 1294
all 1295
+ 17 163
+ 0 368
= 1297 1298
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1305 1167
all 1306
all 1307
* 479 5
+ 142 1309
* 479 1
+ 127 1311
= 1310 1312
imp 1313 89
all 1314
imp 1315 89
imp 1316 89
all 1317
imp 1318 89
+ 127 1309
+ 17 1311
= 1320 1321
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
all 1326
imp 1327 89
= 1310 1321
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
all 1333
imp 1334 89
imp 1328 1335
imp 1319 1336
all 1337
all 1338
all 1339
all 1340
* 142 5
+ 127 1342
* 142 1
+ 17 1344
= 1343 1345
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
all 1350
imp 1351 89
+ 17 1342
+ 127 1344
= 1353 1354
imp 1355 89
all 1356
imp 1357 89
imp 1358 89
all 1359
imp 1360 89
imp 1352 1361
all 1362
all 1363
all 1364
= 1344 127
imp 1366 89
all 1367
imp 1368 89
imp 1352 1328
imp 1369 1370
all 1371
all 1372
all 1373
all 1374
imp 1167 1305
all 1376
all 1377
imp 483 398
imp 608 1379
all 1380
imp 1381 89
imp 608 1382
imp 1383 89
imp 1384 89
imp 289 1385
imp 1386 89
imp 289 1379
all 1388
imp 1389 89
imp 608 1390
imp 1391 89
imp 1392 89
imp 398 1393
imp 1394 89
imp 1387 1395
imp 1319 1396
all 1397
all 1398
all 1399
all 1400
imp 1221 1241
= 7 142
imp 1403 89
all 1404
imp 1405 89
+ 463 1
= 1407 142
imp 1408 89
imp 1406 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 604 1414
imp 1415 89
imp 1402 1416
imp 1417 89
imp 1211 1418
all 1419
all 1420
all 1421
all 1422
imp 1241 206
imp 355 1214
imp 1425 89
imp 1424 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
all 1431
all 1432
= 775 479
imp 1434 89
all 1435
imp 1436 89
* 142 127
+ 1438 17
= 1439 479
imp 1440 89
imp 1437 1441
imp 1442 89
= 7 479
imp 1444 89
all 1445
imp 1446 89
+ 1342 1
= 1448 479
imp 1449 89
imp 1447 1450
imp 1451 89
= 127 5
= 17 1
imp 1454 89
imp 1453 1455
imp 1456 89
imp 1452 1457
imp 1443 1458
all 1459
all 1460
all 1461
all 1462
all 1463
all 1464
imp 1235 1211
imp 1418 1466
imp 604 1467
all 1468
all 1469
all 1470
all 1471
imp 1235 1208
imp 1418 1473
all 1474
all 1475
all 1476
all 1477
+ 142 368
= 1297 1479
imp 1480 89
all 1481
imp 1482 89
imp 1483 89
all 1484
imp 1485 89
imp 1255 1486
all 1487
all 1488
all 1489
= 127 0
= 5 17
imp 1491 1492
= 184 142
imp 1494 89
all 1495
imp 1496 89
+ 1344 17
= 1498 127
imp 1499 89
all 1500
imp 1501 89
imp 1502 89
imp 1497 1503
imp 1504 89
imp 474 1505
imp 1506 89
imp 1493 1507
imp 1508 89
imp 483 1270
all 1510
imp 1511 89
imp 289 1512
imp 1513 89
imp 1514 89
imp 608 1515
imp 1516 89
imp 1395 1517
imp 1509 1518
all 1519
all 1520
all 1521
all 1522
imp 1269 89
all 1524
imp 1525 89
imp 490 1526
all 1527
all 1528
all 1529
all 1526
all 1531
* 463 1
= 1533 163
imp 1534 89
all 1535
imp 1536 89
imp 1167 1537
all 1538
all 1539
all 1540
imp 1221 89
imp 1537 1167
imp 1542 1543
all 1544
all 1545
all 1546
= 368 479
imp 1548 89
all 1549
imp 1550 89
= 368 142
imp 1552 89
all 1553
imp 1554 89
imp 483 608
imp 285 1556
all 1557
imp 1558 89
imp 1555 1559
imp 1560 89
imp 1561 89
imp 1551 1562
imp 1563 89
* 17 479
= 59 1565
imp 1566 89
all 1567
imp 1568 89
* 17 142
= 59 1570
imp 1571 89
all 1572
imp 1573 89
* 17 127
= 59 1575
imp 1576 89
all 1577
imp 1578 89
imp 1574 1579
imp 1569 1580
imp 1564 1581
all 1582
all 1583
all 1584
all 1585
all 1586
imp 119 1167
all 1588
all 1589
= 55 17
imp 1591 89
all 1592
imp 1593 89
= 59 51
imp 1595 89
all 1596
imp 1597 89
imp 398 1598
imp 289 1599
all 1600
imp 1601 89
imp 97 1602
imp 1603 89
imp 1604 89
imp 1594 1605
imp 1606 89
imp 1179 1607
all 1608
all 1609
= 59 463
imp 1611 89
all 1612
imp 1613 89
imp 1614 289
imp 289 1614
imp 1616 89
imp 1615 1617
imp 1618 89
imp 1188 1619
all 1620
all 1621
all 1622
imp 398 1066
all 1624
imp 1614 398
imp 398 1614
imp 1627 89
imp 1626 1628
imp 1629 89
imp 1625 1630
all 1631
all 1632
all 1633
= 59 1438
imp 1635 89
all 1636
imp 1637 89
imp 1638 1177
all 1639
imp 1179 89
imp 1181 1641
imp 1642 89
imp 1640 1643
imp 1643 1640
imp 1645 89
imp 1644 1646
imp 1647 89
all 1648
all 1649
all 1650
s 51
+ 1652 1
= 1653 127
imp 1654 89
all 1655
imp 1656 89
imp 290 89
imp 1658 1222
imp 608 1659
all 1660
imp 1661 89
imp 1657 1662
imp 1663 89
imp 372 89
* 833 629
= 184 1666
imp 1667 89
all 1668
imp 1669 89
v n10
* 1671 833
= 59 1672
imp 1673 89
all 1674
imp 1675 89
imp 1676 291
all 1677
imp 1678 311
imp 1678 89
imp 1680 325
imp 1681 89
imp 1679 1682
imp 1683 89
imp 280 1684
imp 1670 1685
all 1686
all 1687
* 629 479
s 1689
* 1690 5
s 1691
= 672 1692
imp 1693 89
all 1694
imp 1695 89
* 1 1692
+ 1697 142
= 17 1698
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
imp 1696 1703
imp 1704 89
imp 1705 89
imp 1688 1706
imp 1707 89
imp 1708 89
imp 261 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 1670 1035
all 1718
all 1719
+ 142 127
s 1721
+ 1722 1
= 1723 1692
imp 1724 89
all 1725
imp 1726 89
+ 1697 1721
= 17 1728
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
imp 1727 1733
imp 1734 89
imp 1735 89
imp 1720 1736
imp 1737 89
imp 1738 89
imp 261 1739
imp 1740 89
imp 1741 89
all 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
imp 1065 1747
imp 1717 1748
all 1749
all 1750
s 1666
= 184 1752
imp 1753 89
all 1754
imp 1755 89
imp 1756 1685
all 1757
all 1758
s 1690
* 1760 5
s 1761
= 672 1762
imp 1763 89
all 1764
imp 1765 89
* 1 1762
+ 1767 142
= 17 1768
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
imp 1766 1773
imp 1774 89
imp 1775 89
imp 1759 1776
imp 1777 89
imp 1778 89
imp 261 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
imp 1756 1035
all 1788
all 1789
= 1723 1762
imp 1791 89
all 1792
imp 1793 89
+ 1767 1721
= 17 1795
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
imp 1794 1800
imp 1801 89
imp 1802 89
imp 1790 1803
imp 1804 89
imp 1805 89
imp 261 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
imp 1150 1814
imp 1787 1815
all 1816
all 1817
imp 1751 1818
imp 1665 1819
imp 1664 1820
all 1821
all 1822
all 1823
imp 483 291
all 1825
= 184 800
imp 1827 89
all 1828
imp 1829 89
v n11
* 1831 1671
= 59 1832
imp 1833 89
all 1834
imp 1835 89
imp 1836 291
all 1837
imp 1838 311
imp 1838 89
imp 1840 325
imp 1841 89
imp 1839 1842
imp 1843 89
imp 280 1844
imp 1830 1845
all 1846
all 1847
* 899 5
s 1849
= 672 1850
imp 1851 89
all 1852
imp 1853 89
* 1 1850
+ 1855 142
= 17 1856
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
imp 1854 1861
imp 1862 89
imp 1863 89
imp 1848 1864
imp 1865 89
imp 1866 89
imp 261 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
= 59 1671
imp 1876 89
all 1877
imp 1878 89
imp 1879 291
all 1880
imp 1881 311
imp 1881 89
imp 1883 325
imp 1884 89
imp 1882 1885
imp 1886 89
imp 280 1887
imp 1022 1888
all 1889
all 1890
imp 1891 1054
imp 1892 89
imp 1893 89
imp 261 1894
imp 1895 89
imp 1896 89
all 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 1830 1888
all 1903
all 1904
= 1723 1850
imp 1906 89
all 1907
imp 1908 89
+ 1855 1721
= 17 1910
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
imp 1909 1915
imp 1916 89
imp 1917 89
imp 1905 1918
imp 1919 89
imp 1920 89
imp 261 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
imp 1902 1929
imp 1875 1930
all 1931
all 1932
s 800
= 184 1934
imp 1935 89
all 1936
imp 1937 89
imp 1938 1845
all 1939
all 1940
s 899
* 1942 5
s 1943
= 672 1944
imp 1945 89
all 1946
imp 1947 89
* 1 1944
+ 1949 142
= 17 1950
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
imp 1948 1955
imp 1956 89
imp 1957 89
imp 1941 1958
imp 1959 89
imp 1960 89
imp 261 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1938 1888
all 1970
all 1971
= 1723 1944
imp 1973 89
all 1974
imp 1975 89
+ 1949 1721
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
imp 261 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1902 1996
imp 1969 1997
all 1998
all 1999
imp 1933 2000
imp 1826 2001
all 2002
all 2003
all 2004
all 2005
imp 207 123
imp 1167 2007
all 2008
all 2009
* 1671 800
+ 2011 1115
= 184 2012
imp 2013 89
all 2014
imp 2015 89
imp 2016 1845
all 2017
all 2018
* 800 281
+ 2020 673
s 2021
* 2022 5
s 2023
= 672 2024
imp 2025 89
all 2026
imp 2027 89
* 1 2024
+ 2029 142
= 17 2030
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
imp 2028 2035
imp 2036 89
imp 2037 89
imp 2019 2038
imp 2039 89
imp 2040 89
imp 261 2041
imp 2042 89
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
= 775 1944
imp 2050 89
all 2051
imp 2052 89
+ 1949 127
= 17 2054
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
imp 2053 2059
imp 2060 89
imp 2061 89
imp 1972 2062
imp 2063 89
imp 2064 89
imp 261 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
imp 2016 1888
all 2074
all 2075
= 1723 2024
imp 2077 89
all 2078
imp 2079 89
+ 2029 1721
= 17 2081
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
imp 2080 2086
imp 2087 89
imp 2088 89
imp 2076 2089
imp 2090 89
imp 2091 89
imp 261 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
imp 2073 2100
imp 2049 2101
all 2102
all 2103
imp 1406 2104
all 2105
imp 1751 2106
imp 1665 2107
imp 1664 2108
all 2109
all 2110
all 2111
= 1653 17
imp 2113 89
all 2114
imp 2115 89
imp 1658 1242
imp 289 2117
all 2118
imp 2119 89
imp 2116 2120
imp 2121 89
imp 1167 89
all 1751
imp 2123 2124
imp 2122 2125
all 2126
all 2127
imp 1171 1286
imp 372 2129
all 2130
all 2131
all 2132
+ 127 17
= 59 2134
imp 2135 89
all 2136
imp 2137 89
imp 2138 290
imp 289 2139
all 2140
imp 2141 1179
imp 1179 2141
imp 2143 89
imp 2142 2144
imp 2145 89
all 2146
all 2147
imp 793 988
all 2149
all 2150
imp 2151 884
imp 2152 89
imp 2153 89
imp 261 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 793 1035
all 2163
all 2164
imp 2165 884
imp 2166 89
imp 2167 89
imp 261 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
+ 800 281
= 184 2177
imp 2178 89
all 2179
imp 2180 89
imp 2181 1035
all 2182
all 2183
+ 479 127
s 2185
+ 2186 1
+ 281 142
s 2188
* 2189 5
s 2190
= 2187 2191
imp 2192 89
all 2193
imp 2194 89
* 1 2191
+ 2196 2185
= 17 2197
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
imp 2195 2202
imp 2203 89
imp 2204 89
imp 2184 2205
imp 2206 89
imp 2207 89
imp 261 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 2176 2216
all 2217
all 2218
imp 2162 2219
all 2220
all 2221
* 479 629
= 184 2223
imp 2224 89
all 2225
imp 2226 89
imp 2227 880
all 2228
all 2229
* 127 142
s 2231
+ 2232 1
* 127 479
s 2234
* 2235 5
s 2236
= 2233 2237
imp 2238 89
all 2239
imp 2240 89
* 1 2237
+ 2242 2231
= 17 2243
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
imp 2241 2248
imp 2249 89
imp 2250 89
imp 2230 2251
imp 2252 89
imp 2253 89
imp 261 2254
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
all 2262
imp 2162 2263
all 2264
all 2265
= 1653 142
imp 2267 89
all 2268
imp 2269 89
= 1 142
imp 1658 2271
imp 483 2272
all 2273
imp 2274 89
imp 2270 2275
imp 2276 89
imp 1369 89
imp 1022 880
all 2279
all 2280
imp 2281 1097
imp 2282 89
imp 2283 89
imp 261 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
* 800 629
= 184 2293
imp 2294 89
all 2295
imp 2296 89
* 833 800
= 59 2298
imp 2299 89
all 2300
imp 2301 89
imp 2302 291
all 2303
imp 2304 311
imp 2304 89
imp 2306 325
imp 2307 89
imp 2305 2308
imp 2309 89
imp 280 2310
imp 2297 2311
all 2312
all 2313
* 281 479
s 2315
* 2316 5
s 2317
= 775 2318
imp 2319 89
all 2320
imp 2321 89
* 1 2318
+ 2323 127
= 17 2324
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
imp 2322 2329
imp 2330 89
imp 2331 89
imp 2314 2332
imp 2333 89
imp 2334 89
imp 261 2335
imp 2336 89
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
= 13 163
imp 2343 2344
imp 2292 2345
imp 2278 2346
imp 2277 2347
all 2348
all 2349
all 2350
all 2351
= 208 127
= 2233 2318
imp 2354 89
all 2355
imp 2356 89
+ 2323 2231
= 17 2358
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
imp 2357 2363
imp 2364 89
imp 2365 89
imp 2314 2366
imp 2367 89
imp 2368 89
imp 261 2369
imp 2370 89
imp 2371 89
all 2372
imp 2373 89
imp 2374 89
all 2375
imp 2376 89
imp 2353 2377
imp 2292 2378
imp 2278 2379
imp 2277 2380
all 2381
all 2382
all 2383
all 2384
hyp
intro 2386
= 184 2298
imp 2388 89
all 2389
imp 2390 89
imp 2391 1685
all 2392
all 2393
* 629 281
s 2395
* 2396 5
s 2397
= 775 2398
imp 2399 89
all 2400
imp 2401 89
* 1 2398
+ 2403 127
= 17 2404
imp 2405 89
all 2406
imp 2407 89
imp 2408 89
imp 2402 2409
imp 2410 89
imp 2411 89
imp 2394 2412
imp 2413 89
imp 2414 89
imp 261 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
imp 2423 89
all 2424
imp 793 1845
all 2426
all 2427
imp 2428 884
imp 2429 89
imp 2430 89
imp 261 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
spec 974 463 2386
spec 2442 463 2443
* 142 479
s 2445
+ 2446 1
= 2447 2398
imp 2448 89
all 2449
imp 2450 89
+ 2403 2445
= 17 2452
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
imp 2451 2457
imp 2458 89
imp 2459 89
imp 2394 2460
imp 2461 89
imp 2462 89
imp 261 2463
imp 2464 89
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
= 184 1672
imp 2472 89
all 2473
imp 2474 89
imp 2475 1845
all 2476
all 2477
s 2293
* 2479 5
s 2480
= 775 2481
imp 2482 89
all 2483
imp 2484 89
* 1 2481
+ 2486 127
= 17 2487
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
imp 2485 2492
imp 2493 89
imp 2494 89
imp 2478 2495
imp 2496 89
imp 2497 89
imp 261 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
* 5 17
+ 2507 17
= 42 2508
+ 1575 1
= 8 2510
= 5 1575
imp 2511 2512
spec 40 1 2386
spec 39 2507 2514
spec 2513 17 2515
+ 5 127
= 2517 1
* 1 127
+ 1575 127
= 2519 2520
= 1 479
= 1 183
refl 6
law 2524
subst 2523 6 142 2386 2525
refl 142
law 2527
subst 2522 142 6 2526 2528
= 266 1
+ 51 5
* 2531 17
+ 51 17
* 2533 127
= 2534 1
+ 17 2507
+ 1 127
= 128 2537
spec 15 17 2386
spec 2538 2507 2539
* 51 17
+ 2541 2507
* 51 127
+ 2543 1575
+ 1 1575
= 2544 2545
spec 56 17 2386
refl 2542
law 2548
subst 2546 2541 17 2547 2549
* 2533 1
+ 55 70
= 2551 2552
* 2531 1
+ 55 59
= 2554 2555
all 2556
spec 80 51 2386
spec 2557 5 2558
spec 2553 17 2559
subst 2535 2542 2536 2550 2560
subst 2535 2536 2508 2540 2561
= 266 2519
= 183 1
+ 5 51
= 25 42
spec 15 5 2386
spec 2566 51 2567
+ 17 51
= 1 2569
= 2569 1
+ 5 0
s 2572
+ 17 0
s 2574
= 2575 208
add0 5
law 2577
refl 2573
law 2579
subst 2576 2572 5 2578 2580
addS 5 0
law 2582
subst 2571 2573 6 2581 2583
refl 2565
law 2585
subst 2570 2565 6 2584 2586
subst 2564 2565 2531 2568 2587
* 6 17
refl 2589
law 2590
subst 2563 6 2531 2588 2591
subst 2530 2532 2508 2562 2592
subst 2521 6 142 2529 2593
imp 1830 1035
all 2595
all 2596
+ 673 1
= 2598 1850
imp 2599 89
all 2600
imp 2601 89
+ 1855 479
= 17 2603
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
imp 2602 2608
imp 2609 89
imp 2610 89
imp 2597 2611
imp 2612 89
imp 2613 89
imp 261 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
= 1311 142
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
= 1653 479
imp 2628 89
all 2629
imp 2630 89
imp 1658 2522
imp 285 2632
all 2633
imp 2634 89
imp 2631 2635
imp 2636 89
= 1653 281
imp 2638 89
all 2639
imp 2640 89
= 1 281
imp 1658 2642
imp 979 2643
all 2644
imp 2645 89
imp 2641 2646
imp 2647 89
* 281 1
= 2649 479
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
= 184 833
imp 2655 89
all 2656
imp 2657 89
imp 2658 1888
all 2659
all 2660
+ 899 1
* 1115 5
s 2663
= 2662 2664
imp 2665 89
all 2666
imp 2667 89
* 1 2664
+ 2669 281
= 17 2670
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
imp 2668 2675
imp 2676 89
imp 2677 89
imp 2661 2678
imp 2679 89
imp 2680 89
imp 261 2681
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
* 479 127
= 2537 2690
imp 2506 2691
imp 2689 2692
imp 2654 2693
imp 2648 2694
= 1653 629
imp 2696 89
all 2697
imp 2698 89
= 1 629
imp 1658 2700
imp 871 2701
all 2702
imp 2703 89
imp 2699 2704
imp 2705 89
* 629 1
= 2707 281
imp 2708 89
all 2709
imp 2710 89
imp 2711 89
= 184 1671
imp 2713 89
all 2714
imp 2715 89
= 59 1831
imp 2717 89
all 2718
imp 2719 89
imp 2720 291
all 2721
imp 2722 311
imp 2722 89
imp 2724 325
imp 2725 89
imp 2723 2726
imp 2727 89
imp 280 2728
imp 2716 2729
all 2730
all 2731
* 1934 5
s 2733
= 672 2734
imp 2735 89
all 2736
imp 2737 89
* 1 2734
+ 2739 142
= 17 2740
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
imp 2738 2745
imp 2746 89
imp 2747 89
imp 2732 2748
imp 2749 89
imp 2750 89
imp 261 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
= 184 1832
imp 2760 89
all 2761
imp 2762 89
v n12
* 2764 1831
= 59 2765
imp 2766 89
all 2767
imp 2768 89
imp 2769 291
all 2770
imp 2771 311
imp 2771 89
imp 2773 325
imp 2774 89
imp 2772 2775
imp 2776 89
imp 280 2777
imp 2763 2778
all 2779
all 2780
s 2298
* 2782 5
s 2783
= 775 2784
imp 2785 89
all 2786
imp 2787 89
* 1 2784
+ 2789 127
= 17 2790
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
imp 2788 2795
imp 2796 89
imp 2797 89
imp 2781 2798
imp 2799 89
imp 2800 89
imp 261 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
* 281 5
= 13 2810
imp 2809 2811
imp 2759 2812
imp 2712 2813
imp 2706 2814
all 2815
= 1653 800
imp 2817 89
all 2818
imp 2819 89
= 1 800
imp 1658 2821
imp 1026 2822
all 2823
imp 2824 89
imp 2820 2825
imp 2826 89
* 800 1
= 2828 127
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
* 2764 629
= 184 2834
imp 2835 89
all 2836
imp 2837 89
v n13
* 2839 800
= 59 2840
imp 2841 89
all 2842
imp 2843 89
imp 2844 291
all 2845
imp 2846 311
imp 2846 89
imp 2848 325
imp 2849 89
imp 2847 2850
imp 2851 89
imp 280 2852
imp 2838 2853
all 2854
all 2855
* 1671 479
s 2857
* 2858 5
s 2859
= 775 2860
imp 2861 89
all 2862
imp 2863 89
* 1 2860
+ 2865 127
= 17 2866
imp 2867 89
all 2868
imp 2869 89
imp 2870 89
imp 2864 2871
imp 2872 89
imp 2873 89
imp 2856 2874
imp 2875 89
imp 2876 89
imp 261 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
* 629 5
= 13 2886
imp 2885 2887
imp 2292 2888
imp 2833 2889
imp 2827 2890
all 2891
all 2892
spec 2351 142 2386
spec 2893 127 2894
spec 2816 17 2895
spec 2695 1 2896
mp 2637 2897 2386
mp 2627 2898 2386
mp 2622 2899 2386
mp 2423 2900 2386
subst 2518 161 2508 2594 2901
mp 2509 2516 2902
subst 2506 1 2507 2903 2386
mp 2471 2386 2904
intro 2905
gen 2906
mp 2425 2444 2907
intro 2908
dne 2909
intro 2910
intro 2911
intro 2912
intro 2913
gen 2914
gen 2915
gen 2916
gen 2917
mp 2385 2387 2918
intro 2919
imp 2297 880
all 2921
all 2922
* 281 142
s 2924
+ 2925 1
= 2926 2318
imp 2927 89
all 2928
imp 2929 89
+ 2323 2924
= 17 2931
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
imp 2930 2936
imp 2937 89
imp 2938 89
imp 2923 2939
imp 2940 89
imp 2941 89
imp 261 2942
imp 2943 89
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
all 2948
imp 2949 89
+ 127 142
s 2951
+ 2952 1
= 2953 2318
imp 2954 89
all 2955
imp 2956 89
+ 2323 2951
= 17 2958
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
imp 2957 2963
imp 2964 89
imp 2965 89
imp 2923 2966
imp 2967 89
imp 2968 89
imp 261 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
all 2975
imp 2976 89
imp 2391 1035
all 2978
all 2979
+ 142 479
s 2981
+ 2982 1
= 2983 2398
imp 2984 89
all 2985
imp 2986 89
+ 2403 2981
= 17 2988
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
imp 2987 2993
imp 2994 89
imp 2995 89
imp 2980 2996
imp 2997 89
imp 2998 89
imp 261 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
imp 2980 2412
imp 3008 89
imp 3009 89
imp 261 3010
imp 3011 89
imp 3012 89
all 3013
imp 3014 89
imp 3015 89
all 3016
imp 3017 89
+ 5 17
= 3019 1
imp 3018 3020
imp 3007 3021
imp 2475 1888
all 3023
all 3024
= 672 2481
imp 3026 89
all 3027
imp 3028 89
+ 2486 142
= 17 3030
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
imp 3029 3035
imp 3036 89
imp 3037 89
imp 3025 3038
imp 3039 89
imp 3040 89
imp 261 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
imp 3025 2495
imp 3050 89
imp 3051 89
imp 261 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
all 3058
imp 3059 89
imp 3060 119
imp 3049 3061
all 3062
imp 1022 2729
all 3064
all 3065
imp 3066 1097
imp 3067 89
imp 3068 89
imp 261 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
imp 3066 1054
imp 3078 89
imp 3079 89
imp 261 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
imp 3088 119
imp 3077 3089
all 3090
all 3091
spec 1113 17 2386
spec 3092 463 3093
spec 3063 13 3094
spec 3022 163 3095
= 672 2398
imp 3097 89
all 3098
imp 3099 89
+ 2403 142
= 17 3101
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
imp 3100 3106
imp 3107 89
imp 3108 89
imp 2394 3109
imp 3110 89
imp 3111 89
imp 261 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
imp 3117 89
all 3118
imp 3119 89
= 775 1850
imp 3121 89
all 3122
imp 3123 89
+ 1855 127
= 17 3125
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
imp 3124 3130
imp 3131 89
imp 3132 89
imp 2597 3133
imp 3134 89
imp 3135 89
imp 261 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
all 3142
imp 3143 89
= 1723 2398
imp 3145 89
all 3146
imp 3147 89
+ 2403 1721
= 17 3149
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
imp 3148 3154
imp 3155 89
imp 3156 89
imp 2980 3157
imp 3158 89
imp 3159 89
imp 261 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
imp 3144 3168
imp 3120 3169
imp 2478 3038
imp 3171 89
imp 3172 89
imp 261 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
= 775 2664
imp 3182 89
all 3183
imp 3184 89
+ 2669 127
= 17 3186
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
imp 3185 3191
imp 3192 89
imp 3193 89
imp 2661 3194
imp 3195 89
imp 3196 89
imp 261 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
= 1723 2481
imp 3206 89
all 3207
imp 3208 89
+ 2486 1721
= 17 3210
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
imp 3209 3215
imp 3216 89
imp 3217 89
imp 3025 3218
imp 3219 89
imp 3220 89
imp 261 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
imp 3205 3229
imp 3181 3230
all 3231
* 1831 629
= 184 3233
imp 3234 89
all 3235
imp 3236 89
imp 3237 2778
all 3238
all 3239
* 833 479
s 3241
* 3242 5
s 3243
= 672 3244
imp 3245 89
all 3246
imp 3247 89
* 1 3244
+ 3249 142
= 17 3250
imp 3251 89
all 3252
imp 3253 89
imp 3254 89
imp 3248 3255
imp 3256 89
imp 3257 89
imp 3240 3258
imp 3259 89
imp 3260 89
imp 261 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
imp 3237 2729
all 3270
all 3271
= 1723 3244
imp 3273 89
all 3274
imp 3275 89
+ 3249 1721
= 17 3277
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
imp 3276 3282
imp 3283 89
imp 3284 89
imp 3272 3285
imp 3286 89
imp 3287 89
imp 261 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
imp 3088 3296
imp 3269 3297
all 3298
all 3299
= 1311 5
imp 3301 89
all 3302
imp 3303 89
imp 3304 89
* 2839 833
= 59 3306
imp 3307 89
all 3308
imp 3309 89
imp 3310 291
all 3311
imp 3312 311
imp 3312 89
imp 3314 325
imp 3315 89
imp 3313 3316
imp 3317 89
imp 280 3318
imp 2838 3319
all 3320
all 3321
= 672 2860
imp 3323 89
all 3324
imp 3325 89
+ 2865 142
= 17 3327
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
imp 3326 3332
imp 3333 89
imp 3334 89
imp 3322 3335
imp 3336 89
imp 3337 89
imp 261 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
all 3344
imp 3345 89
imp 2838 1035
all 3347
all 3348
= 1723 2860
imp 3350 89
all 3351
imp 3352 89
+ 2865 1721
= 17 3354
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
imp 3353 3359
imp 3360 89
imp 3361 89
imp 3349 3362
imp 3363 89
imp 3364 89
imp 261 3365
imp 3366 89
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
all 3371
imp 3372 89
imp 1065 3373
imp 3346 3374
all 3375
all 3376
all 3377
imp 3305 3378
imp 2637 3379
spec 2127 127 2386
spec 3380 17 3381
mp 2277 3382 2386
mp 2278 3383 2386
spec 3300 17 3384
spec 3232 1 3385
spec 3170 5 3386
mp 2343 3387 2386
mp 2292 3388 2386
mp 2977 3096 3389
* 479 800
= 184 3391
imp 3392 89
all 3393
imp 3394 89
imp 3395 1035
all 3396
all 3397
+ 2235 1
* 127 281
s 3400
* 3401 5
s 3402
= 3399 3403
imp 3404 89
all 3405
imp 3406 89
* 1 3403
+ 3408 2234
= 17 3409
imp 3410 89
all 3411
imp 3412 89
imp 3413 89
imp 3407 3414
imp 3415 89
imp 3416 89
imp 3398 3417
imp 3418 89
imp 3419 89
imp 261 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
* 479 833
= 184 3429
imp 3430 89
all 3431
imp 3432 89
imp 3433 1888
all 3434
all 3435
* 127 629
s 3437
* 3438 5
s 3439
= 2233 3440
imp 3441 89
all 3442
imp 3443 89
* 1 3440
+ 3445 2231
= 17 3446
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
imp 3444 3451
imp 3452 89
imp 3453 89
imp 3436 3454
imp 3455 89
imp 3456 89
imp 261 3457
imp 3458 89
imp 3459 89
all 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
all 3465
imp 3144 3466
spec 2265 17 2386
spec 3467 5 3468
mp 2292 3469 2386
spec 3428 127 3470
mp 2950 3390 3471
intro 3472
intro 3473
intro 3474
intro 3475
gen 3476
gen 3477
gen 3478
gen 3479
mp 2352 2920 3480
intro 3481
* 673 629
= 184 3483
imp 3484 89
all 3485
imp 3486 89
imp 3487 880
all 3488
all 3489
+ 539 1
* 499 5
s 3492
= 3491 3493
imp 3494 89
all 3495
imp 3496 89
* 1 3493
+ 3498 538
= 17 3499
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
imp 3497 3504
imp 3505 89
imp 3506 89
imp 3490 3507
imp 3508 89
imp 3509 89
imp 261 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
imp 2262 3518
all 3519
* 0 281
= 184 3521
imp 3522 89
all 3523
imp 3524 89
imp 3525 988
all 3526
all 3527
* 0 127
s 3529
+ 3530 1
* 0 142
s 3532
* 3533 5
s 3534
= 3531 3535
imp 3536 89
all 3537
imp 3538 89
* 1 3535
+ 3540 3529
= 17 3541
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
imp 3539 3546
imp 3547 89
imp 3548 89
imp 3528 3549
imp 3550 89
imp 3551 89
imp 261 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
all 3558
imp 3559 89
ind 2262
imp 622 880
all 3562
all 3563
+ 3533 1
* 413 5
s 3566
= 3565 3567
imp 3568 89
all 3569
imp 3570 89
* 1 3567
+ 3572 3532
= 17 3573
imp 3574 89
all 3575
imp 3576 89
imp 3577 89
imp 3571 3578
imp 3579 89
imp 3580 89
imp 3564 3581
imp 3582 89
imp 3583 89
imp 261 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
* 0 5
* 0 17
= 1 3594
spec 49 5 2386
refl 3593
law 3597
subst 3595 3593 0 3596 3598
imp 265 880
all 3600
all 3601
imp 3602 1004
imp 3603 89
imp 3604 89
imp 261 3605
imp 3606 89
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
= 1 3593
spec 49 1 2386
refl 48
law 3616
subst 3614 48 0 3615 3617
spec 345 5 2386
subst 3613 0 48 3618 3619
subst 3592 0 3593 3599 3620
mp 3560 3561 3621
imp 622 1035
all 3623
all 3624
* 671 479
s 3626
+ 3627 1
= 3628 3567
imp 3629 89
all 3630
imp 3631 89
+ 3572 3626
= 17 3633
imp 3634 89
all 3635
imp 3636 89
imp 3637 89
imp 3632 3638
imp 3639 89
imp 3640 89
imp 3625 3641
imp 3642 89
imp 3643 89
imp 261 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
* 1 17
+ 17 3653
* 208 17
* 5 127
+ 127 3656
= 3657 1
+ 3653 17
* 6 127
= 1 3660
= 3660 1
* 246 17
* 2531 127
= 3664 1
spec 2538 3653 2539
+ 2541 3653
+ 2543 3656
+ 1 3656
= 3668 3669
refl 3667
law 3671
subst 3670 2541 17 2547 3672
spec 2557 1 2558
spec 2556 17 3674
subst 3665 3667 3654 3673 3675
subst 3665 3654 3659 3666 3676
= 3660 2519
= 6 1
+ 1 51
spec 15 1 2386
spec 14 51 3681
= 1 2565
= 2565 1
+ 1 0
s 3685
= 2573 208
add0 1
law 3688
refl 3686
law 3690
subst 3687 3685 1 3689 3691
addS 1 0
law 3693
subst 3684 3686 208 3692 3694
refl 3680
law 3696
subst 3683 3680 208 3695 3697
subst 3679 3680 246 3682 3698
refl 3655
law 3700
subst 3678 208 246 3699 3701
subst 3662 3663 3659 3677 3702
subst 3661 3655 3659 3703 3701
subst 3658 3659 3655 3704 3666
* 281 800
+ 800 3706
= 184 3707
imp 3708 89
all 3709
imp 3710 89
imp 3711 1035
all 3712
all 3713
* 142 281
+ 281 3715
s 3716
* 3717 5
s 3718
= 775 3719
imp 3720 89
all 3721
imp 3722 89
* 1 3719
+ 3724 127
= 17 3725
imp 3726 89
all 3727
imp 3728 89
imp 3729 89
imp 3723 3730
imp 3731 89
imp 3732 89
imp 3714 3733
imp 3734 89
imp 3735 89
imp 261 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
+ 5 64
* 208 5
= 2536 1
+ 64 5
= 1 2589
= 2589 1
* 246 5
= 2532 1
spec 2566 64 2567
+ 247 64
+ 1 2507
= 2542 3755
spec 56 5 2386
refl 3754
law 3758
subst 3756 247 5 3757 3759
spec 2556 5 3674
subst 3752 3754 3745 3760 3761
subst 3752 3745 3748 3753 3762
= 2589 3653
refl 3746
law 3765
subst 3764 208 246 3699 3766
subst 3750 3751 3748 3763 3767
subst 3749 3746 3748 3768 3766
subst 3747 3748 3746 3769 3753
= 184 3706
imp 3771 89
all 3772
imp 3773 89
imp 3774 1035
all 3775
all 3776
s 3715
* 3778 5
s 3779
= 775 3780
imp 3781 89
all 3782
imp 3783 89
* 1 3780
+ 3785 127
= 17 3786
imp 3787 89
all 3788
imp 3789 89
imp 3790 89
imp 3784 3791
imp 3792 89
imp 3793 89
imp 3777 3794
imp 3795 89
imp 3796 89
imp 261 3797
imp 3798 89
imp 3799 89
all 3800
imp 3801 89
imp 3802 89
all 3803
imp 3804 89
= 2187 3719
imp 3806 89
all 3807
imp 3808 89
+ 3724 2185
= 17 3810
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
imp 3809 3815
imp 3816 89
imp 3817 89
imp 3714 3818
imp 3819 89
imp 3820 89
imp 261 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
all 3827
imp 3828 89
imp 3805 3829
imp 793 1888
all 3831
all 3832
imp 3833 884
imp 3834 89
imp 3835 89
imp 261 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
+ 833 281
= 184 3845
imp 3846 89
all 3847
imp 3848 89
imp 3849 1888
all 3850
all 3851
+ 281 127
s 3853
+ 3854 1
+ 629 142
s 3856
* 3857 5
s 3858
= 3855 3859
imp 3860 89
all 3861
imp 3862 89
* 1 3859
+ 3864 3853
= 17 3865
imp 3866 89
all 3867
imp 3868 89
imp 3869 89
imp 3863 3870
imp 3871 89
imp 3872 89
imp 3852 3873
imp 3874 89
imp 3875 89
imp 261 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
imp 3844 3884
all 3885
imp 793 2729
all 3887
all 3888
imp 3889 884
imp 3890 89
imp 3891 89
imp 261 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
+ 1671 281
= 184 3901
imp 3902 89
all 3903
imp 3904 89
imp 3905 2729
all 3906
all 3907
+ 800 142
s 3909
* 3910 5
s 3911
= 2187 3912
imp 3913 89
all 3914
imp 3915 89
* 1 3912
+ 3917 2185
= 17 3918
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
imp 3916 3923
imp 3924 89
imp 3925 89
imp 3908 3926
imp 3927 89
imp 3928 89
imp 261 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
imp 3900 3937
all 3938
all 3939
imp 3144 3940
spec 2221 17 2386
spec 3941 5 3942
mp 2292 3943 2386
spec 3886 3653 3944
spec 3830 64 3945
mp 2262 3946 2386
subst 3744 3745 3746 3770 3947
subst 3652 3654 3655 3705 3948
intro 3949
gen 3950
mp 3520 3622 3951
intro 3952
gen 3953
gen 3954
mp 2266 3482 3955
intro 3956
imp 903 1035
all 3958
all 3959
imp 3960 923
imp 3961 89
imp 3962 89
imp 261 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
+ 800 899
= 184 3972
imp 3973 89
all 3974
imp 3975 89
imp 3976 1035
all 3977
all 3978
+ 281 671
s 3980
* 3981 5
s 3982
= 2187 3983
imp 3984 89
all 3985
imp 3986 89
* 1 3983
+ 3988 2185
= 17 3989
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
imp 3987 3994
imp 3995 89
imp 3996 89
imp 3979 3997
imp 3998 89
imp 3999 89
imp 261 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
imp 4005 89
all 4006
imp 4007 89
imp 3971 4008
all 4009
imp 2218 4010
all 4011
+ 629 0
= 184 4013
imp 4014 89
all 4015
imp 4016 89
imp 4017 880
all 4018
all 4019
+ 479 0
s 4021
* 4022 5
s 4023
= 1723 4024
imp 4025 89
all 4026
imp 4027 89
* 1 4024
+ 4029 1721
= 17 4030
imp 4031 89
all 4032
imp 4033 89
imp 4034 89
imp 4028 4035
imp 4036 89
imp 4037 89
imp 4020 4038
imp 4039 89
imp 4040 89
imp 261 4041
imp 4042 89
imp 4043 89
all 4044
imp 4045 89
imp 4046 89
all 4047
imp 4048 89
imp 3613 4049
all 4050
ind 2218
+ 800 0
= 184 4053
imp 4054 89
all 4055
imp 4056 89
imp 4057 1035
all 4058
all 4059
+ 281 0
s 4061
* 4062 5
s 4063
= 2187 4064
imp 4065 89
all 4066
imp 4067 89
* 1 4064
+ 4069 2185
= 17 4070
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
imp 4068 4075
imp 4076 89
imp 4077 89
imp 4060 4078
imp 4079 89
imp 4080 89
imp 261 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
imp 3602 334
imp 4090 89
imp 4091 89
imp 261 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 265 1035
all 4101
all 4102
imp 4103 334
imp 4104 89
imp 4105 89
imp 261 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
imp 4103 1004
imp 4115 89
imp 4116 89
imp 261 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
= 0 1
imp 4125 4126
imp 4114 4127
imp 265 1888
all 4129
all 4130
= 672 248
imp 4132 89
all 4133
imp 4134 89
+ 253 142
= 17 4136
imp 4137 89
all 4138
imp 4139 89
imp 4140 89
imp 4135 4141
imp 4142 89
imp 4143 89
imp 4131 4144
imp 4145 89
imp 4146 89
imp 261 4147
imp 4148 89
imp 4149 89
all 4150
imp 4151 89
imp 4152 89
all 4153
imp 4154 89
imp 4131 1004
imp 4156 89
imp 4157 89
imp 261 4158
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
imp 4166 119
imp 4155 4167
all 4168
spec 3092 0 3093
spec 4169 0 4170
spec 4128 1 4171
spec 345 17 2386
mp 4100 4172 4173
mp 3613 4174 2386
+ 4022 1
= 4176 3567
imp 4177 89
all 4178
imp 4179 89
+ 3572 4021
= 17 4181
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
imp 4180 4186
imp 4187 89
imp 4188 89
imp 3625 4189
imp 4190 89
imp 4191 89
imp 261 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
+ 127 0
= 1 4201
add0 17
law 4203
refl 2574
law 4205
subst 4202 2574 17 4204 4206
= 1 2574
refl 2572
law 4209
subst 4208 2572 5 2578 4210
subst 3144 5 2572 4211 2386
subst 4200 17 2574 4207 4212
subst 4089 0 1 4175 4213
intro 4214
gen 4215
mp 4051 4052 4216
imp 1902 89
all 4218
imp 3900 89
all 4220
imp 4221 89
spec 974 127 2386
spec 4222 5 4223
+ 833 1115
= 184 4225
imp 4226 89
all 4227
imp 4228 89
imp 4229 1888
all 4230
all 4231
+ 2189 1
+ 629 673
s 4234
* 4235 5
s 4236
= 4233 4237
imp 4238 89
all 4239
imp 4240 89
* 1 4237
+ 4242 2188
= 17 4243
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
imp 4241 4248
imp 4249 89
imp 4250 89
imp 4232 4251
imp 4252 89
imp 4253 89
imp 261 4254
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
+ 833 629
= 184 4263
imp 4264 89
all 4265
imp 4266 89
imp 4267 1888
all 4268
all 4269
+ 629 479
s 4271
* 4272 5
s 4273
= 3855 4274
imp 4275 89
all 4276
imp 4277 89
* 1 4274
+ 4279 3853
= 17 4280
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
imp 4278 4285
imp 4286 89
imp 4287 89
imp 4270 4288
imp 4289 89
imp 4290 89
imp 261 4291
imp 4292 89
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
all 4297
imp 4298 89
imp 285 1066
all 4300
imp 4301 89
+ 1671 1934
= 184 4303
imp 4304 89
all 4305
imp 4306 89
imp 4307 2729
all 4308
all 4309
+ 629 127
s 4311
+ 4312 1
s 3972
* 4314 5
s 4315
= 4313 4316
imp 4317 89
all 4318
imp 4319 89
* 1 4316
+ 4321 4311
= 17 4322
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
imp 4320 4327
imp 4328 89
imp 4329 89
imp 4310 4330
imp 4331 89
imp 4332 89
imp 261 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
imp 4301 209
imp 4302 119
imp 4343 89
imp 4342 4344
imp 1119 1888
all 4346
all 4347
= 672 1125
imp 4349 89
all 4350
imp 4351 89
+ 1130 142
= 17 4353
imp 4354 89
all 4355
imp 4356 89
imp 4357 89
imp 4352 4358
imp 4359 89
imp 4360 89
imp 4348 4361
imp 4362 89
imp 4363 89
imp 261 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
imp 1830 2729
all 4373
all 4374
imp 4375 1864
imp 4376 89
imp 4377 89
imp 261 4378
imp 4379 89
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
all 4384
imp 4385 89
imp 1938 2729
all 4387
all 4388
imp 4389 2062
imp 4390 89
imp 4391 89
imp 261 4392
imp 4393 89
imp 4394 89
all 4395
imp 4396 89
imp 4397 89
all 4398
imp 4399 89
imp 483 290
imp 979 4401
all 4402
imp 4403 1151
imp 4403 89
imp 4405 1153
imp 4406 89
imp 4404 4407
imp 4408 89
imp 4400 4409
imp 4386 4410
= 59 2764
imp 4412 89
all 4413
imp 4414 89
imp 4415 291
all 4416
imp 4417 311
imp 4417 89
imp 4419 325
imp 4420 89
imp 4418 4421
imp 4422 89
imp 280 4423
imp 2658 4424
all 4425
all 4426
= 672 2664
imp 4428 89
all 4429
imp 4430 89
+ 2669 142
= 17 4432
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
imp 4431 4437
imp 4438 89
imp 4439 89
imp 4427 4440
imp 4441 89
imp 4442 89
imp 261 4443
imp 4444 89
imp 4445 89
all 4446
imp 4447 89
imp 4448 89
all 4449
imp 4450 89
s 833
= 184 4452
imp 4453 89
all 4454
imp 4455 89
imp 4456 4424
all 4457
all 4458
s 1115
* 4460 5
s 4461
= 775 4462
imp 4463 89
all 4464
imp 4465 89
* 1 4462
+ 4467 127
= 17 4468
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
imp 4466 4473
imp 4474 89
imp 4475 89
imp 4459 4476
imp 4477 89
imp 4478 89
imp 261 4479
imp 4480 89
imp 4481 89
all 4482
imp 4483 89
imp 4484 89
all 4485
imp 4486 89
imp 285 290
imp 871 4488
all 4489
imp 4490 1151
imp 4490 89
imp 4492 1153
imp 4493 89
imp 4491 4494
imp 4495 89
imp 4487 4496
imp 4451 4497
all 4498
= 59 2839
imp 4500 89
all 4501
imp 4502 89
imp 4503 291
all 4504
imp 4505 311
imp 4505 89
imp 4507 325
imp 4508 89
imp 4506 4509
imp 4510 89
imp 280 4511
imp 1022 4512
all 4513
all 4514
imp 4515 1097
imp 4516 89
imp 4517 89
imp 261 4518
imp 4519 89
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
all 4524
imp 4525 89
imp 1119 4512
all 4527
all 4528
imp 4529 1139
imp 4530 89
imp 4531 89
imp 261 4532
imp 4533 89
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
imp 1026 1066
all 4541
imp 4542 1151
imp 4542 89
imp 4544 1153
imp 4545 89
imp 4543 4546
imp 4547 89
imp 4540 4548
imp 4526 4549
all 4550
all 4551
spec 1162 142 2386
spec 4552 17 4553
spec 4499 1 4554
spec 4411 5 4555
mp 1902 4556 2386
mp 4372 4557 2386
mp 4343 2386 2386
intro 4559
intro 4560
mp 4345 4558 4561
intro 4562
dne 4563
mp 4302 4564 2386
refl 5
law 4566
subst 1242 5 1 4565 4567
imp 622 2729
all 4569
all 4570
+ 3857 1
= 4572 3567
imp 4573 89
all 4574
imp 4575 89
+ 3572 3856
= 17 4577
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
imp 4576 4582
imp 4583 89
imp 4584 89
imp 4571 4585
imp 4586 89
imp 4587 89
imp 261 4588
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
s 148
+ 142 183
= 2186 1
+ 17 142
+ 51 4600
+ 479 413
= 1 4602
= 4602 1
+ 142 2533
+ 51 127
+ 479 4606
= 4607 1
+ 51 148
+ 51 2185
= 4610 246
+ 479 1
+ 1 479
= 4612 4613
spec 15 142 2386
spec 4614 17 4615
refl 4609
law 4617
subst 4611 148 4600 4616 4618
+ 479 246
+ 51 4612
= 4620 4621
+ 281 8
+ 281 1
+ 5 4624
= 4623 4625
all 4626
spec 34 142 2386
spec 4627 51 4628
spec 4622 17 4629
subst 4608 4609 4601 4619 4630
= 4602 4612
= 413 1
spec 2538 51 2539
+ 127 51
= 1 4635
= 4635 1
s 4201
= 4638 208
refl 2575
law 4640
subst 4639 2574 17 4204 4641
addS 17 0
law 4643
subst 4637 2575 183 4642 4644
refl 2569
law 4646
subst 4636 2569 183 4645 4647
subst 4633 2569 2533 4634 4648
refl 4598
law 4650
subst 4632 183 2533 4649 4651
subst 4604 4605 4601 4631 4652
subst 4603 4598 4601 4653 4651
+ 4600 51
+ 127 479
+ 4656 51
= 4657 1
+ 51 142
+ 17 4659
+ 127 246
+ 51 128
= 4661 4662
+ 142 8
+ 5 143
= 4664 4665
all 4666
spec 34 17 2386
spec 4667 51 4668
spec 4663 142 4669
+ 142 51
+ 17 4671
+ 479 51
+ 127 4673
= 4674 128
spec 4614 51 4615
refl 4672
law 4677
subst 4675 4671 4659 4676 4678
+ 4656 1
+ 127 4612
= 4680 4681
+ 142 5
+ 4683 1
= 4684 4664
all 4685
spec 23 17 2386
spec 4686 142 4687
spec 4682 51 4688
subst 4658 4672 4660 4679 4689
subst 4658 4660 4601 4670 4690
s 4600
= 1 4657
+ 4600 0
s 4694
+ 4656 0
s 4696
= 4697 208
add0 4600
law 4699
refl 4695
law 4701
subst 4698 4694 4600 4700 4702
addS 4600 0
law 4704
subst 4658 4695 4692 4703 4705
refl 4655
law 4707
subst 4693 4655 4692 4706 4708
= 2186 208
refl 4597
law 4711
subst 4710 148 4600 4616 4712
subst 4599 4692 4655 4709 4713
subst 4599 4655 4601 4691 4714
subst 4599 4601 4598 4654 4715
+ 1671 800
s 4717
= 184 4718
imp 4719 89
all 4720
imp 4721 89
imp 4722 2729
all 4723
all 4724
s 2177
s 4726
* 4727 5
s 4728
= 775 4729
imp 4730 89
all 4731
imp 4732 89
* 1 4729
+ 4734 127
= 17 4735
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
imp 4733 4740
imp 4741 89
imp 4742 89
imp 4725 4743
imp 4744 89
imp 4745 89
imp 261 4746
imp 4747 89
imp 4748 89
all 4749
imp 4750 89
imp 4751 89
all 4752
imp 4753 89
refl 128
law 4755
= 59 2188
imp 4757 89
all 4758
imp 4759 89
imp 4760 290
imp 285 4761
all 4762
imp 4763 89
= 184 4717
imp 4765 89
all 4766
imp 4767 89
imp 4768 2729
all 4769
all 4770
* 4726 5
s 4772
= 775 4773
imp 4774 89
all 4775
imp 4776 89
* 1 4773
+ 4778 127
= 17 4779
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
imp 4777 4784
imp 4785 89
imp 4786 89
imp 4771 4787
imp 4788 89
imp 4789 89
imp 261 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
= 59 4271
imp 4799 89
all 4800
imp 4801 89
imp 4802 290
imp 979 4803
all 4804
imp 4805 89
imp 4806 4754
imp 4798 4807
imp 793 4424
all 4809
all 4810
imp 4811 884
imp 4812 89
imp 4813 89
imp 261 4814
imp 4815 89
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
all 4820
imp 4821 89
imp 903 4424
all 4823
all 4824
imp 4825 923
imp 4826 89
imp 4827 89
imp 261 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
imp 875 4836
imp 4822 4837
all 4838
spec 938 142 2386
spec 4839 148 4840
spec 4808 128 4841
mp 4299 4842 2386
imp 4763 4301
imp 4301 4763
imp 4845 89
imp 4844 4846
+ 629 17
= 59 4848
imp 4849 89
all 4850
imp 4851 89
imp 4852 290
imp 979 4853
all 4854
imp 979 1177
all 4856
imp 4855 4857
imp 4857 4855
imp 4859 89
imp 4858 4860
imp 4861 89
spec 2147 142 2386
spec 4862 17 4863
mp 4844 2386 2386
intro 4865
intro 4866
mp 4847 4864 4867
intro 4868
dne 4869
mp 4763 4870 2386
mp 4301 2386 4871
intro 4872
mp 4764 4843 4873
subst 4754 128 128 4756 4874
subst 4596 4597 4598 4716 4875
subst 4341 1 5 4568 4876
mp 4262 2386 4877
intro 4878
mp 4342 2386 2386
intro 4880
intro 4881
mp 4345 4558 4882
intro 4883
dne 4884
mp 4301 4885 2386
subst 1242 5 208 4886 4567
+ 629 671
s 4888
+ 4889 1
= 4890 3567
imp 4891 89
all 4892
imp 4893 89
+ 3572 4888
= 17 4895
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
imp 4894 4900
imp 4901 89
imp 4902 89
imp 4571 4903
imp 4904 89
imp 4905 89
imp 261 4906
imp 4907 89
imp 4908 89
all 4909
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
s 128
+ 127 208
s 4683
= 4917 1
+ 51 2537
+ 142 6
= 1 4920
= 4920 1
+ 142 2531
= 4923 1
+ 51 4683
= 4925 246
+ 1 142
= 143 4927
spec 15 127 2386
spec 4928 1 4929
refl 4662
law 4931
subst 4926 128 2537 4930 4932
+ 142 246
+ 51 143
= 4934 4935
+ 479 8
+ 5 4612
= 4937 4938
all 4939
spec 34 127 2386
spec 4940 51 4941
spec 4936 1 4942
subst 4924 4662 4919 4933 4943
= 4920 143
refl 4916
law 4946
subst 4945 208 246 3699 4947
subst 4922 4661 4919 4944 4948
subst 4921 4916 4919 4949 4947
+ 2537 51
+ 5 142
+ 4952 51
= 4953 1
+ 1 4606
+ 5 246
+ 51 8
= 4956 4957
spec 34 1 2386
spec 33 51 4959
spec 4958 127 4960
+ 1 4635
+ 5 4671
= 4963 8
spec 4928 51 4929
refl 4962
law 4966
subst 4964 4635 4606 4965 4967
+ 4952 1
= 4969 4665
spec 23 1 2386
spec 22 127 4971
spec 4970 51 4972
subst 4954 4962 4955 4968 4973
subst 4954 4955 4919 4961 4974
s 2537
= 1 4953
+ 2537 0
s 4978
+ 4952 0
s 4980
= 4981 208
add0 2537
law 4983
refl 4979
law 4985
subst 4982 4978 2537 4984 4986
addS 2537 0
law 4988
subst 4954 4979 4976 4987 4989
refl 4951
law 4991
subst 4977 4951 4976 4990 4992
= 4917 208
refl 4915
law 4995
subst 4994 128 2537 4930 4996
subst 4918 4976 4951 4993 4997
subst 4918 4951 4919 4975 4998
subst 4918 4919 4916 4950 4999
= 941 4729
imp 5001 89
all 5002
imp 5003 89
+ 4734 413
= 17 5005
imp 5006 89
all 5007
imp 5008 89
imp 5009 89
imp 5004 5010
imp 5011 89
imp 5012 89
imp 4725 5013
imp 5014 89
imp 5015 89
imp 261 5016
imp 5017 89
imp 5018 89
all 5019
imp 5020 89
imp 5021 89
all 5022
imp 5023 89
imp 4805 5024
imp 4798 5025
imp 4825 954
imp 5027 89
imp 5028 89
imp 261 5029
imp 5030 89
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
imp 873 5037
imp 4822 5038
all 5039
spec 969 142 2386
spec 5040 148 5041
spec 5026 128 5042
mp 4299 5043 2386
mp 4845 2386 2386
intro 5045
intro 5046
mp 4847 4864 5047
intro 5048
dne 5049
mp 4301 5050 2386
mp 4763 5044 5051
subst 4754 4915 4916 5000 5052
subst 4914 4597 4598 4716 5053
subst 4341 208 5 4887 5054
mp 4262 2386 5055
intro 5056
mp 4302 4879 5057
intro 5058
dne 5059
intro 5060
imp 4375 3133
imp 5062 89
imp 5063 89
imp 261 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
= 4313 4773
imp 5073 89
all 5074
imp 5075 89
+ 4778 4311
= 17 5077
imp 5078 89
all 5079
imp 5080 89
imp 5081 89
imp 5076 5082
imp 5083 89
imp 5084 89
imp 4771 5085
imp 5086 89
imp 5087 89
imp 261 5088
imp 5089 89
imp 5090 89
all 5091
imp 5092 89
imp 5093 89
all 5094
imp 5095 89
imp 5072 5096
spec 5097 1 2386
mp 1902 5098 2386
mp 4299 5061 5099
mp 4262 2386 5100
intro 5101
gen 5102
mp 4219 4224 5103
intro 5104
dne 5105
intro 5106
gen 5107
intro 5108
gen 5109
mp 4012 4217 5110
intro 5111
gen 5112
gen 5113
mp 2222 3957 5114
intro 5115
= 59 1721
imp 5117 89
all 5118
imp 5119 89
imp 5120 290
imp 608 5121
spec 5122 1 2386
mp 289 5123 2386
= 70 142
imp 5125 89
all 5126
imp 5127 89
= 70 4683
imp 5129 89
all 5130
imp 5131 89
imp 1167 5132
imp 5128 5133
spec 2132 1 2386
spec 2131 17 5135
spec 5134 5 5136
mp 289 5137 2386
mp 398 5138 2386
mp 2138 5124 5139
intro 5140
intro 5141
gen 5142
intro 5143
mp 2142 2386 5144
spec 896 1 2386
mp 289 5146 2386
imp 5132 1167
imp 5128 5148
spec 1290 1 2386
spec 1289 17 5150
spec 5149 5 5151
mp 289 5152 2386
mp 2138 5153 2386
mp 398 5147 5154
intro 5155
intro 5156
gen 5157
intro 5158
mp 2143 5145 5159
intro 5160
gen 5161
gen 5162
mp 2148 5116 5163
intro 5164
= 1344 2134
imp 5166 89
all 5167
imp 5168 89
= 1344 17
imp 5170 89
all 5171
= 1311 1721
imp 5173 89
all 5174
imp 5175 89
* 142 8
= 5177 2134
spec 5174 8 2386
* 479 18
= 5180 1
+ 1342 1344
* 479 17
+ 5183 1309
= 5184 1
= 1310 143
refl 1354
law 5187
subst 5186 1344 17 2386 5188
+ 1 1309
= 5184 5190
refl 5182
law 5192
subst 5191 1342 127 2386 5193
subst 5185 1354 2134 5189 5194
* 479 25
+ 5183 1311
= 5196 5197
* 281 8
+ 2810 2649
= 5199 5200
all 5201
spec 74 142 2386
spec 5202 5 5203
spec 5198 1 5204
subst 5181 5182 2134 5195 5205
mp 5178 5179 5206
intro 5207
mp 5176 2386 5208
intro 5209
gen 5210
mp 5172 2386 5211
intro 5212
dne 5213
mp 5169 2386 5214
intro 5215
gen 5216
mp 371 2386 5217
intro 5218
dne 5219
intro 5220
intro 5221
gen 5222
gen 5223
gen 5224
mp 2133 5165 5225
intro 5226
* 833 1115
= 184 5228
imp 5229 89
all 5230
imp 5231 89
imp 5232 1685
all 5233
all 5234
* 629 673
s 5236
* 5237 5
s 5238
= 672 5239
imp 5240 89
all 5241
imp 5242 89
* 1 5239
+ 5244 142
= 17 5245
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
imp 5243 5250
imp 5251 89
imp 5252 89
imp 5235 5253
imp 5254 89
imp 5255 89
imp 261 5256
imp 5257 89
imp 5258 89
all 5259
imp 5260 89
imp 5261 89
all 5262
imp 5263 89
imp 5232 1035
all 5265
all 5266
= 1723 5239
imp 5268 89
all 5269
imp 5270 89
+ 5244 1721
= 17 5272
imp 5273 89
all 5274
imp 5275 89
imp 5276 89
imp 5271 5277
imp 5278 89
imp 5279 89
imp 5267 5280
imp 5281 89
imp 5282 89
imp 261 5283
imp 5284 89
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
imp 1150 5291
imp 5264 5292
all 5293
all 5294
imp 1751 5295
all 5296
* 800 0
= 184 5298
imp 5299 89
all 5300
imp 5301 89
imp 5302 2311
all 5303
all 5304
* 281 0
s 5306
* 5307 5
s 5308
= 672 5309
imp 5310 89
all 5311
imp 5312 89
* 1 5309
+ 5314 142
= 17 5315
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
imp 5313 5320
imp 5321 89
imp 5322 89
imp 5305 5323
imp 5324 89
imp 5325 89
imp 261 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
all 5332
imp 5333 89
imp 5302 880
all 5335
all 5336
= 1723 5309
imp 5338 89
all 5339
imp 5340 89
+ 5314 1721
= 17 5342
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
imp 5341 5347
imp 5348 89
imp 5349 89
imp 5337 5350
imp 5351 89
imp 5352 89
imp 261 5353
imp 5354 89
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
imp 3613 5361
imp 5334 5362
all 5363
all 5364
ind 1751
imp 1022 1685
all 5367
all 5368
imp 5369 1097
imp 5370 89
imp 5371 89
imp 261 5372
imp 5373 89
imp 5374 89
all 5375
imp 5376 89
imp 5377 89
all 5378
imp 5379 89
= 1723 1040
imp 5381 89
all 5382
imp 5383 89
+ 1045 1721
= 17 5385
imp 5386 89
all 5387
imp 5388 89
imp 5389 89
imp 5384 5390
imp 5391 89
imp 5392 89
imp 1038 5393
imp 5394 89
imp 5395 89
imp 261 5396
imp 5397 89
imp 5398 89
all 5399
imp 5400 89
imp 5401 89
all 5402
imp 5403 89
imp 4125 5404
imp 5380 5405
all 5406
all 5407
* 5 0
* 17 0
= 1 5410
mul0 5
law 5412
refl 5409
law 5414
subst 5411 5409 0 5413 5415
= 1 18
= 13 5
imp 265 2311
all 5419
all 5420
imp 5421 4144
imp 5422 89
imp 5423 89
imp 261 5424
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
imp 265 1685
all 5433
all 5434
imp 5435 1004
imp 5436 89
imp 5437 89
imp 261 5438
imp 5439 89
imp 5440 89
all 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
imp 5446 206
spec 1017 463 2386
spec 5447 5 5448
mp 5432 5449 2386
subst 1242 5 0 5450 4567
spec 3 1 2386
subst 5418 0 5 5451 5452
refl 8
law 5454
subst 5417 8 1 5453 5455
subst 4125 1 8 5456 2386
intro 5457
intro 5458
gen 5459
gen 5460
subst 5408 0 5409 5416 5461
mp 5365 5366 5462
= 127 208
imp 5464 89
all 5465
spec 213 17 2386
= 0 17
imp 4126 89
imp 359 5469
spec 204 0 2386
spec 5470 17 5471
= 246 1652
imp 5473 89
all 5474
imp 5475 89
= 1653 5
imp 5477 89
all 5478
imp 5479 89
imp 5480 359
imp 5476 5481
imp 123 359
imp 355 5483
all 5484
spec 140 51 2386
spec 5485 1652 5486
spec 5482 17 5487
spec 117 51 2386
mp 5476 5488 5489
mp 1657 2386 2386
intro 5491
intro 5492
mp 1663 2386 5493
intro 5494
dne 5495
mp 1657 5490 5496
mp 604 5472 5497
refl 17
law 5499
subst 1222 17 0 2386 5500
mp 5468 5498 5501
intro 5502
mp 1542 5467 5503
* 1671 1934
= 184 5505
imp 5506 89
all 5507
imp 5508 89
imp 5509 1845
all 5510
all 5511
* 800 899
s 5513
* 5514 5
s 5515
= 672 5516
imp 5517 89
all 5518
imp 5519 89
* 1 5516
+ 5521 142
= 17 5522
imp 5523 89
all 5524
imp 5525 89
imp 5526 89
imp 5520 5527
imp 5528 89
imp 5529 89
imp 5512 5530
imp 5531 89
imp 5532 89
imp 261 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
imp 5509 1888
all 5542
all 5543
= 1723 5516
imp 5545 89
all 5546
imp 5547 89
+ 5521 1721
= 17 5549
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
imp 5548 5554
imp 5555 89
imp 5556 89
imp 5544 5557
imp 5558 89
imp 5559 89
imp 261 5560
imp 5561 89
imp 5562 89
all 5563
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
imp 2073 5568
imp 5541 5569
all 5570
all 5571
imp 1022 2778
all 5573
all 5574
imp 5575 1097
imp 5576 89
imp 5577 89
imp 261 5578
imp 5579 89
imp 5580 89
all 5581
imp 5582 89
imp 5583 89
all 5584
imp 5585 89
imp 4456 2729
all 5587
all 5588
imp 5589 4476
imp 5590 89
imp 5591 89
imp 261 5592
imp 5593 89
imp 5594 89
all 5595
imp 5596 89
imp 5597 89
all 5598
imp 5599 89
imp 3066 5393
imp 5601 89
imp 5602 89
imp 261 5603
imp 5604 89
imp 5605 89
all 5606
imp 5607 89
imp 5608 89
all 5609
imp 5610 89
imp 5600 5611
imp 5586 5612
all 5613
all 5614
+ 163 208
* 127 6
+ 3653 6
* 1 183
= 5618 5619
refl 127
law 5621
subst 2271 127 208 2386 5622
+ 2589 6
= 5624 1
+ 1 3748
+ 51 5626
* 208 6
* 6 183
= 1 5629
= 5629 1
* 246 2531
* 2531 2533
= 5633 1
+ 1 64
+ 2531 5635
+ 5 2507
+ 2533 5637
= 5638 1
+ 5 5635
+ 51 5640
+ 17 5637
+ 51 5642
= 5643 246
= 5642 1
+ 1 3745
+ 5 2536
= 5647 8
refl 5646
law 5649
subst 5648 3745 3748 3753 5650
+ 127 8
+ 5 128
= 5652 5653
all 5654
spec 34 5 2386
spec 5655 1 5656
spec 32 64 5657
subst 5645 5646 5626 5651 5658
refl 5641
law 5660
subst 5644 5640 5626 5659 5661
+ 2533 1
+ 51 25
= 5663 5664
+ 2531 1
= 5666 4957
all 5667
spec 23 51 2386
spec 5668 5 5669
spec 5665 5635 5670
subst 5639 5641 5627 5662 5671
* 51 2531
* 1 2531
+ 5673 5674
* 51 2533
* 5 2533
+ 5676 5677
= 5678 1
+ 2531 5674
+ 2533 5677
= 5681 5663
= 5677 1
+ 52 64
* 5 51
+ 5685 2507
= 5686 3755
spec 53 1 2386
refl 5684
law 5689
subst 5687 52 1 5688 5690
* 5 246
+ 5685 59
= 5692 5693
spec 74 1 2386
spec 73 51 5695
spec 5694 5 5696
subst 5683 5684 5635 5691 5697
refl 5680
law 5699
subst 5682 5674 5635 5698 5700
+ 1 5677
= 5678 5702
= 5676 1
* 51 51
+ 5705 247
+ 5705 2541
= 5707 1
+ 51 247
+ 51 2541
= 5710 246
refl 5709
law 5712
subst 5711 247 5 3757 5713
+ 1 2541
= 5707 5715
spec 56 51 2386
refl 5706
law 5718
subst 5716 5705 51 5717 5719
subst 5708 5709 2531 5714 5720
* 51 246
+ 5705 55
= 5722 5723
* 51 8
+ 247 55
= 5725 5726
all 5727
spec 74 51 2386
spec 5728 51 5729
spec 5724 5 5730
subst 5704 5706 2531 5721 5731
refl 5675
law 5733
subst 5703 5673 2531 5732 5734
subst 5679 5680 5636 5701 5735
spec 2556 2531 3674
subst 5634 5675 5636 5736 5737
subst 5634 5636 5627 5672 5738
* 246 6
* 2531 183
= 5741 2554
refl 5740
law 5743
subst 5742 6 2531 2588 5744
= 5629 5619
refl 5628
law 5747
subst 5746 208 246 3699 5748
subst 5631 5740 5632 5745 5749
subst 5631 5632 5627 5739 5750
subst 5630 5628 5627 5751 5748
+ 3748 246
+ 2508 2531
= 5754 1
+ 51 13
+ 64 5756
+ 51 3019
+ 2507 5758
= 5759 1
+ 64 13
+ 51 5761
+ 2507 3019
+ 51 5763
= 5764 246
+ 2507 8
+ 2507 1
+ 5 5767
= 5766 5768
+ 1575 8
+ 5 2510
= 5770 5771
all 5772
spec 34 64 2386
spec 5773 1 5774
spec 5769 5 5775
refl 5762
law 5777
subst 5765 5761 5626 5776 5778
+ 2507 246
+ 51 5767
= 5780 5781
spec 5773 51 5774
spec 5782 13 5783
subst 5760 5762 5627 5779 5784
+ 64 4956
+ 17 2531
+ 2507 5787
= 5788 5767
= 5787 1
+ 51 18
= 5791 246
spec 2566 1 2567
refl 4957
law 5794
subst 5792 8 13 5793 5795
+ 17 246
= 5797 5664
spec 5655 51 5656
spec 5798 1 5799
subst 5790 4957 5756 5796 5800
refl 5786
law 5802
subst 5789 4956 5756 5801 5803
+ 2508 1
+ 2507 25
= 5805 5806
+ 1575 5
+ 5808 1
= 5809 5770
all 5810
spec 23 64 2386
spec 5811 5 5812
spec 5807 246 5813
subst 5755 5786 5757 5804 5814
subst 5755 5757 5627 5785 5815
+ 3748 208
+ 2508 6
= 5818 5805
refl 5817
law 5820
subst 5819 208 246 3699 5821
+ 1 6
= 5624 5823
+ 3746 208
refl 5825
law 5826
subst 5824 3746 3748 3768 5827
subst 5625 5817 5753 5822 5828
subst 5625 5753 5627 5816 5829
subst 5625 5627 5628 5752 5830
subst 5620 208 127 5623 5831
* 1831 833
+ 5833 1115
= 184 5834
imp 5835 89
all 5836
imp 5837 89
imp 5838 2778
all 5839
all 5840
+ 1666 673
s 5842
* 5843 5
s 5844
= 672 5845
imp 5846 89
all 5847
imp 5848 89
* 1 5845
+ 5850 142
= 17 5851
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
imp 5849 5856
imp 5857 89
imp 5858 89
imp 5841 5859
imp 5860 89
imp 5861 89
imp 261 5862
imp 5863 89
imp 5864 89
all 5865
imp 5866 89
imp 5867 89
all 5868
imp 5869 89
imp 5838 2729
all 5871
all 5872
= 1723 5845
imp 5874 89
all 5875
imp 5876 89
+ 5850 1721
= 17 5878
imp 5879 89
all 5880
imp 5881 89
imp 5882 89
imp 5877 5883
imp 5884 89
imp 5885 89
imp 5873 5886
imp 5887 89
imp 5888 89
imp 261 5889
imp 5890 89
imp 5891 89
all 5892
imp 5893 89
imp 5894 89
all 5895
imp 5896 89
imp 5600 5897
imp 5870 5898
all 5899
all 5900
imp 1447 5901
= 184 2011
imp 5903 89
all 5904
imp 5905 89
imp 5906 1845
all 5907
all 5908
s 2020
* 5910 5
s 5911
= 672 5912
imp 5913 89
all 5914
imp 5915 89
* 1 5912
+ 5917 142
= 17 5918
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
imp 5916 5923
imp 5924 89
imp 5925 89
imp 5909 5926
imp 5927 89
imp 5928 89
imp 261 5929
imp 5930 89
imp 5931 89
all 5932
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
imp 1905 3133
imp 5938 89
imp 5939 89
imp 261 5940
imp 5941 89
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
all 5946
imp 5947 89
imp 5906 1888
all 5949
all 5950
= 1723 5912
imp 5952 89
all 5953
imp 5954 89
+ 5917 1721
= 17 5956
imp 5957 89
all 5958
imp 5959 89
imp 5960 89
imp 5955 5961
imp 5962 89
imp 5963 89
imp 5951 5964
imp 5965 89
imp 5966 89
imp 261 5967
imp 5968 89
imp 5969 89
all 5970
imp 5971 89
imp 5972 89
all 5973
imp 5974 89
imp 5948 5975
imp 5937 5976
all 5977
all 5978
= 7 281
imp 5980 89
all 5981
imp 5982 89
* 2764 800
+ 5984 1115
= 184 5985
imp 5986 89
all 5987
imp 5988 89
* 2839 2764
= 59 5990
imp 5991 89
all 5992
imp 5993 89
imp 5994 291
all 5995
imp 5996 311
imp 5996 89
imp 5998 325
imp 5999 89
imp 5997 6000
imp 6001 89
imp 280 6002
imp 5989 6003
all 6004
all 6005
* 1671 281
+ 6007 673
s 6008
* 6009 5
s 6010
= 672 6011
imp 6012 89
all 6013
imp 6014 89
* 1 6011
+ 6016 142
= 17 6017
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
imp 6015 6022
imp 6023 89
imp 6024 89
imp 6006 6025
imp 6026 89
imp 6027 89
imp 261 6028
imp 6029 89
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
all 6034
imp 6035 89
imp 1938 4424
all 6037
all 6038
imp 6039 2062
imp 6040 89
imp 6041 89
imp 261 6042
imp 6043 89
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
all 6048
imp 6049 89
imp 5989 4424
all 6051
all 6052
= 1723 6011
imp 6054 89
all 6055
imp 6056 89
+ 6016 1721
= 17 6058
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
imp 6057 6063
imp 6064 89
imp 6065 89
imp 6053 6066
imp 6067 89
imp 6068 89
imp 261 6069
imp 6070 89
imp 6071 89
all 6072
imp 6073 89
imp 6074 89
all 6075
imp 6076 89
imp 6050 6077
imp 6036 6078
all 6079
all 6080
imp 5983 6081
all 6082
imp 3300 6083
imp 2627 6084
imp 2637 6085
= 2649 17
imp 6087 89
all 6088
imp 6089 89
imp 6090 89
= 7 629
imp 6092 89
all 6093
imp 6094 89
+ 2840 1115
= 184 6096
imp 6097 89
all 6098
imp 6099 89
v n14
* 6101 1671
= 59 6102
imp 6103 89
all 6104
imp 6105 89
imp 6106 291
all 6107
imp 6108 311
imp 6108 89
imp 6110 325
imp 6111 89
imp 6109 6112
imp 6113 89
imp 280 6114
imp 6100 6115
all 6116
all 6117
* 1831 281
+ 6119 673
s 6120
* 6121 5
s 6122
= 672 6123
imp 6124 89
all 6125
imp 6126 89
* 1 6123
+ 6128 142
= 17 6129
imp 6130 89
all 6131
imp 6132 89
imp 6133 89
imp 6127 6134
imp 6135 89
imp 6136 89
imp 6118 6137
imp 6138 89
imp 6139 89
imp 261 6140
imp 6141 89
imp 6142 89
all 6143
imp 6144 89
imp 6145 89
all 6146
imp 6147 89
imp 6100 1888
all 6149
all 6150
= 1723 6123
imp 6152 89
all 6153
imp 6154 89
+ 6128 1721
= 17 6156
imp 6157 89
all 6158
imp 6159 89
imp 6160 89
imp 6155 6161
imp 6162 89
imp 6163 89
imp 6151 6164
imp 6165 89
imp 6166 89
imp 261 6167
imp 6168 89
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
all 6173
imp 6174 89
imp 2073 6175
imp 6148 6176
all 6177
all 6178
imp 6095 6179
all 6180
imp 3377 6181
imp 6091 6182
imp 2648 6183
all 6184
spec 2111 127 2386
spec 6185 17 6186
spec 6086 5 6187
mp 2277 6188 2386
mp 2278 6189 2386
mp 5979 6190 2386
spec 5902 1 6191
imp 3679 201
spec 125 208 2386
spec 6193 127 6194
mp 2353 6195 5623
mp 1406 6192 6196
subst 5615 5616 5617 5832 6197
mp 5572 2386 6198
intro 6199
gen 6200
mp 5466 5504 6201
intro 6202
dne 6203
intro 6204
gen 6205
mp 5297 5463 6206
intro 6207
intro 6208
gen 6209
gen 6210
mp 2128 5227 6211
intro 6212
= 295 142
imp 6214 89
all 6215
imp 6216 89
+ 2011 4460
= 184 6218
imp 6219 89
all 6220
imp 6221 89
imp 6222 1845
all 6223
all 6224
+ 2020 1123
s 6226
* 6227 5
s 6228
= 672 6229
imp 6230 89
all 6231
imp 6232 89
* 1 6229
+ 6234 142
= 17 6235
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
imp 6233 6240
imp 6241 89
imp 6242 89
imp 6225 6243
imp 6244 89
imp 6245 89
imp 261 6246
imp 6247 89
imp 6248 89
all 6249
imp 6250 89
imp 6251 89
all 6252
imp 6253 89
imp 6222 1888
all 6255
all 6256
= 1723 6229
imp 6258 89
all 6259
imp 6260 89
+ 6234 1721
= 17 6262
imp 6263 89
all 6264
imp 6265 89
imp 6266 89
imp 6261 6267
imp 6268 89
imp 6269 89
imp 6257 6270
imp 6271 89
imp 6272 89
imp 261 6273
imp 6274 89
imp 6275 89
all 6276
imp 6277 89
imp 6278 89
all 6279
imp 6280 89
imp 2073 6281
imp 6254 6282
all 6283
all 6284
imp 6217 6285
imp 2105 6286
all 6287
+ 1666 51
= 184 6289
imp 6290 89
all 6291
imp 6292 89
imp 6293 1685
all 6294
all 6295
+ 1689 51
s 6297
* 6298 5
s 6299
= 672 6300
imp 6301 89
all 6302
imp 6303 89
* 1 6300
+ 6305 142
= 17 6306
imp 6307 89
all 6308
imp 6309 89
imp 6310 89
imp 6304 6311
imp 6312 89
imp 6313 89
imp 6296 6314
imp 6315 89
imp 6316 89
imp 261 6317
imp 6318 89
imp 6319 89
all 6320
imp 6321 89
imp 6322 89
all 6323
imp 6324 89
imp 6293 1035
all 6326
all 6327
= 1723 6300
imp 6329 89
all 6330
imp 6331 89
+ 6305 1721
= 17 6333
imp 6334 89
all 6335
imp 6336 89
imp 6337 89
imp 6332 6338
imp 6339 89
imp 6340 89
imp 6328 6341
imp 6342 89
imp 6343 89
imp 261 6344
imp 6345 89
imp 6346 89
all 6347
imp 6348 89
imp 6349 89
all 6350
imp 6351 89
imp 1150 6352
imp 6325 6353
all 6354
all 6355
imp 604 6356
ind 2105
imp 1022 1845
all 6359
all 6360
imp 6361 1097
imp 6362 89
imp 6363 89
imp 261 6364
imp 6365 89
imp 6366 89
all 6367
imp 6368 89
imp 6369 89
all 6370
imp 6371 89
imp 1891 5393
imp 6373 89
imp 6374 89
imp 261 6375
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
imp 2073 6383
imp 6372 6384
all 6385
all 6386
+ 70 51
s 163
= 6389 1
+ 51 3653
+ 163 51
= 1 6392
= 6392 1
+ 3653 51
+ 3656 1
= 6396 3669
spec 15 3653 2386
spec 6397 51 6398
= 6392 3680
= 368 2519
spec 66 17 2386
spec 6401 1 6402
refl 6388
law 6404
subst 6400 70 3653 6403 6405
subst 6394 6395 6391 6399 6406
subst 6393 6388 6391 6407 6405
s 3653
+ 3656 51
= 1 6410
= 6410 1
+ 3653 0
s 6413
+ 3656 0
s 6415
= 6416 208
add0 3653
law 6418
refl 6414
law 6420
subst 6417 6413 3653 6419 6421
addS 3653 0
law 6423
subst 6412 6414 6409 6422 6424
refl 6395
law 6426
subst 6411 6395 6409 6425 6427
= 6389 208
refl 517
law 6430
subst 6429 70 3653 6403 6431
subst 6390 6409 6395 6428 6432
subst 6390 6395 6391 6399 6433
subst 6390 6391 6388 6408 6434
* 1671 629
= 184 6436
imp 6437 89
all 6438
imp 6439 89
imp 6440 1845
all 6441
all 6442
* 800 479
s 6444
* 6445 5
s 6446
= 672 6447
imp 6448 89
all 6449
imp 6450 89
* 1 6447
+ 6452 142
= 17 6453
imp 6454 89
all 6455
imp 6456 89
imp 6457 89
imp 6451 6458
imp 6459 89
imp 6460 89
imp 6443 6461
imp 6462 89
imp 6463 89
imp 261 6464
imp 6465 89
imp 6466 89
all 6467
imp 6468 89
imp 6469 89
all 6470
imp 6471 89
imp 6440 1888
all 6473
all 6474
= 1723 6447
imp 6476 89
all 6477
imp 6478 89
+ 6452 1721
= 17 6480
imp 6481 89
all 6482
imp 6483 89
imp 6484 89
imp 6479 6485
imp 6486 89
imp 6487 89
imp 6475 6488
imp 6489 89
imp 6490 89
imp 261 6491
imp 6492 89
imp 6493 89
all 6494
imp 6495 89
imp 6496 89
all 6497
imp 6498 89
imp 1902 6499
imp 6472 6500
all 6501
all 6502
s 6436
= 184 6504
imp 6505 89
all 6506
imp 6507 89
imp 6508 1845
all 6509
all 6510
s 6445
* 6512 5
s 6513
= 672 6514
imp 6515 89
all 6516
imp 6517 89
* 1 6514
+ 6519 142
= 17 6520
imp 6521 89
all 6522
imp 6523 89
imp 6524 89
imp 6518 6525
imp 6526 89
imp 6527 89
imp 6511 6528
imp 6529 89
imp 6530 89
imp 261 6531
imp 6532 89
imp 6533 89
all 6534
imp 6535 89
imp 6536 89
all 6537
imp 6538 89
imp 4348 1139
imp 6540 89
imp 6541 89
imp 261 6542
imp 6543 89
imp 6544 89
all 6545
imp 6546 89
imp 6547 89
all 6548
imp 6549 89
imp 6508 1888
all 6551
all 6552
= 1723 6514
imp 6554 89
all 6555
imp 6556 89
+ 6519 1721
= 17 6558
imp 6559 89
all 6560
imp 6561 89
imp 6562 89
imp 6557 6563
imp 6564 89
imp 6565 89
imp 6553 6566
imp 6567 89
imp 6568 89
imp 261 6569
imp 6570 89
imp 6571 89
all 6572
imp 6573 89
imp 6574 89
all 6575
imp 6576 89
imp 6550 6577
imp 6539 6578
all 6579
all 6580
imp 6503 6581
imp 2278 6582
imp 2277 6583
= 1311 17
imp 6585 89
all 6586
imp 6587 89
imp 6588 89
* 2764 833
= 59 6590
imp 6591 89
all 6592
imp 6593 89
imp 6594 291
all 6595
imp 6596 311
imp 6596 89
imp 6598 325
imp 6599 89
imp 6597 6600
imp 6601 89
imp 280 6602
imp 3237 6603
all 6604
all 6605
imp 6606 3258
imp 6607 89
imp 6608 89
imp 261 6609
imp 6610 89
imp 6611 89
all 6612
imp 6613 89
imp 6614 89
all 6615
imp 6616 89
imp 3237 1035
all 6618
all 6619
imp 6620 3285
imp 6621 89
imp 6622 89
imp 261 6623
imp 6624 89
imp 6625 89
all 6626
imp 6627 89
imp 6628 89
all 6629
imp 6630 89
imp 1065 6631
imp 6617 6632
all 6633
all 6634
s 3233
= 184 6636
imp 6637 89
all 6638
imp 6639 89
imp 6640 6603
all 6641
all 6642
s 3242
* 6644 5
s 6645
= 672 6646
imp 6647 89
all 6648
imp 6649 89
* 1 6646
+ 6651 142
= 17 6652
imp 6653 89
all 6654
imp 6655 89
imp 6656 89
imp 6650 6657
imp 6658 89
imp 6659 89
imp 6643 6660
imp 6661 89
imp 6662 89
imp 261 6663
imp 6664 89
imp 6665 89
all 6666
imp 6667 89
imp 6668 89
all 6669
imp 6670 89
imp 6640 1035
all 6672
all 6673
= 1723 6646
imp 6675 89
all 6676
imp 6677 89
+ 6651 1721
= 17 6679
imp 6680 89
all 6681
imp 6682 89
imp 6683 89
imp 6678 6684
imp 6685 89
imp 6686 89
imp 6674 6687
imp 6688 89
imp 6689 89
imp 261 6690
imp 6691 89
imp 6692 89
all 6693
imp 6694 89
imp 6695 89
all 6696
imp 6697 89
imp 1150 6698
imp 6671 6699
all 6700
all 6701
imp 6635 6702
imp 6589 6703
imp 2637 6704
all 6705
spec 1823 17 2386
spec 6706 5 6707
spec 6584 1 6708
mp 1664 6709 2386
mp 1665 6710 2386
mp 1751 6711 2386
subst 6387 517 6388 6435 6712
intro 6713
mp 6357 6358 6714
s 5616
s 208
+ 163 6717
+ 161 6
s 6719
= 6720 1
+ 51 3669
+ 51 6722
+ 161 294
= 1 6724
= 6724 1
+ 51 246
+ 3656 6727
+ 51 2531
+ 1570 6729
= 6730 1
+ 3656 246
+ 51 6732
+ 1570 2531
+ 51 6734
= 6735 246
= 6734 1
+ 51 6396
+ 1570 5
+ 51 6739
= 6740 246
+ 1570 1
+ 1 1570
= 6742 6743
spec 15 3656 2386
spec 6744 1 6745
refl 6738
law 6747
subst 6741 6396 3669 6746 6748
+ 1570 246
+ 51 6742
= 6750 6751
+ 2234 8
+ 2234 1
+ 5 6754
= 6753 6755
all 6756
spec 34 3656 2386
spec 6757 51 6758
spec 6752 1 6759
subst 6737 6738 6722 6749 6760
refl 6733
law 6762
subst 6736 6732 6722 6761 6763
spec 6752 246 6759
subst 6731 6733 6723 6764 6765
+ 3656 6717
+ 1570 294
= 6768 6742
= 294 1
+ 246 51
+ 2531 51
= 6772 1
+ 51 3680
+ 51 2565
= 6775 246
refl 6774
law 6777
subst 6776 3680 246 3682 6778
spec 5668 1 5669
spec 5667 51 6780
subst 6773 6774 6727 6779 6781
s 246
= 1 6772
+ 246 0
s 6785
+ 2531 0
s 6787
= 6788 208
add0 246
law 6790
refl 6786
law 6792
subst 6789 6785 246 6791 6793
addS 246 0
law 6795
subst 6773 6786 6783 6794 6796
refl 6771
law 6798
subst 6784 6771 6783 6797 6799
= 294 208
refl 6717
law 6802
subst 6801 208 246 3699 6803
subst 6770 6783 6771 6800 6804
subst 6770 6771 6727 6782 6805
refl 6767
law 6807
subst 6769 6717 6727 6806 6808
+ 1 294
= 6724 6810
* 1 142
= 1344 6812
spec 66 127 2386
spec 6813 5 6814
refl 6718
law 6816
subst 6811 163 3656 6815 6817
subst 6726 6767 6728 6809 6818
subst 6726 6728 6723 6766 6819
subst 6725 6718 6723 6820 6817
+ 6722 51
+ 5 1570
+ 51 6823
+ 6824 51
= 6825 1
+ 3669 51
+ 51 6827
+ 6823 51
+ 51 6829
= 6830 246
= 6829 1
+ 51 3656
+ 1 6833
spec 4958 3656 4960
+ 1 6410
+ 1570 51
+ 5 6837
= 6838 8
spec 6744 51 6745
refl 6836
law 6841
subst 6839 6410 6833 6840 6842
+ 6823 1
+ 5 6742
= 6844 6845
spec 22 3656 4971
spec 6846 51 6847
subst 6832 6836 6834 6843 6848
subst 6832 6834 6722 6835 6849
refl 6828
law 6851
subst 6831 6827 6722 6850 6852
+ 6824 1
+ 51 6844
= 6854 6855
spec 5668 3669 5669
spec 6856 51 6857
subst 6826 6828 6723 6853 6858
s 6722
= 1 6825
+ 6722 0
s 6862
+ 6824 0
s 6864
= 6865 208
add0 6722
law 6867
refl 6863
law 6869
subst 6866 6862 6722 6868 6870
addS 6722 0
law 6872
subst 6826 6863 6860 6871 6873
refl 6822
law 6875
subst 6861 6822 6860 6874 6876
= 6720 208
= 6719 1
+ 3656 208
+ 1570 6
= 6881 6742
refl 6880
law 6883
subst 6882 208 246 3699 6884
= 6719 5823
refl 5616
law 6887
subst 6886 163 3656 6815 6888
subst 6879 6880 6732 6885 6889
subst 6879 6732 6722 6761 6890
refl 6716
law 6892
subst 6878 5616 6722 6891 6893
subst 6721 6860 6822 6877 6894
subst 6721 6822 6723 6859 6895
subst 6721 6723 6718 6821 6896
+ 2690 183
= 59 6898
imp 6899 89
all 6900
imp 6901 89
imp 6902 290
imp 483 6903
all 6904
+ 2924 413
= 59 6906
imp 6907 89
all 6908
imp 6909 89
imp 6910 290
imp 285 6911
all 6912
+ 5833 1934
= 184 6914
imp 6915 89
all 6916
imp 6917 89
imp 6918 2778
all 6919
all 6920
+ 1666 899
s 6922
* 6923 5
s 6924
= 672 6925
imp 6926 89
all 6927
imp 6928 89
* 1 6925
+ 6930 142
= 17 6931
imp 6932 89
all 6933
imp 6934 89
imp 6935 89
imp 6929 6936
imp 6937 89
imp 6938 89
imp 6921 6939
imp 6940 89
imp 6941 89
imp 261 6942
imp 6943 89
imp 6944 89
all 6945
imp 6946 89
imp 6947 89
all 6948
imp 6949 89
imp 6918 2729
all 6951
all 6952
= 1723 6925
imp 6954 89
all 6955
imp 6956 89
+ 6930 1721
= 17 6958
imp 6959 89
all 6960
imp 6961 89
imp 6962 89
imp 6957 6963
imp 6964 89
imp 6965 89
imp 6953 6966
imp 6967 89
imp 6968 89
imp 261 6969
imp 6970 89
imp 6971 89
all 6972
imp 6973 89
imp 6974 89
all 6975
imp 6976 89
imp 3088 6977
imp 6950 6978
all 6979
all 6980
s 6914
= 184 6982
imp 6983 89
all 6984
imp 6985 89
imp 6986 2778
all 6987
all 6988
s 6923
* 6990 5
s 6991
= 672 6992
imp 6993 89
all 6994
imp 6995 89
* 1 6992
+ 6997 142
= 17 6998
imp 6999 89
all 7000
imp 7001 89
imp 7002 89
imp 6996 7003
imp 7004 89
imp 7005 89
imp 6989 7006
imp 7007 89
imp 7008 89
imp 261 7009
imp 7010 89
imp 7011 89
all 7012
imp 7013 89
imp 7014 89
all 7015
imp 7016 89
imp 6986 2729
all 7018
all 7019
= 1723 6992
imp 7021 89
all 7022
imp 7023 89
+ 6997 1721
= 17 7025
imp 7026 89
all 7027
imp 7028 89
imp 7029 89
imp 7024 7030
imp 7031 89
imp 7032 89
imp 7020 7033
imp 7034 89
imp 7035 89
imp 261 7036
imp 7037 89
imp 7038 89
all 7039
imp 7040 89
imp 7041 89
all 7042
imp 7043 89
imp 3088 7044
imp 7017 7045
all 7046
all 7047
imp 6981 7048
imp 6913 7049
imp 1830 6003
all 7051
all 7052
imp 7053 1864
imp 7054 89
imp 7055 89
imp 261 7056
imp 7057 89
imp 7058 89
all 7059
imp 7060 89
imp 7061 89
all 7062
imp 7063 89
imp 1022 4424
all 7065
all 7066
imp 7067 1054
imp 7068 89
imp 7069 89
imp 261 7070
imp 7071 89
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
all 7076
imp 7077 89
imp 1830 4424
all 7079
all 7080
imp 7081 1918
imp 7082 89
imp 7083 89
imp 261 7084
imp 7085 89
imp 7086 89
all 7087
imp 7088 89
imp 7089 89
all 7090
imp 7091 89
imp 7078 7092
imp 7064 7093
all 7094
all 7095
imp 1938 6003
all 7097
all 7098
imp 7099 1958
imp 7100 89
imp 7101 89
imp 261 7102
imp 7103 89
imp 7104 89
all 7105
imp 7106 89
imp 7107 89
all 7108
imp 7109 89
imp 6039 1985
imp 7111 89
imp 7112 89
imp 261 7113
imp 7114 89
imp 7115 89
all 7116
imp 7117 89
imp 7118 89
all 7119
imp 7120 89
imp 7078 7121
imp 7110 7122
all 7123
all 7124
imp 7096 7125
imp 981 7126
all 7127
imp 1830 6115
all 7129
all 7130
imp 7131 1864
imp 7132 89
imp 7133 89
imp 261 7134
imp 7135 89
imp 7136 89
all 7137
imp 7138 89
imp 7139 89
all 7140
imp 7141 89
imp 7142 1930
all 7143
all 7144
imp 1938 6115
all 7146
all 7147
imp 7148 1958
imp 7149 89
imp 7150 89
imp 261 7151
imp 7152 89
imp 7153 89
all 7154
imp 7155 89
imp 7156 89
all 7157
imp 7158 89
imp 7159 1997
all 7160
all 7161
imp 7145 7162
imp 873 7163
all 7164
all 7165
spec 2005 127 2386
spec 7166 17 7167
spec 7128 5616 7168
spec 7050 6 7169
= 1311 6898
imp 7171 89
all 7172
imp 7173 89
+ 296 1
= 7175 183
imp 7176 89
all 7177
imp 7178 89
spec 196 6 2386
= 4612 183
imp 7181 89
all 7182
imp 7183 89
= 7175 479
imp 7185 89
all 7186
imp 7187 89
= 941 281
imp 7189 89
all 7190
imp 7191 89
= 4624 5
imp 7193 89
all 7194
imp 7195 89
= 941 5
imp 7197 89
all 7198
imp 7199 89
imp 7196 7200
imp 7192 7201
+ 907 1
= 7203 17
imp 7204 89
all 7205
imp 7206 89
= 7203 5
imp 7208 89
all 7209
imp 7210 89
imp 123 7211
imp 7207 7212
all 7213
spec 140 294 2386
spec 7214 142 7215
spec 7202 6 7216
mp 7188 7217 2386
= 6 0
imp 7219 89
= 1311 183
imp 7221 89
all 7222
imp 7223 89
= 2649 5
imp 7225 89
all 7226
imp 7227 89
imp 207 7196
imp 7228 7229
spec 2009 142 2386
spec 7230 6 7231
= 1311 2690
imp 7233 89
all 7234
imp 7235 89
= 2649 2924
imp 7237 89
all 7238
imp 7239 89
+ 2924 5
= 2649 7241
imp 7242 89
all 7243
imp 7244 89
imp 7245 7228
imp 7240 7246
= 2707 17
imp 7248 89
all 7249
imp 7250 89
= 2707 18
imp 7252 89
all 7253
imp 7254 89
= 2707 5
imp 7256 89
all 7257
imp 7258 89
imp 7255 7259
imp 7251 7260
all 7261
spec 1290 142 2386
spec 7262 161 7263
spec 7247 6 7264
= 161 161
spec 7234 17 2386
refl 161
law 7268
mp 7266 7267 7269
intro 7270
mp 7236 7265 7271
mp 7174 7272 2386
mp 7224 7232 7273
nz 5
law 7275
mp 7220 7274 7276
mp 7184 7218 7277
mp 7179 7180 7278
intro 7279
mp 2634 2386 2386
intro 7281
intro 7282
mp 2636 2386 7283
intro 7284
dne 7285
spec 2633 1 7286
mp 483 7287 2386
mp 1658 7288 2386
subst 6910 1 142 7289 2386
mp 7174 7280 7290
intro 7291
dne 7292
intro 7293
intro 7294
gen 7295
mp 6905 7170 7296
= 7 294
imp 7298 89
all 7299
imp 7300 89
= 184 296
imp 7302 89
all 7303
imp 7304 89
= 7175 5
imp 7306 89
all 7307
imp 7308 89
imp 7309 201
imp 7305 7310
= 775 17
imp 7312 89
all 7313
imp 7314 89
= 775 5
imp 7316 89
all 7317
imp 7318 89
imp 123 7319
imp 7315 7320
all 7321
spec 140 208 2386
spec 7322 6717 7323
spec 7311 127 7324
spec 190 1 2386
spec 189 208 7326
spec 117 1 2386
mp 117 7327 7328
mp 7301 7325 7329
mp 6217 7330 2386
mp 1406 2386 7331
mp 2104 7297 7332
subst 5615 6716 6718 6897 7333
intro 7334
intro 7335
gen 7336
mp 6288 6715 7337
intro 7338
intro 7339
intro 7340
gen 7341
gen 7342
gen 7343
mp 2112 6213 7344
intro 7345
+ 163 1
= 7347 17
imp 7348 89
all 7349
imp 7350 89
= 128 163
imp 7352 89
all 7353
imp 7354 89
= 143 161
imp 7356 89
all 7357
imp 7358 89
= 162 5
imp 7360 89
all 7361
imp 7362 89
imp 7363 745
imp 7359 7364
= 4612 17
imp 7366 89
all 7367
imp 7368 89
= 4612 5
imp 7370 89
all 7371
imp 7372 89
imp 123 7373
imp 7369 7374
all 7375
spec 140 17 2386
spec 7376 70 7377
spec 7365 5 7378
= 143 1342
imp 7380 89
all 7381
imp 7382 89
imp 359 7383
spec 389 17 2386
spec 7384 1 7385
imp 5469 359
imp 112 7387
spec 225 0 2386
spec 7388 1 7389
spec 112 1 2386
mp 112 7390 7391
refl 0
law 7393
subst 206 0 1 2386 7394
mp 206 2386 7395
intro 7396
mp 5469 7392 7397
mp 359 7386 7398
mp 7355 7379 7399
= 163 1
imp 7401 7363
spec 125 70 2386
spec 7402 5 7403
mp 1164 7404 2386
mp 7351 7400 7405
intro 7406
mul0 17
law 7408
= 163 368
refl 70
law 7411
subst 7410 1 0 2386 7412
subst 7401 5410 0 7409 7413
= 1 163
subst 7415 70 5 2386 7412
subst 1454 70 0 7414 7416
mp 1241 2386 7417
intro 7418
mp 207 7407 7419
mp 132 2386 7420
intro 7421
gen 7422
mp 1166 2386 7423
intro 7424
dne 7425
intro 7426
intro 7427
gen 7428
gen 7429
mp 2010 7346 7430
intro 7431
imp 2658 2778
all 7433
all 7434
imp 7435 3194
imp 7436 89
imp 7437 89
imp 261 7438
imp 7439 89
imp 7440 89
all 7441
imp 7442 89
imp 7443 89
all 7444
imp 7445 89
imp 7446 89
all 7447
imp 793 6003
all 7449
all 7450
imp 7451 884
imp 7452 89
imp 7453 89
imp 261 7454
imp 7455 89
imp 7456 89
all 7457
imp 7458 89
imp 7459 89
all 7460
imp 7461 89
imp 7462 89
all 7463
imp 7464 89
* 479 142
spec 974 7466 2386
spec 7465 127 7467
+ 479 142
s 7469
+ 7470 1
= 7471 4462
imp 7472 89
all 7473
imp 7474 89
+ 4467 7469
= 17 7476
imp 7477 89
all 7478
imp 7479 89
imp 7480 89
imp 7475 7481
imp 7482 89
imp 7483 89
imp 5589 7484
imp 7485 89
imp 7486 89
imp 261 7487
imp 7488 89
imp 7489 89
all 7490
imp 7491 89
imp 7492 89
all 7493
imp 7494 89
imp 2658 2729
all 7496
all 7497
= 2953 2664
imp 7499 89
all 7500
imp 7501 89
+ 2669 2951
= 17 7503
imp 7504 89
all 7505
imp 7506 89
imp 7507 89
imp 7502 7508
imp 7509 89
imp 7510 89
imp 7498 7511
imp 7512 89
imp 7513 89
imp 261 7514
imp 7515 89
imp 7516 89
all 7517
imp 7518 89
imp 7519 89
all 7520
imp 7521 89
imp 979 4488
all 7523
imp 7524 89
s 1671
= 184 7526
imp 7527 89
all 7528
imp 7529 89
imp 7530 4424
all 7531
all 7532
s 1934
* 7534 5
s 7535
= 775 7536
imp 7537 89
all 7538
imp 7539 89
* 1 7536
+ 7541 127
= 17 7542
imp 7543 89
all 7544
imp 7545 89
imp 7546 89
imp 7540 7547
imp 7548 89
imp 7549 89
imp 7533 7550
imp 7551 89
imp 7552 89
imp 261 7553
imp 7554 89
imp 7555 89
all 7556
imp 7557 89
imp 7558 89
all 7559
imp 7560 89
= 3019 42
= 59 2293
imp 7563 89
all 7564
imp 7565 89
imp 7566 4488
all 7567
imp 7568 89
= 17 208
imp 7568 7570
imp 7569 1454
imp 7572 89
imp 7571 7573
imp 4456 2778
all 7575
all 7576
= 2598 4462
imp 7578 89
all 7579
imp 7580 89
+ 4467 479
= 17 7582
imp 7583 89
all 7584
imp 7585 89
imp 7586 89
imp 7581 7587
imp 7588 89
imp 7589 89
imp 7577 7590
imp 7591 89
imp 7592 89
imp 261 7593
imp 7594 89
imp 7595 89
all 7596
imp 7597 89
imp 7598 89
all 7599
imp 7600 89
imp 2716 6003
all 7602
all 7603
imp 7604 2748
imp 7605 89
imp 7606 89
imp 261 7607
imp 7608 89
imp 7609 89
all 7610
imp 7611 89
imp 7612 89
all 7613
imp 7614 89
imp 7530 6003
all 7616
all 7617
imp 7618 7550
imp 7619 89
imp 7620 89
imp 261 7621
imp 7622 89
imp 7623 89
all 7624
imp 7625 89
imp 7626 89
all 7627
imp 7628 89
imp 979 290
imp 2302 7630
all 7631
imp 7632 1151
imp 7632 89
imp 7634 1153
imp 7635 89
imp 7633 7636
imp 7637 89
imp 7629 7638
imp 7615 7639
= 184 1831
imp 7641 89
all 7642
imp 7643 89
* 6101 2839
= 59 7645
imp 7646 89
all 7647
imp 7648 89
imp 7649 291
all 7650
imp 7651 311
imp 7651 89
imp 7653 325
imp 7654 89
imp 7652 7655
imp 7656 89
imp 280 7657
imp 7644 7658
all 7659
all 7660
* 4452 5
s 7662
= 672 7663
imp 7664 89
all 7665
imp 7666 89
* 1 7663
+ 7668 142
= 17 7669
imp 7670 89
all 7671
imp 7672 89
imp 7673 89
imp 7667 7674
imp 7675 89
imp 7676 89
imp 7661 7677
imp 7678 89
imp 7679 89
imp 261 7680
imp 7681 89
imp 7682 89
all 7683
imp 7684 89
imp 7685 89
all 7686
imp 7687 89
s 1831
= 184 7689
imp 7690 89
all 7691
imp 7692 89
imp 7693 7658
all 7694
all 7695
s 4452
* 7697 5
s 7698
= 775 7699
imp 7700 89
all 7701
imp 7702 89
* 1 7699
+ 7704 127
= 17 7705
imp 7706 89
all 7707
imp 7708 89
imp 7709 89
imp 7703 7710
imp 7711 89
imp 7712 89
imp 7696 7713
imp 7714 89
imp 7715 89
imp 261 7716
imp 7717 89
imp 7718 89
all 7719
imp 7720 89
imp 7721 89
all 7722
imp 7723 89
imp 871 290
imp 1676 7725
all 7726
imp 7727 1151
imp 7727 89
imp 7729 1153
imp 7730 89
imp 7728 7731
imp 7732 89
imp 7724 7733
imp 7688 7734
all 7735
v n15
* 7737 6101
= 59 7738
imp 7739 89
all 7740
imp 7741 89
imp 7742 291
all 7743
imp 7744 311
imp 7744 89
imp 7746 325
imp 7747 89
imp 7745 7748
imp 7749 89
imp 280 7750
imp 1022 7751
all 7752
all 7753
imp 7754 1097
imp 7755 89
imp 7756 89
imp 261 7757
imp 7758 89
imp 7759 89
all 7760
imp 7761 89
imp 7762 89
all 7763
imp 7764 89
imp 1119 7751
all 7766
all 7767
imp 7768 1139
imp 7769 89
imp 7770 89
imp 261 7771
imp 7772 89
imp 7773 89
all 7774
imp 7775 89
imp 7776 89
all 7777
imp 7778 89
imp 1836 1066
all 7780
imp 7781 1151
imp 7781 89
imp 7783 1153
imp 7784 89
imp 7782 7785
imp 7786 89
imp 7779 7787
imp 7765 7788
all 7789
all 7790
spec 1162 2315 2386
spec 7791 142 7792
spec 7736 1 7793
spec 7640 17 7794
mp 7446 7795 2386
mp 7601 7796 2386
mp 7572 2386 2386
intro 7798
intro 7799
mp 7574 7797 7800
intro 7801
dne 7802
= 2649 2395
imp 7804 89
all 7805
imp 7806 89
= 2707 2293
imp 7808 89
all 7809
imp 7810 89
imp 2302 1177
all 7812
imp 871 1177
all 7814
imp 7813 7815
imp 7811 7816
= 2828 17
imp 7818 89
all 7819
imp 7820 89
imp 1026 1177
all 7822
imp 1179 7823
imp 7821 7824
all 7825
spec 1185 479 2386
spec 7826 2315 7827
spec 7817 142 7828
* 479 281
= 7830 2315
spec 7805 281 2386
= 1 2395
* 1 629
= 2707 7834
spec 66 281 2386
spec 7835 479 7836
refl 2315
law 7838
subst 7833 2315 7830 7837 7839
mp 7831 7832 7840
intro 7841
mp 7807 7829 7842
mp 7568 7843 2386
mp 7524 2386 7844
intro 7845
mp 7569 7803 7846
subst 1222 17 1 7847 5500
refl 13
law 7849
subst 7562 1 17 7848 7850
imp 2716 4424
all 7852
all 7853
= 775 2734
imp 7855 89
all 7856
imp 7857 89
+ 2739 127
= 17 7859
imp 7860 89
all 7861
imp 7862 89
imp 7863 89
imp 7858 7864
imp 7865 89
imp 7866 89
imp 7854 7867
imp 7868 89
imp 7869 89
imp 261 7870
imp 7871 89
imp 7872 89
all 7873
imp 7874 89
imp 7875 89
all 7876
imp 7877 89
imp 871 7630
all 7879
imp 7880 89
imp 7881 7561
imp 7878 7882
imp 793 4512
all 7884
all 7885
imp 7886 884
imp 7887 89
imp 7888 89
imp 261 7889
imp 7890 89
imp 7891 89
all 7892
imp 7893 89
imp 7894 89
all 7895
imp 7896 89
imp 903 4512
all 7898
all 7899
imp 7900 923
imp 7901 89
imp 7902 89
imp 261 7903
imp 7904 89
imp 7905 89
all 7906
imp 7907 89
imp 7908 89
all 7909
imp 7910 89
imp 1030 7911
imp 7897 7912
all 7913
spec 938 479 2386
spec 7914 142 7915
spec 7883 13 7916
mp 7522 7917 2386
mp 7525 7918 2386
subst 7561 13 18 7851 7919
mp 7495 2386 7920
intro 7921
s 13
s 3019
= 7924 42
mp 7571 2386 2386
intro 7926
intro 7927
mp 7574 7797 7928
intro 7929
dne 7930
imp 4490 7525
imp 7932 89
imp 7568 7933
imp 7933 7568
imp 7935 89
imp 7934 7936
imp 7815 89
imp 7823 7938
imp 7939 89
imp 7813 7940
imp 7940 7813
imp 7942 89
imp 7941 7943
imp 7944 89
* 1671 127
= 59 7946
imp 7947 89
all 7948
imp 7949 89
imp 7950 1177
all 7951
imp 1879 1177
all 7953
imp 7954 1641
imp 7955 89
imp 7952 7956
imp 7956 7952
imp 7958 89
imp 7957 7959
imp 7960 89
all 7961
spec 1650 281 2386
spec 7962 479 7963
spec 7945 142 7964
mp 7935 2386 2386
intro 7966
intro 7967
mp 7937 7965 7968
intro 7969
dne 7970
mp 4490 2386 2386
mp 7524 7972 2386
intro 7973
mp 7933 7971 7974
mp 7568 7931 7975
subst 1222 17 208 7976 5500
= 7924 1
+ 208 5
+ 6 17
= 1 7980
= 7980 1
+ 246 5
spec 5667 5 6780
= 7980 42
refl 7979
law 7986
subst 7985 208 246 3699 7987
subst 7982 7983 5756 7984 7988
subst 7981 7979 5756 7989 7987
+ 13 51
+ 3019 51
= 7992 1
+ 1 2531
spec 4958 5 4960
+ 1 2565
+ 5 2569
= 7997 8
refl 7996
law 7999
subst 7998 2565 2531 2568 8000
+ 3019 1
= 8002 31
spec 22 5 4971
spec 8003 51 8004
subst 7993 7996 7994 8001 8005
subst 7993 7994 5756 7995 8006
= 1 7992
+ 13 0
s 8009
+ 3019 0
s 8011
= 8012 208
add0 13
law 8014
refl 8010
law 8016
subst 8013 8009 13 8015 8017
addS 13 0
law 8019
subst 7993 8010 7923 8018 8020
refl 7991
law 8022
subst 8008 7991 7923 8021 8023
subst 7978 7991 5756 8007 8024
subst 7978 5756 7979 7990 8025
subst 7925 208 17 7977 8026
= 941 7536
imp 8028 89
all 8029
imp 8030 89
+ 7541 413
= 17 8032
imp 8033 89
all 8034
imp 8035 89
imp 8036 89
imp 8031 8037
imp 8038 89
imp 8039 89
imp 7533 8040
imp 8041 89
imp 8042 89
imp 261 8043
imp 8044 89
imp 8045 89
all 8046
imp 8047 89
imp 8048 89
all 8049
imp 8050 89
imp 7880 8051
imp 7878 8052
imp 7900 954
imp 8054 89
imp 8055 89
imp 261 8056
imp 8057 89
imp 8058 89
all 8059
imp 8060 89
imp 8061 89
all 8062
imp 8063 89
imp 1028 8064
imp 7897 8065
all 8066
spec 969 479 2386
spec 8067 142 8068
spec 8053 13 8069
mp 7522 8070 2386
mp 7524 8071 2386
subst 7561 7923 18 8027 8072
mp 7495 2386 8073
intro 8074
mp 7525 7922 8075
intro 8076
dne 8077
intro 8078
imp 4427 3194
imp 8080 89
imp 8081 89
imp 261 8082
imp 8083 89
imp 8084 89
all 8085
imp 8086 89
imp 8087 89
all 8088
imp 8089 89
= 1723 2734
imp 8091 89
all 8092
imp 8093 89
+ 2739 1721
= 17 8095
imp 8096 89
all 8097
imp 8098 89
imp 8099 89
imp 8094 8100
imp 8101 89
imp 8102 89
imp 7854 8103
imp 8104 89
imp 8105 89
imp 261 8106
imp 8107 89
imp 8108 89
all 8109
imp 8110 89
imp 8111 89
all 8112
imp 8113 89
imp 8090 8114
imp 7615 8115
imp 2716 4512
all 8117
all 8118
imp 8119 7867
imp 8120 89
imp 8121 89
imp 261 8122
imp 8123 89
imp 8124 89
all 8125
imp 8126 89
imp 8127 89
all 8128
imp 8129 89
imp 7644 4512
all 8131
all 8132
= 1723 7663
imp 8134 89
all 8135
imp 8136 89
+ 7668 1721
= 17 8138
imp 8139 89
all 8140
imp 8141 89
imp 8142 89
imp 8137 8143
imp 8144 89
imp 8145 89
imp 8133 8146
imp 8147 89
imp 8148 89
imp 261 8149
imp 8150 89
imp 8151 89
all 8152
imp 8153 89
imp 8154 89
all 8155
imp 8156 89
imp 8130 8157
imp 7688 8158
all 8159
spec 8160 1 2386
spec 8116 5 8161
mp 7446 8162 2386
mp 4386 8163 2386
mp 7522 8079 8164
mp 7495 2386 8165
intro 8166
gen 8167
mp 7448 7468 8168
intro 8169
dne 8170
intro 8171
intro 8172
gen 8173
gen 8174
intro 8175
intro 8176
gen 8177
gen 8178
gen 8179
gen 8180
mp 2006 7432 8181
intro 8182
= 775 5912
imp 8184 89
all 8185
imp 8186 89
+ 5917 127
= 17 8188
imp 8189 89
all 8190
imp 8191 89
imp 8192 89
imp 8187 8193
imp 8194 89
imp 8195 89
imp 5909 8196
imp 8197 89
imp 8198 89
imp 261 8199
imp 8200 89
imp 8201 89
all 8202
imp 8203 89
imp 8204 89
all 8205
imp 8206 89
imp 8207 89
all 8208
imp 793 2778
all 8210
all 8211
imp 8212 884
imp 8213 89
imp 8214 89
imp 261 8215
imp 8216 89
imp 8217 89
all 8218
imp 8219 89
imp 8220 89
all 8221
imp 8222 89
imp 8223 89
all 8224
imp 8225 89
spec 974 1438 2386
spec 8226 161 8227
s 2011
= 184 8229
imp 8230 89
all 8231
imp 8232 89
imp 8233 1888
all 8234
all 8235
s 5910
* 8237 5
s 8238
= 7471 8239
imp 8240 89
all 8241
imp 8242 89
* 1 8239
+ 8244 7469
= 17 8245
imp 8246 89
all 8247
imp 8248 89
imp 8249 89
imp 8243 8250
imp 8251 89
imp 8252 89
imp 8236 8253
imp 8254 89
imp 8255 89
imp 261 8256
imp 8257 89
imp 8258 89
all 8259
imp 8260 89
imp 8261 89
all 8262
imp 8263 89
imp 7498 3194
imp 8265 89
imp 8266 89
imp 261 8267
imp 8268 89
imp 8269 89
all 8270
imp 8271 89
imp 8272 89
all 8273
imp 8274 89
imp 8275 89
all 8276
imp 4822 89
all 8278
imp 8279 89
spec 974 142 2386
spec 8280 127 8281
s 5833
= 184 8283
imp 8284 89
all 8285
imp 8286 89
imp 8287 2729
all 8288
all 8289
+ 281 479
s 8291
+ 8292 1
s 1752
* 8294 5
s 8295
= 8293 8296
imp 8297 89
all 8298
imp 8299 89
* 1 8296
+ 8301 8291
= 17 8302
imp 8303 89
all 8304
imp 8305 89
imp 8306 89
imp 8300 8307
imp 8308 89
imp 8309 89
imp 8290 8310
imp 8311 89
imp 8312 89
imp 261 8313
imp 8314 89
imp 8315 89
all 8316
imp 8317 89
imp 8318 89
all 8319
imp 8320 89
= 184 5833
imp 8322 89
all 8323
imp 8324 89
imp 8325 2729
all 8326
all 8327
* 1752 5
s 8329
= 1723 8330
imp 8331 89
all 8332
imp 8333 89
* 1 8330
+ 8335 1721
= 17 8336
imp 8337 89
all 8338
imp 8339 89
imp 8340 89
imp 8334 8341
imp 8342 89
imp 8343 89
imp 8328 8344
imp 8345 89
imp 8346 89
imp 261 8347
imp 8348 89
imp 8349 89
all 8350
imp 8351 89
imp 8352 89
all 8353
imp 8354 89
* 2764 1671
s 8356
= 184 8357
imp 8358 89
all 8359
imp 8360 89
imp 8361 4424
all 8362
all 8363
s 8229
* 8365 5
s 8366
= 775 8367
imp 8368 89
all 8369
imp 8370 89
* 1 8367
+ 8372 127
= 17 8373
imp 8374 89
all 8375
imp 8376 89
imp 8377 89
imp 8371 8378
imp 8379 89
imp 8380 89
imp 8364 8381
imp 8382 89
imp 8383 89
imp 261 8384
imp 8385 89
imp 8386 89
all 8387
imp 8388 89
imp 8389 89
all 8390
imp 8391 89
= 18 2537
= 59 2020
imp 8394 89
all 8395
imp 8396 89
imp 8397 290
imp 7566 8398
all 8399
imp 8400 89
= 127 6
imp 8400 8402
imp 8401 1453
imp 8404 89
imp 8403 8405
imp 8287 2778
all 8407
all 8408
= 2662 8296
imp 8410 89
all 8411
imp 8412 89
+ 8301 281
= 17 8414
imp 8415 89
all 8416
imp 8417 89
imp 8418 89
imp 8413 8419
imp 8420 89
imp 8421 89
imp 8409 8422
imp 8423 89
imp 8424 89
imp 261 8425
imp 8426 89
imp 8427 89
all 8428
imp 8429 89
imp 8430 89
all 8431
imp 8432 89
imp 8325 2778
all 8434
all 8435
= 672 8330
imp 8437 89
all 8438
imp 8439 89
+ 8335 142
= 17 8441
imp 8442 89
all 8443
imp 8444 89
imp 8445 89
imp 8440 8446
imp 8447 89
imp 8448 89
imp 8436 8449
imp 8450 89
imp 8451 89
imp 261 8452
imp 8453 89
imp 8454 89
all 8455
imp 8456 89
imp 8457 89
all 8458
imp 8459 89
= 184 8356
imp 8461 89
all 8462
imp 8463 89
imp 8464 6003
all 8465
all 8466
* 8229 5
s 8468
= 2598 8469
imp 8470 89
all 8471
imp 8472 89
* 1 8469
+ 8474 479
= 17 8475
imp 8476 89
all 8477
imp 8478 89
imp 8479 89
imp 8473 8480
imp 8481 89
imp 8482 89
imp 8467 8483
imp 8484 89
imp 8485 89
imp 261 8486
imp 8487 89
imp 8488 89
all 8489
imp 8490 89
imp 8491 89
all 8492
imp 8493 89
imp 8361 6003
all 8495
all 8496
imp 8497 8381
imp 8498 89
imp 8499 89
imp 261 8500
imp 8501 89
imp 8502 89
all 8503
imp 8504 89
imp 8505 89
all 8506
imp 8507 89
= 59 1666
imp 8509 89
all 8510
imp 8511 89
imp 8512 290
imp 2302 8513
all 8514
imp 8515 2523
imp 8515 89
imp 8517 1242
imp 8518 89
imp 8516 8519
imp 8520 89
imp 8508 8521
imp 8494 8522
* 2839 1831
= 184 8524
imp 8525 89
all 8526
imp 8527 89
imp 8528 7658
all 8529
all 8530
* 8283 5
s 8532
= 672 8533
imp 8534 89
all 8535
imp 8536 89
* 1 8533
+ 8538 142
= 17 8539
imp 8540 89
all 8541
imp 8542 89
imp 8543 89
imp 8537 8544
imp 8545 89
imp 8546 89
imp 8531 8547
imp 8548 89
imp 8549 89
imp 261 8550
imp 8551 89
imp 8552 89
all 8553
imp 8554 89
imp 8555 89
all 8556
imp 8557 89
s 8524
= 184 8559
imp 8560 89
all 8561
imp 8562 89
imp 8563 7658
all 8564
all 8565
s 8283
* 8567 5
s 8568
= 775 8569
imp 8570 89
all 8571
imp 8572 89
* 1 8569
+ 8574 127
= 17 8575
imp 8576 89
all 8577
imp 8578 89
imp 8579 89
imp 8573 8580
imp 8581 89
imp 8582 89
imp 8566 8583
imp 8584 89
imp 8585 89
imp 261 8586
imp 8587 89
imp 8588 89
all 8589
imp 8590 89
imp 8591 89
all 8592
imp 8593 89
= 59 2011
imp 8595 89
all 8596
imp 8597 89
imp 8598 290
imp 1676 8599
all 8600
imp 8601 1151
imp 8601 89
imp 8603 1153
imp 8604 89
imp 8602 8605
imp 8606 89
imp 8594 8607
imp 8558 8608
all 8609
spec 7791 2924 7792
spec 8610 5 8611
spec 8523 127 8612
mp 8460 8613 2386
mp 8433 8614 2386
mp 8404 2386 2386
intro 8616
intro 8617
mp 8406 8615 8618
intro 8619
dne 8620
= 2707 1689
imp 8622 89
all 8623
imp 8624 89
= 281 51
= 51 281
= 51 1
imp 8628 89
imp 5480 8629
spec 204 51 2386
spec 8630 281 8631
mp 2699 2386 2386
intro 8633
intro 8634
mp 2705 2386 8635
intro 8636
dne 8637
mp 2699 8632 8638
refl 281
law 8640
subst 2700 281 51 2386 8641
mp 8627 8639 8642
intro 8643
= 2707 629
imp 8645 89
all 8646
imp 8647 89
imp 871 8398
= 2707 2395
imp 8650 89
all 8651
imp 8652 89
= 2828 2293
imp 8654 89
all 8655
imp 8656 89
imp 7813 7823
imp 8657 8658
* 833 1
= 8660 17
imp 8661 89
all 8662
imp 8663 89
imp 1179 7954
imp 8664 8665
all 8666
spec 1185 281 2386
spec 8667 2315 8668
spec 8659 2924 8669
= 2315 2315
spec 8651 479 2386
mp 8671 8672 7839
intro 8673
mp 8653 8670 8674
mp 8400 8675 2386
spec 8649 281 8676
spec 92 281 2386
mp 8648 8677 8678
mp 8625 8679 2386
mp 8626 8644 8680
intro 8681
= 2924 2924
spec 8623 142 2386
refl 2924
law 8685
mp 8683 8684 8686
intro 8687
mp 8625 8682 8688
intro 8689
mp 8401 8621 8690
subst 2271 127 5 8691 5622
= 18 25
imp 7524 7570
imp 7525 1454
imp 8695 89
imp 8694 8696
imp 5589 7590
imp 8698 89
imp 8699 89
imp 261 8700
imp 8701 89
imp 8702 89
all 8703
imp 8704 89
imp 8705 89
all 8706
imp 8707 89
imp 7854 2748
imp 8709 89
imp 8710 89
imp 261 8711
imp 8712 89
imp 8713 89
all 8714
imp 8715 89
imp 8716 89
all 8717
imp 8718 89
imp 7880 1151
imp 7881 1153
imp 8721 89
imp 8720 8722
imp 8723 89
imp 7561 8724
imp 8719 8725
imp 8133 7677
imp 8727 89
imp 8728 89
imp 261 8729
imp 8730 89
imp 8731 89
all 8732
imp 8733 89
imp 8734 89
all 8735
imp 8736 89
imp 7693 4512
all 8738
all 8739
imp 8740 7713
imp 8741 89
imp 8742 89
imp 261 8743
imp 8744 89
imp 8745 89
all 8746
imp 8747 89
imp 8748 89
all 8749
imp 8750 89
imp 1026 7725
all 8752
imp 8753 1151
imp 8753 89
imp 8755 1153
imp 8756 89
imp 8754 8757
imp 8758 89
imp 8751 8759
imp 8737 8760
all 8761
= 59 6101
imp 8763 89
all 8764
imp 8765 89
imp 8766 291
all 8767
imp 8768 311
imp 8768 89
imp 8770 325
imp 8771 89
imp 8769 8772
imp 8773 89
imp 280 8774
imp 1022 8775
all 8776
all 8777
imp 8778 1097
imp 8779 89
imp 8780 89
imp 261 8781
imp 8782 89
imp 8783 89
all 8784
imp 8785 89
imp 8786 89
all 8787
imp 8788 89
imp 1119 8775
all 8790
all 8791
imp 8792 1139
imp 8793 89
imp 8794 89
imp 261 8795
imp 8796 89
imp 8797 89
all 8798
imp 8799 89
imp 8800 89
all 8801
imp 8802 89
imp 1879 1066
all 8804
imp 8805 1151
imp 8805 89
imp 8807 1153
imp 8808 89
imp 8806 8809
imp 8810 89
imp 8803 8811
imp 8789 8812
all 8813
all 8814
spec 1162 479 2386
spec 8815 142 8816
spec 8762 1 8817
spec 8726 17 8818
mp 8275 8819 2386
mp 8708 8820 2386
mp 8695 2386 2386
intro 8822
intro 8823
mp 8697 8821 8824
intro 8825
dne 8826
mp 7525 8827 2386
subst 1222 17 1 8828 5500
subst 8693 1 17 8829 5455
subst 8393 5 127 8692 8830
imp 979 8398
all 8832
imp 8833 89
imp 8464 4424
all 8835
all 8836
= 775 8469
imp 8838 89
all 8839
imp 8840 89
+ 8474 127
= 17 8842
imp 8843 89
all 8844
imp 8845 89
imp 8846 89
imp 8841 8847
imp 8848 89
imp 8849 89
imp 8837 8850
imp 8851 89
imp 8852 89
imp 261 8853
imp 8854 89
imp 8855 89
all 8856
imp 8857 89
imp 8858 89
all 8859
imp 8860 89
imp 871 8513
all 8862
imp 8863 89
imp 8864 8392
imp 8861 8865
spec 7914 2924 7915
spec 8866 8 8867
mp 8355 8868 2386
imp 285 7630
all 8870
imp 398 7630
all 8872
imp 4857 8873
spec 1190 142 2386
spec 8874 479 8875
imp 8397 7630
all 8877
= 1311 1689
imp 8879 89
all 8880
imp 8881 89
= 2649 2020
imp 8883 89
all 8884
imp 8885 89
imp 8512 1177
all 8887
imp 8888 4857
imp 8886 8889
imp 1179 7815
imp 7251 8891
all 8892
spec 1185 142 2386
spec 8893 2924 8894
spec 8890 479 8895
= 3715 2924
spec 8880 281 2386
= 1 1689
spec 7835 142 7836
subst 8899 2924 3715 8900 8686
mp 8897 8898 8901
intro 8902
mp 8882 8896 8903
imp 398 7725
all 8905
imp 7815 8906
spec 1190 479 2386
spec 8907 2924 8908
mp 8833 8909 2386
mp 8878 8904 8910
mp 8871 8876 8911
mp 7524 2386 8912
intro 8913
mp 8834 8869 8914
subst 8392 8 2134 8831 8915
mp 8321 2386 8916
intro 8917
s 18
= 8919 2537
= 8919 25
mp 8694 2386 2386
intro 8922
intro 8923
mp 8697 8821 8924
intro 8925
dne 8926
mp 7524 8927 2386
subst 1222 17 208 8928 5500
= 8919 1
+ 5 208
+ 17 6
= 1 8932
= 8932 1
= 8932 25
refl 8931
law 8936
subst 8935 208 246 3699 8937
subst 8934 4956 5756 5801 8938
subst 8933 8931 5756 8939 8937
= 8919 208
refl 9
law 8942
subst 8941 8 13 5793 8943
subst 8930 7923 7991 8024 8944
subst 8930 7991 5756 8007 8945
subst 8930 5756 8931 8940 8946
subst 8921 208 17 8929 8947
subst 8920 5 127 8692 8948
= 941 8367
imp 8950 89
all 8951
imp 8952 89
+ 8372 413
= 17 8954
imp 8955 89
all 8956
imp 8957 89
imp 8958 89
imp 8953 8959
imp 8960 89
imp 8961 89
imp 8364 8962
imp 8963 89
imp 8964 89
imp 261 8965
imp 8966 89
imp 8967 89
all 8968
imp 8969 89
imp 8970 89
all 8971
imp 8972 89
imp 8863 8973
imp 8861 8974
spec 8067 2924 8068
spec 8975 8 8976
mp 8355 8977 2386
imp 398 8513
all 8979
imp 8888 8980
spec 1190 2924 2386
spec 8981 479 8982
imp 8871 89
imp 7880 8984
imp 8985 89
imp 8878 8986
imp 8986 8878
imp 8988 89
imp 8987 8989
imp 4857 89
imp 7823 8991
imp 8992 89
imp 8888 8993
imp 8993 8888
imp 8995 89
imp 8994 8996
imp 8997 89
spec 7962 142 7963
spec 8998 479 8999
mp 8988 2386 2386
intro 9001
intro 9002
mp 8990 9000 9003
intro 9004
dne 9005
= 2828 629
imp 9007 89
all 9008
imp 9009 89
mp 2824 2386 2386
intro 9011
intro 9012
mp 2826 2386 9013
intro 9014
dne 9015
spec 2823 1 9016
mp 871 9017 2386
mp 1658 9018 2386
subst 871 1 629 9019 2386
mp 9010 2386 9020
intro 9021
dne 9022
intro 9023
intro 9024
gen 9025
mp 7880 2386 9026
spec 8907 142 8908
mp 7524 9028 2386
mp 8871 9027 9029
intro 9030
mp 8986 9006 9031
mp 8878 8983 9032
mp 8833 8978 9033
subst 8392 9 2134 8949 9034
mp 8321 2386 9035
intro 9036
mp 7525 8918 9037
intro 9038
dne 9039
intro 9040
= 2187 8469
imp 9042 89
all 9043
imp 9044 89
+ 8474 2185
= 17 9046
imp 9047 89
all 9048
imp 9049 89
imp 9050 89
imp 9045 9051
imp 9052 89
imp 9053 89
imp 8837 9054
imp 9055 89
imp 9056 89
imp 261 9057
imp 9058 89
imp 9059 89
all 9060
imp 9061 89
imp 9062 89
all 9063
imp 9064 89
imp 7878 9065
imp 8494 9066
= 775 7663
imp 9068 89
all 9069
imp 9070 89
+ 7668 127
= 17 9072
imp 9073 89
all 9074
imp 9075 89
imp 9076 89
imp 9071 9077
imp 9078 89
imp 9079 89
imp 8133 9080
imp 9081 89
imp 9082 89
imp 261 9083
imp 9084 89
imp 9085 89
all 9086
imp 9087 89
imp 9088 89
all 9089
imp 9090 89
imp 8528 4512
all 9092
all 9093
= 1723 8533
imp 9095 89
all 9096
imp 9097 89
+ 8538 1721
= 17 9099
imp 9100 89
all 9101
imp 9102 89
imp 9103 89
imp 9098 9104
imp 9105 89
imp 9106 89
imp 9094 9107
imp 9108 89
imp 9109 89
imp 261 9110
imp 9111 89
imp 9112 89
all 9113
imp 9114 89
imp 9115 89
all 9116
imp 9117 89
imp 9091 9118
imp 8558 9119
all 9120
spec 9121 5 2386
spec 9067 1 9122
mp 8460 9123 2386
mp 8275 9124 2386
mp 8355 9041 9125
mp 8321 2386 9126
intro 9127
gen 9128
mp 8277 8282 9129
intro 9130
dne 9131
mp 8264 2386 9132
intro 9133
gen 9134
mp 8209 8228 9135
intro 9136
dne 9137
intro 9138
intro 9139
gen 9140
gen 9141
intro 9142
intro 9143
intro 9144
gen 9145
gen 9146
gen 9147
mp 1824 8183 9148
intro 9149
= 368 463
imp 9151 89
all 9152
imp 9153 89
= 1344 1438
imp 9155 89
all 9156
imp 9157 89
= 59 7466
imp 9159 89
all 9160
imp 9161 89
imp 9162 1177
all 9163
imp 483 1177
all 9165
imp 9164 9166
imp 9158 9167
imp 285 1177
all 9169
imp 1179 9170
imp 6588 9171
all 9172
spec 1185 17 2386
spec 9173 69 9174
spec 9168 1 9175
= 69 69
spec 9152 5 2386
refl 69
law 9179
mp 9177 9178 9180
intro 9181
mp 9154 9176 9182
mp 1640 9183 2386
mp 1181 2386 9184
= 70 463
imp 9186 89
all 9187
imp 9188 89
= 368 1438
imp 9190 89
all 9191
imp 9192 89
imp 9164 1181
imp 9193 9194
imp 5172 89
imp 1179 9166
imp 9196 9197
all 9198
spec 1185 5 2386
spec 9199 69 9200
spec 9195 1 9201
= 2507 69
spec 9187 17 2386
= 1 463
spec 6401 5 6402
subst 9205 69 2507 9206 9180
mp 9203 9204 9207
intro 9208
mp 9189 9202 9209
mp 1640 9210 2386
mp 1179 9185 9211
intro 9212
intro 9213
mp 1644 2386 9214
imp 1638 289
imp 289 1638
imp 9217 89
imp 9216 9218
imp 398 4401
all 9220
imp 398 4488
all 9222
imp 9162 608
imp 608 9162
imp 9225 89
imp 9224 9226
imp 9227 89
imp 9223 9228
* 281 17
= 59 9230
imp 9231 89
all 9232
imp 9233 89
imp 9234 398
imp 398 9234
imp 9236 89
imp 9235 9237
imp 9238 89
imp 8873 9239
all 9240
spec 1633 127 2386
spec 9241 17 9242
spec 9229 1 9243
imp 289 4401
all 9245
= 70 127
imp 9247 89
all 9248
imp 9249 89
imp 1181 1179
imp 9250 9251
spec 1185 1 2386
spec 1184 5 9253
spec 9252 127 9254
mp 398 9255 2386
imp 9170 9223
spec 1190 127 2386
spec 9257 5 9258
mp 1826 9259 2386
mp 9246 9256 9260
mp 9221 9244 9261
mp 9216 2386 2386
intro 9263
intro 9264
mp 9219 9262 9265
intro 9266
dne 9267
mp 1638 9268 2386
mp 289 5146 9269
mp 398 9270 2386
intro 9271
intro 9272
gen 9273
intro 9274
mp 1179 2386 2386
intro 9276
intro 9277
mp 1642 2386 9278
intro 9279
dne 9280
mp 1179 9275 9281
intro 9282
mp 1181 2386 2386
intro 9284
intro 9285
mp 1642 2386 9286
intro 9287
dne 9288
mp 1181 9283 9289
intro 9290
mp 1643 9291 2386
intro 9292
mp 1645 9215 9293
intro 9294
gen 9295
gen 9296
gen 9297
mp 1651 9150 9298
intro 9299
imp 1579 398
imp 398 1579
imp 9302 89
imp 9301 9303
= 59 2231
imp 9305 89
all 9306
imp 9307 89
imp 9308 289
imp 289 9308
imp 9310 89
imp 9309 9311
imp 9312 89
imp 9221 9313
= 59 161
imp 9315 89
all 9316
imp 9317 89
imp 9318 608
imp 608 9318
imp 9320 89
imp 9319 9321
imp 9322 89
imp 1188 9323
all 9324
spec 1622 5 2386
spec 9325 17 9326
spec 9314 1 9327
mp 1625 9328 2386
mp 9301 2386 2386
intro 9330
intro 9331
mp 9304 9329 9332
intro 9333
dne 9334
subst 1167 69 2507 9206 2386
mp 1579 9335 9336
intro 9337
mp 1626 2386 9338
= 70 163
imp 9340 89
all 9341
imp 9342 89
imp 9250 9343
spec 379 1 2386
spec 378 5 9345
spec 9344 17 9346
mp 398 9347 2386
subst 1167 2507 69 9207 9348
intro 9349
mp 1627 9339 9350
intro 9351
intro 9352
gen 9353
gen 9354
gen 9355
mp 1634 9300 9356
intro 9357
* 17 51
spec 53 17 2386
= 59 163
imp 9361 89
all 9362
imp 9363 89
imp 289 1598
imp 398 9365
all 9366
imp 9367 89
imp 1594 9368
imp 9369 89
imp 9370 89
imp 97 9371
imp 9372 89
= 55 127
imp 9374 89
all 9375
imp 9376 89
imp 608 1598
imp 289 9378
all 9379
imp 9380 89
imp 9377 9381
imp 9382 89
imp 9383 89
imp 1594 9384
imp 9385 89
* 142 51
= 59 9387
imp 9388 89
all 9389
imp 9390 89
imp 1638 9391
imp 9318 9392
imp 9386 9393
= 55 142
imp 9395 89
all 9396
imp 9397 89
imp 483 1598
imp 608 9399
all 9400
imp 9401 89
imp 9398 9402
imp 9403 89
imp 9404 89
imp 9377 9405
imp 9406 89
= 59 9359
imp 9408 89
all 9409
imp 9410 89
imp 1574 9411
imp 1579 9412
imp 9407 9413
all 9414
imp 285 608
imp 483 9416
all 9417
imp 9418 89
imp 1551 9419
imp 9420 89
imp 9421 89
imp 1555 9422
imp 9423 89
imp 1569 1579
imp 1574 9425
imp 9424 9426
all 9427
all 9428
spec 1586 1 2386
spec 1585 5 9430
spec 9429 51 9431
spec 9415 17 9432
spec 9394 1 9433
spec 1609 1 2386
spec 1608 5 9435
mp 1188 9436 2386
mp 9373 9434 9437
= 3653 70
spec 9362 17 2386
subst 7415 70 3653 6403 7412
mp 9439 9440 9441
intro 9442
mp 9364 9438 9443
mp 1614 9444 2386
subst 1167 9359 17 9360 9445
intro 9446
mp 1615 2386 9447
= 70 1342
imp 9449 89
all 9450
imp 9451 89
imp 5128 9452
spec 378 17 9345
spec 9453 5 9454
mp 289 9455 2386
intro 9456
mp 1616 9448 9457
intro 9458
intro 9459
gen 9460
gen 9461
gen 9462
mp 1623 9358 9463
intro 9464
spec 97 5 2386
mp 1594 2386 9466
spec 97 1 2386
mp 97 2386 9468
spec 1589 1 2386
spec 1588 51 9470
mp 398 5147 2386
mp 290 9471 9472
intro 9473
intro 9474
gen 9475
mp 1601 9469 9476
intro 9477
mp 1604 9467 9478
intro 9479
intro 9480
gen 9481
gen 9482
mp 1610 9465 9483
intro 9484
spec 92 5 2386
subst 1171 5 1 2386 9486
intro 9487
gen 9488
gen 9489
mp 1590 9485 9490
intro 9491
imp 1241 89
= 59 3400
imp 9494 89
all 9495
imp 9496 89
= 59 2234
imp 9498 89
all 9499
imp 9500 89
* 142 629
= 59 9502
imp 9503 89
all 9504
imp 9505 89
= 59 3715
imp 9507 89
all 9508
imp 9509 89
imp 9510 398
imp 9506 9511
all 9512
imp 9513 89
imp 9501 9514
imp 9515 89
imp 9516 89
imp 9497 9517
imp 9518 89
imp 9519 89
all 9520
= 59 3391
imp 9522 89
all 9523
imp 9524 89
imp 9525 1261
all 9526
imp 9527 89
imp 398 9528
imp 9529 89
imp 9530 89
imp 9506 9531
imp 9532 89
imp 9533 89
all 9534
imp 9535 89
* 5 142
spec 1531 9537 2386
spec 9536 3656 9538
= 70 2231
imp 9540 89
all 9541
imp 9542 89
= 368 2234
imp 9544 89
all 9545
imp 9546 89
= 368 3400
imp 9548 89
all 9549
imp 9550 89
mp 9516 2386 2386
intro 9552
intro 9553
mp 9518 2386 9554
intro 9555
dne 9556
mp 9513 2386 2386
intro 9558
intro 9559
mp 9515 9557 9560
intro 9561
dne 9562
spec 9512 17 9563
= 1565 1565
spec 9549 479 2386
refl 1565
law 9567
mp 9565 9566 9568
intro 9569
mp 9551 9564 9570
= 1570 1570
spec 9545 142 2386
refl 1570
law 9574
mp 9572 9573 9575
intro 9576
mp 9547 9571 9577
= 368 2445
imp 9579 89
all 9580
imp 9581 89
= 70 2445
imp 9583 89
all 9584
imp 9585 89
= 1344 5
imp 9587 89
all 9588
imp 9589 89
imp 1171 9590
imp 1369 9591
imp 1167 3304
imp 6588 9593
all 9594
spec 1175 17 2386
spec 9595 5 9596
spec 9592 2231 9597
= 368 3715
imp 9599 89
all 9600
imp 9601 89
= 368 9502
imp 9603 89
all 9604
imp 9605 89
= 59 2223
imp 9607 89
all 9608
imp 9609 89
imp 9610 289
imp 9525 9611
= 70 3715
imp 9613 89
all 9614
imp 9615 89
all 9612
imp 9617 89
imp 9616 9618
= 70 9502
imp 9620 89
all 9621
imp 9622 89
imp 9619 89
imp 9624 89
imp 9623 9625
mp 9624 2386 2386
intro 9627
intro 9628
mp 9626 2386 9629
intro 9630
dne 9631
mp 9617 2386 2386
intro 9633
intro 9634
mp 9619 9632 9635
intro 9636
dne 9637
spec 9612 17 9638
mp 9606 9639 2386
mp 9602 9640 2386
mp 372 9598 9641
= 59 7830
imp 9643 89
all 9644
imp 9645 89
* 5183 1
= 9647 1309
imp 9648 89
all 9649
imp 9650 89
imp 1167 9651
* 9230 1
= 9653 2810
imp 9654 89
all 9655
imp 9656 89
imp 1167 9657
all 9658
spec 1540 127 2386
spec 9659 1 9660
spec 9652 142 9661
imp 979 285
imp 871 9663
= 1311 281
imp 9665 89
all 9666
imp 9667 89
all 9664
imp 9669 89
imp 9668 9670
= 1311 629
imp 9672 89
all 9673
imp 9674 89
imp 9671 89
imp 9676 89
imp 9675 9677
mp 9676 2386 2386
intro 9679
intro 9680
mp 9678 2386 9681
intro 9682
dne 9683
mp 9669 2386 2386
intro 9685
intro 9686
mp 9671 9684 9687
intro 9688
dne 9689
spec 9664 1 9690
* 1342 1
= 9692 9502
imp 9693 89
all 9694
imp 9695 89
imp 1491 89
= 142 0
imp 9698 89
imp 9651 1167
imp 9699 9700
= 479 0
imp 9702 89
imp 9657 1167
imp 9703 9704
all 9705
spec 1546 127 2386
spec 9706 1 9707
spec 9701 281 9708
mp 9697 9709 2386
= 1 1342
refl 368
law 9712
subst 9711 368 5 2386 9713
mp 9623 2386 2386
intro 9715
intro 9716
mp 9626 2386 9717
intro 9718
dne 9719
subst 9525 5 368 9714 9720
mp 9696 9710 9721
mp 979 9691 9722
= 9692 3715
imp 9724 89
all 9725
imp 9726 89
spec 9701 479 9708
mp 9697 9728 2386
mp 9616 2386 2386
intro 9730
intro 9731
mp 9619 9632 9732
intro 9733
dne 9734
subst 9610 5 368 9714 9735
mp 9727 9729 9736
mp 285 9723 9737
mp 483 9662 9738
subst 9646 368 5 2386 9739
mp 9586 9642 9740
mp 9582 2386 9741
intro 9742
gen 9743
mp 1170 9578 9744
intro 9745
dne 9746
mp 9543 2386 9747
intro 9748
gen 9749
mp 9521 9539 9750
intro 9751
dne 9752
mp 1579 2386 9753
intro 9754
= 1 1575
= 2519 0
subst 1242 5 0 2386 4567
spec 49 17 2386
subst 9757 0 5 9758 9759
refl 2507
law 9761
subst 9756 2507 0 9760 9762
spec 102 1 2386
subst 1167 0 2507 9763 9764
mp 1579 2386 9765
intro 9766
mp 9493 9755 9767
intro 9768
dne 9769
intro 9770
intro 9771
intro 9772
gen 9773
gen 9774
gen 9775
gen 9776
gen 9777
mp 1587 9492 9778
intro 9779
spec 370 1 2386
= 142 208
imp 9782 89
all 9783
spec 213 127 2386
mp 9697 9785 2386
= 163 17
* 163 208
= 9788 235
* 161 208
* 127 208
= 9790 9791
= 161 127
imp 9792 9793
* 2690 208
= 9795 236
= 2690 5
imp 9796 9797
all 9798
spec 244 163 2386
spec 9799 17 9800
spec 9794 1 9801
* 161 1
= 9803 368
* 161 479
= 9805 1
* 1438 5
* 7466 17
= 9808 1
* 1 479
= 1311 9810
spec 66 142 2386
spec 9811 17 9812
subst 9809 161 1570 9813 2386
* 5 2231
= 1 9808
* 2231 5
* 2445 17
= 9818 1
* 127 9537
* 142 1565
= 9821 1
* 3656 142
* 1570 1
* 17 1344
= 9824 9825
* 163 1
* 127 59
= 9827 9828
all 9829
spec 86 5 2386
spec 9830 127 9831
spec 9826 142 9832
* 163 142
= 9805 9810
refl 9834
law 9836
subst 9835 163 3656 6815 9837
= 1 9805
* 142 70
= 9803 9840
* 1309 1
* 479 59
= 9842 9843
all 9844
spec 86 127 2386
spec 9845 5 9846
spec 9841 142 9847
subst 9839 9834 9820 9848 9837
subst 9822 9834 9823 9838 9849
subst 9822 9823 9815 9833 9850
* 127 1342
* 142 5183
= 9853 1344
spec 9811 5 9812
refl 9852
law 9856
subst 9854 1342 9537 9855 9857
* 2445 1
* 142 1311
= 9859 9860
spec 9845 142 9846
spec 9861 5 9862
subst 9819 9852 9820 9858 9863
subst 9819 9820 9815 9851 9864
= 9808 3653
spec 9811 127 9812
refl 9807
law 9868
subst 9866 1438 2231 9867 9869
subst 9809 9817 9815 9865 9870
subst 9816 9807 9815 9871 9869
subst 9806 9823 9815 9833 9838
subst 9806 9815 9807 9872 9873
subst 9806 9807 1570 9814 9874
subst 9804 142 208 2386 9875
mp 9789 9802 9876
mp 9787 2386 9877
intro 9878
gen 9879
mp 9784 9786 9880
intro 9881
dne 9882
mp 1164 9781 9883
intro 9884
mp 372 2386 9885
intro 9886
gen 9887
mp 1536 2386 9888
intro 9889
dne 9890
intro 9891
intro 9892
gen 9893
gen 9894
gen 9895
mp 1547 9780 9896
intro 9897
* 1438 1
= 9899 161
imp 9900 89
all 9901
imp 9902 89
spec 9901 1 2386
= 9807 1
* 127 70
* 142 163
= 9907 1344
refl 9906
law 9909
subst 9908 70 5 2386 9910
* 1 1575
= 1 9907
= 9907 1
* 127 3653
* 142 3656
= 9916 1
* 1 463
* 5 1438
= 9919 59
spec 6813 17 6814
refl 9918
law 9922
subst 9920 463 1575 9921 9923
* 2519 17
* 9537 1
* 5 1344
= 9926 9927
spec 86 1 2386
spec 85 127 9929
spec 9928 17 9930
* 368 17
* 1342 127
= 9933 2519
spec 6813 1 6814
refl 9932
law 9936
subst 9934 368 2519 9935 9937
= 1 9933
* 142 59
= 9692 9940
spec 9845 1 9846
spec 9941 17 9942
subst 9939 9932 9915 9943 9937
subst 9917 9932 9925 9938 9944
subst 9917 9925 9918 9931 9945
subst 9917 9918 9912 9924 9946
subst 9908 70 3653 6403 9910
subst 9914 9915 9912 9947 9948
subst 9913 9906 9912 9949 9910
* 1575 1
= 9817 1
* 17 2519
= 9820 1
* 3653 127
* 3656 1
* 5 368
= 9956 9957
spec 85 17 9929
spec 9958 127 9959
* 70 127
= 9834 6812
refl 9961
law 9963
subst 9962 70 3653 6403 9964
= 1 9834
all 9941
spec 86 17 2386
spec 9967 1 9968
spec 9829 127 9969
subst 9966 9961 9953 9970 9964
subst 9954 9961 9955 9965 9971
subst 9954 9955 9912 9960 9972
* 17 368
= 9852 368
refl 9974
law 9976
subst 9975 368 2519 9935 9977
* 2231 1
* 127 1344
= 9979 9980
spec 9967 127 9968
spec 9981 1 9982
subst 9952 9974 9953 9978 9983
subst 9952 9953 9912 9973 9984
= 9807 64
refl 1533
law 9987
subst 9986 463 1575 9921 9988
subst 9905 9951 9912 9985 9989
subst 9905 9912 9906 9950 9990
subst 9905 9906 163 9911 9991
mp 1534 9904 9992
intro 9993
mp 9903 2386 9994
intro 9995
gen 9996
mp 1166 2386 9997
intro 9998
dne 9999
intro 10000
gen 10001
gen 10002
gen 10003
mp 1541 9898 10004
intro 10005
= 25 17
imp 10007 89
all 10008
imp 10009 89
= 128 127
imp 10011 89
all 10012
imp 10013 89
imp 483 1261
all 10015
imp 10016 89
imp 398 10017
imp 10018 89
imp 10019 89
imp 608 10020
imp 10021 89
imp 10022 89
all 10023
imp 10024 89
imp 10014 10025
= 25 142
imp 10027 89
all 10028
imp 10029 89
imp 10030 1526
all 10031
spec 1529 5 2386
spec 10032 5 10033
spec 10026 1 10034
spec 107 5 2386
mp 10010 10035 10036
gen 10037
gen 10038
mp 1532 10006 10039
intro 10040
= 25 413
imp 10042 89
all 10043
imp 10044 89
imp 10045 1526
all 10046
all 10047
imp 1529 10048
all 10049
= 25 0
imp 10051 89
all 10052
imp 10053 89
imp 10054 1526
all 10055
all 10056
ind 1529
imp 289 1197
all 10059
imp 10060 89
imp 92 10061
imp 10062 89
imp 10063 89
imp 398 10064
imp 10065 89
spec 1524 1 2386
= 70 17
imp 10068 89
all 10069
imp 10070 89
imp 289 289
imp 398 10072
all 10073
imp 10074 89
imp 10071 10075
imp 10076 89
imp 10077 89
imp 1167 10078
imp 10079 89
spec 1195 5 2386
mp 10054 10081 2386
subst 1242 5 0 10082 4567
spec 1205 1 2386
subst 10080 0 5 10083 10084
mp 10066 10067 10085
intro 10086
intro 10087
gen 10088
gen 10089
mp 10057 10058 10090
imp 1221 1153
= 1224 17
imp 10093 89
all 10094
imp 10095 89
imp 10096 89
imp 534 10097
imp 10098 89
imp 604 10099
imp 10100 89
imp 10092 10101
imp 10102 89
imp 10103 89
all 10104
spec 1259 1 2386
spec 1258 5 10106
imp 1517 89
all 10108
imp 10109 89
imp 1395 89
all 10111
= 25 479
imp 10113 89
all 10114
imp 10115 89
imp 10116 1526
= 25 281
imp 10118 89
all 10119
imp 10120 89
imp 10121 1526
all 10122
spec 10123 1 2386
spec 10117 17 10124
= 7 671
imp 10126 89
all 10127
imp 10128 89
spec 382 1 2386
spec 381 127 10130
= 128 671
imp 10132 89
all 10133
imp 10134 89
imp 745 201
imp 1497 10136
spec 7322 17 7323
spec 10137 413 10138
mp 10100 2386 2386
intro 10140
intro 10141
mp 10102 2386 10142
intro 10143
dne 10144
imp 5468 89
= 2 127
imp 10147 89
all 10148
imp 10149 89
spec 7388 17 7389
spec 112 17 2386
mp 10150 10151 10152
subst 206 0 17 2386 7394
mp 1221 2386 10154
intro 10155
mp 10146 10153 10156
mp 604 10145 10157
mp 534 2386 2386
intro 10159
intro 10160
mp 10098 10158 10161
intro 10162
dne 10163
mp 534 10139 10164
mp 10135 10165 2386
mp 10129 10131 10166
mp 478 10125 10167
imp 285 1379
all 10169
imp 10170 89
imp 608 10171
imp 10172 89
imp 10173 89
imp 483 10174
imp 10175 89
imp 10176 89
all 10177
imp 10178 89
spec 10177 1 2386
= 17 127
imp 9698 10181
= 246 479
imp 10183 89
all 10184
imp 10185 89
+ 1311 127
= 10187 142
imp 10188 89
all 10189
imp 10190 89
imp 10191 89
imp 1437 10192
imp 10193 89
imp 10186 10194
imp 10195 89
imp 10182 10196
imp 10197 89
imp 285 398
imp 608 10199
all 10200
imp 10201 89
imp 483 10202
imp 10203 89
imp 10204 89
imp 289 10205
imp 10206 89
imp 10207 10176
imp 10198 10208
= 5 142
imp 9702 10210
= 246 281
imp 10212 89
all 10213
imp 10214 89
+ 2649 17
= 10216 479
imp 10217 89
all 10218
imp 10219 89
imp 10220 89
imp 793 10221
imp 10222 89
imp 10215 10223
imp 10224 89
imp 10211 10225
imp 10226 89
imp 979 398
imp 289 10228
all 10229
imp 10230 89
imp 285 10231
imp 10232 89
imp 10233 89
imp 398 10234
imp 10235 89
imp 979 10199
all 10237
imp 10238 89
imp 483 10239
imp 10240 89
imp 10241 89
imp 285 10242
imp 10243 89
imp 10236 10244
imp 10227 10245
all 10246
= 281 0
imp 10248 1492
= 246 629
imp 10250 89
all 10251
imp 10252 89
+ 2707 17
= 10254 127
imp 10255 89
all 10256
imp 10257 89
imp 10258 89
imp 1022 10259
imp 10260 89
imp 10253 10261
imp 10262 89
imp 10249 10263
imp 10264 89
imp 871 398
imp 289 10266
all 10267
imp 10268 89
imp 979 10269
imp 10270 89
imp 10271 89
imp 398 10272
imp 10273 89
imp 871 1270
all 10275
imp 10276 89
imp 289 10277
imp 10278 89
imp 10279 89
imp 979 10280
imp 10281 89
imp 10274 10282
imp 10265 10283
all 10284
all 10285
spec 1522 127 2386
spec 10286 17 10287
spec 10247 5 10288
spec 10209 1 10289
mp 1509 10290 2386
mp 1395 10291 2386
mp 1517 10180 10292
intro 10293
mp 10179 2386 10294
intro 10295
gen 10296
mp 10112 10168 10297
intro 10298
dne 10299
mp 10110 2386 10300
intro 10301
gen 10302
mp 10105 10107 10303
intro 10304
dne 10305
mp 1526 2386 10306
intro 10307
subst 10080 0 5 9758 10084
mp 10066 10067 10309
intro 10310
mp 1526 2386 10311
intro 10312
mp 9493 10308 10313
intro 10314
dne 10315
intro 10316
gen 10317
gen 10318
intro 10319
gen 10320
mp 10050 10091 10321
mp 1530 10041 10322
intro 10323
imp 483 10199
all 10325
imp 10326 89
imp 483 10327
imp 10328 89
imp 10329 89
imp 608 10330
imp 10331 89
imp 10332 10176
imp 285 1261
all 10334
imp 10335 89
imp 398 10336
imp 10337 89
imp 10338 89
imp 483 10339
imp 10340 89
imp 289 10199
all 10342
imp 10343 89
imp 483 10344
imp 10345 89
imp 10346 89
imp 398 10347
imp 10348 89
imp 10341 10349
all 10350
spec 1281 17 2386
spec 10351 127 10352
spec 10333 1 10353
+ 142 1311
= 1320 10355
imp 10356 89
all 10357
imp 10358 89
imp 10359 89
all 10360
imp 10361 89
+ 142 2810
+ 479 2649
= 10363 10364
imp 10365 89
all 10366
imp 10367 89
imp 10368 89
all 10369
imp 10370 89
imp 10207 10332
imp 10371 10372
+ 479 2886
+ 127 2707
= 10374 10375
imp 10376 89
all 10377
imp 10378 89
imp 10379 89
all 10380
imp 10381 89
imp 483 10228
all 10383
imp 10384 89
imp 285 10385
imp 10386 89
imp 10387 89
imp 608 10388
imp 10389 89
imp 10390 10236
imp 10382 10391
all 10392
* 800 5
+ 142 10394
+ 127 2828
= 10395 10396
imp 10397 89
all 10398
imp 10399 89
imp 10400 89
all 10401
imp 10402 89
imp 608 10266
all 10404
imp 10405 89
imp 979 10406
imp 10407 89
imp 10408 89
imp 289 10409
imp 10410 89
imp 10411 10274
imp 10403 10412
all 10413
all 10414
spec 1400 127 2386
spec 10415 5 10416
spec 10393 17 10417
spec 10373 1 10418
imp 9698 1222
+ 1311 5
= 10421 142
imp 10422 89
all 10423
imp 10424 89
imp 10425 89
imp 1447 10426
imp 10427 89
imp 10186 10428
imp 10429 89
imp 10420 10430
imp 10431 89
+ 17 2810
= 10433 10364
imp 10434 89
all 10435
imp 10436 89
imp 10437 89
all 10438
imp 10439 89
imp 10432 10440
imp 1241 2271
= 1244 479
imp 10443 89
all 10444
imp 10445 89
imp 10446 89
imp 494 10447
imp 10448 89
imp 355 10449
imp 10450 89
imp 10442 10451
imp 10452 89
+ 281 368
= 1297 10454
imp 10455 89
all 10456
imp 10457 89
imp 10458 89
all 10459
imp 10460 89
imp 10453 10461
all 10462
spec 1489 17 2386
spec 10463 127 10464
spec 10441 5 10465
mp 1509 10466 2386
mp 10362 10419 10467
mp 1395 10468 2386
mp 1387 10354 10469
intro 10470
intro 10471
gen 10472
gen 10473
gen 10474
gen 10475
mp 1523 10324 10476
intro 10477
imp 1221 206
= 7347 142
imp 10480 89
imp 1406 10481
imp 10482 89
imp 10483 89
all 10484
imp 10485 89
imp 604 10486
imp 10487 89
imp 10479 10488
imp 10489 89
imp 10490 89
all 10491
= 1207 479
imp 10493 89
imp 534 10494
imp 10495 89
imp 10496 89
all 10497
imp 10498 89
imp 355 10499
imp 10500 89
imp 1424 10501
imp 10502 89
imp 10503 89
all 10504
imp 10505 89
spec 1432 17 2386
spec 10506 5 10507
+ 479 1344
= 1343 10509
imp 10510 89
all 10511
imp 10512 89
imp 10513 89
all 10514
imp 10515 89
spec 10514 1 2386
+ 5 70
+ 127 5410
= 10518 10519
spec 1481 0 2386
= 1297 1
+ 163 17
= 10523 1
* 127 0
+ 142 10525
= 1 10526
= 10526 1
add0 127
law 10529
= 10526 143
refl 10519
law 10532
subst 10531 5410 0 7409 10533
subst 10528 4201 127 10530 10534
subst 10527 10519 127 10535 10533
= 5 127
imp 1221 10537
+ 368 17
= 10539 142
imp 10540 89
all 10541
imp 10542 89
imp 10543 89
imp 850 10544
imp 10545 89
imp 604 10546
imp 10547 89
imp 10538 10548
imp 10549 89
imp 1491 1241
= 162 479
imp 10552 89
imp 1447 10553
imp 10554 89
imp 10555 89
all 10556
imp 10557 89
imp 474 10558
imp 10559 89
imp 10551 10560
imp 10561 89
imp 1491 2271
+ 1344 5
= 10564 479
imp 10565 89
all 10566
imp 10567 89
imp 10568 89
imp 1406 10569
imp 10570 89
imp 474 10571
imp 10572 89
imp 10563 10573
imp 10574 89
imp 10575 10480
imp 10562 10576
imp 9698 1241
+ 5183 1
= 10579 281
imp 10580 89
imp 5983 10581
imp 10582 89
imp 10583 89
all 10584
imp 10585 89
imp 10186 10586
imp 10587 89
imp 10578 10588
imp 10589 89
imp 9698 2522
= 10421 281
imp 10592 89
all 10593
imp 10594 89
imp 10595 89
imp 1447 10596
imp 10597 89
imp 10186 10598
imp 10599 89
imp 10591 10600
imp 10601 89
imp 10602 1449
imp 10590 10603
all 10604
= 1407 629
imp 10606 89
imp 1406 10607
imp 10608 89
imp 10609 89
all 10610
imp 10611 89
imp 604 10612
imp 10613 89
imp 1402 10614
imp 10615 89
imp 1221 2642
= 1224 629
imp 10618 89
all 10619
imp 10620 89
imp 10621 89
imp 534 10622
imp 10623 89
imp 604 10624
imp 10625 89
imp 10617 10626
imp 10627 89
= 1207 281
imp 10628 10629
imp 10616 10630
all 10631
all 10632
spec 1477 127 2386
spec 10633 17 10634
spec 10605 1 10635
spec 10577 5 10636
mp 10490 10637 2386
mp 10550 10638 2386
subst 10524 127 10519 10536 10639
+ 3653 5
= 1 10523
= 10523 42
refl 1244
law 10644
subst 10643 70 3653 6403 10645
subst 10642 1244 10641 10646 10645
+ 5 3653
spec 2566 3653 2567
= 1297 25
refl 10518
law 10651
subst 10650 70 3653 6403 10652
subst 10522 10648 10641 10649 10653
subst 10522 10641 1244 10647 10654
subst 10522 1244 10519 10640 10655
mp 10520 10521 10656
intro 10657
mp 1483 10517 10658
intro 10659
mp 10516 2386 10660
intro 10661
gen 10662
mp 10492 10508 10663
intro 10664
dne 10665
intro 10666
gen 10667
gen 10668
gen 10669
mp 1490 10478 10670
intro 10671
imp 1491 1221
+ 1438 1
= 10674 479
imp 10675 89
imp 1447 10676
imp 10677 89
imp 10678 89
all 10679
imp 10680 89
imp 474 10681
imp 10682 89
imp 10673 10683
imp 10684 89
imp 10575 1411
imp 10685 10686
imp 474 10687
imp 10602 1452
imp 10590 10689
imp 10186 10690
all 10691
imp 10629 89
imp 534 10693
imp 10694 89
imp 10628 10695
imp 10616 10696
imp 604 10697
all 10698
all 10699
spec 1471 127 2386
spec 10700 17 10701
spec 10692 5 10702
spec 10688 1 10703
mp 604 10704 10157
mp 1418 10705 2386
mp 1235 10706 2386
mp 1208 2386 2386
intro 10708
intro 10709
mp 1210 10707 10710
intro 10711
dne 10712
mp 1208 2386 10713
intro 10714
= 556 1
mp 1223 2386 2386
intro 10717
intro 10718
mp 1234 2386 10719
intro 10720
dne 10721
mp 1221 10722 2386
= 556 13
= 463 1
= 463 3653
subst 10726 17 0 2386 9180
subst 10725 3593 0 3596 10727
refl 1207
law 10729
subst 10724 69 0 10728 10730
subst 10716 2 1 5452 10731
subst 10716 1 127 10723 10732
mp 1208 2386 10733
intro 10734
mp 1542 10715 10735
intro 10736
dne 10737
intro 10738
intro 10739
gen 10740
gen 10741
gen 10742
gen 10743
mp 1478 10672 10744
intro 10745
mp 1415 2386 2386
intro 10747
intro 10748
mp 1417 2386 10749
intro 10750
dne 10751
mp 604 10752 2386
= 556 142
imp 10754 89
imp 1497 10755
imp 10756 89
= 1498 479
imp 10758 89
all 10759
imp 10760 89
imp 10761 89
imp 1497 10762
imp 10763 89
imp 1437 10759
imp 10765 89
+ 7466 1
= 10767 281
imp 10768 89
imp 5983 10769
imp 10770 89
= 127 1
imp 1492 89
imp 10772 10773
+ 1438 5
= 10775 479
imp 10776 89
imp 622 10777
imp 10778 89
= 775 281
imp 10780 89
all 10781
imp 10782 89
+ 7466 17
= 10784 281
imp 10785 89
imp 10783 10786
imp 10787 89
+ 1309 1
= 10789 281
imp 10790 89
imp 5983 10791
imp 10792 89
= 142 5
imp 10794 1455
imp 10795 89
imp 10793 10796
imp 10788 10797
= 672 629
imp 10799 89
all 10800
imp 10801 89
+ 2315 127
= 10803 629
imp 10804 89
imp 10802 10805
imp 10806 89
+ 2810 1
= 10808 629
imp 10809 89
imp 6095 10810
imp 10811 89
= 479 5
imp 10772 89
imp 10813 10814
imp 10815 89
imp 10812 10816
imp 10807 10817
all 10818
= 775 800
imp 10820 89
all 10821
imp 10822 89
+ 2395 17
= 10824 800
imp 10825 89
imp 10823 10826
imp 10827 89
= 7 800
imp 10829 89
all 10830
imp 10831 89
+ 2886 1
= 10833 800
imp 10834 89
imp 10832 10835
imp 10836 89
= 281 5
imp 10838 1455
imp 10839 89
imp 10837 10840
imp 10828 10841
all 10842
all 10843
= 775 833
imp 10845 89
all 10846
imp 10847 89
* 800 127
+ 10849 17
= 10850 833
imp 10851 89
imp 10848 10852
imp 10853 89
= 7 833
imp 10855 89
all 10856
imp 10857 89
+ 10394 1
= 10859 833
imp 10860 89
imp 10858 10861
imp 10862 89
imp 10863 1457
imp 10854 10864
all 10865
all 10866
all 10867
= 1439 1671
imp 10869 89
imp 1437 10870
imp 10871 89
= 1448 1671
imp 10873 89
imp 1447 10874
imp 10875 89
imp 10876 1457
imp 10872 10877
all 10878
all 10879
all 10880
all 10881
spec 1464 479 2386
spec 10882 142 10883
spec 10868 127 10884
spec 10844 5 10885
spec 10819 1 10886
spec 10798 17 10887
mp 10779 10888 2386
mp 10766 10889 2386
mp 1492 2386 2386
intro 10891
intro 10892
mp 10774 10890 10893
intro 10894
dne 10895
subst 10771 5 17 10896 2386
intro 10897
mp 1437 2386 2386
mp 10758 10899 2386
intro 10900
mp 10766 10898 10901
mp 1443 2386 10902
intro 10903
gen 10904
mp 10760 2386 10905
intro 10906
dne 10907
intro 10908
mp 10761 2386 2386
intro 10910
intro 10911
mp 10763 2386 10912
intro 10913
dne 10914
mp 10761 10909 10915
intro 10916
mp 1497 2386 2386
intro 10918
intro 10919
mp 10763 2386 10920
intro 10921
dne 10922
mp 1497 10917 10923
intro 10924
imp 1491 10210
imp 474 10764
imp 10927 89
imp 10926 10928
mp 10927 2386 2386
intro 10930
intro 10931
mp 10929 2386 10932
intro 10933
dne 10934
mp 474 10935 2386
mp 10764 10925 10936
intro 10937
mp 1408 2386 2386
intro 10939
intro 10940
mp 1410 2386 10941
intro 10942
dne 10943
mp 1408 10938 10944
intro 10945
mp 1406 2386 2386
intro 10947
intro 10948
mp 1410 2386 10949
intro 10950
dne 10951
mp 1406 10946 10952
intro 10953
mp 1411 10954 2386
mp 10757 2386 10955
intro 10956
gen 10957
mp 1413 10753 10958
intro 10959
dne 10960
intro 10961
intro 10962
intro 10963
gen 10964
gen 10965
gen 10966
gen 10967
mp 1472 10746 10968
intro 10969
= 479 208
imp 10971 89
all 10972
spec 452 142 2386
= 246 413
imp 10975 89
all 10976
imp 10977 89
= 246 671
imp 10979 89
all 10980
imp 10981 89
= 672 5
imp 10983 89
all 10984
imp 10985 89
imp 10986 359
imp 10982 10987
spec 5485 183 5486
spec 10988 142 10989
imp 112 350
spec 190 0 2386
spec 10991 17 10992
mp 10150 10993 10152
mp 10978 10990 10994
intro 10899
intro 10996
mp 1442 2386 10997
intro 10998
dne 10999
mp 1437 10995 11000
mp 10186 10974 11001
= 142 17
imp 1453 89
imp 11003 11004
imp 11005 89
= 672 6
imp 11007 89
all 11008
imp 11009 89
* 208 142
+ 11011 127
= 11012 281
imp 11013 89
imp 11010 11014
imp 11015 89
+ 3655 5
= 11017 281
imp 11018 89
imp 188 11019
imp 11020 89
= 128 479
imp 11022 89
all 11023
imp 11024 89
= 4612 127
imp 11026 89
all 11027
imp 11028 89
= 8 281
imp 11030 89
all 11031
imp 11032 89
= 479 1
imp 11033 11034
imp 7196 11035
spec 229 142 2386
spec 11036 17 11037
= 775 183
imp 11039 89
all 11040
imp 11041 89
+ 3660 17
= 11043 629
+ 58 142
= 11045 629
imp 11046 478
imp 11044 11047
imp 11042 11048
= 672 413
imp 11050 89
all 11051
imp 11052 89
* 183 5
+ 11054 127
= 11055 800
* 183 1
+ 11057 479
= 11058 800
imp 11059 219
imp 11056 11060
imp 11053 11061
all 11062
= 2598 671
imp 11064 89
all 11065
imp 11066 89
+ 3566 142
= 11068 833
= 697 833
imp 11070 219
imp 11069 11071
imp 11067 11072
all 11073
all 11074
= 679 1671
= 682 1671
imp 11077 219
imp 11076 11078
imp 677 11079
all 11080
all 11081
all 11082
= 679 1831
= 682 1831
imp 11085 219
imp 11084 11086
imp 677 11087
all 11088
all 11089
all 11090
all 11091
spec 691 281 2386
spec 11092 1 11093
spec 11083 5 11094
spec 11075 127 11095
spec 11063 17 11096
spec 11049 142 11097
mp 188 11098 2386
mp 11018 11099 2386
mp 11013 11100 2386
mp 11029 11038 11101
= 2598 183
imp 11103 89
all 11104
imp 11105 89
* 6 479
+ 11107 142
= 11108 629
+ 58 17
= 11110 629
imp 11111 11033
imp 11109 11112
imp 11106 11113
= 2662 413
imp 11115 89
all 11116
imp 11117 89
+ 11054 479
= 11119 800
+ 11057 127
= 11121 800
imp 11122 219
imp 11120 11123
imp 11118 11124
all 11125
+ 1115 1
= 11127 671
imp 11128 89
all 11129
imp 11130 89
+ 3566 281
= 11132 833
imp 11133 11071
imp 11131 11134
all 11135
all 11136
spec 11083 127 11094
spec 11137 5 11138
spec 11126 142 11139
spec 11114 17 11140
mp 11010 11141 2386
mp 11013 11142 2386
mp 11018 11143 2386
mp 11025 11102 11144
mp 11003 2386 11145
+ 11011 5
= 11012 11147
= 4927 42
imp 11149 11003
= 4613 13
imp 11151 10813
all 11152
spec 46 127 2386
spec 11153 5 11154
spec 11150 11011 11155
= 11108 1
= 629 1
= 11043 11110
subst 2522 142 17 11145 2528
refl 11017
law 11161
subst 11159 17 142 11160 11162
= 1 11043
subst 11164 11017 281 2386 11162
subst 11158 11017 11147 11163 11165
subst 11157 281 11147 11166 2386
mp 11148 11156 11167
mp 1453 11146 11168
intro 11169
intro 11170
mp 11018 2386 2386
intro 11172
intro 11173
mp 11020 2386 11174
intro 11175
dne 11176
mp 11018 11171 11177
intro 11178
mp 188 2386 2386
intro 11180
intro 11181
mp 11020 2386 11182
intro 11183
dne 11184
mp 188 11179 11185
intro 11186
+ 2519 17
= 11188 629
imp 11189 89
imp 7319 11190
imp 11191 89
subst 11192 479 208 2386 2386
mp 11021 11187 11193
intro 11194
mp 11013 2386 2386
intro 11196
intro 11197
mp 11015 2386 11198
intro 11199
dne 11200
mp 11013 11195 11201
intro 11202
mp 11010 2386 2386
intro 11204
intro 11205
mp 11015 2386 11206
intro 11207
dne 11208
mp 11010 11203 11209
intro 11210
= 2598 5
imp 11212 89
all 11213
imp 11214 89
+ 9810 142
= 11216 629
imp 11217 89
imp 11215 11218
imp 11219 89
subst 11220 479 208 2386 2386
mp 11016 11211 11221
mp 11006 2386 11222
intro 11223
gen 11224
mp 10973 11002 11225
intro 11226
dne 11227
intro 11228
intro 11229
gen 11230
gen 11231
gen 11232
gen 11233
gen 11234
gen 11235
mp 1465 10970 11236
intro 11237
= 1207 142
imp 11239 89
imp 534 11240
imp 11241 89
imp 11242 89
all 11243
imp 11244 89
imp 11245 89
all 11246
imp 11247 89
imp 359 11248
spec 1219 5 2386
spec 11249 1 11250
mp 359 11251 7398
imp 10492 89
imp 1491 206
imp 1452 89
all 11255
imp 11256 89
imp 474 11257
imp 11258 89
imp 11254 11259
imp 11260 89
imp 11261 89
all 11262
imp 11263 89
spec 11262 5 2386
imp 1411 10685
imp 1452 10590
all 11267
imp 10695 10616
all 11269
all 11270
spec 1422 127 2386
spec 11271 17 11272
spec 11268 5 11273
spec 11266 1 11274
mp 1211 11275 2386
mp 1418 11265 11276
intro 11277
mp 11264 2386 11278
intro 11279
gen 11280
mp 1213 2386 11281
intro 11282
dne 11283
mp 11253 2386 11284
intro 11285
gen 11286
mp 1216 11252 11287
intro 11288
dne 11289
mp 1431 2386 11290
intro 11291
= 0 0
imp 206 11293
+ 5409 1
= 11295 17
imp 11296 89
imp 494 11297
imp 11298 89
imp 11299 89
all 11300
imp 11301 89
imp 359 11302
imp 11303 89
imp 11294 11304
imp 11305 89
spec 1429 0 2386
intro 7394
mp 11294 2386 11308
spec 5470 1 5471
mp 359 11310 2386
refl 1
law 11312
subst 1153 1 0 2386 11313
mp 4126 11311 11314
intro 11315
dne 11316
intro 11317
mp 11303 11309 11318
intro 11319
mp 11306 11307 11320
intro 11321
mp 1431 2386 11322
intro 11323
mp 207 11292 11324
intro 11325
dne 11326
gen 11327
gen 11328
mp 1433 11238 11329
intro 11330
= 246 183
imp 11332 89
all 11333
imp 11334 89
imp 201 359
imp 11335 11336
spec 5485 208 5486
spec 11337 17 11338
spec 10991 1 10992
mp 112 11340 7391
mp 350 11339 11341
mp 1210 2386 10161
intro 11343
dne 11344
mp 534 11342 11345
mp 604 5472 11346
mp 5468 11347 5501
intro 11348
dne 11349
intro 11350
mp 1402 2386 11351
spec 1412 1 2386
mp 1211 11353 2386
intro 11354
intro 11355
mp 1415 11352 11356
intro 11357
intro 11358
gen 11359
gen 11360
gen 11361
gen 11362
mp 1423 11331 11363
intro 11364
+ 127 69
+ 0 70
= 11366 11367
imp 11368 89
all 11369
imp 11370 89
imp 11371 89
all 11372
imp 11373 89
spec 1307 1 2386
spec 1306 5 11375
+ 142 69
= 11377 11367
imp 11378 89
all 11379
imp 11380 89
imp 11381 89
all 11382
imp 11383 89
+ 142 70
= 11366 11385
imp 11386 89
all 11387
imp 11388 89
imp 11389 89
all 11390
imp 11391 89
+ 142 163
+ 479 368
= 11393 11394
imp 11395 89
all 11396
imp 11397 89
imp 11398 89
all 11399
imp 11400 89
+ 479 163
+ 17 368
= 11402 11403
imp 11404 89
all 11405
imp 11406 89
imp 11407 89
all 11408
imp 11409 89
= 11393 11403
imp 11411 89
all 11412
imp 11413 89
imp 11414 89
all 11415
imp 11416 89
imp 11410 11417
imp 11401 11418
+ 479 1342
= 11420 1354
imp 11421 89
all 11422
imp 11423 89
imp 11424 89
all 11425
imp 11426 89
= 11420 1345
imp 11428 89
all 11429
imp 11430 89
imp 11431 89
all 11432
imp 11433 89
imp 1352 11434
imp 11427 11435
all 11436
spec 1340 1 2386
spec 1339 5 11438
spec 11437 17 11439
spec 11419 0 11440
+ 127 70
= 11377 11442
imp 11443 89
all 11444
imp 11445 89
imp 11446 89
all 11447
imp 11448 89
= 1297 11394
imp 11450 89
all 11451
imp 11452 89
imp 11453 89
all 11454
imp 11455 89
imp 11410 11456
spec 1364 1 2386
spec 1363 17 11458
spec 11457 5 11459
= 70 479
imp 11461 89
all 11462
imp 11463 89
+ 479 2810
+ 17 2649
= 11465 11466
imp 11467 89
all 11468
imp 11469 89
imp 11470 89
all 11471
imp 11472 89
imp 11473 11410
imp 11464 11474
= 368 281
imp 11476 89
all 11477
imp 11478 89
+ 127 2886
+ 17 2707
= 11480 11481
imp 11482 89
all 11483
imp 11484 89
imp 11485 89
all 11486
imp 11487 89
imp 11488 1352
imp 11479 11489
all 11490
spec 1374 1 2386
spec 1373 127 11492
spec 11491 17 11493
spec 11475 5 11494
mp 1384 2386 2386
intro 11496
intro 11497
mp 1386 2386 11498
intro 11499
dne 11500
mp 608 2386 2386
intro 11502
intro 11503
mp 1383 11501 11504
intro 11505
dne 11506
mp 608 11495 11507
mp 1319 11508 2386
mp 11449 11460 11509
mp 11392 11441 11510
spec 1377 1 2386
spec 1376 17 11512
mp 289 2386 2386
intro 11514
intro 11515
mp 1386 2386 11516
intro 11517
dne 11518
mp 289 11513 11519
mp 11384 11511 11520
mp 11374 11376 11521
mp 398 2386 11522
mp 608 2386 11507
imp 285 289
imp 483 11525
all 11526
imp 11527 89
imp 11464 11528
imp 11529 89
imp 11530 89
imp 5128 11531
mp 11530 2386 2386
intro 11533
intro 11534
mp 11532 2386 11535
intro 11536
dne 11537
mp 11527 2386 2386
intro 11539
intro 11540
mp 11529 11538 11541
intro 11542
dne 11543
spec 11526 1 11544
+ 479 69
= 11546 11367
imp 11547 89
all 11548
imp 11549 89
imp 11550 89
all 11551
imp 11552 89
spec 1306 127 11375
= 11546 11385
imp 11555 89
all 11556
imp 11557 89
imp 11558 89
all 11559
imp 11560 89
+ 281 163
= 11562 11394
imp 11563 89
all 11564
imp 11565 89
imp 11566 89
all 11567
imp 11568 89
= 11562 11403
imp 11570 89
all 11571
imp 11572 89
imp 11573 89
all 11574
imp 11575 89
imp 11410 11576
imp 11569 11577
+ 629 1342
= 11579 1354
imp 11580 89
all 11581
imp 11582 89
imp 11583 89
all 11584
imp 11585 89
= 11579 1345
imp 11587 89
all 11588
imp 11589 89
imp 11590 89
all 11591
imp 11592 89
imp 1352 11593
imp 11586 11594
all 11595
spec 1339 127 11438
spec 11596 17 11597
spec 11578 0 11598
+ 479 70
= 11377 11600
imp 11601 89
all 11602
imp 11603 89
imp 11604 89
all 11605
imp 11606 89
spec 11457 127 11459
= 70 281
imp 11609 89
all 11610
imp 11611 89
= 10374 11481
imp 11613 89
all 11614
imp 11615 89
imp 11616 89
all 11617
imp 11618 89
imp 11619 11410
imp 11612 11620
= 368 629
imp 11622 89
all 11623
imp 11624 89
+ 127 10394
+ 17 2828
= 11626 11627
imp 11628 89
all 11629
imp 11630 89
imp 11631 89
all 11632
imp 11633 89
imp 11634 1352
imp 11625 11635
all 11636
spec 1373 142 11492
spec 11637 17 11638
spec 11621 127 11639
mp 483 11640 2386
+ 142 2649
= 11465 11642
imp 11643 89
all 11644
imp 11645 89
imp 11646 89
all 11647
imp 11648 89
+ 281 2886
= 11650 11481
imp 11651 89
all 11652
imp 11653 89
imp 11654 89
all 11655
imp 11656 89
+ 17 2886
+ 281 2707
= 11658 11659
imp 11660 89
all 11661
imp 11662 89
imp 11663 89
all 11664
imp 11665 89
imp 11657 11666
+ 17 10394
= 11668 10396
imp 11669 89
all 11670
imp 11671 89
imp 11672 89
all 11673
imp 11674 89
imp 11634 11675
all 11676
spec 1364 142 2386
spec 11677 127 11678
spec 11667 17 11679
mp 11649 11680 2386
mp 10371 11641 11681
mp 11607 11608 11682
mp 11561 11599 11683
mp 289 11513 2386
mp 11384 11684 11685
mp 11553 11554 11686
mp 608 11545 11687
mp 483 11688 2386
intro 11689
intro 11690
gen 11691
mp 1389 11524 11692
intro 11693
mp 1392 11523 11694
intro 11695
intro 11696
intro 11697
gen 11698
gen 11699
gen 11700
gen 11701
mp 1401 11365 11702
intro 11703
+ 0 1344
= 1343 11705
imp 11706 89
all 11707
imp 11708 89
imp 11709 89
all 11710
imp 11711 89
+ 17 10525
= 11713 1298
imp 11714 89
all 11715
imp 11716 89
spec 11710 0 2386
+ 5 5410
= 11719 11367
spec 11715 1 2386
= 11713 1
+ 0 163
= 1 11723
= 11723 1
+ 0 3653
spec 3 3653 2386
= 11723 2
refl 11367
law 11729
subst 11728 70 3653 6403 11730
subst 11725 11726 3653 11727 11731
subst 11724 11367 3653 11732 11730
subst 7401 3653 11367 11733 6403
subst 1454 70 11367 11734 7416
= 11713 25
refl 11719
law 11737
subst 11736 5410 0 7409 11738
subst 11722 2572 5 2578 11739
subst 11722 5 11367 11735 11740
mp 11720 11721 11741
intro 11742
mp 11717 11718 11743
intro 11744
mp 11712 2386 11745
intro 11746
gen 11747
mp 1166 2386 11748
intro 11749
dne 11750
intro 11751
gen 11752
gen 11753
mp 1378 11704 11754
intro 11755
+ 127 2649
= 10363 11757
imp 11758 89
all 11759
imp 11760 89
imp 11761 89
all 11762
imp 11763 89
+ 142 2707
= 10374 11765
imp 11766 89
all 11767
imp 11768 89
imp 11769 89
all 11770
imp 11771 89
+ 281 10394
+ 479 2828
= 11773 11774
imp 11775 89
all 11776
imp 11777 89
imp 11778 89
all 11779
imp 11780 89
* 629 463
+ 479 11782
= 11783 11765
imp 11784 89
all 11785
imp 11786 89
spec 11779 69 2386
* 281 69
+ 142 11789
* 281 70
+ 127 11791
= 11790 11792
spec 11785 70 2386
= 11783 1
* 9230 5
+ 142 11796
* 629 127
* 11798 17
+ 479 11799
= 11800 1
+ 479 9230
= 11802 1
= 10363 1
+ 127 9653
* 11798 5
+ 142 11806
= 11807 1
* 17 281
* 1 11809
+ 11810 127
* 629 163
+ 142 11812
= 1 11813
= 11813 1
+ 127 11810
spec 4928 11810 4929
= 11813 143
= 11812 1
* 281 3653
* 629 3656
= 11821 1
* 1 9230
* 5 11798
= 11824 59
spec 7835 17 7836
refl 11823
law 11827
subst 11825 9230 11809 11826 11828
* 1 281
* 11830 17
* 5 629
* 11832 1
* 5 2707
= 11833 11834
spec 85 281 9929
spec 11835 17 11836
* 2649 17
* 2886 127
= 11839 2519
spec 7835 1 7836
refl 11838
law 11842
subst 11840 2649 11830 11841 11843
= 1 11839
* 2886 1
* 629 59
= 11846 11847
* 10394 1
* 800 59
= 11849 11850
all 11851
spec 86 281 2386
spec 11852 1 11853
spec 11848 17 11854
subst 11845 11838 11820 11855 11843
subst 11822 11838 11831 11844 11856
subst 11822 11831 11823 11837 11857
subst 11822 11823 11810 11829 11858
= 11812 2707
refl 11791
law 11861
subst 11860 70 3653 6403 11862
subst 11819 11820 11810 11859 11863
refl 11792
law 11865
subst 11818 11791 11810 11864 11866
subst 11815 11816 11811 11817 11867
subst 11814 11792 11811 11868 11866
= 11807 143
= 11806 1
* 11809 1
* 3437 5
= 11873 1
* 17 11830
* 127 11832
= 11876 1
* 3653 281
spec 9958 281 9959
* 70 281
* 163 629
= 11881 7834
refl 11880
law 11883
subst 11882 70 3653 6403 11884
= 1 11881
spec 9829 281 9969
subst 11886 11880 11875 11887 11884
subst 11877 11880 11878 11885 11888
subst 11877 11878 11810 11879 11889
* 17 2649
* 127 2886
= 11892 368
refl 11891
law 11894
subst 11893 2649 11830 11841 11895
* 3437 1
* 127 2707
= 11897 11898
spec 9967 281 9968
spec 11899 1 11900
subst 11874 11891 11875 11896 11901
subst 11874 11875 11810 11890 11902
= 11806 64
refl 9653
law 11905
subst 11904 9230 11809 11826 11906
subst 11871 11872 11810 11903 11907
refl 11805
law 11909
subst 11870 9653 11810 11908 11910
subst 11808 11816 11811 11817 11911
subst 11808 11811 11792 11869 11912
+ 142 64
= 10363 11914
= 1 11798
refl 9230
law 11917
subst 11916 9230 479 2386 11918
refl 1312
law 11920
subst 11915 479 9230 11919 11921
subst 11804 11805 11792 11913 11922
subst 11803 1312 11792 11923 2386
+ 479 3653
= 11800 11925
refl 11797
law 11927
subst 11926 9230 479 2386 11928
subst 11801 1310 11792 11924 11929
* 5 11809
+ 11931 142
= 1 11800
+ 142 11931
spec 4614 11931 4615
= 11800 4612
= 11799 1
* 11809 5
* 3437 17
= 11939 1
* 5 281
* 17 11941
* 17 629
* 127 11943
= 11944 1
* 2507 281
= 9951 9974
spec 9830 17 9831
spec 11947 281 11948
* 69 281
* 463 629
= 11951 7834
refl 11950
law 11953
subst 11952 69 2507 9206 11954
= 1 11951
= 1533 9906
spec 9967 5 9968
spec 11957 281 11958
subst 11956 11950 11942 11959 11954
subst 11945 11950 11946 11955 11960
subst 11945 11946 11931 11949 11961
* 17 2810
* 629 17
* 127 11964
= 11965 368
spec 7835 5 7836
refl 11963
law 11968
subst 11966 2810 11941 11967 11969
spec 11899 5 11900
subst 11940 11963 11942 11970 11971
subst 11940 11942 11931 11962 11972
= 11799 3653
refl 11796
law 11975
subst 11974 9230 11809 11826 11976
subst 11937 11938 11931 11973 11977
subst 11936 11796 11931 11978 11928
subst 11801 11934 11932 11935 11979
subst 11933 11797 11932 11980 11928
= 11783 4612
= 11782 1
* 281 2507
* 629 1575
= 11985 1
* 5 9230
* 17 11798
= 11988 70
refl 11987
law 11990
subst 11989 9230 11809 11826 11991
* 11941 17
* 11943 1
* 17 2707
= 11994 11995
spec 9830 281 9831
spec 11996 17 11997
* 2810 17
* 11964 127
= 12000 2519
refl 11999
law 12002
subst 12001 2810 11941 11967 12003
= 1 12000
* 11964 1
* 629 70
= 12006 12007
spec 11852 5 11853
spec 12008 17 12009
subst 12005 11999 11984 12010 12003
subst 11986 11999 11993 12004 12011
subst 11986 11993 11987 11998 12012
subst 11986 11987 11931 11992 12013
= 11782 2707
refl 11789
law 12016
subst 12015 69 2507 9206 12017
subst 11983 11984 11931 12014 12018
refl 11790
law 12020
subst 11982 11789 11931 12019 12021
subst 11795 11934 11932 11935 12022
subst 11795 11932 11797 11981 12023
subst 11795 11797 11792 11930 12024
mp 11793 11794 12025
intro 12026
mp 11787 11788 12027
intro 12028
mp 11781 2386 12029
intro 12030
gen 12031
mp 1315 2386 12032
intro 12033
dne 12034
mp 11772 2386 12035
intro 12036
gen 12037
mp 1318 2386 12038
intro 12039
dne 12040
mp 11764 2386 12041
intro 12042
gen 12043
mp 1368 2386 12044
intro 12045
dne 12046
intro 12047
intro 12048
gen 12049
gen 12050
gen 12051
gen 12052
mp 1375 11756 12053
intro 12054
spec 10369 1 2386
= 1345 1343
spec 10357 5 2386
+ 142 5183
= 1 12059
refl 1343
law 12061
subst 12060 1343 1345 2386 12062
mp 12057 12058 12063
intro 12064
mp 10359 12056 12065
intro 12066
mp 10371 2386 12067
intro 12068
gen 12069
mp 1348 2386 12070
intro 12071
dne 12072
mp 10362 2386 12073
intro 12074
gen 12075
mp 1351 2386 12076
intro 12077
dne 12078
intro 12079
gen 12080
gen 12081
gen 12082
mp 1365 12055 12083
intro 12084
= 11465 11757
imp 12086 89
all 12087
imp 12088 89
imp 12089 89
all 12090
imp 12091 89
= 11650 11765
imp 12093 89
all 12094
imp 12095 89
imp 12096 89
all 12097
imp 12098 89
+ 629 10394
= 12100 11774
imp 12101 89
all 12102
imp 12103 89
imp 12104 89
all 12105
imp 12106 89
* 833 5
+ 800 12108
+ 281 8660
= 12109 12110
imp 12111 89
all 12112
imp 12113 89
imp 12114 89
all 12115
imp 12116 89
* 800 148
+ 629 12118
= 12119 11774
imp 12120 89
all 12121
imp 12122 89
spec 12115 150 2386
* 629 150
+ 281 12125
* 629 25
+ 142 12127
= 12126 12128
spec 12121 25 2386
= 12119 1
+ 281 11798
+ 12132 2886
* 800 142
+ 629 12134
* 800 17
+ 12135 12136
= 12137 1
+ 479 11964
+ 12139 2886
+ 281 10849
+ 12141 12136
= 12142 1
+ 10374 11964
+ 281 12136
+ 12145 10849
= 12146 1
+ 11765 11964
+ 479 10394
+ 12149 10849
= 12150 1
+ 11943 142
+ 7834 12152
* 800 150
+ 479 12154
= 1 12155
= 12155 1
+ 7834 11943
+ 142 12158
* 5 800
* 127 800
+ 12160 12161
+ 479 12162
= 12163 1
+ 142 11943
+ 7834 12165
+ 479 12161
+ 12160 12167
+ 12160 1
= 12168 12169
spec 4614 11943 4615
refl 12166
law 12172
subst 12170 12165 12152 12171 12173
+ 479 12169
+ 12160 4612
= 12175 12176
spec 4627 7834 4628
spec 12177 11943 12178
subst 12164 12166 12153 12174 12179
= 12155 4612
= 12154 1
* 629 42
* 800 2517
= 12184 1
+ 2707 11964
+ 10394 10849
= 12187 1
+ 7834 11964
+ 12160 10849
= 12190 12169
* 1 800
= 2828 12192
spec 66 629 2386
spec 12193 17 12194
refl 12189
law 12196
subst 12191 11964 11943 12195 12197
+ 1 10849
= 12187 12199
spec 12193 1 12194
refl 12186
law 12202
subst 12200 2707 7834 12201 12203
subst 12188 12189 12158 12198 12204
* 800 8
+ 10394 2828
= 12206 12207
* 833 8
+ 12108 8660
= 12209 12210
all 12211
spec 74 629 2386
spec 12212 1 12213
spec 12208 17 12214
subst 12185 12186 12158 12205 12215
= 12154 2828
spec 2538 1 2539
refl 12127
law 12219
subst 12217 25 42 12218 12220
subst 12182 12183 12158 12216 12221
refl 12128
law 12223
subst 12181 12127 12158 12222 12224
subst 12157 12159 12153 12180 12225
subst 12156 12128 12153 12226 12224
+ 7834 142
+ 12228 11943
+ 12160 479
+ 12230 12161
= 12231 1
+ 12230 1
= 12233 12176
* 17 833
+ 12235 5
+ 12236 1
+ 12235 8
= 12237 12238
all 12239
spec 23 7834 2386
spec 12240 142 12241
spec 12234 11943 12242
subst 12232 12166 12153 12174 12243
+ 12228 11964
+ 12230 10849
= 12246 12233
refl 12245
law 12248
subst 12247 11964 11943 12195 12249
= 12150 12199
= 12149 1
+ 142 7834
spec 4614 7834 4615
= 12149 4612
refl 11765
law 12256
subst 12255 2707 7834 12201 12257
subst 12252 12253 12228 12254 12258
refl 12148
law 12260
subst 12251 11765 12228 12259 12261
subst 12151 12245 12229 12250 12262
subst 12151 12229 12153 12244 12263
subst 12151 12153 12128 12227 12264
= 12146 12199
refl 12144
law 12267
subst 12266 10374 11765 2386 12268
subst 12147 12148 12128 12265 12269
+ 11943 479
+ 11832 12271
= 1 12146
+ 11832 479
+ 12274 11943
* 17 800
+ 12276 281
+ 12277 12161
= 12278 1
+ 479 11943
+ 11832 12280
+ 281 12161
+ 12276 12282
+ 12276 1
= 12283 12284
+ 1 281
= 4624 12286
spec 15 479 2386
spec 12287 11943 12288
refl 12281
law 12290
subst 12285 12280 12271 12289 12291
+ 12277 1
+ 12276 4624
= 12293 12294
* 127 833
+ 12296 5
+ 12297 1
+ 12296 8
= 12298 12299
all 12300
spec 23 11832 2386
spec 12301 479 12302
spec 12295 11943 12303
subst 12279 12281 12272 12292 12304
+ 12274 11964
+ 12277 10849
= 12307 12293
refl 12306
law 12309
subst 12308 11964 11943 12195 12310
= 12145 1
+ 479 11832
spec 12287 11832 12288
= 12145 4624
spec 12193 5 12194
refl 10374
law 12317
subst 12315 2886 11832 12316 12318
subst 12312 12313 12274 12314 12319
subst 12266 10374 12274 12320 12268
subst 12147 12306 12275 12311 12321
subst 12147 12275 12272 12305 12322
subst 12273 12144 12272 12323 12268
+ 12271 11832
+ 12161 281
+ 12326 12276
= 12327 1
+ 11943 12274
+ 12161 12284
+ 12161 1
+ 12276 12331
= 12330 12332
* 142 833
+ 12334 8
+ 12334 1
+ 5 12336
= 12335 12337
all 12338
spec 34 11943 2386
spec 12339 11832 12340
spec 12333 479 12341
+ 11943 12313
+ 281 12276
+ 12161 12344
= 12345 12331
refl 12343
law 12347
subst 12346 12313 12274 12314 12348
+ 12326 1
+ 12161 4624
= 12350 12351
+ 12334 5
+ 12353 1
= 12354 12335
all 12355
spec 23 11943 2386
spec 12356 479 12357
spec 12352 11832 12358
subst 12328 12343 12329 12349 12359
subst 12328 12329 12272 12342 12360
+ 12271 2886
+ 12326 12136
= 12363 12350
refl 12362
law 12365
subst 12364 2886 11832 12316 12366
+ 1 12136
= 12142 12368
= 12141 1
= 12141 4624
refl 12139
law 12372
subst 12371 11964 11943 12195 12373
subst 12370 12280 12271 12289 12374
refl 12140
law 12376
subst 12369 12139 12271 12375 12377
subst 12143 12362 12325 12367 12378
subst 12143 12325 12272 12361 12379
subst 12143 12272 12144 12324 12380
subst 12143 12144 12128 12270 12381
= 12137 12368
refl 12133
law 12384
subst 12383 12132 12139 2386 12385
subst 12138 12140 12128 12382 12386
+ 3437 281
+ 11832 12388
= 1 12137
+ 12388 11832
* 142 800
+ 12392 629
+ 12393 12276
= 12394 1
+ 11832 281
+ 3437 12396
+ 12392 12284
+ 12392 1
+ 12276 12399
= 12398 12400
+ 3429 8
+ 3429 1
+ 5 12403
= 12402 12404
all 12405
spec 34 3437 2386
spec 12406 11832 12407
spec 12401 281 12408
+ 281 11832
+ 3437 12410
+ 629 12276
+ 12392 12412
= 12413 12399
+ 629 1
+ 1 629
= 12415 12416
spec 15 281 2386
spec 12417 11832 12418
refl 12411
law 12420
subst 12414 12410 12396 12419 12421
+ 12393 1
+ 12392 12415
= 12423 12424
+ 3429 5
+ 12426 1
= 12427 12402
all 12428
spec 23 3437 2386
spec 12429 281 12430
spec 12425 11832 12431
subst 12395 12411 12397 12422 12432
subst 12395 12397 12389 12409 12433
+ 12388 2886
+ 12393 12136
= 12436 12423
refl 12435
law 12438
subst 12437 2886 11832 12316 12439
= 12135 1
+ 281 3437
spec 12417 3437 12418
= 12135 12415
spec 12193 127 12194
refl 12132
law 12446
subst 12444 11798 3437 12445 12447
subst 12441 12442 12388 12443 12448
subst 12383 12132 12388 12449 12385
subst 12138 12435 12391 12440 12450
subst 12138 12391 12389 12434 12451
subst 12390 12133 12389 12452 12385
+ 11832 3437
+ 281 12454
+ 12276 12392
+ 629 12456
= 12457 1
+ 11832 12442
+ 629 12392
+ 12276 12460
= 12461 12284
refl 12459
law 12463
subst 12462 12442 12388 12443 12464
+ 629 12284
+ 12276 12415
= 12466 12467
+ 800 8
+ 800 1
+ 5 12470
= 12469 12471
all 12472
spec 34 281 2386
spec 12473 11832 12474
spec 12468 3437 12475
subst 12458 12459 12389 12465 12476
= 12119 12415
= 12118 1
* 629 2517
* 800 4600
= 12481 1
+ 2886 11798
+ 12136 12134
= 12484 1
+ 11832 11798
+ 12276 12134
= 12487 12284
refl 12486
law 12489
subst 12488 11798 3437 12445 12490
+ 1 12134
= 12484 12492
refl 12483
law 12494
subst 12493 2886 11832 12316 12495
subst 12485 12486 12454 12491 12496
* 800 25
+ 12136 2828
= 12498 12499
spec 12212 5 12213
spec 12500 127 12501
subst 12482 12483 12454 12497 12502
= 12118 2828
spec 4928 5 4929
refl 12125
law 12506
subst 12504 150 2517 12505 12507
subst 12479 12480 12454 12503 12508
refl 12126
law 12510
subst 12478 12125 12454 12509 12511
subst 12131 12455 12389 12477 12512
subst 12131 12389 12133 12453 12513
subst 12131 12133 12128 12387 12514
mp 12129 12130 12515
intro 12516
mp 12123 12124 12517
intro 12518
mp 12117 2386 12519
intro 12520
gen 12521
mp 11768 2386 12522
intro 12523
dne 12524
mp 12107 2386 12525
intro 12526
gen 12527
mp 11771 2386 12528
intro 12529
dne 12530
mp 12099 2386 12531
intro 12532
gen 12533
mp 1315 2386 12534
intro 12535
dne 12536
mp 12092 2386 12537
intro 12538
gen 12539
mp 1318 2386 12540
intro 12541
dne 12542
intro 12543
intro 12544
gen 12545
gen 12546
gen 12547
gen 12548
mp 1341 12085 12549
intro 12550
+ 127 161
= 1344 12552
imp 12553 89
all 12554
imp 12555 89
= 1344 161
imp 12557 89
all 12558
imp 12559 89
= 1311 4683
imp 12561 89
all 12562
imp 12563 89
imp 12564 2626
imp 3304 12565
= 2649 18
imp 12567 89
all 12568
imp 12569 89
imp 12570 6090
imp 7228 12571
all 12572
spec 1295 127 2386
spec 12573 17 12574
spec 12566 163 12575
= 163 163
spec 12558 5 2386
refl 163
law 12579
mp 12577 12578 12580
intro 12581
mp 12560 12576 12582
= 368 1297
spec 12554 1 2386
= 1342 1
= 1 12552
refl 1297
law 12588
subst 12587 1297 1298 2386 12589
+ 0 1342
= 1 12591
= 12591 1
+ 0 2519
spec 3 2519 2386
= 12591 2
refl 1298
law 12597
subst 12596 368 2519 9935 12598
subst 12593 12594 2519 12595 12599
subst 12592 1298 2519 12600 12598
subst 12586 2519 1298 12601 9935
subst 12586 1298 1297 12590 12602
mp 12584 12585 12603
intro 12604
mp 12556 12583 12605
mp 1369 2386 12606
intro 12607
gen 12608
mp 1301 2386 12609
intro 12610
dne 12611
mp 372 2386 12612
intro 12613
gen 12614
mp 1304 2386 12615
intro 12616
dne 12617
intro 12618
gen 12619
gen 12620
mp 1308 12551 12621
intro 12622
= 368 3019
imp 12624 89
all 12625
imp 12626 89
= 1344 18
imp 12628 89
all 12629
imp 12630 89
imp 12631 9590
imp 9196 12632
= 1311 18
imp 12634 89
all 12635
imp 12636 89
imp 12637 3304
imp 6588 12638
all 12639
spec 1290 17 2386
spec 12640 1 12641
spec 12633 5 12642
mp 1171 12643 2386
subst 9590 8 13 5793 2386
mp 12627 12644 12645
intro 12646
intro 12647
gen 12648
gen 12649
gen 12650
mp 1296 12623 12651
intro 12652
= 1311 127
imp 12654 89
all 12655
imp 12656 89
+ 1721 1
= 12658 142
imp 12659 89
all 12660
imp 12661 89
spec 102 142 2386
subst 7228 0 17 5501 12663
intro 12664
= 128 0
imp 12666 89
all 12667
imp 12668 89
spec 1195 17 2386
+ 2951 1
+ 0 142
= 12671 12672
imp 12673 89
all 12674
imp 12675 89
+ 0 5
= 4684 12677
imp 12678 89
all 12679
imp 12680 89
= 143 0
imp 12682 89
all 12683
imp 12684 89
imp 12681 12685
+ 586 1
= 12687 18
imp 12688 89
all 12689
imp 12690 89
imp 12691 7369
all 12692
spec 181 17 2386
spec 12693 0 12694
spec 12686 127 12695
= 12658 12672
imp 12697 89
all 12698
imp 12699 89
= 12671 1721
imp 12701 89
all 12702
imp 12703 89
+ 2981 1
= 12705 7469
imp 12706 89
all 12707
imp 12708 89
+ 7469 1
= 12710 5
imp 12711 89
all 12712
imp 12713 89
= 12705 5
imp 12715 89
all 12716
imp 12717 89
imp 12714 12718
imp 12709 12719
+ 0 127
+ 479 281
+ 12722 1
= 12723 17
imp 12724 89
all 12725
imp 12726 89
= 12723 5
imp 12728 89
all 12729
imp 12730 89
imp 123 12731
imp 12727 12732
all 12733
+ 17 127
spec 140 12735 2386
spec 12734 2134 12736
spec 12720 12721 12737
= 12735 2134
= 2951 1
imp 12740 12718
spec 125 12735 2386
spec 12741 2134 12742
= 1 1721
spec 4928 17 4929
refl 2134
law 12746
subst 12744 2134 12735 12745 12747
mp 12739 12743 12748
mp 12704 12738 12749
= 143 12672
imp 12751 89
all 12752
imp 12753 89
= 12710 479
imp 12755 89
all 12756
imp 12757 89
imp 7373 12714
imp 12758 12759
+ 8291 1
= 12761 17
imp 12762 89
all 12763
imp 12764 89
= 12761 5
imp 12766 89
all 12767
imp 12768 89
imp 123 12769
imp 12765 12770
all 12771
spec 140 2134 2386
spec 12772 127 12773
spec 12760 12721 12774
mp 12662 12775 2386
= 127 12721
= 142 1
imp 12778 7373
spec 125 127 2386
spec 12779 12721 12780
= 1 12672
spec 3 127 2386
refl 12721
law 12784
subst 12782 12721 127 12783 12785
mp 12777 12781 12786
mp 12754 12776 12787
mp 12700 12750 12788
mp 12676 12696 12789
mp 12669 12670 12790
mp 1221 12665 12791
intro 12792
= 10789 142
imp 12794 89
all 12795
imp 12796 89
= 12658 1309
imp 12798 89
all 12799
imp 12800 89
= 12710 9230
imp 12802 89
all 12803
imp 12804 89
+ 9230 1
= 12806 5
imp 12807 89
all 12808
imp 12809 89
imp 12810 12714
imp 12805 12811
spec 12772 1344 12773
spec 12812 127 12813
= 2134 1344
= 1721 1
imp 12816 12714
spec 125 2134 2386
spec 12817 1344 12818
= 1 1309
refl 1344
law 12821
subst 12820 1344 2134 2386 12822
mp 12815 12819 12823
mp 12801 12814 12824
= 10579 142
imp 12826 89
all 12827
imp 12828 89
= 10789 5183
imp 12830 89
all 12831
imp 12832 89
* 281 127
= 12806 12834
imp 12835 89
all 12836
imp 12837 89
+ 12834 1
= 12839 5
imp 12840 89
all 12841
imp 12842 89
imp 12843 12810
imp 12838 12844
+ 11798 1
= 12846 17
imp 12847 89
all 12848
imp 12849 89
= 12846 5
imp 12851 89
all 12852
imp 12853 89
imp 123 12854
imp 12850 12855
all 12856
spec 140 1344 2386
spec 12857 1342 12858
spec 12845 127 12859
= 4612 479
imp 12861 89
all 12862
imp 12863 89
= 4624 281
imp 12865 89
all 12866
imp 12867 89
= 12806 2810
imp 12869 89
all 12870
imp 12871 89
imp 123 12872
imp 12868 12873
= 12415 629
imp 12875 89
all 12876
imp 12877 89
+ 11964 1
= 12879 2886
imp 12880 89
all 12881
imp 12882 89
imp 123 12883
imp 12878 12884
all 12885
= 12470 127
imp 12887 89
all 12888
imp 12889 89
+ 12136 1
= 12891 163
imp 12892 89
all 12893
imp 12894 89
imp 123 12895
imp 12890 12896
all 12897
all 12898
spec 172 142 2386
spec 12899 142 12900
spec 12886 1 12901
spec 12874 5 12902
spec 107 142 2386
mp 12864 12903 12904
imp 402 394
spec 221 5 2386
spec 12906 1 12907
mp 215 12908 2386
mp 219 12905 12909
mp 12833 12860 12910
= 1342 127
= 5183 1
imp 12913 12843
spec 125 1342 2386
spec 12914 127 12915
mp 12912 12916 2386
mp 12829 12911 12917
mp 12797 12825 12918
mp 12662 12793 12919
mp 12657 2386 12920
intro 12921
= 2649 142
imp 12923 89
all 12924
imp 12925 89
spec 12924 1 2386
= 10355 1721
+ 1 2810
= 12929 4927
= 2810 142
imp 12930 12931
+ 1 11964
= 12933 13
= 11964 5
imp 12934 12935
all 12936
spec 46 1311 2386
spec 12937 127 12938
spec 12932 142 12939
= 11465 1
+ 12834 2810
= 12942 1
* 281 150
= 12944 1
= 12944 2649
refl 5196
law 12947
subst 12946 25 5 2386 12948
subst 12945 1309 1721 2386 12949
= 1 12944
* 281 128
+ 12834 2649
= 12952 12953
* 629 8
+ 2886 2707
= 12955 12956
all 12957
spec 74 479 2386
spec 12958 17 12959
spec 12954 1 12960
subst 12951 5196 5197 12961 12948
subst 12943 5196 1721 12950 12962
= 11465 12929
= 1 12834
refl 5183
law 12966
subst 12965 5183 142 2386 12967
refl 10355
law 12969
subst 12964 142 5183 12968 12970
subst 12941 5197 1721 12963 12971
mp 12928 12940 12972
mp 12654 12927 12973
intro 12974
mp 12926 2386 12975
intro 12976
gen 12977
mp 122 2386 12978
intro 12979
dne 12980
mp 12657 2386 12981
intro 12982
mp 215 12922 12983
intro 12984
dne 12985
mp 12657 2386 12986
intro 12987
gen 12988
mp 5168 2386 12989
intro 12990
dne 12991
mp 9196 2386 12992
intro 12993
gen 12994
mp 371 2386 12995
intro 12996
dne 12997
intro 12998
intro 12999
gen 13000
gen 13001
gen 13002
mp 1291 12653 13003
intro 13004
mp 1266 2386 2386
intro 13006
intro 13007
mp 1268 2386 13008
intro 13009
dne 13010
mp 398 2386 2386
intro 13012
intro 13013
mp 1265 13011 13014
intro 13015
dne 13016
mp 398 2386 13017
mp 1268 2386 11516
intro 13019
dne 13020
mp 289 2386 13021
imp 608 289
imp 483 13023
all 13024
imp 13025 89
imp 9250 13026
imp 13027 89
imp 13028 89
imp 5128 13029
mp 13028 2386 2386
intro 13031
intro 13032
mp 13030 2386 13033
intro 13034
dne 13035
mp 13025 2386 2386
intro 13037
intro 13038
mp 13027 13036 13039
intro 13040
dne 13041
spec 13024 1 13042
mp 608 13043 2386
mp 289 13044 2386
intro 13045
intro 13046
gen 13047
mp 1272 13022 13048
intro 13049
mp 1275 13018 13050
intro 13051
intro 13052
gen 13053
gen 13054
gen 13055
mp 1282 13005 13056
intro 13057
imp 1235 89
all 13059
imp 13060 89
imp 10575 89
all 13062
imp 13063 89
spec 13062 1 2386
imp 1411 10575
imp 1452 10602
all 13067
imp 10695 10628
all 13069
all 13070
spec 1239 127 2386
spec 13071 17 13072
spec 13068 5 13073
spec 13066 1 13074
mp 1211 13075 2386
mp 1235 13065 13076
intro 13077
mp 13064 2386 13078
intro 13079
gen 13080
mp 1213 2386 13081
intro 13082
dne 13083
mp 13061 2386 13084
intro 13085
gen 13086
mp 1216 11252 13087
intro 13088
dne 13089
mp 1258 2386 13090
intro 13091
= 5 5
imp 206 13093
+ 59 17
= 13095 17
imp 13096 89
all 13097
imp 13098 89
imp 13099 89
imp 201 13100
imp 13101 89
imp 359 13102
imp 13103 89
imp 13094 13104
imp 13105 89
spec 1256 5 2386
intro 4567
mp 13094 2386 13108
mp 13103 13109 11318
intro 13110
mp 13106 13107 13111
intro 13112
mp 1258 2386 13113
intro 13114
mp 207 13092 13115
intro 13116
dne 13117
gen 13118
gen 13119
mp 1260 13058 13120
intro 13121
mp 1223 2386 11351
mp 534 2386 11345
spec 1226 5 2386
mp 1210 2386 10710
intro 13126
dne 13127
mp 1208 13125 13128
intro 13129
mp 1228 13124 13130
intro 13131
intro 13132
mp 1232 13123 13133
intro 13134
intro 13135
gen 13136
gen 13137
gen 13138
gen 13139
mp 1240 13122 13140
intro 13141
spec 452 1 2386
mp 359 13143 2386
imp 10486 89
all 13145
imp 13146 89
imp 10499 89
all 13148
imp 13149 89
subst 1242 5 208 2386 4567
= 7 183
imp 13152 89
all 13153
imp 13154 89
+ 11057 5
= 13156 142
imp 13157 89
all 13158
imp 13159 89
imp 13160 89
imp 13155 13161
imp 13162 89
imp 13163 89
all 13164
spec 430 1 2386
spec 429 17 13166
+ 3566 1
= 13168 479
imp 13169 89
imp 10129 13170
imp 13171 89
imp 13172 89
all 13173
imp 13174 89
imp 13175 89
all 13176
imp 13177 89
= 7 673
imp 13179 89
all 13180
imp 13181 89
+ 678 1
= 13183 281
imp 13184 89
imp 13182 13185
imp 13186 89
imp 13187 89
all 13188
imp 13189 89
imp 13190 89
all 13191
imp 13192 89
spec 13191 1 2386
imp 696 13158
imp 13195 89
spec 13173 5 2386
mp 696 2386 2386
mp 13157 13198 2386
intro 13199
mp 13196 13197 13200
intro 13201
mp 13175 13194 13202
intro 13203
mp 13193 2386 13204
intro 13205
gen 13206
mp 13159 2386 13207
intro 13208
dne 13209
intro 13210
mp 13160 2386 2386
intro 13212
intro 13213
mp 13162 2386 13214
intro 13215
dne 13216
mp 13160 13211 13217
intro 13218
mp 13155 2386 2386
intro 13220
intro 13221
mp 13162 2386 13222
intro 13223
dne 13224
mp 13155 13219 13225
intro 13226
mp 13163 13227 2386
mp 13178 2386 13228
intro 13229
gen 13230
mp 13165 13167 13231
intro 13232
dne 13233
subst 13150 208 5 13151 13234
mp 13147 2386 13235
intro 13236
gen 13237
mp 211 13144 13238
intro 13239
dne 13240
intro 13241
gen 13242
gen 13243
mp 1220 13142 13244
intro 13245
mp 102 2386 9764
spec 92 1 2386
mp 92 2386 13248
intro 2387
gen 13250
mp 1199 13249 13251
intro 13252
mp 1202 13247 13253
intro 13254
gen 13255
mp 1206 13246 13256
intro 13257
spec 229 1 2386
spec 228 0 13259
mp 1194 13260 2386
mp 112 13261 7391
intro 13262
gen 13263
mp 1196 13258 13264
intro 13265
intro 9472
intro 13267
gen 13268
intro 13269
gen 13270
gen 13271
mp 1191 13266 13272
intro 13273
imp 3304 1167
imp 11464 13275
spec 1175 1 2386
spec 1174 127 13277
spec 13276 17 13278
mp 608 13279 2386
mp 1369 13280 2386
mp 289 5146 13281
mp 398 13282 2386
intro 13283
intro 13284
gen 13285
intro 13286
intro 13287
gen 13288
gen 13289
gen 13290
mp 1186 13274 13291
intro 13292
= 9940 17
spec 12655 59 2386
* 479 69
= 13296 1
* 5183 5
= 13298 1
= 13298 64
refl 9692
law 13301
subst 13300 1342 127 2386 13302
subst 13299 368 17 2386 13303
= 1 13298
* 479 70
= 9647 13306
* 2810 1
* 281 59
= 13308 13309
all 13310
spec 86 142 2386
spec 13311 5 13312
spec 13307 1 13313
subst 13305 9692 9940 13314 13302
subst 13297 9692 17 13304 13315
mp 13294 13295 13316
intro 13317
mp 12657 2386 13318
intro 13319
gen 13320
mp 371 2386 13321
intro 13322
dne 13323
mp 9196 2386 13324
intro 13325
gen 13326
mp 371 2386 13327
intro 13328
dne 13329
intro 13330
intro 13331
gen 13332
gen 13333
gen 13334
mp 1176 13293 13335
intro 13336
= 7203 1125
imp 13338 89
all 13339
imp 13340 89
+ 1130 671
= 17 13342
imp 13343 89
all 13344
imp 13345 89
imp 13346 89
imp 13341 13347
imp 13348 89
imp 13349 89
imp 1122 13350
imp 13351 89
imp 13352 89
imp 261 13353
imp 13354 89
imp 13355 89
all 13356
imp 13357 89
imp 13358 89
all 13359
imp 13360 89
imp 1972 1958
imp 13362 89
imp 13363 89
imp 261 13364
imp 13365 89
imp 13366 89
all 13367
imp 13368 89
imp 13369 89
all 13370
imp 13371 89
imp 2073 119
imp 13372 13373
= 672 4462
imp 13375 89
all 13376
imp 13377 89
+ 4467 142
= 17 13379
imp 13380 89
all 13381
imp 13382 89
imp 13383 89
imp 13378 13384
imp 13385 89
imp 13386 89
imp 5589 13387
imp 13388 89
imp 13389 89
imp 261 13390
imp 13391 89
imp 13392 89
all 13393
imp 13394 89
imp 13395 89
all 13396
imp 13397 89
imp 5600 119
imp 13398 13399
all 13400
imp 7067 1097
imp 13402 89
imp 13403 89
imp 261 13404
imp 13405 89
imp 13406 89
all 13407
imp 13408 89
imp 13409 89
all 13410
imp 13411 89
imp 7078 119
imp 13412 13413
all 13414
all 13415
spec 1113 127 2386
spec 13416 183 13417
spec 13401 1 13418
spec 13374 6 13419
mp 1150 13420 2386
imp 285 4401
all 13422
= 941 1944
imp 13424 89
all 13425
imp 13426 89
+ 1949 413
= 17 13428
imp 13429 89
all 13430
imp 13431 89
imp 13432 89
imp 13427 13433
imp 13434 89
imp 13435 89
imp 1972 13436
imp 13437 89
imp 13438 89
imp 261 13439
imp 13440 89
imp 13441 89
all 13442
imp 13443 89
imp 13444 89
all 13445
imp 13446 89
imp 13423 13447
imp 5948 13448
imp 903 2729
all 13450
all 13451
imp 13452 954
imp 13453 89
imp 13454 89
imp 261 13455
imp 13456 89
imp 13457 89
all 13458
imp 13459 89
imp 13460 89
all 13461
imp 13462 89
imp 981 13463
imp 3900 13464
all 13465
spec 969 127 2386
spec 13466 17 13467
spec 13449 5 13468
mp 1108 13469 2386
mp 1068 13470 2386
mp 13361 13421 13471
intro 13472
mp 1152 2386 13473
imp 1122 4361
imp 13475 89
imp 13476 89
imp 261 13477
imp 13478 89
imp 13479 89
all 13480
imp 13481 89
imp 13482 89
all 13483
imp 13484 89
spec 13374 5 13419
mp 1150 13486 2386
imp 13423 89
imp 13488 2073
imp 5948 13489
imp 13452 923
imp 13491 89
imp 13492 89
imp 261 13493
imp 13494 89
imp 13495 89
all 13496
imp 13497 89
imp 13498 89
all 13499
imp 13500 89
imp 983 13501
imp 3900 13502
all 13503
spec 938 127 2386
spec 13504 17 13505
spec 13490 5 13506
mp 1108 13507 2386
mp 1070 13508 2386
mp 13485 13487 13509
intro 13510
mp 1154 13474 13511
intro 13512
intro 13513
intro 13514
gen 13515
gen 13516
gen 13517
gen 13518
mp 1163 13337 13519
intro 13520
imp 1150 119
imp 13485 13522
all 13523
all 13524
imp 1112 13525
all 13526
imp 3602 4144
imp 13528 89
imp 13529 89
imp 261 13530
imp 13531 89
imp 13532 89
all 13533
imp 13534 89
imp 13535 89
all 13536
imp 13537 89
imp 3613 119
imp 13538 13539
all 13540
all 13541
ind 1112
imp 4125 206
spec 1017 17 2386
spec 13544 1 13545
mp 3613 13546 2386
subst 1153 1 0 13547 11313
spec 13544 5 13545
mp 13538 13549 2386
subst 1454 0 1 13548 13550
intro 13551
intro 13552
gen 13553
gen 13554
mp 13542 13543 13555
imp 13423 7570
imp 13488 1454
imp 13558 89
imp 13557 13559
imp 13560 89
imp 13561 89
imp 5948 13562
imp 13563 89
imp 13564 89
all 13565
imp 7524 209
imp 7525 119
imp 13568 89
imp 13567 13569
imp 13570 89
imp 13571 89
imp 8275 13572
imp 13573 89
imp 13574 89
all 13575
imp 13576 89
imp 2073 13577
imp 871 1066
all 13579
imp 13580 209
imp 13580 89
imp 13582 119
imp 13583 89
imp 13581 13584
imp 13585 89
imp 13586 89
imp 7078 13587
imp 13588 89
imp 13589 89
all 13590
imp 13591 89
imp 13501 13592
all 13593
spec 1083 127 2386
spec 13594 17 13595
spec 13578 5 13596
mp 13485 13597 2386
imp 8697 89
imp 13599 89
imp 8275 13600
imp 13601 89
imp 13602 89
all 13603
imp 7880 209
imp 7881 119
imp 13606 89
imp 13605 13607
imp 13608 89
imp 13609 89
imp 7878 13610
imp 13611 89
imp 13612 89
all 13613
imp 13614 89
imp 5600 13615
imp 4515 1054
imp 13617 89
imp 13618 89
imp 261 13619
imp 13620 89
imp 13621 89
all 13622
imp 13623 89
imp 13624 89
all 13625
imp 13626 89
imp 4542 209
imp 4544 119
imp 13629 89
imp 13628 13630
imp 13631 89
imp 13632 89
imp 13627 13633
imp 13634 89
imp 13635 89
all 13636
imp 13637 89
imp 4836 13638
all 13639
spec 1083 142 2386
spec 13640 127 13641
spec 13616 5 13642
mp 13372 13643 2386
= 127 17
mp 8697 2386 8824
intro 13646
dne 13647
mp 7525 13648 2386
subst 1222 17 1 13649 5500
imp 7498 4440
imp 13651 89
imp 13652 89
imp 261 13653
imp 13654 89
imp 13655 89
all 13656
imp 13657 89
imp 13658 89
all 13659
imp 13660 89
= 2598 2734
imp 13662 89
all 13663
imp 13664 89
+ 2739 479
= 17 13666
imp 13667 89
all 13668
imp 13669 89
imp 13670 89
imp 13665 13671
imp 13672 89
imp 13673 89
imp 7854 13674
imp 13675 89
imp 13676 89
imp 261 13677
imp 13678 89
imp 13679 89
all 13680
imp 13681 89
imp 13682 89
all 13683
imp 13684 89
imp 7878 1454
imp 13685 13686
imp 9091 119
imp 8737 13688
all 13689
spec 13690 5 2386
spec 13687 1 13691
mp 13661 13692 2386
mp 8275 13693 2386
subst 1454 1 17 13650 13694
imp 7524 8402
imp 7525 1453
imp 13697 89
imp 13696 13698
mp 13697 2386 2386
intro 13700
intro 13701
mp 13699 2386 13702
intro 13703
dne 13704
mp 7525 13705 2386
subst 12778 5 17 13695 13706
mp 13645 2386 13707
intro 13708
mp 8697 2386 8924
intro 13710
dne 13711
mp 7524 13712 2386
subst 1222 17 208 13713 5500
= 183 208
subst 13715 5 1 13694 2525
subst 2564 208 17 13714 13716
mp 13696 2386 2386
intro 13718
intro 13719
mp 13699 2386 13720
intro 13721
dne 13722
mp 7524 13723 2386
subst 12778 6 17 13717 13724
mp 13645 2386 13725
intro 13726
mp 7525 13709 13727
intro 13728
dne 13729
intro 13730
mp 13599 2386 2386
intro 13732
intro 13733
mp 13601 2386 13734
intro 13735
dne 13736
mp 13599 13731 13737
intro 13738
mp 8275 2386 2386
intro 13740
intro 13741
mp 13601 2386 13742
intro 13743
dne 13744
mp 8275 13739 13745
intro 13746
mp 13602 13747 2386
mp 13645 2386 13748
intro 13749
gen 13750
mp 13604 13644 13751
intro 13752
dne 13753
intro 13754
mp 13561 2386 2386
intro 13756
intro 13757
mp 13563 2386 13758
intro 13759
dne 13760
mp 13561 13755 13761
intro 13762
mp 5948 2386 2386
intro 13764
intro 13765
mp 13563 2386 13766
intro 13767
dne 13768
mp 5948 13763 13769
intro 13770
mp 13564 13771 2386
mp 37 2386 13772
intro 13773
gen 13774
mp 13566 13598 13775
intro 13776
dne 13777
intro 13778
intro 13779
gen 13780
gen 13781
intro 13782
gen 13783
mp 13527 13556 13784
gen 13785
mp 1114 13521 13786
intro 13787
imp 13566 89
imp 7524 5464
imp 7525 10772
imp 13791 89
imp 13790 13792
imp 13793 89
imp 13794 89
imp 8275 13795
imp 13796 89
imp 13797 89
all 13798
imp 13799 89
* 673 17
s 13801
= 7 13802
imp 13803 89
all 13804
imp 13805 89
* 1 13802
+ 13807 5
= 127 13808
imp 13809 89
all 13810
imp 13811 89
imp 13812 89
imp 13806 13813
imp 13814 89
imp 13815 89
all 13816
= 479 273
imp 13818 89
all 13819
imp 13820 89
imp 13821 89
imp 271 13822
imp 13823 89
imp 13824 89
all 13825
imp 13826 89
all 13827
spec 450 5 2386
spec 13828 1 13829
spec 448 127 13830
imp 7880 9782
imp 7881 12778
imp 13833 89
imp 13832 13834
imp 13835 89
imp 13836 89
imp 7878 13837
imp 13838 89
imp 13839 89
all 13840
imp 13841 89
spec 13840 1 2386
= 142 254
imp 13844 89
all 13845
imp 13846 89
imp 13847 89
imp 252 13848
imp 13849 89
= 281 273
imp 13851 89
all 13852
imp 13853 89
imp 13854 89
imp 271 13855
imp 13856 89
= 281 304
imp 13858 89
all 13859
imp 13860 89
imp 13861 89
imp 302 13862
imp 13863 89
imp 1881 13864
= 281 318
imp 13866 89
all 13867
imp 13868 89
imp 13869 89
imp 317 13870
imp 13871 89
imp 1883 13872
imp 13873 89
imp 13865 13874
imp 13875 89
imp 13857 13876
imp 1830 13877
all 13878
all 13879
= 184 1850
imp 13881 89
all 13882
imp 13883 89
+ 1855 17
= 142 13885
imp 13886 89
all 13887
imp 13888 89
imp 13889 89
imp 13884 13890
imp 13891 89
imp 13892 89
imp 13880 13893
imp 13894 89
imp 13895 89
imp 13850 13896
imp 13897 89
imp 13898 89
all 13899
imp 13900 89
spec 8273 17 2386
s 2541
= 246 13903
imp 13904 89
all 13905
imp 13906 89
* 1 13903
+ 13908 0
= 127 13909
imp 13910 89
all 13911
imp 13912 89
imp 13913 89
imp 13907 13914
imp 13915 89
* 296 142
s 13917
= 295 13918
imp 13919 89
all 13920
imp 13921 89
* 1 13918
+ 13923 6
= 479 13924
imp 13925 89
all 13926
imp 13927 89
imp 13928 89
imp 13922 13929
imp 13930 89
imp 1028 13931
= 7 13918
imp 13933 89
all 13934
imp 13935 89
+ 13923 5
= 479 13937
imp 13938 89
all 13939
imp 13940 89
imp 13941 89
imp 13936 13942
imp 13943 89
imp 1030 13944
imp 13945 89
imp 13932 13946
imp 13947 89
imp 857 13948
imp 1022 13949
all 13950
all 13951
imp 13952 13816
imp 13953 89
imp 13954 89
imp 13916 13955
imp 13956 89
spec 13899 5 2386
mp 13916 2386 2386
= 775 1934
imp 13960 89
all 13961
imp 13962 89
= 7 499
imp 13964 89
all 13965
imp 13966 89
* 1 499
+ 13968 5
= 281 13969
imp 13970 89
all 13971
imp 13972 89
imp 13973 89
imp 13967 13974
imp 13975 89
* 940 479
s 13977
= 295 13978
imp 13979 89
all 13980
imp 13981 89
* 1 13978
+ 13983 6
= 281 13984
imp 13985 89
all 13986
imp 13987 89
imp 13988 89
imp 13982 13989
imp 13990 89
imp 8805 13991
= 7 13978
imp 13993 89
all 13994
imp 13995 89
+ 13983 5
= 281 13997
imp 13998 89
all 13999
imp 14000 89
imp 14001 89
imp 13996 14002
imp 14003 89
imp 8807 14004
imp 14005 89
imp 13992 14006
imp 14007 89
imp 13976 14008
imp 13963 14009
* 296 281
s 14011
= 295 14012
imp 14013 89
all 14014
imp 14015 89
* 1 14012
+ 14017 6
= 629 14018
imp 14019 89
all 14020
imp 14021 89
imp 14022 89
imp 14016 14023
imp 14024 89
imp 2722 14025
= 7 14012
imp 14027 89
all 14028
imp 14029 89
+ 14017 5
= 629 14031
imp 14032 89
all 14033
imp 14034 89
imp 14035 89
imp 14030 14036
imp 14037 89
imp 2724 14038
imp 14039 89
imp 14026 14040
imp 14041 89
imp 638 14042
imp 4456 14043
all 14044
spec 14045 5 2386
spec 14010 1 14046
= 12415 1115
imp 14048 89
all 14049
imp 14050 89
= 12470 5
imp 14052 89
all 14053
imp 14054 89
imp 14055 7319
imp 10823 14056
= 672 17
imp 14058 89
all 14059
imp 14060 89
imp 123 10986
imp 14061 14062
all 14063
spec 140 6 2386
spec 14064 281 14065
spec 14057 899 14066
mp 1022 14067 2386
spec 117 281 2386
mp 14051 14068 14069
mp 1119 14047 14070
mp 857 14071 2386
intro 14072
intro 14073
gen 14074
gen 14075
mp 13952 2386 14076
mp 13815 14077 2386
intro 14078
mp 13954 13959 14079
intro 14080
mp 13957 13958 14081
intro 14082
mp 13901 13902 14083
intro 14084
mp 8275 2386 14085
* 1123 17
s 14087
= 295 14088
imp 14089 89
all 14090
imp 14091 89
* 1 14088
+ 14093 6
= 127 14094
imp 14095 89
all 14096
imp 14097 89
imp 14098 89
imp 14092 14099
imp 14100 89
= 672 14088
imp 14102 89
all 14103
imp 14104 89
+ 14093 142
= 127 14106
imp 14107 89
all 14108
imp 14109 89
imp 14110 89
imp 14105 14111
imp 14112 89
* 1942 127
s 14114
= 2598 14115
imp 14116 89
all 14117
imp 14118 89
* 1 14115
+ 14120 479
= 142 14121
imp 14122 89
all 14123
imp 14124 89
imp 14125 89
imp 14119 14126
imp 14127 89
= 7 14115
imp 14129 89
all 14130
imp 14131 89
+ 14120 5
= 142 14133
imp 14134 89
all 14135
imp 14136 89
imp 14137 89
imp 14132 14138
imp 14139 89
imp 14140 12778
imp 14128 14141
* 4460 142
s 14143
= 184 14144
imp 14145 89
all 14146
imp 14147 89
* 1 14144
+ 14149 17
= 479 14150
imp 14151 89
all 14152
imp 14153 89
imp 14154 89
imp 14148 14155
imp 14156 89
= 7 14144
imp 14158 89
all 14159
imp 14160 89
+ 14149 5
= 479 14162
imp 14163 89
all 14164
imp 14165 89
imp 14166 89
imp 14161 14167
imp 14168 89
imp 14169 119
imp 14157 14170
all 14171
= 184 499
imp 14173 89
all 14174
imp 14175 89
+ 13968 17
= 281 14177
imp 14178 89
all 14179
imp 14180 89
imp 14181 89
imp 14176 14182
imp 14183 89
imp 13976 119
imp 14184 14185
all 14186
all 14187
= 629 573
imp 14189 89
all 14190
imp 14191 89
imp 14192 89
imp 571 14193
imp 14194 89
= 629 727
imp 14196 89
all 14197
imp 14198 89
imp 14199 89
imp 726 14200
imp 14201 89
imp 14202 119
imp 14195 14203
all 14204
all 14205
all 14206
spec 740 17 2386
spec 14207 5 14208
spec 14188 671 14209
spec 14172 127 14210
spec 14142 208 14211
mp 14113 14212 2386
imp 7524 14101
= 7 14088
imp 14215 89
all 14216
imp 14217 89
+ 14093 5
= 127 14219
imp 14220 89
all 14221
imp 14222 89
imp 14223 89
imp 14218 14224
imp 14225 89
imp 7525 14226
imp 14227 89
imp 14214 14228
= 2598 673
imp 14230 89
all 14231
imp 14232 89
= 2662 899
imp 14234 89
all 14235
imp 14236 89
* 899 127
s 14238
= 7 14239
imp 14240 89
all 14241
imp 14242 89
* 1 14239
+ 14244 5
= 142 14245
imp 14246 89
all 14247
imp 14248 89
imp 14249 89
imp 14243 14250
imp 14251 89
= 295 14115
imp 14253 89
all 14254
imp 14255 89
+ 14120 6
= 142 14257
imp 14258 89
all 14259
imp 14260 89
imp 14261 89
imp 14256 14262
imp 14263 89
imp 7880 14264
imp 7881 14140
imp 14266 89
imp 14265 14267
imp 14268 89
imp 14252 14269
imp 14237 14270
imp 1119 13949
all 14272
spec 14273 142 2386
spec 14271 1 14274
spec 107 671 2386
mp 14233 14275 14276
mp 13815 14277 2386
mp 14214 2386 2386
intro 14279
intro 14280
mp 14229 14278 14281
intro 14282
dne 14283
mp 7524 14284 2386
mp 14101 14213 14285
intro 14286
mp 13790 2386 14287
spec 14142 1 14211
mp 14113 14289 2386
mp 14227 2386 2386
intro 14291
intro 14292
mp 14229 14278 14293
intro 14294
dne 14295
mp 7525 14296 2386
mp 14226 14290 14297
intro 14298
mp 13791 14288 14299
intro 14300
mp 13794 14086 14301
intro 14302
mp 13797 13843 14303
intro 14304
mp 13842 2386 14305
intro 14306
gen 14307
mp 13817 13831 14308
intro 14309
dne 14310
intro 14311
mp 922 2386 2386
intro 14313
intro 14314
mp 924 2386 14315
intro 14316
dne 14317
mp 922 14312 14318
intro 14319
mp 906 2386 2386
intro 14321
intro 14322
mp 924 2386 14323
intro 14324
dne 14325
mp 906 14320 14326
intro 14327
mp 925 2386 2386
intro 14329
intro 14330
mp 927 2386 14331
intro 14332
dne 14333
mp 925 14328 14334
intro 14335
mp 261 2386 2386
intro 14337
intro 14338
mp 927 2386 14339
intro 14340
dne 14341
mp 261 14336 14342
intro 14343
mp 928 14344 2386
mp 13800 2386 14345
intro 14346
gen 14347
mp 930 2386 14348
intro 14349
dne 14350
mp 13789 2386 14351
intro 14352
gen 14353
mp 933 2386 14354
intro 14355
dne 14356
intro 14357
gen 14358
gen 14359
gen 14360
mp 1084 13788 14361
intro 14362
= 672 13903
imp 14364 89
all 14365
imp 14366 89
+ 13908 142
= 127 14368
imp 14369 89
all 14370
imp 14371 89
imp 14372 89
imp 14367 14373
imp 14374 89
= 7 13903
imp 14376 89
all 14377
imp 14378 89
+ 13908 5
= 127 14380
imp 14381 89
all 14382
imp 14383 89
imp 14384 89
imp 14379 14385
imp 14386 89
imp 14387 10772
imp 14375 14388
s 2543
= 184 14390
imp 14391 89
all 14392
imp 14393 89
* 1 14390
+ 14395 17
= 142 14396
imp 14397 89
all 14398
imp 14399 89
imp 14400 89
imp 14394 14401
imp 14402 89
= 7 14390
imp 14404 89
all 14405
imp 14406 89
+ 14395 5
= 142 14408
imp 14409 89
all 14410
imp 14411 89
imp 14412 89
imp 14407 14413
imp 14414 89
imp 14415 119
imp 14403 14416
all 14417
= 281 573
imp 14419 89
all 14420
imp 14421 89
imp 14422 89
imp 571 14423
imp 14424 89
= 281 727
imp 14426 89
all 14427
imp 14428 89
imp 14429 89
imp 726 14430
imp 14431 89
imp 14432 119
imp 14425 14433
all 14434
all 14435
all 14436
spec 740 5 2386
spec 14437 1 14438
spec 738 0 14439
spec 14418 17 14440
spec 14389 0 14441
mp 1003 14442 2386
mp 261 14443 2386
intro 14444
mp 1003 2386 2386
intro 14446
intro 14447
mp 1005 2386 14448
intro 14449
dne 14450
mp 1003 14445 14451
intro 14452
mp 991 2386 2386
intro 14454
intro 14455
mp 1005 2386 14456
intro 14457
dne 14458
mp 991 14453 14459
intro 14460
mp 1006 2386 2386
intro 14462
intro 14463
mp 1008 2386 14464
intro 14465
dne 14466
mp 1006 14461 14467
intro 14468
mp 1008 2386 14339
intro 14470
dne 14471
mp 261 14469 14472
intro 14473
mp 1009 14474 2386
mp 1221 2386 14475
intro 14476
gen 14477
mp 1011 2386 14478
intro 14479
dne 14480
mp 1241 2386 14481
intro 14482
gen 14483
mp 1014 2386 14484
intro 14485
dne 14486
intro 14487
gen 14488
gen 14489
mp 1018 14363 14490
intro 14491
imp 934 89
all 14493
imp 14494 89
imp 973 14495
all 14496
imp 1015 89
all 14498
imp 14499 89
ind 973
spec 14498 0 2386
spec 345 1 2386
mp 345 14502 14503
intro 14504
mp 14500 14501 14505
imp 1150 89
all 14507
imp 14508 89
spec 14507 1 2386
imp 1070 1150
imp 1065 14511
imp 903 1888
all 14513
all 14514
imp 14515 923
imp 14516 89
imp 14517 89
imp 261 14518
imp 14519 89
imp 14520 89
all 14521
imp 14522 89
imp 14523 89
all 14524
imp 14525 89
imp 313 14526
imp 3844 14527
all 14528
spec 938 17 2386
spec 14529 5 14530
spec 14512 1 14531
mp 895 14532 2386
mp 898 14533 2386
mp 934 14510 14534
intro 14535
mp 14509 2386 14536
intro 14537
spec 14507 208 2386
= 941 1125
imp 14540 89
all 14541
imp 14542 89
+ 1130 413
= 17 14544
imp 14545 89
all 14546
imp 14547 89
imp 14548 89
imp 14543 14549
imp 14550 89
imp 14551 89
imp 1122 14552
imp 14553 89
imp 14554 89
imp 261 14555
imp 14556 89
imp 14557 89
all 14558
imp 14559 89
imp 14560 89
all 14561
imp 14562 89
imp 1068 14563
imp 1065 14564
imp 14515 954
imp 14566 89
imp 14567 89
imp 261 14568
imp 14569 89
imp 14570 89
all 14571
imp 14572 89
imp 14573 89
all 14574
imp 14575 89
imp 293 14576
imp 3844 14577
all 14578
spec 969 17 2386
spec 14579 5 14580
spec 14565 1 14581
mp 895 14582 2386
mp 897 14583 2386
mp 965 14539 14584
intro 14585
mp 14509 2386 14586
intro 14587
mp 898 14538 14588
intro 14589
dne 14590
mp 14509 2386 14591
intro 14592
gen 14593
mp 972 2386 14594
intro 14595
dne 14596
intro 14597
gen 14598
mp 14497 14506 14599
gen 14600
mp 975 14492 14601
intro 14602
+ 1123 1
= 14604 1944
imp 14605 89
all 14606
imp 14607 89
+ 1949 673
= 17 14609
imp 14610 89
all 14611
imp 14612 89
imp 14613 89
imp 14608 14614
imp 14615 89
imp 14616 89
imp 1972 14617
imp 14618 89
imp 14619 89
imp 261 14620
imp 14621 89
imp 14622 89
all 14623
imp 14624 89
imp 14625 89
all 14626
imp 14627 89
= 7 496
imp 14629 89
all 14630
imp 14631 89
* 1 496
+ 14633 5
= 281 14634
imp 14635 89
all 14636
imp 14637 89
imp 14638 89
imp 14632 14639
imp 14640 89
imp 14641 280
imp 1938 14642
all 14643
all 14644
imp 14645 89
imp 14616 14646
imp 14647 89
imp 14648 89
all 14649
imp 14650 89
imp 14651 89
all 14652
imp 638 280
imp 4456 14654
all 14655
all 14656
imp 14657 89
imp 4475 14658
imp 14659 89
imp 14660 89
all 14661
imp 14662 89
imp 14663 89
all 14664
imp 14665 89
= 833 802
imp 14667 89
all 14668
imp 14669 89
imp 14670 89
imp 799 14671
imp 14672 89
imp 14673 280
imp 793 14674
all 14675
all 14676
imp 14677 89
imp 789 14678
imp 14679 89
imp 14680 89
all 14681
imp 14682 89
imp 14683 89
all 14684
imp 14685 89
all 14686
all 14687
spec 825 5 2386
spec 14688 1 14689
spec 823 413 14690
spec 14666 183 14691
+ 1942 1
= 14693 4462
imp 14694 89
all 14695
imp 14696 89
+ 4467 899
= 17 14698
imp 14699 89
all 14700
imp 14701 89
imp 14702 89
imp 14697 14703
imp 14704 89
imp 14705 89
imp 5589 14706
imp 14707 89
imp 14708 89
imp 261 14709
imp 14710 89
imp 14711 89
all 14712
imp 14713 89
imp 14714 89
all 14715
imp 14716 89
+ 4460 1
= 14718 7536
imp 14719 89
all 14720
imp 14721 89
+ 7541 1115
= 17 14723
imp 14724 89
all 14725
imp 14726 89
imp 14727 89
imp 14722 14728
imp 14729 89
imp 14730 89
imp 7533 14731
imp 14732 89
imp 14733 89
imp 261 14734
imp 14735 89
imp 14736 89
all 14737
imp 14738 89
imp 14739 89
all 14740
imp 14741 89
imp 7880 14616
= 2598 1944
imp 14744 89
all 14745
imp 14746 89
+ 1949 479
= 17 14748
imp 14749 89
all 14750
imp 14751 89
imp 14752 89
imp 14747 14753
imp 14754 89
imp 7881 14755
imp 14756 89
imp 14743 14757
imp 14758 89
= 127 254
imp 14760 89
all 14761
imp 14762 89
imp 14763 89
imp 252 14764
imp 14765 89
= 479 304
imp 14767 89
all 14768
imp 14769 89
imp 14770 89
imp 302 14771
imp 14772 89
imp 2722 14773
= 479 318
imp 14775 89
all 14776
imp 14777 89
imp 14778 89
imp 317 14779
imp 14780 89
imp 2724 14781
imp 14782 89
imp 14774 14783
imp 14784 89
imp 13824 14785
imp 4456 14786
all 14787
all 14788
= 127 14698
imp 14790 89
all 14791
imp 14792 89
imp 14793 89
imp 14697 14794
imp 14795 89
imp 14796 89
imp 14789 14797
imp 14798 89
imp 14799 89
imp 14766 14800
imp 14801 89
imp 14802 89
all 14803
imp 14804 89
spec 14740 5 2386
spec 14803 1 2386
= 246 14390
imp 14808 89
all 14809
imp 14810 89
+ 14395 0
= 142 14812
imp 14813 89
all 14814
imp 14815 89
imp 14816 89
imp 14811 14817
imp 14818 89
= 246 899
imp 14820 89
all 14821
imp 14822 89
= 246 1115
imp 14824 89
all 14825
imp 14826 89
* 51 142
s 14828
= 7 14829
imp 14830 89
all 14831
imp 14832 89
* 1 14829
+ 14834 5
= 479 14835
imp 14836 89
all 14837
imp 14838 89
imp 14839 89
imp 14833 14840
imp 14841 89
imp 14842 14387
imp 14827 14843
spec 14644 0 2386
spec 14844 0 14845
spec 350 479 2386
mp 14823 14846 14847
mp 14819 14848 2386
mp 261 2386 14849
= 5 629
imp 14851 89
* 296 479
s 14853
= 295 14854
imp 14855 89
all 14856
imp 14857 89
* 1 14854
+ 14859 6
= 281 14860
imp 14861 89
all 14862
imp 14863 89
imp 14864 89
imp 14858 14865
imp 14866 89
= 7175 1934
imp 14868 89
all 14869
imp 14870 89
= 941 4452
imp 14872 89
all 14873
imp 14874 89
* 940 281
s 14876
= 7 14877
imp 14878 89
all 14879
imp 14880 89
* 1 14877
+ 14882 5
= 629 14883
imp 14884 89
all 14885
imp 14886 89
imp 14887 89
imp 14881 14888
imp 14889 89
* 940 142
s 14891
= 7 14892
imp 14893 89
all 14894
imp 14895 89
* 1 14892
+ 14897 5
= 479 14898
imp 14899 89
all 14900
imp 14901 89
imp 14902 89
imp 14896 14903
imp 14904 89
imp 14890 14905
imp 14875 14906
imp 809 14641
imp 7530 14908
all 14909
spec 14910 6 2386
spec 14907 208 14911
= 941 6
imp 14913 89
all 14914
imp 14915 89
imp 7319 14916
spec 190 6 2386
spec 14917 629 14918
mp 1830 14919 2386
mp 14871 14912 14920
imp 1881 14867
= 7 14854
imp 14923 89
all 14924
imp 14925 89
+ 14859 5
= 281 14927
imp 14928 89
all 14929
imp 14930 89
imp 14931 89
imp 14926 14932
imp 14933 89
imp 1883 14934
imp 14935 89
imp 14922 14936
* 413 281
s 14938
= 7 14939
imp 14940 89
all 14941
imp 14942 89
* 1 14939
+ 14944 5
= 629 14945
imp 14946 89
all 14947
imp 14948 89
imp 14949 89
imp 14943 14950
imp 14951 89
imp 2720 1066
all 14953
= 295 14877
imp 14955 89
all 14956
imp 14957 89
+ 14882 6
= 629 14959
imp 14960 89
all 14961
imp 14962 89
imp 14963 89
imp 14958 14964
imp 14965 89
imp 14954 14966
imp 14954 89
imp 14968 14890
imp 14969 89
imp 14967 14970
imp 14971 89
imp 14952 14972
imp 10848 14973
* 296 629
s 14975
= 295 14976
imp 14977 89
all 14978
imp 14979 89
* 1 14976
+ 14981 6
= 800 14982
imp 14983 89
all 14984
imp 14985 89
imp 14986 89
imp 14980 14987
imp 14988 89
imp 4417 14989
= 7 14976
imp 14991 89
all 14992
imp 14993 89
+ 14981 5
= 800 14995
imp 14996 89
all 14997
imp 14998 89
imp 14999 89
imp 14994 15000
imp 15001 89
imp 4419 15002
imp 15003 89
imp 14990 15004
imp 15005 89
imp 809 15006
imp 2716 15007
all 15008
spec 15009 5 2386
spec 14974 1 15010
mp 1830 15011 2386
all 14910
imp 7693 843
all 15014
all 15015
= 775 4452
imp 15017 89
all 15018
imp 15019 89
imp 734 14952
imp 15020 15021
imp 15016 15022
s 2764
= 184 15024
imp 15025 89
all 15026
imp 15027 89
* 183 833
s 15029
= 7 15030
imp 15031 89
all 15032
imp 15033 89
* 1 15030
+ 15035 5
= 1671 15036
imp 15037 89
all 15038
imp 15039 89
imp 15040 89
imp 15034 15041
imp 15042 89
imp 15043 809
imp 15028 15044
all 15045
all 15046
imp 14641 809
imp 7530 15048
imp 15047 15049
all 15050
* 183 1671
s 15052
= 7 15053
imp 15054 89
all 15055
imp 15056 89
* 1 15053
+ 15058 5
= 1831 15059
imp 15060 89
all 15061
imp 15062 89
imp 15063 89
imp 15057 15064
imp 15065 89
imp 15066 842
imp 622 15067
all 15068
all 15069
imp 638 842
imp 850 15071
imp 15070 15072
all 15073
all 15074
* 183 1831
s 15076
= 7 15077
imp 15078 89
all 15079
imp 15080 89
* 1 15077
+ 15082 5
= 2764 15083
imp 15084 89
all 15085
imp 15086 89
imp 15087 89
imp 15081 15088
imp 15089 89
= 1671 631
imp 15091 89
all 15092
imp 15093 89
imp 15094 89
imp 628 15095
imp 15096 89
imp 15090 15097
imp 622 15098
all 15099
all 15100
= 800 753
imp 15102 89
all 15103
imp 15104 89
imp 15105 89
imp 751 15106
imp 15107 89
imp 15108 15043
imp 850 15109
imp 15101 15110
all 15111
all 15112
all 15113
* 183 2764
s 15115
= 7 15116
imp 15117 89
all 15118
imp 15119 89
* 1 15116
+ 15121 5
= 2839 15122
imp 15123 89
all 15124
imp 15125 89
imp 15126 89
imp 15120 15127
imp 15128 89
imp 15129 638
imp 622 15130
all 15131
all 15132
imp 857 15066
imp 850 15134
imp 15133 15135
all 15136
all 15137
all 15138
all 15139
= 6101 835
imp 15141 89
all 15142
imp 15143 89
imp 15144 89
imp 832 15145
imp 15146 89
imp 15147 638
imp 622 15148
all 15149
all 15150
= 2764 631
imp 15152 89
all 15153
imp 15154 89
imp 15155 89
imp 628 15156
imp 15157 89
imp 857 15158
imp 850 15159
imp 15151 15160
all 15161
all 15162
all 15163
all 15164
all 15165
spec 866 479 2386
spec 15166 142 15167
spec 15140 127 15168
spec 15114 17 15169
spec 15075 1115 15170
spec 15051 5 15171
spec 15023 1 15172
mp 15013 15173 2386
mp 1938 15174 2386
mp 280 15175 2386
mp 14641 15012 15176
mp 14922 2386 2386
intro 15178
intro 15179
mp 14937 15177 15180
intro 15181
dne 15182
mp 1881 15183 2386
mp 14867 14921 15184
intro 15185
mp 1882 2386 15186
spec 14907 1 14911
mp 14871 15188 14920
mp 14935 2386 2386
intro 15190
intro 15191
mp 14937 15177 15192
intro 15193
dne 15194
mp 1883 15195 2386
mp 14934 15189 15196
intro 15197
mp 1884 15187 15198
intro 15199
intro 15200
= 25 800
imp 15202 89
all 15203
imp 15204 89
imp 1455 7319
imp 136 15206
spec 225 5 2386
spec 15207 629 15208
= 775 6
imp 15210 89
all 15211
imp 15212 89
imp 15213 136
spec 382 5 2386
spec 15214 629 15215
mp 1938 15216 2386
mp 15205 15209 15217
mp 14852 15218 2386
mp 1830 15201 15219
mp 1887 2386 15220
intro 15221
imp 2720 1177
all 15223
* 294 142
s 15225
= 7175 15226
imp 15227 89
all 15228
imp 15229 89
* 1 15226
+ 15231 183
= 479 15232
imp 15233 89
all 15234
imp 15235 89
imp 15236 89
imp 15230 15237
imp 15238 89
imp 15224 15239
imp 15224 89
= 184 15226
imp 15242 89
all 15243
imp 15244 89
+ 15231 17
= 479 15246
imp 15247 89
all 15248
imp 15249 89
imp 15250 89
imp 15245 15251
imp 15252 89
imp 15241 15253
imp 15254 89
imp 15240 15255
imp 15256 89
subst 1242 5 629 2386 4567
imp 1879 290
imp 2720 15259
all 15260
* 7697 142
s 15262
= 295 15263
imp 15264 89
all 15265
imp 15266 89
* 1 15263
+ 15268 6
= 479 15269
imp 15270 89
all 15271
imp 15272 89
imp 15273 89
imp 15267 15274
imp 15275 89
imp 15261 15276
imp 15261 89
= 7 15263
imp 15279 89
all 15280
imp 15281 89
+ 15268 5
= 479 15283
imp 15284 89
all 15285
imp 15286 89
imp 15287 89
imp 15282 15288
imp 15289 89
imp 15278 15290
imp 15291 89
imp 15277 15292
imp 15293 89
* 1934 127
s 15295
= 7 15296
imp 15297 89
all 15298
imp 15299 89
* 1 15296
+ 15301 5
= 142 15302
imp 15303 89
all 15304
imp 15305 89
imp 15306 89
imp 15300 15307
imp 15308 89
= 11127 15296
imp 15310 89
all 15311
imp 15312 89
+ 15301 629
= 142 15314
imp 15315 89
all 15316
imp 15317 89
imp 15318 89
imp 15313 15319
imp 15320 89
+ 1934 1
* 4452 142
s 15323
= 15322 15324
imp 15325 89
all 15326
imp 15327 89
* 1 15324
+ 15329 800
= 479 15330
imp 15331 89
all 15332
imp 15333 89
imp 15334 89
imp 15328 15335
imp 15336 89
= 7 15324
imp 15338 89
all 15339
imp 15340 89
+ 15329 5
= 479 15342
imp 15343 89
all 15344
imp 15345 89
imp 15346 89
imp 15341 15347
imp 15348 89
imp 15349 11158
imp 15337 15350
* 7526 479
s 15352
= 184 15353
imp 15354 89
all 15355
imp 15356 89
* 1 15353
+ 15358 17
= 281 15359
imp 15360 89
all 15361
imp 15362 89
imp 15363 89
imp 15357 15364
imp 15365 89
= 7 15353
imp 15367 89
all 15368
imp 15369 89
+ 15358 5
= 281 15371
imp 15372 89
all 15373
imp 15374 89
imp 15375 89
imp 15370 15376
imp 15377 89
imp 15378 119
imp 15366 15379
all 15380
= 184 14939
imp 15382 89
all 15383
imp 15384 89
+ 14944 17
= 629 15386
imp 15387 89
all 15388
imp 15389 89
imp 15390 89
imp 15385 15391
imp 15392 89
imp 14952 119
imp 15393 15394
all 15395
all 15396
= 800 573
imp 15398 89
all 15399
imp 15400 89
imp 15401 89
imp 571 15402
imp 15403 89
= 800 727
imp 15405 89
all 15406
imp 15407 89
imp 15408 89
imp 726 15409
imp 15410 89
imp 15411 119
imp 15404 15412
all 15413
all 15414
all 15415
spec 740 127 2386
spec 15416 17 15417
spec 15397 629 15418
spec 15381 281 15419
spec 15351 1 15420
* 1934 479
s 15422
= 11127 15423
imp 15424 89
all 15425
imp 15426 89
* 1 15423
+ 15428 629
= 281 15429
imp 15430 89
all 15431
imp 15432 89
imp 15433 89
imp 15427 15434
imp 15435 89
= 15322 1934
imp 15437 89
all 15438
imp 15439 89
+ 4452 1
= 15441 4452
imp 15442 89
all 15443
imp 15444 89
* 4452 281
s 15446
= 7 15447
imp 15448 89
all 15449
imp 15450 89
* 1 15447
+ 15452 5
= 629 15453
imp 15454 89
all 15455
imp 15456 89
imp 15457 89
imp 15451 15458
imp 15459 89
imp 15460 15349
imp 15445 15461
spec 14910 629 2386
spec 15462 281 15463
spec 107 1115 2386
mp 15440 15464 15465
mp 15436 15466 2386
mp 15321 15421 15467
= 184 536
imp 15469 89
all 15470
imp 15471 89
* 1 536
+ 15473 17
= 479 15474
imp 15475 89
all 15476
imp 15477 89
imp 15478 89
imp 15472 15479
imp 15480 89
subst 15481 5 629 2386 2386
mp 15309 15468 15482
subst 15294 281 1 15483 2386
subst 15257 629 5 15258 15484
mp 1887 2386 15485
intro 15486
mp 14852 15222 15487
intro 15488
dne 15489
intro 15490
intro 15491
gen 15492
gen 15493
mp 1972 2386 15494
mp 14616 15495 2386
intro 15496
mp 14619 14850 15497
intro 15498
mp 14622 14807 15499
intro 15500
mp 14805 14806 15501
intro 15502
intro 15503
mp 14743 2386 2387
mp 7880 2386 2386
intro 15506
dne 15507
intro 15508
mp 14756 15505 15509
intro 15510
mp 14759 15504 15511
intro 15512
mp 14645 2386 2386
intro 15514
intro 15515
mp 14647 2386 15516
intro 15517
dne 15518
mp 14645 15513 15519
intro 15520
mp 14616 2386 2386
intro 15522
intro 15523
mp 14647 2386 15524
intro 15525
dne 15526
mp 14616 15521 15527
intro 15528
mp 14648 15529 2386
mp 14742 2386 15530
intro 15531
gen 15532
mp 14650 2386 15533
intro 15534
dne 15535
mp 14717 2386 15536
intro 15537
gen 15538
mp 14653 14692 15539
intro 15540
dne 15541
intro 15542
mp 789 2386 2386
intro 15544
intro 15545
mp 885 2386 15546
intro 15547
dne 15548
mp 789 15543 15549
intro 15550
mp 883 2386 2386
intro 15552
intro 15553
mp 885 2386 15554
intro 15555
dne 15556
mp 883 15551 15557
intro 15558
mp 886 2386 2386
intro 15560
intro 15561
mp 888 2386 15562
intro 15563
dne 15564
mp 886 15559 15565
intro 15566
mp 888 2386 14339
intro 15568
dne 15569
mp 261 15567 15570
intro 15571
mp 889 15572 2386
mp 14628 2386 15573
intro 15574
gen 15575
mp 891 2386 15576
intro 15577
dne 15578
mp 13361 2386 15579
intro 15580
gen 15581
mp 894 2386 15582
intro 15583
dne 15584
intro 15585
intro 15586
gen 15587
gen 15588
gen 15589
mp 970 14603 15590
intro 15591
imp 14755 89
imp 1972 15593
imp 15594 89
imp 15595 89
imp 261 15596
imp 15597 89
imp 15598 89
all 15599
imp 15600 89
imp 15601 89
all 15602
imp 15603 89
imp 14755 14646
imp 15605 89
imp 15606 89
all 15607
imp 15608 89
imp 15609 89
all 15610
spec 14666 17 14691
= 2662 4462
imp 15613 89
all 15614
imp 15615 89
+ 4467 281
= 17 15617
imp 15618 89
all 15619
imp 15620 89
imp 15621 89
imp 15616 15622
imp 15623 89
imp 15624 89
imp 5589 15625
imp 15626 89
imp 15627 89
imp 261 15628
imp 15629 89
imp 15630 89
all 15631
imp 15632 89
imp 15633 89
all 15634
imp 15635 89
= 11127 7536
imp 15637 89
all 15638
imp 15639 89
+ 7541 629
= 17 15641
imp 15642 89
all 15643
imp 15644 89
imp 15645 89
imp 15640 15646
imp 15647 89
imp 15648 89
imp 7533 15649
imp 15650 89
imp 15651 89
imp 261 15652
imp 15653 89
imp 15654 89
all 15655
imp 15656 89
imp 15657 89
all 15658
imp 15659 89
= 127 15617
imp 15661 89
all 15662
imp 15663 89
imp 15664 89
imp 15616 15665
imp 15666 89
imp 15667 89
imp 14789 15668
imp 15669 89
imp 15670 89
imp 14766 15671
imp 15672 89
imp 15673 89
all 15674
imp 15675 89
spec 15658 5 2386
spec 15674 1 2386
mp 14755 15495 2386
intro 15679
mp 15595 14850 15680
intro 15681
mp 15598 15678 15682
intro 15683
mp 15676 15677 15684
intro 15685
intro 15686
mp 14743 2386 15509
mp 14756 15688 2387
intro 15689
mp 14759 15687 15690
intro 15691
mp 15605 2386 15516
intro 15693
dne 15694
mp 14645 15692 15695
intro 15696
mp 14755 2386 2386
intro 15698
intro 15699
mp 15605 2386 15700
intro 15701
dne 15702
mp 14755 15697 15703
intro 15704
mp 15606 15705 2386
mp 15660 2386 15706
intro 15707
gen 15708
mp 15608 2386 15709
intro 15710
dne 15711
mp 15636 2386 15712
intro 15713
gen 15714
mp 15611 15612 15715
intro 15716
dne 15717
intro 15718
mp 789 15719 15549
intro 15720
mp 883 15721 15557
intro 15722
mp 886 15723 15565
intro 15724
mp 261 15725 15570
intro 15726
mp 889 15727 2386
mp 15604 2386 15728
intro 15729
gen 15730
mp 891 2386 15731
intro 15732
dne 15733
mp 13485 2386 15734
intro 15735
gen 15736
mp 894 2386 15737
intro 15738
dne 15739
intro 15740
intro 15741
gen 15742
gen 15743
gen 15744
mp 939 15592 15745
intro 15746
* 413 629
s 15748
= 7 15749
imp 15750 89
all 15751
imp 15752 89
* 1 15749
+ 15754 5
= 800 15755
imp 15756 89
all 15757
imp 15758 89
imp 15759 89
imp 15753 15760
imp 15761 89
imp 15762 89
all 15763
imp 842 89
all 15765
imp 15766 89
= 1671 273
imp 15768 89
all 15769
imp 15770 89
imp 15771 89
imp 271 15772
imp 15773 89
imp 15774 89
all 15775
imp 15776 89
all 15777
spec 450 281 2386
spec 15778 479 15779
spec 15767 5 15780
= 184 15749
imp 15782 89
all 15783
imp 15784 89
+ 15754 17
= 800 15786
imp 15787 89
all 15788
imp 15789 89
imp 15790 89
imp 15785 15791
imp 15792 89
* 671 800
s 15794
= 7 15795
imp 15796 89
all 15797
imp 15798 89
* 1 15795
+ 15800 5
= 833 15801
imp 15802 89
all 15803
imp 15804 89
imp 15805 89
imp 15799 15806
imp 15807 89
* 671 281
s 15809
= 184 15810
imp 15811 89
all 15812
imp 15813 89
* 1 15810
+ 15815 17
= 629 15816
imp 15817 89
all 15818
imp 15819 89
imp 15820 89
imp 15814 15821
imp 15822 89
= 7 15810
imp 15824 89
all 15825
imp 15826 89
+ 15815 5
= 629 15828
imp 15829 89
all 15830
imp 15831 89
imp 15832 89
imp 15827 15833
imp 15834 89
imp 15835 119
imp 15823 15836
s 3483
= 184 15838
imp 15839 89
all 15840
imp 15841 89
* 1 15838
+ 15843 17
= 800 15844
imp 15845 89
all 15846
imp 15847 89
imp 15848 89
imp 15842 15849
imp 15850 89
= 7 15838
imp 15852 89
all 15853
imp 15854 89
+ 15843 5
= 800 15856
imp 15857 89
all 15858
imp 15859 89
imp 15860 89
imp 15855 15861
imp 15862 89
imp 15863 119
imp 15851 15864
all 15865
* 413 800
s 15867
= 184 15868
imp 15869 89
all 15870
imp 15871 89
* 1 15868
+ 15873 17
= 833 15874
imp 15875 89
all 15876
imp 15877 89
imp 15878 89
imp 15872 15879
imp 15880 89
= 7 15868
imp 15882 89
all 15883
imp 15884 89
+ 15873 5
= 833 15886
imp 15887 89
all 15888
imp 15889 89
imp 15890 89
imp 15885 15891
imp 15892 89
imp 15893 119
imp 15881 15894
all 15895
all 15896
= 1671 573
imp 15898 89
all 15899
imp 15900 89
imp 15901 89
imp 571 15902
imp 15903 89
= 1671 727
imp 15905 89
all 15906
imp 15907 89
imp 15908 89
imp 726 15909
imp 15910 89
imp 15911 119
imp 15904 15912
all 15913
all 15914
all 15915
spec 740 479 2386
spec 15916 142 15917
spec 15897 17 15918
spec 15866 1 15919
spec 15837 5 15920
= 775 142
imp 15922 89
all 15923
imp 15924 89
= 672 479
imp 15926 89
all 15927
imp 15928 89
imp 15808 15835
imp 15929 15930
imp 793 15044
all 15932
spec 15933 17 2386
spec 15931 1 15934
mp 15925 15935 2386
mp 15762 15936 2386
mp 13976 15921 15937
mp 14184 15938 2386
subst 15808 1 5 15939 2386
mp 15793 2386 15940
intro 15941
gen 15942
mp 15764 15781 15943
intro 15944
dne 15945
intro 15946
intro 15947
intro 15948
gen 15949
gen 15950
gen 15951
gen 15952
gen 15953
gen 15954
gen 15955
mp 867 15747 15956
intro 15957
imp 478 398
imp 359 15959
all 15960
+ 479 17
+ 15962 1
= 15963 5
imp 15964 89
all 15965
imp 15966 89
imp 15967 89
imp 15961 15968
imp 15969 89
imp 15970 89
imp 359 15971
imp 15972 89
imp 15973 89
all 15974
+ 3853 1
= 15976 5
imp 15977 89
all 15978
imp 15979 89
imp 15980 89
imp 401 15981
imp 15982 89
imp 15983 89
imp 359 15984
imp 15985 89
imp 15986 89
all 15987
imp 15988 89
spec 411 128 2386
spec 15989 5 15990
imp 842 280
imp 1022 15992
all 15993
all 15994
imp 15995 89
imp 1096 15996
imp 15997 89
imp 15998 89
all 15999
imp 16000 89
imp 16001 89
all 16002
imp 16003 89
imp 809 760
imp 793 16005
all 16006
all 16007
imp 16008 89
all 16009
= 8 479
imp 16011 89
all 16012
imp 16013 89
imp 16014 398
imp 359 16015
all 16016
imp 842 760
imp 1022 16018
all 16019
all 16020
imp 16021 89
all 16022
imp 16023 89
imp 7196 16024
imp 16017 16025
imp 359 16026
= 12415 5
imp 16028 89
all 16029
imp 16030 89
imp 15043 760
imp 622 16032
all 16033
all 16034
imp 16035 89
all 16036
imp 16037 89
imp 16031 16038
imp 401 16039
imp 359 16040
all 16041
= 1831 631
imp 16043 89
all 16044
imp 16045 89
imp 16046 89
imp 628 16047
imp 16048 89
imp 16049 760
imp 622 16050
all 16051
all 16052
imp 16053 89
all 16054
imp 16055 89
imp 14055 16056
imp 401 16057
imp 359 16058
all 16059
all 16060
spec 773 142 2386
spec 16061 127 16062
spec 16042 17 16063
spec 16027 1 16064
mp 359 16065 2386
mp 15961 16066 2386
= 4612 15962
imp 16068 89
all 16069
imp 16070 89
= 4624 3853
imp 16072 89
all 16073
imp 16074 89
imp 15980 7196
imp 16075 16076
= 12415 17
imp 16078 89
all 16079
imp 16080 89
imp 123 16031
imp 16081 16082
all 16083
spec 140 142 2386
spec 16084 4683 16085
spec 16077 1 16086
= 4683 4683
spec 16069 5 2386
refl 4683
law 16090
mp 16088 16089 16091
intro 16092
mp 16071 16087 16093
mp 15967 16094 2386
mp 7373 16067 16095
imp 15043 280
imp 1830 16097
all 16098
all 16099
imp 16100 89
imp 2610 16101
imp 16102 89
imp 16103 89
all 16104
imp 16105 89
imp 16106 89
all 16107
imp 16108 89
* 673 127
s 16110
= 672 16111
imp 16112 89
all 16113
imp 16114 89
* 1 16111
+ 16116 142
= 5 16117
imp 16118 89
all 16119
imp 16120 89
imp 16121 89
imp 16115 16122
imp 16123 89
= 142 14634
imp 16125 89
all 16126
imp 16127 89
imp 16128 89
imp 14632 16129
imp 16130 89
= 127 14634
imp 16132 89
all 16133
imp 16134 89
imp 16135 89
imp 14632 16136
imp 16137 89
imp 16131 16138
imp 1022 16139
all 16140
all 16141
imp 16142 89
imp 16124 16143
imp 16144 89
imp 16145 89
all 16146
imp 16014 289
imp 359 16148
all 16149
imp 11033 608
imp 359 16151
all 16152
* 899 142
s 16154
= 184 16155
imp 16156 89
all 16157
imp 16158 89
* 1 16155
+ 16160 17
= 5 16161
imp 16162 89
all 16163
imp 16164 89
imp 16165 89
imp 16159 16166
imp 16167 89
= 479 631
imp 16169 89
all 16170
imp 16171 89
imp 16172 89
imp 628 16173
imp 16174 89
imp 16175 645
imp 1830 16176
all 16177
all 16178
imp 16179 89
imp 16168 16180
imp 16181 89
imp 16182 89
all 16183
imp 16184 89
imp 394 16185
imp 16153 16186
imp 604 16187
imp 394 483
imp 359 16189
all 16190
= 5 14177
imp 16192 89
all 16193
imp 16194 89
imp 16195 89
imp 14176 16196
imp 16197 89
= 281 802
imp 16199 89
all 16200
imp 16201 89
imp 16202 89
imp 799 16203
imp 16204 89
= 127 802
imp 16206 89
all 16207
imp 16208 89
imp 16209 89
imp 799 16210
imp 16211 89
imp 16205 16212
imp 622 16213
all 16214
all 16215
imp 16216 89
imp 16198 16217
imp 16218 89
imp 16219 89
all 16220
imp 16221 89
imp 478 16222
imp 16191 16223
imp 474 16224
all 16225
spec 661 1 2386
spec 660 5 16227
spec 16226 127 16228
spec 16188 17 16229
mp 355 16230 2386
mp 16150 16231 2386
= 15976 17
imp 16233 89
all 16234
imp 16235 89
= 128 3853
imp 16237 89
all 16238
imp 16239 89
= 143 3856
imp 16241 89
all 16242
imp 16243 89
+ 3856 1
= 16245 5
imp 16246 89
all 16247
imp 16248 89
imp 16249 745
imp 16244 16250
spec 7376 15962 7377
spec 16251 5 16252
+ 17 479
= 16254 15962
spec 16238 479 2386
spec 2538 479 2539
mp 16255 16256 16257
intro 16258
mp 16240 16253 16259
mp 16236 16260 2386
mp 132 16232 16261
imp 15066 280
imp 2658 16263
all 16264
all 16265
imp 16266 89
imp 2677 16267
imp 16268 89
imp 16269 89
all 16270
imp 16271 89
imp 16272 89
all 16273
imp 16274 89
spec 16273 1 2386
imp 842 16138
imp 1022 16277
all 16278
all 16279
imp 16280 89
imp 16124 16281
imp 16282 89
spec 16104 17 2386
mp 16124 2386 2386
= 479 14945
imp 16286 89
all 16287
imp 16288 89
imp 16289 89
imp 14943 16290
imp 16291 89
= 142 14945
imp 16293 89
all 16294
imp 16295 89
imp 16296 89
imp 14943 16297
imp 16298 89
imp 16292 16299
imp 10823 16300
= 479 802
imp 16302 89
all 16303
imp 16304 89
imp 16305 89
imp 799 16306
imp 16307 89
imp 16205 16308
imp 2658 16309
all 16310
spec 16311 5 2386
spec 16301 1 16312
mp 1022 16313 2386
* 413 833
s 16315
= 7 16316
imp 16317 89
all 16318
imp 16319 89
* 1 16316
+ 16321 5
= 1671 16322
imp 16323 89
all 16324
imp 16325 89
imp 16326 89
imp 16320 16327
imp 16328 89
imp 16329 16292
imp 10823 16330
imp 15066 16205
imp 2658 16332
all 16333
spec 16334 5 2386
spec 16331 1 16335
mp 1022 16336 2386
mp 842 16337 2386
mp 16131 16314 16338
intro 16339
intro 16340
gen 16341
gen 16342
mp 16280 16285 16343
intro 16344
mp 16283 16284 16345
intro 16346
mp 16106 16276 16347
intro 16348
intro 16349
mp 16142 2386 2386
intro 16351
intro 16352
mp 16144 2386 16353
intro 16354
dne 16355
mp 16142 16350 16356
intro 16357
intro 16285
intro 16359
mp 16144 2386 16360
intro 16361
dne 16362
mp 16124 16358 16363
intro 16364
mp 16145 16365 2386
mp 16275 2386 16366
intro 16367
gen 16368
mp 16147 16262 16369
intro 16370
dne 16371
mp 16109 2386 16372
intro 16373
gen 16374
mp 16010 16096 16375
intro 16376
dne 16377
intro 16378
mp 15967 2386 2386
intro 16380
intro 16381
mp 15969 2386 16382
intro 16383
dne 16384
mp 15967 16379 16385
intro 16386
mp 15961 2386 2386
intro 16388
intro 16389
mp 15969 2386 16390
intro 16391
dne 16392
mp 15961 16387 16393
intro 16394
mp 15970 2386 2386
intro 16396
intro 16397
mp 15972 2386 16398
intro 16399
dne 16400
mp 15970 16395 16401
intro 16402
mp 359 2386 2386
intro 16404
intro 16405
mp 15972 2386 16406
intro 16407
dne 16408
mp 359 16403 16409
intro 16410
mp 15973 16411 2386
mp 16004 2386 16412
intro 16413
gen 16414
mp 15975 15991 16415
intro 16416
dne 16417
gen 16418
gen 16419
gen 16420
gen 16421
mp 826 15958 16422
intro 16423
imp 809 16138
imp 1497 16425
all 16426
all 16427
imp 16428 89
all 16429
imp 16430 89
imp 394 16431
all 16432
spec 16432 5 2386
mp 10010 16434 10036
intro 16435
= 184 671
imp 16437 89
all 16438
imp 16439 89
imp 16440 16425
all 16441
all 16442
imp 16443 89
all 16444
imp 16445 89
imp 534 16446
imp 16432 16447
all 16448
= 2 17
imp 16450 89
all 16451
imp 16452 89
imp 265 761
all 16454
all 16455
imp 16456 89
all 16457
imp 16458 89
imp 16453 16459
ind 16432
= 0 273
imp 16462 89
all 16463
imp 16464 89
imp 16465 89
imp 271 16466
imp 16467 89
imp 14641 16468
imp 265 16469
all 16470
all 16471
spec 16457 0 2386
= 184 17
imp 16474 89
all 16475
imp 16476 89
spec 196 5 2386
= 775 0
imp 16479 89
all 16480
imp 16481 89
imp 112 7319
imp 16482 16483
spec 14064 0 14065
spec 16484 5 16485
mp 265 16486 2386
spec 112 5 2386
mp 16453 16487 16488
mp 16477 16478 16489
intro 16490
dne 16491
intro 16492
intro 16493
gen 16494
gen 16495
mp 16472 16473 16496
intro 16497
intro 16498
mp 16460 16461 16499
mp 394 2386 2386
= 184 673
imp 16502 89
all 16503
imp 16504 89
imp 842 645
imp 16505 16506
all 16507
all 16508
imp 16509 89
all 16510
imp 16511 89
imp 14952 89
all 16513
imp 809 89
all 16515
imp 16516 89
= 833 273
imp 16518 89
all 16519
imp 16520 89
imp 16521 89
imp 271 16522
imp 16523 89
imp 16524 89
all 16525
imp 16526 89
all 16527
spec 450 479 2386
spec 16528 142 16529
spec 16517 5 16530
imp 15043 16212
imp 903 16532
all 16533
all 16534
imp 16535 89
all 16536
imp 16537 89
= 184 3627
imp 16539 89
all 16540
imp 16541 89
* 1 3627
+ 16543 17
= 5 16544
imp 16545 89
all 16546
imp 16547 89
imp 16548 89
imp 16542 16549
imp 16550 89
imp 16308 16212
imp 793 16552
all 16553
all 16554
imp 16555 89
imp 16551 16556
imp 16557 89
imp 16558 89
all 16559
imp 16014 285
imp 359 16561
all 16562
* 673 281
s 16564
= 184 16565
imp 16566 89
all 16567
imp 16568 89
* 1 16565
+ 16570 17
= 5 16571
imp 16572 89
all 16573
imp 16574 89
imp 16575 89
imp 16569 16576
imp 16577 89
= 281 835
imp 16579 89
all 16580
imp 16581 89
imp 16582 89
imp 832 16583
imp 16584 89
= 127 835
imp 16586 89
all 16587
imp 16588 89
imp 16589 89
imp 832 16590
imp 16591 89
imp 16585 16592
imp 1022 16593
all 16594
all 16595
imp 16596 89
imp 16578 16597
imp 16598 89
imp 16599 89
all 16600
imp 16601 89
imp 16014 16602
imp 16563 16603
imp 10186 16604
imp 394 979
imp 359 16606
all 16607
= 5 15786
imp 16609 89
all 16610
imp 16611 89
imp 16612 89
imp 15785 16613
imp 16614 89
= 629 15036
imp 16616 89
all 16617
imp 16618 89
imp 16619 89
imp 15034 16620
imp 16621 89
= 127 15036
imp 16623 89
all 16624
imp 16625 89
imp 16626 89
imp 15034 16627
imp 16628 89
imp 16622 16629
imp 622 16630
all 16631
all 16632
imp 16633 89
imp 16615 16634
imp 16635 89
imp 16636 89
all 16637
imp 16638 89
imp 11033 16639
imp 16608 16640
imp 10215 16641
all 16642
= 800 631
imp 16644 89
all 16645
imp 16646 89
imp 16647 89
imp 628 16648
imp 16649 89
imp 16650 645
imp 622 16651
all 16652
all 16653
imp 16654 89
imp 618 16655
imp 16656 89
imp 16657 89
all 16658
imp 16659 89
imp 394 16660
imp 611 16661
imp 604 16662
all 16663
all 16664
spec 661 5 2386
spec 16665 127 16666
spec 16643 17 16667
spec 16605 1 16668
mp 474 16669 2386
= 8 629
imp 16671 89
all 16672
imp 16673 89
imp 16674 285
imp 359 16675
spec 16676 1 2386
mp 359 16677 2386
= 143 281
imp 16679 89
all 16680
imp 16681 89
imp 7373 123
imp 10116 16683
spec 140 1 2386
spec 139 127 16685
spec 16684 479 16686
mp 478 16687 2386
mp 16682 16688 2386
mp 11033 16678 16689
intro 16690
intro 16691
gen 16692
mp 486 16670 16693
= 12415 142
imp 16695 89
all 16696
imp 16697 89
imp 14055 123
imp 15205 16699
spec 139 281 16685
spec 16700 127 16701
* 671 629
s 16703
= 7 16704
imp 16705 89
all 16706
imp 16707 89
* 1 16704
+ 16709 5
= 800 16710
imp 16711 89
all 16712
imp 16713 89
imp 16714 89
imp 16708 16715
imp 16716 89
= 8 800
imp 16718 89
all 16719
imp 16720 89
imp 16717 16721
= 8 833
imp 16723 89
all 16724
imp 16725 89
imp 842 16726
all 16727
= 8 1671
imp 16729 89
all 16730
imp 16731 89
imp 15774 16732
all 16733
all 16734
spec 666 281 2386
spec 16735 479 16736
spec 16728 17 16737
spec 16722 1 16738
mp 14952 16739 2386
mp 16674 16702 16740
mp 16698 16741 2386
mp 478 16694 16742
imp 15066 16592
imp 1119 16744
all 16745
all 16746
imp 16747 89
all 16748
imp 16749 89
spec 16748 1 2386
= 5 479
imp 16752 89
= 775 629
imp 16754 89
all 16755
imp 16756 89
= 281 15886
imp 16758 89
all 16759
imp 16760 89
imp 16761 89
imp 15885 16762
imp 16763 89
= 142 15886
imp 16765 89
all 16766
imp 16767 89
imp 16768 89
imp 15885 16769
imp 16770 89
imp 16764 16771
imp 16757 16772
= 479 15036
imp 16774 89
all 16775
imp 16776 89
imp 16777 89
imp 15034 16778
imp 16779 89
imp 16622 16780
imp 1830 16781
all 16782
spec 16783 5 2386
spec 16773 1 16784
mp 793 16785 2386
* 413 1671
s 16787
= 7 16788
imp 16789 89
all 16790
imp 16791 89
* 1 16788
+ 16793 5
= 1831 16794
imp 16795 89
all 16796
imp 16797 89
imp 16798 89
imp 16792 16799
imp 16800 89
imp 16801 16764
imp 16757 16802
imp 15090 16622
imp 1830 16804
all 16805
spec 16806 5 2386
spec 16803 1 16807
mp 793 16808 2386
mp 15043 16809 2386
mp 16308 16786 16810
intro 16811
spec 15207 479 15208
spec 15214 479 15215
mp 903 16814 2386
mp 10121 16813 16815
mp 16753 16816 2386
mp 793 16812 16817
mp 16212 2386 16818
intro 16819
* 6 800
s 16821
= 184 16822
imp 16823 89
all 16824
imp 16825 89
* 1 16822
+ 16827 17
= 142 16828
imp 16829 89
all 16830
imp 16831 89
imp 16832 89
imp 16826 16833
imp 16834 89
subst 1242 5 479 2386 4567
* 899 833
s 16837
= 7 16838
imp 16839 89
all 16840
imp 16841 89
* 1 16838
+ 16843 5
= 1671 16844
imp 16845 89
all 16846
imp 16847 89
imp 16848 89
imp 16842 16849
imp 16850 89
* 1115 800
s 16852
= 7 16853
imp 16854 89
all 16855
imp 16856 89
* 1 16853
+ 16858 5
= 142 16859
imp 16860 89
all 16861
imp 16862 89
imp 16863 89
imp 16857 16864
imp 16865 89
= 672 16838
imp 16867 89
all 16868
imp 16869 89
+ 16843 142
= 1671 16871
imp 16872 89
all 16873
imp 16874 89
imp 16875 89
imp 16870 16876
imp 16877 89
* 1115 1671
s 16879
= 2598 16880
imp 16881 89
all 16882
imp 16883 89
* 1 16880
+ 16885 479
= 1831 16886
imp 16887 89
all 16888
imp 16889 89
imp 16890 89
imp 16884 16891
imp 16892 89
= 7 16880
imp 16894 89
all 16895
imp 16896 89
+ 16885 5
= 1831 16898
imp 16899 89
all 16900
imp 16901 89
imp 16902 89
imp 16897 16903
imp 16904 89
imp 16905 12778
imp 16893 16906
* 1934 1831
s 16908
= 184 16909
imp 16910 89
all 16911
imp 16912 89
* 1 16909
+ 16914 17
= 2764 16915
imp 16916 89
all 16917
imp 16918 89
imp 16919 89
imp 16913 16920
imp 16921 89
= 7 16909
imp 16923 89
all 16924
imp 16925 89
+ 16914 5
= 2764 16927
imp 16928 89
all 16929
imp 16930 89
imp 16931 89
imp 16926 16932
imp 16933 89
imp 16934 119
imp 16922 16935
all 16936
* 413 2764
s 16938
= 184 16939
imp 16940 89
all 16941
imp 16942 89
* 1 16939
+ 16944 17
= 2839 16945
imp 16946 89
all 16947
imp 16948 89
imp 16949 89
imp 16943 16950
imp 16951 89
= 7 16939
imp 16953 89
all 16954
imp 16955 89
+ 16944 5
= 2839 16957
imp 16958 89
all 16959
imp 16960 89
imp 16961 89
imp 16956 16962
imp 16963 89
imp 16964 119
imp 16952 16965
all 16966
all 16967
= 6101 573
imp 16969 89
all 16970
imp 16971 89
imp 16972 89
imp 571 16973
imp 16974 89
= 6101 727
imp 16976 89
all 16977
imp 16978 89
imp 16979 89
imp 726 16980
imp 16981 89
imp 16982 119
imp 16975 16983
all 16984
all 16985
all 16986
spec 740 833 2386
spec 16987 800 16988
spec 16968 479 16989
spec 16937 127 16990
spec 16907 1 16991
mp 16878 16992 2386
mp 16851 16993 2386
subst 16866 127 1 16994 2386
intro 16995
* 6 1671
s 16997
= 184 16998
imp 16999 89
all 17000
imp 17001 89
* 1 16998
+ 17003 17
= 1831 17004
imp 17005 89
all 17006
imp 17007 89
imp 17008 89
imp 17002 17009
imp 17010 89
refl 479
law 17012
subst 2642 479 5 16836 17013
subst 17011 5 479 17014 2386
mp 16851 16996 17015
subst 16835 479 5 16836 17016
mp 16212 2386 17017
intro 17018
mp 16753 16820 17019
intro 17020
dne 17021
intro 17022
intro 17023
gen 17024
gen 17025
mp 16535 16751 17026
intro 17027
intro 17028
mp 16555 2386 2386
intro 17030
intro 17031
mp 16557 2386 17032
intro 17033
dne 17034
mp 16555 17029 17035
intro 17036
mp 16551 2386 2386
intro 17038
intro 17039
mp 16557 2386 17040
intro 17041
dne 17042
mp 16551 17037 17043
intro 17044
mp 16558 17045 2386
mp 16750 2386 17046
intro 17047
gen 17048
mp 16560 16743 17049
intro 17050
dne 17051
mp 16538 2386 17052
intro 17053
gen 17054
mp 16514 16531 17055
intro 17056
dne 17057
mp 16512 2386 17058
intro 17059
gen 17060
mp 16430 16501 17061
intro 17062
dne 17063
intro 17064
= 25 183
imp 17066 89
all 17067
imp 17068 89
imp 201 123
imp 17069 17070
spec 139 208 16685
spec 17071 17 17072
mp 117 17073 7328
mp 534 17074 2386
mp 394 17065 17075
intro 17076
intro 17077
gen 17078
mp 16449 16500 17079
mp 16433 16436 17080
intro 17081
intro 17082
intro 17083
gen 17084
gen 17085
gen 17086
gen 17087
mp 774 16424 17088
intro 17089
+ 581 5
= 17091 479
imp 17092 89
all 17093
imp 17094 89
imp 17095 89
imp 726 17096
imp 17097 89
+ 581 17
= 17099 479
imp 17100 89
all 17101
imp 17102 89
imp 17103 89
imp 571 17104
imp 17105 89
= 775 3627
imp 17107 89
all 17108
imp 17109 89
* 3627 1
+ 17111 127
= 17112 281
imp 17113 89
all 17114
imp 17115 89
imp 17116 89
imp 17110 17117
imp 17118 89
= 7 3627
imp 17120 89
all 17121
imp 17122 89
+ 17111 5
= 17124 281
imp 17125 89
all 17126
imp 17127 89
imp 17128 89
imp 17123 17129
imp 17130 89
imp 17131 1454
imp 17119 17132
* 16565 1
+ 17134 17
= 17135 629
imp 17136 89
all 17137
imp 17138 89
imp 17139 89
imp 16569 17140
imp 17141 89
= 7 16565
imp 17143 89
all 17144
imp 17145 89
+ 17134 5
= 17147 629
imp 17148 89
all 17149
imp 17150 89
imp 17151 89
imp 17146 17152
imp 17153 89
imp 17154 119
imp 17142 17155
all 17156
= 697 800
imp 17158 89
all 17159
imp 17160 89
imp 17161 89
imp 696 17162
imp 17163 89
= 419 800
imp 17165 89
all 17166
imp 17167 89
imp 17168 89
imp 417 17169
imp 17170 89
imp 17171 119
imp 17164 17172
all 17173
all 17174
spec 716 142 2386
spec 17175 266 17176
spec 17157 5 17177
spec 17133 1 17178
+ 16543 5
= 281 17180
imp 17181 89
all 17182
imp 17183 89
imp 17184 89
imp 17123 17185
imp 17186 89
imp 17187 17131
* 624 1
+ 17189 5
= 17190 629
imp 17191 89
all 17192
imp 17193 89
imp 17194 89
imp 628 17195
imp 17196 89
imp 638 17197
all 17198
= 800 273
imp 17200 89
all 17201
imp 17202 89
imp 17203 89
imp 271 17204
imp 17205 89
= 433 800
imp 17207 89
all 17208
imp 17209 89
imp 17210 89
imp 271 17211
imp 17212 89
imp 17206 17213
all 17214
all 17215
spec 721 142 2386
spec 17216 127 17217
spec 17199 17 17218
spec 17188 5 17219
mp 580 17220 2386
mp 17106 17179 17221
spec 17188 1 17219
mp 734 17223 2386
mp 17098 17222 17224
intro 17225
intro 17226
gen 17227
gen 17228
gen 17229
gen 17230
gen 17231
mp 741 17090 17232
intro 17233
mp 271 2386 2386
intro 17235
intro 17236
mp 279 2386 17237
intro 17238
dne 17239
mp 271 2386 17240
mp 277 2386 2386
intro 17242
intro 17243
mp 279 2386 17244
intro 17245
dne 17246
spec 17101 1 2386
* 539 5
+ 17249 17
= 17250 1
subst 2522 142 273 2386 2528
= 17250 42
= 581 572
spec 66 267 2386
spec 17254 1 17255
refl 433
law 17257
subst 17253 432 272 17256 17258
subst 17251 273 142 17252 17259
mp 434 17248 17260
intro 17261
mp 17103 2386 17262
intro 17263
gen 17264
mp 276 17247 17265
intro 17266
dne 17267
mp 437 17241 17268
intro 17269
intro 17270
gen 17271
gen 17272
gen 17273
gen 17274
mp 722 17234 17275
intro 17276
imp 683 89
all 17278
+ 678 17
= 679 17280
= 4927 2537
= 142 127
imp 17282 17283
spec 11153 17 11154
spec 17284 678 17285
+ 13801 142
= 17287 1
= 281 1
* 673 1
+ 17290 127
+ 13801 127
= 17291 17292
imp 394 1454
imp 136 17294
spec 229 5 2386
spec 17295 1 17296
= 775 673
imp 17298 89
all 17299
imp 17300 89
= 672 899
imp 17302 89
all 17303
imp 17304 89
+ 1039 127
= 17306 281
+ 17290 142
= 17308 281
imp 17309 219
imp 17307 17310
imp 17305 17311
= 2598 1115
imp 17313 89
all 17314
imp 17315 89
+ 1849 142
= 17317 629
* 899 1
+ 17319 479
= 17320 629
imp 17321 219
imp 17318 17322
imp 17316 17323
all 17324
= 2662 1934
imp 17326 89
all 17327
imp 17328 89
+ 2663 479
= 17330 800
* 1115 1
+ 17332 17
= 17333 800
imp 17334 219
imp 17331 17335
imp 17329 17336
all 17337
all 17338
= 672 4452
imp 17340 89
all 17341
imp 17342 89
+ 2733 127
= 17344 833
* 1934 1
+ 17346 17
= 17347 833
imp 17348 219
imp 17345 17349
imp 17343 17350
all 17351
all 17352
all 17353
all 11083
spec 691 479 2386
spec 17355 142 17356
spec 17354 17 17357
spec 17339 127 17358
spec 17325 1 17359
spec 17312 5 17360
mp 17301 17361 2386
mp 683 17362 2386
mp 680 17363 2386
mp 123 17297 17364
= 2598 899
imp 17366 89
all 17367
imp 17368 89
= 17287 281
= 17291 281
imp 17371 394
imp 17370 17372
imp 17369 17373
= 2662 1115
imp 17375 89
all 17376
imp 17377 89
+ 1849 479
= 17379 629
+ 17319 142
= 17381 629
imp 17382 219
imp 17380 17383
imp 17378 17384
all 17385
= 11127 1934
imp 17387 89
all 17388
imp 17389 89
+ 2663 281
= 17391 800
imp 17392 17335
imp 17390 17393
all 17394
all 17395
spec 17354 127 17357
spec 17396 17 17397
spec 17386 5 17398
spec 17374 1 17399
mp 677 17400 2386
mp 680 17401 2386
mp 683 17402 2386
mp 219 17365 17403
subst 1242 5 1 17404 4567
subst 1153 1 5 17405 11313
refl 17280
law 17407
subst 17293 5 1 17406 17408
= 1 17306
refl 682
law 17411
subst 17410 682 479 2386 17412
subst 17289 682 17280 17409 17413
subst 17288 479 17280 17414 2386
mp 17281 17286 17415
mp 13645 2386 17416
intro 17417
gen 17418
mp 17279 2386 17419
intro 17420
dne 17421
mp 37 2386 17422
intro 17423
gen 17424
mp 700 2386 17425
intro 17426
dne 17427
intro 17428
mp 708 2386 2386
intro 17430
intro 17431
mp 710 2386 17432
intro 17433
dne 17434
mp 708 17429 17435
intro 17436
mp 417 2386 2386
intro 17438
intro 17439
mp 710 2386 17440
intro 17441
dne 17442
mp 417 17437 17443
intro 17444
mp 711 17445 2386
intro 17446
mp 701 2386 2386
intro 17448
intro 17449
mp 703 2386 17450
intro 17451
dne 17452
mp 701 17447 17453
intro 17454
intro 13198
intro 17456
mp 703 2386 17457
intro 17458
dne 17459
mp 696 17455 17460
intro 17461
mp 704 17462 2386
intro 17463
intro 17464
gen 17465
gen 17466
gen 17467
gen 17468
mp 717 17277 17469
intro 17470
s 17287
+ 17472 1
= 17473 17287
imp 17474 89
all 17475
imp 17476 89
spec 196 679 2386
+ 17306 1
= 17479 17287
imp 17480 89
all 17481
imp 17482 89
= 17473 17306
imp 17484 89
all 17485
imp 17486 89
+ 14238 479
s 17488
+ 17489 1
* 899 17
+ 17491 142
= 17490 17492
imp 17493 89
all 17494
imp 17495 89
+ 17492 1
= 17497 5
imp 17498 89
all 17499
imp 17500 89
= 17490 5
imp 17502 89
all 17503
imp 17504 89
imp 17501 17505
imp 17496 17506
* 1115 142
+ 17508 281
s 17509
+ 17510 1
= 17511 17
imp 17512 89
all 17513
imp 17514 89
= 17511 5
imp 17516 89
all 17517
imp 17518 89
imp 123 17519
imp 17515 17520
all 17521
s 679
spec 140 17523 2386
spec 17522 682 17524
spec 17507 679 17525
+ 13801 673
+ 17527 1
= 17528 17306
imp 17529 89
all 17530
imp 17531 89
= 17473 17527
imp 17533 89
all 17534
imp 17535 89
+ 14238 899
= 17490 17537
imp 17538 89
all 17539
imp 17540 89
+ 17537 1
= 17542 5
imp 17543 89
all 17544
imp 17545 89
imp 17546 17505
imp 17541 17547
+ 678 671
spec 17522 17549 17524
spec 17548 682 17550
+ 13801 671
+ 17552 1
= 17553 17527
imp 17554 89
all 17555
imp 17556 89
= 17473 17552
imp 17558 89
all 17559
imp 17560 89
+ 14238 673
= 17490 17562
imp 17563 89
all 17564
imp 17565 89
+ 17562 1
= 17567 5
imp 17568 89
all 17569
imp 17570 89
imp 17571 17505
imp 17566 17572
+ 678 413
spec 17522 17574 17524
spec 17573 17549 17575
= 17523 17574
= 17472 1
imp 17578 17505
spec 125 17523 2386
spec 17579 17574 17580
= 1 17552
addS 678 127
law 17583
refl 17574
law 17585
subst 17582 17574 17523 17584 17586
mp 17577 17581 17587
mp 17561 17576 17588
+ 13801 1
= 17590 13801
imp 17591 89
all 17592
imp 17593 89
+ 14238 1
= 17595 14238
imp 17596 89
all 17597
imp 17598 89
+ 14238 5
= 17567 17600
imp 17601 89
all 17602
imp 17603 89
imp 11215 17604
imp 17599 17605
+ 17508 1
= 17607 17508
imp 17608 89
all 17609
imp 17610 89
+ 17508 17
+ 17612 1
+ 17508 5
= 17613 17614
imp 17615 89
all 17616
imp 17617 89
imp 123 17618
imp 17611 17619
all 17620
+ 15422 1
= 17622 127
imp 17623 89
all 17624
imp 17625 89
+ 15422 17
+ 17627 1
= 17628 150
imp 17629 89
all 17630
imp 17631 89
imp 123 17632
imp 17626 17633
all 17634
all 17635
spec 159 678 2386
spec 17636 678 17637
spec 17621 413 17638
spec 17606 671 17639
spec 107 678 2386
mp 17594 17640 17641
mp 677 17642 2386
mp 17557 17589 17643
mp 17536 17551 17644
+ 1039 1
= 17646 17306
imp 17647 89
all 17648
imp 17649 89
= 17528 1039
imp 17651 89
all 17652
imp 17653 89
= 17542 17491
imp 17655 89
all 17656
imp 17657 89
+ 17491 1
= 17659 5
imp 17660 89
all 17661
imp 17662 89
imp 17663 17546
imp 17658 17664
+ 17508 1115
+ 17666 1
= 17667 17
imp 17668 89
all 17669
imp 17670 89
= 17667 5
imp 17672 89
all 17673
imp 17674 89
imp 123 17675
imp 17671 17676
all 17677
spec 140 17549 2386
spec 17678 681 17679
spec 17665 682 17680
* 673 183
+ 17682 1
= 17683 1039
imp 17684 89
all 17685
imp 17686 89
= 17528 17682
imp 17688 89
all 17689
imp 17690 89
* 899 413
= 17542 17692
imp 17693 89
all 17694
imp 17695 89
+ 17692 1
= 17697 5
imp 17698 89
all 17699
imp 17700 89
imp 17701 17546
imp 17696 17702
* 671 6
spec 17678 17704 17679
spec 17703 681 17705
= 17549 17704
= 17527 1
imp 17708 17546
spec 125 17549 2386
spec 17709 17704 17710
= 1 17682
mulS 671 5
law 17713
refl 17704
law 17715
subst 17712 17704 17549 17714 17716
mp 17707 17711 17717
mp 17691 17706 17718
= 17697 1849
imp 17720 89
all 17721
imp 17722 89
imp 7319 17723
imp 14237 17724
= 11127 1115
imp 17726 89
all 17727
imp 17728 89
* 1115 17
+ 17730 1
= 17731 2663
imp 17732 89
all 17733
imp 17734 89
imp 123 17735
imp 17729 17736
all 17737
= 15322 127
imp 17739 89
all 17740
imp 17741 89
* 1934 17
+ 17743 1
= 17744 163
imp 17745 89
all 17746
imp 17747 89
imp 123 17748
imp 17742 17749
all 17750
all 17751
spec 172 671 2386
spec 17752 671 17753
spec 17738 6 17754
spec 17725 1 17755
mp 14233 17756 14276
mp 201 17757 2386
mp 17687 17719 17758
mp 17654 17681 17759
= 682 682
spec 17648 17 2386
mp 17761 17762 17412
intro 17763
mp 17650 17760 17764
mp 17532 17645 17765
mp 17487 17526 17766
= 682 679
= 17306 1
imp 17769 17501
spec 125 682 2386
spec 17770 679 17771
= 1 17287
refl 679
law 17774
subst 17773 679 479 2386 17775
subst 17769 479 679 17776 2386
mp 17768 17772 17777
mp 17483 17767 17778
mp 17477 17478 17779
intro 17780
imp 219 89
spec 669 1 2386
spec 668 5 17783
mp 17782 17784 2386
mp 201 17781 17785
intro 17786
dne 17787
intro 17788
intro 17789
intro 17790
gen 17791
gen 17792
gen 17793
gen 17794
gen 17795
gen 17796
mp 692 17471 17797
intro 17798
imp 1153 89
spec 225 1 2386
spec 224 5 17801
mp 219 17802 12909
imp 1454 136
spec 125 5 2386
spec 17804 1 17805
subst 1153 1 5 2386 11313
mp 119 17806 17807
mp 123 2386 17808
intro 17809
mp 17800 17803 17810
intro 17811
gen 17812
gen 17813
mp 670 17799 17814
intro 17815
+ 5 272
= 17817 142
spec 10114 272 2386
* 5 539
+ 17 17820
= 17821 1
spec 2566 272 2567
subst 17822 273 142 17252 17823
mp 17818 17819 17824
intro 17825
mp 10116 2386 17826
intro 17827
gen 17828
mp 276 17247 17829
intro 17830
dne 17831
intro 17832
gen 17833
gen 17834
gen 17835
gen 17836
mp 667 17816 17837
intro 17838
s 11107
* 17840 1
* 3627 17
s 17842
= 17841 17843
imp 17844 89
all 17845
imp 17846 89
imp 1406 17847
all 17848
imp 17849 89
all 17850
imp 219 483
imp 359 17852
all 17853
* 6 281
s 17855
* 17856 1
* 14939 17
s 17858
= 17857 17859
imp 17860 89
all 17861
imp 17862 89
imp 534 17863
all 17864
imp 17865 89
all 17866
imp 17867 89
imp 17854 17868
imp 474 17869
spec 553 17 2386
spec 17870 5 17871
mp 604 17872 2386
mp 611 17873 2386
+ 16543 127
= 5 17875
imp 17876 89
all 17877
imp 17878 89
imp 17879 89
imp 17110 17880
imp 17881 89
imp 809 16212
imp 793 17883
all 17884
all 17885
imp 17886 89
imp 17882 17887
imp 17888 89
imp 17889 89
all 17890
imp 17891 89
s 17249
* 538 479
+ 17894 17
* 17893 17895
+ 479 17896
= 17897 573
imp 17898 89
all 17899
imp 17900 89
imp 17901 89
imp 571 17902
imp 17903 89
* 16565 127
s 17905
* 16564 629
+ 17907 142
* 17906 17908
+ 629 17909
= 17910 631
imp 17911 89
all 17912
imp 17913 89
imp 17914 89
imp 628 17915
imp 17916 89
imp 638 17917
imp 622 17918
all 17919
all 17920
imp 17921 89
imp 17904 17922
imp 17923 89
s 432
* 266 142
+ 17926 5
* 17925 17927
+ 142 17928
spec 17890 17929 2386
= 25 538
imp 17931 89
all 17932
imp 17933 89
imp 136 15213
spec 190 5 2386
spec 17935 266 17936
= 143 538
imp 17938 89
all 17939
imp 17940 89
imp 7373 136
imp 11025 17942
= 143 17
imp 17944 89
all 17945
imp 17946 89
imp 123 745
imp 17947 17948
all 17949
spec 140 5 2386
spec 17950 127 17951
spec 17943 266 17952
mp 10030 17953 2386
+ 14828 1
= 17955 538
imp 17956 89
all 17957
imp 17958 89
= 143 14828
imp 17960 89
all 17961
imp 17962 89
* 51 479
= 4612 17964
imp 17965 89
all 17966
imp 17967 89
+ 17964 1
= 17969 5
imp 17970 89
all 17971
imp 17972 89
imp 17973 7373
imp 17968 17974
= 4624 17
imp 17976 89
all 17977
imp 17978 89
imp 123 7196
imp 17979 17980
all 17981
spec 140 127 2386
spec 17982 2543 17983
spec 17975 266 17984
= 127 2543
spec 12779 2543 12780
= 1 14828
spec 56 127 2386
refl 2543
law 17990
subst 17988 2543 127 17989 17991
mp 17986 17987 17992
mp 17963 17985 17993
= 143 142
imp 17995 89
all 17996
imp 17997 89
= 17969 678
imp 17999 89
all 18000
imp 18001 89
imp 7373 18002
imp 10982 18003
= 246 673
imp 18005 89
all 18006
imp 18007 89
+ 2541 1
= 18009 1039
imp 18010 89
all 18011
imp 18012 89
imp 123 18013
imp 18008 18014
all 18015
= 18009 163
imp 18017 89
all 18018
imp 18019 89
imp 123 18020
imp 604 18021
all 18022
all 18023
spec 172 51 2386
spec 18024 183 18025
spec 18016 127 18026
spec 18004 127 18027
spec 350 17 2386
mp 10978 18028 18029
spec 107 127 2386
mp 17998 18030 18031
mp 17959 17994 18032
mp 17941 17954 18033
mp 17934 17937 18034
mp 571 2386 18035
* 1 17927
+ 18037 142
* 18038 267
+ 18039 5
= 17929 18040
spec 17899 18038 2386
s 581
* 18043 17895
+ 479 18044
* 1 17895
+ 18046 479
* 18047 539
+ 18048 17
= 18045 18049
s 17111
* 3626 281
+ 18052 5
* 18051 18053
+ 281 18054
* 1 18053
+ 18056 281
* 18057 3627
+ 18058 5
= 18055 18059
all 18060
s 17134
* 16564 17
+ 18063 5
* 18062 18064
+ 17 18065
* 1 18064
+ 18067 17
* 18068 16565
+ 18069 5
= 18066 18070
all 18071
all 18072
spec 566 266 2386
spec 18073 142 18074
spec 18061 5 18075
spec 18050 1 18076
mp 18041 18042 18077
intro 18078
mp 17901 18036 18079
intro 18080
mp 17904 2386 18081
= 17189 17909
imp 18083 89
all 18084
imp 18085 89
* 15749 1
= 18087 5
imp 18088 89
all 18089
imp 18090 89
+ 800 5
= 18092 15786
imp 18093 89
all 18094
imp 18095 89
imp 18096 89
imp 15785 18097
imp 18098 89
imp 18091 18099
imp 15793 18100
+ 18052 127
* 17843 18102
= 184 15795
imp 18104 89
all 18105
imp 18106 89
+ 15800 17
= 833 18108
imp 18109 89
all 18110
imp 18111 89
imp 18112 89
imp 18107 18113
imp 18114 89
* 15795 1
= 18116 5
imp 18117 89
all 18118
imp 18119 89
+ 833 5
= 18121 18108
imp 18122 89
all 18123
imp 18124 89
imp 18125 89
imp 18107 18126
imp 18127 89
imp 18120 18128
imp 18115 18129
all 18130
= 184 16316
imp 18132 89
all 18133
imp 18134 89
+ 16321 17
= 1671 18136
imp 18137 89
all 18138
imp 18139 89
imp 18140 89
imp 18135 18141
imp 18142 89
* 16316 1
= 18144 5
imp 18145 89
all 18146
imp 18147 89
+ 1671 5
= 18149 18136
imp 18150 89
all 18151
imp 18152 89
imp 18153 89
imp 18135 18154
imp 18155 89
imp 18148 18156
imp 18143 18157
all 18158
all 18159
= 1831 573
imp 18161 89
all 18162
imp 18163 89
imp 18164 89
imp 571 18165
imp 18166 89
+ 1831 5
= 18168 573
imp 18169 89
all 18170
imp 18171 89
imp 18172 89
imp 571 18173
imp 18174 89
imp 585 18175
imp 18167 18176
all 18177
all 18178
all 18179
spec 599 281 2386
spec 18180 479 18181
spec 18160 5 18182
spec 18131 1 18183
spec 18101 18103 18184
mp 638 18185 2386
= 17189 17906
imp 18187 89
all 18188
imp 18189 89
* 899 629
s 18191
* 18192 142
s 18193
= 18087 18194
imp 18195 89
all 18196
imp 18197 89
* 18194 5
= 18087 18199
imp 18200 89
all 18201
imp 18202 89
imp 18198 18203
= 18116 17
imp 18205 89
all 18206
imp 18207 89
= 18116 69
imp 18209 89
all 18210
imp 18211 89
imp 18208 18212
all 18213
spec 379 17840 2386
spec 18214 17843 18215
spec 18204 18102 18216
* 6 629
s 18218
* 18219 1
= 18220 18194
imp 18221 89
all 18222
imp 18223 89
imp 5983 18224
spec 18225 5 2386
mp 622 18226 2386
mp 18190 18217 18227
mp 18086 18186 18228
intro 18229
intro 18230
gen 18231
gen 18232
mp 17921 18082 18233
intro 18234
mp 17924 17930 18235
intro 18236
mp 17892 2386 18237
intro 18238
gen 18239
mp 17851 17874 18240
intro 18241
dne 18242
intro 18243
intro 18244
intro 18245
gen 18246
gen 18247
gen 18248
gen 18249
mp 662 17839 18250
intro 18251
mp 571 2386 2386
intro 18253
intro 18254
mp 579 2386 18255
intro 18256
dne 18257
mp 571 2386 18258
mp 577 2386 2386
intro 18260
intro 18261
mp 579 2386 18262
intro 18263
dne 18264
+ 281 17
= 18266 17875
imp 18267 89
all 18268
imp 18269 89
= 17111 17
imp 18271 89
all 18272
+ 16570 142
= 4311 18274
imp 18275 89
all 18276
imp 18277 89
* 8 3627
+ 18279 127
= 18266 18280
spec 18276 8 2386
* 18 16565
+ 18283 142
= 2537 18284
* 5 3627
+ 18286 127
subst 2700 281 18287 2386 8641
* 17 16565
+ 18289 142
+ 18290 1
= 18291 18284
* 16565 5
= 1 18293
refl 17111
law 18295
subst 18294 17111 17 2386 18296
subst 1222 17 17111 18297 5500
+ 18290 18293
= 18299 1
* 1 2445
* 5 2445
* 5 479
+ 18303 127
+ 18302 18304
+ 5 18305
+ 9810 18306
+ 18301 18307
+ 1 18308
= 1 18284
= 18284 1
+ 18302 18303
+ 5 18312
+ 9810 18313
+ 18301 18314
+ 1 18315
+ 18316 127
* 5 7830
* 17 7830
+ 18319 11809
+ 17 18320
+ 11941 18321
+ 18318 18322
+ 5 18323
+ 18324 142
= 18325 1
+ 18315 127
+ 1 18327
+ 18323 142
+ 5 18329
= 18330 8
= 18329 1
+ 18314 127
+ 18301 18333
+ 18322 142
+ 18318 18335
+ 18318 1
= 18336 18337
= 18335 1
+ 18313 127
+ 9810 18340
+ 18321 142
+ 11941 18342
+ 11941 1
= 18343 18344
= 18342 1
+ 18312 127
+ 5 18347
+ 18320 142
+ 17 18349
= 18350 25
+ 18320 1
+ 11809 1
+ 18319 18353
= 18352 18354
* 281 629
* 127 18356
+ 18357 5
+ 18358 1
+ 18357 8
= 18359 18360
all 18361
spec 23 18302 2386
spec 18362 18303 18363
spec 18355 127 18364
refl 18348
law 18366
subst 18351 18347 18305 18365 18367
+ 18321 1
+ 17 18352
= 18369 18370
= 174 5652
all 18372
spec 23 5 2386
spec 18373 18312 18374
spec 18371 127 18375
subst 18346 18348 18306 18368 18376
refl 18341
law 18378
subst 18345 18340 18306 18377 18379
+ 18322 1
+ 11941 18369
= 18381 18382
+ 11943 5
+ 18384 1
+ 11943 8
= 18385 18386
all 18387
spec 23 9810 2386
spec 18388 18313 18389
spec 18383 127 18390
subst 18339 18341 18307 18380 18391
refl 18334
law 18393
subst 18338 18333 18307 18392 18394
+ 18323 1
+ 18318 18381
= 18396 18397
* 17 18356
+ 18399 5
+ 18400 1
+ 18399 8
= 18401 18402
all 18403
spec 23 18301 2386
spec 18404 18314 18405
spec 18398 127 18406
subst 18332 18334 18308 18395 18407
refl 18328
law 18409
subst 18331 18327 18308 18408 18410
+ 18324 1
+ 5 18396
= 18412 18413
spec 22 18315 4971
spec 18414 127 18415
subst 18326 18328 18309 18411 18416
= 18284 4927
= 18283 1
+ 2445 479
+ 51 18420
* 13 18421
+ 7830 281
+ 51 18423
* 3019 18424
= 18425 1
+ 18301 9810
+ 1 18427
+ 18428 18313
+ 18318 11941
+ 5 18430
+ 18431 18321
= 18432 1
+ 18427 18313
+ 1 18434
+ 18430 18321
+ 5 18436
= 18437 8
+ 18430 1
+ 18318 18344
= 18439 18440
spec 18404 9810 18405
spec 18441 18313 18442
refl 18435
law 18444
subst 18438 18434 18315 18443 18445
+ 18431 1
+ 5 18439
= 18447 18448
spec 22 18427 4971
spec 18449 18313 18450
subst 18433 18435 18316 18446 18451
* 1 18421
* 5 18421
+ 18453 18454
* 5 18424
* 17 18424
+ 18456 18457
= 18458 1
+ 18428 18454
+ 18431 18457
= 18461 18447
= 18457 1
* 5 18420
+ 5685 18464
* 17 18423
+ 9359 18466
= 18467 1
+ 5 18464
+ 17 18466
= 18470 25
+ 7830 1
* 17 18472
+ 18319 70
= 18473 18474
* 127 8
+ 163 368
= 18476 18477
all 18478
spec 74 5 2386
spec 18479 2445 18480
spec 18475 479 18481
refl 18469
law 18483
subst 18471 18464 18312 18482 18484
+ 1 18466
= 18467 18486
spec 53 5 2386
refl 18465
law 18489
subst 18487 5685 5 18488 18490
subst 18468 18469 18313 18485 18491
* 17 246
+ 9359 70
= 18493 18494
spec 18479 51 18480
spec 18495 18420 18496
subst 18463 18465 18313 18492 18497
refl 18460
law 18499
subst 18462 18454 18313 18498 18500
+ 1 18457
= 18458 18502
= 18456 1
* 1 18420
+ 52 18505
* 5 18423
+ 5685 18507
= 18508 1
+ 1 18505
+ 5 18507
= 18511 8
* 5 18472
+ 18318 59
= 18513 18514
spec 73 2445 5695
spec 18515 479 18516
refl 18510
law 18518
subst 18512 18505 18427 18517 18519
+ 1 18507
= 18508 18521
refl 18506
law 18523
subst 18522 52 1 5688 18524
subst 18509 18510 18428 18520 18525
spec 5694 18420 5696
subst 18504 18506 18428 18526 18527
refl 18455
law 18529
subst 18503 18453 18428 18528 18530
subst 18459 18460 18429 18501 18531
* 3019 1
+ 59 70
= 18533 18534
spec 80 1 2386
spec 79 5 18536
spec 18535 18421 18537
subst 18426 18455 18429 18532 18538
subst 18426 18429 18316 18452 18539
* 13 3627
* 3019 16565
= 18542 18533
= 16565 1
+ 18420 51
+ 18423 51
= 18546 1
+ 51 479
+ 2445 18548
+ 7830 246
+ 51 18472
= 18550 18551
+ 18356 8
+ 18356 1
+ 5 18554
= 18553 18555
all 18556
spec 34 2445 2386
spec 18557 51 18558
spec 18552 479 18559
+ 2445 4673
+ 281 51
+ 7830 18562
= 18563 18472
spec 12287 51 12288
refl 18561
law 18566
subst 18564 4673 18548 18565 18567
+ 18423 1
+ 7830 4624
= 18569 18570
+ 18356 5
+ 18572 1
= 18573 18553
all 18574
spec 23 2445 2386
spec 18575 479 18576
spec 18571 51 18577
subst 18547 18561 18549 18568 18578
subst 18547 18549 18421 18560 18579
s 18420
= 1 18546
+ 18420 0
s 18583
+ 18423 0
s 18585
= 18586 208
add0 18420
law 18588
refl 18584
law 18590
subst 18587 18583 18420 18589 18591
addS 18420 0
law 18593
subst 18547 18584 18581 18592 18594
refl 18545
law 18596
subst 18582 18545 18581 18595 18597
= 16565 208
= 16564 1
* 4659 479
* 18548 281
= 18602 1
+ 479 2445
spec 12287 2445 12288
+ 17964 2445
* 51 281
+ 18607 7830
+ 1 7830
= 18608 18609
spec 56 479 2386
refl 18606
law 18612
subst 18610 17964 479 18611 18613
* 18548 1
+ 55 1311
= 18615 18616
spec 2557 142 2558
spec 18617 479 18618
subst 18603 18606 18604 18614 18619
subst 18603 18604 18420 18605 18620
= 16564 11830
= 673 1
= 1 4673
= 4673 1
+ 142 0
s 18626
= 4022 208
add0 142
law 18629
refl 18627
law 18631
subst 18628 18626 142 18630 18632
addS 142 0
law 18634
subst 18625 18627 671 18633 18635
refl 4671
law 18637
subst 18624 4671 671 18636 18638
subst 18623 4671 4659 4676 18639
refl 3626
law 18641
subst 18622 671 4659 18640 18642
subst 18600 18601 18420 18621 18643
refl 3627
law 18645
subst 18599 3626 18420 18644 18646
subst 18544 18581 18545 18598 18647
subst 18544 18545 18421 18580 18648
refl 18541
law 18650
subst 18543 3627 18421 18649 18651
= 18283 16570
refl 18279
law 18654
subst 18653 8 13 5793 18655
subst 18419 18541 18422 18652 18656
subst 18419 18422 18316 18540 18657
refl 18280
law 18659
subst 18418 18279 18316 18658 18660
subst 18311 18317 18309 18417 18661
subst 18310 18280 18309 18662 18660
+ 18306 18428
+ 11809 142
+ 18319 18665
+ 17 18666
+ 18667 18431
= 18668 1
+ 9810 18305
+ 18301 18670
+ 1 18671
+ 5 18672
+ 11941 18666
+ 18318 18674
+ 5 18675
+ 17 18676
= 18677 1
+ 5 18671
+ 1 18679
+ 17 18675
+ 5 18681
= 18682 8
= 18681 1
+ 5 18670
+ 18301 18685
+ 17 18674
+ 18318 18687
= 18688 18337
+ 17 18344
+ 11941 25
= 18690 18691
spec 5655 9810 5656
spec 18692 18305 18693
refl 18686
law 18695
subst 18689 18685 18307 18694 18696
+ 17 18337
+ 18318 25
= 18698 18699
spec 5655 18301 5656
spec 18700 18670 18701
subst 18684 18686 18308 18697 18702
refl 18680
law 18704
subst 18683 18679 18308 18703 18705
spec 32 18671 5657
subst 18678 18680 18309 18706 18707
+ 18305 18428
+ 5 18709
+ 18666 18431
+ 17 18711
= 18712 25
= 18711 1
+ 9810 18304
+ 18301 18715
+ 1 18716
+ 18302 18717
+ 11941 18665
+ 18318 18719
+ 5 18720
+ 18319 18721
= 18722 1
+ 18302 18716
+ 1 18724
+ 18319 18720
+ 5 18726
= 18727 8
= 18726 1
+ 18302 18715
+ 18301 18730
+ 18319 18719
+ 18318 18732
= 18733 18337
+ 18319 18344
+ 18319 1
+ 11941 18736
= 18735 18737
+ 18357 1
+ 5 18739
= 18360 18740
all 18741
spec 34 18302 2386
spec 18742 9810 18743
spec 18738 18304 18744
refl 18731
law 18746
subst 18734 18730 18670 18745 18747
+ 18319 18337
+ 18318 18736
= 18749 18750
spec 18742 18301 18743
spec 18751 18715 18752
subst 18729 18731 18671 18748 18753
refl 18725
law 18755
subst 18728 18724 18671 18754 18756
+ 18319 8
+ 5 18736
= 18758 18759
spec 18742 1 18743
spec 18760 18716 18761
subst 18723 18725 18672 18757 18762
+ 18304 18428
+ 18302 18764
+ 18665 18431
+ 18319 18766
= 18767 18736
= 18766 1
+ 9810 127
+ 18301 18770
+ 1 18771
+ 18303 18772
+ 11941 142
+ 18318 18774
+ 5 18775
+ 11809 18776
= 18777 1
+ 18303 18771
+ 1 18779
+ 11809 18775
+ 5 18781
= 18782 8
= 18781 1
+ 18303 18770
+ 18301 18785
+ 11809 18774
+ 18318 18787
= 18788 18337
+ 11809 18344
+ 11941 18353
= 18790 18791
+ 3437 8
+ 3437 1
+ 5 18794
= 18793 18795
all 18796
spec 34 18303 2386
spec 18797 9810 18798
spec 18792 127 18799
refl 18786
law 18801
subst 18789 18785 18715 18800 18802
+ 11809 18337
+ 18318 18353
= 18804 18805
spec 18797 18301 18798
spec 18806 18770 18807
subst 18784 18786 18716 18803 18808
refl 18780
law 18810
subst 18783 18779 18716 18809 18811
+ 11809 8
+ 5 18353
= 18813 18814
spec 18797 1 18798
spec 18815 18771 18816
subst 18778 18780 18717 18812 18817
+ 127 18428
+ 18303 18819
+ 142 18431
+ 11809 18821
= 18822 18353
= 18821 1
+ 127 18427
+ 1 18825
+ 142 18430
+ 5 18827
= 18828 8
= 18827 1
+ 127 9810
+ 18301 18831
+ 142 11941
+ 18318 18833
= 18834 18337
spec 4928 9810 4929
refl 18832
law 18837
subst 18835 18831 18770 18836 18838
+ 142 18337
+ 18318 143
= 18840 18841
spec 4940 18301 4941
spec 18842 9810 18843
subst 18830 18832 18771 18839 18844
refl 18826
law 18846
subst 18829 18825 18771 18845 18847
spec 4940 1 4941
spec 4666 18427 18849
subst 18824 18826 18772 18848 18850
refl 18820
law 18852
subst 18823 18819 18772 18851 18853
+ 18665 1
+ 11809 143
= 18855 18856
+ 3437 5
+ 18858 1
= 18859 18793
all 18860
spec 23 18303 2386
spec 18861 127 18862
spec 18857 18428 18863
subst 18769 18820 18773 18854 18864
subst 18769 18773 18717 18818 18865
refl 18765
law 18867
subst 18768 18764 18717 18866 18868
+ 18666 1
+ 18319 18855
= 18870 18871
spec 18362 18304 18363
spec 18872 18428 18873
subst 18714 18765 18718 18869 18874
subst 18714 18718 18672 18763 18875
refl 18710
law 18877
subst 18713 18709 18672 18876 18878
+ 18667 1
+ 17 18870
= 18880 18881
spec 18373 18305 18374
spec 18882 18428 18883
subst 18669 18710 18673 18879 18884
subst 18669 18673 18309 18708 18885
+ 18306 17111
+ 18667 18293
= 18888 18880
= 18293 1
* 18421 1
* 18424 5
= 18892 1
* 18420 1
+ 55 18894
* 18423 5
+ 247 18896
= 18897 1
+ 1 18894
+ 5 18896
= 18900 8
= 18896 1
+ 9859 1311
* 7830 5
+ 18904 2810
= 18905 1
+ 18301 1311
+ 18318 2810
= 18908 18337
= 2649 11830
spec 66 479 2386
spec 18910 1 18911
refl 18907
law 18913
subst 18909 1311 9810 18912 18914
= 18905 12929
= 18904 1
* 142 9810
* 479 11941
= 18919 1
* 6812 479
* 18303 1
* 5 1311
= 18922 18923
spec 85 142 9929
spec 18924 479 18925
* 1344 479
* 1309 281
= 18928 11830
spec 9811 1 9812
refl 18927
law 18931
subst 18929 1344 6812 18930 18932
= 1 18928
spec 13311 1 13312
spec 9844 479 18935
subst 18934 18927 18918 18936 18932
subst 18920 18927 18921 18933 18937
subst 18920 18921 18301 18926 18938
* 479 2810
= 18940 1311
refl 9860
law 18942
subst 18941 1311 9810 18912 18943
* 7830 1
* 479 2649
= 18945 18946
spec 13311 479 13312
spec 18947 1 18948
subst 18917 9860 18918 18944 18949
subst 18917 18918 18301 18939 18950
refl 18903
law 18952
subst 18916 9859 18301 18951 18953
subst 18906 18907 18427 18915 18954
* 18423 1
+ 18945 2649
= 18956 18957
* 18572 1
* 18356 1
+ 18960 59
= 18959 18961
all 18962
spec 80 2445 2386
spec 18963 479 18964
spec 18958 1 18965
subst 18902 18903 18427 18955 18966
refl 18899
law 18968
subst 18901 18894 18427 18967 18969
+ 1 18896
= 18897 18971
spec 56 1 2386
refl 18895
law 18974
subst 18972 55 1 18973 18975
subst 18898 18899 18428 18970 18976
* 18424 1
+ 55 18956
= 18978 18979
spec 2557 18420 2558
spec 18980 1 18981
subst 18893 18895 18428 18977 18982
= 18293 64
subst 18984 3627 18421 18649 18296
subst 18890 18891 18428 18983 18985
refl 18887
law 18987
subst 18889 17111 18428 18986 18988
+ 1 18293
= 18299 18990
= 18290 1
= 18290 4927
= 18289 1
= 18289 70
refl 18286
law 18996
subst 18995 3627 18421 18649 18997
subst 18994 18454 18313 18498 18998
refl 18287
law 19000
subst 18993 18286 18313 18999 19001
subst 18992 18340 18306 18377 19002
+ 18287 17111
refl 19004
law 19005
subst 18991 18287 18306 19003 19006
subst 18300 18887 18664 18989 19007
subst 18300 18664 18309 18886 19008
subst 18300 18309 18280 18663 19009
subst 18292 17111 17 18298 19010
subst 18285 18287 281 18288 19011
mp 18281 18282 19012
intro 19013
mp 18278 2386 19014
intro 19015
gen 19016
mp 18273 2386 19017
intro 19018
dne 19019
mp 18270 2386 19020
intro 19021
gen 19022
mp 576 18265 19023
intro 19024
dne 19025
mp 590 18259 19026
intro 19027
intro 19028
intro 19029
gen 19030
gen 19031
gen 19032
gen 19033
gen 19034
mp 600 18252 19035
intro 19036
* 776 1439
+ 127 19038
= 19039 1
* 1 3656
* 127 127
* 17 19042
* 1 19043
+ 17 1575
+ 5 19045
+ 19044 19046
+ 9912 19047
+ 19041 19048
+ 64 19049
* 5 1439
+ 19051 127
* 19052 671
+ 19053 17
= 1 19054
= 19054 1
+ 19044 19045
+ 9912 19057
+ 19041 19058
+ 64 19059
+ 19060 5
* 5 1570
* 142 142
* 127 19063
* 5 19064
+ 127 2231
+ 19065 19066
+ 9815 19067
+ 19062 19068
+ 2507 19069
+ 19070 17
= 19071 1
+ 19059 5
+ 64 19073
+ 19069 17
+ 2507 19075
= 19076 5767
= 19075 1
+ 19058 5
+ 19041 19079
+ 19068 17
+ 19062 19081
+ 19062 1
= 19082 19083
= 19081 1
+ 19057 5
+ 9912 19086
+ 19067 17
+ 9815 19088
+ 9815 1
= 19089 19090
= 19088 1
+ 19045 5
+ 19044 19093
+ 19066 17
+ 19065 19095
+ 19065 1
= 19096 19097
= 19095 1
+ 5 1575
+ 17 19100
+ 127 25
+ 17 128
= 19102 19103
spec 4667 5 4668
spec 19104 1575 19105
+ 17 5808
+ 2231 17
+ 127 19108
= 19109 128
+ 2231 1
+ 1 2231
= 19111 19112
spec 15 1575 2386
spec 19113 5 19114
refl 19107
law 19116
subst 19110 5808 19100 19115 19117
+ 19066 1
+ 127 19111
= 19119 19120
spec 4686 1575 4687
spec 19121 5 19122
subst 19099 19107 19101 19118 19123
subst 19099 19101 19046 19106 19124
refl 19094
law 19126
subst 19098 19093 19046 19125 19127
+ 19067 1
+ 19065 19119
= 19129 19130
* 479 479
* 142 19132
* 17 19133
+ 19134 5
+ 19135 1
+ 19134 8
= 19136 19137
all 19138
spec 23 19044 2386
spec 19139 19045 19140
spec 19131 5 19141
subst 19092 19094 19047 19128 19142
refl 19087
law 19144
subst 19091 19086 19047 19143 19145
+ 19068 1
+ 9815 19129
= 19147 19148
* 17 2445
+ 19150 5
+ 19151 1
+ 19150 8
= 19152 19153
all 19154
spec 23 9912 2386
spec 19155 19057 19156
spec 19149 5 19157
subst 19085 19087 19048 19146 19158
refl 19080
law 19160
subst 19084 19079 19048 19159 19161
+ 19069 1
+ 19062 19147
= 19163 19164
* 17 2234
+ 19166 5
+ 19167 1
+ 19166 8
= 19168 19169
all 19170
spec 23 19041 2386
spec 19171 19058 19172
spec 19165 5 19173
subst 19078 19080 19049 19162 19174
refl 19074
law 19176
subst 19077 19073 19049 19175 19177
+ 19070 1
+ 2507 19163
= 19179 19180
spec 5811 19059 5812
spec 19181 5 19182
subst 19072 19074 19050 19178 19183
= 19054 42
= 19053 1
+ 9912 17
+ 64 19187
* 19188 4606
+ 9815 127
+ 2507 19190
* 19191 4659
= 19192 1
+ 64 19041
+ 19194 19058
+ 2507 19062
+ 19196 1
+ 2507 19083
= 19197 19198
spec 5811 19041 5812
spec 19199 19058 19200
* 64 4606
* 19187 4606
+ 19202 19203
* 2507 4659
* 19190 4659
+ 19205 19206
= 19207 1
+ 19194 19203
+ 19196 19206
= 19210 19197
= 19206 1
+ 9912 19044
+ 19213 19045
+ 9815 19065
+ 19215 1
+ 9815 19097
= 19216 19217
spec 19155 19044 19156
spec 19218 19045 19219
* 9912 4606
* 17 4606
+ 19221 19222
* 9815 4659
* 127 4659
+ 19224 19225
= 19226 1
+ 19213 19222
+ 19215 19225
= 19229 19216
= 19225 1
+ 9359 1575
* 127 51
+ 19233 2231
= 19234 19112
refl 19232
law 19236
subst 19235 9359 17 9360 19237
* 127 246
+ 19233 368
= 19239 19240
= 5177 5182
all 19242
spec 74 17 2386
spec 19243 51 19244
spec 19241 127 19245
subst 19231 19232 19045 19238 19246
refl 19228
law 19248
subst 19230 19222 19045 19247 19249
+ 1 19225
= 19226 19251
= 19224 1
* 9912 51
* 9912 127
+ 19254 19255
* 9815 51
* 9815 142
+ 19257 19258
= 19259 1
+ 9912 19255
+ 9815 19258
= 19262 19090
= 19258 1
* 1575 127
* 1 19265
* 2231 142
* 5 19267
= 19268 59
spec 9981 127 9982
refl 19266
law 19271
subst 19269 19265 19043 19270 19272
* 9815 1
* 5 9979
= 19274 19275
spec 85 1575 9929
spec 19276 127 19277
subst 19264 19266 19044 19273 19278
refl 19261
law 19280
subst 19263 19255 19044 19279 19281
+ 1 19258
= 19259 19283
spec 53 9912 2386
refl 19256
law 19286
subst 19284 19254 9912 19285 19287
subst 19260 19261 19213 19282 19288
* 9815 246
+ 19257 19274
= 19290 19291
* 19150 8
* 19150 5
* 19150 1
+ 19294 19295
= 19293 19296
all 19297
spec 74 9912 2386
spec 19298 51 19299
spec 19292 127 19300
subst 19253 19256 19213 19289 19301
refl 19223
law 19303
subst 19252 19221 19213 19302 19304
subst 19227 19228 19214 19250 19305
* 19190 1
+ 19274 368
= 19307 19308
* 19151 1
+ 19295 59
= 19310 19311
all 19312
spec 80 9912 2386
spec 19313 17 19314
spec 19309 4606 19315
subst 19212 19223 19214 19306 19316
subst 19212 19214 19058 19220 19317
refl 19209
law 19319
subst 19211 19203 19058 19318 19320
+ 1 19206
= 19207 19322
= 19205 1
* 64 51
* 64 127
+ 19325 19326
* 2507 51
* 2507 142
+ 19328 19329
= 19330 1
+ 64 19326
+ 2507 19329
= 19333 5767
* 2507 1
* 5 70
= 19335 19336
spec 85 5 9929
spec 19337 127 19338
refl 19332
law 19340
subst 19334 19326 19041 19339 19341
+ 1 19329
= 19330 19343
spec 53 64 2386
refl 19327
law 19346
subst 19344 19325 64 19345 19347
subst 19331 19332 19194 19342 19348
* 2507 246
+ 19328 19335
= 19350 19351
* 1575 8
* 1575 5
+ 19354 9951
= 19353 19355
all 19356
spec 74 64 2386
spec 19357 51 19358
spec 19352 127 19359
subst 19324 19327 19194 19349 19360
refl 19204
law 19362
subst 19323 19202 19194 19361 19363
subst 19208 19209 19195 19321 19364
* 19191 1
+ 19335 19307
= 19366 19367
* 5808 1
+ 9951 59
= 19369 19370
all 19371
spec 80 64 2386
spec 19372 19187 19373
spec 19368 4606 19374
subst 19193 19204 19195 19365 19375
subst 19193 19195 19060 19201 19376
* 19188 413
* 19191 671
= 19379 19366
= 671 1
= 1 4671
= 4671 1
= 18627 208
refl 4638
law 19385
subst 19384 4201 127 10530 19386
addS 127 0
law 19388
subst 19383 4638 413 19387 19389
refl 4635
law 19391
subst 19382 4635 413 19390 19392
subst 19381 4635 4606 4965 19393
refl 19378
law 19395
subst 19380 413 4606 19394 19396
* 1 671
= 19053 19398
= 19052 1
+ 64 9912
+ 19401 17
+ 2507 9815
+ 19403 1
+ 2507 19090
= 19404 19405
spec 5811 9912 5812
spec 19406 17 19407
= 19052 2537
= 19051 1
* 1 19100
* 5 25
+ 2507 59
= 19412 19413
spec 73 5 5695
spec 19414 1575 19415
= 19051 59
= 1439 1
= 1439 42
refl 556
law 19420
subst 19419 463 1575 9921 19421
subst 19418 5808 19100 19115 19422
refl 559
law 19424
subst 19417 556 19100 19423 19425
subst 19410 19411 19401 19416 19426
refl 560
law 19428
subst 19409 559 19401 19427 19429
subst 19400 19402 19188 19408 19430
refl 561
law 19432
subst 19399 560 19188 19431 19433
subst 19186 19378 19189 19397 19434
subst 19186 19189 19060 19377 19435
refl 562
law 19437
subst 19185 561 19060 19436 19438
subst 19056 19061 19050 19184 19439
subst 19055 562 19050 19440 19438
+ 19044 19100
+ 9912 19442
+ 19041 19443
+ 64 19444
+ 17 19445
+ 17 2231
+ 19065 19447
+ 9815 19448
+ 19062 19449
+ 2507 19450
+ 127 19451
= 19452 1
+ 17 19444
+ 64 19454
+ 127 19450
+ 2507 19456
= 19457 5767
= 19456 1
+ 17 19443
+ 19041 19460
+ 127 19449
+ 19062 19462
= 19463 19083
= 19462 1
+ 17 19442
+ 9912 19466
+ 127 19448
+ 9815 19468
= 19469 19090
= 19468 1
+ 19044 19101
+ 127 19447
+ 19065 19473
= 19474 19097
refl 19472
law 19476
subst 19475 19101 19046 19106 19477
+ 127 19097
+ 19065 128
= 19479 19480
spec 4667 19044 4668
spec 19481 19100 19482
subst 19471 19472 19047 19478 19483
refl 19467
law 19485
subst 19470 19466 19047 19484 19486
+ 127 19090
+ 9815 128
= 19488 19489
spec 4667 9912 4668
spec 19490 19442 19491
subst 19465 19467 19048 19487 19492
refl 19461
law 19494
subst 19464 19460 19048 19493 19495
+ 127 19083
+ 19062 128
= 19497 19498
spec 4667 19041 4668
spec 19499 19443 19500
subst 19459 19461 19049 19496 19501
refl 19455
law 19503
subst 19458 19454 19049 19502 19504
+ 127 5767
+ 2507 128
= 19506 19507
spec 4667 64 4668
spec 19508 19444 19509
subst 19453 19455 19050 19505 19510
= 19039 128
= 19038 1
+ 1 2519
+ 51 19514
* 19515 19100
+ 5 9537
+ 51 19517
* 19518 19447
= 19519 1
+ 19041 19213
+ 64 19521
+ 19100 19522
+ 19062 19215
+ 2507 19524
+ 19447 19525
= 19526 1
+ 19044 1575
+ 9912 19528
+ 19041 19529
+ 64 19530
+ 5 19531
+ 19065 2231
+ 9815 19533
+ 19062 19534
+ 2507 19535
+ 17 19536
= 19537 1
+ 5 19530
+ 64 19539
+ 17 19535
+ 2507 19541
= 19542 5767
= 19541 1
+ 5 19529
+ 19041 19545
+ 17 19534
+ 19062 19547
= 19548 19083
= 19547 1
+ 5 19528
+ 9912 19551
+ 17 19533
+ 9815 19553
= 19554 19090
+ 17 19097
+ 19065 25
= 19556 19557
spec 5655 19044 5656
spec 19558 1575 19559
refl 19552
law 19561
subst 19555 19551 19442 19560 19562
+ 17 19090
+ 9815 25
= 19564 19565
spec 5655 9912 5656
spec 19566 19528 19567
subst 19550 19552 19443 19563 19568
refl 19546
law 19570
subst 19549 19545 19443 19569 19571
+ 17 19083
+ 19062 25
= 19573 19574
spec 5655 19041 5656
spec 19575 19529 19576
subst 19544 19546 19444 19572 19577
refl 19540
law 19579
subst 19543 19539 19444 19578 19580
+ 17 5767
= 19582 5806
spec 5655 64 5656
spec 19583 19530 19584
subst 19538 19540 19445 19581 19585
+ 1575 19522
+ 5 19587
+ 2231 19525
+ 17 19589
= 19590 25
= 19589 1
+ 1575 19521
+ 64 19593
+ 2231 19524
+ 2507 19595
= 19596 5767
= 19595 1
+ 1575 19213
+ 19041 19599
+ 2231 19215
+ 19062 19601
= 19602 19083
= 19601 1
+ 1575 19044
+ 9912 19605
+ 2231 19065
+ 9815 19607
= 19608 19090
spec 19113 19044 19114
refl 19606
law 19611
subst 19609 19605 19528 19610 19612
+ 2231 19090
+ 9815 19111
= 19614 19615
+ 2445 8
+ 2445 1
+ 5 19618
= 19617 19619
all 19620
spec 34 1575 2386
spec 19621 9912 19622
spec 19616 19044 19623
subst 19604 19606 19529 19613 19624
refl 19600
law 19626
subst 19603 19599 19529 19625 19627
+ 2231 19083
+ 19062 19111
= 19629 19630
spec 19621 19041 19622
spec 19631 19213 19632
subst 19598 19600 19530 19628 19633
refl 19594
law 19635
subst 19597 19593 19530 19634 19636
+ 2231 5767
+ 2507 19111
= 19638 19639
spec 19621 64 19622
spec 19640 19521 19641
subst 19592 19594 19531 19637 19642
refl 19588
law 19644
subst 19591 19587 19531 19643 19645
+ 19447 1
+ 17 19111
= 19647 19648
spec 18373 1575 18374
spec 19649 19522 19650
subst 19527 19588 19532 19646 19651
subst 19527 19532 19445 19586 19652
* 51 19100
* 19514 19100
+ 19654 19655
* 51 19447
* 19517 19447
+ 19657 19658
= 19659 1
+ 19100 19655
+ 19447 19658
= 19662 19647
= 19658 1
+ 19041 19044
+ 19401 19665
+ 19062 19065
+ 19403 19667
= 19668 1
+ 9912 19665
+ 64 19670
+ 9815 19667
+ 2507 19672
= 19673 5767
+ 9815 19083
+ 19062 19090
= 19675 19676
+ 19150 1
+ 5 19678
= 19153 19679
all 19680
spec 34 9912 2386
spec 19681 19041 19682
spec 19677 19044 19683
refl 19671
law 19685
subst 19674 19670 19521 19684 19686
spec 19406 19665 19407
subst 19669 19671 19522 19687 19688
* 2519 19100
+ 19411 19690
* 5 19447
* 9537 19447
+ 19692 19693
= 19694 1
+ 19401 19690
+ 19403 19693
= 19697 19404
= 19693 1
* 2519 5
* 2519 1575
+ 19700 19701
* 9537 17
* 9537 2231
+ 19703 19704
= 19705 1
+ 19041 19701
+ 19062 19704
= 19708 19083
= 19704 1
* 127 1575
* 1 19711
* 142 2231
* 5 19713
= 19714 59
= 19713 1
* 463 127
* 1438 142
= 19718 6812
refl 19717
law 19720
subst 19719 463 1575 9921 19721
= 1 19718
* 142 368
= 9899 19724
spec 9845 17 9846
spec 19725 127 19726
subst 19723 19717 19711 19727 19721
subst 19716 19717 19265 19722 19728
subst 19716 19265 19043 19270 19729
refl 19712
law 19731
subst 19715 19711 19043 19730 19732
spec 9928 1575 9930
subst 19710 19712 19044 19733 19734
refl 19707
law 19736
subst 19709 19701 19044 19735 19737
+ 1 19704
= 19705 19739
= 19703 1
* 1 163
* 5 161
= 19743 59
refl 19742
law 19745
subst 19744 163 3656 6815 19746
spec 9928 5 9930
subst 19741 19742 19041 19747 19748
refl 19702
law 19750
subst 19740 19700 19041 19749 19751
subst 19706 19707 19665 19738 19752
* 9537 25
+ 19703 9926
= 19754 19755
* 1565 8
* 1565 5
* 1565 1
+ 19758 19759
= 19757 19760
all 19761
spec 74 2519 2386
spec 19762 5 19763
spec 19756 1575 19764
subst 19699 19702 19665 19753 19765
refl 19696
law 19767
subst 19698 19690 19665 19766 19768
+ 1 19693
= 19694 19770
refl 19691
law 19772
subst 19771 19411 19401 19416 19773
subst 19695 19696 19666 19769 19774
* 19517 1
+ 59 9926
= 19776 19777
spec 79 2519 18536
spec 19778 19100 19779
subst 19664 19691 19666 19775 19780
subst 19664 19666 19522 19689 19781
refl 19661
law 19783
subst 19663 19655 19522 19782 19784
+ 1 19658
= 19659 19786
= 19657 1
* 51 1575
+ 247 19789
* 51 2231
+ 2541 19791
= 19792 1
+ 5 19789
+ 17 19791
= 19795 25
spec 56 1575 2386
refl 19794
law 19798
subst 19796 19789 1575 19797 19799
+ 1 19791
= 19792 19801
refl 19790
law 19803
subst 19802 247 5 3757 19804
subst 19793 19794 19100 19800 19805
* 51 25
+ 2541 55
= 19807 19808
spec 5728 5 5729
spec 19809 1575 19810
subst 19788 19790 19100 19806 19811
refl 19656
law 19813
subst 19787 19654 19100 19812 19814
subst 19660 19661 19523 19785 19815
* 19518 1
+ 55 19776
= 19817 19818
spec 2557 19514 2558
spec 19819 19100 19820
subst 19520 19656 19523 19816 19821
subst 19520 19523 19445 19653 19822
* 19515 556
* 19518 1439
= 19825 19817
refl 19824
law 19827
subst 19826 556 19100 19423 19828
* 1 1439
= 19038 19830
= 776 1
+ 19514 51
+ 19517 51
= 19834 1
+ 51 2519
+ 1 19836
spec 4958 2519 4960
+ 2519 51
+ 1 19839
+ 9537 51
+ 5 19841
= 19842 8
+ 9537 1
+ 1 9537
= 19844 19845
spec 15 2519 2386
spec 19846 51 19847
refl 19840
law 19849
subst 19843 19839 19836 19848 19850
+ 19517 1
+ 5 19844
= 19852 19853
spec 22 2519 4971
spec 19854 51 19855
subst 19835 19840 19837 19851 19856
subst 19835 19837 19515 19838 19857
s 19514
= 1 19834
+ 19514 0
s 19861
+ 19517 0
s 19863
= 19864 208
add0 19514
law 19866
refl 19862
law 19868
subst 19865 19861 19514 19867 19869
addS 19514 0
law 19871
subst 19835 19862 19859 19870 19872
refl 19833
law 19874
subst 19860 19833 19859 19873 19875
= 776 208
= 678 1
* 4606 1
* 4659 5
= 19880 1
+ 55 368
+ 247 1342
= 19883 1
+ 1 368
+ 5 1342
= 19886 8
refl 19885
law 19888
subst 19887 368 2519 9935 19889
+ 1 1342
= 19883 19891
refl 19882
law 19893
subst 19892 55 1 18973 19894
subst 19884 19885 19514 19890 19895
* 4659 1
+ 55 1344
= 19897 19898
spec 2557 127 2558
spec 19899 1 19900
subst 19881 19882 19514 19896 19901
= 678 64
refl 418
law 19904
subst 19903 413 4606 19394 19905
subst 19878 19879 19514 19902 19906
refl 555
law 19908
subst 19877 418 19514 19907 19909
subst 19832 19859 19833 19876 19910
subst 19832 19833 19515 19858 19911
refl 557
law 19913
subst 19831 555 19515 19912 19914
subst 19513 19824 19516 19829 19915
subst 19513 19516 19445 19823 19916
refl 558
law 19918
subst 19512 557 19445 19917 19919
subst 19040 19446 19050 19511 19920
subst 19040 19050 562 19441 19921
gen 19922
gen 19923
gen 19924
gen 19925
mp 567 19037 19926
intro 19927
imp 534 17847
all 19929
imp 19930 89
all 19931
imp 19932 89
imp 219 19933
all 19934
spec 19934 1 2386
spec 107 1 2386
mp 107 19936 19937
intro 19938
imp 417 17847
all 19940
imp 19941 89
all 19942
imp 19943 89
imp 494 19944
imp 19934 19945
all 19946
= 7 0
imp 19948 89
all 19949
imp 19950 89
imp 19951 545
all 19952
imp 19953 89
all 19954
imp 19955 89
imp 112 19956
ind 19934
s 3660
* 19959 1
* 267 0
s 19961
= 19960 19962
imp 19963 89
all 19964
imp 19965 89
imp 19951 19966
all 19967
spec 19954 0 2386
spec 196 1 2386
imp 112 201
imp 265 19971
spec 7322 0 7323
spec 19972 1 19973
mp 19951 19974 2386
mp 112 19975 7391
mp 195 19970 19976
intro 19977
dne 19978
intro 19979
gen 19980
mp 19968 19969 19981
intro 19982
intro 19983
mp 19957 19958 19984
spec 17071 5 17072
mp 117 19986 7328
mp 494 19987 2386
mp 219 2386 19988
* 16565 17
s 19990
= 17857 19991
imp 19992 89
all 19993
imp 19994 89
imp 10129 19995
all 19996
imp 19997 89
all 19998
imp 19999 89
= 3492 18051
imp 20001 89
all 20002
imp 20003 89
imp 20004 89
all 20005
* 624 5
= 20007 18062
imp 20008 89
all 20009
imp 20010 89
imp 20011 89
all 20012
imp 20013 89
imp 1406 20014
imp 17998 20015
imp 16563 20016
imp 10186 20017
imp 11033 979
imp 359 20019
all 20020
* 795 5
s 18087
= 20022 20023
imp 20024 89
all 20025
imp 20026 89
imp 20027 89
all 20028
imp 20029 89
imp 494 20030
imp 10116 20031
imp 20021 20032
imp 10215 20033
all 20034
imp 478 871
imp 359 20036
all 20037
* 828 5
* 15868 1
s 20040
= 20039 20041
imp 20042 89
all 20043
imp 20044 89
imp 20045 89
all 20046
imp 20047 89
imp 494 20048
imp 490 20049
imp 20038 20050
imp 10253 20051
all 20052
all 20053
spec 515 127 2386
spec 20054 17 20055
spec 20035 17 20056
spec 20018 5 20057
mp 474 20058 2386
mp 486 20059 2386
spec 107 17 2386
mp 10014 20060 20061
mp 850 20062 2386
* 18192 17
s 20064
= 18220 20065
imp 20066 89
all 20067
imp 20068 89
imp 13182 20069
all 20070
imp 20071 89
all 20072
imp 20073 89
= 7 899
imp 20075 89
all 20076
imp 20077 89
* 16822 1
* 16853 17
s 20080
= 20079 20081
imp 20082 89
all 20083
imp 20084 89
imp 20078 20085
all 20086
imp 20087 89
all 20088
imp 20089 89
* 142 20065
+ 20091 17
* 18192 20092
s 20093
= 18220 20094
imp 20095 89
all 20096
imp 20097 89
imp 13182 20098
all 20099
* 17 18051
+ 20101 1
spec 20088 20102 2386
* 828 1
= 20104 5
imp 20105 89
all 20106
imp 20107 89
s 18293
* 17906 20109
* 127 20109
+ 20111 5
* 16565 20112
s 20113
= 1 20094
* 18192 1
s 20116
* 142 20117
+ 20118 1
* 18192 20119
s 20120
* 18194 20117
= 20121 20122
* 16853 1
s 20124
* 5 20125
+ 20126 1
* 16853 20127
s 20128
* 16853 5
s 20130
* 20131 20125
= 20129 20132
all 20133
spec 526 16565 2386
spec 20134 127 20135
spec 20123 5 20136
refl 20114
law 20138
subst 20115 20114 20110 20137 20139
imp 2271 89
* 18194 20065
= 18220 20142
imp 20143 89
all 20144
imp 20145 89
* 16853 479
s 20147
= 20104 20148
imp 20149 89
all 20150
imp 20151 89
* 20148 5
= 20104 20153
imp 20154 89
all 20155
imp 20156 89
imp 20152 20157
= 18144 17
imp 20159 89
all 20160
imp 20161 89
= 18144 69
imp 20163 89
all 20164
imp 20165 89
imp 20162 20166
all 20167
* 208 281
s 20169
spec 379 20170 2386
spec 20168 17906 20171
spec 20158 20109 20172
= 20079 20148
imp 20174 89
all 20175
imp 20176 89
imp 5983 20177
spec 20178 1 2386
spec 224 142 17801
spec 381 142 10130
mp 13182 20181 2386
mp 16014 20180 20182
mp 20141 20183 2386
mp 1447 20179 20184
mp 18224 20173 20185
mp 20146 2386 20186
intro 20187
* 16853 127
s 20189
* 20148 20190
= 20079 20191
imp 20192 89
all 20193
imp 20194 89
subst 1153 1 142 2386 11313
* 899 800
s 20197
* 20198 1
= 20199 5
imp 20200 89
all 20201
imp 20202 89
* 20109 17906
= 1 20142
* 18194 1
* 1 18194
= 20206 20207
spec 66 17906 2386
spec 20208 20109 20209
refl 20110
law 20211
subst 20205 20110 20204 20210 20212
* 15838 1
= 20214 20065
imp 20215 89
all 20216
imp 20217 89
= 20199 20190
imp 20219 89
all 20220
imp 20221 89
* 20190 5
= 20199 20223
imp 20224 89
all 20225
imp 20226 89
imp 20222 20227
* 1115 833
s 20229
* 20230 1
= 20231 17
imp 20232 89
all 20233
imp 20234 89
= 20231 69
imp 20236 89
all 20237
imp 20238 89
imp 20235 20239
all 20240
spec 379 15810 2386
spec 20241 20109 20242
spec 20228 17906 20243
* 15810 17
= 20245 20109
spec 20216 17 2386
mp 20246 20247 2386
intro 20248
mp 20218 20244 20249
subst 20203 20204 20110 20213 20250
subst 20195 142 1 20196 20251
mp 20146 2386 20252
intro 20253
mp 20141 20188 20254
intro 20255
dne 20256
subst 20108 20110 20114 20140 20257
intro 20258
gen 20259
mp 20100 20103 20260
intro 20261
mp 20090 2386 20262
intro 20263
gen 20264
mp 20003 2386 20265
intro 20266
dne 20267
mp 20074 2386 20268
intro 20269
gen 20270
mp 20006 20063 20271
intro 20272
dne 20273
mp 20000 2386 20274
intro 20275
gen 20276
mp 19932 19989 20277
intro 20278
dne 20279
intro 20280
intro 20281
gen 20282
mp 19947 19985 20283
mp 19935 19939 20284
intro 20285
intro 20286
gen 20287
gen 20288
mp 554 19928 20289
intro 20290
* 17 6389
+ 20292 5
* 127 20293
s 20294
= 20295 1
* 17 17
* 5 20297
* 1 20298
+ 3653 2507
+ 20299 20300
+ 51 20301
s 463
* 20303 6389
= 1 20304
= 20304 1
+ 51 2507
* 20307 6391
+ 51 1575
* 20309 6833
= 20310 1
+ 20299 2507
+ 6391 20312
* 5 19043
+ 20314 1575
+ 6833 20315
= 20316 1
+ 3653 20312
+ 51 20318
+ 3656 20315
+ 51 20320
= 20321 246
+ 20314 1
+ 3656 20323
+ 20314 6396
= 20324 20325
+ 1570 8
= 20327 6845
all 20328
spec 34 3653 2386
spec 20329 20299 20330
spec 20326 2507 20331
refl 20319
law 20333
subst 20322 20318 20301 20332 20334
+ 6833 1
= 20336 6738
spec 5668 3653 5669
spec 20337 20312 20338
subst 20317 20319 20302 20335 20339
* 51 6391
* 2507 6391
+ 20341 20342
* 51 6833
* 1575 6833
+ 20344 20345
= 20346 1
+ 6391 20342
+ 6833 20345
= 20349 20336
= 20345 1
+ 2507 20299
= 2510 2545
spec 15 2507 2386
spec 20353 20299 20354
* 2507 3653
+ 19328 20356
* 1575 51
* 1575 3656
+ 20358 20359
= 20360 1
+ 2507 20356
+ 1575 20359
= 20363 2510
= 20359 1
* 1 20297
* 5 20366
* 5 19042
* 17 20368
= 20369 1
* 64 20297
spec 19337 20297 19338
* 59 20297
* 69 19042
* 1 19042
= 20374 20375
= 70 3653
spec 66 5 2386
spec 20377 1 20378
refl 20373
law 20380
subst 20376 59 64 20379 20381
= 1 20374
spec 9830 1 9831
spec 84 20297 20384
subst 20383 20373 20367 20385 20381
subst 20370 20373 20371 20382 20386
subst 20370 20371 20299 20372 20387
* 17 3653
* 5 20389
* 127 3656
* 17 20391
= 20392 70
= 20391 1
* 3653 17
spec 9958 17 9959
* 70 17
* 163 127
= 20398 2519
refl 20397
law 20400
subst 20399 70 3653 6403 20401
= 1 20398
spec 9829 17 9969
subst 20403 20397 20389 20404 20401
subst 20394 20397 20395 20402 20405
subst 20394 20395 20366 20396 20406
refl 20390
law 20408
subst 20393 20389 20366 20407 20409
spec 11947 3653 11948
subst 20365 20390 20367 20410 20411
subst 20365 20367 20299 20388 20412
refl 20362
law 20414
subst 20364 20356 20299 20413 20415
+ 1 20359
= 20360 20417
spec 53 2507 2386
refl 20357
law 20420
subst 20418 19328 2507 20419 20421
subst 20361 20362 20352 20416 20422
* 1575 246
+ 20358 9951
= 20424 20425
* 2231 8
+ 9817 9979
= 20427 20428
all 20429
spec 74 2507 2386
spec 20430 51 20431
spec 20426 3653 20432
subst 20351 20357 20352 20423 20433
subst 20351 20352 20312 20355 20434
refl 20348
law 20436
subst 20350 20342 20312 20435 20437
+ 1 20345
= 20346 20439
= 20344 1
* 51 3653
+ 5705 20442
* 51 3656
+ 5705 20444
= 20445 1
+ 51 20442
+ 51 20444
= 20448 246
spec 56 3653 2386
refl 20447
law 20451
subst 20449 20442 3653 20450 20452
+ 1 20444
= 20445 20454
refl 20443
law 20456
subst 20455 5705 51 5717 20457
subst 20446 20447 6391 20453 20458
spec 5724 3653 5730
subst 20441 20443 6391 20459 20460
refl 20343
law 20462
subst 20440 20341 6391 20461 20463
subst 20347 20348 20313 20438 20464
* 20309 1
+ 55 9951
= 20466 20467
spec 2557 2507 2558
spec 20468 6391 20469
subst 20311 20343 20313 20465 20470
subst 20311 20313 20302 20340 20471
* 20307 517
* 20309 6389
= 20474 20466
refl 20473
law 20476
subst 20475 517 6391 6434 20477
* 1 6389
= 20304 20479
= 20303 1
+ 2507 51
spec 20353 51 20354
s 2507
+ 1575 51
= 1 20485
= 20485 1
+ 2507 0
s 20488
+ 1575 0
s 20490
= 20491 208
add0 2507
law 20493
refl 20489
law 20495
subst 20492 20488 2507 20494 20496
addS 2507 0
law 20498
subst 20487 20489 20484 20497 20499
refl 20482
law 20501
subst 20486 20482 20484 20500 20502
= 20303 208
refl 522
law 20505
subst 20504 69 2507 9206 20506
subst 20481 20484 20482 20503 20507
subst 20481 20482 20307 20483 20508
refl 523
law 20510
subst 20480 522 20307 20509 20511
subst 20306 20473 20308 20478 20512
subst 20306 20308 20302 20472 20513
subst 20305 523 20302 20514 20511
+ 20301 51
+ 3656 1575
+ 20314 20517
+ 20518 51
= 20519 1
+ 51 20300
+ 20299 20521
+ 20314 246
+ 51 20323
= 20523 20524
* 17 19064
+ 20526 8
+ 20526 1
+ 5 20528
= 20527 20529
all 20530
spec 34 20299 2386
spec 20531 51 20532
spec 20525 20300 20533
+ 20300 51
+ 20299 20535
+ 20517 51
+ 20314 20537
= 20538 20323
= 20537 1
+ 3653 20307
= 6732 6738
spec 20329 51 20330
spec 20542 2507 20543
+ 3653 20482
+ 3656 20485
= 20546 6396
refl 20545
law 20548
subst 20547 20482 20307 20483 20549
+ 20517 1
+ 3656 2510
= 20551 20552
+ 6739 1
= 20554 20327
all 20555
spec 23 3653 2386
spec 20556 2507 20557
spec 20553 51 20558
subst 20540 20545 20541 20550 20559
subst 20540 20541 20521 20544 20560
refl 20536
law 20562
subst 20539 20535 20521 20561 20563
+ 20518 1
+ 20314 20551
= 20565 20566
+ 20526 5
+ 20568 1
= 20569 20527
all 20570
spec 23 20299 2386
spec 20571 20300 20572
spec 20567 51 20573
subst 20520 20536 20522 20564 20574
subst 20520 20522 20302 20534 20575
s 20301
= 1 20519
+ 20301 0
s 20579
+ 20518 0
s 20581
= 20582 208
add0 20301
law 20584
refl 20580
law 20586
subst 20583 20579 20301 20585 20587
addS 20301 0
law 20589
subst 20520 20580 20577 20588 20590
refl 20516
law 20592
subst 20578 20516 20577 20591 20593
= 20295 208
= 20294 1
* 1 2507
+ 20597 5
+ 1 20598
* 17 20599
* 5 1575
+ 20601 17
+ 5 20602
* 127 20603
= 20604 1
* 17 20598
+ 70 20606
* 127 20602
+ 163 20608
= 20609 1
+ 3653 20606
+ 3656 20608
= 20612 6396
= 20608 1
* 17 20597
+ 20615 69
* 127 20601
+ 20617 463
= 20618 1
+ 20299 69
+ 20314 463
= 20621 20323
refl 20620
law 20623
subst 20622 69 2507 9206 20624
+ 1 463
= 20618 20626
= 20617 1
* 17 2507
* 1 20629
* 5 19711
= 20631 59
= 19711 1
* 2507 17
spec 11947 17 11948
* 69 17
= 19717 2519
refl 20636
law 20638
subst 20637 69 2507 9206 20639
= 1 19717
spec 11957 17 11958
subst 20641 20636 20629 20642 20639
subst 20633 20636 20634 20640 20643
subst 20633 20634 20298 20635 20644
refl 20630
law 20646
subst 20632 20629 20298 20645 20647
* 3653 2507
spec 9958 2507 9959
* 70 2507
* 163 1575
= 20652 9912
refl 20651
law 20654
subst 20653 70 3653 6403 20655
= 1 20652
spec 9829 2507 9969
subst 20657 20651 20615 20658 20655
subst 20628 20651 20649 20656 20659
subst 20628 20649 20630 20650 20660
subst 20628 20630 20299 20648 20661
refl 20616
law 20663
subst 20627 20615 20299 20662 20664
subst 20619 20620 20312 20625 20665
+ 20601 1
* 127 20667
+ 20617 368
= 20668 20669
spec 19243 20597 19244
spec 20670 5 20671
subst 20614 20616 20312 20666 20672
refl 20611
law 20674
subst 20613 20606 20312 20673 20675
+ 1 20608
= 20609 20677
refl 20607
law 20679
subst 20678 70 3653 6403 20680
subst 20610 20611 20318 20676 20681
spec 19243 1 19244
spec 18478 20598 20683
subst 20605 20607 20318 20682 20684
subst 20605 20318 20301 20332 20685
= 20294 368
= 20293 1
+ 20598 1
+ 20602 5
= 20690 1
+ 20597 13
+ 20601 8
+ 5 20667
= 20693 20694
* 17 2231
+ 20696 8
+ 20696 1
+ 5 20698
= 20697 20699
all 20700
spec 34 20597 2386
spec 20701 1 20702
spec 20695 5 20703
+ 20597 8
+ 20601 18
= 20706 20667
refl 20705
law 20708
subst 20707 8 13 5793 20709
+ 20602 1
+ 20601 25
= 20711 20712
+ 20696 5
+ 20714 1
= 20715 20697
all 20716
spec 23 20597 2386
spec 20717 5 20718
spec 20713 1 20719
subst 20691 20705 20692 20710 20720
subst 20691 20692 20599 20704 20721
= 20293 13
= 20292 1
* 5 6391
* 17 6833
= 20726 1
+ 5 20597
spec 2566 20597 2567
* 5 3653
+ 5685 20730
* 17 3656
+ 9359 20732
= 20733 1
+ 5 20730
+ 17 20732
= 20736 25
= 20732 1
* 64 17
spec 19337 17 19338
* 59 17
* 69 127
= 20742 2519
refl 20741
law 20744
subst 20743 59 64 20379 20745
= 1 20742
spec 84 17 20384
subst 20747 20741 20730 20748 20745
subst 20738 20741 20739 20746 20749
subst 20738 20739 20597 20740 20750
refl 20735
law 20752
subst 20737 20730 20597 20751 20753
+ 1 20732
= 20733 20755
refl 20731
law 20757
subst 20756 5685 5 18488 20758
subst 20734 20735 20728 20754 20759
spec 18495 3653 18496
subst 20727 20731 20728 20760 20761
subst 20727 20728 20598 20729 20762
= 20292 70
refl 518
law 20765
subst 20764 517 6391 6434 20766
subst 20724 20725 20598 20763 20767
refl 519
law 20769
subst 20723 518 20598 20768 20770
subst 20688 20689 20599 20722 20771
refl 520
law 20773
subst 20687 519 20599 20772 20774
subst 20596 20600 20301 20686 20775
refl 521
law 20777
subst 20595 520 20301 20776 20778
subst 20296 20577 20516 20594 20779
subst 20296 20516 20302 20576 20780
subst 20296 20302 523 20515 20781
gen 20782
gen 20783
gen 20784
mp 527 20291 20785
intro 20786
* 14939 5
* 15810 1
s 20789
= 20788 20790
imp 20791 89
all 20792
imp 20793 89
imp 20794 89
all 20795
imp 20796 89
= 58 479
imp 20798 89
all 20799
spec 16562 208 2386
spec 350 1 2386
mp 350 20801 20802
= 128 142
imp 20804 89
all 20805
imp 20806 89
spec 10137 127 10138
= 7979 17
spec 532 5 2386
+ 183 5
= 1 20811
= 20811 1
+ 2533 5
= 20814 1
spec 5665 1 5670
subst 20815 4957 5756 5796 20816
= 20811 13
refl 7
law 20819
subst 20818 6 2531 2588 20820
subst 20813 5666 5756 20817 20821
subst 20812 7 5756 20822 20820
subst 7982 5756 7 20823 7989
subst 7982 7 17 2386 20824
mp 20809 20810 20825
intro 20826
mp 534 20808 20827
mp 20807 20828 2386
mp 1406 20803 20829
* 16704 5
s 20214
= 20831 20832
imp 20833 89
all 20834
imp 20835 89
imp 20836 89
all 20837
imp 20838 89
* 14939 1
* 14938 14938
* 14938 20841
s 20842
= 20840 20843
imp 20844 89
all 20845
= 246 14938
imp 20847 89
all 20848
imp 20849 89
spec 461 495 2386
= 246 678
imp 20852 89
all 20853
imp 20854 89
imp 359 20855
imp 10982 20856
spec 366 183 2386
spec 20857 479 20858
mp 10978 20859 18029
mp 10215 20860 2386
mp 20850 20851 20861
* 673 800
s 20863
* 20864 5
s 20199
= 20865 20866
imp 20867 89
all 20868
imp 20869 89
imp 20870 89
all 20871
imp 20872 89
* 671 17
* 671 16703
* 20874 20875
+ 20876 5
* 16704 20877
= 20878 20832
imp 20879 89
all 20880
imp 20881 89
* 413 14938
* 3566 20883
+ 20884 1
spec 20871 20885 2386
* 14939 20885
* 15810 20884
s 20888
= 20887 20889
spec 20880 20884 2386
= 20878 1
* 14939 20884
+ 20893 20840
* 16704 20876
+ 20895 20831
= 20896 1
+ 20893 20843
* 16703 16703
* 16703 20899
s 20900
+ 20895 20901
= 20902 1
* 623 20884
s 20904
+ 20893 20905
* 15748 20876
s 20907
+ 20895 20908
= 20909 1
+ 14939 623
* 20911 20884
s 20912
+ 16704 15748
* 20914 20876
s 20915
* 1 20876
s 20917
= 20916 20918
= 1 15838
= 15838 1
+ 413 183
* 20922 281
s 20923
+ 671 413
* 20925 629
s 20926
= 20927 1
+ 14938 623
s 20929
= 1 20914
+ 16704 1
+ 16703 1
s 20933
= 20932 20934
spec 11 14938 2386
spec 20935 623 20936
refl 20911
law 20938
subst 20931 20911 20930 20937 20939
= 20927 208
* 20925 1
+ 681 418
= 20942 20943
+ 673 5
* 20945 1
+ 17290 59
= 20946 20947
all 20948
spec 80 413 2386
spec 20949 183 20950
spec 20944 281 20951
refl 20924
law 20953
subst 20941 20923 20929 20952 20954
subst 20928 20930 20911 20940 20955
s 7834
= 15838 20957
+ 413 17
s 20959
= 1 20925
addS 413 17
law 20962
refl 20922
law 20964
subst 20961 20922 20960 20963 20965
= 673 208
+ 671 127
= 1 20968
refl 20959
law 20970
subst 20969 20959 142 2386 20971
refl 671
law 20973
subst 20967 142 20959 20972 20974
subst 18623 20960 20922 20966 20975
refl 15810
law 20977
subst 20958 671 20922 20976 20978
subst 20921 20924 20911 20956 20979
subst 20920 15810 20911 20980 20978
refl 20913
law 20982
subst 20919 20911 15810 20981 20983
+ 20893 20904
s 20985
+ 20895 20907
s 20987
= 20988 208
= 1 20915
* 20914 1
* 16704 1
* 15748 1
+ 20992 20993
= 20991 20994
+ 20864 5
* 20996 1
* 20864 1
+ 20998 59
= 20997 20999
all 21000
spec 80 14939 2386
spec 21001 623 21002
spec 20995 20884 21003
refl 20912
law 21005
subst 20990 20912 20985 21004 21006
refl 20986
law 21008
subst 20989 20985 20912 21007 21009
addS 20893 20904
law 21011
subst 20910 20986 20913 21010 21012
subst 20910 20913 20889 20984 21013
+ 20895 208
= 20902 21015
= 1 20907
= 20907 1
* 183 3566
* 281 20883
* 21019 21020
* 629 20875
* 1 21022
= 21023 20900
* 413 20874
= 1 21025
= 21025 1
* 413 11054
* 413 17
* 671 21029
= 21030 681
refl 21028
law 21032
subst 21031 11054 281 2386 21033
+ 20601 3656
+ 2507 21035
+ 5 21036
= 1 21030
= 21030 1
* 4606 5637
* 4659 19045
= 21041 1
+ 5637 21035
+ 19045 1
+ 17 2510
= 21044 21045
spec 18373 2507 18374
spec 21046 21035 21047
* 51 5637
* 127 5637
+ 21049 21050
* 51 19045
* 142 19045
+ 21052 21053
= 21054 1
+ 5637 21050
+ 19045 21053
= 21057 21044
= 21053 1
+ 3656 20601
spec 6744 20601 6745
* 127 2507
+ 163 21062
* 142 1575
+ 161 21064
= 21065 1
+ 3656 21062
+ 1570 21064
= 21068 6742
= 21064 1
* 5 463
* 17 1438
= 21072 70
refl 21071
law 21074
subst 21073 463 1575 9921 21075
* 3656 17
spec 9826 17 9832
* 163 17
* 161 127
= 21080 2519
refl 21079
law 21082
subst 21081 163 3656 6815 21083
= 1 21080
spec 9841 17 9847
subst 21085 21079 21062 21086 21083
subst 21070 21079 21077 21084 21087
subst 21070 21077 21071 21078 21088
subst 21070 21071 20601 21076 21089
refl 21067
law 21091
subst 21069 21062 20601 21090 21092
+ 1 21064
= 21065 21094
refl 21063
law 21096
subst 21095 163 3656 6815 21097
subst 21066 21067 21060 21093 21098
* 142 25
+ 161 1344
= 21100 21101
* 479 8
+ 1309 1311
= 21103 21104
all 21105
spec 74 127 2386
spec 21106 5 21107
spec 21102 2507 21108
subst 21059 21063 21060 21099 21109
subst 21059 21060 21035 21061 21110
refl 21056
law 21112
subst 21058 21050 21035 21111 21113
+ 1 21053
= 21054 21115
= 21052 1
* 51 2507
+ 247 21118
+ 2541 19789
= 21120 1
+ 5 21118
+ 17 19789
= 21123 25
spec 56 2507 2386
refl 21122
law 21126
subst 21124 21118 2507 21125 21127
+ 1 19789
= 21120 21129
refl 21119
law 21131
subst 21130 247 5 3757 21132
subst 21121 21122 5637 21128 21133
spec 19809 2507 19810
subst 21117 21119 5637 21134 21135
refl 21051
law 21137
subst 21116 21049 5637 21136 21138
subst 21055 21056 21043 21114 21139
spec 19899 5637 19900
subst 21042 21051 21043 21140 21141
subst 21042 21043 21037 21048 21142
* 4606 11054
* 4659 21029
= 21145 19897
= 21029 1
* 2533 5
* 4606 17
= 21149 1
+ 247 69
+ 2541 463
= 21152 1
+ 5 69
+ 17 463
= 21155 25
refl 21154
law 21157
subst 21156 69 2507 9206 21158
= 21152 20626
refl 21151
law 21161
subst 21160 247 5 3757 21162
subst 21153 21154 5637 21159 21163
= 19879 19882
spec 2557 17 2558
spec 21165 5 21166
subst 21150 21151 5637 21164 21167
= 21029 3653
refl 11054
law 21170
subst 21169 183 2533 4649 21171
subst 21147 21148 5637 21168 21172
refl 21144
law 21174
subst 21146 11054 5637 21173 21175
* 1 21029
= 21030 21177
subst 21178 413 4606 19394 21033
subst 21039 21144 21040 21176 21179
subst 21039 21040 21037 21143 21180
subst 21038 21028 21037 21181 21033
+ 5 3656
* 2533 21183
+ 17 1570
* 4606 21185
= 21186 1
+ 2507 20601
+ 21183 21188
+ 1575 20696
+ 21185 21190
= 21191 1
+ 3656 21188
+ 5 21193
+ 1570 21190
+ 17 21195
= 21196 25
= 21195 1
+ 2507 21060
+ 1570 20696
+ 1575 21200
= 21201 2510
refl 21199
law 21203
subst 21202 21060 21035 21061 21204
+ 1570 2510
+ 1575 6742
= 21206 21207
spec 6757 2507 6758
spec 21208 20601 21209
subst 21198 21199 21036 21205 21210
refl 21194
law 21212
subst 21197 21193 21036 21211 21213
+ 21185 1
+ 17 6742
= 21215 21216
spec 18373 3656 18374
spec 21217 21188 21218
subst 21192 21194 21037 21214 21219
* 51 21183
* 17 21183
+ 21221 21222
* 51 21185
* 127 21185
+ 21224 21225
= 21226 1
+ 21183 21222
+ 21185 21225
= 21229 21215
= 21225 1
+ 69 20732
* 127 1570
+ 463 21233
= 21234 1
+ 2507 20732
+ 1575 21233
= 21237 2510
= 21233 1
* 2507 127
spec 11947 127 11948
* 463 142
= 21242 6812
refl 20742
law 21244
subst 21243 69 2507 9206 21245
= 1 21242
spec 11957 127 11958
subst 21247 20742 20732 21248 21245
subst 21239 20742 21240 21246 21249
subst 21239 21240 20601 21241 21250
refl 21236
law 21252
subst 21238 20732 20601 21251 21253
+ 1 21233
= 21234 21255
refl 21232
law 21257
subst 21256 69 2507 9206 21258
subst 21235 21236 21188 21254 21259
* 127 25
+ 463 368
= 21261 21262
spec 19243 5 19244
spec 21263 3656 21264
subst 21231 21232 21188 21260 21265
refl 21228
law 21267
subst 21230 21222 21188 21266 21268
+ 1 21225
= 21226 21270
= 21224 1
+ 247 20444
* 51 1570
+ 2541 21274
= 21275 1
+ 5 20444
+ 17 21274
= 21278 25
spec 56 3656 2386
refl 21277
law 21281
subst 21279 20444 3656 21280 21282
+ 1 21274
= 21275 21284
refl 21273
law 21286
subst 21285 247 5 3757 21287
subst 21276 21277 21183 21283 21288
spec 19809 3656 19810
subst 21272 21273 21183 21289 21290
refl 21223
law 21292
subst 21271 21221 21183 21291 21293
subst 21227 21228 21189 21269 21294
spec 21165 21183 21166
subst 21187 21223 21189 21295 21296
subst 21187 21189 21037 21220 21297
* 2533 3566
* 4606 20874
= 21300 19879
= 20874 1
* 4606 5
* 4659 17
= 21304 1
+ 247 163
+ 2541 161
= 21307 1
+ 5 163
+ 17 161
= 21310 25
refl 21309
law 21312
subst 21311 163 3656 6815 21313
+ 1 161
= 21307 21315
refl 21306
law 21317
subst 21316 247 5 3757 21318
subst 21308 21309 21183 21314 21319
spec 19899 5 19900
subst 21305 21306 21183 21320 21321
= 20874 3653
refl 3566
law 21324
subst 21323 413 4606 19394 21325
subst 21302 21303 21183 21322 21326
refl 21299
law 21328
subst 21301 3566 21183 21327 21329
* 1 20874
= 21025 21331
refl 21019
law 21333
subst 21332 183 2533 4649 21334
subst 21027 21299 21184 21330 21335
subst 21027 21184 21037 21298 21336
subst 21027 21037 21028 21182 21337
subst 21027 21028 14938 21034 21338
subst 21026 21019 14938 21339 21334
* 16703 1
= 21341 20900
= 1 21022
= 21022 1
* 281 413
* 21345 14938
* 629 671
* 21347 16703
* 1 16703
= 21348 21349
spec 7835 413 7836
refl 21346
law 21352
subst 21350 21345 14938 21351 21353
= 1 21348
* 21347 1
* 629 681
= 21356 21357
spec 11852 413 11853
spec 21358 14938 21359
subst 21355 21346 21020 21360 21353
subst 21344 21346 20841 21354 21361
refl 21020
law 21363
subst 21343 21020 20841 21362 21364
refl 20842
law 21366
subst 21342 20841 21020 21365 21367
subst 21024 14938 21019 21340 21368
* 20874 1
* 15748 21370
* 21025 2707
= 21371 21372
* 15794 59
* 678 2828
= 21374 21375
all 21376
* 13801 59
* 1039 70
= 21378 21379
all 21380
all 21381
spec 469 183 2386
spec 21382 281 21383
spec 21377 3566 21384
spec 21373 20883 21385
subst 21018 21021 20842 21369 21386
refl 20904
law 21388
subst 21017 20904 20842 21387 21389
refl 20898
law 21391
subst 21016 20842 20904 21390 21392
subst 20903 20906 20889 21014 21393
+ 20895 1
= 20896 21395
refl 20894
law 21397
subst 21396 20840 20843 2386 21398
subst 20897 20898 20889 21394 21399
+ 20876 1
* 16704 21401
+ 20895 20992
= 21402 21403
* 20864 8
+ 20865 20998
= 21405 21406
all 21407
spec 74 14939 2386
spec 21408 20884 21409
spec 21404 1 21410
subst 20892 20894 20889 21400 21411
mp 20890 20891 21412
intro 21413
mp 20882 20886 21414
intro 21415
mp 20873 2386 21416
intro 21417
gen 21418
mp 20846 20862 21419
intro 21420
dne 21421
mp 20839 2386 21422
intro 21423
gen 21424
mp 20800 20830 21425
intro 21426
dne 21427
mp 20797 2386 21428
intro 21429
gen 21430
mp 493 2386 21431
intro 21432
dne 21433
intro 21434
intro 21435
intro 21436
intro 21437
gen 21438
gen 21439
gen 21440
gen 21441
mp 516 20787 21442
intro 21443
* 1438 69
= 21445 1
* 127 83
* 127 69
* 142 21448
= 21449 1
* 127 19336
* 161 163
= 1 21452
spec 9841 70 9847
refl 465
law 21455
subst 21453 465 21451 21454 21456
= 21449 1344
= 21448 1
* 17 163
= 1 21460
= 21460 1
= 21460 70
refl 19336
law 21464
subst 21463 70 3653 6403 21465
subst 21462 20730 20597 20751 21466
subst 21461 19336 20597 21467 21465
* 17 64
= 21062 1
* 1 69
= 21071 59
refl 21471
law 21473
subst 21472 69 2507 9206 21474
* 3653 5
spec 9958 5 9959
* 70 5
= 21079 3653
refl 21478
law 21480
subst 21479 70 3653 6403 21481
= 1 21079
spec 9829 5 9969
subst 21483 21478 21469 21484 21481
subst 21470 21478 21476 21482 21485
subst 21470 21476 21471 21477 21486
subst 21470 21471 20597 21475 21487
= 21448 368
refl 83
law 21490
subst 21489 59 64 20379 21491
subst 21459 21469 20597 21488 21492
subst 21459 20597 19336 21468 21493
refl 21447
law 21495
subst 21458 83 19336 21494 21496
subst 21450 21451 465 21457 21497
spec 19725 59 19726
subst 21446 21447 465 21498 21499
gen 21500
gen 21501
gen 21502
gen 21503
mp 470 21444 21504
intro 21505
* 17 20297
s 21507
= 11057 21508
imp 21509 89
all 21510
imp 21511 89
s 59
* 6 21513
= 21514 456
spec 21510 21513 2386
s 64
* 208 21517
* 1 1
* 1 21519
s 21520
= 21518 21521
* 6 5
s 21523
* 294 21524
= 21525 1
+ 21519 21520
+ 21519 21527
+ 21519 21528
+ 1 21529
+ 1 21530
+ 1 21531
+ 51 21532
+ 51 21533
* 208 208
* 208 21535
s 21536
* 6 6
* 6 21538
s 21539
= 1 21540
= 21540 1
+ 21533 51
+ 454 455
+ 454 21544
+ 454 21545
+ 5 21546
+ 5 21547
+ 5 21548
+ 51 21549
+ 21550 51
= 21551 1
+ 21532 51
+ 51 21553
+ 21549 51
+ 51 21555
= 21556 246
= 21555 1
+ 51 21531
+ 1 21559
spec 4958 21531 4960
+ 21531 51
+ 1 21562
+ 21548 51
+ 5 21564
= 21565 8
= 21564 1
+ 51 21530
+ 1 21568
spec 4958 21530 4960
+ 21530 51
+ 1 21571
+ 21547 51
+ 5 21573
= 21574 8
= 21573 1
+ 51 21529
+ 1 21577
spec 4958 21529 4960
+ 21529 51
+ 1 21580
+ 21546 51
+ 5 21582
= 21583 8
= 21582 1
+ 51 21528
+ 21519 21586
+ 454 246
+ 454 1
+ 51 21589
= 21588 21590
+ 20297 8
+ 20297 1
+ 5 21593
= 21592 21594
all 21595
spec 34 21519 2386
spec 21596 51 21597
spec 21591 21528 21598
+ 21528 51
+ 21519 21600
+ 21545 51
+ 454 21602
= 21603 21589
= 21602 1
+ 51 21527
+ 21519 21606
spec 21591 21527 21598
+ 21527 51
+ 21519 21609
+ 21544 51
+ 454 21611
= 21612 21589
= 21611 1
+ 51 21520
+ 21519 21615
spec 21591 21520 21598
+ 21520 51
+ 21519 21618
+ 455 51
+ 454 21620
= 21621 21589
+ 455 1
+ 1 455
= 21623 21624
spec 15 21520 2386
spec 21625 51 21626
refl 21619
law 21628
subst 21622 21618 21615 21627 21629
+ 21544 1
+ 454 21623
= 21631 21632
+ 20297 5
+ 21634 1
= 21635 21592
all 21636
spec 23 21519 2386
spec 21637 21520 21638
spec 21633 51 21639
subst 21614 21619 21616 21630 21640
subst 21614 21616 21606 21617 21641
refl 21610
law 21643
subst 21613 21609 21606 21642 21644
+ 21545 1
+ 454 21631
= 21646 21647
spec 21637 21527 21638
spec 21648 51 21649
subst 21605 21610 21607 21645 21650
subst 21605 21607 21586 21608 21651
refl 21601
law 21653
subst 21604 21600 21586 21652 21654
+ 21546 1
+ 454 21646
= 21656 21657
spec 21637 21528 21638
spec 21658 51 21659
subst 21585 21601 21587 21655 21660
subst 21585 21587 21577 21599 21661
refl 21581
law 21663
subst 21584 21580 21577 21662 21664
+ 21547 1
+ 5 21656
= 21666 21667
spec 22 21529 4971
spec 21668 51 21669
subst 21576 21581 21578 21665 21670
subst 21576 21578 21568 21579 21671
refl 21572
law 21673
subst 21575 21571 21568 21672 21674
+ 21548 1
+ 5 21666
= 21676 21677
spec 22 21530 4971
spec 21678 51 21679
subst 21567 21572 21569 21675 21680
subst 21567 21569 21559 21570 21681
refl 21563
law 21683
subst 21566 21562 21559 21682 21684
+ 21549 1
+ 5 21676
= 21686 21687
spec 22 21531 4971
spec 21688 51 21689
subst 21558 21563 21560 21685 21690
subst 21558 21560 21533 21561 21691
refl 21554
law 21693
subst 21557 21553 21533 21692 21694
+ 21550 1
+ 51 21686
= 21696 21697
spec 5668 21532 5669
spec 21698 51 21699
subst 21552 21554 21534 21695 21700
s 21533
= 1 21551
+ 21533 0
s 21704
+ 21550 0
s 21706
= 21707 208
add0 21533
law 21709
refl 21705
law 21711
subst 21708 21704 21533 21710 21712
addS 21533 0
law 21714
subst 21552 21705 21702 21713 21715
refl 21543
law 21717
subst 21703 21543 21702 21716 21718
= 21540 208
= 21539 1
+ 1 21519
+ 1 21722
+ 51 21723
* 246 21724
+ 5 454
+ 5 21726
+ 51 21727
* 2531 21728
= 21729 1
+ 1 21528
+ 21724 21731
+ 5 21545
+ 21728 21733
= 21734 1
+ 21723 21731
+ 51 21736
+ 21727 21733
+ 51 21738
= 21739 246
= 21738 1
+ 21722 21731
+ 1 21742
+ 21726 21733
+ 5 21744
= 21745 8
= 21744 1
+ 21519 21731
+ 1 21748
+ 454 21733
+ 5 21750
= 21751 8
+ 454 8
+ 5 21589
= 21753 21754
spec 21596 1 21597
spec 21755 21528 21756
refl 21749
law 21758
subst 21752 21748 21530 21757 21759
+ 21726 1
= 21761 21754
spec 22 21519 4971
spec 21762 21731 21763
subst 21747 21749 21531 21760 21764
refl 21743
law 21766
subst 21746 21742 21531 21765 21767
+ 21727 1
+ 5 21761
= 21769 21770
spec 22 21722 4971
spec 21771 21731 21772
subst 21741 21743 21532 21768 21773
refl 21737
law 21775
subst 21740 21736 21532 21774 21776
+ 21728 1
+ 51 21769
= 21778 21779
spec 5668 21723 5669
spec 21780 21731 21781
subst 21735 21737 21533 21777 21782
* 51 21724
* 1 21724
+ 21784 21785
* 51 21728
* 5 21728
+ 21787 21788
= 21789 1
+ 21724 21785
+ 21728 21788
= 21792 21778
= 21788 1
* 1 21723
+ 52 21795
* 5 21727
+ 5685 21797
= 21798 1
+ 1 21795
+ 5 21797
= 21801 8
= 21797 1
* 1 21722
+ 21519 21804
* 5 21726
+ 454 21806
= 21807 21589
* 5 8
+ 454 59
= 21809 21810
spec 73 1 5695
spec 21811 21519 21812
refl 21805
law 21814
subst 21808 21804 21527 21813 21815
spec 21811 21722 21812
subst 21803 21805 21528 21816 21817
refl 21800
law 21819
subst 21802 21795 21528 21818 21820
+ 1 21797
= 21798 21822
refl 21796
law 21824
subst 21823 52 1 5688 21825
subst 21799 21800 21731 21821 21826
spec 5694 21723 5696
subst 21794 21796 21731 21827 21828
refl 21791
law 21830
subst 21793 21785 21731 21829 21831
+ 1 21788
= 21789 21833
= 21787 1
* 51 21723
+ 5705 21836
* 51 21727
+ 5705 21838
= 21839 1
+ 51 21836
+ 51 21838
= 21842 246
= 21838 1
* 51 21722
+ 55 21845
* 51 21726
+ 247 21847
= 21848 1
+ 1 21845
+ 5 21847
= 21851 8
= 21847 1
* 51 21519
+ 55 21854
* 51 454
+ 247 21856
= 21857 1
+ 1 21854
+ 5 21856
= 21860 8
spec 56 21519 2386
refl 21859
law 21863
subst 21861 21854 21519 21862 21864
+ 1 21856
= 21857 21866
refl 21855
law 21868
subst 21867 55 1 18973 21869
subst 21858 21859 21722 21865 21870
spec 5728 1 5729
spec 5727 21519 21872
subst 21853 21855 21722 21871 21873
refl 21850
law 21875
subst 21852 21845 21722 21874 21876
+ 1 21847
= 21848 21878
refl 21846
law 21880
subst 21879 55 1 18973 21881
subst 21849 21850 21723 21877 21882
spec 5727 21722 21872
subst 21844 21846 21723 21883 21884
refl 21841
law 21886
subst 21843 21836 21723 21885 21887
+ 1 21838
= 21839 21889
refl 21837
law 21891
subst 21890 5705 51 5717 21892
subst 21840 21841 21724 21888 21893
spec 5724 21723 5730
subst 21835 21837 21724 21894 21895
refl 21786
law 21897
subst 21834 21784 21724 21896 21898
subst 21790 21791 21732 21832 21899
spec 2556 21724 3674
subst 21730 21786 21732 21900 21901
subst 21730 21732 21533 21783 21902
* 246 21535
* 2531 21538
= 21905 2554
= 21538 1
* 246 246
* 2531 2531
= 21909 1
+ 246 21722
spec 5667 21722 6780
* 1 246
+ 5722 21913
* 5 2531
+ 5673 21915
= 21916 1
+ 246 21913
+ 2531 21915
= 21919 5666
= 21915 1
+ 52 21519
+ 5685 454
+ 1 454
= 21923 21924
refl 21922
law 21926
subst 21925 52 1 5688 21927
spec 5694 1 5696
subst 21921 21922 21722 21928 21929
refl 21918
law 21931
subst 21920 21913 21722 21930 21932
+ 1 21915
= 21916 21934
= 5673 1
= 5706 1
+ 51 55
= 5709 246
refl 21938
law 21940
subst 21939 55 1 18973 21941
+ 1 247
= 5706 21943
refl 5723
law 21945
subst 21944 5705 51 5717 21946
subst 21937 21938 246 21942 21947
spec 5724 1 5730
subst 21936 5723 246 21948 21949
refl 21914
law 21951
subst 21935 5722 246 21950 21952
subst 21917 21918 21911 21933 21953
spec 2556 246 3674
subst 21910 21914 21911 21954 21955
subst 21910 21911 21724 21912 21956
* 246 208
* 2531 6
= 21959 2554
refl 21958
law 21961
subst 21960 208 246 3699 21962
* 1 6
= 21538 21964
refl 21535
law 21966
subst 21965 208 246 3699 21967
subst 21907 21958 21908 21963 21968
subst 21907 21908 21724 21957 21969
refl 21904
law 21971
subst 21906 21535 21724 21970 21972
* 1 21538
= 21539 21974
refl 21536
law 21976
subst 21975 208 246 3699 21977
subst 21721 21904 21725 21973 21978
subst 21721 21725 21533 21903 21979
refl 21537
law 21981
subst 21720 21536 21533 21980 21982
subst 21542 21702 21543 21719 21983
subst 21542 21543 21534 21701 21984
subst 21541 21537 21534 21985 21982
+ 51 21722
* 6727 21987
+ 51 21726
* 6729 21989
= 21990 1
+ 1 21731
+ 51 21992
+ 21987 21993
+ 5 21733
+ 51 21995
+ 21989 21996
= 21997 1
+ 21722 21993
+ 51 21999
+ 21726 21996
+ 51 22001
= 22002 246
= 22001 1
+ 21519 21993
+ 1 22005
+ 454 21996
+ 5 22007
= 22008 8
= 22007 1
+ 21519 21992
+ 51 22011
+ 454 21995
+ 51 22013
= 22014 246
= 22013 1
spec 21755 21731 21756
subst 22016 21749 21531 21760 22017
refl 22012
law 22019
subst 22015 22011 21531 22018 22020
spec 21591 21992 21598
subst 22010 22012 21559 22021 22022
refl 22006
law 22024
subst 22009 22005 21559 22023 22025
spec 21762 21993 21763
subst 22004 22006 21560 22026 22027
subst 22004 21560 21533 21561 22028
refl 22000
law 22030
subst 22003 21999 21533 22029 22031
+ 21989 1
+ 51 21761
= 22033 22034
spec 5668 21722 5669
spec 22035 21993 22036
subst 21998 22000 21534 22032 22037
* 51 21987
* 246 21987
+ 22039 22040
* 51 21989
* 2531 21989
+ 22042 22043
= 22044 1
+ 21987 22040
+ 21989 22043
= 22047 22033
= 22043 1
+ 1 21527
+ 21987 22050
+ 5 21544
+ 21989 22052
= 22053 1
+ 21722 22050
+ 51 22055
+ 21726 22052
+ 51 22057
= 22058 246
= 22057 1
+ 21519 22050
+ 1 22061
+ 454 22052
+ 5 22063
= 22064 8
spec 21755 21527 21756
refl 22062
law 22067
subst 22065 22061 21731 22066 22068
spec 21762 22050 21763
subst 22060 22062 21992 22069 22070
refl 22056
law 22072
subst 22059 22055 21992 22071 22073
spec 22035 22050 22036
subst 22054 22056 21993 22074 22075
* 1 21987
+ 22039 22077
* 5 21989
+ 22042 22079
= 22080 1
+ 21987 22077
+ 21989 22079
= 22083 22033
= 22079 1
+ 52 21804
+ 5685 21806
= 22087 1
+ 1 21804
+ 5 21806
= 22090 8
refl 22089
law 22092
subst 22091 21804 21527 21813 22093
+ 1 21806
= 22087 22095
refl 22086
law 22097
subst 22096 52 1 5688 22098
subst 22088 22089 22050 22094 22099
spec 5694 21722 5696
subst 22085 22086 22050 22100 22101
refl 22082
law 22103
subst 22084 22077 22050 22102 22104
+ 1 22079
= 22080 22106
= 22042 1
+ 5705 21845
+ 5705 21847
= 22110 1
+ 51 21845
+ 51 21847
= 22113 246
refl 22112
law 22115
subst 22114 21845 21722 21874 22116
= 22110 21878
refl 22109
law 22119
subst 22118 5705 51 5717 22120
subst 22111 22112 21987 22117 22121
spec 5724 21722 5730
subst 22108 22109 21987 22122 22123
refl 22078
law 22125
subst 22107 22039 21987 22124 22126
subst 22081 22082 22051 22105 22127
spec 2556 21987 3674
subst 22049 22078 22051 22128 22129
subst 22049 22051 21993 22076 22130
refl 22046
law 22132
subst 22048 22040 21993 22131 22133
+ 1 22043
= 22044 22135
refl 22041
law 22137
subst 22136 22039 21987 22124 22138
subst 22045 22046 21994 22134 22139
* 6729 1
+ 55 2554
= 22141 22142
spec 2557 246 2558
spec 22143 21987 22144
subst 21991 22041 21994 22140 22145
subst 21991 21994 21534 22038 22146
* 208 1
s 22148
* 6727 22149
* 6729 21524
= 22151 22141
= 21524 1
+ 21722 51
+ 21726 51
= 22155 1
+ 51 21519
+ 1 22157
spec 4958 21519 4960
+ 21519 51
+ 1 22160
+ 454 51
+ 5 22162
= 22163 8
= 21589 21924
spec 15 21519 2386
spec 22165 51 22166
refl 22161
law 22168
subst 22164 22160 22157 22167 22169
spec 21762 51 21763
subst 22156 22161 22158 22170 22171
subst 22156 22158 21987 22159 22172
s 21722
= 1 22155
+ 21722 0
s 22176
+ 21726 0
s 22178
= 22179 208
add0 21722
law 22181
refl 22177
law 22183
subst 22180 22176 21722 22182 22184
addS 21722 0
law 22186
subst 22156 22177 22174 22185 22187
refl 22154
law 22189
subst 22175 22154 22174 22188 22190
= 21524 208
= 21523 1
* 246 1
* 2531 5
= 22195 1
+ 55 21519
+ 247 454
= 22198 21924
refl 22197
law 22200
subst 22199 55 1 18973 22201
spec 2556 1 3674
subst 22196 22197 21722 22202 22203
= 21523 64
refl 22148
law 22206
subst 22205 208 246 3699 22207
subst 22193 22194 21722 22204 22208
refl 22149
law 22210
subst 22192 22148 21722 22209 22211
subst 22153 22174 22154 22191 22212
subst 22153 22154 21987 22173 22213
refl 22150
law 22215
subst 22152 22149 21987 22214 22216
* 1 21524
= 21525 22218
* 6717 22149
refl 22220
law 22221
subst 22219 6717 6727 6806 22222
subst 21526 22150 21988 22217 22223
subst 21526 21988 21534 22147 22224
subst 21526 21534 21537 21986 22225
subst 21522 208 5 13151 22226
mp 21515 21516 22227
intro 22228
mp 21512 2386 22229
intro 22230
gen 22231
mp 211 13144 22232
intro 22233
dne 22234
intro 22235
gen 22236
mp 462 21506 22237
intro 22238
spec 213 1 2386
mp 207 22240 11316
intro 22241
gen 22242
mp 453 22239 22243
intro 22244
imp 440 89
all 22246
= 17091 17
imp 22248 89
all 22249
imp 22250 89
imp 22251 89
imp 726 22252
imp 22253 89
imp 22254 89
all 22255
imp 22256 89
spec 430 3746 2386
spec 22257 17 22258
imp 734 89
all 22260
imp 22261 89
spec 22260 1 2386
imp 17098 734
* 496 1
+ 22265 5
= 22266 281
imp 22267 89
all 22268
imp 22269 89
imp 22270 89
imp 14632 22271
imp 22272 89
imp 22273 14641
all 22274
= 433 629
imp 22276 89
all 22277
imp 22278 89
imp 22279 89
imp 271 22280
imp 22281 89
= 629 273
imp 22283 89
all 22284
imp 22285 89
imp 22286 89
imp 271 22287
imp 22288 89
imp 22282 22289
all 22290
all 22291
spec 444 127 2386
spec 22292 17 22293
spec 22275 5 22294
spec 22264 1 22295
mp 440 22296 2386
mp 280 22263 22297
intro 22298
mp 22262 2386 22299
intro 22300
gen 22301
mp 22247 22259 22302
intro 22303
dne 22304
gen 22305
gen 22306
gen 22307
mp 451 22245 22308
intro 22309
mp 439 2386 17237
intro 22311
dne 22312
mp 271 2386 22313
mp 437 2386 2386
intro 22315
intro 22316
mp 439 2386 22317
intro 22318
dne 22319
spec 575 1 2386
= 1 17250
subst 22322 433 142 2386 17258
subst 11034 433 273 17259 22323
mp 274 22321 22324
intro 22325
mp 577 2386 22326
intro 22327
gen 22328
mp 436 22320 22329
intro 22330
dne 22331
mp 277 22314 22332
intro 22333
intro 22334
gen 22335
gen 22336
gen 22337
gen 22338
mp 445 22310 22339
intro 22340
= 419 183
imp 22342 89
all 22343
imp 22344 89
imp 22345 89
imp 417 22346
imp 22347 89
imp 22348 89
all 22349
imp 22350 89
imp 429 22351
all 22352
= 13156 0
imp 22354 89
all 22355
imp 22356 89
imp 22357 89
imp 13155 22358
imp 22359 89
imp 22360 89
all 22361
imp 22362 89
ind 429
+ 58 0
= 22365 0
imp 22366 89
all 22367
imp 22368 89
imp 22369 89
imp 350 22370
imp 22371 89
spec 22361 0 2386
mp 350 2386 20802
* 208 0
+ 22375 0
= 22376 0
spec 22367 0 2386
* 6 0
+ 22379 0
= 22380 1
mul0 208
law 22382
add0 22375
law 22384
subst 22381 22375 0 22383 22385
mp 22377 22378 22386
intro 22387
mp 22369 22374 22388
intro 22389
mp 22372 22373 22390
intro 22391
mp 22363 22364 22392
+ 681 5
= 22394 413
imp 22395 89
all 22396
imp 22397 89
imp 22398 89
imp 10129 22399
imp 22400 89
imp 22401 89
all 22402
imp 22403 89
mp 423 2386 2386
intro 22405
intro 22406
mp 425 2386 22407
intro 22408
dne 22409
+ 17290 5
= 22411 671
imp 22412 89
all 22413
imp 22414 89
imp 22415 89
imp 13182 22416
imp 22417 89
imp 22418 89
all 22419
imp 22420 89
= 6 413
imp 22422 89
= 7175 671
imp 22424 89
all 22425
imp 22426 89
+ 681 183
= 22428 413
imp 22429 89
all 22430
imp 22431 89
imp 22432 89
imp 22427 22433
imp 22434 89
spec 22419 6 2386
imp 2564 89
imp 22437 7200
imp 7319 22438
spec 225 6 2386
spec 22439 413 22440
mp 16440 22441 2386
mp 22423 22442 2386
mp 22427 2386 22443
+ 418 6
= 22445 183
spec 22430 1 2386
+ 678 183
= 22448 1
s 419
s 17280
= 22451 208
refl 22450
law 22453
subst 22452 419 17 2386 22454
addS 418 5
law 22456
subst 22449 22450 183 22455 22457
mp 22446 22447 22458
intro 22459
mp 22432 22444 22460
intro 22461
mp 22435 22436 22462
intro 22463
mp 22421 2386 22464
intro 22465
+ 681 0
= 22467 413
imp 22468 89
all 22469
imp 22470 89
imp 22471 89
imp 10982 22472
imp 22473 89
spec 22419 0 2386
spec 350 127 2386
mp 10982 2386 22476
* 413 208
+ 22478 0
= 22479 183
spec 22469 208 2386
+ 17704 0
= 22482 1
+ 418 413
= 17549 1
+ 64 1
+ 64 183
= 22486 22487
= 1 671
subst 2523 6 413 2386 2525
refl 413
law 22491
subst 22489 413 6 22490 22492
+ 58 6
refl 22494
law 22495
subst 22488 6 413 22493 22496
subst 22485 22445 183 22458 22497
mulS 413 1
law 22499
add0 22478
law 22501
subst 22483 22478 22484 22500 22502
subst 22483 22484 183 22498 22503
mp 22480 22481 22504
intro 22505
mp 22471 22477 22506
intro 22507
mp 22474 22475 22508
intro 22509
mp 22421 2386 22510
intro 22511
mp 22423 22466 22512
intro 22513
dne 22514
mp 22421 2386 22515
intro 22516
gen 22517
mp 422 22410 22518
intro 22519
dne 22520
intro 22521
mp 425 2386 17440
intro 22523
dne 22524
mp 417 22522 22525
mp 22404 2386 22526
intro 22527
gen 22528
mp 428 2386 22529
intro 22530
dne 22531
intro 22532
gen 22533
mp 22353 22393 22534
gen 22535
mp 431 22341 22536
intro 22537
= 8 413
imp 22539 89
all 22540
imp 22541 89
imp 22542 398
imp 359 22543
all 22544
imp 22545 402
imp 22546 89
imp 22547 89
imp 359 22548
imp 22549 89
imp 22550 89
all 22551
imp 22552 89
imp 410 22553
all 22554
imp 1194 398
imp 359 22556
all 22557
imp 22558 215
imp 22559 89
imp 22560 89
imp 359 22561
imp 22562 89
imp 22563 89
all 22564
imp 22565 89
ind 410
= 59 183
imp 22568 89
all 22569
imp 22570 89
imp 1194 22571
imp 359 22572
all 22573
imp 117 89
imp 22574 22575
imp 22576 89
imp 22577 89
imp 350 22578
imp 22579 89
spec 22564 208 2386
= 246 0
imp 22582 89
all 22583
imp 22584 89
spec 196 0 2386
spec 5485 1 5486
spec 5484 0 22587
mp 359 22588 2386
mp 1194 22589 2386
mp 22585 22586 22590
intro 22591
dne 22592
intro 22593
intro 22594
gen 22595
mp 22574 2386 22596
mp 117 22597 7328
intro 22598
mp 22577 22374 22599
intro 22600
mp 22580 22581 22601
intro 22602
mp 22566 22567 22603
= 8 671
imp 22605 89
all 22606
imp 22607 89
imp 22608 398
imp 359 22609
all 22610
imp 745 89
imp 22611 22612
imp 22613 89
imp 22614 89
imp 359 22615
imp 22616 89
imp 22617 89
all 22618
imp 22619 89
* 5 183
= 246 22621
imp 22622 89
all 22623
imp 22624 89
* 17 413
= 59 22626
imp 22627 89
all 22628
imp 22629 89
imp 22542 22630
imp 359 22631
all 22632
= 128 22621
imp 22634 89
all 22635
imp 22636 89
imp 22637 89
imp 22633 22638
imp 22639 89
imp 22640 89
imp 22625 22641
imp 22642 89
spec 22618 21964 2386
spec 366 1 2386
spec 365 6 22645
mp 359 22646 2386
spec 350 5 2386
mp 11335 22647 22648
mp 22625 2386 22649
imp 2523 89
spec 9344 183 9346
imp 478 289
imp 359 22653
spec 22654 1 2386
mp 359 22655 2386
spec 381 17 10130
spec 224 183 17801
mp 22542 22658 2386
mp 22651 22659 2386
mp 417 22657 22660
mp 394 22656 22661
mp 398 22652 22662
mp 22630 2386 22663
intro 22664
= 64 22621
spec 22628 5 2386
= 3653 22626
subst 1153 1 183 2386 11313
* 1 413
= 418 22670
spec 66 183 2386
spec 22671 5 22672
subst 22668 183 1 22669 22673
mp 22666 22667 22674
intro 22675
mp 22630 2386 22676
intro 22677
mp 22651 22665 22678
intro 22679
dne 22680
intro 22681
intro 22682
gen 22683
mp 22633 2386 22684
= 8 22621
imp 22686 89
all 22687
imp 22688 89
spec 7376 1 7377
spec 17949 21964 22690
mp 136 22691 2386
spec 389 1 2386
spec 388 6 22693
mp 11335 22694 22648
mp 22689 22692 22695
mp 22637 22685 22696
intro 22697
mp 22640 22650 22698
intro 22699
mp 22643 22644 22700
intro 22701
intro 22702
mp 136 2386 2386
intro 22704
intro 22705
mp 403 2386 22706
intro 22707
dne 22708
mp 136 22703 22709
intro 22710
mp 401 2386 2386
intro 22712
intro 22713
mp 403 2386 22714
intro 22715
dne 22716
mp 401 22711 22717
intro 22718
mp 404 2386 2386
intro 22720
intro 22721
mp 406 2386 22722
intro 22723
dne 22724
mp 404 22719 22725
intro 22726
mp 406 2386 16406
intro 22728
dne 22729
mp 359 22727 22730
intro 22731
mp 407 22732 2386
mp 22620 2386 22733
intro 22734
gen 22735
mp 409 2386 22736
intro 22737
dne 22738
intro 22739
gen 22740
mp 22555 22604 22741
gen 22742
mp 412 22538 22743
intro 22744
+ 9359 1
= 22746 69
imp 22747 89
all 22748
imp 22749 89
= 25 9359
imp 22751 89
all 22752
imp 22753 89
= 128 19233
imp 22755 89
all 22756
imp 22757 89
+ 19233 1
= 22759 5
imp 22760 89
all 22761
imp 22762 89
imp 22763 136
imp 22758 22764
spec 17950 5685 17951
spec 22765 59 22766
= 5 5685
spec 17804 5685 17805
= 1 9359
refl 5685
law 22771
subst 22770 5685 5 18488 22772
mp 22768 22769 22773
mp 22754 22767 22774
= 22759 163
imp 22776 89
all 22777
imp 22778 89
imp 359 22779
imp 10014 22780
= 162 1342
imp 22782 89
all 22783
imp 22784 89
imp 123 22785
imp 17998 22786
all 22787
= 10579 163
imp 22789 89
all 22790
imp 22791 89
imp 123 22792
imp 11029 22793
all 22794
all 22795
spec 172 5 2386
spec 22796 5 22797
spec 22788 51 22798
spec 22781 1 22799
mp 10010 22800 10036
mp 359 22801 2386
mp 22750 22775 22802
intro 22803
gen 22804
gen 22805
mp 390 22745 22806
intro 22807
+ 2569 1
= 22809 2565
imp 22810 89
all 22811
imp 22812 89
= 4684 18
imp 22814 89
all 22815
imp 22816 89
imp 22817 17947
all 22818
spec 181 5 2386
spec 22819 1 22820
spec 179 51 22821
= 184 2565
imp 22823 89
all 22824
imp 22825 89
= 22809 183
imp 22827 89
all 22828
imp 22829 89
+ 4635 1
= 22831 413
imp 22832 89
all 22833
imp 22834 89
= 22831 5
imp 22836 89
all 22837
imp 22838 89
imp 7319 22839
imp 22835 22840
+ 4671 1
= 22842 17
imp 22843 89
all 22844
imp 22845 89
= 22842 5
imp 22847 89
all 22848
imp 22849 89
imp 123 22850
imp 22846 22851
all 22852
spec 140 2565 2386
spec 22853 6 22854
spec 22841 3680 22855
= 2565 6
imp 2571 22839
spec 125 2565 2386
spec 22858 6 22859
subst 2523 6 2531 2588 2525
subst 2571 2531 6 22861 2568
mp 22857 22860 22862
mp 22830 22856 22863
= 7 2565
imp 22865 89
all 22866
imp 22867 89
imp 201 7319
imp 11042 22869
spec 14064 208 14065
spec 22870 3680 22871
mp 188 22872 2386
= 208 3680
spec 6193 3680 6194
subst 3683 3680 246 3682 3697
subst 3679 246 3680 22876 3699
mp 22874 22875 22877
mp 22868 22873 22878
mp 22826 22864 22879
mp 22813 22822 22880
intro 22881
gen 22882
gen 22883
mp 383 22808 22884
intro 22885
= 1344 463
imp 22887 89
all 22888
imp 22889 89
* 127 64
= 22891 69
spec 22888 64 2386
* 142 2507
= 22894 1
* 368 5
* 1342 17
= 22897 3653
refl 22896
law 22899
subst 22898 368 17 2386 22900
= 1 22897
spec 9941 5 9942
subst 22902 22896 22891 22903 22900
subst 22895 22896 69 22901 22904
mp 22892 22893 22905
intro 22906
mp 22890 2386 22907
intro 22908
gen 22909
mp 371 2386 22910
intro 22911
dne 22912
intro 22913
gen 22914
gen 22915
gen 22916
mp 380 22886 22917
intro 22918
+ 5705 1
= 22920 69
imp 22921 89
all 22922
imp 22923 89
= 246 5705
imp 22925 89
all 22926
imp 22927 89
= 22920 5
imp 22929 89
all 22930
imp 22931 89
imp 22932 359
imp 22928 22933
spec 5485 5705 5486
spec 22934 59 22935
= 51 5705
imp 8628 359
spec 125 51 2386
spec 22938 5705 22939
= 1 5705
refl 5705
law 22942
subst 22941 5705 51 5717 22943
mp 22937 22940 22944
mp 22928 22936 22945
= 22920 163
imp 22947 89
all 22948
imp 22949 89
imp 359 22950
imp 604 22951
= 18009 1342
imp 22953 89
all 22954
imp 22955 89
imp 123 22956
imp 474 22957
all 22958
spec 18024 5 18025
spec 22959 51 22960
spec 22952 1 22961
mp 355 22962 2386
mp 359 22963 2386
mp 22924 22946 22964
intro 22965
intro 22966
gen 22967
gen 22968
mp 367 22919 22969
intro 22970
gen 11341
mp 351 22971 22972
intro 22973
= 0 254
imp 22975 89
all 22976
imp 22977 89
imp 22978 89
imp 252 22979
imp 22980 89
= 0 304
imp 22982 89
all 22983
imp 22984 89
imp 22985 89
imp 302 22986
imp 22987 89
imp 1826 22988
imp 1826 89
= 0 318
imp 22991 89
all 22992
imp 22993 89
imp 22994 89
imp 317 22995
imp 22996 89
imp 22990 22997
imp 22998 89
imp 22989 22999
imp 23000 89
imp 16468 23001
imp 265 23002
all 23003
all 23004
imp 22981 89
imp 23005 23006
imp 23007 89
imp 23008 89
imp 22981 23009
imp 23010 89
imp 23011 89
all 23012
imp 23013 89
spec 343 0 2386
* 51 0
s 23016
= 246 23017
imp 23018 89
all 23019
imp 23020 89
* 1 23017
+ 23022 0
= 0 23023
imp 23024 89
all 23025
imp 23026 89
imp 23027 89
imp 23021 23028
imp 23029 89
* 183 0
s 23031
= 7 23032
imp 23033 89
all 23034
imp 23035 89
* 1 23032
+ 23037 5
= 0 23038
imp 23039 89
all 23040
imp 23041 89
imp 23042 89
imp 23036 23043
imp 23044 89
* 296 0
s 23046
= 295 23047
imp 23048 89
all 23049
imp 23050 89
* 1 23047
+ 23052 6
= 0 23053
imp 23054 89
all 23055
imp 23056 89
imp 23057 89
imp 23051 23058
imp 23059 89
imp 897 23060
= 7 23047
imp 23062 89
all 23063
imp 23064 89
+ 23052 5
= 0 23066
imp 23067 89
all 23068
imp 23069 89
imp 23070 89
imp 23065 23071
imp 23072 89
imp 898 23073
imp 23074 89
imp 23061 23075
imp 23076 89
imp 23045 23077
imp 265 23078
all 23079
all 23080
imp 23030 89
imp 23081 23082
imp 23083 89
imp 23084 89
imp 23030 23085
imp 23086 89
spec 23012 0 2386
+ 51 0
= 23089 23017
spec 23019 0 2386
= 23089 1
= 1 23017
= 23017 208
mul0 51
law 23095
refl 23017
law 23097
subst 23094 23016 0 23096 23098
subst 23093 23017 51 23099 23098
add0 51
law 23101
subst 23092 51 23017 23100 23102
mp 23090 23091 23103
intro 23104
mp 23021 2386 23105
* 0 23017
+ 23107 0
= 0 23108
spec 23025 0 2386
= 1 23108
= 23108 1
+ 0 0
add0 0
law 23114
= 23108 3685
= 23107 1
* 0 51
spec 49 51 2386
= 23107 48
refl 23107
law 23121
subst 23120 23017 51 23099 23122
subst 23117 23118 0 23119 23123
refl 23108
law 23125
subst 23116 23107 0 23124 23126
subst 23112 23113 0 23115 23127
subst 23111 23108 0 23128 23126
mp 23109 23110 23129
intro 23130
mp 23027 23106 23131
intro 23132
mp 23030 2386 23133
mp 23081 2386 16496
mp 23030 23135 23133
intro 23136
mp 23084 23134 23137
intro 23138
mp 23087 23088 23139
intro 23140
mp 23014 23015 23141
intro 23142
gen 23143
mp 346 22974 23144
intro 23145
imp 132 89
= 236 235
= 235 9791
imp 23149 10181
imp 20807 23150
= 9791 236
imp 23152 1453
imp 17947 23153
all 23154
spec 241 5 2386
spec 23155 17 23156
spec 23151 1 23157
imp 22612 478
spec 221 17 2386
spec 23159 5 23160
mp 23147 23161 2386
mp 490 23158 23162
= 1 5617
refl 235
law 23165
subst 23164 235 236 2386 23166
mp 23148 23163 23167
subst 1242 5 17 23168 4567
mp 37 2386 23169
intro 23170
= 9791 235
imp 23172 13645
imp 147 23173
* 142 208
= 23175 236
imp 23176 10794
imp 7369 23177
all 23178
spec 241 17 2386
spec 23179 5 23180
spec 23174 1 23181
mp 132 23182 2386
mp 237 23183 2386
mp 37 2386 23184
intro 23185
mp 23147 23171 23186
intro 23187
dne 23188
intro 23189
gen 23190
gen 23191
gen 23192
mp 245 23146 23193
intro 23194
= 21964 0
= 142 143
= 1 18626
refl 4201
law 23199
subst 23198 4201 127 10530 23200
subst 23197 0 1 11314 23201
subst 12778 128 17 2386 23202
intro 23203
= 22486 0
= 5767 0
imp 23206 206
spec 233 64 2386
spec 23207 1 23208
+ 2507 5
= 23210 1
= 1 22621
mulS 1 5
law 23213
refl 21964
law 23215
subst 23212 21964 22486 23214 23216
subst 23211 21964 0 2386 23217
mp 23205 23209 23218
mp 206 23204 23219
intro 23220
+ 5617 21964
+ 5617 0
= 23222 23223
+ 1 22621
= 23225 3685
= 22621 0
imp 23226 23227
+ 1 22626
= 23229 13
= 22626 5
imp 23230 23231
all 23232
spec 46 21964 2386
spec 23233 0 23234
spec 23228 5617 23235
* 142 183
+ 23237 22621
= 23238 1
* 128 6
* 4683 183
= 23241 1
* 17 6
* 127 183
= 23244 1
+ 23237 0
= 1 23246
add0 5617
law 23248
refl 23223
law 23250
subst 23247 23223 5617 23249 23251
= 1 23237
refl 5617
law 23254
subst 23253 5617 23243 2386 23255
subst 23245 5617 23223 23252 23256
= 23241 5619
refl 23240
law 23259
subst 23258 128 17 2386 23260
subst 23242 23243 23223 23257 23261
+ 3656 127
+ 64 23263
+ 1 23264
= 1 23241
* 2537 2531
* 4952 2533
= 23268 1
+ 5635 23263
+ 5637 1
= 23271 5768
spec 22 64 4971
spec 23272 23263 23273
* 127 2531
+ 5674 23275
* 142 2533
+ 5677 23277
= 23278 1
+ 5635 23275
+ 5637 23277
= 23281 23271
= 23277 1
spec 4928 3656 4929
+ 19233 163
+ 9387 161
= 23286 1
+ 127 163
+ 142 161
= 23289 143
refl 23288
law 23291
subst 23290 163 3656 6815 23292
= 23286 21315
spec 53 127 2386
refl 23285
law 23296
subst 23294 19233 127 23295 23297
subst 23287 23288 3657 23293 23298
* 142 246
+ 9387 1344
= 23300 23301
spec 21106 51 21107
spec 23302 5 23303
subst 23283 23285 3657 23299 23304
subst 23283 3657 23263 23284 23305
refl 23280
law 23307
subst 23282 23275 23263 23306 23308
+ 1 23277
= 23278 23310
refl 23276
law 23312
subst 23311 5674 5635 5698 23313
subst 23279 23280 23270 23309 23314
* 4952 1
+ 59 1344
= 23316 23317
spec 79 127 18536
spec 23318 2531 23319
subst 23269 23276 23270 23315 23320
subst 23269 23270 23265 23274 23321
* 2537 6
* 4952 183
= 23324 23316
refl 23323
law 23326
subst 23325 6 2531 2588 23327
subst 23258 128 2537 4930 23260
subst 23242 23323 23267 23328 23329
subst 23242 23267 23265 23322 23330
subst 23266 23240 23265 23331 23260
+ 23263 5635
+ 1570 142
+ 23334 5637
= 23335 1
+ 64 127
+ 1 23337
+ 3656 23338
+ 2507 142
+ 5 23340
+ 1570 23341
= 23342 1
+ 3656 23337
+ 1 23344
+ 1570 23340
+ 5 23346
= 23347 8
+ 1570 5767
+ 2507 6742
= 23349 23350
spec 6757 64 6758
spec 23351 127 23352
refl 23345
law 23354
subst 23348 23344 23264 23353 23355
spec 6757 1 6758
spec 20328 23337 23357
subst 23343 23345 23265 23356 23358
+ 127 5635
+ 3656 23360
+ 142 5637
+ 1570 23362
= 23363 6742
= 23362 1
+ 127 64
+ 1 23366
+ 142 2507
+ 5 23368
= 23369 8
spec 4928 64 4929
refl 23367
law 23372
subst 23370 23366 23337 23371 23373
spec 4666 64 18849
subst 23365 23367 23338 23374 23375
refl 23361
law 23377
subst 23364 23360 23338 23376 23378
+ 23334 1
+ 1570 143
= 23380 23381
+ 2234 5
+ 23383 1
= 23384 6753
all 23385
spec 23 3656 2386
spec 23386 127 23387
spec 23382 5635 23388
subst 23336 23361 23339 23379 23389
subst 23336 23339 23265 23359 23390
+ 23263 21964
+ 23334 22621
= 23393 23380
= 22621 1
= 22621 59
subst 23396 6 2531 2588 23216
subst 23395 5674 5635 5698 23397
refl 23392
law 23399
subst 23394 21964 5635 23398 23400
= 23238 23225
= 23237 1
= 23237 1344
subst 23404 6 2531 2588 23255
subst 23403 23275 23263 23306 23405
refl 23222
law 23407
subst 23402 5617 23263 23406 23408
subst 23239 23392 23333 23401 23409
subst 23239 23333 23265 23391 23410
subst 23239 23265 23240 23332 23411
subst 23239 23240 23223 23262 23412
mp 23224 23236 23413
mp 23196 23221 23414
mp 13645 2386 23415
intro 23416
gen 23417
mp 131 2386 23418
intro 23419
dne 23420
intro 23421
intro 23422
gen 23423
gen 23424
gen 23425
mp 242 23195 23426
intro 23427
= 8931 0
= 208 0
imp 23429 23430
imp 232 23431
all 23432
= 3685 0
imp 23434 11293
ind 232
mp 23435 23436 11308
= 9 0
nz 8
law 23439
addS 5 1
law 23441
subst 8933 8931 9 23442 8937
subst 8930 8931 0 2386 23443
mp 23438 23440 23444
intro 23445
dne 23446
intro 23447
intro 23448
gen 23449
mp 23433 23437 23450
gen 23451
mp 234 23428 23452
intro 23453
spec 14064 1 14065
spec 7321 5 23455
spec 15207 1 15208
mp 123 23457 2386
mp 202 23458 2386
mp 201 23456 23459
mp 219 23460 2386
mp 16477 16478 23461
intro 23462
dne 23463
intro 23464
intro 23465
gen 23466
gen 23467
mp 230 23454 23468
intro 23469
mp 207 22240 2386
= 672 127
imp 23472 89
all 23473
imp 23474 89
spec 23473 1 2386
+ 671 5
= 23477 1
= 1 148
refl 150
law 23480
subst 23479 150 17 2386 23481
subst 1222 17 150 23482 5500
= 23477 143
+ 4606 1
+ 4659 5
= 23486 1
+ 4659 1
= 23488 4935
spec 5668 127 5669
spec 23489 1 23490
subst 23487 4662 4919 4933 23491
= 23477 13
refl 775
law 23494
subst 23493 413 4606 19394 23495
subst 23478 23485 4919 23492 23496
subst 23478 4919 4916 4950 23497
subst 23484 208 5 13151 23498
subst 23478 150 17 23483 23499
mp 7312 23476 23500
intro 23501
mp 23475 2386 23502
intro 23503
gen 23504
mp 211 23471 23505
intro 23506
dne 23507
mp 7315 2386 23508
intro 23509
= 127 128
subst 23511 0 1 11314 4207
subst 10772 25 5 2386 23512
mp 37 2386 23513
intro 23514
dne 23515
mp 7315 2386 23516
intro 23517
mp 207 23510 23518
intro 23519
dne 23520
mp 7315 2386 23521
intro 23522
gen 23523
mp 122 2386 23524
intro 23525
dne 23526
intro 23527
intro 23528
gen 23529
gen 23530
mp 226 23470 23531
intro 23532
imp 201 89
= 8 183
imp 23535 89
all 23536
imp 23537 89
imp 23534 23538
all 23539
imp 221 23540
all 23541
imp 112 89
imp 23543 1194
all 23544
ind 221
mp 112 2386 7391
intro 23547
dne 23548
intro 23549
gen 23550
mp 23545 23546 23551
spec 189 17 7326
spec 23159 1 2386
imp 745 11010
spec 190 17 2386
spec 23555 1 23556
mp 136 23557 2386
subst 10986 208 5 13151 23558
mp 7315 2386 23559
intro 23560
mp 402 23554 23561
mp 394 23553 23562
subst 22608 208 5 13151 23563
mp 10045 2386 23564
intro 23565
gen 23566
mp 211 23471 23567
intro 23568
dne 23569
mp 23538 2386 23570
intro 23571
spec 112 6 2386
subst 22542 0 1 11314 23573
mp 23538 2386 23574
intro 23575
mp 207 23572 23576
intro 23577
dne 23578
intro 23579
gen 23580
intro 23581
gen 23582
mp 23542 23552 23583
mp 222 23533 23584
intro 23585
imp 23430 89
= 6 208
imp 23588 89
all 23589
imp 23590 89
imp 23587 23591
imp 213 23592
all 23593
imp 11293 89
= 0 208
imp 23596 89
all 23597
imp 23598 89
imp 23595 23599
ind 213
mp 11293 2386 7394
intro 23602
dne 23603
intro 23604
mp 23600 23601 23605
= 208 208
spec 23589 1 2386
refl 208
law 23609
mp 23607 23608 23610
intro 23611
intro 23612
intro 23613
gen 23614
mp 23594 23606 23615
mp 214 23586 23616
intro 23617
mp 201 23456 2386
spec 125 1 2386
spec 124 5 23620
subst 1242 5 1 2386 4567
mp 1153 23621 23622
mp 219 23619 23623
mp 16477 16478 23624
intro 23625
intro 23626
gen 23627
gen 23628
mp 205 23618 23629
intro 23630
nz 1
law 23632
= 8931 2572
= 5823 3685
imp 23635 7219
+ 1 183
= 23637 13
= 183 5
imp 23638 23639
all 23640
spec 46 208 2386
spec 23641 0 23642
spec 23636 5 23643
subst 20813 5 2572 4211 2386
subst 8934 5756 7 20823 8939
subst 8934 7 2572 23645 23646
mp 23634 23644 23647
mp 23430 23633 23648
mp 89 2386 23649
intro 23650
gen 23651
mp 194 2386 23652
intro 23653
dne 23654
intro 23655
gen 23656
mp 197 23631 23657
intro 23658
spec 11040 1 2386
+ 413 5
= 23661 208
= 1 150
refl 25
law 23664
subst 23663 25 5 2386 23665
subst 1242 5 25 23666 4567
= 23661 1
+ 51 42
s 25
s 150
= 1 23671
= 23671 1
+ 42 51
+ 2517 51
= 23675 1
+ 1 2533
spec 4958 17 4960
+ 1 2569
+ 5 4635
= 23680 8
refl 23679
law 23682
subst 23681 2569 2533 4634 23683
+ 2517 1
= 23685 5653
spec 22 17 4971
spec 23686 51 23687
subst 23676 23679 23677 23684 23688
subst 23676 23677 23669 23678 23689
s 42
= 1 23675
+ 42 0
s 23693
+ 2517 0
s 23695
= 23696 208
add0 42
law 23698
refl 23694
law 23700
subst 23697 23693 42 23699 23701
addS 42 0
law 23703
subst 23676 23694 23691 23702 23704
refl 23674
law 23706
subst 23692 23674 23691 23705 23707
= 23671 208
refl 23670
law 23710
subst 23709 25 42 12218 23711
subst 23673 23691 23674 23708 23712
subst 23673 23674 23669 23690 23713
subst 23672 23670 23669 23714 23711
+ 4606 5
= 23716 1
+ 51 150
= 23718 246
refl 5664
law 23720
subst 23719 25 42 12218 23721
= 23485 4662
spec 5668 17 5669
spec 23723 1 23724
subst 23717 5664 23669 23722 23725
= 23661 13
refl 184
law 23728
subst 23727 183 2533 4649 23729
subst 23668 5663 23669 23726 23730
subst 23668 23669 23670 23715 23731
subst 23662 25 5 23667 23732
mp 185 23660 23733
intro 23734
mp 11042 2386 23735
intro 23736
gen 23737
mp 122 2386 23738
intro 23739
dne 23740
intro 23741
gen 23742
gen 23743
mp 191 23659 23744
intro 23745
spec 145 1 2386
+ 128 5
= 23748 18
= 4684 128
= 4683 127
imp 23750 23751
= 15963 8
= 15962 5
imp 23753 23754
all 23755
spec 40 128 2386
spec 23756 17 23757
spec 23752 5 23758
+ 4683 17
= 23760 1
+ 1 2517
+ 148 5
= 1 23763
= 23763 1
+ 4600 5
= 23766 1
+ 5 2537
spec 32 127 5657
+ 17 4683
= 23770 25
refl 5653
law 23772
subst 23771 128 2537 4930 23773
+ 4600 1
+ 17 143
= 23775 23776
spec 18373 127 18374
spec 23777 1 23778
subst 23767 5653 23768 23774 23779
subst 23767 23768 23762 23769 23780
= 23763 13
refl 174
law 23783
subst 23782 150 2517 12505 23784
subst 23765 23685 23762 23781 23785
subst 23764 174 23762 23786 23784
+ 2537 5
+ 4952 17
= 23789 1
+ 1 150
+ 5 148
= 23792 8
refl 23791
law 23794
subst 23793 150 2517 12505 23795
spec 4970 5 4972
subst 23790 23791 23762 23796 23797
= 23760 42
refl 23748
law 23800
subst 23799 128 2537 4930 23801
subst 23761 23788 23762 23798 23802
subst 23761 23762 174 23787 23803
subst 23761 174 18 2386 23804
mp 23749 23759 23805
mp 129 23747 23806
intro 23807
mp 147 2386 23808
intro 23809
gen 23810
mp 177 2386 23811
intro 23812
dne 23813
intro 23814
gen 23815
gen 23816
gen 23817
mp 182 23746 23818
intro 23819
+ 2690 1
= 23821 161
imp 23822 89
all 23823
imp 23824 89
+ 2924 1
= 23826 2690
imp 23827 89
all 23828
imp 23829 89
+ 3656 1344
+ 2690 23831
= 23832 161
spec 23828 23831 2386
+ 1570 64
+ 2924 23835
= 23836 2519
= 1 18266
refl 586
law 23839
subst 23838 586 142 2386 23840
subst 2522 142 586 23841 2528
* 18266 5
+ 1570 23843
+ 2924 23844
* 18266 1
= 23845 23846
= 1 4683
subst 23848 128 17 2386 4756
subst 1222 17 128 23849 5500
= 23845 1
+ 3656 2234
+ 9810 23852
+ 64 23853
* 586 128
* 18266 4683
= 1 23856
= 23856 1
+ 5 479
* 23859 2537
+ 17 281
* 23861 4952
= 23862 1
+ 64 3656
+ 9810 2234
+ 23864 23865
+ 2507 1570
+ 11941 3715
+ 23867 23868
= 23869 1
+ 3656 23865
+ 64 23871
+ 1570 23868
+ 2507 23873
= 23874 5767
+ 1570 18344
+ 11941 6742
= 23876 23877
spec 6757 9810 6758
spec 23878 2234 23879
refl 23872
law 23881
subst 23875 23871 23853 23880 23882
+ 23867 1
= 23884 23350
spec 5811 3656 5812
spec 23885 23865 23886
subst 23870 23872 23854 23883 23887
* 5 2537
* 479 2537
+ 23889 23890
* 17 4952
* 281 4952
+ 23892 23893
= 23894 1
+ 23864 23890
+ 23867 23893
= 23897 23884
= 23893 1
+ 1311 2690
+ 2810 2924
= 23901 1
+ 9810 2690
+ 11941 2924
= 23904 18344
spec 18910 127 18911
refl 23903
law 23907
subst 23905 2690 2234 23906 23908
+ 1 2924
= 23901 23910
refl 23900
law 23912
subst 23911 1311 9810 18912 23913
subst 23902 23903 23865 23909 23914
spec 12958 1 12959
spec 5201 127 23916
subst 23899 23900 23865 23915 23917
refl 23896
law 23919
subst 23898 23890 23865 23918 23920
+ 1 23893
= 23894 23922
= 23892 1
+ 59 3656
+ 69 1570
= 23926 6743
refl 23925
law 23928
subst 23927 59 64 20379 23929
spec 18479 1 18480
spec 72 127 23931
subst 23924 23925 23864 23930 23932
refl 23891
law 23934
subst 23923 23889 23864 23933 23935
subst 23895 23896 23866 23921 23936
* 23861 1
+ 70 2649
= 23938 23939
* 150 1
+ 368 59
= 23941 23942
all 23943
spec 80 5 2386
spec 23944 479 23945
spec 23940 2537 23946
subst 23863 23891 23866 23937 23947
subst 23863 23866 23854 23888 23948
* 23859 128
* 23861 4683
= 23951 23938
refl 23950
law 23953
subst 23952 128 2537 4930 23954
* 1 4683
= 23856 23956
spec 12287 5 12288
refl 23855
law 23959
subst 23957 586 23859 23958 23960
subst 23858 23950 23860 23955 23961
subst 23858 23860 23854 23949 23962
subst 23857 23855 23854 23963 23960
+ 9810 3656
+ 64 23965
+ 2234 23966
+ 11941 1570
+ 2507 23968
+ 3715 23969
= 23970 1
+ 2234 23965
+ 64 23972
+ 3715 23968
+ 2507 23974
= 23975 5767
= 23974 1
+ 2234 3656
+ 9810 23978
+ 3715 1570
+ 11941 23980
= 23981 18344
+ 3715 1
+ 1 3715
= 23983 23984
spec 15 2234 2386
spec 23985 3656 23986
refl 23979
law 23988
subst 23982 23978 23852 23987 23989
+ 3715 18344
+ 11941 23983
= 23991 23992
+ 2223 8
+ 2223 1
+ 5 23995
= 23994 23996
all 23997
spec 34 2234 2386
spec 23998 9810 23999
spec 23993 3656 24000
subst 23977 23979 23853 23990 24001
refl 23973
law 24003
subst 23976 23972 23853 24002 24004
+ 3715 5767
+ 2507 23983
= 24006 24007
spec 23998 64 23999
spec 24008 23965 24009
subst 23971 23973 23854 24005 24010
* 586 1
+ 3656 24012
+ 2234 24013
+ 3715 23844
= 24015 23983
= 23844 1
+ 64 9810
+ 3656 24018
+ 2507 11941
+ 1570 24020
= 24021 1
+ 3656 9810
+ 64 24023
+ 1570 11941
+ 2507 24025
= 24026 5767
spec 6744 9810 6745
refl 24024
law 24029
subst 24027 24023 23965 24028 24030
spec 23351 9810 23352
subst 24022 24024 23966 24031 24032
= 23844 6742
= 23843 1
* 23859 1
* 23861 5
= 24037 1
+ 59 1311
+ 69 2810
= 24040 1
+ 64 1311
+ 2507 2810
= 24043 5767
refl 24042
law 24045
subst 24044 1311 9810 18912 24046
= 24040 12929
refl 24039
law 24049
subst 24048 59 64 20379 24050
subst 24041 24042 24018 24047 24051
spec 23940 1 23946
subst 24038 24039 24018 24052 24053
= 23843 64
refl 24012
law 24056
subst 24055 586 23859 23958 24057
subst 24035 24036 24018 24054 24058
refl 24013
law 24060
subst 24034 24012 24018 24059 24061
subst 24017 24019 23966 24033 24062
refl 24014
law 24064
subst 24016 24013 23966 24063 24065
+ 1 23844
= 23845 24067
+ 2690 24013
refl 24069
law 24070
subst 24068 2690 2234 23906 24071
subst 23851 24014 23967 24066 24072
subst 23851 23967 23854 24011 24073
subst 23851 23854 23855 23964 24074
subst 23847 128 17 23850 24075
subst 23837 586 142 23842 24076
mp 23833 23834 24077
intro 24078
mp 23830 2386 24079
intro 24080
gen 24081
mp 131 2386 24082
intro 24083
dne 24084
mp 23825 2386 24085
intro 24086
gen 24087
mp 146 2386 24088
intro 24089
dne 24090
intro 24091
intro 24092
gen 24093
gen 24094
gen 24095
gen 24096
mp 173 23820 24097
intro 24098
+ 2185 1
= 24100 148
imp 24101 89
all 24102
imp 24103 89
+ 2188 1
= 24105 2185
imp 24106 89
all 24107
imp 24108 89
+ 2185 8
= 24110 148
spec 24107 8 2386
+ 2188 18
= 24113 2537
+ 18266 1
= 24113 24115
= 24113 1
+ 5 4656
+ 1 24118
+ 586 128
+ 18266 4683
= 1 24121
= 24121 1
+ 23859 2537
+ 23861 4952
= 24125 1
+ 1 4656
+ 5 24127
spec 32 4656 5657
+ 479 2537
+ 5 24130
+ 281 4952
+ 17 24132
= 24133 25
= 24132 1
+ 1 2185
+ 5 2188
= 24137 8
spec 12287 127 12288
refl 24136
law 24140
subst 24138 2185 4656 24139 24141
+ 629 8
+ 5 12415
= 24143 24144
all 24145
spec 34 479 2386
spec 24146 1 24147
spec 4626 127 24148
subst 24135 24136 24127 24142 24149
refl 24131
law 24151
subst 24134 24130 24127 24150 24152
+ 23861 1
+ 17 4624
= 24154 24155
spec 18373 479 18374
spec 24156 2537 24157
subst 24126 24131 24128 24153 24158
subst 24126 24128 24119 24129 24159
+ 23859 128
+ 23861 4683
= 24162 24154
refl 24161
law 24164
subst 24163 128 2537 4930 24165
+ 1 4683
= 24121 24167
refl 24120
law 24169
subst 24168 586 23859 23958 24170
subst 24123 24161 24124 24166 24171
subst 24123 24124 24119 24160 24172
subst 24122 24120 24119 24173 24170
+ 4656 13
+ 142 281
+ 24176 3019
= 24177 1
+ 1 23859
+ 127 24179
+ 5 23861
+ 142 24181
= 24182 1
+ 127 23859
+ 1 24184
+ 142 23861
+ 5 24186
= 24187 8
+ 142 25
= 24189 23776
spec 4940 5 4941
spec 24190 479 24191
refl 24185
law 24193
subst 24188 24184 24118 24192 24194
spec 4666 23859 18849
subst 24183 24185 24119 24195 24196
+ 479 13
+ 127 24198
+ 281 3019
+ 142 24200
= 24201 143
= 24200 1
+ 1 586
+ 5 18266
= 24205 8
refl 24204
law 24207
subst 24206 586 23859 23958 24208
spec 4626 5 24148
subst 24203 24204 24179 24209 24210
refl 24199
law 24212
subst 24202 24198 24179 24211 24213
+ 24176 1
+ 142 4624
= 24215 24216
= 12687 4937
all 24218
spec 23 127 2386
spec 24219 479 24220
spec 24217 13 24221
subst 24178 24199 24180 24214 24222
subst 24178 24180 24119 24197 24223
+ 4656 8
+ 24176 18
= 24226 24215
refl 24225
law 24228
subst 24227 8 13 5793 24229
+ 1 18
= 24113 24231
refl 24110
law 24233
subst 24232 2185 4656 24139 24234
subst 24117 24225 24175 24230 24235
subst 24117 24175 24119 24224 24236
subst 24117 24119 24120 24174 24237
subst 24116 128 17 23850 24238
subst 24114 586 142 23842 24239
mp 24111 24112 24240
intro 24241
mp 24109 2386 24242
intro 24243
gen 24244
mp 131 2386 24245
intro 24246
dne 24247
mp 24104 2386 24248
intro 24249
gen 24250
mp 146 2386 24251
intro 24252
dne 24253
intro 24254
intro 24255
gen 24256
gen 24257
gen 24258
gen 24259
mp 160 24099 24260
intro 24261
= 4664 17
spec 11027 8 2386
+ 479 18
= 24265 1
= 24265 13
= 1 15962
subst 24268 4683 127 2386 16091
subst 2271 127 4683 24269 5622
+ 1 4952
+ 15962 5
= 1 24272
= 24272 1
+ 16254 5
= 24275 1
+ 5 4927
spec 32 142 5657
+ 17 586
= 24279 25
spec 4614 1 4615
refl 4665
law 24282
subst 24280 143 4927 24281 24283
+ 16254 1
+ 17 4612
= 24285 24286
spec 18373 142 18374
spec 24287 1 24288
subst 24276 4665 24277 24284 24289
subst 24276 24277 24271 24278 24290
= 24272 13
spec 4614 5 4615
refl 4684
law 24294
subst 24292 4683 4952 24293 24295
subst 24274 4969 24271 24291 24296
subst 24273 4684 24271 24297 24295
+ 142 13
+ 479 3019
= 24300 1
+ 5 15962
= 24302 8
refl 24167
law 24304
subst 24303 4683 4952 24293 24305
spec 4627 1 4628
spec 4939 5 24307
subst 24301 24167 24271 24306 24308
= 24265 4612
refl 4664
law 24311
subst 24310 8 13 5793 24312
subst 24266 24299 24271 24309 24313
subst 24266 24271 4684 24298 24314
subst 24267 4683 127 24270 24315
subst 24266 128 17 23850 24316
mp 24263 24264 24317
intro 24318
mp 11029 2386 24319
intro 24320
gen 24321
mp 131 2386 24322
intro 24323
dne 24324
mp 17947 2386 24325
intro 24326
gen 24327
mp 131 2386 24328
intro 24329
dne 24330
intro 24331
intro 24332
gen 24333
gen 24334
gen 24335
mp 141 24262 24336
intro 24337
= 2572 1
spec 121 0 2386
= 2574 1
subst 24341 5 1 2386 2578
mp 24339 24340 24342
intro 24343
intro 24344
gen 24345
gen 24346
mp 126 24338 24347
intro 24348
= 3680 208
spec 115 51 2386
subst 1151 208 246 3699 23610
subst 3684 246 208 24352 3682
mp 24350 24351 24353
intro 24354
gen 24355
mp 118 24349 24356
intro 24357
spec 110 1 2386
mp 3 24359 5452
intro 24360
gen 24361
mp 113 24358 24362
intro 24363
= 3685 1
spec 105 0 2386
mp 24365 24366 3689
intro 24367
gen 24368
mp 108 24364 24369
intro 24370
* 1 0
= 24372 0
spec 100 0 2386
mul0 1
law 24375
mp 24373 24374 24376
intro 24377
gen 24378
mp 103 24371 24379
intro 24380
spec 95 1 2386
mp 56 24382 18973
intro 24383
gen 24384
mp 98 24381 24385
intro 24386
spec 90 51 2386
mp 53 24388 5688
intro 24389
gen 24390
mp 93 24387 24391
intro 24392
* 69 208
* 17 236
= 24394 24395
imp 84 24396
all 24397
* 59 0
* 5 24372
= 24399 24400
ind 84
* 69 0
= 24403 1
= 5410 70
= 1 5409
refl 24372
law 24407
subst 24406 24372 0 24376 24408
subst 24405 0 24372 24409 5415
subst 4126 5409 24400 24410 5416
mul0 59
law 24412
subst 24404 0 24400 24411 24413
mp 24401 24402 24414
* 463 6
= 24416 1
+ 82 69
* 463 5
+ 24419 463
= 24420 1
+ 83 69
+ 21448 463
= 24423 1
+ 59 5
* 17 24425
+ 69 17
* 127 24427
= 24428 368
= 1 23243
mulS 5 1
law 24431
refl 236
law 24433
subst 24430 236 24425 24432 24434
refl 24426
law 24436
subst 24429 24425 236 24435 24437
= 1 24428
* 127 1207
+ 21448 368
= 24440 24441
spec 19243 59 19244
spec 24442 5 24443
subst 24439 24426 24422 24444 24437
subst 24424 24426 24395 24438 24445
= 24420 20626
refl 24418
law 24448
subst 24447 82 83 2386 24449
subst 24421 24422 24395 24446 24450
mulS 69 1
law 24452
subst 24417 24418 24395 24451 24453
intro 24454
gen 24455
mp 24398 24415 24456
gen 24457
gen 24458
mp 87 24393 24459
intro 24460
* 2134 5
= 24462 1
* 1 18
* 5 2134
= 24465 1
+ 3653 64
+ 3656 2507
= 24468 1
+ 70 64
+ 163 2507
= 24471 7347
spec 66 1 2386
spec 65 5 24473
refl 24470
law 24475
subst 24472 64 59 24474 24476
= 24468 3755
spec 65 17 24473
refl 24467
law 24480
subst 24478 3653 70 24479 24481
subst 24469 24470 77 24477 24482
* 5 128
+ 3656 59
= 24484 24485
spec 73 17 5695
spec 24486 5 24487
subst 24466 24467 77 24483 24488
* 2134 1
* 1 2134
= 24490 24491
spec 66 18 2386
spec 24492 1 24493
subst 24463 24464 77 24489 24494
gen 24495
gen 24496
gen 24497
mp 81 24461 24498
intro 24499
* 17 8931
+ 69 235
= 24501 24502
imp 72 24503
all 24504
* 5 3685
+ 59 5409
= 24506 24507
ind 72
* 17 2572
= 24510 1
= 69 1
+ 59 0
+ 69 0
= 24514 1207
refl 24513
law 24516
subst 24515 0 5409 5416 24517
= 1 24514
add0 59
law 24520
subst 24519 24513 59 24521 24517
subst 24512 24513 24507 24518 24522
= 24510 70
refl 24506
law 24525
subst 24524 3685 1 3689 24526
subst 24511 59 24507 24523 24527
mp 24508 24509 24528
* 127 8932
= 24530 1
* 17 9
* 127 8919
= 24533 1
+ 68 17
* 127 18
+ 24536 127
= 24537 1
+ 71 17
+ 463 163
+ 24540 127
= 24541 1
+ 70 17
+ 69 24543
+ 163 127
+ 463 24545
= 24546 1407
mulS 17 1
law 24548
subst 23164 235 24543 24549 23166
refl 24544
law 24551
subst 24547 24543 235 24550 24552
+ 24540 1
+ 463 7347
= 24554 24555
+ 10775 1
+ 1438 8
= 24557 24558
all 24559
spec 23 69 2386
spec 24560 70 24561
spec 24556 17 24562
subst 24542 24544 24502 24553 24563
= 24537 2537
refl 24535
law 24566
subst 24565 68 71 2386 24567
subst 24538 24539 24502 24564 24568
mulS 17 8
law 24570
subst 24534 24535 24502 24569 24571
= 24530 368
refl 24501
law 24574
subst 24573 8931 9 23442 24575
subst 24531 24532 24502 24572 24576
intro 24577
gen 24578
mp 24505 24529 24579
gen 24580
gen 24581
mp 75 24500 24582
intro 24583
= 236 3746
imp 65 24585
all 24586
= 24372 48
ind 65
= 5409 1
subst 24590 0 48 3618 24376
mp 24588 24589 24591
= 23243 1
= 24427 1
spec 62 1 2386
spec 61 5 24595
subst 3749 3746 3748 24596 3766
= 24427 42
refl 24425
law 24599
subst 24598 59 64 2386 24600
subst 24594 3748 3746 24597 24601
subst 24593 24425 3746 24602 24432
intro 24603
gen 24604
mp 24587 24592 24605
gen 24606
mp 67 24584 24607
intro 24608
* 6 208
+ 236 208
= 24610 24611
imp 61 24612
all 24613
+ 24372 0
= 22375 24615
ind 61
= 22379 1
+ 5409 0
= 1 24619
add0 24372
law 24621
refl 24615
law 24623
subst 24620 24615 24372 24622 24624
subst 4126 24372 24615 24625 24409
subst 24618 0 24615 24626 22383
mp 24616 24617 24627
* 183 6
= 24629 1
+ 11054 183
= 24631 1
+ 60 6
+ 69 5
+ 24634 183
= 24635 1
+ 60 5
s 24637
+ 24634 17
s 24639
= 24640 1
+ 24425 1
s 24642
+ 24427 5
s 24644
= 24645 1
+ 24425 208
+ 24427 6
= 24648 5823
refl 24647
law 24650
subst 24649 24425 236 24435 24651
= 1 24648
addS 24425 1
law 24654
subst 24653 24647 24643 24655 24651
subst 24646 24647 24611 24652 24656
= 24640 208
+ 24634 1
+ 1207 5
= 24659 24660
+ 556 1
+ 1407 5
= 24662 24663
all 24664
spec 29 59 2386
spec 24665 1 24666
spec 24661 5 24667
refl 24638
law 24669
subst 24658 24637 24642 24668 24670
subst 24641 24643 24611 24657 24671
addS 60 5
law 24673
subst 24636 24638 24611 24672 24674
= 24631 23637
subst 24676 58 60 2386 22496
subst 24632 24633 24611 24675 24677
mulS 6 1
law 24679
subst 24630 22494 24611 24678 24680
intro 24681
gen 24682
mp 24614 24628 24683
gen 24684
mp 63 24609 24685
intro 24686
* 51 208
= 24688 208
imp 56 24689
all 24690
= 23016 0
ind 56
mp 24692 24693 23096
* 51 6
= 24695 1
+ 55 51
+ 247 51
= 24698 1
+ 55 0
s 24700
+ 247 0
s 24702
= 24703 1
s 55
= 248 208
refl 24705
law 24707
subst 24706 55 1 2386 24708
= 24703 208
add0 55
law 24711
refl 24701
law 24713
subst 24710 24700 55 24712 24714
subst 24704 24705 208 24709 24715
addS 55 0
law 24717
subst 24699 24701 208 24716 24718
mulS 51 1
law 24720
subst 24696 24697 208 24719 24721
intro 24722
gen 24723
mp 24691 24694 24724
mp 57 24687 24725
intro 24726
= 5685 1
+ 24372 1
+ 5409 5
= 24730 1
= 24730 13
refl 24729
law 24733
subst 24732 24372 0 24376 24734
subst 24731 2 1 5452 24735
mulS 1 0
law 24737
subst 24728 24729 1 24736 24738
gen 24739
mp 54 24727 24740
intro 24741
* 0 208
= 24743 0
imp 49 24744
all 24745
* 0 0
= 24747 0
ind 49
mul0 0
law 24750
mp 24748 24749 24751
* 0 6
= 24753 1
+ 48 0
+ 3593 0
= 24756 1
add0 48
law 24758
subst 24757 48 0 2386 24759
mulS 0 1
law 24761
subst 24754 24755 0 24760 24762
intro 24763
gen 24764
mp 24746 24752 24765
mp 50 24742 24766
intro 24767
= 128 25
imp 24769 13645
= 143 8
imp 24771 10794
all 24772
spec 40 17 2386
spec 24773 5 24774
spec 24770 1 24775
= 150 1
spec 14 5 3681
subst 2518 13 8 24778 2386
subst 24777 42 8 24779 12218
mp 36 24776 24780
intro 24781
gen 24782
gen 24783
gen 24784
mp 47 24768 24785
intro 24786
+ 17 208
= 24788 8931
imp 24789 37
imp 38 24790
all 24791
= 2572 3685
imp 24793 119
ind 38
subst 24341 3685 1 3689 2386
subst 1454 2572 1 24796 4211
intro 24797
mp 24794 24795 24798
= 23670 9
inj 25 8
law 24801
+ 127 6
= 24803 1
subst 24804 8931 9 23442 2386
= 1 24803
addS 17 1
law 24807
refl 24788
law 24809
subst 24806 24788 23670 24808 24810
subst 23673 24788 9 24805 24811
mp 24800 24802 24812
mp 36 2386 24813
intro 24814
intro 24815
gen 24816
mp 24792 24799 24817
gen 24818
gen 24819
mp 41 24787 24820
intro 24821
+ 127 18
= 24823 1
+ 2134 5
= 24825 1
+ 12735 1
= 24827 19103
spec 18373 17 18374
spec 24828 1 24829
= 24825 13
spec 2538 5 2539
refl 19
law 24833
subst 24831 18 3019 24832 24834
subst 24826 8002 31 24830 24835
= 1 24825
+ 2134 1
= 24838 19102
spec 4686 5 4687
spec 24839 1 24840
subst 24837 19 20 24841 24834
subst 24824 19 31 24836 24842
gen 24843
gen 24844
gen 24845
mp 35 24822 24846
intro 24847
+ 17 13
+ 150 17
= 1 24850
spec 4686 1 4687
spec 18372 5 24852
refl 26
law 24854
subst 24851 26 24849 24853 24855
= 24823 128
refl 20
law 24858
subst 24857 8 13 5793 24859
subst 24824 24849 26 24856 24860
subst 24826 20 26 24861 24841
gen 24862
gen 24863
gen 24864
mp 30 24848 24865
intro 24866
+ 18 208
+ 17 8931
= 24868 24869
imp 21 24870
all 24871
+ 8 0
+ 5 3685
= 24873 24874
ind 21
+ 18 0
= 24877 1
= 1 2572
refl 3685
law 24880
subst 24879 3685 1 3689 24881
subst 8693 1 3685 24882 5455
add0 8
law 24884
subst 24878 8 24874 24883 24885
mp 24875 24876 24886
+ 2134 6
= 24888 1
s 19
s 24825
= 24891 1
s 20
s 24823
= 24894 1
+ 17 9
+ 127 8919
= 24897 128
refl 24896
law 24899
subst 24898 9 8931 23443 24900
= 1 24897
addS 17 8
law 24903
subst 24902 24896 24893 24904 24900
subst 24895 24896 24869 24901 24905
= 24891 208
refl 24890
law 24908
subst 24907 19 20 2386 24909
subst 24892 24893 24869 24906 24910
addS 18 1
law 24912
subst 24889 24890 24869 24911 24913
intro 24914
gen 24915
mp 24872 24887 24916
gen 24917
gen 24918
mp 24 24867 24919
intro 24920
= 8931 7979
imp 14 24922
all 24923
= 3685 2
ind 14
= 1 12677
refl 2
law 24928
subst 24927 2 1 5452 24929
subst 24339 1 2 24930 3689
mp 24925 24926 24931
spec 11 1 2386
spec 10 5 24933
subst 7981 7979 7923 24934 7987
subst 8941 8 13 2386 8943
subst 8930 7923 7979 24935 24936
subst 8934 9 7979 24937 23442
intro 24938
gen 24939
mp 24924 24932 24940
gen 24941
mp 16 24921 24942
intro 24943
+ 6 208
s 8931
= 24945 24946
imp 10 24947
all 24948
+ 208 0
= 24950 3686
ind 10
+ 6 0
= 24953 1
subst 23588 1 3685 24882 23610
add0 208
law 24956
subst 24954 208 3686 24955 24957
mp 24951 24952 24958
+ 183 6
= 24960 1
s 7
s 20811
= 24963 1
s 9
s 8919
= 24966 208
refl 24965
law 24968
subst 24967 9 8931 23443 24969
= 24963 208
refl 24962
law 24972
subst 24971 7 9 2386 24973
subst 24964 24965 24946 24970 24974
addS 6 1
law 24976
subst 24961 24962 24946 24975 24977
intro 24978
gen 24979
mp 24949 24959 24980
gen 24981
mp 12 24944 24982
intro 24983
+ 0 208
= 24985 208
imp 3 24986
all 24987
= 23113 0
ind 3
mp 24989 24990 23115
+ 0 6
= 24992 1
s 2
s 12677
= 24995 208
refl 24994
law 24997
subst 24996 2 1 2386 24998
addS 0 1
law 25000
subst 24993 24994 208 24999 25001
intro 25002
gen 25003
mp 24988 24991 25004
mp 4 24984 25005"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0)))) → False)) → False) → ((((∀ n4 : Nat, (((n0 * n4) = n1) → False)) → False) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((Nat.succ n3) = n0) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (n0 * n1)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = (n0 * n1)) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = (n0 * n1)) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ (n3 * n2)) + n6) = (Nat.succ ((Nat.succ (n0 * n1)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (n0 * n1)) * n5))) + (n3 * n2))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0))))) → (((∃ n4 : Nat, ((n0 * n4) = n1)) → False) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n1)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n1)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → (((Nat.succ n3) = n0) → (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (n0 * n1))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = (n0 * n1))) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = (n0 * n1))) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ (n3 * n2)) + n6) = (Nat.succ ((Nat.succ (n0 * n1)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (n0 * n1)) * n5))) + (n3 * n2))))))))))))))))) :=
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
