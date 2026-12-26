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
s 0
v n0
+ 1 2
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
z
= 10 11
imp 9 12
+ 4 2
= 14 0
imp 15 6
all 16
imp 17 6
v n6
+ 19 4
v n7
= 20 21
s 11
s 23
+ 24 2
* 23 10
s 26
= 25 27
imp 28 6
all 29
imp 30 6
v n2
* 2 27
+ 33 23
= 32 34
imp 35 6
all 36
imp 37 6
imp 38 6
imp 31 39
imp 40 6
s 32
+ 42 2
v n12
= 43 44
imp 45 6
all 46
imp 47 6
s 10
+ 49 2
* 42 4
s 51
= 50 52
imp 53 6
all 54
imp 55 6
* 2 52
+ 57 10
= 0 58
imp 59 6
all 60
imp 61 6
imp 62 6
imp 56 63
imp 64 6
* 42 10
s 66
+ 67 2
s 42
* 69 4
s 70
= 68 71
imp 72 6
all 73
imp 74 6
* 2 71
+ 76 66
= 0 77
imp 78 6
all 79
imp 80 6
imp 81 6
imp 75 82
imp 83 6
imp 65 84
imp 48 85
all 86
all 87
v n5
s 89
+ 90 2
v n10
s 92
* 93 10
s 94
= 91 95
imp 96 6
all 97
imp 98 6
* 2 95
+ 100 89
= 32 101
imp 102 6
all 103
imp 104 6
imp 105 6
imp 99 106
imp 107 6
imp 108 6
imp 88 109
imp 110 6
imp 111 6
imp 41 112
imp 113 6
imp 114 6
all 115
imp 116 6
imp 117 6
all 118
imp 119 6
v n11
= 43 121
imp 122 6
all 123
imp 124 6
imp 125 85
all 126
all 127
v n9
s 129
* 130 10
s 131
= 3 132
imp 133 6
all 134
imp 135 6
* 2 132
+ 137 0
= 32 138
imp 139 6
all 140
imp 141 6
imp 142 6
imp 136 143
imp 144 6
imp 145 6
imp 128 146
imp 147 6
imp 148 6
imp 41 149
imp 150 6
imp 151 6
all 152
imp 153 6
imp 154 6
all 155
imp 156 6
v n8
= 43 158
imp 159 6
all 160
imp 161 6
imp 162 85
all 163
all 164
s 4
+ 166 2
s 19
* 168 10
s 169
= 167 170
imp 171 6
all 172
imp 173 6
* 2 170
+ 175 4
= 32 176
imp 177 6
all 178
imp 179 6
imp 180 6
imp 174 181
imp 182 6
imp 183 6
imp 165 184
imp 185 6
imp 186 6
imp 41 187
imp 188 6
imp 189 6
all 190
imp 191 6
imp 192 6
all 193
imp 194 6
* 10 2
* 196 89
= 197 32
imp 198 6
imp 195 199
imp 200 6
imp 201 6
imp 157 202
imp 203 6
imp 204 6
imp 120 205
imp 206 6
imp 207 6
imp 22 208
imp 209 6
imp 210 6
all 211
imp 212 6
imp 213 6
all 214
imp 215 6
imp 216 6
all 217
imp 218 6
imp 219 6
all 220
imp 221 6
imp 18 222
imp 223 6
imp 13 224
imp 225 6
= 2 11
imp 9 227
* 196 0
= 229 32
imp 230 6
imp 195 231
imp 232 6
imp 233 6
imp 157 234
imp 235 6
imp 236 6
imp 120 237
imp 238 6
imp 239 6
imp 22 240
imp 241 6
imp 242 6
all 243
imp 244 6
imp 245 6
all 246
imp 247 6
imp 248 6
all 249
imp 250 6
imp 251 6
all 252
imp 253 6
imp 18 254
imp 255 6
imp 228 256
imp 257 6
= 10 2
imp 258 259
imp 226 260
all 261
all 262
all 263
all 264"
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
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
= 7 17
imp 231 89
all 232
imp 233 89
imp 200 234
all 235
all 236
imp 186 89
imp 238 204
all 239
all 240
s 51
+ 242 1
* 51 5
s 244
= 243 245
imp 246 89
all 247
imp 248 89
* 1 245
+ 250 51
= 17 251
imp 252 89
all 253
imp 254 89
imp 255 89
imp 249 256
imp 257 89
= 169 0
imp 259 89
all 260
imp 261 89
* 168 112
s 263
= 7 264
imp 265 89
all 266
imp 267 89
* 1 264
+ 269 5
= 127 270
imp 271 89
all 272
imp 273 89
imp 274 89
imp 268 275
imp 276 89
* 168 5
s 278
+ 279 1
s 168
* 281 112
s 282
= 280 283
imp 284 89
all 285
imp 286 89
* 1 283
+ 288 278
= 127 289
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 277 296
imp 262 297
all 298
all 299
imp 258 89
imp 300 301
imp 302 89
imp 303 89
imp 258 304
imp 305 89
imp 306 89
all 307
imp 308 89
imp 309 89
all 310
imp 311 89
+ 51 1
= 313 6
imp 314 89
all 315
imp 316 89
all 317
= 313 17
imp 319 89
all 320
imp 321 89
= 313 5
imp 323 89
all 324
imp 325 89
= 313 69
imp 327 89
all 328
imp 329 89
imp 326 330
imp 322 331
all 332
all 333
* 112 1
= 335 17
imp 336 89
all 337
imp 338 89
= 335 69
imp 340 89
all 341
imp 342 89
imp 339 343
all 344
all 345
all 346
imp 173 108
all 348
all 349
= 25 69
imp 351 89
all 352
imp 353 89
imp 326 354
all 355
all 356
= 8 112
imp 358 89
all 359
imp 360 89
= 59 17
imp 362 89
all 363
imp 364 89
imp 361 365
imp 326 366
all 367
imp 121 89
imp 368 369
imp 370 89
imp 371 89
imp 326 372
imp 373 89
imp 374 89
all 375
imp 376 89
all 377
all 378
s 112
= 7 380
imp 381 89
all 382
imp 383 89
* 380 1
+ 385 5
= 386 17
imp 387 89
all 388
imp 389 89
imp 390 89
imp 384 391
imp 392 89
imp 393 89
all 394
imp 395 89
all 396
all 397
* 264 1
+ 399 5
= 400 127
imp 401 89
all 402
imp 403 89
imp 404 89
imp 268 405
imp 406 89
imp 407 277
all 408
all 409
all 410
all 411
imp 277 89
all 413
imp 414 89
all 415
all 416
all 417
imp 326 197
all 419
* 5 5
* 5 421
s 422
= 58 423
imp 424 89
all 425
imp 426 89
imp 326 427
all 428
* 112 17
* 430 59
* 148 70
= 431 432
all 433
all 434
all 435
all 436
= 313 127
imp 438 89
all 439
imp 440 89
= 8 127
imp 442 89
all 443
imp 444 89
v n5
= 59 446
imp 447 89
all 448
imp 449 89
imp 445 450
imp 326 451
all 452
= 25 112
imp 454 89
all 455
imp 456 89
* 168 446
s 458
* 459 5
* 380 446
s 461
* 462 1
s 463
= 460 464
imp 465 89
all 466
imp 467 89
imp 468 89
all 469
imp 470 89
imp 234 471
imp 457 472
imp 453 473
imp 441 474
all 475
all 476
all 477
all 478
s 70
* 5 480
+ 481 1
* 17 482
s 483
s 69
* 485 480
= 484 486
all 487
all 488
all 489
= 59 112
imp 491 89
all 492
imp 493 89
imp 204 494
imp 326 495
all 496
= 7 112
imp 498 89
all 499
imp 500 89
* 6 127
s 502
* 503 1
* 380 127
s 505
* 506 17
s 507
= 504 508
imp 509 89
all 510
imp 511 89
imp 501 512
all 513
imp 514 89
all 515
imp 516 89
imp 497 517
imp 322 518
all 519
all 520
s 385
+ 430 5
* 522 523
+ 17 524
* 1 523
+ 526 17
* 527 380
+ 528 5
= 525 529
all 530
all 531
all 532
all 533
= 169 506
imp 535 89
all 536
imp 537 89
* 1 506
+ 539 17
= 446 540
imp 541 89
all 542
imp 543 89
imp 544 89
imp 538 545
imp 546 89
* 506 1
= 548 5
imp 549 89
all 550
imp 551 89
+ 446 5
= 553 540
imp 554 89
all 555
imp 556 89
imp 557 89
imp 538 558
imp 559 89
imp 552 560
imp 547 561
all 562
all 563
all 564
all 565
all 566
= 313 112
imp 568 89
all 569
imp 570 89
= 59 127
imp 572 89
all 573
imp 574 89
imp 361 575
imp 326 576
all 577
= 5 540
imp 579 89
all 580
imp 581 89
imp 582 89
imp 538 583
imp 584 89
= 169 446
imp 586 89
all 587
imp 588 89
v n6
* 168 590
s 591
= 7 592
imp 593 89
all 594
imp 595 89
v n7
* 1 592
+ 598 5
= 597 599
imp 600 89
all 601
imp 602 89
imp 603 89
imp 596 604
imp 605 89
= 112 599
imp 607 89
all 608
imp 609 89
imp 610 89
imp 596 611
imp 612 89
imp 606 613
imp 589 614
all 615
all 616
imp 617 89
imp 585 618
imp 619 89
imp 620 89
all 621
imp 622 89
imp 361 623
imp 578 624
imp 571 625
all 626
all 627
all 628
all 629
imp 277 445
all 631
all 632
all 633
all 634
s 127
+ 636 1
s 446
= 637 638
imp 639 89
all 640
imp 641 89
* 636 5
+ 643 112
= 644 446
* 636 1
+ 646 17
= 647 446
imp 648 204
imp 645 649
imp 642 650
all 651
all 652
all 653
all 654
all 655
all 656
= 169 380
imp 658 89
all 659
imp 660 89
+ 385 17
= 662 127
imp 663 89
all 664
imp 665 89
imp 666 89
imp 661 667
imp 668 89
= 386 127
imp 670 89
all 671
imp 672 89
imp 673 89
imp 384 674
imp 675 89
imp 676 104
imp 669 677
all 678
all 679
all 680
all 681
imp 277 407
all 683
all 684
all 685
all 686
= 7 506
imp 688 89
all 689
imp 690 89
+ 539 5
= 446 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 691 697
imp 698 89
imp 699 104
imp 547 700
all 701
all 702
all 703
all 704
all 705
= 128 5
imp 707 89
all 708
imp 709 89
* 168 127
s 711
= 7 712
imp 713 89
all 714
imp 715 89
* 1 712
+ 717 5
= 112 718
imp 719 89
all 720
imp 721 89
imp 722 89
imp 716 723
imp 724 89
imp 606 725
imp 589 726
all 727
all 728
imp 729 89
all 730
imp 731 89
imp 710 732
imp 368 733
imp 326 734
all 735
all 736
all 737
all 738
+ 380 1
s 643
= 740 741
imp 742 89
all 743
imp 744 89
* 1 741
+ 746 112
= 17 747
imp 748 89
all 749
imp 750 89
imp 751 89
imp 745 752
imp 753 89
= 169 590
imp 755 89
all 756
imp 757 89
* 168 597
s 759
= 7 760
imp 761 89
all 762
imp 763 89
v n8
* 1 760
+ 766 5
= 765 767
imp 768 89
all 769
imp 770 89
imp 771 89
imp 764 772
imp 773 89
imp 774 277
imp 758 775
all 776
all 777
imp 778 89
imp 754 779
imp 780 89
imp 781 89
all 782
imp 783 89
imp 784 89
all 785
imp 786 89
all 787
all 788
all 789
all 790
* 168 765
s 792
= 7 793
imp 794 89
all 795
imp 796 89
v n9
* 1 793
+ 799 5
= 798 800
imp 801 89
all 802
imp 803 89
imp 804 89
imp 797 805
imp 806 89
imp 807 606
imp 589 808
all 809
all 810
= 169 112
imp 812 89
all 813
imp 814 89
= 446 718
imp 816 89
all 817
imp 818 89
imp 819 89
imp 716 820
imp 821 89
imp 822 606
imp 815 823
imp 811 824
all 825
all 826
all 827
all 828
all 829
all 830
all 831
imp 758 297
all 833
all 834
imp 754 89
imp 835 836
imp 837 89
imp 838 89
imp 258 839
imp 840 89
imp 841 89
all 842
imp 843 89
imp 844 89
all 845
imp 846 89
s 590
= 169 848
imp 849 89
all 850
imp 851 89
imp 852 297
all 853
all 854
* 636 112
s 856
+ 857 1
s 636
* 859 5
s 860
= 858 861
imp 862 89
all 863
imp 864 89
* 1 861
+ 866 856
= 17 867
imp 868 89
all 869
imp 870 89
imp 871 89
imp 865 872
imp 873 89
imp 874 89
imp 855 875
imp 876 89
imp 877 89
imp 258 878
imp 879 89
imp 880 89
all 881
imp 882 89
imp 883 89
all 884
imp 885 89
imp 847 886
all 887
all 888
imp 847 89
all 890
imp 891 89
all 892
= 740 245
imp 894 89
all 895
imp 896 89
+ 250 112
= 17 898
imp 899 89
all 900
imp 901 89
imp 902 89
imp 897 903
imp 904 89
imp 905 89
imp 300 906
imp 907 89
imp 908 89
imp 258 909
imp 910 89
imp 911 89
all 912
imp 913 89
imp 914 89
all 915
imp 916 89
= 1 51
imp 917 918
all 919
= 740 861
imp 921 89
all 922
imp 923 89
+ 866 112
= 17 925
imp 926 89
all 927
imp 928 89
imp 929 89
imp 924 930
imp 931 89
imp 932 89
imp 855 933
imp 934 89
imp 935 89
imp 258 936
imp 937 89
imp 938 89
all 939
imp 940 89
imp 941 89
all 942
imp 943 89
= 169 597
imp 945 89
all 946
imp 947 89
imp 948 297
all 949
all 950
* 638 5
s 952
= 740 953
imp 954 89
all 955
imp 956 89
* 1 953
+ 958 112
= 17 959
imp 960 89
all 961
imp 962 89
imp 963 89
imp 957 964
imp 965 89
imp 966 89
imp 951 967
imp 968 89
imp 969 89
imp 258 970
imp 971 89
imp 972 89
all 973
imp 974 89
imp 975 89
all 976
imp 977 89
* 168 1
= 5 979
imp 980 89
imp 978 981
imp 982 89
imp 983 89
all 984
imp 985 89
imp 944 986
all 987
all 988
imp 847 326
all 990
all 991
= 637 953
imp 993 89
all 994
imp 995 89
+ 958 127
= 17 997
imp 998 89
all 999
imp 1000 89
imp 1001 89
imp 996 1002
imp 1003 89
imp 1004 89
imp 951 1005
imp 1006 89
imp 1007 89
imp 258 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 978 104
imp 1016 1017
all 1018
all 1019
all 1020
s 597
+ 1022 1
= 1023 590
imp 1024 89
all 1025
imp 1026 89
= 127 0
imp 1027 1028
+ 590 1
= 1030 597
imp 1031 89
all 1032
imp 1033 89
+ 798 112
v n10
= 1035 1036
v n15
= 169 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 297
all 1043
all 1044
+ 638 1
v n13
s 1047
* 1048 5
s 1049
= 1046 1050
imp 1051 89
all 1052
imp 1053 89
* 1 1050
+ 1055 446
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1054 1061
imp 1062 89
imp 1063 89
imp 1045 1064
imp 1065 89
imp 1066 89
imp 258 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
v n14
= 169 1076
imp 1077 89
all 1078
imp 1079 89
imp 1080 297
all 1081
all 1082
v n12
s 1084
* 1085 5
s 1086
= 637 1087
imp 1088 89
all 1089
imp 1090 89
* 1 1087
+ 1092 127
= 17 1093
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
imp 1091 1098
imp 1099 89
imp 1100 89
imp 1083 1101
imp 1102 89
imp 1103 89
imp 258 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
= 169 765
imp 1113 89
all 1114
imp 1115 89
imp 1116 297
all 1117
all 1118
* 848 5
s 1120
= 740 1121
imp 1122 89
all 1123
imp 1124 89
* 1 1121
+ 1126 112
= 17 1127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 1125 1132
imp 1133 89
imp 1134 89
imp 1119 1135
imp 1136 89
imp 1137 89
imp 258 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
* 59 765
= 1147 17
imp 1148 89
imp 1146 1149
imp 1150 89
imp 1151 89
imp 1112 1152
imp 1153 89
imp 1154 89
imp 1075 1155
imp 1156 89
imp 1157 89
imp 1037 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 1034 1172
imp 1173 89
imp 1029 1174
imp 1175 89
+ 446 112
= 1177 590
v n11
= 169 1179
imp 1180 89
all 1181
imp 1182 89
imp 1183 297
all 1184
all 1185
s 798
* 1187 5
s 1188
= 1046 1189
imp 1190 89
all 1191
imp 1192 89
* 1 1189
+ 1194 446
= 17 1195
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
imp 1193 1200
imp 1201 89
imp 1202 89
imp 1186 1203
imp 1204 89
imp 1205 89
imp 258 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
= 169 1036
imp 1215 89
all 1216
imp 1217 89
imp 1218 297
all 1219
all 1220
s 765
* 1222 5
s 1223
= 637 1224
imp 1225 89
all 1226
imp 1227 89
* 1 1224
+ 1229 127
= 17 1230
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
imp 1228 1235
imp 1236 89
imp 1237 89
imp 1221 1238
imp 1239 89
imp 1240 89
imp 258 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
* 59 127
= 1250 17
imp 1146 1251
imp 1249 1252
imp 1214 1253
imp 1178 1254
imp 1176 1255
all 1256
all 1257
all 1258
all 1259
all 1260
all 1261
all 1262
= 740 17
imp 1264 89
all 1265
imp 1266 89
imp 1267 191
imp 1251 89
imp 1146 1269
imp 1270 89
imp 1271 89
imp 1249 1272
imp 1273 89
imp 1274 89
imp 1214 1275
imp 1276 89
imp 1277 89
imp 1178 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
imp 457 1292
imp 1293 89
imp 1268 1294
imp 1295 89
imp 1296 191
imp 1267 1297
all 1298
all 1299
all 1300
= 637 112
imp 1302 89
all 1303
imp 1304 89
= 5 0
imp 1305 1306
= 113 127
imp 1308 89
all 1309
imp 1310 89
+ 590 112
= 1312 597
= 169 1084
imp 1314 89
all 1315
imp 1316 89
imp 1317 297
all 1318
all 1319
s 1036
* 1321 5
s 1322
= 1046 1323
imp 1324 89
all 1325
imp 1326 89
* 1 1323
+ 1328 446
= 17 1329
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
imp 1327 1334
imp 1335 89
imp 1336 89
imp 1320 1337
imp 1338 89
imp 1339 89
imp 258 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
= 637 1189
imp 1349 89
all 1350
imp 1351 89
+ 1194 127
= 17 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 1352 1358
imp 1359 89
imp 1360 89
imp 1186 1361
imp 1362 89
imp 1363 89
imp 258 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
* 59 446
= 1373 17
imp 1374 89
imp 1146 1375
imp 1376 89
imp 1377 89
imp 1372 1378
imp 1379 89
imp 1380 89
imp 1348 1381
imp 1382 89
imp 1383 89
imp 1313 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
imp 1311 1398
imp 1399 89
imp 1307 1400
imp 1401 89
imp 1305 191
imp 1372 1272
imp 1404 89
imp 1405 89
imp 1348 1406
imp 1407 89
imp 1408 89
imp 1313 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1311 1423
imp 1424 89
imp 1403 1425
imp 1426 89
imp 1427 104
imp 1402 1428
all 1429
all 1430
all 1431
all 1432
hyp
intro 1434
imp 1305 89
= 1046 5
imp 1437 89
all 1438
imp 1439 89
imp 1440 89
= 8 446
imp 1442 89
all 1443
imp 1444 89
imp 1441 1445
spec 240 112 1434
spec 1446 17 1447
mp 1436 1448 1434
= 740 1224
imp 1450 89
all 1451
imp 1452 89
+ 1229 112
= 17 1454
imp 1455 89
all 1456
imp 1457 89
imp 1458 89
imp 1453 1459
imp 1460 89
imp 1461 89
imp 1221 1462
imp 1463 89
imp 1464 89
imp 258 1465
imp 1466 89
imp 1467 89
all 1468
imp 1469 89
imp 1470 89
all 1471
imp 1472 89
imp 1473 89
all 1474
spec 892 127 1434
= 112 17
= 127 112
imp 1146 89
all 1479
spec 892 17 1434
= 446 127
= 69 193
imp 1483 89
all 1484
= 59 0
imp 1486 89
spec 198 59 1434
= 0 59
= 0 1
imp 1490 89
imp 326 1491
spec 189 0 1434
spec 1492 59 1493
= 313 148
imp 1495 89
all 1496
imp 1497 89
imp 326 1498
imp 571 1499
spec 333 5 1434
spec 1500 1 1501
= 740 1323
imp 1503 89
all 1504
imp 1505 89
+ 1328 112
= 17 1507
imp 1508 89
all 1509
imp 1510 89
imp 1511 89
imp 1506 1512
imp 1513 89
imp 1514 89
imp 1320 1515
imp 1516 89
imp 1517 89
imp 258 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
all 1524
imp 1525 89
imp 1526 326
spec 991 590 1434
spec 1527 5 1528
mp 1372 1529 1434
mp 322 1502 1530
= 169 798
imp 1532 89
all 1533
imp 1534 89
imp 1535 297
all 1536
all 1537
* 1022 5
s 1539
= 740 1540
imp 1541 89
all 1542
imp 1543 89
* 1 1540
+ 1545 112
= 17 1546
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
imp 1544 1551
imp 1552 89
imp 1553 89
imp 1538 1554
imp 1555 89
imp 1556 89
imp 258 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
imp 1565 326
spec 991 112 1434
spec 1566 1 1567
mp 1146 1568 1434
mp 326 1531 1569
mp 330 1494 1570
= 1 69
refl 59
law 1573
subst 1572 59 0 1434 1574
mp 1489 1571 1575
intro 1576
mp 1487 1488 1577
= 590 446
* 590 193
* 446 193
= 1580 1581
* 597 193
= 1583 1580
= 597 590
imp 1584 1585
* 765 193
= 1587 221
= 765 5
imp 1588 1589
all 1590
spec 229 590 1434
spec 1591 446 1592
spec 1586 1 1593
* 597 1
* 590 1
= 1595 1596
* 597 430
= 1598 1
* 69 590
* 446 69
* 430 597
= 1602 1
= 127 1
* 69 446
* 430 590
= 1606 1
* 17 446
* 5 1608
* 590 430
= 1 1610
= 1610 1
* 5 17
* 446 1613
* 17 112
* 590 1615
= 1616 1
* 446 17
* 5 1618
* 590 112
* 17 1620
= 1621 70
* 1 590
= 1596 1623
spec 66 446 1434
spec 1624 17 1625
refl 1619
law 1627
subst 1622 1618 1608 1626 1628
* 5 446
* 1630 17
* 17 590
* 1632 1
* 17 1596
= 1633 1634
* 148 1
* 112 59
= 1636 1637
all 1638
spec 86 5 1434
spec 1639 446 1640
spec 1635 17 1641
* 446 5
* 1643 17
* 590 17
* 1645 112
* 1 112
= 1646 1647
spec 1624 5 1625
refl 1644
law 1650
subst 1648 1643 1630 1649 1651
= 1 1646
* 1645 1
* 590 70
= 1654 1655
* 597 5
* 1657 1
* 597 59
= 1658 1659
all 1660
spec 86 446 1434
spec 1661 5 1662
spec 1656 17 1663
subst 1653 1644 1614 1664 1651
subst 1617 1644 1631 1652 1665
subst 1617 1631 1619 1642 1666
subst 1617 1619 1609 1629 1667
= 1610 1596
= 335 1647
spec 66 17 1434
spec 1670 5 1671
refl 1601
law 1673
subst 1669 69 1613 1672 1674
subst 1612 1614 1609 1668 1675
subst 1611 1601 1609 1676 1674
* 1613 446
* 1615 1
* 17 335
= 1679 1680
spec 1639 17 1640
spec 1681 446 1682
= 1606 1623
refl 1605
law 1685
subst 1684 69 1613 1672 1686
subst 1607 1678 1609 1683 1687
subst 1607 1609 1601 1677 1688
= 1 1606
= 637 1540
imp 1691 89
all 1692
imp 1693 89
+ 1545 127
= 17 1695
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
imp 1694 1700
imp 1701 89
imp 1702 89
imp 1538 1703
imp 1704 89
imp 1705 89
imp 258 1706
imp 1707 89
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
= 169 1047
imp 1715 89
all 1716
imp 1717 89
imp 1718 297
all 1719
all 1720
+ 848 1
s 1179
* 1723 5
s 1724
= 1722 1725
imp 1726 89
all 1727
imp 1728 89
* 1 1725
+ 1730 590
= 17 1731
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
imp 1729 1736
imp 1737 89
imp 1738 89
imp 1721 1739
imp 1740 89
imp 1741 89
imp 258 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
imp 1747 89
all 1748
imp 1749 89
+ 597 127
= 1751 765
+ 1187 1
= 1753 765
imp 1754 89
all 1755
imp 1756 89
= 446 0
imp 1757 1758
+ 765 1
= 1760 798
imp 1761 89
all 1762
imp 1763 89
+ 1179 112
= 1765 1084
v n17
= 169 1767
imp 1768 89
all 1769
imp 1770 89
imp 1771 297
all 1772
all 1773
s 1038
* 1775 5
s 1776
= 1046 1777
imp 1778 89
all 1779
imp 1780 89
* 1 1777
+ 1782 446
= 17 1783
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
imp 1781 1788
imp 1789 89
imp 1790 89
imp 1774 1791
imp 1792 89
imp 1793 89
imp 258 1794
imp 1795 89
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
all 1800
imp 1801 89
v n16
= 169 1803
imp 1804 89
all 1805
imp 1806 89
imp 1807 297
all 1808
all 1809
s 1076
* 1811 5
s 1812
= 637 1813
imp 1814 89
all 1815
imp 1816 89
* 1 1813
+ 1818 127
= 17 1819
imp 1820 89
all 1821
imp 1822 89
imp 1823 89
imp 1817 1824
imp 1825 89
imp 1826 89
imp 1810 1827
imp 1828 89
imp 1829 89
imp 258 1830
imp 1831 89
imp 1832 89
all 1833
imp 1834 89
imp 1835 89
all 1836
imp 1837 89
* 59 798
= 1839 17
imp 1840 89
imp 1146 1841
imp 1842 89
imp 1843 89
imp 1838 1844
imp 1845 89
imp 1846 89
imp 1802 1847
imp 1848 89
imp 1849 89
imp 1766 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
all 1856
imp 1857 89
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
all 1862
imp 1863 89
imp 1764 1864
imp 1865 89
imp 1759 1866
imp 1867 89
+ 1321 1
= 1869 798
imp 1870 89
all 1871
imp 1872 89
= 590 0
imp 1873 1874
+ 798 1
= 1876 1036
imp 1877 89
all 1878
imp 1879 89
+ 1084 112
= 1881 1047
v n18
= 169 1883
imp 1884 89
all 1885
imp 1886 89
imp 1887 297
all 1888
all 1889
s 1803
* 1891 5
s 1892
= 1046 1893
imp 1894 89
all 1895
imp 1896 89
* 1 1893
+ 1898 446
= 17 1899
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
imp 1897 1904
imp 1905 89
imp 1906 89
imp 1890 1907
imp 1908 89
imp 1909 89
imp 258 1910
imp 1911 89
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
= 637 1777
imp 1919 89
all 1920
imp 1921 89
+ 1782 127
= 17 1923
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
imp 1922 1928
imp 1929 89
imp 1930 89
imp 1774 1931
imp 1932 89
imp 1933 89
imp 258 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
all 1940
imp 1941 89
* 59 1036
= 1943 17
imp 1944 89
imp 1146 1945
imp 1946 89
imp 1947 89
imp 1942 1948
imp 1949 89
imp 1950 89
imp 1918 1951
imp 1952 89
imp 1953 89
imp 1882 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1880 1968
imp 1969 89
imp 1875 1970
imp 1971 89
+ 765 446
= 1973 798
= 1023 1087
imp 1975 89
all 1976
imp 1977 89
+ 1092 597
= 17 1979
imp 1980 89
all 1981
imp 1982 89
imp 1983 89
imp 1978 1984
imp 1985 89
imp 1986 89
imp 1083 1987
imp 1988 89
imp 1989 89
imp 258 1990
imp 1991 89
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
* 335 590
= 1999 127
imp 1473 2000
imp 1750 2001
imp 1998 2002
imp 1974 2003
imp 1972 2004
+ 1723 1
= 2006 1036
imp 2007 89
all 2008
imp 2009 89
= 597 0
imp 2010 2011
+ 1036 1
= 2013 1179
imp 2014 89
all 2015
imp 2016 89
+ 1047 112
= 2018 1076
v n19
= 169 2020
imp 2021 89
all 2022
imp 2023 89
imp 2024 297
all 2025
all 2026
s 1767
* 2028 5
s 2029
= 1046 2030
imp 2031 89
all 2032
imp 2033 89
* 1 2030
+ 2035 446
= 17 2036
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
imp 2034 2041
imp 2042 89
imp 2043 89
imp 2027 2044
imp 2045 89
imp 2046 89
imp 258 2047
imp 2048 89
imp 2049 89
all 2050
imp 2051 89
imp 2052 89
all 2053
imp 2054 89
= 637 1893
imp 2056 89
all 2057
imp 2058 89
+ 1898 127
= 17 2060
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
imp 2059 2065
imp 2066 89
imp 2067 89
imp 1890 2068
imp 2069 89
imp 2070 89
imp 258 2071
imp 2072 89
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
* 59 1179
= 2080 17
imp 2081 89
imp 1146 2082
imp 2083 89
imp 2084 89
imp 2079 2085
imp 2086 89
imp 2087 89
imp 2055 2088
imp 2089 89
imp 2090 89
imp 2019 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
all 2097
imp 2098 89
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
imp 2017 2105
imp 2106 89
imp 2012 2107
imp 2108 89
+ 798 590
= 2110 1036
+ 1222 1
= 2112 1050
imp 2113 89
all 2114
imp 2115 89
+ 1055 765
= 17 2117
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
imp 2116 2122
imp 2123 89
imp 2124 89
imp 1045 2125
imp 2126 89
imp 2127 89
imp 258 2128
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
= 740 1189
imp 2137 89
all 2138
imp 2139 89
+ 1194 112
= 17 2141
imp 2142 89
all 2143
imp 2144 89
imp 2145 89
imp 2140 2146
imp 2147 89
imp 2148 89
imp 1186 2149
imp 2150 89
imp 2151 89
imp 258 2152
imp 2153 89
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
all 2158
imp 2159 89
* 59 597
= 2161 446
imp 2160 2162
imp 1112 2163
imp 2136 2164
imp 2111 2165
imp 2109 2166
all 2167
+ 1085 1
= 2169 1179
imp 2170 89
all 2171
imp 2172 89
= 765 0
imp 2173 2174
+ 1179 1
= 2176 1084
imp 2177 89
all 2178
imp 2179 89
+ 1076 112
= 2181 1038
v n20
= 169 2183
imp 2184 89
all 2185
imp 2186 89
imp 2187 297
all 2188
all 2189
s 1883
* 2191 5
s 2192
= 1046 2193
imp 2194 89
all 2195
imp 2196 89
* 1 2193
+ 2198 446
= 17 2199
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
imp 2197 2204
imp 2205 89
imp 2206 89
imp 2190 2207
imp 2208 89
imp 2209 89
imp 258 2210
imp 2211 89
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
= 637 2030
imp 2219 89
all 2220
imp 2221 89
+ 2035 127
= 17 2223
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
imp 2222 2228
imp 2229 89
imp 2230 89
imp 2027 2231
imp 2232 89
imp 2233 89
imp 258 2234
imp 2235 89
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
* 59 1084
= 2243 17
imp 2244 89
imp 1146 2245
imp 2246 89
imp 2247 89
imp 2242 2248
imp 2249 89
imp 2250 89
imp 2218 2251
imp 2252 89
imp 2253 89
imp 2182 2254
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
all 2266
imp 2267 89
imp 2180 2268
imp 2269 89
imp 2175 2270
imp 2271 89
+ 1036 597
= 2273 1179
= 1046 1813
imp 2275 89
all 2276
imp 2277 89
+ 1818 446
= 17 2279
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
imp 2278 2284
imp 2285 89
imp 2286 89
imp 1810 2287
imp 2288 89
imp 2289 89
imp 258 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
= 637 1050
imp 2299 89
all 2300
imp 2301 89
+ 1055 127
= 17 2303
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
imp 2302 2308
imp 2309 89
imp 2310 89
imp 1045 2311
imp 2312 89
imp 2313 89
imp 258 2314
imp 2315 89
imp 2316 89
all 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
imp 1526 1148
imp 2322 2323
imp 2298 2324
imp 2274 2325
imp 2272 2326
all 2327
all 2328
+ 1048 1
= 2330 1084
imp 2331 89
all 2332
imp 2333 89
= 798 0
imp 2334 2335
+ 1084 1
= 2337 1047
imp 2338 89
all 2339
imp 2340 89
+ 1038 112
= 2342 1803
v n21
= 169 2344
imp 2345 89
all 2346
imp 2347 89
imp 2348 297
all 2349
all 2350
s 2020
* 2352 5
s 2353
= 1046 2354
imp 2355 89
all 2356
imp 2357 89
* 1 2354
+ 2359 446
= 17 2360
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
imp 2358 2365
imp 2366 89
imp 2367 89
imp 2351 2368
imp 2369 89
imp 2370 89
imp 258 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
= 637 2193
imp 2380 89
all 2381
imp 2382 89
+ 2198 127
= 17 2384
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
imp 2383 2389
imp 2390 89
imp 2391 89
imp 2190 2392
imp 2393 89
imp 2394 89
imp 258 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
* 59 1047
= 2404 17
imp 2405 89
imp 1146 2406
imp 2407 89
imp 2408 89
imp 2403 2409
imp 2410 89
imp 2411 89
imp 2379 2412
imp 2413 89
imp 2414 89
imp 2343 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
imp 2341 2429
imp 2430 89
imp 2336 2431
imp 2432 89
imp 1146 1840
imp 1838 2434
imp 1802 2435
imp 1766 2436
imp 2433 2437
all 2438
all 2439
all 2440
+ 1811 1
= 2442 1047
imp 2443 89
all 2444
imp 2445 89
imp 2446 1028
+ 1047 1
= 2448 1076
imp 2449 89
all 2450
imp 2451 89
+ 1803 112
= 2453 1767
v n22
= 169 2455
imp 2456 89
all 2457
imp 2458 89
imp 2459 297
all 2460
all 2461
s 2183
* 2463 5
s 2464
= 1046 2465
imp 2466 89
all 2467
imp 2468 89
* 1 2465
+ 2470 446
= 17 2471
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
imp 2469 2476
imp 2477 89
imp 2478 89
imp 2462 2479
imp 2480 89
imp 2481 89
imp 258 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
= 637 2354
imp 2491 89
all 2492
imp 2493 89
+ 2359 127
= 17 2495
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
imp 2494 2500
imp 2501 89
imp 2502 89
imp 2351 2503
imp 2504 89
imp 2505 89
imp 258 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
imp 2514 1152
imp 2515 89
imp 2516 89
imp 2490 2517
imp 2518 89
imp 2519 89
imp 2454 2520
imp 2521 89
imp 2522 89
all 2523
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
imp 2452 2534
imp 2535 89
imp 2447 2536
imp 2537 89
imp 1942 1252
imp 1918 2539
imp 1882 2540
imp 2538 2541
all 2542
all 2543
all 2544
all 2545
+ 1775 1
= 2547 590
imp 2548 89
all 2549
imp 2550 89
imp 2551 1028
= 1030 1038
imp 2553 89
all 2554
imp 2555 89
= 1035 1883
v n23
= 169 2558
imp 2559 89
all 2560
imp 2561 89
imp 2562 297
all 2563
all 2564
s 2344
* 2566 5
s 2567
= 1046 2568
imp 2569 89
all 2570
imp 2571 89
* 1 2568
+ 2573 446
= 17 2574
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
imp 2572 2579
imp 2580 89
imp 2581 89
imp 2565 2582
imp 2583 89
imp 2584 89
imp 258 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
imp 2593 1155
imp 2594 89
imp 2595 89
imp 2557 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
imp 2556 2610
imp 2611 89
imp 2552 2612
imp 2613 89
= 1177 1076
imp 2055 1253
imp 2615 2616
imp 2614 2617
all 2618
all 2619
all 2620
all 2621
all 2622
spec 1262 765 1434
spec 2623 597 2624
spec 2546 446 2625
spec 2441 127 2626
spec 2329 112 2627
spec 2168 17 2628
spec 2005 5 2629
mp 1868 2630 1434
mp 1752 2631 1434
mp 1750 2632 1434
mp 1348 2633 1434
mp 1714 2634 1434
subst 1690 1605 112 2635 1686
subst 1604 1605 1601 1689 2636
imp 1757 1874
imp 1838 1948
imp 2639 89
imp 2640 89
imp 1802 2641
imp 2642 89
imp 2643 89
imp 1766 2644
imp 2645 89
imp 2646 89
all 2647
imp 2648 89
imp 2649 89
all 2650
imp 2651 89
imp 2652 89
all 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 1764 2658
imp 2659 89
imp 2638 2660
imp 2661 89
imp 1873 2011
imp 1942 2085
imp 2664 89
imp 2665 89
imp 1918 2666
imp 2667 89
imp 2668 89
imp 1882 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 1880 2683
imp 2684 89
imp 2663 2685
imp 2686 89
* 335 597
= 2688 127
imp 1473 2689
imp 1750 2690
imp 1998 2691
imp 1974 2692
imp 2687 2693
imp 2010 2174
imp 2079 2248
imp 2696 89
imp 2697 89
imp 2055 2698
imp 2699 89
imp 2700 89
imp 2019 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
all 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
imp 2017 2715
imp 2716 89
imp 2695 2717
imp 2718 89
= 1147 446
imp 2160 2720
imp 1112 2721
imp 2136 2722
imp 2111 2723
imp 2719 2724
all 2725
imp 2173 2335
imp 2242 2409
imp 2728 89
imp 2729 89
imp 2218 2730
imp 2731 89
imp 2732 89
imp 2182 2733
imp 2734 89
imp 2735 89
all 2736
imp 2737 89
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
imp 2180 2747
imp 2748 89
imp 2727 2749
imp 2750 89
imp 1526 1840
imp 2322 2752
imp 2298 2753
imp 2274 2754
imp 2751 2755
all 2756
all 2757
= 1036 0
imp 2334 2759
* 59 1076
= 2761 17
imp 2762 89
imp 1146 2763
imp 2764 89
imp 2765 89
imp 2403 2766
imp 2767 89
imp 2768 89
imp 2379 2769
imp 2770 89
imp 2771 89
imp 2343 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
all 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
imp 2341 2786
imp 2787 89
imp 2760 2788
imp 2789 89
imp 1146 1944
imp 1838 2791
imp 1802 2792
imp 1766 2793
imp 2790 2794
all 2795
all 2796
all 2797
spec 2546 590 2625
spec 2798 127 2799
spec 2758 112 2800
spec 2726 17 2801
spec 2694 5 2802
mp 2662 2803 1434
mp 1752 2804 1434
mp 1750 2805 1434
mp 1348 2806 1434
mp 1714 2807 1434
subst 1603 112 1601 2637 2808
* 5 1632
= 1 1602
* 1613 590
spec 1681 590 1682
* 1 597
= 1602 2814
refl 1600
law 2816
subst 2815 69 1613 1672 2817
subst 1603 2812 2810 2813 2818
subst 2811 1600 2810 2819 2817
* 590 1613
* 597 1615
= 2822 1
* 5 1645
* 597 112
* 17 2825
= 2826 70
= 1595 2814
spec 66 590 1434
spec 2828 17 2829
refl 2824
law 2831
subst 2827 1645 1632 2830 2832
* 5 590
* 2834 17
* 17 597
* 2836 1
* 17 1595
= 2837 2838
spec 1639 590 1640
spec 2839 17 2840
* 590 5
* 2842 17
* 597 17
* 2844 112
= 2845 1647
spec 2828 5 2829
refl 2843
law 2848
subst 2846 2842 2834 2847 2849
= 1 2845
* 2844 1
* 597 70
= 2852 2853
* 765 5
* 2855 1
* 765 59
= 2856 2857
all 2858
spec 86 590 1434
spec 2859 5 2860
spec 2854 17 2861
subst 2851 2843 2821 2862 2849
subst 2823 2843 2835 2850 2863
subst 2823 2835 2824 2841 2864
subst 2823 2824 2810 2833 2865
= 1598 1595
* 590 69
refl 2868
law 2869
subst 2867 69 1613 1672 2870
subst 1599 2821 2810 2866 2871
subst 1599 2810 1600 2820 2872
subst 1599 1600 1601 2809 2873
subst 1597 69 193 1434 2874
mp 1582 1594 2875
mp 1579 1434 2876
intro 2877
gen 2878
mp 1485 1578 2879
intro 2880
dne 2881
mp 1482 1434 2882
intro 2883
gen 2884
mp 1480 1481 2885
intro 2886
dne 2887
mp 1478 1434 2888
intro 2889
gen 2890
mp 1475 1476 2891
intro 2892
dne 2893
mp 1477 1434 2894
intro 2895
gen 2896
mp 1475 1476 2897
intro 2898
dne 2899
mp 37 1434 2900
intro 2901
gen 2902
mp 1310 1449 2903
intro 2904
dne 2905
mp 104 1434 2906
intro 2907
= 17 1
= 1 5
= 1046 127
imp 2911 89
all 2912
imp 2913 89
imp 2914 191
= 128 446
imp 2916 89
all 2917
imp 2918 89
+ 597 112
= 2920 765
= 1046 1725
imp 2922 89
all 2923
imp 2924 89
+ 1730 446
= 17 2926
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
imp 2925 2931
imp 2932 89
imp 2933 89
imp 1721 2934
imp 2935 89
imp 2936 89
imp 258 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
= 637 1323
imp 2946 89
all 2947
imp 2948 89
+ 1328 127
= 17 2950
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
imp 2949 2955
imp 2956 89
imp 2957 89
imp 1320 2958
imp 2959 89
imp 2960 89
imp 258 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
imp 2969 1272
imp 2970 89
imp 2971 89
imp 2945 2972
imp 2973 89
imp 2974 89
imp 2921 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
imp 2919 2989
imp 2990 89
imp 2915 2991
imp 2992 89
imp 2993 191
imp 2914 2994
= 1722 17
imp 2996 89
all 2997
imp 2998 89
imp 2999 191
= 25 590
imp 3001 89
all 3002
imp 3003 89
= 1177 798
= 1046 1087
imp 3006 89
all 3007
imp 3008 89
+ 1092 446
= 17 3010
imp 3011 89
all 3012
imp 3013 89
imp 3014 89
imp 3009 3015
imp 3016 89
imp 3017 89
imp 1083 3018
imp 3019 89
imp 3020 89
imp 258 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 3029 1275
imp 3030 89
imp 3031 89
imp 3005 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 3004 3046
imp 3047 89
imp 3000 3048
imp 3049 89
imp 3050 191
imp 2999 3051
all 3052
spec 1300 112 1434
spec 3053 17 3054
spec 2995 1 3055
mp 1305 3056 1434
mp 1427 3057 1434
refl 1
law 3059
subst 2910 1 0 3058 3060
spec 2995 5 3055
mp 1305 3062 1434
mp 1402 3063 1434
subst 2909 0 1 3061 3064
mp 104 1434 3065
intro 3066
mp 1436 2908 3067
intro 3068
dne 3069
intro 3070
intro 3071
gen 3072
gen 3073
gen 3074
gen 3075
mp 1433 1435 3076
intro 3077
mp 1268 1434 1434
intro 3079
intro 3080
mp 1295 1434 3081
intro 3082
dne 3083
mp 1267 3084 1434
intro 3085
intro 3086
gen 3087
gen 3088
gen 3089
mp 1301 3078 3090
intro 3091
mp 1173 1434 1434
intro 3093
intro 3094
mp 1175 1434 3095
intro 3096
dne 3097
spec 1032 112 1434
mp 1178 3099 1434
intro 3100
mp 1034 3098 3101
= 1605 112
= 1606 127
* 127 112
* 3105 597
= 3106 446
* 446 127
* 3108 765
= 3109 590
* 590 446
* 3111 798
= 3112 1
= 1 597
= 1753 1050
imp 3115 89
all 3116
imp 3117 89
+ 1055 798
= 17 3119
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
imp 3118 3124
imp 3125 89
imp 3126 89
imp 1045 3127
imp 3128 89
imp 3129 89
imp 258 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
= 1869 1813
imp 3139 89
all 3140
imp 3141 89
+ 1818 1036
= 17 3143
imp 3144 89
all 3145
imp 3146 89
imp 3147 89
imp 3142 3148
imp 3149 89
imp 3150 89
imp 1810 3151
imp 3152 89
imp 3153 89
imp 258 3154
imp 3155 89
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
= 740 1813
imp 3163 89
all 3164
imp 3165 89
+ 1818 112
= 17 3167
imp 3168 89
all 3169
imp 3170 89
imp 3171 89
imp 3166 3172
imp 3173 89
imp 3174 89
imp 1810 3175
imp 3176 89
imp 3177 89
imp 258 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
imp 3183 89
all 3184
imp 3185 89
= 597 1
imp 3186 3187
imp 3162 3188
= 740 1777
imp 3190 89
all 3191
imp 3192 89
+ 1782 112
= 17 3194
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
imp 3193 3199
imp 3200 89
imp 3201 89
imp 1774 3202
imp 3203 89
imp 3204 89
imp 258 3205
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
all 3211
imp 3212 89
imp 3213 104
imp 1942 3214
all 3215
spec 1020 1036 1434
spec 3216 590 3217
spec 3189 17 3218
mp 3138 3219 1434
mp 1075 3220 1434
refl 590
law 3222
subst 3114 590 17 3221 3223
* 1 446
* 3225 798
= 3226 112
= 1 590
= 2112 1087
imp 3229 89
all 3230
imp 3231 89
+ 1092 765
= 17 3233
imp 3234 89
all 3235
imp 3236 89
imp 3237 89
imp 3232 3238
imp 3239 89
imp 3240 89
imp 1083 3241
imp 3242 89
imp 3243 89
imp 258 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
= 740 1050
imp 3253 89
all 3254
imp 3255 89
+ 1055 112
= 17 3257
imp 3258 89
all 3259
imp 3260 89
imp 3261 89
imp 3256 3262
imp 3263 89
imp 3264 89
imp 1045 3265
imp 3266 89
imp 3267 89
imp 258 3268
imp 3269 89
imp 3270 89
all 3271
imp 3272 89
imp 3273 89
all 3274
imp 3275 89
= 590 1
imp 3276 3277
imp 3138 3278
imp 3186 104
imp 1838 3280
all 3281
spec 1020 798 1434
spec 3282 446 3283
spec 3279 5 3284
mp 3252 3285 1434
mp 1112 3286 1434
refl 446
law 3288
subst 3228 446 5 3287 3289
* 70 798
= 3291 112
= 1 446
= 1023 1323
imp 3294 89
all 3295
imp 3296 89
+ 1328 597
= 17 3298
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
imp 3297 3303
imp 3304 89
imp 3305 89
imp 1320 3306
imp 3307 89
imp 3308 89
imp 258 3309
imp 3310 89
imp 3311 89
all 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
= 2112 1725
imp 3318 89
all 3319
imp 3320 89
+ 1730 765
= 17 3322
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
imp 3321 3327
imp 3328 89
imp 3329 89
imp 1721 3330
imp 3331 89
imp 3332 89
imp 258 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
imp 3338 89
all 3339
imp 3340 89
= 740 1725
imp 3342 89
all 3343
imp 3344 89
+ 1730 112
= 17 3346
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
imp 3345 3351
imp 3352 89
imp 3353 89
imp 1721 3354
imp 3355 89
imp 3356 89
imp 258 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
= 446 1
imp 3365 3366
imp 3341 3367
= 740 1087
imp 3369 89
all 3370
imp 3371 89
+ 1092 112
= 17 3373
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
imp 3372 3378
imp 3379 89
imp 3380 89
imp 1083 3381
imp 3382 89
imp 3383 89
imp 258 3384
imp 3385 89
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 3392 104
imp 1112 3393
all 3394
spec 1020 597 1434
spec 3395 127 3396
spec 3368 1 3397
mp 3317 3398 1434
imp 589 297
all 3400
all 3401
* 380 5
s 3403
= 637 3404
imp 3405 89
all 3406
imp 3407 89
* 1 3404
+ 3409 127
= 17 3410
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
imp 3408 3415
imp 3416 89
imp 3417 89
imp 3402 3418
imp 3419 89
imp 3420 89
imp 258 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
all 3427
imp 3428 89
+ 798 597
= 1035 3430
+ 1 127
+ 1 765
= 3432 3433
= 127 765
imp 3434 3435
+ 1 446
= 3437 13
= 446 5
imp 3438 3439
all 3440
spec 46 112 1434
spec 3441 597 3442
spec 3436 798 3443
+ 1036 127
= 3445 1
+ 1036 765
= 1 3447
refl 3430
law 3449
subst 3448 3430 1036 1434 3450
subst 3446 1036 3430 3451 1434
mp 3431 3444 3452
subst 3429 112 597 3453 1434
mp 1526 3399 3454
refl 127
law 3456
subst 3293 127 1 3455 3457
subst 3292 1 127 3458 1434
subst 3227 5 446 3290 3459
subst 3113 17 590 3224 3460
intro 3461
mp 1148 1434 1434
intro 3463
intro 3464
mp 1150 1434 3465
intro 3466
dne 3467
mp 1148 3462 3468
intro 3469
mp 1146 1434 1434
intro 3471
intro 3472
mp 1150 1434 3473
intro 3474
dne 3475
mp 1146 3470 3476
intro 3477
mp 1151 1434 1434
intro 3479
intro 3480
mp 1153 1434 3481
intro 3482
dne 3483
mp 1151 3478 3484
intro 3485
mp 1112 1434 1434
intro 3487
intro 3488
mp 1153 1434 3489
intro 3490
dne 3491
mp 1112 3486 3492
intro 3493
mp 1154 1434 1434
intro 3495
intro 3496
mp 1156 1434 3497
intro 3498
dne 3499
mp 1154 3494 3500
intro 3501
mp 1075 1434 1434
intro 3503
intro 3504
mp 1156 1434 3505
intro 3506
dne 3507
mp 1075 3502 3508
intro 3509
mp 1157 1434 1434
intro 3511
intro 3512
mp 1159 1434 3513
intro 3514
dne 3515
mp 1157 3510 3516
intro 3517
mp 1037 1434 1434
intro 3519
intro 3520
mp 1159 1434 3521
intro 3522
dne 3523
mp 1037 3518 3524
intro 3525
mp 1160 3526 1434
mp 3110 1434 3527
intro 3528
gen 3529
mp 1162 1434 3530
intro 3531
dne 3532
mp 3107 1434 3533
intro 3534
gen 3535
mp 1165 1434 3536
intro 3537
dne 3538
mp 3104 1434 3539
intro 3540
gen 3541
mp 1168 1434 3542
intro 3543
dne 3544
mp 3103 1434 3545
intro 3546
gen 3547
mp 1171 3102 3548
intro 3549
dne 3550
intro 3551
intro 3552
intro 3553
intro 3554
intro 3555
gen 3556
gen 3557
gen 3558
gen 3559
gen 3560
gen 3561
gen 3562
mp 1263 3092 3563
intro 3564
= 169 1022
imp 3566 89
all 3567
imp 3568 89
imp 3569 297
all 3570
all 3571
s 638
* 3573 5
s 3574
= 637 3575
imp 3576 89
all 3577
imp 3578 89
* 1 3575
+ 3580 127
= 17 3581
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
imp 3579 3586
imp 3587 89
imp 3588 89
imp 3572 3589
imp 3590 89
imp 3591 89
imp 258 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
all 3598
imp 3599 89
= 740 3575
imp 3601 89
all 3602
imp 3603 89
+ 3580 112
= 17 3605
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
imp 3604 3610
imp 3611 89
imp 3612 89
imp 3572 3613
imp 3614 89
imp 3615 89
imp 258 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
imp 3624 104
imp 3600 3625
all 3626
all 3627
imp 1020 3628
all 3629
= 637 245
imp 3631 89
all 3632
imp 3633 89
+ 250 127
= 17 3635
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
imp 3634 3640
imp 3641 89
imp 3642 89
imp 300 3643
imp 3644 89
imp 3645 89
imp 258 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 917 104
imp 3654 3655
all 3656
all 3657
ind 1020
spec 919 1 1434
mp 917 3660 1434
subst 2910 1 51 3661 3060
spec 919 5 1434
mp 3654 3663 1434
subst 2909 51 1 3662 3664
intro 3665
intro 3666
gen 3667
gen 3668
mp 3658 3659 3669
= 17 385
imp 3671 89
imp 1146 3672
imp 3673 89
imp 3674 89
all 3675
= 169 1222
imp 3677 89
all 3678
imp 3679 89
imp 3680 297
all 3681
all 3682
s 848
* 3684 5
s 3685
= 740 3686
imp 3687 89
all 3688
imp 3689 89
* 1 3686
+ 3691 112
= 17 3692
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
imp 3690 3697
imp 3698 89
imp 3699 89
imp 3683 3700
imp 3701 89
imp 3702 89
imp 258 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
= 5 646
imp 3712 89
imp 1565 3713
imp 3714 89
imp 3715 89
all 3716
imp 3717 89
imp 3711 3718
spec 988 17 1434
spec 3719 5 3720
mp 3600 3721 1434
= 17 646
imp 3723 89
imp 1565 3724
imp 3725 89
imp 3726 89
all 3727
= 637 3686
imp 3729 89
all 3730
imp 3731 89
+ 3691 127
= 17 3733
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
imp 3732 3738
imp 3739 89
imp 3740 89
imp 3683 3741
imp 3742 89
imp 3743 89
imp 258 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
= 169 1187
imp 3753 89
all 3754
imp 3755 89
imp 3756 297
all 3757
all 3758
s 1022
* 3760 5
s 3761
= 740 3762
imp 3763 89
all 3764
imp 3765 89
* 1 3762
+ 3767 112
= 17 3768
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
imp 3766 3773
imp 3774 89
imp 3775 89
imp 3759 3776
imp 3777 89
imp 3778 89
imp 258 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
* 638 1
= 5 3788
imp 3789 89
imp 1473 3790
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
imp 3787 3795
spec 988 112 1434
spec 3796 5 3797
mp 3752 3798 1434
* 638 17
= 3800 1
= 1 112
mp 3723 1434 1434
intro 3803
intro 3804
mp 3725 1434 3805
intro 3806
dne 3807
refl 17
law 3809
subst 3802 17 646 3808 3810
= 3800 3788
= 1046 1224
imp 3813 89
all 3814
imp 3815 89
+ 1229 446
= 17 3817
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
imp 3816 3822
imp 3823 89
imp 3824 89
imp 1221 3825
imp 3826 89
imp 3827 89
imp 258 3828
imp 3829 89
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 1473 2909
imp 3836 3837
imp 2160 104
imp 1372 3839
all 3840
spec 3841 5 1434
spec 3838 1 3842
= 112 643
imp 3844 89
imp 1714 3845
mp 1714 1434 1434
intro 3847
intro 3848
mp 3846 1434 3849
intro 3850
dne 3851
mp 1714 3843 3852
mp 1565 1434 1434
intro 3854
intro 3855
mp 3725 1434 3856
intro 3857
dne 3858
mp 1565 3853 3859
refl 643
law 3861
subst 3812 5 1 3860 3862
subst 3801 646 17 3811 3863
mp 3844 1434 1434
intro 3865
intro 3866
mp 3846 1434 3867
intro 3868
dne 3869
subst 1604 643 17 3864 3870
mp 1477 1434 3871
intro 3872
gen 3873
mp 3728 3799 3874
intro 3875
dne 3876
mp 37 1434 3877
intro 3878
gen 3879
mp 3676 3722 3880
intro 3881
dne 3882
intro 3883
intro 3884
gen 3885
gen 3886
intro 3887
gen 3888
mp 3630 3670 3889
mp 1021 3565 3890
intro 3891
imp 944 326
all 3893
imp 991 3894
all 3895
imp 917 326
all 3897
ind 991
spec 317 0 1434
subst 326 51 1 3662 3900
intro 3901
gen 3902
mp 3898 3899 3903
= 5 385
imp 3905 89
imp 1146 3906
imp 3907 89
imp 3908 89
all 3909
imp 3910 89
imp 3624 3911
spec 988 5 1434
spec 3912 1 3913
mp 944 3914 1434
= 1 17
refl 5
law 3917
subst 3916 5 979 1434 3918
= 313 380
imp 3920 89
all 3921
imp 3922 89
= 313 636
imp 3924 89
all 3925
imp 3926 89
= 313 643
imp 3928 89
all 3929
imp 3930 89
imp 326 3931
imp 3927 3932
spec 333 168 1434
spec 3933 1 3934
spec 317 17 1434
mp 3923 3935 3936
imp 1146 326
spec 3938 1 1434
mp 978 3939 1434
mp 326 3937 3940
subst 326 979 5 3919 3941
intro 3942
mp 980 1434 1434
intro 3944
intro 3945
mp 982 1434 3946
intro 3947
dne 3948
mp 980 3943 3949
intro 3950
mp 978 1434 1434
intro 3952
intro 3953
mp 982 1434 3954
intro 3955
dne 3956
mp 978 3951 3957
intro 3958
mp 983 3959 1434
mp 322 1434 3960
intro 3961
gen 3962
mp 985 3915 3963
intro 3964
dne 3965
intro 3966
gen 3967
intro 3968
gen 3969
mp 3896 3904 3970
mp 992 3892 3971
intro 3972
imp 3676 89
= 112 646
imp 3975 89
imp 1565 3976
imp 3977 89
imp 3978 89
all 3979
imp 3980 89
s 3800
= 7 3982
imp 3983 89
all 3984
imp 3985 89
* 1 3982
+ 3987 5
= 112 3988
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
imp 3986 3993
imp 3994 89
imp 3995 89
all 3996
= 446 270
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
imp 268 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
all 4007
spec 417 5 1434
spec 4008 1 4009
spec 415 112 4010
= 127 3788
imp 4012 89
imp 1473 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
spec 4016 1 1434
= 127 251
imp 4020 89
all 4021
imp 4022 89
imp 4023 89
imp 249 4024
imp 4025 89
= 590 270
imp 4027 89
all 4028
imp 4029 89
imp 4030 89
imp 268 4031
imp 4032 89
= 590 289
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
imp 287 4038
imp 4039 89
imp 4033 4040
imp 1116 4041
all 4042
all 4043
= 169 1121
imp 4045 89
all 4046
imp 4047 89
+ 1126 17
= 127 4049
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
imp 4026 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
spec 1563 17 1434
* 51 17
s 4067
= 243 4068
imp 4069 89
all 4070
imp 4071 89
* 1 4068
+ 4073 51
= 112 4074
imp 4075 89
all 4076
imp 4077 89
imp 4078 89
imp 4072 4079
imp 4080 89
* 281 127
s 4082
= 280 4083
imp 4084 89
all 4085
imp 4086 89
* 1 4083
+ 4088 278
= 446 4089
imp 4090 89
all 4091
imp 4092 89
imp 4093 89
imp 4087 4094
imp 4095 89
imp 822 4096
imp 948 4097
all 4098
all 4099
imp 4100 3996
imp 4101 89
imp 4102 89
imp 4081 4103
imp 4104 89
spec 4063 5 1434
mp 4081 1434 1434
= 740 1222
imp 4108 89
all 4109
imp 4110 89
= 7 462
imp 4112 89
all 4113
imp 4114 89
* 1 462
+ 4116 5
= 590 4117
imp 4118 89
all 4119
imp 4120 89
imp 4121 89
imp 4115 4122
imp 4123 89
+ 3404 1
s 380
* 4126 446
s 4127
= 4125 4128
imp 4129 89
all 4130
imp 4131 89
* 1 4128
+ 4133 3403
= 590 4134
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
imp 4132 4139
imp 4140 89
imp 4124 4141
imp 4111 4142
* 281 590
s 4144
= 280 4145
imp 4146 89
all 4147
imp 4148 89
* 1 4145
+ 4150 278
= 597 4151
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
imp 4149 4156
imp 4157 89
imp 606 4158
imp 3756 4159
all 4160
spec 4161 5 1434
spec 4143 1 4162
+ 597 1
= 4164 1022
imp 4165 89
all 4166
imp 4167 89
= 740 765
imp 4169 89
all 4170
imp 4171 89
= 1760 5
imp 4173 89
all 4174
imp 4175 89
= 740 5
imp 4177 89
all 4178
imp 4179 89
imp 4176 4180
imp 4172 4181
= 637 17
imp 4183 89
all 4184
imp 4185 89
= 637 5
imp 4187 89
all 4188
imp 4189 89
imp 108 4190
imp 4186 4191
all 4192
spec 125 6 1434
spec 4193 590 4194
spec 4182 848 4195
mp 948 4196 1434
spec 102 590 1434
mp 4168 4197 4198
mp 3569 4163 4199
mp 822 4200 1434
intro 4201
intro 4202
gen 4203
gen 4204
mp 4100 1434 4205
mp 3995 4206 1434
intro 4207
mp 4102 4107 4208
intro 4209
mp 4105 4106 4210
intro 4211
mp 4065 4066 4212
intro 4213
mp 1565 1434 4214
+ 953 1
* 3573 17
s 4217
= 4216 4218
imp 4219 89
all 4220
imp 4221 89
* 1 4218
+ 4223 952
= 112 4224
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
imp 4222 4229
imp 4230 89
= 637 4218
imp 4232 89
all 4233
imp 4234 89
+ 4223 127
= 112 4236
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
imp 4235 4241
imp 4242 89
* 3684 112
s 4244
= 1046 4245
imp 4246 89
all 4247
imp 4248 89
* 1 4245
+ 4250 446
= 127 4251
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
imp 4249 4256
imp 4257 89
= 7 4245
imp 4259 89
all 4260
imp 4261 89
+ 4250 5
= 127 4263
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
imp 4262 4268
imp 4269 89
imp 4270 1604
imp 4258 4271
* 3760 127
s 4273
= 169 4274
imp 4275 89
all 4276
imp 4277 89
* 1 4274
+ 4279 17
= 446 4280
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
imp 4278 4285
imp 4286 89
= 7 4274
imp 4288 89
all 4289
imp 4290 89
+ 4279 5
= 446 4292
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
imp 4291 4297
imp 4298 89
imp 4299 104
imp 4287 4300
all 4301
= 169 462
imp 4303 89
all 4304
imp 4305 89
+ 4116 17
= 590 4307
imp 4308 89
all 4309
imp 4310 89
imp 4311 89
imp 4306 4312
imp 4313 89
imp 4124 104
imp 4314 4315
all 4316
all 4317
= 597 540
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
imp 538 4323
imp 4324 89
= 597 692
imp 4326 89
all 4327
imp 4328 89
imp 4329 89
imp 691 4330
imp 4331 89
imp 4332 104
imp 4325 4333
all 4334
all 4335
all 4336
spec 705 17 1434
spec 4337 5 4338
spec 4318 636 4339
spec 4302 112 4340
spec 4272 646 4341
mp 4243 4342 1434
= 1046 638
imp 4344 89
all 4345
imp 4346 89
= 1722 848
imp 4348 89
all 4349
imp 4350 89
* 848 112
s 4352
= 7 4353
imp 4354 89
all 4355
imp 4356 89
* 1 4353
+ 4358 5
= 127 4359
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
imp 4357 4364
imp 4365 89
+ 1121 1
= 4367 4245
imp 4368 89
all 4369
imp 4370 89
+ 4250 1120
= 127 4372
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
imp 4371 4377
imp 4378 89
imp 4366 4379
imp 4351 4380
imp 3569 4097
all 4382
spec 4383 127 1434
spec 4381 1 4384
spec 92 636 1434
mp 4347 4385 4386
mp 3995 4387 1434
mp 4231 4343 4388
mp 3975 4215 4389
intro 4390
mp 3978 4019 4391
intro 4392
mp 4018 1434 4393
intro 4394
gen 4395
mp 3997 4011 4396
intro 4397
dne 4398
intro 4399
mp 932 1434 1434
intro 4401
intro 4402
mp 934 1434 4403
intro 4404
dne 4405
mp 932 4400 4406
intro 4407
mp 855 1434 1434
intro 4409
intro 4410
mp 934 1434 4411
intro 4412
dne 4413
mp 855 4408 4414
intro 4415
mp 935 1434 1434
intro 4417
intro 4418
mp 937 1434 4419
intro 4420
dne 4421
mp 935 4416 4422
intro 4423
mp 258 1434 1434
intro 4425
intro 4426
mp 937 1434 4427
intro 4428
dne 4429
mp 258 4424 4430
intro 4431
mp 938 4432 1434
mp 3981 1434 4433
intro 4434
gen 4435
mp 940 1434 4436
intro 4437
dne 4438
mp 3974 1434 4439
intro 4440
gen 4441
mp 943 1434 4442
intro 4443
dne 4444
intro 4445
gen 4446
gen 4447
mp 989 3973 4448
intro 4449
= 5 51
= 17 51
= 637 4068
imp 4453 89
all 4454
imp 4455 89
+ 4073 127
= 112 4457
imp 4458 89
all 4459
imp 4460 89
imp 4461 89
imp 4456 4462
imp 4463 89
= 7 4068
imp 4465 89
all 4466
imp 4467 89
+ 4073 5
= 112 4469
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
imp 4468 4474
imp 4475 89
= 112 1
imp 4476 4477
imp 4464 4478
* 51 112
s 4480
= 169 4481
imp 4482 89
all 4483
imp 4484 89
* 1 4481
+ 4486 17
= 127 4487
imp 4488 89
all 4489
imp 4490 89
imp 4491 89
imp 4485 4492
imp 4493 89
= 7 4481
imp 4495 89
all 4496
imp 4497 89
+ 4486 5
= 127 4499
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
imp 4498 4504
imp 4505 89
imp 4506 104
imp 4494 4507
all 4508
= 590 540
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
imp 538 4514
imp 4515 89
= 590 692
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
imp 691 4521
imp 4522 89
imp 4523 104
imp 4516 4524
all 4525
all 4526
all 4527
spec 705 5 1434
spec 4528 1 4529
spec 703 0 4530
spec 4509 17 4531
spec 4479 51 4532
mp 905 4533 1434
mp 258 4534 1434
intro 4535
mp 905 1434 1434
intro 4537
intro 4538
mp 907 1434 4539
intro 4540
dne 4541
mp 905 4536 4542
intro 4543
mp 300 1434 1434
intro 4545
intro 4546
mp 907 1434 4547
intro 4548
dne 4549
mp 300 4544 4550
intro 4551
mp 908 1434 1434
intro 4553
intro 4554
mp 910 1434 4555
intro 4556
dne 4557
mp 908 4552 4558
intro 4559
mp 910 1434 4427
intro 4561
dne 4562
mp 258 4560 4563
intro 4564
mp 911 4565 1434
mp 4452 1434 4566
intro 4567
gen 4568
mp 913 1434 4569
intro 4570
dne 4571
mp 4451 1434 4572
intro 4573
gen 4574
mp 916 1434 4575
intro 4576
dne 4577
intro 4578
gen 4579
mp 920 4450 4580
intro 4581
imp 944 89
all 4583
imp 4584 89
imp 892 4585
all 4586
imp 917 89
all 4588
imp 4589 89
ind 892
spec 4588 51 1434
mp 312 4592 1434
intro 4593
mp 4590 4591 4594
imp 3624 89
all 4596
imp 4597 89
spec 4596 58 1434
* 638 112
s 4600
+ 4601 1
= 4602 3575
imp 4603 89
all 4604
imp 4605 89
+ 3580 4600
= 17 4607
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
imp 4606 4612
imp 4613 89
imp 4614 89
imp 3572 4615
imp 4616 89
imp 4617 89
imp 258 4618
imp 4619 89
imp 4620 89
all 4621
imp 4622 89
imp 4623 89
all 4624
imp 4625 89
imp 978 4626
spec 888 5 1434
spec 4627 1 4628
mp 847 4629 1434
mp 886 4599 4630
intro 4631
mp 4598 1434 4632
intro 4633
gen 4634
mp 891 1434 4635
intro 4636
dne 4637
intro 4638
gen 4639
mp 4587 4595 4640
mp 893 4582 4641
intro 4642
* 638 127
s 4644
+ 4645 1
= 4646 3575
imp 4647 89
all 4648
imp 4649 89
+ 3580 4644
= 17 4651
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
imp 4650 4656
imp 4657 89
imp 4658 89
imp 3572 4659
imp 4660 89
imp 4661 89
imp 258 4662
imp 4663 89
imp 4664 89
all 4665
imp 4666 89
imp 4667 89
all 4668
imp 4669 89
* 848 446
s 4671
+ 4672 1
= 4673 3686
imp 4674 89
all 4675
imp 4676 89
+ 3691 4671
= 17 4678
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
imp 4677 4683
imp 4684 89
imp 4685 89
imp 3683 4686
imp 4687 89
imp 4688 89
imp 258 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
= 7 459
imp 4698 89
all 4699
imp 4700 89
* 1 459
+ 4702 5
= 590 4703
imp 4704 89
all 4705
imp 4706 89
imp 4707 89
imp 4701 4708
imp 4709 89
imp 4710 277
imp 3680 4711
all 4712
all 4713
imp 4714 89
imp 4685 4715
imp 4716 89
imp 4717 89
all 4718
imp 4719 89
imp 4720 89
all 4721
imp 606 277
imp 3756 4723
all 4724
all 4725
imp 4726 89
imp 3775 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
all 4733
imp 4734 89
* 380 17
= 798 767
imp 4737 89
all 4738
imp 4739 89
imp 4740 89
imp 764 4741
imp 4742 89
imp 4743 277
imp 758 4744
all 4745
all 4746
imp 4747 89
imp 754 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
all 4756
all 4757
spec 790 5 1434
spec 4758 1 4759
spec 788 380 4760
spec 4735 4736 4761
* 1022 590
s 4763
+ 4764 1
= 4765 3762
imp 4766 89
all 4767
imp 4768 89
+ 3767 4763
= 17 4770
imp 4771 89
all 4772
imp 4773 89
imp 4774 89
imp 4769 4775
imp 4776 89
imp 4777 89
imp 3759 4778
imp 4779 89
imp 4780 89
imp 258 4781
imp 4782 89
imp 4783 89
all 4784
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
= 169 1321
imp 4790 89
all 4791
imp 4792 89
imp 4793 297
all 4794
all 4795
* 1222 597
s 4797
+ 4798 1
s 1222
* 4800 5
s 4801
= 4799 4802
imp 4803 89
all 4804
imp 4805 89
* 1 4802
+ 4807 4797
= 17 4808
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
imp 4806 4813
imp 4814 89
imp 4815 89
imp 4796 4816
imp 4817 89
imp 4818 89
imp 258 4819
imp 4820 89
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
= 112 251
imp 4828 89
all 4829
imp 4830 89
imp 4831 89
imp 249 4832
imp 4833 89
= 446 289
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
imp 287 4839
imp 4840 89
imp 4004 4841
imp 3756 4842
all 4843
all 4844
= 112 4770
imp 4846 89
all 4847
imp 4848 89
imp 4849 89
imp 4769 4850
imp 4851 89
imp 4852 89
imp 4845 4853
imp 4854 89
imp 4855 89
imp 4834 4856
imp 4857 89
imp 4858 89
all 4859
imp 4860 89
spec 4825 5 1434
spec 4859 1 1434
= 243 4481
imp 4864 89
all 4865
imp 4866 89
+ 4486 51
= 127 4868
imp 4869 89
all 4870
imp 4871 89
imp 4872 89
imp 4867 4873
imp 4874 89
= 313 848
imp 4876 89
all 4877
imp 4878 89
= 313 1022
imp 4880 89
all 4881
imp 4882 89
* 51 127
s 4884
= 7 4885
imp 4886 89
all 4887
imp 4888 89
* 1 4885
+ 4890 5
= 446 4891
imp 4892 89
all 4893
imp 4894 89
imp 4895 89
imp 4889 4896
imp 4897 89
imp 4898 4476
imp 4883 4899
spec 4713 0 1434
spec 4900 51 4901
spec 317 446 1434
mp 4879 4902 4903
mp 4875 4904 1434
mp 258 1434 4905
= 5 597
imp 4907 89
* 281 446
s 4909
= 280 4910
imp 4911 89
all 4912
imp 4913 89
* 1 4910
+ 4915 278
= 590 4916
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
imp 4914 4921
imp 4922 89
+ 281 1
= 4924 1222
imp 4925 89
all 4926
imp 4927 89
+ 4126 1
= 4929 1187
imp 4930 89
all 4931
imp 4932 89
* 4126 590
s 4934
= 7 4935
imp 4936 89
all 4937
imp 4938 89
* 1 4935
+ 4940 5
= 597 4941
imp 4942 89
all 4943
imp 4944 89
imp 4945 89
imp 4939 4946
imp 4947 89
* 4126 127
s 4949
= 7 4950
imp 4951 89
all 4952
imp 4953 89
* 1 4950
+ 4955 5
= 446 4956
imp 4957 89
all 4958
imp 4959 89
imp 4960 89
imp 4954 4961
imp 4962 89
imp 4948 4963
imp 4933 4964
imp 774 4710
imp 4793 4966
all 4967
spec 4968 6 1434
spec 4965 58 4969
= 4929 6
imp 4971 89
all 4972
imp 4973 89
imp 4180 4974
spec 175 6 1434
spec 4975 597 4976
mp 1116 4977 1434
mp 4928 4970 4978
= 740 798
imp 4980 89
all 4981
imp 4982 89
* 380 590
s 4984
= 7 4985
imp 4986 89
all 4987
imp 4988 89
* 1 4985
+ 4990 5
= 597 4991
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
imp 4989 4996
imp 4997 89
= 4125 4935
imp 4999 89
all 5000
imp 5001 89
+ 4940 3403
= 597 5003
imp 5004 89
all 5005
imp 5006 89
imp 5007 89
imp 5002 5008
imp 5009 89
imp 4998 5010
imp 4983 5011
* 281 597
s 5013
= 280 5014
imp 5015 89
all 5016
imp 5017 89
* 1 5014
+ 5019 278
= 765 5020
imp 5021 89
all 5022
imp 5023 89
imp 5024 89
imp 5018 5025
imp 5026 89
imp 774 5027
imp 1218 5028
all 5029
spec 5030 5 1434
spec 5012 1 5031
mp 1116 5032 1434
all 4968
= 169 1723
imp 5035 89
all 5036
imp 5037 89
imp 5038 808
all 5039
all 5040
= 740 1187
imp 5042 89
all 5043
imp 5044 89
imp 699 4998
imp 5045 5046
imp 5041 5047
= 169 1085
imp 5049 89
all 5050
imp 5051 89
* 168 798
s 5053
= 7 5054
imp 5055 89
all 5056
imp 5057 89
* 1 5054
+ 5059 5
= 1036 5060
imp 5061 89
all 5062
imp 5063 89
imp 5064 89
imp 5058 5065
imp 5066 89
imp 5067 774
imp 5052 5068
all 5069
all 5070
imp 4710 774
imp 4793 5072
imp 5071 5073
all 5074
* 168 1036
s 5076
= 7 5077
imp 5078 89
all 5079
imp 5080 89
* 1 5077
+ 5082 5
= 1179 5083
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
imp 5081 5088
imp 5089 89
imp 5090 807
imp 589 5091
all 5092
all 5093
imp 606 807
imp 815 5095
imp 5094 5096
all 5097
all 5098
* 168 1179
s 5100
= 7 5101
imp 5102 89
all 5103
imp 5104 89
* 1 5101
+ 5106 5
= 1084 5107
imp 5108 89
all 5109
imp 5110 89
imp 5111 89
imp 5105 5112
imp 5113 89
= 1036 599
imp 5115 89
all 5116
imp 5117 89
imp 5118 89
imp 596 5119
imp 5120 89
imp 5114 5121
imp 589 5122
all 5123
all 5124
= 765 718
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
imp 716 5130
imp 5131 89
imp 5132 5067
imp 815 5133
imp 5125 5134
all 5135
all 5136
all 5137
* 168 1084
s 5139
= 7 5140
imp 5141 89
all 5142
imp 5143 89
* 1 5140
+ 5145 5
= 1047 5146
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
imp 5144 5151
imp 5152 89
imp 5153 606
imp 589 5154
all 5155
all 5156
imp 822 5090
imp 815 5158
imp 5157 5159
all 5160
all 5161
all 5162
all 5163
= 1076 800
imp 5165 89
all 5166
imp 5167 89
imp 5168 89
imp 797 5169
imp 5170 89
imp 5171 606
imp 589 5172
all 5173
all 5174
= 1084 599
imp 5176 89
all 5177
imp 5178 89
imp 5179 89
imp 596 5180
imp 5181 89
imp 822 5182
imp 815 5183
imp 5175 5184
all 5185
all 5186
all 5187
all 5188
all 5189
spec 831 446 1434
spec 5190 127 5191
spec 5164 112 5192
spec 5138 17 5193
spec 5099 1022 5194
spec 5075 5 5195
spec 5048 1 5196
mp 5034 5197 1434
mp 3680 5198 1434
mp 277 5199 1434
mp 4710 5033 5200
mp 4923 4979 5201
intro 5202
= 25 765
imp 5204 89
all 5205
imp 5206 89
imp 2909 89
imp 5208 4180
imp 121 5209
spec 210 5 1434
spec 5210 597 5211
= 740 6
imp 5213 89
all 5214
imp 5215 89
imp 5216 121
spec 349 5 1434
spec 5217 597 5218
mp 3680 5219 1434
mp 5207 5212 5220
mp 4908 5221 1434
mp 1116 5203 5222
mp 296 1434 5223
intro 5224
* 6 17
s 5226
+ 5227 1
s 6
* 5229 127
s 5230
= 5228 5231
imp 5232 89
all 5233
imp 5234 89
* 1 5231
+ 5236 5226
= 446 5237
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
imp 5235 5242
imp 5243 89
subst 3916 5 597 1434 3918
+ 1189 1
s 1187
* 5247 127
s 5248
= 5246 5249
imp 5250 89
all 5251
imp 5252 89
* 1 5249
+ 5254 1188
= 446 5255
imp 5256 89
all 5257
imp 5258 89
imp 5259 89
imp 5253 5260
imp 5261 89
* 1222 112
s 5263
= 7 5264
imp 5265 89
all 5266
imp 5267 89
* 1 5264
+ 5269 5
= 127 5270
imp 5271 89
all 5272
imp 5273 89
imp 5274 89
imp 5268 5275
imp 5276 89
= 1023 5264
imp 5278 89
all 5279
imp 5280 89
+ 5269 597
= 127 5282
imp 5283 89
all 5284
imp 5285 89
imp 5286 89
imp 5281 5287
imp 5288 89
* 1187 127
s 5290
= 2112 5291
imp 5292 89
all 5293
imp 5294 89
* 1 5291
+ 5296 765
= 446 5297
imp 5298 89
all 5299
imp 5300 89
imp 5301 89
imp 5295 5302
imp 5303 89
= 7 5291
imp 5305 89
all 5306
imp 5307 89
+ 5296 5
= 446 5309
imp 5310 89
all 5311
imp 5312 89
imp 5313 89
imp 5308 5314
imp 5315 89
imp 5316 3187
imp 5304 5317
* 1321 446
s 5319
= 169 5320
imp 5321 89
all 5322
imp 5323 89
* 1 5320
+ 5325 17
= 590 5326
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
imp 5324 5331
imp 5332 89
= 7 5320
imp 5334 89
all 5335
imp 5336 89
+ 5325 5
= 590 5338
imp 5339 89
all 5340
imp 5341 89
imp 5342 89
imp 5337 5343
imp 5344 89
imp 5345 104
imp 5333 5346
all 5347
= 169 4985
imp 5349 89
all 5350
imp 5351 89
+ 4990 17
= 597 5353
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
imp 5352 5358
imp 5359 89
imp 4998 104
imp 5360 5361
all 5362
all 5363
= 765 540
imp 5365 89
all 5366
imp 5367 89
imp 5368 89
imp 538 5369
imp 5370 89
= 765 692
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
imp 691 5376
imp 5377 89
imp 5378 104
imp 5371 5379
all 5380
all 5381
all 5382
spec 705 112 1434
spec 5383 17 5384
spec 5364 597 5385
spec 5348 590 5386
spec 5318 1 5387
* 1222 446
s 5389
= 1023 5390
imp 5391 89
all 5392
imp 5393 89
* 1 5390
+ 5395 597
= 590 5396
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
imp 5394 5401
imp 5402 89
= 2112 1222
imp 5404 89
all 5405
imp 5406 89
= 1753 1187
imp 5408 89
all 5409
imp 5410 89
* 1187 590
s 5412
= 7 5413
imp 5414 89
all 5415
imp 5416 89
* 1 5413
+ 5418 5
= 597 5419
imp 5420 89
all 5421
imp 5422 89
imp 5423 89
imp 5417 5424
imp 5425 89
imp 5426 5316
imp 5411 5427
spec 4968 597 1434
spec 5428 590 5429
spec 92 1022 1434
mp 5407 5430 5431
mp 5403 5432 1434
mp 5289 5388 5433
= 169 503
imp 5435 89
all 5436
imp 5437 89
* 1 503
+ 5439 17
= 446 5440
imp 5441 89
all 5442
imp 5443 89
imp 5444 89
imp 5438 5445
imp 5446 89
subst 5447 5 597 1434 1434
mp 5277 5434 5448
subst 5262 590 1 5449 1434
subst 5244 597 5 5245 5450
mp 296 1434 5451
intro 5452
mp 4908 5225 5453
intro 5454
dne 5455
intro 5456
intro 5457
gen 5458
gen 5459
mp 3683 1434 5460
mp 4685 5461 1434
intro 5462
mp 4688 4906 5463
intro 5464
mp 4691 4863 5465
intro 5466
mp 4861 4862 5467
intro 5468
intro 5469
mp 4714 1434 1434
intro 5471
intro 5472
mp 4716 1434 5473
intro 5474
dne 5475
mp 4714 5470 5476
intro 5477
mp 4685 1434 1434
intro 5479
intro 5480
mp 4716 1434 5481
intro 5482
dne 5483
mp 4685 5478 5484
intro 5485
mp 4717 5486 1434
mp 4827 1434 5487
intro 5488
gen 5489
mp 4719 1434 5490
intro 5491
dne 5492
mp 4789 1434 5493
intro 5494
gen 5495
mp 4722 4762 5496
intro 5497
dne 5498
intro 5499
mp 754 1434 1434
intro 5501
intro 5502
mp 837 1434 5503
intro 5504
dne 5505
mp 754 5500 5506
intro 5507
mp 835 1434 1434
intro 5509
intro 5510
mp 837 1434 5511
intro 5512
dne 5513
mp 835 5508 5514
intro 5515
mp 838 1434 1434
intro 5517
intro 5518
mp 840 1434 5519
intro 5520
dne 5521
mp 838 5516 5522
intro 5523
mp 840 1434 4427
intro 5525
dne 5526
mp 258 5524 5527
intro 5528
mp 841 5529 1434
mp 4697 1434 5530
intro 5531
gen 5532
mp 843 1434 5533
intro 5534
dne 5535
mp 4670 1434 5536
intro 5537
gen 5538
mp 846 1434 5539
intro 5540
dne 5541
intro 5542
gen 5543
gen 5544
mp 889 4643 5545
intro 5546
* 380 597
s 5548
= 7 5549
imp 5550 89
all 5551
imp 5552 89
* 1 5549
+ 5554 5
= 765 5555
imp 5556 89
all 5557
imp 5558 89
imp 5559 89
imp 5553 5560
imp 5561 89
imp 5562 89
all 5563
imp 807 89
all 5565
imp 5566 89
= 1036 270
imp 5568 89
all 5569
imp 5570 89
imp 5571 89
imp 268 5572
imp 5573 89
imp 5574 89
all 5575
imp 5576 89
all 5577
spec 417 590 1434
spec 5578 446 5579
spec 5567 5 5580
= 169 5549
imp 5582 89
all 5583
imp 5584 89
+ 5554 17
= 765 5586
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
imp 5585 5591
imp 5592 89
* 636 765
s 5594
= 7 5595
imp 5596 89
all 5597
imp 5598 89
* 1 5595
+ 5600 5
= 798 5601
imp 5602 89
all 5603
imp 5604 89
imp 5605 89
imp 5599 5606
imp 5607 89
* 636 590
s 5609
= 169 5610
imp 5611 89
all 5612
imp 5613 89
* 1 5610
+ 5615 17
= 597 5616
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
imp 5614 5621
imp 5622 89
= 7 5610
imp 5624 89
all 5625
imp 5626 89
+ 5615 5
= 597 5628
imp 5629 89
all 5630
imp 5631 89
imp 5632 89
imp 5627 5633
imp 5634 89
imp 5635 104
imp 5623 5636
* 638 597
s 5638
= 169 5639
imp 5640 89
all 5641
imp 5642 89
* 1 5639
+ 5644 17
= 765 5645
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
imp 5643 5650
imp 5651 89
= 7 5639
imp 5653 89
all 5654
imp 5655 89
+ 5644 5
= 765 5657
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
imp 5656 5662
imp 5663 89
imp 5664 104
imp 5652 5665
all 5666
* 380 765
s 5668
= 169 5669
imp 5670 89
all 5671
imp 5672 89
* 1 5669
+ 5674 17
= 798 5675
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
imp 5673 5680
imp 5681 89
= 7 5669
imp 5683 89
all 5684
imp 5685 89
+ 5674 5
= 798 5687
imp 5688 89
all 5689
imp 5690 89
imp 5691 89
imp 5686 5692
imp 5693 89
imp 5694 104
imp 5682 5695
all 5696
all 5697
= 1036 540
imp 5699 89
all 5700
imp 5701 89
imp 5702 89
imp 538 5703
imp 5704 89
= 1036 692
imp 5706 89
all 5707
imp 5708 89
imp 5709 89
imp 691 5710
imp 5711 89
imp 5712 104
imp 5705 5713
all 5714
all 5715
all 5716
spec 705 446 1434
spec 5717 127 5718
spec 5698 17 5719
spec 5667 1 5720
spec 5637 5 5721
= 740 127
imp 5723 89
all 5724
imp 5725 89
= 637 446
imp 5727 89
all 5728
imp 5729 89
imp 5608 5635
imp 5730 5731
imp 758 5068
all 5733
spec 5734 17 1434
spec 5732 1 5735
mp 5726 5736 1434
mp 5562 5737 1434
mp 4124 5722 5738
mp 4314 5739 1434
subst 5608 1 5 5740 1434
mp 5593 1434 5741
intro 5742
gen 5743
mp 5564 5581 5744
intro 5745
dne 5746
intro 5747
intro 5748
intro 5749
gen 5750
gen 5751
gen 5752
gen 5753
gen 5754
gen 5755
gen 5756
mp 832 5547 5757
intro 5758
imp 445 365
imp 326 5760
all 5761
+ 446 17
+ 5763 1
= 5764 5
imp 5765 89
all 5766
imp 5767 89
imp 5768 89
imp 5762 5769
imp 5770 89
imp 5771 89
imp 326 5772
imp 5773 89
imp 5774 89
all 5775
+ 1312 1
= 5777 5
imp 5778 89
all 5779
imp 5780 89
imp 5781 89
imp 368 5782
imp 5783 89
imp 5784 89
imp 326 5785
imp 5786 89
imp 5787 89
all 5788
imp 5789 89
spec 378 113 1434
spec 5790 5 5791
imp 807 277
imp 948 5793
all 5794
all 5795
imp 5796 89
imp 1004 5797
imp 5798 89
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
all 5803
imp 5804 89
imp 774 725
imp 758 5806
all 5807
all 5808
imp 5809 89
all 5810
+ 446 1
= 5812 5
imp 5813 89
all 5814
imp 5815 89
imp 1445 365
imp 326 5817
all 5818
= 1030 5
imp 5820 89
all 5821
imp 5822 89
imp 807 725
imp 948 5824
all 5825
all 5826
imp 5827 89
all 5828
imp 5829 89
imp 5823 5830
imp 5819 5831
imp 326 5832
= 4164 5
imp 5834 89
all 5835
imp 5836 89
imp 5067 725
imp 589 5838
all 5839
all 5840
imp 5841 89
all 5842
imp 5843 89
imp 5837 5844
imp 368 5845
imp 326 5846
all 5847
= 1179 599
imp 5849 89
all 5850
imp 5851 89
imp 5852 89
imp 596 5853
imp 5854 89
imp 5855 725
imp 589 5856
all 5857
all 5858
imp 5859 89
all 5860
imp 5861 89
imp 4176 5862
imp 368 5863
imp 326 5864
all 5865
all 5866
spec 738 127 1434
spec 5867 112 5868
spec 5848 17 5869
spec 5833 1 5870
mp 326 5871 1434
mp 5762 5872 1434
= 5812 5763
imp 5874 89
all 5875
imp 5876 89
= 1030 1312
imp 5878 89
all 5879
imp 5880 89
imp 5781 5823
imp 5881 5882
= 4164 17
imp 5884 89
all 5885
imp 5886 89
imp 108 5837
imp 5887 5888
all 5889
+ 127 5
spec 125 127 1434
spec 5890 5891 5892
spec 5883 1 5893
= 5891 5891
spec 5875 5 1434
refl 5891
law 5897
mp 5895 5896 5898
intro 5899
mp 5877 5894 5900
mp 5768 5901 1434
mp 5816 5873 5902
= 1046 1121
imp 5904 89
all 5905
imp 5906 89
+ 1126 446
= 17 5908
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
imp 5907 5913
imp 5914 89
imp 5067 277
imp 1116 5916
all 5917
all 5918
imp 5919 89
imp 5915 5920
imp 5921 89
imp 5922 89
all 5923
imp 5924 89
imp 5925 89
all 5926
imp 5927 89
= 637 4601
imp 5929 89
all 5930
imp 5931 89
* 1 4601
+ 5933 127
= 5 5934
imp 5935 89
all 5936
imp 5937 89
imp 5938 89
imp 5932 5939
imp 5940 89
= 127 4703
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
imp 4701 5946
imp 5947 89
= 112 4703
imp 5949 89
all 5950
imp 5951 89
imp 5952 89
imp 4701 5953
imp 5954 89
imp 5948 5955
imp 948 5956
all 5957
all 5958
imp 5959 89
imp 5941 5960
imp 5961 89
imp 5962 89
all 5963
imp 1445 494
imp 326 5965
all 5966
= 8 590
imp 5968 89
all 5969
imp 5970 89
imp 5971 575
imp 326 5972
all 5973
* 848 127
s 5975
= 169 5976
imp 5977 89
all 5978
imp 5979 89
* 1 5976
+ 5981 17
= 5 5982
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
imp 5980 5987
imp 5988 89
= 446 599
imp 5990 89
all 5991
imp 5992 89
imp 5993 89
imp 596 5994
imp 5995 89
imp 5996 613
imp 1116 5997
all 5998
all 5999
imp 6000 89
imp 5989 6001
imp 6002 89
imp 6003 89
all 6004
imp 6005 89
imp 361 6006
imp 5974 6007
imp 571 6008
imp 361 450
imp 326 6010
all 6011
= 5 4307
imp 6013 89
all 6014
imp 6015 89
imp 6016 89
imp 4306 6017
imp 6018 89
= 590 767
imp 6020 89
all 6021
imp 6022 89
imp 6023 89
imp 764 6024
imp 6025 89
= 112 767
imp 6027 89
all 6028
imp 6029 89
imp 6030 89
imp 764 6031
imp 6032 89
imp 6026 6033
imp 589 6034
all 6035
all 6036
imp 6037 89
imp 6019 6038
imp 6039 89
imp 6040 89
all 6041
imp 6042 89
imp 445 6043
imp 6012 6044
imp 441 6045
all 6046
spec 629 1 1434
spec 628 5 6048
spec 6047 112 6049
spec 6009 17 6050
mp 322 6051 1434
mp 5967 6052 1434
= 5777 17
imp 6054 89
all 6055
imp 6056 89
= 113 1312
imp 6058 89
all 6059
imp 6060 89
= 128 1751
imp 6062 89
all 6063
imp 6064 89
+ 1751 1
= 6066 5
imp 6067 89
all 6068
imp 6069 89
imp 6070 710
imp 6065 6071
= 5812 17
imp 6073 89
all 6074
imp 6075 89
imp 108 5816
imp 6076 6077
all 6078
spec 125 17 1434
spec 6079 5763 6080
spec 6072 5 6081
+ 17 446
= 6083 5763
spec 6059 446 1434
+ 1 112
= 113 6086
spec 15 17 1434
spec 6087 446 6088
mp 6084 6085 6089
intro 6090
mp 6061 6082 6091
mp 6057 6092 1434
mp 117 6053 6093
= 1722 1540
imp 6095 89
all 6096
imp 6097 89
+ 1545 590
= 17 6099
imp 6100 89
all 6101
imp 6102 89
imp 6103 89
imp 6098 6104
imp 6105 89
imp 5090 277
imp 1535 6107
all 6108
all 6109
imp 6110 89
imp 6106 6111
imp 6112 89
imp 6113 89
all 6114
imp 6115 89
imp 6116 89
all 6117
imp 6118 89
spec 6117 1 1434
imp 807 5955
imp 948 6121
all 6122
all 6123
imp 6124 89
imp 5941 6125
imp 6126 89
spec 5923 17 1434
mp 5941 1434 1434
= 446 4991
imp 6130 89
all 6131
imp 6132 89
imp 6133 89
imp 4989 6134
imp 6135 89
= 127 4991
imp 6137 89
all 6138
imp 6139 89
imp 6140 89
imp 4989 6141
imp 6142 89
imp 6136 6143
imp 4172 6144
= 446 767
imp 6146 89
all 6147
imp 6148 89
imp 6149 89
imp 764 6150
imp 6151 89
imp 6026 6152
imp 1535 6153
all 6154
spec 6155 5 1434
spec 6145 1 6156
mp 948 6157 1434
* 380 798
s 6159
= 7 6160
imp 6161 89
all 6162
imp 6163 89
* 1 6160
+ 6165 5
= 1036 6166
imp 6167 89
all 6168
imp 6169 89
imp 6170 89
imp 6164 6171
imp 6172 89
imp 6173 6136
imp 4172 6174
imp 5090 6026
imp 1535 6176
all 6177
spec 6178 5 1434
spec 6175 1 6179
mp 948 6180 1434
mp 807 6181 1434
mp 5948 6158 6182
intro 6183
intro 6184
gen 6185
gen 6186
mp 6124 6129 6187
intro 6188
mp 6127 6128 6189
intro 6190
mp 5925 6120 6191
intro 6192
intro 6193
mp 5959 1434 1434
intro 6195
intro 6196
mp 5961 1434 6197
intro 6198
dne 6199
mp 5959 6194 6200
intro 6201
intro 6129
intro 6203
mp 5961 1434 6204
intro 6205
dne 6206
mp 5941 6202 6207
intro 6208
mp 5962 6209 1434
mp 6119 1434 6210
intro 6211
gen 6212
mp 5964 6094 6213
intro 6214
dne 6215
mp 5928 1434 6216
intro 6217
gen 6218
mp 5811 5903 6219
intro 6220
dne 6221
intro 6222
mp 5768 1434 1434
intro 6224
intro 6225
mp 5770 1434 6226
intro 6227
dne 6228
mp 5768 6223 6229
intro 6230
mp 5762 1434 1434
intro 6232
intro 6233
mp 5770 1434 6234
intro 6235
dne 6236
mp 5762 6231 6237
intro 6238
mp 5771 1434 1434
intro 6240
intro 6241
mp 5773 1434 6242
intro 6243
dne 6244
mp 5771 6239 6245
intro 6246
mp 326 1434 1434
intro 6248
intro 6249
mp 5773 1434 6250
intro 6251
dne 6252
mp 326 6247 6253
intro 6254
mp 5774 6255 1434
mp 5805 1434 6256
intro 6257
gen 6258
mp 5776 5792 6259
intro 6260
dne 6261
gen 6262
gen 6263
gen 6264
gen 6265
mp 791 5759 6266
intro 6267
= 169 127
imp 6269 89
all 6270
imp 6271 89
imp 774 5955
imp 6272 6273
all 6274
all 6275
imp 6276 89
all 6277
imp 6278 89
imp 361 6279
all 6280
= 25 17
imp 6282 89
all 6283
imp 6284 89
spec 6280 5 1434
spec 92 5 1434
mp 6285 6286 6287
intro 6288
= 169 636
imp 6290 89
all 6291
imp 6292 89
imp 6293 6273
all 6294
all 6295
imp 6296 89
all 6297
imp 6298 89
imp 501 6299
imp 6280 6300
all 6301
= 2 17
imp 6303 89
all 6304
imp 6305 89
imp 262 726
all 6307
all 6308
imp 6309 89
all 6310
imp 6311 89
imp 6306 6312
ind 6280
= 0 270
imp 6315 89
all 6316
imp 6317 89
imp 6318 89
imp 268 6319
imp 6320 89
imp 4710 6321
imp 262 6322
all 6323
all 6324
spec 6310 0 1434
= 169 17
imp 6327 89
all 6328
imp 6329 89
spec 181 5 1434
= 740 0
imp 6332 89
all 6333
imp 6334 89
imp 97 4180
imp 6335 6336
spec 4193 0 4194
spec 6337 5 6338
mp 262 6339 1434
spec 97 5 1434
mp 6306 6340 6341
mp 6330 6331 6342
intro 6343
dne 6344
intro 6345
intro 6346
gen 6347
gen 6348
mp 6325 6326 6349
intro 6350
intro 6351
mp 6313 6314 6352
mp 361 1434 1434
= 169 638
imp 6355 89
all 6356
imp 6357 89
imp 807 613
imp 6358 6359
all 6360
all 6361
imp 6362 89
all 6363
imp 6364 89
imp 4998 89
all 6366
imp 774 89
all 6368
imp 6369 89
= 798 270
imp 6371 89
all 6372
imp 6373 89
imp 6374 89
imp 268 6375
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
all 6380
spec 417 446 1434
spec 6381 127 6382
spec 6370 5 6383
imp 5067 6033
imp 852 6385
all 6386
all 6387
imp 6388 89
all 6389
imp 6390 89
* 636 446
s 6392
= 169 6393
imp 6394 89
all 6395
imp 6396 89
* 1 6393
+ 6398 17
= 5 6399
imp 6400 89
all 6401
imp 6402 89
imp 6403 89
imp 6397 6404
imp 6405 89
imp 6152 6033
imp 758 6407
all 6408
all 6409
imp 6410 89
imp 6406 6411
imp 6412 89
imp 6413 89
all 6414
= 313 446
imp 6416 89
all 6417
imp 6418 89
= 59 590
imp 6420 89
all 6421
imp 6422 89
imp 1445 6423
imp 326 6424
all 6425
* 638 590
s 6427
= 169 6428
imp 6429 89
all 6430
imp 6431 89
* 1 6428
+ 6433 17
= 5 6434
imp 6435 89
all 6436
imp 6437 89
imp 6438 89
imp 6432 6439
imp 6440 89
= 590 800
imp 6442 89
all 6443
imp 6444 89
imp 6445 89
imp 797 6446
imp 6447 89
= 112 800
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
imp 797 6453
imp 6454 89
imp 6448 6455
imp 948 6456
all 6457
all 6458
imp 6459 89
imp 6441 6460
imp 6461 89
imp 6462 89
all 6463
imp 6464 89
imp 1445 6465
imp 6426 6466
imp 6419 6467
= 313 590
imp 6469 89
all 6470
imp 6471 89
= 59 597
imp 6473 89
all 6474
imp 6475 89
imp 361 6476
imp 326 6477
all 6478
= 5 5586
imp 6480 89
all 6481
imp 6482 89
imp 6483 89
imp 5585 6484
imp 6485 89
= 597 5060
imp 6487 89
all 6488
imp 6489 89
imp 6490 89
imp 5058 6491
imp 6492 89
= 112 5060
imp 6494 89
all 6495
imp 6496 89
imp 6497 89
imp 5058 6498
imp 6499 89
imp 6493 6500
imp 589 6501
all 6502
all 6503
imp 6504 89
imp 6486 6505
imp 6506 89
imp 6507 89
all 6508
imp 6509 89
imp 5971 6510
imp 6479 6511
imp 6472 6512
all 6513
= 765 599
imp 6515 89
all 6516
imp 6517 89
imp 6518 89
imp 596 6519
imp 6520 89
imp 6521 613
imp 589 6522
all 6523
all 6524
imp 6525 89
imp 585 6526
imp 6527 89
imp 6528 89
all 6529
imp 6530 89
imp 361 6531
imp 578 6532
imp 571 6533
all 6534
all 6535
spec 629 5 1434
spec 6536 112 6537
spec 6514 17 6538
spec 6468 1 6539
mp 441 6540 1434
= 8 597
imp 6542 89
all 6543
imp 6544 89
imp 6545 6423
imp 326 6546
spec 6547 1 1434
mp 326 6548 1434
= 128 590
imp 6550 89
all 6551
imp 6552 89
= 25 446
imp 6554 89
all 6555
imp 6556 89
imp 5816 108
imp 6557 6558
spec 125 1 1434
spec 124 112 6560
spec 6559 446 6561
mp 445 6562 1434
mp 6553 6563 1434
mp 5971 6549 6564
intro 6565
intro 6566
gen 6567
mp 453 6541 6568
= 4164 127
imp 6570 89
all 6571
imp 6572 89
imp 4176 108
imp 5207 6574
spec 124 590 6560
spec 6575 112 6576
* 636 597
s 6578
= 7 6579
imp 6580 89
all 6581
imp 6582 89
* 1 6579
+ 6584 5
= 765 6585
imp 6586 89
all 6587
imp 6588 89
imp 6589 89
imp 6583 6590
imp 6591 89
= 8 765
imp 6593 89
all 6594
imp 6595 89
imp 6592 6596
= 8 798
imp 6598 89
all 6599
imp 6600 89
imp 807 6601
all 6602
= 8 1036
imp 6604 89
all 6605
imp 6606 89
imp 5574 6607
all 6608
all 6609
spec 634 590 1434
spec 6610 446 6611
spec 6603 17 6612
spec 6597 1 6613
mp 4998 6614 1434
mp 6545 6577 6615
mp 6573 6616 1434
mp 445 6569 6617
imp 5090 6455
imp 3569 6619
all 6620
all 6621
imp 6622 89
all 6623
imp 6624 89
spec 6623 1 1434
= 5 446
imp 6627 89
= 740 597
imp 6629 89
all 6630
imp 6631 89
= 590 5687
imp 6633 89
all 6634
imp 6635 89
imp 6636 89
imp 5686 6637
imp 6638 89
= 127 5687
imp 6640 89
all 6641
imp 6642 89
imp 6643 89
imp 5686 6644
imp 6645 89
imp 6639 6646
imp 6632 6647
= 446 5060
imp 6649 89
all 6650
imp 6651 89
imp 6652 89
imp 5058 6653
imp 6654 89
imp 6493 6655
imp 1116 6656
all 6657
spec 6658 5 1434
spec 6648 1 6659
mp 758 6660 1434
* 380 1036
s 6662
= 7 6663
imp 6664 89
all 6665
imp 6666 89
* 1 6663
+ 6668 5
= 1179 6669
imp 6670 89
all 6671
imp 6672 89
imp 6673 89
imp 6667 6674
imp 6675 89
imp 6676 6639
imp 6632 6677
imp 5114 6493
imp 1116 6679
all 6680
spec 6681 5 1434
spec 6678 1 6682
mp 758 6683 1434
mp 5067 6684 1434
mp 6152 6661 6685
intro 6686
spec 5210 446 5211
spec 5217 446 5218
mp 852 6689 1434
mp 3004 6688 6690
mp 6628 6691 1434
mp 758 6687 6692
mp 6033 1434 6693
intro 6694
* 6 765
s 6696
= 169 6697
imp 6698 89
all 6699
imp 6700 89
* 1 6697
+ 6702 17
= 127 6703
imp 6704 89
all 6705
imp 6706 89
imp 6707 89
imp 6701 6708
imp 6709 89
subst 3916 5 446 1434 3918
* 848 798
s 6712
= 7 6713
imp 6714 89
all 6715
imp 6716 89
* 1 6713
+ 6718 5
= 1036 6719
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
imp 6717 6724
imp 6725 89
* 1022 765
s 6727
= 7 6728
imp 6729 89
all 6730
imp 6731 89
* 1 6728
+ 6733 5
= 127 6734
imp 6735 89
all 6736
imp 6737 89
imp 6738 89
imp 6732 6739
imp 6740 89
= 637 6713
imp 6742 89
all 6743
imp 6744 89
+ 6718 127
= 1036 6746
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
imp 6745 6751
imp 6752 89
* 1022 1036
s 6754
= 1046 6755
imp 6756 89
all 6757
imp 6758 89
* 1 6755
+ 6760 446
= 1179 6761
imp 6762 89
all 6763
imp 6764 89
imp 6765 89
imp 6759 6766
imp 6767 89
= 7 6755
imp 6769 89
all 6770
imp 6771 89
+ 6760 5
= 1179 6773
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
imp 6772 6778
imp 6779 89
imp 6780 1604
imp 6768 6781
* 1222 1179
s 6783
= 169 6784
imp 6785 89
all 6786
imp 6787 89
* 1 6784
+ 6789 17
= 1084 6790
imp 6791 89
all 6792
imp 6793 89
imp 6794 89
imp 6788 6795
imp 6796 89
= 7 6784
imp 6798 89
all 6799
imp 6800 89
+ 6789 5
= 1084 6802
imp 6803 89
all 6804
imp 6805 89
imp 6806 89
imp 6801 6807
imp 6808 89
imp 6809 104
imp 6797 6810
all 6811
* 380 1084
s 6813
= 169 6814
imp 6815 89
all 6816
imp 6817 89
* 1 6814
+ 6819 17
= 1047 6820
imp 6821 89
all 6822
imp 6823 89
imp 6824 89
imp 6818 6825
imp 6826 89
= 7 6814
imp 6828 89
all 6829
imp 6830 89
+ 6819 5
= 1047 6832
imp 6833 89
all 6834
imp 6835 89
imp 6836 89
imp 6831 6837
imp 6838 89
imp 6839 104
imp 6827 6840
all 6841
all 6842
= 1076 540
imp 6844 89
all 6845
imp 6846 89
imp 6847 89
imp 538 6848
imp 6849 89
= 1076 692
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
imp 691 6855
imp 6856 89
imp 6857 104
imp 6850 6858
all 6859
all 6860
all 6861
spec 705 798 1434
spec 6862 765 6863
spec 6843 446 6864
spec 6812 112 6865
spec 6782 1 6866
mp 6753 6867 1434
mp 6726 6868 1434
subst 6741 112 1 6869 1434
intro 6870
* 6 1036
s 6872
= 169 6873
imp 6874 89
all 6875
imp 6876 89
* 1 6873
+ 6878 17
= 1179 6879
imp 6880 89
all 6881
imp 6882 89
imp 6883 89
imp 6877 6884
imp 6885 89
subst 3228 446 5 6711 3289
subst 6886 5 446 6887 1434
mp 6726 6871 6888
subst 6710 446 5 6711 6889
mp 6033 1434 6890
intro 6891
mp 6628 6695 6892
intro 6893
dne 6894
intro 6895
intro 6896
gen 6897
gen 6898
mp 6388 6626 6899
intro 6900
intro 6901
mp 6410 1434 1434
intro 6903
intro 6904
mp 6412 1434 6905
intro 6906
dne 6907
mp 6410 6902 6908
intro 6909
mp 6406 1434 1434
intro 6911
intro 6912
mp 6412 1434 6913
intro 6914
dne 6915
mp 6406 6910 6916
intro 6917
mp 6413 6918 1434
mp 6625 1434 6919
intro 6920
gen 6921
mp 6415 6618 6922
intro 6923
dne 6924
mp 6391 1434 6925
intro 6926
gen 6927
mp 6367 6384 6928
intro 6929
dne 6930
mp 6365 1434 6931
intro 6932
gen 6933
mp 6278 6354 6934
intro 6935
dne 6936
intro 6937
= 25 168
imp 6939 89
all 6940
imp 6941 89
imp 186 108
imp 6942 6943
spec 124 193 6560
spec 6944 17 6945
spec 102 1 1434
mp 102 6946 6947
mp 501 6948 1434
mp 361 6938 6949
intro 6950
intro 6951
gen 6952
mp 6302 6353 6953
mp 6281 6289 6954
intro 6955
intro 6956
intro 6957
gen 6958
gen 6959
gen 6960
gen 6961
mp 739 6268 6962
intro 6963
+ 548 5
= 6965 446
imp 6966 89
all 6967
imp 6968 89
imp 6969 89
imp 691 6970
imp 6971 89
+ 548 17
= 6973 446
imp 6974 89
all 6975
imp 6976 89
imp 6977 89
imp 538 6978
imp 6979 89
= 740 6393
imp 6981 89
all 6982
imp 6983 89
* 6393 1
+ 6985 112
= 6986 590
imp 6987 89
all 6988
imp 6989 89
imp 6990 89
imp 6984 6991
imp 6992 89
= 7 6393
imp 6994 89
all 6995
imp 6996 89
+ 6985 5
= 6998 590
imp 6999 89
all 7000
imp 7001 89
imp 7002 89
imp 6997 7003
imp 7004 89
imp 7005 2909
imp 6993 7006
* 6428 1
+ 7008 17
= 7009 597
imp 7010 89
all 7011
imp 7012 89
imp 7013 89
imp 6432 7014
imp 7015 89
= 7 6428
imp 7017 89
all 7018
imp 7019 89
+ 7008 5
= 7021 597
imp 7022 89
all 7023
imp 7024 89
imp 7025 89
imp 7020 7026
imp 7027 89
imp 7028 104
imp 7016 7029
all 7030
= 662 765
imp 7032 89
all 7033
imp 7034 89
imp 7035 89
imp 661 7036
imp 7037 89
= 386 765
imp 7039 89
all 7040
imp 7041 89
imp 7042 89
imp 384 7043
imp 7044 89
imp 7045 104
imp 7038 7046
all 7047
all 7048
spec 681 127 1434
spec 7049 263 7050
spec 7031 5 7051
spec 7007 1 7052
+ 6398 5
= 590 7054
imp 7055 89
all 7056
imp 7057 89
imp 7058 89
imp 6997 7059
imp 7060 89
imp 7061 7005
* 592 1
+ 7063 5
= 7064 597
imp 7065 89
all 7066
imp 7067 89
imp 7068 89
imp 596 7069
imp 7070 89
imp 606 7071
all 7072
= 765 270
imp 7074 89
all 7075
imp 7076 89
imp 7077 89
imp 268 7078
imp 7079 89
= 400 765
imp 7081 89
all 7082
imp 7083 89
imp 7084 89
imp 268 7085
imp 7086 89
imp 7080 7087
all 7088
all 7089
spec 686 127 1434
spec 7090 112 7091
spec 7073 17 7092
spec 7062 5 7093
mp 547 7094 1434
mp 6980 7053 7095
spec 7062 1 7093
mp 699 7097 1434
mp 6972 7096 7098
intro 7099
intro 7100
gen 7101
gen 7102
gen 7103
gen 7104
gen 7105
mp 706 6964 7106
intro 7107
mp 268 1434 1434
intro 7109
intro 7110
mp 276 1434 7111
intro 7112
dne 7113
mp 268 1434 7114
mp 274 1434 1434
intro 7116
intro 7117
mp 276 1434 7118
intro 7119
dne 7120
spec 6975 1 1434
* 506 5
+ 7123 17
= 7124 1
subst 3293 127 270 1434 3457
= 7124 42
= 548 539
spec 66 264 1434
spec 7128 1 7129
refl 400
law 7131
subst 7127 399 269 7130 7132
subst 7125 270 127 7126 7133
mp 401 7122 7134
intro 7135
mp 6977 1434 7136
intro 7137
gen 7138
mp 273 7121 7139
intro 7140
dne 7141
mp 404 7115 7142
intro 7143
intro 7144
gen 7145
gen 7146
gen 7147
gen 7148
mp 687 7108 7149
intro 7150
imp 648 89
all 7152
+ 643 17
= 644 7154
= 3432 6086
imp 7156 1478
spec 3441 17 3442
spec 7157 643 7158
+ 3800 127
= 7160 1
+ 3788 112
+ 3800 112
= 7162 7163
imp 361 2909
imp 121 7165
spec 214 5 1434
spec 7166 1 7167
= 740 638
imp 7169 89
all 7170
imp 7171 89
= 637 848
imp 7173 89
all 7174
imp 7175 89
+ 952 112
= 7177 590
+ 3788 127
= 7179 590
imp 7180 204
imp 7178 7181
imp 7176 7182
= 1046 1022
imp 7184 89
all 7185
imp 7186 89
+ 1120 127
= 7188 597
* 848 1
+ 7190 446
= 7191 597
imp 7192 204
imp 7189 7193
imp 7187 7194
all 7195
= 1722 1222
imp 7197 89
all 7198
imp 7199 89
+ 1539 446
= 7201 765
* 1022 1
+ 7203 17
= 7204 765
imp 7205 204
imp 7202 7206
imp 7200 7207
all 7208
all 7209
= 637 1187
imp 7211 89
all 7212
imp 7213 89
+ 1223 112
= 7215 798
* 1222 1
+ 7217 17
= 7218 798
imp 7219 204
imp 7216 7220
imp 7214 7221
all 7222
all 7223
all 7224
= 644 1036
= 647 1036
imp 7227 204
imp 7226 7228
imp 642 7229
all 7230
all 7231
all 7232
all 7233
spec 656 446 1434
spec 7234 127 7235
spec 7225 17 7236
spec 7210 112 7237
spec 7196 1 7238
spec 7183 5 7239
mp 7172 7240 1434
mp 648 7241 1434
mp 645 7242 1434
mp 108 7168 7243
= 1046 848
imp 7245 89
all 7246
imp 7247 89
= 7160 590
= 7162 590
imp 7250 361
imp 7249 7251
imp 7248 7252
= 1722 1022
imp 7254 89
all 7255
imp 7256 89
+ 1120 446
= 7258 597
+ 7190 127
= 7260 597
imp 7261 204
imp 7259 7262
imp 7257 7263
all 7264
= 1023 1222
imp 7266 89
all 7267
imp 7268 89
+ 1539 590
= 7270 765
imp 7271 7206
imp 7269 7272
all 7273
all 7274
spec 7225 112 7236
spec 7275 17 7276
spec 7265 5 7277
spec 7253 1 7278
mp 642 7279 1434
mp 645 7280 1434
mp 648 7281 1434
mp 204 7244 7282
subst 3916 5 1 7283 3918
subst 2910 1 5 7284 3060
refl 7154
law 7286
subst 7164 5 1 7285 7287
= 1 7177
refl 647
law 7290
subst 7289 647 446 1434 7291
subst 3277 647 7154 7288 7292
subst 7161 446 7154 7293 1434
mp 7155 7159 7294
mp 1477 1434 7295
intro 7296
gen 7297
mp 7153 1434 7298
intro 7299
dne 7300
mp 37 1434 7301
intro 7302
gen 7303
mp 665 1434 7304
intro 7305
dne 7306
intro 7307
mp 673 1434 1434
intro 7309
intro 7310
mp 675 1434 7311
intro 7312
dne 7313
mp 673 7308 7314
intro 7315
mp 384 1434 1434
intro 7317
intro 7318
mp 675 1434 7319
intro 7320
dne 7321
mp 384 7316 7322
intro 7323
mp 676 7324 1434
intro 7325
mp 666 1434 1434
intro 7327
intro 7328
mp 668 1434 7329
intro 7330
dne 7331
mp 666 7326 7332
intro 7333
mp 661 1434 1434
intro 7335
intro 7336
mp 668 1434 7337
intro 7338
dne 7339
mp 661 7334 7340
intro 7341
mp 669 7342 1434
intro 7343
intro 7344
gen 7345
gen 7346
gen 7347
gen 7348
mp 682 7151 7349
intro 7350
s 7160
+ 7352 1
= 7353 7160
imp 7354 89
all 7355
imp 7356 89
spec 181 644 1434
+ 7177 1
= 7359 7160
imp 7360 89
all 7361
imp 7362 89
= 7353 7177
imp 7364 89
all 7365
imp 7366 89
+ 4352 446
s 7368
+ 7369 1
* 848 17
+ 7371 127
= 7370 7372
imp 7373 89
all 7374
imp 7375 89
+ 7372 1
= 7377 5
imp 7378 89
all 7379
imp 7380 89
= 7370 5
imp 7382 89
all 7383
imp 7384 89
imp 7381 7385
imp 7376 7386
* 1022 127
+ 7388 590
s 7389
+ 7390 1
= 7391 17
imp 7392 89
all 7393
imp 7394 89
= 7391 5
imp 7396 89
all 7397
imp 7398 89
imp 108 7399
imp 7395 7400
all 7401
s 644
spec 125 7403 1434
spec 7402 647 7404
spec 7387 644 7405
+ 3800 638
+ 7407 1
= 7408 7177
imp 7409 89
all 7410
imp 7411 89
= 7353 7407
imp 7413 89
all 7414
imp 7415 89
+ 4352 848
= 7370 7417
imp 7418 89
all 7419
imp 7420 89
+ 7417 1
= 7422 5
imp 7423 89
all 7424
imp 7425 89
imp 7426 7385
imp 7421 7427
+ 643 636
spec 7402 7429 7404
spec 7428 647 7430
+ 3800 636
+ 7432 1
= 7433 7407
imp 7434 89
all 7435
imp 7436 89
= 7353 7432
imp 7438 89
all 7439
imp 7440 89
+ 4352 638
= 7370 7442
imp 7443 89
all 7444
imp 7445 89
+ 7442 1
= 7447 5
imp 7448 89
all 7449
imp 7450 89
imp 7451 7385
imp 7446 7452
+ 643 380
spec 7402 7454 7404
spec 7453 7429 7455
= 7403 7454
= 7352 1
imp 7458 7385
spec 110 7403 1434
spec 7459 7454 7460
= 1 7432
addS 643 112
law 7463
refl 7454
law 7465
subst 7462 7454 7403 7464 7466
mp 7457 7461 7467
mp 7441 7456 7468
+ 3800 1
= 7470 3800
imp 7471 89
all 7472
imp 7473 89
+ 4352 1
= 7475 4352
imp 7476 89
all 7477
imp 7478 89
+ 4352 5
= 7447 7480
imp 7481 89
all 7482
imp 7483 89
imp 1440 7484
imp 7479 7485
+ 7388 1
= 7487 7388
imp 7488 89
all 7489
imp 7490 89
+ 7388 17
+ 7492 1
+ 7388 5
= 7493 7494
imp 7495 89
all 7496
imp 7497 89
imp 108 7498
imp 7491 7499
all 7500
+ 5389 1
= 7502 112
imp 7503 89
all 7504
imp 7505 89
+ 5389 17
+ 7507 1
= 7508 135
imp 7509 89
all 7510
imp 7511 89
imp 108 7512
imp 7506 7513
all 7514
all 7515
spec 144 643 1434
spec 7516 643 7517
spec 7501 380 7518
spec 7486 636 7519
spec 92 643 1434
mp 7474 7520 7521
mp 642 7522 1434
mp 7437 7469 7523
mp 7416 7431 7524
+ 952 1
= 7526 7177
imp 7527 89
all 7528
imp 7529 89
= 7408 952
imp 7531 89
all 7532
imp 7533 89
= 7422 7371
imp 7535 89
all 7536
imp 7537 89
+ 7371 1
= 7539 5
imp 7540 89
all 7541
imp 7542 89
imp 7543 7426
imp 7538 7544
+ 7388 1022
+ 7546 1
= 7547 17
imp 7548 89
all 7549
imp 7550 89
= 7547 5
imp 7552 89
all 7553
imp 7554 89
imp 108 7555
imp 7551 7556
all 7557
spec 125 7429 1434
spec 7558 646 7559
spec 7545 647 7560
* 638 168
+ 7562 1
= 7563 952
imp 7564 89
all 7565
imp 7566 89
= 7408 7562
imp 7568 89
all 7569
imp 7570 89
* 848 380
= 7422 7572
imp 7573 89
all 7574
imp 7575 89
+ 7572 1
= 7577 5
imp 7578 89
all 7579
imp 7580 89
imp 7581 7426
imp 7576 7582
* 636 6
spec 7558 7584 7559
spec 7583 646 7585
= 7429 7584
= 7407 1
imp 7588 7426
spec 110 7429 1434
spec 7589 7584 7590
= 1 7562
mulS 636 5
law 7593
refl 7584
law 7595
subst 7592 7584 7429 7594 7596
mp 7587 7591 7597
mp 7571 7586 7598
= 7577 1120
imp 7600 89
all 7601
imp 7602 89
imp 4180 7603
imp 4351 7604
= 1023 1022
imp 7606 89
all 7607
imp 7608 89
* 1022 17
+ 7610 1
= 7611 1539
imp 7612 89
all 7613
imp 7614 89
imp 108 7615
imp 7609 7616
all 7617
= 2112 112
imp 7619 89
all 7620
imp 7621 89
* 1222 17
+ 7623 1
= 7624 148
imp 7625 89
all 7626
imp 7627 89
imp 108 7628
imp 7622 7629
all 7630
all 7631
spec 157 636 1434
spec 7632 636 7633
spec 7618 6 7634
spec 7605 1 7635
mp 4347 7636 4386
mp 186 7637 1434
mp 7567 7599 7638
mp 7534 7561 7639
= 647 647
spec 7528 17 1434
mp 7641 7642 7291
intro 7643
mp 7530 7640 7644
mp 7412 7525 7645
mp 7367 7406 7646
= 647 644
= 7177 1
imp 7649 7381
spec 110 647 1434
spec 7650 644 7651
= 1 7160
refl 644
law 7654
subst 7653 644 446 1434 7655
subst 7649 446 644 7656 1434
mp 7648 7652 7657
mp 7363 7647 7658
mp 7357 7358 7659
intro 7660
imp 204 89
spec 236 1 1434
spec 235 5 7663
mp 7662 7664 1434
mp 186 7661 7665
intro 7666
dne 7667
intro 7668
intro 7669
intro 7670
gen 7671
gen 7672
gen 7673
gen 7674
gen 7675
gen 7676
mp 657 7351 7677
intro 7678
+ 5 269
= 7680 127
spec 6555 269 1434
* 5 506
+ 17 7683
= 7684 1
= 25 42
spec 15 5 1434
spec 7686 269 7687
subst 7685 270 127 7126 7688
mp 7681 7682 7689
intro 7690
mp 6557 1434 7691
intro 7692
gen 7693
mp 273 7121 7694
intro 7695
dne 7696
intro 7697
gen 7698
gen 7699
gen 7700
gen 7701
mp 635 7679 7702
intro 7703
= 7 127
imp 7705 89
all 7706
imp 7707 89
* 6 446
s 7709
* 7710 1
* 6393 17
s 7712
= 7711 7713
imp 7714 89
all 7715
imp 7716 89
imp 7708 7717
all 7718
imp 7719 89
all 7720
imp 204 450
imp 326 7722
all 7723
* 6 590
s 7725
* 7726 1
* 4985 17
s 7728
= 7727 7729
imp 7730 89
all 7731
imp 7732 89
imp 501 7733
all 7734
imp 7735 89
all 7736
imp 7737 89
imp 7724 7738
imp 441 7739
spec 520 17 1434
spec 7740 5 7741
mp 571 7742 1434
mp 578 7743 1434
+ 6398 112
= 5 7745
imp 7746 89
all 7747
imp 7748 89
imp 7749 89
imp 6984 7750
imp 7751 89
imp 774 6033
imp 758 7753
all 7754
all 7755
imp 7756 89
imp 7752 7757
imp 7758 89
imp 7759 89
all 7760
imp 7761 89
s 7123
* 505 446
+ 7764 17
* 7763 7765
+ 446 7766
= 7767 540
imp 7768 89
all 7769
imp 7770 89
imp 7771 89
imp 538 7772
imp 7773 89
* 6428 112
s 7775
* 6427 597
+ 7777 127
* 7776 7778
+ 597 7779
= 7780 599
imp 7781 89
all 7782
imp 7783 89
imp 7784 89
imp 596 7785
imp 7786 89
imp 606 7787
imp 589 7788
all 7789
all 7790
imp 7791 89
imp 7774 7792
imp 7793 89
s 399
* 263 127
+ 7796 5
* 7795 7797
+ 127 7798
spec 7760 7799 1434
= 25 505
imp 7801 89
all 7802
imp 7803 89
imp 121 5216
spec 175 5 1434
spec 7805 263 7806
= 128 505
imp 7808 89
all 7809
imp 7810 89
= 25 127
imp 7812 89
all 7813
imp 7814 89
= 113 446
imp 7816 89
all 7817
imp 7818 89
imp 5816 121
imp 7819 7820
= 128 17
imp 7822 89
all 7823
imp 7824 89
imp 108 710
imp 7825 7826
all 7827
spec 125 5 1434
spec 7828 112 7829
spec 7821 263 7830
mp 7815 7831 1434
+ 4884 1
= 7833 505
imp 7834 89
all 7835
imp 7836 89
= 128 4884
imp 7838 89
all 7839
imp 7840 89
* 51 446
= 5812 7842
imp 7843 89
all 7844
imp 7845 89
+ 7842 1
= 7847 5
imp 7848 89
all 7849
imp 7850 89
imp 7851 5816
imp 7846 7852
= 1030 17
imp 7854 89
all 7855
imp 7856 89
imp 108 5823
imp 7857 7858
all 7859
spec 125 112 1434
spec 7860 4480 7861
spec 7853 263 7862
= 112 4480
imp 1604 5816
spec 110 112 1434
spec 7865 4480 7866
= 1 4884
spec 56 112 1434
refl 4480
law 7870
subst 7868 4480 112 7869 7871
mp 7864 7867 7872
mp 7841 7863 7873
= 128 127
imp 7875 89
all 7876
imp 7877 89
= 7847 643
imp 7879 89
all 7880
imp 7881 89
imp 5816 7882
imp 3927 7883
= 313 638
imp 7885 89
all 7886
imp 7887 89
+ 4067 1
= 7889 952
imp 7890 89
all 7891
imp 7892 89
imp 108 7893
imp 7888 7894
all 7895
= 7889 148
imp 7897 89
all 7898
imp 7899 89
imp 108 7900
imp 571 7901
all 7902
all 7903
spec 157 51 1434
spec 7904 168 7905
spec 7896 112 7906
spec 7884 112 7907
mp 3923 7908 3936
spec 92 112 1434
mp 7878 7909 7910
mp 7837 7874 7911
mp 7811 7832 7912
mp 7804 7807 7913
mp 538 1434 7914
* 1 7797
+ 7916 127
* 7917 264
+ 7918 5
= 7799 7919
spec 7769 7917 1434
s 548
* 7922 7765
+ 446 7923
* 1 7765
+ 7925 446
* 7926 506
+ 7927 17
= 7924 7928
s 6985
* 6392 590
+ 7931 5
* 7930 7932
+ 590 7933
* 1 7932
+ 7935 590
* 7936 6393
+ 7937 5
= 7934 7938
all 7939
s 7008
* 6427 17
+ 7942 5
* 7941 7943
+ 17 7944
* 1 7943
+ 7946 17
* 7947 6428
+ 7948 5
= 7945 7949
all 7950
all 7951
spec 533 263 1434
spec 7952 127 7953
spec 7940 5 7954
spec 7929 1 7955
mp 7920 7921 7956
intro 7957
mp 7771 7915 7958
intro 7959
mp 7774 1434 7960
= 7063 7779
imp 7962 89
all 7963
imp 7964 89
* 5549 1
= 7966 5
imp 7967 89
all 7968
imp 7969 89
+ 765 5
= 7971 5586
imp 7972 89
all 7973
imp 7974 89
imp 7975 89
imp 5585 7976
imp 7977 89
imp 7970 7978
imp 5593 7979
+ 7931 112
* 7713 7981
= 169 5595
imp 7983 89
all 7984
imp 7985 89
+ 5600 17
= 798 7987
imp 7988 89
all 7989
imp 7990 89
imp 7991 89
imp 7986 7992
imp 7993 89
* 5595 1
= 7995 5
imp 7996 89
all 7997
imp 7998 89
+ 798 5
= 8000 7987
imp 8001 89
all 8002
imp 8003 89
imp 8004 89
imp 7986 8005
imp 8006 89
imp 7999 8007
imp 7994 8008
all 8009
= 169 6160
imp 8011 89
all 8012
imp 8013 89
+ 6165 17
= 1036 8015
imp 8016 89
all 8017
imp 8018 89
imp 8019 89
imp 8014 8020
imp 8021 89
* 6160 1
= 8023 5
imp 8024 89
all 8025
imp 8026 89
+ 1036 5
= 8028 8015
imp 8029 89
all 8030
imp 8031 89
imp 8032 89
imp 8014 8033
imp 8034 89
imp 8027 8035
imp 8022 8036
all 8037
all 8038
= 1179 540
imp 8040 89
all 8041
imp 8042 89
imp 8043 89
imp 538 8044
imp 8045 89
+ 1179 5
= 8047 540
imp 8048 89
all 8049
imp 8050 89
imp 8051 89
imp 538 8052
imp 8053 89
imp 552 8054
imp 8046 8055
all 8056
all 8057
all 8058
spec 566 590 1434
spec 8059 446 8060
spec 8039 5 8061
spec 8010 1 8062
spec 7980 7982 8063
mp 606 8064 1434
= 7063 7776
imp 8066 89
all 8067
imp 8068 89
* 848 597
s 8070
* 8071 127
s 8072
= 7966 8073
imp 8074 89
all 8075
imp 8076 89
* 8073 5
= 7966 8078
imp 8079 89
all 8080
imp 8081 89
imp 8077 8082
= 7995 17
imp 8084 89
all 8085
imp 8086 89
= 7995 69
imp 8088 89
all 8089
imp 8090 89
imp 8087 8091
all 8092
spec 346 7710 1434
spec 8093 7713 8094
spec 8083 7981 8095
= 7 590
imp 8097 89
all 8098
imp 8099 89
* 6 597
s 8101
* 8102 1
= 8103 8073
imp 8104 89
all 8105
imp 8106 89
imp 8100 8107
spec 8108 5 1434
mp 589 8109 1434
mp 8069 8096 8110
mp 7965 8065 8111
intro 8112
intro 8113
gen 8114
gen 8115
mp 7791 7961 8116
intro 8117
mp 7794 7800 8118
intro 8119
mp 7762 1434 8120
intro 8121
gen 8122
mp 7721 7744 8123
intro 8124
dne 8125
intro 8126
intro 8127
intro 8128
gen 8129
gen 8130
gen 8131
gen 8132
mp 630 7704 8133
intro 8134
mp 538 1434 1434
intro 8136
intro 8137
mp 546 1434 8138
intro 8139
dne 8140
mp 538 1434 8141
mp 544 1434 1434
intro 8143
intro 8144
mp 546 1434 8145
intro 8146
dne 8147
+ 590 17
= 8149 7745
imp 8150 89
all 8151
imp 8152 89
= 6985 17
imp 8154 89
all 8155
+ 6433 127
= 2920 8157
imp 8158 89
all 8159
imp 8160 89
* 8 6393
+ 8162 112
= 8149 8163
spec 8159 8 1434
* 18 6428
+ 8166 127
= 6086 8167
* 5 6393
+ 8169 112
subst 3114 590 8170 1434 3223
* 17 6428
+ 8172 127
+ 8173 1
= 8174 8167
* 6428 5
= 1 8176
refl 6985
law 8178
subst 8177 6985 17 1434 8179
subst 3802 17 6985 8180 3810
+ 8173 8176
= 8182 1
* 127 446
* 1 8184
* 5 8184
+ 1630 112
+ 8186 8187
+ 5 8188
+ 3225 8189
+ 8185 8190
+ 1 8191
= 1 8167
= 8167 1
+ 8186 1630
+ 5 8195
+ 3225 8196
+ 8185 8197
+ 1 8198
+ 8199 112
* 446 590
* 5 8201
* 17 8201
+ 8203 1632
+ 17 8204
+ 2834 8205
+ 8202 8206
+ 5 8207
+ 8208 127
= 8209 1
+ 8198 112
+ 1 8211
+ 8207 127
+ 5 8213
= 8214 8
= 8213 1
+ 8197 112
+ 8185 8217
+ 8206 127
+ 8202 8219
+ 8202 1
= 8220 8221
= 8219 1
+ 8196 112
+ 3225 8224
+ 8205 127
+ 2834 8226
+ 2834 1
= 8227 8228
= 8226 1
+ 8195 112
+ 5 8231
+ 8204 127
+ 17 8233
= 8234 25
+ 8204 1
+ 1632 1
+ 8203 8237
= 8236 8238
* 590 597
* 112 8240
+ 8241 5
+ 8242 1
+ 8241 8
= 8243 8244
all 8245
spec 23 8186 1434
spec 8246 1630 8247
spec 8239 112 8248
refl 8232
law 8250
subst 8235 8231 8188 8249 8251
+ 8205 1
+ 17 8236
= 8253 8254
+ 112 8
= 159 8256
all 8257
spec 23 5 1434
spec 8258 8195 8259
spec 8255 112 8260
subst 8230 8232 8189 8252 8261
refl 8225
law 8263
subst 8229 8224 8189 8262 8264
+ 8206 1
+ 2834 8253
= 8266 8267
+ 2836 5
+ 8269 1
+ 2836 8
= 8270 8271
all 8272
spec 23 3225 1434
spec 8273 8196 8274
spec 8268 112 8275
subst 8223 8225 8190 8265 8276
refl 8218
law 8278
subst 8222 8217 8190 8277 8279
+ 8207 1
+ 8202 8266
= 8281 8282
* 17 8240
+ 8284 5
+ 8285 1
+ 8284 8
= 8286 8287
all 8288
spec 23 8185 1434
spec 8289 8197 8290
spec 8283 112 8291
subst 8216 8218 8191 8280 8292
refl 8212
law 8294
subst 8215 8211 8191 8293 8295
+ 8208 1
+ 5 8281
= 8297 8298
spec 23 1 1434
spec 22 8198 8300
spec 8299 112 8301
subst 8210 8212 8192 8296 8302
= 8167 3432
= 8166 1
+ 8184 446
+ 51 8306
* 13 8307
+ 5 17
+ 8201 590
+ 51 8310
* 8309 8311
= 8312 1
+ 8185 3225
+ 1 8314
+ 8315 8196
+ 8202 2834
+ 5 8317
+ 8318 8205
= 8319 1
+ 8314 8196
+ 1 8321
+ 8317 8205
+ 5 8323
= 8324 8
+ 8317 1
+ 8202 8228
= 8326 8327
spec 8289 3225 8290
spec 8328 8196 8329
refl 8322
law 8331
subst 8325 8321 8198 8330 8332
+ 8318 1
+ 5 8326
= 8334 8335
spec 22 8314 8300
spec 8336 8196 8337
subst 8320 8322 8199 8333 8338
* 1 8307
* 5 8307
+ 8340 8341
* 5 8311
* 17 8311
+ 8343 8344
= 8345 1
+ 8315 8341
+ 8318 8344
= 8348 8334
= 8344 1
* 5 51
* 5 8306
+ 8351 8352
* 17 51
* 17 8310
+ 8354 8355
= 8356 1
+ 5 8352
+ 17 8355
= 8359 25
+ 8201 1
* 17 8361
+ 8203 70
= 8362 8363
* 112 8
+ 148 335
= 8365 8366
all 8367
spec 74 5 1434
spec 8368 8184 8369
spec 8364 446 8370
refl 8358
law 8372
subst 8360 8352 8195 8371 8373
+ 1 8355
= 8356 8375
spec 53 5 1434
refl 8353
law 8378
subst 8376 8351 5 8377 8379
subst 8357 8358 8196 8374 8380
* 17 313
+ 8354 70
= 8382 8383
spec 8368 51 8369
spec 8384 8306 8385
subst 8350 8353 8196 8381 8386
refl 8347
law 8388
subst 8349 8341 8196 8387 8389
+ 1 8344
= 8345 8391
= 8343 1
* 1 8306
+ 52 8394
* 5 8310
+ 8351 8396
= 8397 1
+ 1 8394
+ 5 8396
= 8400 8
* 5 8361
+ 8202 59
= 8402 8403
spec 74 1 1434
spec 73 8184 8405
spec 8404 446 8406
refl 8399
law 8408
subst 8401 8394 8314 8407 8409
+ 1 8396
= 8397 8411
spec 53 1 1434
refl 8395
law 8414
subst 8412 52 1 8413 8415
subst 8398 8399 8315 8410 8416
* 5 313
+ 8351 59
= 8418 8419
spec 73 51 8405
spec 8420 8306 8421
subst 8393 8395 8315 8417 8422
refl 8342
law 8424
subst 8392 8340 8315 8423 8425
subst 8346 8347 8316 8390 8426
* 8309 1
+ 59 70
= 8428 8429
spec 80 1 1434
spec 79 5 8431
spec 8430 8307 8432
subst 8313 8342 8316 8427 8433
subst 8313 8316 8199 8339 8434
* 13 6393
* 8309 6428
= 8437 8428
= 6428 1
+ 8306 51
+ 8310 51
= 8441 1
+ 51 446
+ 8184 8443
+ 8201 313
+ 51 8361
= 8445 8446
+ 8240 8
+ 8240 1
+ 5 8449
= 8448 8450
all 8451
spec 34 8184 1434
spec 8452 51 8453
spec 8447 446 8454
+ 446 51
+ 8184 8456
+ 590 51
+ 8201 8458
= 8459 8361
+ 1 590
= 1030 8461
spec 15 446 1434
spec 8462 51 8463
refl 8457
law 8465
subst 8460 8456 8443 8464 8466
+ 8310 1
+ 8201 1030
= 8468 8469
+ 8240 5
+ 8471 1
= 8472 8448
all 8473
spec 23 8184 1434
spec 8474 446 8475
spec 8470 51 8476
subst 8442 8457 8444 8467 8477
subst 8442 8444 8307 8455 8478
s 8306
= 1 8441
+ 8306 0
s 8482
+ 8310 0
s 8484
= 8485 193
add0 8306
law 8487
refl 8483
law 8489
subst 8486 8482 8306 8488 8490
addS 8306 0
law 8492
subst 8442 8483 8480 8491 8493
refl 8440
law 8495
subst 8481 8440 8480 8494 8496
= 6428 193
= 6427 1
+ 51 127
* 8500 446
* 8443 590
= 8502 1
+ 446 8184
spec 8462 8184 8463
+ 7842 8184
* 51 590
+ 8507 8201
+ 1 8201
= 8508 8509
spec 56 446 1434
refl 8506
law 8512
subst 8510 7842 446 8511 8513
* 8443 1
* 446 1
+ 55 8516
= 8515 8517
+ 51 5
* 8519 1
+ 55 59
= 8520 8521
all 8522
spec 80 51 1434
spec 8523 127 8524
spec 8518 446 8525
subst 8503 8506 8504 8514 8526
subst 8503 8504 8306 8505 8527
= 6427 1623
= 638 1
+ 127 51
= 5812 3437
spec 15 127 1434
spec 8532 51 8533
= 1 8456
= 8456 1
+ 127 0
s 8537
+ 446 0
s 8539
= 8540 193
add0 127
law 8542
refl 8538
law 8544
subst 8541 8537 127 8543 8545
addS 127 0
law 8547
subst 8536 8538 636 8546 8548
refl 8531
law 8550
subst 8535 8531 636 8549 8551
subst 8530 8531 8500 8534 8552
refl 6392
law 8554
subst 8529 636 8500 8553 8555
subst 8499 8501 8306 8528 8556
refl 6393
law 8558
subst 8498 6392 8306 8557 8559
subst 8439 8480 8440 8497 8560
subst 8439 8440 8307 8479 8561
refl 8436
law 8563
subst 8438 6393 8307 8562 8564
= 8166 6433
spec 7686 1 7687
refl 8162
law 8568
subst 8566 8 13 8567 8569
subst 8305 8436 8308 8565 8570
subst 8305 8308 8199 8435 8571
refl 8163
law 8573
subst 8304 8162 8199 8572 8574
subst 8194 8200 8192 8303 8575
subst 8193 8163 8192 8576 8574
+ 8189 8315
+ 1632 127
+ 8203 8579
+ 17 8580
+ 8581 8318
= 8582 1
+ 3225 8188
+ 8185 8584
+ 1 8585
+ 5 8586
+ 2834 8580
+ 8202 8588
+ 5 8589
+ 17 8590
= 8591 1
+ 5 8585
+ 1 8593
+ 17 8589
+ 5 8595
= 8596 8
= 8595 1
+ 5 8584
+ 8185 8599
+ 17 8588
+ 8202 8601
= 8602 8221
+ 17 8228
+ 2834 25
= 8604 8605
+ 5 113
= 8256 8607
all 8608
spec 34 5 1434
spec 8609 3225 8610
spec 8606 8188 8611
refl 8600
law 8613
subst 8603 8599 8190 8612 8614
+ 17 8221
+ 8202 25
= 8616 8617
spec 8609 8185 8610
spec 8618 8584 8619
subst 8598 8600 8191 8615 8620
refl 8594
law 8622
subst 8597 8593 8191 8621 8623
spec 8609 1 8610
spec 32 8585 8625
subst 8592 8594 8192 8624 8626
+ 8188 8315
+ 5 8628
+ 8580 8318
+ 17 8630
= 8631 25
= 8630 1
+ 3225 8187
+ 8185 8634
+ 1 8635
+ 8186 8636
+ 2834 8579
+ 8202 8638
+ 5 8639
+ 8203 8640
= 8641 1
+ 8186 8635
+ 1 8643
+ 8203 8639
+ 5 8645
= 8646 8
= 8645 1
+ 8186 8634
+ 8185 8649
+ 8203 8638
+ 8202 8651
= 8652 8221
+ 8203 8228
+ 8203 1
+ 2834 8655
= 8654 8656
+ 8241 1
+ 5 8658
= 8244 8659
all 8660
spec 34 8186 1434
spec 8661 3225 8662
spec 8657 8187 8663
refl 8650
law 8665
subst 8653 8649 8584 8664 8666
+ 8203 8221
+ 8202 8655
= 8668 8669
spec 8661 8185 8662
spec 8670 8634 8671
subst 8648 8650 8585 8667 8672
refl 8644
law 8674
subst 8647 8643 8585 8673 8675
+ 8203 8
+ 5 8655
= 8677 8678
spec 8661 1 8662
spec 8679 8635 8680
subst 8642 8644 8586 8676 8681
+ 8187 8315
+ 8186 8683
+ 8579 8318
+ 8203 8685
= 8686 8655
= 8685 1
+ 3225 112
+ 8185 8689
+ 1 8690
+ 1630 8691
+ 2834 127
+ 8202 8693
+ 5 8694
+ 1632 8695
= 8696 1
+ 1630 8690
+ 1 8698
+ 1632 8694
+ 5 8700
= 8701 8
= 8700 1
+ 1630 8689
+ 8185 8704
+ 1632 8693
+ 8202 8706
= 8707 8221
+ 1632 8228
+ 2834 8237
= 8709 8710
* 112 597
+ 8712 8
+ 8712 1
+ 5 8714
= 8713 8715
all 8716
spec 34 1630 1434
spec 8717 3225 8718
spec 8711 112 8719
refl 8705
law 8721
subst 8708 8704 8634 8720 8722
+ 1632 8221
+ 8202 8237
= 8724 8725
spec 8717 8185 8718
spec 8726 8689 8727
subst 8703 8705 8635 8723 8728
refl 8699
law 8730
subst 8702 8698 8635 8729 8731
+ 1632 8
+ 5 8237
= 8733 8734
spec 8717 1 8718
spec 8735 8690 8736
subst 8697 8699 8636 8732 8737
+ 112 8315
+ 1630 8739
+ 127 8318
+ 1632 8741
= 8742 8237
= 8741 1
+ 112 8314
+ 1 8745
+ 127 8317
+ 5 8747
= 8748 8
= 8747 1
+ 112 3225
+ 8185 8751
+ 127 2834
+ 8202 8753
= 8754 8221
= 128 3432
spec 15 112 1434
spec 8756 3225 8757
refl 8752
law 8759
subst 8755 8751 8689 8758 8760
+ 127 8221
+ 8202 128
= 8762 8763
+ 446 8
+ 5 5812
= 8765 8766
all 8767
spec 34 112 1434
spec 8768 8185 8769
spec 8764 3225 8770
subst 8750 8752 8690 8761 8771
refl 8746
law 8773
subst 8749 8745 8690 8772 8774
+ 127 8
+ 5 128
= 8776 8777
spec 8768 1 8769
spec 8778 8314 8779
subst 8744 8746 8691 8775 8780
refl 8740
law 8782
subst 8743 8739 8691 8781 8783
+ 8579 1
+ 1632 128
= 8785 8786
+ 8712 5
+ 8788 1
= 8789 8713
all 8790
spec 23 1630 1434
spec 8791 112 8792
spec 8787 8315 8793
subst 8688 8740 8692 8784 8794
subst 8688 8692 8636 8738 8795
refl 8684
law 8797
subst 8687 8683 8636 8796 8798
+ 8580 1
+ 8203 8785
= 8800 8801
spec 8246 8187 8247
spec 8802 8315 8803
subst 8633 8684 8637 8799 8804
subst 8633 8637 8586 8682 8805
refl 8629
law 8807
subst 8632 8628 8586 8806 8808
+ 8581 1
+ 17 8800
= 8810 8811
spec 8258 8188 8259
spec 8812 8315 8813
subst 8583 8629 8587 8809 8814
subst 8583 8587 8192 8627 8815
+ 8189 6985
+ 8581 8176
= 8818 8810
= 8176 1
* 8307 1
* 8311 5
= 8822 1
* 8306 1
+ 55 8824
* 8310 5
+ 244 8826
= 8827 1
+ 1 8824
+ 5 8826
= 8830 8
= 8826 1
* 8184 1
+ 8833 8516
* 8201 5
+ 8835 2842
= 8836 1
+ 8185 8516
+ 8202 2842
= 8839 8221
spec 1624 1 1625
refl 8838
law 8842
subst 8840 8516 3225 8841 8843
+ 1 2842
= 8836 8845
= 8835 1
* 127 3225
* 446 2834
= 8849 1
* 1 127
* 8851 446
* 1630 1
* 5 8516
= 8853 8854
spec 86 1 1434
spec 85 127 8856
spec 8855 446 8857
* 127 1
* 8859 446
* 1643 590
= 8861 1623
= 8516 3225
spec 66 127 1434
spec 8863 1 8864
refl 8860
law 8866
subst 8862 8859 8851 8865 8867
= 1 8861
* 1643 1
* 446 59
= 8870 8871
* 2842 1
* 590 59
= 8873 8874
all 8875
spec 86 127 1434
spec 8876 1 8877
spec 8872 446 8878
subst 8869 8860 8848 8879 8867
subst 8850 8860 8852 8868 8880
subst 8850 8852 8185 8858 8881
* 127 8516
* 446 2842
= 8884 8516
refl 8883
law 8886
subst 8885 8516 3225 8841 8887
* 8201 1
* 446 1596
= 8889 8890
spec 8876 446 8877
spec 8891 1 8892
subst 8847 8883 8848 8888 8893
subst 8847 8848 8185 8882 8894
refl 8834
law 8896
subst 8846 8833 8185 8895 8897
subst 8837 8838 8314 8844 8898
* 8310 1
+ 8889 1596
= 8900 8901
* 8471 1
* 8240 1
+ 8904 59
= 8903 8905
all 8906
spec 80 8184 1434
spec 8907 446 8908
spec 8902 1 8909
subst 8832 8834 8314 8899 8910
refl 8829
law 8912
subst 8831 8824 8314 8911 8913
+ 1 8826
= 8827 8915
spec 56 1 1434
refl 8825
law 8918
subst 8916 55 1 8917 8919
subst 8828 8829 8315 8914 8920
* 8311 1
+ 55 8900
= 8922 8923
spec 8523 8306 8524
spec 8924 1 8925
subst 8823 8825 8315 8921 8926
= 8176 64
subst 8928 6393 8307 8562 8179
subst 8820 8821 8315 8927 8929
refl 8817
law 8931
subst 8819 6985 8315 8930 8932
+ 1 8176
= 8182 8934
= 8173 1
= 8173 3432
= 8172 1
= 8172 70
refl 8169
law 8940
subst 8939 6393 8307 8562 8941
subst 8938 8341 8196 8387 8942
refl 8170
law 8944
subst 8937 8169 8196 8943 8945
subst 8936 8224 8189 8262 8946
+ 8170 6985
refl 8948
law 8949
subst 8935 8170 8189 8947 8950
subst 8183 8817 8578 8933 8951
subst 8183 8578 8192 8816 8952
subst 8183 8192 8163 8577 8953
subst 8175 6985 17 8181 8954
subst 8168 8170 590 8171 8955
mp 8164 8165 8956
intro 8957
mp 8161 1434 8958
intro 8959
gen 8960
mp 8156 1434 8961
intro 8962
dne 8963
mp 8153 1434 8964
intro 8965
gen 8966
mp 543 8148 8967
intro 8968
dne 8969
mp 557 8142 8970
intro 8971
intro 8972
intro 8973
gen 8974
gen 8975
gen 8976
gen 8977
gen 8978
mp 567 8135 8979
intro 8980
+ 3105 17
* 741 8982
+ 112 8983
= 8984 1
* 5 112
* 1 8986
* 1 1615
* 112 112
* 17 8989
* 1 8990
+ 17 1615
+ 5 8992
+ 8991 8993
+ 8988 8994
+ 8987 8995
+ 64 8996
* 5 8982
+ 8998 112
* 8999 636
+ 9000 17
= 1 9001
= 9001 1
+ 8991 8992
+ 8988 9004
+ 8987 9005
+ 64 9006
+ 9007 5
* 17 127
* 5 9009
* 112 127
* 5 9011
* 127 127
* 112 9013
* 5 9014
+ 112 9011
+ 9015 9016
+ 9012 9017
+ 9010 9018
+ 1613 9019
+ 9020 17
= 9021 1
+ 9006 5
+ 64 9023
+ 9019 17
+ 1613 9025
+ 1613 1
= 9026 9027
= 9025 1
+ 9005 5
+ 8987 9030
+ 9018 17
+ 9010 9032
+ 9010 1
= 9033 9034
= 9032 1
+ 9004 5
+ 8988 9037
+ 9017 17
+ 9012 9039
+ 9012 1
= 9040 9041
= 9039 1
+ 8992 5
+ 8991 9044
+ 9016 17
+ 9015 9046
+ 9015 1
= 9047 9048
= 9046 1
+ 5 1615
+ 17 9051
+ 112 25
+ 17 113
= 9053 9054
all 8778
spec 34 17 1434
spec 9056 5 9057
spec 9055 1615 9058
+ 1615 5
+ 17 9060
+ 9011 17
+ 112 9062
= 9063 113
+ 9011 1
+ 1 9011
= 9065 9066
spec 15 1615 1434
spec 9067 5 9068
refl 9061
law 9070
subst 9064 9060 9051 9069 9071
+ 9016 1
+ 112 9065
= 9073 9074
+ 5891 1
= 9076 8776
all 9077
spec 23 17 1434
spec 9078 1615 9079
spec 9075 5 9080
subst 9050 9061 9052 9072 9081
subst 9050 9052 8993 9059 9082
refl 9045
law 9084
subst 9049 9044 8993 9083 9085
+ 9017 1
+ 9015 9073
= 9087 9088
* 446 446
* 127 9090
* 17 9091
+ 9092 5
+ 9093 1
+ 9092 8
= 9094 9095
all 9096
spec 23 8991 1434
spec 9097 8992 9098
spec 9089 5 9099
subst 9043 9045 8994 9086 9100
refl 9038
law 9102
subst 9042 9037 8994 9101 9103
+ 9018 1
+ 9012 9087
= 9105 9106
* 17 8184
+ 9108 5
+ 9109 1
+ 9108 8
= 9110 9111
all 9112
spec 23 8988 1434
spec 9113 9004 9114
spec 9107 5 9115
subst 9036 9038 8995 9104 9116
refl 9031
law 9118
subst 9035 9030 8995 9117 9119
+ 9019 1
+ 9010 9105
= 9121 9122
* 112 446
* 17 9124
+ 9125 5
+ 9126 1
+ 9125 8
= 9127 9128
all 9129
spec 23 8987 1434
spec 9130 9005 9131
spec 9123 5 9132
subst 9029 9031 8996 9120 9133
refl 9024
law 9135
subst 9028 9023 8996 9134 9136
+ 9020 1
+ 1613 9121
= 9138 9139
+ 9060 1
+ 1615 8
= 9141 9142
all 9143
spec 23 64 1434
spec 9144 9006 9145
spec 9140 5 9146
subst 9022 9024 8997 9137 9147
= 9001 42
= 9000 1
+ 8988 17
+ 64 9151
+ 51 112
* 9152 9153
+ 9012 112
+ 1613 9155
* 9156 8500
= 9157 1
+ 64 8987
+ 9159 9005
+ 1613 9010
+ 9161 1
+ 1613 9034
= 9162 9163
spec 9144 8987 9145
spec 9164 9005 9165
* 64 9153
* 9151 9153
+ 9167 9168
* 1613 8500
* 9155 8500
+ 9170 9171
= 9172 1
+ 9159 9168
+ 9161 9171
= 9175 9162
= 9171 1
+ 8988 8991
+ 9178 8992
+ 9012 9015
+ 9180 1
+ 9012 9048
= 9181 9182
spec 9113 8991 9114
spec 9183 8992 9184
* 8988 9153
* 17 9153
+ 9186 9187
* 9012 8500
* 112 8500
+ 9189 9190
= 9191 1
+ 9178 9187
+ 9180 9190
= 9194 9181
= 9190 1
+ 8354 1615
* 112 51
+ 9198 9011
= 9199 9066
spec 53 17 1434
refl 9197
law 9202
subst 9200 8354 17 9201 9203
* 112 313
+ 9198 335
= 9205 9206
* 127 8
* 127 5
+ 9209 8859
= 9208 9210
all 9211
spec 74 17 1434
spec 9212 51 9213
spec 9207 112 9214
subst 9196 9197 8992 9204 9215
refl 9193
law 9217
subst 9195 9187 8992 9216 9218
+ 1 9190
= 9191 9220
= 9189 1
* 8988 51
* 8988 112
+ 9223 9224
* 9012 51
* 9012 127
+ 9226 9227
= 9228 1
+ 8988 9224
+ 9012 9227
= 9231 9041
= 9227 1
* 1615 112
* 1 9234
* 9011 127
* 5 9236
= 9237 59
* 9011 1
* 112 8859
= 9239 9240
* 9209 1
* 127 59
= 9242 9243
all 9244
spec 86 17 1434
spec 9245 112 9246
spec 9241 112 9247
refl 9235
law 9249
subst 9238 9234 8990 9248 9250
* 9012 1
* 5 9239
= 9252 9253
spec 85 1615 8856
spec 9254 112 9255
subst 9233 9235 8991 9251 9256
refl 9230
law 9258
subst 9232 9224 8991 9257 9259
+ 1 9227
= 9228 9261
spec 53 8988 1434
refl 9225
law 9264
subst 9262 9223 8988 9263 9265
subst 9229 9230 9178 9260 9266
* 9012 313
+ 9226 9252
= 9268 9269
* 9108 8
* 9108 5
* 9108 1
+ 9272 9273
= 9271 9274
all 9275
spec 74 8988 1434
spec 9276 51 9277
spec 9270 112 9278
subst 9222 9225 9178 9267 9279
refl 9188
law 9281
subst 9221 9186 9178 9280 9282
subst 9192 9193 9179 9219 9283
* 9155 1
+ 9252 335
= 9285 9286
* 9109 1
+ 9273 59
= 9288 9289
all 9290
spec 80 8988 1434
spec 9291 17 9292
spec 9287 9153 9293
subst 9177 9188 9179 9284 9294
subst 9177 9179 9005 9185 9295
refl 9174
law 9297
subst 9176 9168 9005 9296 9298
+ 1 9171
= 9172 9300
= 9170 1
* 64 51
* 64 112
+ 9303 9304
* 1613 51
* 1613 127
+ 9306 9307
= 9308 1
+ 64 9304
+ 1613 9307
= 9311 9027
* 1613 1
* 5 70
= 9313 9314
spec 85 5 8856
spec 9315 112 9316
refl 9310
law 9318
subst 9312 9304 8987 9317 9319
+ 1 9307
= 9308 9321
spec 53 64 1434
refl 9305
law 9324
subst 9322 9303 64 9323 9325
subst 9309 9310 9159 9320 9326
* 1613 313
+ 9306 9313
= 9328 9329
* 1615 8
* 1615 5
+ 9332 1679
= 9331 9333
all 9334
spec 74 64 1434
spec 9335 51 9336
spec 9330 112 9337
subst 9302 9305 9159 9327 9338
refl 9169
law 9340
subst 9301 9167 9159 9339 9341
subst 9173 9174 9160 9299 9342
* 9156 1
+ 9313 9285
= 9344 9345
* 9060 1
+ 1679 59
= 9347 9348
all 9349
spec 80 64 1434
spec 9350 9151 9351
spec 9346 9153 9352
subst 9158 9169 9160 9343 9353
subst 9158 9160 9007 9166 9354
* 9152 380
* 9156 636
= 9357 9344
= 636 1
+ 112 51
spec 8756 51 8757
= 1 8531
= 8531 1
+ 112 0
s 9364
= 8538 193
add0 112
law 9367
refl 9365
law 9369
subst 9366 9364 112 9368 9370
addS 112 0
law 9372
subst 9363 9365 380 9371 9373
refl 9360
law 9375
subst 9362 9360 380 9374 9376
subst 9359 9360 9153 9361 9377
refl 9356
law 9379
subst 9358 380 9153 9378 9380
* 1 636
= 9000 9382
= 8999 1
+ 64 8988
+ 9385 17
+ 1613 9012
+ 9387 1
+ 1613 9041
= 9388 9389
spec 9144 8988 9145
spec 9390 17 9391
= 8999 6086
= 8998 1
* 1 9051
* 5 25
+ 1613 59
= 9396 9397
spec 73 5 8405
spec 9398 1615 9399
= 8998 59
= 8982 1
= 8982 42
= 8859 8851
spec 66 112 1434
spec 9404 17 9405
refl 523
law 9407
subst 9403 430 1615 9406 9408
subst 9402 9060 9051 9069 9409
refl 526
law 9411
subst 9401 523 9051 9410 9412
subst 9394 9395 9385 9400 9413
refl 527
law 9415
subst 9393 526 9385 9414 9416
subst 9384 9386 9152 9392 9417
refl 528
law 9419
subst 9383 527 9152 9418 9420
subst 9150 9356 9154 9381 9421
subst 9150 9154 9007 9355 9422
refl 529
law 9424
subst 9149 528 9007 9423 9425
subst 9003 9008 8997 9148 9426
subst 9002 529 8997 9427 9425
+ 8991 9051
+ 8988 9429
+ 8987 9430
+ 64 9431
+ 17 9432
+ 17 9011
+ 9015 9434
+ 9012 9435
+ 9010 9436
+ 1613 9437
+ 112 9438
= 9439 1
+ 17 9431
+ 64 9441
+ 112 9437
+ 1613 9443
= 9444 9027
= 9443 1
+ 17 9430
+ 8987 9447
+ 112 9436
+ 9010 9449
= 9450 9034
= 9449 1
+ 17 9429
+ 8988 9453
+ 112 9435
+ 9012 9455
= 9456 9041
= 9455 1
+ 8991 9052
+ 112 9434
+ 9015 9460
= 9461 9048
refl 9459
law 9463
subst 9462 9052 8993 9059 9464
+ 112 9048
+ 9015 113
= 9466 9467
spec 9056 8991 9057
spec 9468 9051 9469
subst 9458 9459 8994 9465 9470
refl 9454
law 9472
subst 9457 9453 8994 9471 9473
+ 112 9041
+ 9012 113
= 9475 9476
spec 9056 8988 9057
spec 9477 9429 9478
subst 9452 9454 8995 9474 9479
refl 9448
law 9481
subst 9451 9447 8995 9480 9482
+ 112 9034
+ 9010 113
= 9484 9485
spec 9056 8987 9057
spec 9486 9430 9487
subst 9446 9448 8996 9483 9488
refl 9442
law 9490
subst 9445 9441 8996 9489 9491
+ 112 9027
+ 1613 113
= 9493 9494
spec 9056 64 9057
spec 9495 9431 9496
subst 9440 9442 8997 9492 9497
= 8984 113
= 8983 1
+ 1 1647
+ 51 9501
* 9502 9051
* 5 127
+ 5 9504
+ 51 9505
* 9506 9434
= 9507 1
+ 8987 9178
+ 64 9509
+ 9051 9510
+ 9010 9180
+ 1613 9512
+ 9434 9513
= 9514 1
+ 8991 1615
+ 8988 9516
+ 8987 9517
+ 64 9518
+ 5 9519
+ 9015 9011
+ 9012 9521
+ 9010 9522
+ 1613 9523
+ 17 9524
= 9525 1
+ 5 9518
+ 64 9527
+ 17 9523
+ 1613 9529
= 9530 9027
= 9529 1
+ 5 9517
+ 8987 9533
+ 17 9522
+ 9010 9535
= 9536 9034
= 9535 1
+ 5 9516
+ 8988 9539
+ 17 9521
+ 9012 9541
= 9542 9041
+ 17 9048
+ 9015 25
= 9544 9545
spec 8609 8991 8610
spec 9546 1615 9547
refl 9540
law 9549
subst 9543 9539 9429 9548 9550
+ 17 9041
+ 9012 25
= 9552 9553
spec 8609 8988 8610
spec 9554 9516 9555
subst 9538 9540 9430 9551 9556
refl 9534
law 9558
subst 9537 9533 9430 9557 9559
+ 17 9034
+ 9010 25
= 9561 9562
spec 8609 8987 8610
spec 9563 9517 9564
subst 9532 9534 9431 9560 9565
refl 9528
law 9567
subst 9531 9527 9431 9566 9568
+ 17 9027
+ 1613 25
= 9570 9571
spec 8609 64 8610
spec 9572 9518 9573
subst 9526 9528 9432 9569 9574
+ 1615 9510
+ 5 9576
+ 9011 9513
+ 17 9578
= 9579 25
= 9578 1
+ 1615 9509
+ 64 9582
+ 9011 9512
+ 1613 9584
= 9585 9027
= 9584 1
+ 1615 9178
+ 8987 9588
+ 9011 9180
+ 9010 9590
= 9591 9034
= 9590 1
+ 1615 8991
+ 8988 9594
+ 9011 9015
+ 9012 9596
= 9597 9041
spec 9067 8991 9068
refl 9595
law 9600
subst 9598 9594 9516 9599 9601
+ 9011 9041
+ 9012 9065
= 9603 9604
+ 8184 8
+ 8184 1
+ 5 9607
= 9606 9608
all 9609
spec 34 1615 1434
spec 9610 8988 9611
spec 9605 8991 9612
subst 9593 9595 9517 9602 9613
refl 9589
law 9615
subst 9592 9588 9517 9614 9616
+ 9011 9034
+ 9010 9065
= 9618 9619
spec 9610 8987 9611
spec 9620 9178 9621
subst 9587 9589 9518 9617 9622
refl 9583
law 9624
subst 9586 9582 9518 9623 9625
+ 9011 9027
+ 1613 9065
= 9627 9628
spec 9610 64 9611
spec 9629 9509 9630
subst 9581 9583 9519 9626 9631
refl 9577
law 9633
subst 9580 9576 9519 9632 9634
+ 9434 1
+ 17 9065
= 9636 9637
spec 8258 1615 8259
spec 9638 9510 9639
subst 9515 9577 9520 9635 9640
subst 9515 9520 9432 9575 9641
* 51 9051
* 9501 9051
+ 9643 9644
* 51 9434
* 9505 9434
+ 9646 9647
= 9648 1
+ 9051 9644
+ 9434 9647
= 9651 9636
= 9647 1
+ 8987 8991
+ 9385 9654
+ 9010 9015
+ 9387 9656
= 9657 1
+ 8988 9654
+ 64 9659
+ 9012 9656
+ 1613 9661
= 9662 9027
+ 9012 9034
+ 9010 9041
= 9664 9665
+ 9108 1
+ 5 9667
= 9111 9668
all 9669
spec 34 8988 1434
spec 9670 8987 9671
spec 9666 8991 9672
refl 9660
law 9674
subst 9663 9659 9509 9673 9675
spec 9390 9654 9391
subst 9658 9660 9510 9676 9677
* 1647 9051
+ 9395 9679
* 5 9434
* 9504 9434
+ 9681 9682
= 9683 1
+ 9385 9679
+ 9387 9682
= 9686 9388
= 9682 1
* 1647 5
* 1647 1615
+ 9689 9690
* 9504 17
* 9504 9011
+ 9692 9693
= 9694 1
+ 8987 9690
+ 9010 9693
= 9697 9034
= 9693 1
* 112 1615
* 1 9700
* 127 9011
* 5 9702
= 9703 59
= 9702 1
* 430 112
* 3105 127
= 9707 8851
refl 9706
law 9709
subst 9708 430 1615 9406 9710
= 1 9707
* 3105 1
* 127 335
= 9713 9714
all 8872
spec 86 112 1434
spec 9716 17 9717
spec 9715 112 9718
subst 9712 9706 9700 9719 9710
subst 9705 9706 9234 9711 9720
subst 9705 9234 8990 9248 9721
refl 9701
law 9723
subst 9704 9700 8990 9722 9724
* 9504 1
* 5 8859
= 9726 9727
spec 85 112 8856
spec 9728 1615 9729
subst 9699 9701 8991 9725 9730
refl 9696
law 9732
subst 9698 9690 8991 9731 9733
+ 1 9693
= 9694 9735
= 9692 1
* 1 148
* 5 146
= 9739 59
spec 9404 5 9405
refl 9738
law 9742
subst 9740 148 8986 9741 9743
spec 9728 5 9729
subst 9737 9738 8987 9744 9745
refl 9691
law 9747
subst 9736 9689 8987 9746 9748
subst 9695 9696 9654 9734 9749
* 9504 25
+ 9692 9726
= 9751 9752
* 1608 8
* 1608 5
* 1608 1
+ 9755 9756
= 9754 9757
all 9758
spec 74 1647 1434
spec 9759 5 9760
spec 9753 1615 9761
subst 9688 9691 9654 9750 9762
refl 9685
law 9764
subst 9687 9679 9654 9763 9765
+ 1 9682
= 9683 9767
refl 9680
law 9769
subst 9768 9395 9385 9400 9770
subst 9684 9685 9655 9766 9771
* 9505 1
+ 59 9726
= 9773 9774
spec 79 1647 8431
spec 9775 9051 9776
subst 9653 9680 9655 9772 9777
subst 9653 9655 9510 9678 9778
refl 9650
law 9780
subst 9652 9644 9510 9779 9781
+ 1 9647
= 9648 9783
= 9646 1
* 51 1615
+ 244 9786
* 51 9011
+ 4067 9788
= 9789 1
+ 5 9786
+ 17 9788
= 9792 25
spec 56 1615 1434
refl 9791
law 9795
subst 9793 9786 1615 9794 9796
+ 1 9788
= 9789 9798
spec 56 5 1434
refl 9787
law 9801
subst 9799 244 5 9800 9802
subst 9790 9791 9051 9797 9803
* 51 25
+ 4067 55
= 9805 9806
* 51 8
+ 244 55
= 9808 9809
all 9810
spec 74 51 1434
spec 9811 5 9812
spec 9807 1615 9813
subst 9785 9787 9051 9804 9814
refl 9645
law 9816
subst 9784 9643 9051 9815 9817
subst 9649 9650 9511 9782 9818
* 9506 1
+ 55 9773
= 9820 9821
spec 8523 9501 8524
spec 9822 9051 9823
subst 9508 9645 9511 9819 9824
subst 9508 9511 9432 9642 9825
* 9502 523
* 9506 8982
= 9828 9820
refl 9827
law 9830
subst 9829 523 9051 9410 9831
* 1 8982
= 8983 9833
= 741 1
+ 9501 51
+ 9505 51
= 9837 1
+ 51 1647
+ 1 9839
+ 5 313
+ 51 8
= 9841 9842
spec 34 1 1434
spec 33 51 9844
spec 9843 1647 9845
+ 1647 51
+ 1 9847
+ 9504 51
+ 5 9849
= 9850 8
+ 9504 1
+ 1 9504
= 9852 9853
spec 15 1647 1434
spec 9854 51 9855
refl 9848
law 9857
subst 9851 9847 9839 9856 9858
+ 9505 1
+ 5 9852
= 9860 9861
spec 22 1647 8300
spec 9862 51 9863
subst 9838 9848 9840 9859 9864
subst 9838 9840 9502 9846 9865
s 9501
= 1 9837
+ 9501 0
s 9869
+ 9505 0
s 9871
= 9872 193
add0 9501
law 9874
refl 9870
law 9876
subst 9873 9869 9501 9875 9877
addS 9501 0
law 9879
subst 9838 9870 9867 9878 9880
refl 9836
law 9882
subst 9868 9836 9867 9881 9883
= 741 193
= 643 1
* 9153 1
* 8500 5
= 9888 1
+ 55 335
+ 244 9209
= 9891 1
+ 1 335
+ 5 9209
= 9894 8
spec 9404 1 9405
refl 9893
law 9897
subst 9895 335 1647 9896 9898
+ 1 9209
= 9891 9900
refl 9890
law 9902
subst 9901 55 1 8917 9903
subst 9892 9893 9501 9899 9904
* 8500 1
+ 55 8859
= 9906 9907
spec 8523 112 8524
spec 9908 1 9909
subst 9889 9890 9501 9905 9910
= 643 64
refl 385
law 9913
subst 9912 380 9153 9378 9914
subst 9886 9887 9501 9911 9915
refl 522
law 9917
subst 9885 385 9501 9916 9918
subst 9835 9867 9836 9884 9919
subst 9835 9836 9502 9866 9920
refl 524
law 9922
subst 9834 522 9502 9921 9923
subst 9500 9827 9503 9832 9924
subst 9500 9503 9432 9826 9925
refl 525
law 9927
subst 9499 524 9432 9926 9928
subst 8985 9433 8997 9498 9929
subst 8985 8997 529 9428 9930
gen 9931
gen 9932
gen 9933
gen 9934
mp 534 8981 9935
intro 9936
imp 501 7717
all 9938
imp 9939 89
all 9940
imp 9941 89
imp 204 9942
all 9943
spec 9943 1 1434
spec 92 1 1434
mp 92 9945 9946
intro 9947
imp 384 7717
all 9949
imp 9950 89
all 9951
imp 9952 89
imp 234 9953
imp 9943 9954
all 9955
= 7 0
imp 9957 89
all 9958
imp 9959 89
imp 9960 512
all 9961
imp 9962 89
all 9963
imp 9964 89
imp 97 9965
ind 9943
* 6 112
s 9968
* 9969 1
* 264 0
s 9971
= 9970 9972
imp 9973 89
all 9974
imp 9975 89
imp 9960 9976
all 9977
spec 9963 0 1434
spec 181 1 1434
imp 97 186
imp 262 9981
imp 108 4180
imp 1267 9983
all 9984
spec 125 193 1434
spec 9985 0 9986
spec 9982 1 9987
mp 9960 9988 1434
spec 97 1 1434
mp 97 9989 9990
mp 180 9980 9991
intro 9992
dne 9993
intro 9994
gen 9995
mp 9978 9979 9996
intro 9997
intro 9998
mp 9966 9967 9999
spec 6944 5 6945
mp 102 10001 6947
mp 234 10002 1434
mp 204 1434 10003
= 7 636
imp 10005 89
all 10006
imp 10007 89
* 6428 17
s 10009
= 7727 10010
imp 10011 89
all 10012
imp 10013 89
imp 10008 10014
all 10015
imp 10016 89
all 10017
imp 10018 89
* 462 5
= 10020 7930
imp 10021 89
all 10022
imp 10023 89
imp 10024 89
all 10025
= 113 112
imp 10027 89
all 10028
imp 10029 89
* 592 5
= 10031 7941
imp 10032 89
all 10033
imp 10034 89
imp 10035 89
all 10036
imp 10037 89
imp 7708 10038
imp 7878 10039
imp 6426 10040
imp 6419 10041
imp 5971 6476
imp 326 10043
all 10044
* 760 5
s 7966
= 10046 10047
imp 10048 89
all 10049
imp 10050 89
imp 10051 89
all 10052
imp 10053 89
imp 234 10054
imp 6557 10055
imp 10045 10056
imp 6472 10057
all 10058
= 313 597
imp 10060 89
all 10061
imp 10062 89
= 59 765
imp 10064 89
all 10065
imp 10066 89
imp 445 10067
imp 326 10068
all 10069
* 793 5
* 5669 1
s 10072
= 10071 10073
imp 10074 89
all 10075
imp 10076 89
imp 10077 89
all 10078
imp 10079 89
imp 234 10080
imp 457 10081
imp 10070 10082
imp 10063 10083
all 10084
all 10085
spec 478 112 1434
spec 10086 17 10087
spec 10059 17 10088
spec 10042 5 10089
mp 441 10090 1434
mp 453 10091 1434
spec 92 17 1434
mp 10030 10092 10093
mp 815 10094 1434
= 7 638
imp 10096 89
all 10097
imp 10098 89
* 8071 17
s 10100
= 8103 10101
imp 10102 89
all 10103
imp 10104 89
imp 10099 10105
all 10106
imp 10107 89
all 10108
imp 10109 89
= 7 848
imp 10111 89
all 10112
imp 10113 89
* 6697 1
* 6728 17
s 10116
= 10115 10117
imp 10118 89
all 10119
imp 10120 89
imp 10114 10121
all 10122
imp 10123 89
all 10124
imp 10125 89
* 127 10101
+ 10127 17
* 8071 10128
s 10129
= 8103 10130
imp 10131 89
all 10132
imp 10133 89
imp 10099 10134
all 10135
* 17 7930
+ 10137 1
spec 10124 10138 1434
* 793 1
= 10140 5
imp 10141 89
all 10142
imp 10143 89
s 8176
* 7776 10145
* 112 10145
+ 10147 5
* 6428 10148
s 10149
= 1 10130
* 8071 1
s 10152
* 127 10153
+ 10154 1
* 8071 10155
s 10156
* 8073 10153
= 10157 10158
* 6728 1
s 10160
* 5 10161
+ 10162 1
* 6728 10163
s 10164
* 6728 5
s 10166
* 10167 10161
= 10165 10168
all 10169
spec 489 6428 1434
spec 10170 112 10171
spec 10159 5 10172
refl 10150
law 10174
subst 10151 10150 10146 10173 10175
= 1 127
imp 10177 89
* 8073 10101
= 8103 10179
imp 10180 89
all 10181
imp 10182 89
* 6728 446
s 10184
= 10140 10185
imp 10186 89
all 10187
imp 10188 89
* 10185 5
= 10140 10190
imp 10191 89
all 10192
imp 10193 89
imp 10189 10194
= 8023 17
imp 10196 89
all 10197
imp 10198 89
= 8023 69
imp 10200 89
all 10201
imp 10202 89
imp 10199 10203
all 10204
* 193 590
s 10206
spec 346 10207 1434
spec 10205 7776 10208
spec 10195 10145 10209
= 7 446
imp 10211 89
all 10212
imp 10213 89
= 10115 10185
imp 10215 89
all 10216
imp 10217 89
imp 8100 10218
spec 10219 1 1434
spec 210 1 1434
spec 209 127 10221
spec 349 1 1434
spec 348 127 10223
mp 10099 10224 1434
mp 1445 10222 10225
mp 10178 10226 1434
mp 10214 10220 10227
mp 8107 10210 10228
mp 10183 1434 10229
intro 10230
* 6728 112
s 10232
* 10185 10233
= 10115 10234
imp 10235 89
all 10236
imp 10237 89
subst 2910 1 127 1434 3060
* 848 765
s 10240
* 10241 1
= 10242 5
imp 10243 89
all 10244
imp 10245 89
* 10145 7776
= 1 10179
* 8073 1
* 1 8073
= 10249 10250
spec 66 7776 1434
spec 10251 10145 10252
refl 10146
law 10254
subst 10248 10146 10247 10253 10255
* 5639 1
= 10257 10101
imp 10258 89
all 10259
imp 10260 89
= 10242 10233
imp 10262 89
all 10263
imp 10264 89
* 10233 5
= 10242 10266
imp 10267 89
all 10268
imp 10269 89
imp 10265 10270
* 1022 798
s 10272
* 10273 1
= 10274 17
imp 10275 89
all 10276
imp 10277 89
= 10274 69
imp 10279 89
all 10280
imp 10281 89
imp 10278 10282
all 10283
spec 346 5610 1434
spec 10284 10145 10285
spec 10271 7776 10286
* 5610 17
= 10288 10145
spec 10259 17 1434
mp 10289 10290 1434
intro 10291
mp 10261 10287 10292
subst 10246 10247 10146 10256 10293
subst 10238 127 1 10239 10294
mp 10183 1434 10295
intro 10296
mp 10178 10231 10297
intro 10298
dne 10299
subst 10144 10146 10150 10176 10300
intro 10301
gen 10302
mp 10136 10139 10303
intro 10304
mp 10126 1434 10305
intro 10306
gen 10307
mp 10023 1434 10308
intro 10309
dne 10310
mp 10110 1434 10311
intro 10312
gen 10313
mp 10026 10095 10314
intro 10315
dne 10316
mp 10019 1434 10317
intro 10318
gen 10319
mp 9941 10004 10320
intro 10321
dne 10322
intro 10323
intro 10324
gen 10325
mp 9956 10000 10326
mp 9944 9948 10327
intro 10328
intro 10329
gen 10330
gen 10331
mp 521 9937 10332
intro 10333
s 148
* 17 10335
+ 10336 5
* 112 10337
s 10338
= 10339 1
* 17 17
* 5 10341
* 1 10342
* 1 17
+ 10344 1613
+ 10343 10345
+ 51 10346
s 430
* 10348 10335
= 1 10349
= 10349 1
+ 51 1613
+ 51 10344
* 10352 10353
+ 51 1615
+ 51 8986
* 10355 10356
= 10357 1
+ 10343 1613
+ 10353 10359
* 5 8990
+ 10361 1615
+ 10356 10362
= 10363 1
+ 10344 10359
+ 51 10365
+ 8986 10362
+ 51 10367
= 10368 313
+ 10361 1
+ 8986 10370
+ 8986 1
+ 10361 10372
= 10371 10373
+ 9009 8
+ 9009 1
+ 5 10376
= 10375 10377
all 10378
spec 34 10344 1434
spec 10379 10343 10380
spec 10374 1613 10381
refl 10366
law 10383
subst 10369 10365 10346 10382 10384
+ 10356 1
+ 51 10372
= 10386 10387
+ 8519 1
= 10389 9842
all 10390
spec 23 51 1434
spec 10391 10344 10392
spec 10388 10359 10393
subst 10364 10366 10347 10385 10394
* 51 10353
* 1613 10353
+ 10396 10397
* 51 10356
* 1615 10356
+ 10399 10400
= 10401 1
+ 10353 10397
+ 10356 10400
= 10404 10386
= 10400 1
+ 1613 10343
+ 1615 1
+ 1 1615
= 10408 10409
spec 15 1613 1434
spec 10410 10343 10411
* 1613 10344
+ 9306 10413
* 1615 51
* 1615 8986
+ 10415 10416
= 10417 1
+ 1613 10413
+ 1615 10416
= 10420 10408
= 10416 1
* 1 10341
* 5 10423
* 5 8989
* 17 10425
= 10426 1
* 64 10341
spec 9315 10341 9316
* 59 10341
* 69 8989
* 1 8989
= 10431 10432
= 70 10344
spec 66 5 1434
spec 10434 1 10435
refl 10430
law 10437
subst 10433 59 64 10436 10438
= 1 10431
spec 1639 1 1640
spec 84 10341 10441
subst 10440 10430 10424 10442 10438
subst 10427 10430 10428 10439 10443
subst 10427 10428 10343 10429 10444
* 17 10344
* 5 10446
* 112 8986
* 17 10448
= 10449 70
= 10448 1
* 10344 17
* 8986 1
* 5 335
= 10453 10454
spec 85 17 8856
spec 10455 17 10456
* 70 17
* 148 112
= 10459 1647
spec 1670 1 1671
refl 10458
law 10462
subst 10460 70 10344 10461 10463
= 1 10459
spec 9245 1 9246
spec 1638 17 10466
subst 10465 10458 10446 10467 10463
subst 10451 10458 10452 10464 10468
subst 10451 10452 10423 10457 10469
refl 10447
law 10471
subst 10450 10446 10423 10470 10472
spec 1681 10344 1682
subst 10422 10447 10424 10473 10474
subst 10422 10424 10343 10445 10475
refl 10419
law 10477
subst 10421 10413 10343 10476 10478
+ 1 10416
= 10417 10480
spec 53 1613 1434
refl 10414
law 10483
subst 10481 9306 1613 10482 10484
subst 10418 10419 10407 10479 10485
* 1615 313
+ 10415 1679
= 10487 10488
* 9011 8
* 9011 5
+ 10491 9239
= 10490 10492
all 10493
spec 74 1613 1434
spec 10494 51 10495
spec 10489 10344 10496
subst 10406 10414 10407 10486 10497
subst 10406 10407 10359 10412 10498
refl 10403
law 10500
subst 10405 10397 10359 10499 10501
+ 1 10400
= 10401 10503
= 10399 1
* 51 51
* 51 10344
+ 10506 10507
* 51 8986
+ 10506 10509
= 10510 1
+ 51 10507
+ 51 10509
= 10513 313
spec 56 10344 1434
refl 10512
law 10516
subst 10514 10507 10344 10515 10517
+ 1 10509
= 10510 10519
spec 56 51 1434
refl 10508
law 10522
subst 10520 10506 51 10521 10523
subst 10511 10512 10353 10518 10524
* 51 313
+ 10506 55
= 10526 10527
spec 9811 51 9812
spec 10528 10344 10529
subst 10505 10508 10353 10525 10530
refl 10398
law 10532
subst 10504 10396 10353 10531 10533
subst 10402 10403 10360 10502 10534
* 10355 1
+ 55 1679
= 10536 10537
spec 8523 1613 8524
spec 10538 10353 10539
subst 10358 10398 10360 10535 10540
subst 10358 10360 10347 10395 10541
* 10352 480
* 10355 10335
= 10544 10536
= 10335 1
+ 10344 51
+ 1 8986
= 10372 10548
spec 15 10344 1434
spec 10549 51 10550
s 10344
+ 8986 51
= 1 10553
= 10553 1
+ 10344 0
s 10556
+ 8986 0
s 10558
= 10559 193
add0 10344
law 10561
refl 10557
law 10563
subst 10560 10556 10344 10562 10564
addS 10344 0
law 10566
subst 10555 10557 10552 10565 10567
refl 10547
law 10569
subst 10554 10547 10552 10568 10570
= 10335 193
refl 480
law 10573
subst 10572 70 10344 10461 10574
subst 10546 10552 10547 10571 10575
subst 10546 10547 10353 10551 10576
refl 10543
law 10578
subst 10545 480 10353 10577 10579
* 1 10335
= 10349 10581
= 10348 1
+ 1613 51
spec 10410 51 10411
s 1613
+ 1615 51
= 1 10587
= 10587 1
+ 1613 0
s 10590
+ 1615 0
s 10592
= 10593 193
add0 1613
law 10595
refl 10591
law 10597
subst 10594 10590 1613 10596 10598
addS 1613 0
law 10600
subst 10589 10591 10586 10599 10601
refl 10584
law 10603
subst 10588 10584 10586 10602 10604
= 10348 193
refl 485
law 10607
subst 10606 69 1613 1672 10608
subst 10583 10586 10584 10605 10609
subst 10583 10584 10352 10585 10610
refl 486
law 10612
subst 10582 485 10352 10611 10613
subst 10351 10543 10354 10580 10614
subst 10351 10354 10347 10542 10615
subst 10350 486 10347 10616 10613
+ 10346 51
+ 8986 1615
+ 10361 10619
+ 10620 51
= 10621 1
+ 51 10345
+ 10343 10623
+ 10361 313
+ 51 10370
= 10625 10626
* 17 9014
+ 10628 8
+ 10628 1
+ 5 10630
= 10629 10631
all 10632
spec 34 10343 1434
spec 10633 51 10634
spec 10627 10345 10635
+ 10345 51
+ 10343 10637
+ 10619 51
+ 10361 10639
= 10640 10370
= 10639 1
+ 10344 10352
+ 8986 313
= 10644 10387
spec 10379 51 10380
spec 10645 1613 10646
+ 10344 10584
+ 8986 10587
= 10649 10372
refl 10648
law 10651
subst 10650 10584 10352 10585 10652
+ 10619 1
+ 8986 10408
= 10654 10655
+ 9009 5
+ 10657 1
= 10658 10375
all 10659
spec 23 10344 1434
spec 10660 1613 10661
spec 10656 51 10662
subst 10642 10648 10643 10653 10663
subst 10642 10643 10623 10647 10664
refl 10638
law 10666
subst 10641 10637 10623 10665 10667
+ 10620 1
+ 10361 10654
= 10669 10670
+ 10628 5
+ 10672 1
= 10673 10629
all 10674
spec 23 10343 1434
spec 10675 10345 10676
spec 10671 51 10677
subst 10622 10638 10624 10668 10678
subst 10622 10624 10347 10636 10679
s 10346
= 1 10621
+ 10346 0
s 10683
+ 10620 0
s 10685
= 10686 193
add0 10346
law 10688
refl 10684
law 10690
subst 10687 10683 10346 10689 10691
addS 10346 0
law 10693
subst 10622 10684 10681 10692 10694
refl 10618
law 10696
subst 10682 10618 10681 10695 10697
= 10339 193
= 10338 1
* 1 1613
+ 10701 5
+ 1 10702
* 17 10703
* 5 1615
+ 10705 17
+ 5 10706
* 112 10707
= 10708 1
* 17 10702
+ 70 10710
* 112 10706
+ 148 10712
= 10713 1
+ 10344 10710
+ 8986 10712
= 10716 10372
= 10712 1
* 17 10701
+ 10719 69
* 112 10705
+ 10721 430
= 10722 1
+ 10343 69
+ 10361 430
= 10725 10370
refl 10724
law 10727
subst 10726 69 1613 1672 10728
+ 1 430
= 10722 10730
= 10721 1
* 17 1613
* 1 10733
* 5 9700
= 10735 59
= 9700 1
* 1613 17
spec 1681 17 1682
* 69 17
= 9706 1647
refl 10740
law 10742
subst 10741 69 1613 1672 10743
= 1 9706
* 430 1
* 112 70
= 10746 10747
spec 9245 5 9246
spec 10748 17 10749
subst 10745 10740 10733 10750 10743
subst 10737 10740 10738 10744 10751
subst 10737 10738 10342 10739 10752
refl 10734
law 10754
subst 10736 10733 10342 10753 10755
* 10344 1613
spec 10455 1613 10456
* 70 1613
* 148 1615
= 10760 8988
refl 10759
law 10762
subst 10761 70 10344 10461 10763
= 1 10760
spec 1638 1613 10466
subst 10765 10759 10719 10766 10763
subst 10732 10759 10757 10764 10767
subst 10732 10757 10734 10758 10768
subst 10732 10734 10343 10756 10769
refl 10720
law 10771
subst 10731 10719 10343 10770 10772
subst 10723 10724 10359 10729 10773
+ 10705 1
* 112 10775
+ 10721 335
= 10776 10777
spec 9212 10701 9213
spec 10778 5 10779
subst 10718 10720 10359 10774 10780
refl 10715
law 10782
subst 10717 10710 10359 10781 10783
+ 1 10712
= 10713 10785
refl 10711
law 10787
subst 10786 70 10344 10461 10788
subst 10714 10715 10365 10784 10789
spec 9212 1 9213
spec 8367 10702 10791
subst 10709 10711 10365 10790 10792
subst 10709 10365 10346 10382 10793
= 10338 335
= 10337 1
+ 10702 1
+ 10706 5
= 10798 1
+ 10701 13
+ 10705 8
+ 5 10775
= 10801 10802
* 17 9011
+ 10804 8
+ 10804 1
+ 5 10806
= 10805 10807
all 10808
spec 34 10701 1434
spec 10809 1 10810
spec 10803 5 10811
+ 10701 8
+ 10705 18
= 10814 10775
refl 10813
law 10816
subst 10815 8 13 8567 10817
+ 10706 1
+ 10705 25
= 10819 10820
+ 10804 5
+ 10822 1
= 10823 10805
all 10824
spec 23 10701 1434
spec 10825 5 10826
spec 10821 1 10827
subst 10799 10813 10800 10818 10828
subst 10799 10800 10703 10812 10829
= 10337 13
= 10336 1
* 5 10353
* 17 10356
= 10834 1
+ 5 10701
spec 7686 10701 7687
* 5 10344
+ 8351 10838
* 17 8986
+ 8354 10840
= 10841 1
+ 5 10838
+ 17 10840
= 10844 25
= 10840 1
* 64 17
spec 9315 17 9316
* 59 17
* 69 112
= 10850 1647
refl 10849
law 10852
subst 10851 59 64 10436 10853
= 1 10850
spec 84 17 10441
subst 10855 10849 10838 10856 10853
subst 10846 10849 10847 10854 10857
subst 10846 10847 10701 10848 10858
refl 10843
law 10860
subst 10845 10838 10701 10859 10861
+ 1 10840
= 10841 10863
refl 10839
law 10865
subst 10864 8351 5 8377 10866
subst 10842 10843 10836 10862 10867
spec 8384 10344 8385
subst 10835 10839 10836 10868 10869
subst 10835 10836 10702 10837 10870
= 10336 70
refl 481
law 10873
subst 10872 480 10353 10577 10874
subst 10832 10833 10702 10871 10875
refl 482
law 10877
subst 10831 481 10702 10876 10878
subst 10796 10797 10703 10830 10879
refl 483
law 10881
subst 10795 482 10703 10880 10882
subst 10700 10704 10346 10794 10883
refl 484
law 10885
subst 10699 483 10346 10884 10886
subst 10340 10681 10618 10698 10887
subst 10340 10618 10347 10680 10888
subst 10340 10347 486 10617 10889
gen 10890
gen 10891
gen 10892
mp 490 10334 10893
intro 10894
* 4985 5
* 5610 1
s 10897
= 10896 10898
imp 10899 89
all 10900
imp 10901 89
imp 10902 89
all 10903
imp 10904 89
= 58 446
imp 10906 89
all 10907
spec 6425 193 1434
spec 317 1 1434
mp 317 10909 10910
imp 710 186
imp 6272 10912
spec 9985 17 9986
spec 10913 112 10914
+ 193 5
= 10916 17
spec 499 5 1434
+ 6 17
= 10919 1
+ 51 13
+ 168 5
= 1 10922
= 10922 1
+ 51 17
+ 10925 5
= 10926 1
+ 51 18
= 10928 313
refl 9842
law 10930
subst 10929 8 13 8567 10931
+ 10925 1
+ 51 25
= 10933 10934
spec 10391 5 10392
spec 10935 1 10936
subst 10927 9842 10921 10932 10937
= 10922 13
= 168 1
+ 5 51
spec 7686 51 7687
+ 17 51
= 1 10943
= 10943 1
+ 5 0
s 10946
+ 17 0
s 10948
= 10949 193
add0 5
law 10951
refl 10947
law 10953
subst 10950 10946 5 10952 10954
addS 5 0
law 10956
subst 10945 10947 6 10955 10957
refl 10941
law 10959
subst 10944 10941 6 10958 10960
subst 10940 10941 8519 10942 10961
refl 7
law 10963
subst 10939 6 8519 10962 10964
subst 10924 10389 10921 10938 10965
subst 10923 7 10921 10966 10964
+ 313 5
spec 10391 1 10392
spec 10390 5 10969
= 10919 42
= 6 1
+ 1 51
spec 15 1 1434
spec 14 51 10974
= 1 10941
= 10941 1
+ 1 0
s 10978
= 10947 193
add0 1
law 10981
refl 10979
law 10983
subst 10980 10978 1 10982 10984
addS 1 0
law 10986
subst 10977 10979 193 10985 10987
refl 10973
law 10989
subst 10976 10973 193 10988 10990
subst 10972 10973 313 10975 10991
refl 10916
law 10993
subst 10971 193 313 10992 10994
subst 10920 10968 10921 10970 10995
subst 10920 10921 7 10967 10996
subst 10920 7 17 1434 10997
mp 10917 10918 10998
intro 10999
mp 501 10915 11000
mp 1311 11001 1434
mp 7708 10911 11002
* 6579 5
s 10257
= 11004 11005
imp 11006 89
all 11007
imp 11008 89
imp 11009 89
all 11010
imp 11011 89
* 4985 1
* 4984 4984
* 4984 11014
s 11015
= 11013 11016
imp 11017 89
all 11018
= 313 4984
imp 11020 89
all 11021
imp 11022 89
spec 428 458 1434
spec 3933 446 3934
mp 3923 11025 3936
mp 6472 11026 1434
mp 11023 11024 11027
* 638 765
s 11029
* 11030 5
s 10242
= 11031 11032
imp 11033 89
all 11034
imp 11035 89
imp 11036 89
all 11037
imp 11038 89
* 636 17
* 636 6578
* 11040 11041
+ 11042 5
* 6579 11043
= 11044 11005
imp 11045 89
all 11046
imp 11047 89
* 380 4984
* 3403 11049
+ 11050 1
spec 11037 11051 1434
* 4985 11051
* 5610 11050
s 11054
= 11053 11055
spec 11046 11050 1434
= 11044 1
* 4985 11050
+ 11059 11013
* 6579 11042
+ 11061 11004
= 11062 1
+ 11059 11016
* 6578 6578
* 6578 11065
s 11066
+ 11061 11067
= 11068 1
* 591 11050
s 11070
+ 11059 11071
* 5548 11042
s 11073
+ 11061 11074
= 11075 1
+ 4985 591
* 11077 11050
s 11078
+ 6579 5548
* 11080 11042
s 11081
* 1 11042
s 11083
= 11082 11084
= 1 5639
= 5639 1
+ 380 168
* 11088 590
s 11089
+ 636 380
* 11091 597
s 11092
= 11093 1
+ 4984 591
s 11095
= 1 11080
+ 6579 1
+ 6578 1
s 11099
= 11098 11100
spec 11 4984 1434
spec 11101 591 11102
refl 11077
law 11104
subst 11097 11077 11096 11103 11105
= 11093 193
* 11091 1
+ 646 385
= 11108 11109
+ 638 5
* 11111 1
+ 3788 59
= 11112 11113
all 11114
spec 80 380 1434
spec 11115 168 11116
spec 11110 590 11117
refl 11090
law 11119
subst 11107 11089 11095 11118 11120
subst 11094 11096 11077 11106 11121
s 2814
= 5639 11123
+ 380 17
s 11125
= 1 11091
addS 380 17
law 11128
refl 11088
law 11130
subst 11127 11088 11126 11129 11131
= 638 193
+ 636 112
= 1 11134
refl 11125
law 11136
subst 11135 11125 127 1434 11137
refl 636
law 11139
subst 11133 127 11125 11138 11140
subst 8530 11126 11088 11132 11141
refl 5610
law 11143
subst 11124 636 11088 11142 11144
subst 11087 11090 11077 11122 11145
subst 11086 5610 11077 11146 11144
refl 11079
law 11148
subst 11085 11077 5610 11147 11149
+ 11059 11070
s 11151
+ 11061 11073
s 11153
= 11154 193
= 1 11081
* 11080 1
* 6579 1
* 5548 1
+ 11158 11159
= 11157 11160
+ 11030 5
* 11162 1
* 11030 1
+ 11164 59
= 11163 11165
all 11166
spec 80 4985 1434
spec 11167 591 11168
spec 11161 11050 11169
refl 11078
law 11171
subst 11156 11078 11151 11170 11172
refl 11152
law 11174
subst 11155 11151 11078 11173 11175
addS 11059 11070
law 11177
subst 11076 11152 11079 11176 11178
subst 11076 11079 11055 11150 11179
+ 11061 193
= 11068 11181
= 1 11073
= 11073 1
* 168 3403
* 590 11049
* 11185 11186
* 597 11041
* 1 11188
= 11189 11066
* 380 11040
= 1 11191
= 11191 1
* 380 278
* 636 4736
= 11195 646
refl 11194
law 11197
subst 11196 278 590 1434 11198
+ 10705 8986
+ 1613 11200
+ 5 11201
= 1 11195
= 11195 1
+ 5 1613
* 9153 11205
* 8500 8992
= 11207 1
+ 11205 11200
+ 8992 1
+ 17 10408
= 11210 11211
spec 8258 1613 8259
spec 11212 11200 11213
* 51 11205
* 112 11205
+ 11215 11216
* 51 8992
* 127 8992
+ 11218 11219
= 11220 1
+ 11205 11216
+ 8992 11219
= 11223 11210
= 11219 1
+ 8986 10705
+ 1 9009
= 10376 11227
spec 15 8986 1434
spec 11228 10705 11229
* 112 1613
+ 148 11231
* 127 1615
+ 146 11233
= 11234 1
+ 8986 11231
+ 9009 11233
= 11237 10376
= 11233 1
* 5 430
* 17 3105
= 11241 70
refl 11240
law 11243
subst 11242 430 1615 9406 11244
* 8986 17
* 9009 1
* 17 8859
= 11247 11248
spec 1639 112 1640
spec 11249 17 11250
* 148 17
* 146 112
= 11253 1647
refl 11252
law 11255
subst 11254 148 8986 9741 11256
= 1 11253
* 146 1
* 127 70
= 11259 11260
spec 9716 5 9717
spec 11261 17 11262
subst 11258 11252 11231 11263 11256
subst 11239 11252 11246 11257 11264
subst 11239 11246 11240 11251 11265
subst 11239 11240 10705 11245 11266
refl 11236
law 11268
subst 11238 11231 10705 11267 11269
+ 1 11233
= 11234 11271
refl 11232
law 11273
subst 11272 148 8986 9741 11274
subst 11235 11236 11226 11270 11275
* 127 25
+ 146 8859
= 11277 11278
* 446 8
+ 1643 8516
= 11280 11281
all 11282
spec 74 112 1434
spec 11283 5 11284
spec 11279 1613 11285
subst 11225 11232 11226 11276 11286
subst 11225 11226 11200 11230 11287
refl 11222
law 11289
subst 11224 11216 11200 11288 11290
+ 1 11219
= 11220 11292
= 11218 1
* 51 1613
+ 244 11295
+ 4067 9786
= 11297 1
+ 5 11295
+ 17 9786
= 11300 25
spec 56 1613 1434
refl 11299
law 11303
subst 11301 11295 1613 11302 11304
+ 1 9786
= 11297 11306
refl 11296
law 11308
subst 11307 244 5 9800 11309
subst 11298 11299 11205 11305 11310
spec 9807 1613 9813
subst 11294 11296 11205 11311 11312
refl 11217
law 11314
subst 11293 11215 11205 11313 11315
subst 11221 11222 11209 11291 11316
spec 9908 11205 9909
subst 11208 11217 11209 11317 11318
subst 11208 11209 11202 11214 11319
* 9153 278
* 8500 4736
= 11322 9906
= 4736 1
* 10925 5
* 9153 17
= 11326 1
+ 244 69
+ 4067 430
= 11329 1
+ 5 69
+ 17 430
= 11332 25
refl 11331
law 11334
subst 11333 69 1613 1672 11335
= 11329 10730
refl 11328
law 11338
subst 11337 244 5 9800 11339
subst 11330 11331 11205 11336 11340
= 9887 9890
spec 8523 17 8524
spec 11342 5 11343
subst 11327 11328 11205 11341 11344
= 4736 10344
= 380 1
spec 6087 51 6088
= 1 9360
= 9360 1
= 9365 193
add0 17
law 11352
refl 10949
law 11354
subst 11351 10948 17 11353 11355
addS 17 0
law 11357
subst 11350 10949 168 11356 11358
refl 10943
law 11360
subst 11349 10943 168 11359 11361
subst 11347 10943 10925 11348 11362
refl 278
law 11364
subst 11346 168 10925 11363 11365
subst 11324 11325 11205 11345 11366
refl 11321
law 11368
subst 11323 278 11205 11367 11369
* 1 4736
= 11195 11371
subst 11372 380 9153 9378 11198
subst 11204 11321 11206 11370 11373
subst 11204 11206 11202 11320 11374
subst 11203 11194 11202 11375 11198
+ 5 8986
* 10925 11377
+ 17 9009
* 9153 11379
= 11380 1
+ 1613 10705
+ 11377 11382
+ 1615 10804
+ 11379 11384
= 11385 1
+ 8986 11382
+ 5 11387
+ 9009 11384
+ 17 11389
= 11390 25
= 11389 1
+ 1613 11226
+ 9009 10804
+ 1615 11394
= 11395 10408
refl 11393
law 11397
subst 11396 11226 11200 11230 11398
+ 9009 10408
+ 1615 10376
= 11400 11401
+ 9124 8
+ 9124 1
+ 5 11404
= 11403 11405
all 11406
spec 34 8986 1434
spec 11407 1613 11408
spec 11402 10705 11409
subst 11392 11393 11201 11399 11410
refl 11388
law 11412
subst 11391 11387 11201 11411 11413
+ 11379 1
+ 17 10376
= 11415 11416
spec 8258 8986 8259
spec 11417 11382 11418
subst 11386 11388 11202 11414 11419
* 51 11377
* 17 11377
+ 11421 11422
* 51 11379
* 112 11379
+ 11424 11425
= 11426 1
+ 11377 11422
+ 11379 11425
= 11429 11415
= 11425 1
+ 69 10840
* 112 9009
+ 430 11433
= 11434 1
+ 1613 10840
+ 1615 11433
= 11437 10408
= 11433 1
* 1613 112
spec 1681 112 1682
* 430 127
= 11442 8851
refl 10850
law 11444
subst 11443 69 1613 1672 11445
= 1 11442
spec 10748 112 10749
subst 11447 10850 10840 11448 11445
subst 11439 10850 11440 11446 11449
subst 11439 11440 10705 11441 11450
refl 11436
law 11452
subst 11438 10840 10705 11451 11453
+ 1 11433
= 11434 11455
refl 11432
law 11457
subst 11456 69 1613 1672 11458
subst 11435 11436 11382 11454 11459
* 112 25
+ 430 335
= 11461 11462
spec 9212 5 9213
spec 11463 8986 11464
subst 11431 11432 11382 11460 11465
refl 11428
law 11467
subst 11430 11422 11382 11466 11468
+ 1 11425
= 11426 11470
= 11424 1
+ 244 10509
* 51 9009
+ 4067 11474
= 11475 1
+ 5 10509
+ 17 11474
= 11478 25
spec 56 8986 1434
refl 11477
law 11481
subst 11479 10509 8986 11480 11482
+ 1 11474
= 11475 11484
refl 11473
law 11486
subst 11485 244 5 9800 11487
subst 11476 11477 11377 11483 11488
spec 9807 8986 9813
subst 11472 11473 11377 11489 11490
refl 11423
law 11492
subst 11471 11421 11377 11491 11493
subst 11427 11428 11383 11469 11494
spec 11342 11377 11343
subst 11381 11423 11383 11495 11496
subst 11381 11383 11202 11420 11497
* 10925 3403
* 9153 11040
= 11500 9887
= 11040 1
* 9153 5
* 8500 17
= 11504 1
+ 244 148
+ 4067 146
= 11507 1
+ 5 148
+ 17 146
= 11510 25
refl 11509
law 11512
subst 11511 148 8986 9741 11513
+ 1 146
= 11507 11515
refl 11506
law 11517
subst 11516 244 5 9800 11518
subst 11508 11509 11377 11514 11519
spec 9908 5 9909
subst 11505 11506 11377 11520 11521
= 11040 10344
refl 3403
law 11524
subst 11523 380 9153 9378 11525
subst 11502 11503 11377 11522 11526
refl 11499
law 11528
subst 11501 3403 11377 11527 11529
* 1 11040
= 11191 11531
refl 11185
law 11533
subst 11532 168 10925 11363 11534
subst 11193 11499 11378 11530 11535
subst 11193 11378 11202 11498 11536
subst 11193 11202 11194 11376 11537
subst 11193 11194 4984 11199 11538
subst 11192 11185 4984 11539 11534
* 6578 1
= 11541 11066
= 1 11188
= 11188 1
* 590 380
* 11545 4984
* 597 636
* 11547 6578
* 1 6578
= 11548 11549
spec 2828 380 2829
refl 11546
law 11552
subst 11550 11545 4984 11551 11553
= 1 11548
* 11547 1
* 597 646
= 11556 11557
spec 2859 380 2860
spec 11558 4984 11559
subst 11555 11546 11186 11560 11553
subst 11544 11546 11014 11554 11561
refl 11186
law 11563
subst 11543 11186 11014 11562 11564
refl 11015
law 11566
subst 11542 11014 11186 11565 11567
subst 11190 4984 11185 11540 11568
* 11040 1
* 5548 11570
* 11191 1595
= 11571 11572
* 5594 59
* 765 1
* 643 11575
= 11574 11576
all 11577
* 3800 59
* 952 70
= 11579 11580
all 11581
all 11582
spec 436 168 1434
spec 11583 590 11584
spec 11578 3403 11585
spec 11573 11049 11586
subst 11184 11187 11015 11569 11587
refl 11070
law 11589
subst 11183 11070 11015 11588 11590
refl 11064
law 11592
subst 11182 11015 11070 11591 11593
subst 11069 11072 11055 11180 11594
+ 11061 1
= 11062 11596
refl 11060
law 11598
subst 11597 11013 11016 1434 11599
subst 11063 11064 11055 11595 11600
+ 11042 1
* 6579 11602
+ 11061 11158
= 11603 11604
* 11030 8
+ 11031 11164
= 11606 11607
all 11608
spec 74 4985 1434
spec 11609 11050 11610
spec 11605 1 11611
subst 11058 11060 11055 11601 11612
mp 11056 11057 11613
intro 11614
mp 11048 11052 11615
intro 11616
mp 11039 1434 11617
intro 11618
gen 11619
mp 11019 11028 11620
intro 11621
dne 11622
mp 11012 1434 11623
intro 11624
gen 11625
mp 10908 11003 11626
intro 11627
dne 11628
mp 10905 1434 11629
intro 11630
gen 11631
mp 233 1434 11632
intro 11633
dne 11634
intro 11635
intro 11636
intro 11637
intro 11638
gen 11639
gen 11640
gen 11641
gen 11642
mp 479 10895 11643
intro 11644
* 3105 69
= 11646 1
* 112 83
* 112 69
* 127 11649
= 11650 1
* 112 9314
* 146 148
= 1 11653
spec 11261 70 11262
refl 432
law 11656
subst 11654 432 11652 11655 11657
= 11650 8859
= 11649 1
* 17 148
= 1 11661
= 11661 1
= 11661 70
refl 9314
law 11665
subst 11664 70 10344 10461 11666
subst 11663 10838 10701 10859 11667
subst 11662 9314 10701 11668 11666
* 17 64
= 11231 1
* 1 69
= 11240 59
refl 11672
law 11674
subst 11673 69 1613 1672 11675
* 10344 5
spec 10455 5 10456
* 70 5
= 11252 10344
refl 11679
law 11681
subst 11680 70 10344 10461 11682
= 1 11252
spec 1638 5 10466
subst 11684 11679 11670 11685 11682
subst 11671 11679 11677 11683 11686
subst 11671 11677 11672 11678 11687
subst 11671 11672 10701 11676 11688
= 11649 335
refl 83
law 11691
subst 11690 59 64 10436 11692
subst 11660 11670 10701 11689 11693
subst 11660 10701 9314 11669 11694
refl 11648
law 11696
subst 11659 83 9314 11695 11697
subst 11651 11652 432 11658 11698
spec 9715 59 9718
subst 11647 11648 432 11699 11700
gen 11701
gen 11702
gen 11703
gen 11704
mp 437 11645 11705
intro 11706
spec 419 1 1434
mp 326 11708 1434
* 17 10341
s 11710
= 979 11711
imp 11712 89
all 11713
imp 11714 89
s 59
* 6 11716
= 11717 423
spec 11713 11716 1434
s 64
* 193 11720
* 1 1
* 1 11722
s 11723
= 11721 11724
subst 3916 5 193 1434 3918
* 6 5
s 11727
* 5229 11728
= 11729 1
+ 11722 11723
+ 11722 11731
+ 11722 11732
+ 1 11733
+ 1 11734
+ 1 11735
+ 51 11736
+ 51 11737
* 193 193
* 193 11739
s 11740
* 6 6
* 6 11742
s 11743
= 1 11744
= 11744 1
+ 11737 51
+ 421 422
+ 421 11748
+ 421 11749
+ 5 11750
+ 5 11751
+ 5 11752
+ 51 11753
+ 11754 51
= 11755 1
+ 11736 51
+ 51 11757
+ 11753 51
+ 51 11759
= 11760 313
= 11759 1
+ 51 11735
+ 1 11763
spec 9843 11735 9845
+ 11735 51
+ 1 11766
+ 11752 51
+ 5 11768
= 11769 8
= 11768 1
+ 51 11734
+ 1 11772
spec 9843 11734 9845
+ 11734 51
+ 1 11775
+ 11751 51
+ 5 11777
= 11778 8
= 11777 1
+ 51 11733
+ 1 11781
spec 9843 11733 9845
+ 11733 51
+ 1 11784
+ 11750 51
+ 5 11786
= 11787 8
= 11786 1
+ 51 11732
+ 11722 11790
+ 421 313
+ 421 1
+ 51 11793
= 11792 11794
+ 10341 8
+ 10341 1
+ 5 11797
= 11796 11798
all 11799
spec 34 11722 1434
spec 11800 51 11801
spec 11795 11732 11802
+ 11732 51
+ 11722 11804
+ 11749 51
+ 421 11806
= 11807 11793
= 11806 1
+ 51 11731
+ 11722 11810
spec 11795 11731 11802
+ 11731 51
+ 11722 11813
+ 11748 51
+ 421 11815
= 11816 11793
= 11815 1
+ 51 11723
+ 11722 11819
spec 11795 11723 11802
+ 11723 51
+ 11722 11822
+ 422 51
+ 421 11824
= 11825 11793
+ 422 1
+ 1 422
= 11827 11828
spec 15 11723 1434
spec 11829 51 11830
refl 11823
law 11832
subst 11826 11822 11819 11831 11833
+ 11748 1
+ 421 11827
= 11835 11836
+ 10341 5
+ 11838 1
= 11839 11796
all 11840
spec 23 11722 1434
spec 11841 11723 11842
spec 11837 51 11843
subst 11818 11823 11820 11834 11844
subst 11818 11820 11810 11821 11845
refl 11814
law 11847
subst 11817 11813 11810 11846 11848
+ 11749 1
+ 421 11835
= 11850 11851
spec 11841 11731 11842
spec 11852 51 11853
subst 11809 11814 11811 11849 11854
subst 11809 11811 11790 11812 11855
refl 11805
law 11857
subst 11808 11804 11790 11856 11858
+ 11750 1
+ 421 11850
= 11860 11861
spec 11841 11732 11842
spec 11862 51 11863
subst 11789 11805 11791 11859 11864
subst 11789 11791 11781 11803 11865
refl 11785
law 11867
subst 11788 11784 11781 11866 11868
+ 11751 1
+ 5 11860
= 11870 11871
spec 22 11733 8300
spec 11872 51 11873
subst 11780 11785 11782 11869 11874
subst 11780 11782 11772 11783 11875
refl 11776
law 11877
subst 11779 11775 11772 11876 11878
+ 11752 1
+ 5 11870
= 11880 11881
spec 22 11734 8300
spec 11882 51 11883
subst 11771 11776 11773 11879 11884
subst 11771 11773 11763 11774 11885
refl 11767
law 11887
subst 11770 11766 11763 11886 11888
+ 11753 1
+ 5 11880
= 11890 11891
spec 22 11735 8300
spec 11892 51 11893
subst 11762 11767 11764 11889 11894
subst 11762 11764 11737 11765 11895
refl 11758
law 11897
subst 11761 11757 11737 11896 11898
+ 11754 1
+ 51 11890
= 11900 11901
spec 10391 11736 10392
spec 11902 51 11903
subst 11756 11758 11738 11899 11904
s 11737
= 1 11755
+ 11737 0
s 11908
+ 11754 0
s 11910
= 11911 193
add0 11737
law 11913
refl 11909
law 11915
subst 11912 11908 11737 11914 11916
addS 11737 0
law 11918
subst 11756 11909 11906 11917 11919
refl 11747
law 11921
subst 11907 11747 11906 11920 11922
= 11744 193
= 11743 1
+ 1 11722
+ 1 11926
+ 51 11927
* 313 11928
+ 5 421
+ 5 11930
+ 51 11931
* 8519 11932
= 11933 1
+ 1 11732
+ 11928 11935
+ 5 11749
+ 11932 11937
= 11938 1
+ 11927 11935
+ 51 11940
+ 11931 11937
+ 51 11942
= 11943 313
= 11942 1
+ 11926 11935
+ 1 11946
+ 11930 11937
+ 5 11948
= 11949 8
= 11948 1
+ 11722 11935
+ 1 11952
+ 421 11937
+ 5 11954
= 11955 8
+ 421 8
+ 5 11793
= 11957 11958
spec 11800 1 11801
spec 11959 11732 11960
refl 11953
law 11962
subst 11956 11952 11734 11961 11963
+ 11930 1
= 11965 11958
spec 22 11722 8300
spec 11966 11935 11967
subst 11951 11953 11735 11964 11968
refl 11947
law 11970
subst 11950 11946 11735 11969 11971
+ 11931 1
+ 5 11965
= 11973 11974
spec 22 11926 8300
spec 11975 11935 11976
subst 11945 11947 11736 11972 11977
refl 11941
law 11979
subst 11944 11940 11736 11978 11980
+ 11932 1
+ 51 11973
= 11982 11983
spec 10391 11927 10392
spec 11984 11935 11985
subst 11939 11941 11737 11981 11986
* 51 11928
* 1 11928
+ 11988 11989
* 51 11932
* 5 11932
+ 11991 11992
= 11993 1
+ 11928 11989
+ 11932 11992
= 11996 11982
= 11992 1
* 1 11927
+ 52 11999
* 5 11931
+ 8351 12001
= 12002 1
+ 1 11999
+ 5 12001
= 12005 8
= 12001 1
* 1 11926
+ 11722 12008
* 5 11930
+ 421 12010
= 12011 11793
* 5 8
+ 421 59
= 12013 12014
spec 73 1 8405
spec 12015 11722 12016
refl 12009
law 12018
subst 12012 12008 11731 12017 12019
spec 12015 11926 12016
subst 12007 12009 11732 12020 12021
refl 12004
law 12023
subst 12006 11999 11732 12022 12024
+ 1 12001
= 12002 12026
refl 12000
law 12028
subst 12027 52 1 8413 12029
subst 12003 12004 11935 12025 12030
spec 8420 11927 8421
subst 11998 12000 11935 12031 12032
refl 11995
law 12034
subst 11997 11989 11935 12033 12035
+ 1 11992
= 11993 12037
= 11991 1
* 51 11927
+ 10506 12040
* 51 11931
+ 10506 12042
= 12043 1
+ 51 12040
+ 51 12042
= 12046 313
= 12042 1
* 51 11926
+ 55 12049
* 51 11930
+ 244 12051
= 12052 1
+ 1 12049
+ 5 12051
= 12055 8
= 12051 1
* 51 11722
+ 55 12058
* 51 421
+ 244 12060
= 12061 1
+ 1 12058
+ 5 12060
= 12064 8
spec 56 11722 1434
refl 12063
law 12067
subst 12065 12058 11722 12066 12068
+ 1 12060
= 12061 12070
refl 12059
law 12072
subst 12071 55 1 8917 12073
subst 12062 12063 11926 12069 12074
spec 9811 1 9812
spec 9810 11722 12076
subst 12057 12059 11926 12075 12077
refl 12054
law 12079
subst 12056 12049 11926 12078 12080
+ 1 12051
= 12052 12082
refl 12050
law 12084
subst 12083 55 1 8917 12085
subst 12053 12054 11927 12081 12086
spec 9810 11926 12076
subst 12048 12050 11927 12087 12088
refl 12045
law 12090
subst 12047 12040 11927 12089 12091
+ 1 12042
= 12043 12093
refl 12041
law 12095
subst 12094 10506 51 10521 12096
subst 12044 12045 11928 12092 12097
spec 10528 11927 10529
subst 12039 12041 11928 12098 12099
refl 11990
law 12101
subst 12038 11988 11928 12100 12102
subst 11994 11995 11936 12036 12103
spec 8523 1 8524
spec 8522 11928 12105
subst 11934 11990 11936 12104 12106
subst 11934 11936 11737 11987 12107
* 313 11739
* 8519 11742
= 12110 8520
= 11742 1
* 313 313
* 8519 8519
= 12114 1
+ 313 11926
spec 10390 11926 10969
* 1 313
+ 10526 12118
* 51 8519
* 5 8519
+ 12120 12121
= 12122 1
+ 313 12118
+ 8519 12121
= 12125 10389
= 12121 1
+ 52 11722
+ 8351 421
+ 1 421
= 12129 12130
refl 12128
law 12132
subst 12131 52 1 8413 12133
spec 8420 1 8421
subst 12127 12128 11926 12134 12135
refl 12124
law 12137
subst 12126 12118 11926 12136 12138
+ 1 12121
= 12122 12140
= 12120 1
+ 10506 244
= 12143 1
+ 51 55
+ 51 244
= 12146 313
refl 12145
law 12148
subst 12147 55 1 8917 12149
+ 1 244
= 12143 12151
refl 10527
law 12153
subst 12152 10506 51 10521 12154
subst 12144 12145 313 12150 12155
spec 10528 1 10529
subst 12142 10527 313 12156 12157
refl 12119
law 12159
subst 12141 10526 313 12158 12160
subst 12123 12124 12116 12139 12161
spec 8522 313 12105
subst 12115 12119 12116 12162 12163
subst 12115 12116 11928 12117 12164
* 313 193
* 8519 6
= 12167 8520
refl 12166
law 12169
subst 12168 193 313 10992 12170
* 1 6
= 11742 12172
refl 11739
law 12174
subst 12173 193 313 10992 12175
subst 12112 12166 12113 12171 12176
subst 12112 12113 11928 12165 12177
refl 12109
law 12179
subst 12111 11739 11928 12178 12180
* 1 11742
= 11743 12182
refl 11740
law 12184
subst 12183 193 313 10992 12185
subst 11925 12109 11929 12181 12186
subst 11925 11929 11737 12108 12187
refl 11741
law 12189
subst 11924 11740 11737 12188 12190
subst 11746 11906 11747 11923 12191
subst 11746 11747 11738 11905 12192
subst 11745 11741 11738 12193 12190
+ 51 313
+ 51 11926
* 12195 12196
+ 51 8519
+ 51 11930
* 12198 12199
= 12200 1
+ 1 11935
+ 51 12202
+ 12196 12203
+ 5 11937
+ 51 12205
+ 12199 12206
= 12207 1
+ 11926 12203
+ 51 12209
+ 11930 12206
+ 51 12211
= 12212 313
= 12211 1
+ 11722 12203
+ 1 12215
+ 421 12206
+ 5 12217
= 12218 8
= 12217 1
+ 11722 12202
+ 51 12221
+ 421 12205
+ 51 12223
= 12224 313
= 12223 1
spec 11959 11935 11960
subst 12226 11953 11735 11964 12227
refl 12222
law 12229
subst 12225 12221 11735 12228 12230
spec 11795 12202 11802
subst 12220 12222 11763 12231 12232
refl 12216
law 12234
subst 12219 12215 11763 12233 12235
spec 11966 12203 11967
subst 12214 12216 11764 12236 12237
subst 12214 11764 11737 11765 12238
refl 12210
law 12240
subst 12213 12209 11737 12239 12241
+ 12199 1
+ 51 11965
= 12243 12244
spec 10391 11926 10392
spec 12245 12203 12246
subst 12208 12210 11738 12242 12247
* 51 12196
* 313 12196
+ 12249 12250
* 51 12199
* 8519 12199
+ 12252 12253
= 12254 1
+ 12196 12250
+ 12199 12253
= 12257 12243
= 12253 1
+ 1 11731
+ 12196 12260
+ 5 11748
+ 12199 12262
= 12263 1
+ 11926 12260
+ 51 12265
+ 11930 12262
+ 51 12267
= 12268 313
= 12267 1
+ 11722 12260
+ 1 12271
+ 421 12262
+ 5 12273
= 12274 8
spec 11959 11731 11960
refl 12272
law 12277
subst 12275 12271 11935 12276 12278
spec 11966 12260 11967
subst 12270 12272 12202 12279 12280
refl 12266
law 12282
subst 12269 12265 12202 12281 12283
spec 12245 12260 12246
subst 12264 12266 12203 12284 12285
* 1 12196
+ 12249 12287
* 5 12199
+ 12252 12289
= 12290 1
+ 12196 12287
+ 12199 12289
= 12293 12243
= 12289 1
+ 52 12008
+ 8351 12010
= 12297 1
+ 1 12008
+ 5 12010
= 12300 8
refl 12299
law 12302
subst 12301 12008 11731 12017 12303
+ 1 12010
= 12297 12305
refl 12296
law 12307
subst 12306 52 1 8413 12308
subst 12298 12299 12260 12304 12309
spec 8420 11926 8421
subst 12295 12296 12260 12310 12311
refl 12292
law 12313
subst 12294 12287 12260 12312 12314
+ 1 12289
= 12290 12316
= 12252 1
+ 10506 12049
+ 10506 12051
= 12320 1
+ 51 12049
+ 51 12051
= 12323 313
refl 12322
law 12325
subst 12324 12049 11926 12078 12326
= 12320 12082
refl 12319
law 12329
subst 12328 10506 51 10521 12330
subst 12321 12322 12196 12327 12331
spec 10528 11926 10529
subst 12318 12319 12196 12332 12333
refl 12288
law 12335
subst 12317 12249 12196 12334 12336
subst 12291 12292 12261 12315 12337
spec 8522 12196 12105
subst 12259 12288 12261 12338 12339
subst 12259 12261 12203 12286 12340
refl 12256
law 12342
subst 12258 12250 12203 12341 12343
+ 1 12253
= 12254 12345
refl 12251
law 12347
subst 12346 12249 12196 12334 12348
subst 12255 12256 12204 12344 12349
* 12198 1
+ 55 8520
= 12351 12352
spec 8523 313 8524
spec 12353 12196 12354
subst 12201 12251 12204 12350 12355
subst 12201 12204 11738 12248 12356
* 193 1
s 12358
* 12195 12359
* 12198 11728
= 12361 12351
= 11728 1
+ 11926 51
+ 11930 51
= 12365 1
+ 51 11722
+ 1 12367
spec 9843 11722 9845
+ 11722 51
+ 1 12370
+ 421 51
+ 5 12372
= 12373 8
= 11793 12130
spec 15 11722 1434
spec 12375 51 12376
refl 12371
law 12378
subst 12374 12370 12367 12377 12379
spec 11966 51 11967
subst 12366 12371 12368 12380 12381
subst 12366 12368 12196 12369 12382
s 11926
= 1 12365
+ 11926 0
s 12386
+ 11930 0
s 12388
= 12389 193
add0 11926
law 12391
refl 12387
law 12393
subst 12390 12386 11926 12392 12394
addS 11926 0
law 12396
subst 12366 12387 12384 12395 12397
refl 12364
law 12399
subst 12385 12364 12384 12398 12400
= 11728 193
= 11727 1
* 313 1
* 8519 5
= 12405 1
+ 55 11722
+ 244 421
= 12408 12130
refl 12407
law 12410
subst 12409 55 1 8917 12411
spec 8522 1 12105
subst 12406 12407 11926 12412 12413
= 11727 64
refl 12358
law 12416
subst 12415 193 313 10992 12417
subst 12403 12404 11926 12414 12418
refl 12359
law 12420
subst 12402 12358 11926 12419 12421
subst 12363 12384 12364 12401 12422
subst 12363 12364 12196 12383 12423
refl 12360
law 12425
subst 12362 12359 12196 12424 12426
* 1 11728
= 11729 12428
s 193
= 5229 1
+ 313 51
+ 8519 51
= 12433 1
+ 51 10973
+ 51 10941
= 12436 313
refl 12435
law 12438
subst 12437 10973 313 10975 12439
spec 10390 51 10969
subst 12434 12435 12195 12440 12441
s 313
= 1 12433
+ 313 0
s 12445
+ 8519 0
s 12447
= 12448 193
add0 313
law 12450
refl 12446
law 12452
subst 12449 12445 313 12451 12453
addS 313 0
law 12455
subst 12434 12446 12443 12454 12456
refl 12432
law 12458
subst 12444 12432 12443 12457 12459
= 5229 193
refl 12430
law 12462
subst 12461 193 313 10992 12463
subst 12431 12443 12432 12460 12464
subst 12431 12432 12195 12442 12465
* 12430 12359
refl 12467
law 12468
subst 12429 12430 12195 12466 12469
subst 11730 12360 12197 12427 12470
subst 11730 12197 11738 12357 12471
subst 11730 11738 11741 12194 12472
subst 11725 193 5 11726 12473
mp 11718 11719 12474
intro 12475
mp 11715 1434 12476
intro 12477
gen 12478
mp 196 11709 12479
intro 12480
dne 12481
intro 12482
gen 12483
mp 429 11707 12484
intro 12485
spec 198 1 1434
spec 1492 1 1493
mp 326 12488 1434
subst 2910 1 0 1434 3060
mp 1490 12489 12490
intro 12491
mp 192 12487 12492
intro 12493
gen 12494
mp 420 12486 12495
intro 12496
imp 407 89
all 12498
= 6965 17
imp 12500 89
all 12501
imp 12502 89
imp 12503 89
imp 691 12504
imp 12505 89
imp 12506 89
all 12507
imp 12508 89
* 193 5
spec 397 12510 1434
spec 12509 17 12511
imp 699 89
all 12513
imp 12514 89
spec 12513 1 1434
imp 6972 699
* 459 1
+ 12518 5
= 12519 590
imp 12520 89
all 12521
imp 12522 89
imp 12523 89
imp 4701 12524
imp 12525 89
imp 12526 4710
all 12527
= 400 597
imp 12529 89
all 12530
imp 12531 89
imp 12532 89
imp 268 12533
imp 12534 89
= 597 270
imp 12536 89
all 12537
imp 12538 89
imp 12539 89
imp 268 12540
imp 12541 89
imp 12535 12542
all 12543
all 12544
spec 411 112 1434
spec 12545 17 12546
spec 12528 5 12547
spec 12517 1 12548
mp 407 12549 1434
mp 277 12516 12550
intro 12551
mp 12515 1434 12552
intro 12553
gen 12554
mp 12499 12512 12555
intro 12556
dne 12557
gen 12558
gen 12559
gen 12560
mp 418 12497 12561
intro 12562
mp 406 1434 7111
intro 12564
dne 12565
mp 268 1434 12566
mp 404 1434 1434
intro 12568
intro 12569
mp 406 1434 12570
intro 12571
dne 12572
spec 542 1 1434
= 1 7124
subst 12575 400 127 1434 7132
subst 3366 400 270 7133 12576
mp 271 12574 12577
intro 12578
mp 544 1434 12579
intro 12580
gen 12581
mp 403 12573 12582
intro 12583
dne 12584
mp 274 12567 12585
intro 12586
intro 12587
gen 12588
gen 12589
gen 12590
gen 12591
mp 412 12563 12592
intro 12593
= 386 168
imp 12595 89
all 12596
imp 12597 89
imp 12598 89
imp 384 12599
imp 12600 89
imp 12601 89
all 12602
imp 12603 89
imp 396 12604
all 12605
= 7 168
imp 12607 89
all 12608
imp 12609 89
+ 979 5
= 12611 0
imp 12612 89
all 12613
imp 12614 89
imp 12615 89
imp 12610 12616
imp 12617 89
imp 12618 89
all 12619
imp 12620 89
ind 396
+ 58 0
= 12623 0
imp 12624 89
all 12625
imp 12626 89
imp 12627 89
imp 317 12628
imp 12629 89
spec 12619 0 1434
mp 317 1434 10910
* 193 0
+ 12633 0
= 12634 0
spec 12625 0 1434
* 6 0
+ 12637 0
= 12638 1
mul0 193
law 12640
add0 12633
law 12642
subst 12639 12633 0 12641 12643
mp 12635 12636 12644
intro 12645
mp 12627 12632 12646
intro 12647
mp 12630 12631 12648
intro 12649
mp 12621 12622 12650
+ 646 5
= 12652 380
imp 12653 89
all 12654
imp 12655 89
imp 12656 89
imp 10008 12657
imp 12658 89
imp 12659 89
all 12660
imp 12661 89
mp 390 1434 1434
intro 12663
intro 12664
mp 392 1434 12665
intro 12666
dne 12667
+ 3788 5
= 12669 636
imp 12670 89
all 12671
imp 12672 89
imp 12673 89
imp 10099 12674
imp 12675 89
imp 12676 89
all 12677
imp 12678 89
= 6 380
imp 12680 89
= 4924 636
imp 12682 89
all 12683
imp 12684 89
+ 646 168
= 12686 380
imp 12687 89
all 12688
imp 12689 89
imp 12690 89
imp 12685 12691
imp 12692 89
spec 12677 6 1434
imp 10940 89
= 4929 5
imp 12696 89
all 12697
imp 12698 89
imp 12695 12699
imp 4180 12700
spec 210 6 1434
spec 12701 380 12702
mp 6293 12703 1434
mp 12681 12704 1434
mp 12685 1434 12705
+ 385 6
= 12707 168
spec 12688 1 1434
+ 643 168
= 12710 1
s 386
s 7154
= 12713 193
refl 12712
law 12715
subst 12714 386 17 1434 12716
addS 385 5
law 12718
subst 12711 12712 168 12717 12719
mp 12708 12709 12720
intro 12721
mp 12690 12706 12722
intro 12723
mp 12693 12694 12724
intro 12725
mp 12679 1434 12726
intro 12727
+ 646 0
= 12729 380
imp 12730 89
all 12731
imp 12732 89
imp 12733 89
imp 3927 12734
imp 12735 89
spec 12677 0 1434
spec 317 112 1434
mp 3927 1434 12738
* 380 193
+ 12740 0
= 12741 168
spec 12731 193 1434
+ 7584 0
= 12744 1
+ 385 380
= 7429 1
+ 64 1
+ 64 168
= 12748 12749
= 1 636
= 1 168
refl 6
law 12753
subst 12752 6 380 1434 12754
refl 380
law 12756
subst 12751 380 6 12755 12757
+ 58 6
refl 12759
law 12760
subst 12750 6 380 12758 12761
subst 12747 12707 168 12720 12762
mulS 380 1
law 12764
add0 12740
law 12766
subst 12745 12740 12746 12765 12767
subst 12745 12746 168 12763 12768
mp 12742 12743 12769
intro 12770
mp 12733 12739 12771
intro 12772
mp 12736 12737 12773
intro 12774
mp 12679 1434 12775
intro 12776
mp 12681 12728 12777
intro 12778
dne 12779
mp 12679 1434 12780
intro 12781
gen 12782
mp 389 12668 12783
intro 12784
dne 12785
intro 12786
mp 392 1434 7319
intro 12788
dne 12789
mp 384 12787 12790
mp 12662 1434 12791
intro 12792
gen 12793
mp 395 1434 12794
intro 12795
dne 12796
intro 12797
gen 12798
mp 12606 12651 12799
gen 12800
mp 398 12594 12801
intro 12802
= 8 380
imp 12804 89
all 12805
imp 12806 89
imp 12807 365
imp 326 12808
all 12809
imp 12810 369
imp 12811 89
imp 12812 89
imp 326 12813
imp 12814 89
imp 12815 89
all 12816
imp 12817 89
imp 377 12818
all 12819
imp 216 89
all 12821
imp 12822 89
imp 12823 365
imp 326 12824
all 12825
imp 12826 200
imp 12827 89
imp 12828 89
imp 326 12829
imp 12830 89
imp 12831 89
all 12832
imp 12833 89
ind 377
= 59 168
imp 12836 89
all 12837
imp 12838 89
imp 12823 12839
imp 326 12840
all 12841
imp 102 89
imp 12842 12843
imp 12844 89
imp 12845 89
imp 317 12846
imp 12847 89
spec 12832 193 1434
= 313 0
imp 12850 89
all 12851
imp 12852 89
spec 181 0 1434
imp 108 326
imp 322 12855
all 12856
spec 125 51 1434
spec 12857 1 12858
spec 12856 0 12859
mp 326 12860 1434
mp 12823 12861 1434
mp 12853 12854 12862
intro 12863
dne 12864
intro 12865
intro 12866
gen 12867
mp 12842 1434 12868
mp 102 12869 6947
intro 12870
mp 12845 12632 12871
intro 12872
mp 12848 12849 12873
intro 12874
mp 12834 12835 12875
= 8 636
imp 12877 89
all 12878
imp 12879 89
imp 12880 365
imp 326 12881
all 12882
imp 710 89
imp 12883 12884
imp 12885 89
imp 12886 89
imp 326 12887
imp 12888 89
imp 12889 89
all 12890
imp 12891 89
* 5 168
= 313 12893
imp 12894 89
all 12895
imp 12896 89
* 17 380
= 59 12898
imp 12899 89
all 12900
imp 12901 89
imp 12807 12902
imp 326 12903
all 12904
= 113 12893
imp 12906 89
all 12907
imp 12908 89
imp 12909 89
imp 12905 12910
imp 12911 89
imp 12912 89
imp 12897 12913
imp 12914 89
spec 12890 12172 1434
= 313 168
imp 12917 89
all 12918
imp 12919 89
spec 333 1 1434
spec 332 6 12921
mp 326 12922 1434
spec 317 5 1434
mp 12920 12923 12924
mp 12897 1434 12925
imp 12752 89
= 70 112
imp 12928 89
all 12929
imp 12930 89
= 70 148
imp 12932 89
all 12933
imp 12934 89
imp 12931 12935
spec 346 1 1434
spec 345 5 12937
spec 12936 168 12938
imp 445 494
imp 326 12940
spec 12941 1 1434
mp 326 12942 1434
spec 348 17 10223
spec 209 168 10221
mp 12807 12945 1434
mp 12927 12946 1434
mp 384 12944 12947
mp 361 12943 12948
mp 365 12939 12949
mp 12902 1434 12950
intro 12951
= 64 12893
spec 12900 5 1434
= 10344 12898
subst 2910 1 168 1434 3060
* 1 380
= 385 12957
spec 66 168 1434
spec 12958 5 12959
subst 12955 168 1 12956 12960
mp 12953 12954 12961
intro 12962
mp 12902 1434 12963
intro 12964
mp 12927 12952 12965
intro 12966
dne 12967
intro 12968
intro 12969
gen 12970
mp 12905 1434 12971
= 8 12893
imp 12973 89
all 12974
imp 12975 89
spec 6079 1 6080
spec 7827 12172 12977
mp 121 12978 1434
spec 356 1 1434
spec 355 6 12980
mp 12920 12981 12924
mp 12976 12979 12982
mp 12909 12972 12983
intro 12984
mp 12912 12926 12985
intro 12986
mp 12915 12916 12987
intro 12988
intro 12989
mp 121 1434 1434
intro 12991
intro 12992
mp 370 1434 12993
intro 12994
dne 12995
mp 121 12990 12996
intro 12997
mp 368 1434 1434
intro 12999
intro 13000
mp 370 1434 13001
intro 13002
dne 13003
mp 368 12998 13004
intro 13005
mp 371 1434 1434
intro 13007
intro 13008
mp 373 1434 13009
intro 13010
dne 13011
mp 371 13006 13012
intro 13013
mp 373 1434 6250
intro 13015
dne 13016
mp 326 13014 13017
intro 13018
mp 374 13019 1434
mp 12892 1434 13020
intro 13021
gen 13022
mp 376 1434 13023
intro 13024
dne 13025
intro 13026
gen 13027
mp 12820 12876 13028
gen 13029
mp 379 12803 13030
intro 13031
+ 8354 1
= 13033 69
imp 13034 89
all 13035
imp 13036 89
= 25 8354
imp 13038 89
all 13039
imp 13040 89
= 113 9198
imp 13042 89
all 13043
imp 13044 89
+ 9198 1
= 13046 5
imp 13047 89
all 13048
imp 13049 89
imp 13050 121
imp 13045 13051
spec 7828 8351 7829
spec 13052 59 13053
= 5 8351
imp 2909 121
spec 110 5 1434
spec 13056 8351 13057
= 1 8354
refl 8351
law 13060
subst 13059 8351 5 8377 13061
mp 13055 13058 13062
mp 13041 13054 13063
= 13046 148
imp 13065 89
all 13066
imp 13067 89
imp 326 13068
imp 10030 13069
= 147 9209
imp 13071 89
all 13072
imp 13073 89
imp 108 13074
imp 7878 13075
all 13076
= 5812 112
imp 13078 89
all 13079
imp 13080 89
+ 1618 1
= 13082 148
imp 13083 89
all 13084
imp 13085 89
imp 108 13086
imp 13081 13087
all 13088
all 13089
spec 157 5 1434
spec 13090 5 13091
spec 13077 51 13092
spec 13070 1 13093
mp 6285 13094 6287
mp 326 13095 1434
mp 13037 13064 13096
intro 13097
gen 13098
gen 13099
mp 357 13032 13100
intro 13101
+ 10943 1
= 13103 10941
imp 13104 89
all 13105
imp 13106 89
= 9076 18
imp 13108 89
all 13109
imp 13110 89
imp 13111 7825
all 13112
spec 166 5 1434
spec 13113 1 13114
spec 164 51 13115
= 169 10941
imp 13117 89
all 13118
imp 13119 89
= 13103 168
imp 13121 89
all 13122
imp 13123 89
+ 9360 1
= 13125 380
imp 13126 89
all 13127
imp 13128 89
= 13125 5
imp 13130 89
all 13131
imp 13132 89
imp 4180 13133
imp 13129 13134
+ 8531 1
= 13136 17
imp 13137 89
all 13138
imp 13139 89
= 13136 5
imp 13141 89
all 13142
imp 13143 89
imp 108 13144
imp 13140 13145
all 13146
spec 125 10941 1434
spec 13147 6 13148
spec 13135 10973 13149
= 10941 6
imp 10945 13133
spec 110 10941 1434
spec 13152 6 13153
subst 12752 6 8519 10962 12754
subst 10945 8519 6 13155 10942
mp 13151 13154 13156
mp 13124 13150 13157
= 7 10941
imp 13159 89
all 13160
imp 13161 89
= 740 168
imp 13163 89
all 13164
imp 13165 89
imp 186 4180
imp 13166 13167
spec 4193 193 4194
spec 13168 10973 13169
mp 173 13170 1434
= 193 10973
imp 10972 186
spec 110 193 1434
spec 13173 10973 13174
subst 10976 10973 313 10975 10990
subst 10972 313 10973 13176 10992
mp 13172 13175 13177
mp 13162 13171 13178
mp 13120 13158 13179
mp 13107 13116 13180
intro 13181
gen 13182
gen 13183
mp 350 13102 13184
intro 13185
= 8859 430
imp 13187 89
all 13188
imp 13189 89
* 112 64
= 13191 69
spec 13188 64 1434
* 127 1613
= 13194 1
* 335 5
* 9209 17
= 13197 10344
refl 13196
law 13199
subst 13198 335 17 1434 13200
= 1 13197
spec 9716 1 9717
spec 9244 5 13203
subst 13202 13196 13191 13204 13200
subst 13195 13196 69 13201 13205
mp 13192 13193 13206
intro 13207
mp 13190 1434 13208
intro 13209
gen 13210
mp 338 1434 13211
intro 13212
dne 13213
intro 13214
gen 13215
gen 13216
gen 13217
mp 347 13186 13218
intro 13219
+ 10506 1
= 13221 69
imp 13222 89
all 13223
imp 13224 89
= 313 10506
imp 13226 89
all 13227
imp 13228 89
= 13221 5
imp 13230 89
all 13231
imp 13232 89
imp 13233 326
imp 13229 13234
spec 12857 10506 12858
spec 13235 59 13236
= 51 10506
= 51 1
imp 13239 326
spec 110 51 1434
spec 13240 10506 13241
= 1 10506
refl 10506
law 13244
subst 13243 10506 51 10521 13245
mp 13238 13242 13246
mp 13229 13237 13247
= 13221 148
imp 13249 89
all 13250
imp 13251 89
imp 326 13252
imp 571 13253
= 7889 9209
imp 13255 89
all 13256
imp 13257 89
imp 108 13258
imp 441 13259
all 13260
spec 7904 5 7905
spec 13261 51 13262
spec 13254 1 13263
mp 322 13264 1434
mp 326 13265 1434
mp 13225 13248 13266
intro 13267
intro 13268
gen 13269
gen 13270
mp 334 13220 13271
intro 13272
imp 97 317
spec 175 0 1434
spec 13274 1 13275
mp 97 13276 9990
gen 13277
mp 318 13273 13278
intro 13279
= 51 251
imp 13281 89
all 13282
imp 13283 89
imp 13284 89
imp 249 13285
imp 13286 89
= 51 270
imp 13288 89
all 13289
imp 13290 89
imp 13291 89
imp 268 13292
imp 13293 89
= 51 289
imp 13295 89
all 13296
imp 13297 89
imp 13298 89
imp 287 13299
imp 13300 89
imp 13294 13301
imp 262 13302
all 13303
all 13304
imp 13287 89
imp 13305 13306
imp 13307 89
imp 13308 89
imp 13287 13309
imp 13310 89
imp 13311 89
all 13312
imp 13313 89
spec 310 51 1434
s 10506
= 243 13316
imp 13317 89
all 13318
imp 13319 89
* 1 13316
+ 13321 51
= 51 13322
imp 13323 89
all 13324
imp 13325 89
imp 13326 89
imp 13320 13327
imp 13328 89
* 168 51
s 13330
= 7 13331
imp 13332 89
all 13333
imp 13334 89
* 1 13331
+ 13336 5
= 51 13337
imp 13338 89
all 13339
imp 13340 89
imp 13341 89
imp 13335 13342
imp 13343 89
* 281 51
s 13345
= 280 13346
imp 13347 89
all 13348
imp 13349 89
* 1 13346
+ 13351 278
= 51 13352
imp 13353 89
all 13354
imp 13355 89
imp 13356 89
imp 13350 13357
imp 13358 89
imp 13344 13359
imp 262 13360
all 13361
all 13362
imp 13329 89
imp 13363 13364
imp 13365 89
imp 13366 89
imp 13329 13367
imp 13368 89
spec 13312 51 1434
+ 242 0
= 13371 13316
spec 13318 0 1434
= 13371 1
+ 51 51
= 1 13316
= 13316 1
= 1 13375
= 13375 1
+ 51 0
s 13380
= 13381 193
add0 51
law 13383
refl 13381
law 13385
subst 13382 13380 51 13384 13386
addS 51 0
law 13388
subst 13379 13381 242 13387 13389
refl 13375
law 13391
subst 13378 13375 242 13390 13392
= 13316 193
refl 13316
law 13395
subst 13394 10506 51 10521 13396
subst 13377 242 13375 13393 13397
subst 13376 13316 13375 13398 13396
+ 13375 0
add0 13375
law 13401
= 13371 10978
refl 13371
law 13404
subst 13403 242 13375 13393 13405
subst 13374 13400 13375 13402 13406
subst 13374 13375 13316 13399 13407
mp 13372 13373 13408
intro 13409
mp 13320 1434 13410
* 0 13316
+ 13412 51
= 51 13413
spec 13324 0 1434
= 1 13413
= 13413 1
+ 0 51
spec 3 51 1434
= 13413 10973
= 13412 1
* 0 13375
spec 49 13375 1434
= 13412 48
refl 13412
law 13425
subst 13424 13316 13375 13398 13426
subst 13421 13422 0 13423 13427
refl 13413
law 13429
subst 13420 13412 0 13428 13430
subst 13417 13418 51 13419 13431
subst 13416 13413 51 13432 13430
mp 13414 13415 13433
intro 13434
mp 13326 13411 13435
intro 13436
mp 13329 1434 13437
mp 13363 1434 6349
mp 13329 13439 13437
intro 13440
mp 13366 13438 13441
intro 13442
mp 13369 13370 13443
intro 13444
mp 13314 13315 13445
intro 13446
mp 312 13280 13447
intro 13448
mp 186 1434 7665
intro 13450
dne 13451
intro 13452
gen 13453
gen 13454
mp 241 13449 13455
intro 13456
imp 2910 89
spec 209 5 10221
imp 369 361
spec 206 5 1434
spec 13460 1 13461
mp 200 13462 1434
mp 204 13459 13463
spec 13056 1 13057
subst 2910 1 5 1434 3060
mp 104 13465 13466
mp 108 1434 13467
intro 13468
mp 13458 13464 13469
intro 13470
gen 13471
gen 13472
mp 237 13457 13473
intro 13474
imp 117 89
= 221 220
* 112 193
= 220 13478
= 17 112
imp 13479 13480
imp 1311 13481
= 13478 221
= 112 5
imp 13483 13484
imp 7825 13485
all 13486
spec 226 5 1434
spec 13487 17 13488
spec 13482 1 13489
imp 12884 445
spec 206 17 1434
spec 13491 5 13492
mp 13476 13493 1434
mp 457 13490 13494
* 112 6
= 1 13496
refl 220
law 13498
subst 13497 220 221 1434 13499
mp 13477 13495 13500
subst 3916 5 17 13501 3918
mp 37 1434 13502
intro 13503
= 13478 220
imp 13505 1477
imp 132 13506
* 127 193
= 13508 221
= 127 5
imp 13509 13510
imp 6076 13511
all 13512
spec 226 17 1434
spec 13513 5 13514
spec 13507 1 13515
mp 117 13516 1434
mp 222 13517 1434
mp 37 1434 13518
intro 13519
mp 13476 13504 13520
intro 13521
dne 13522
intro 13523
gen 13524
gen 13525
gen 13526
mp 230 13475 13527
intro 13528
= 12172 0
= 127 128
= 1 8537
refl 9364
law 13533
subst 13532 9364 112 9368 13534
subst 13531 0 1 12490 13535
subst 1604 113 17 1434 13536
intro 13537
= 12748 0
= 9027 0
imp 13540 191
spec 218 64 1434
spec 13541 1 13542
+ 1613 5
= 13544 1
= 1 12893
mulS 1 5
law 13547
refl 12172
law 13549
subst 13546 12172 12748 13548 13550
subst 13545 12172 0 1434 13551
mp 13539 13543 13552
mp 191 13538 13553
intro 13554
+ 13496 12172
+ 13496 0
= 13556 13557
+ 1 12893
= 13559 10978
= 12893 0
imp 13560 13561
+ 1 12898
= 13563 13
= 12898 5
imp 13564 13565
all 13566
spec 46 12172 1434
spec 13567 0 13568
spec 13562 13496 13569
* 127 168
+ 13571 12893
= 13572 1
* 113 6
* 5891 168
= 13575 1
* 17 6
* 112 168
= 13578 1
+ 13571 0
= 1 13580
add0 13496
law 13582
refl 13557
law 13584
subst 13581 13557 13496 13583 13585
= 1 13571
refl 13496
law 13588
subst 13587 13496 13577 1434 13589
subst 13579 13496 13557 13586 13590
* 1 168
= 13575 13592
refl 13574
law 13594
subst 13593 113 17 1434 13595
subst 13576 13577 13557 13591 13596
+ 8986 112
+ 64 13598
+ 1 13599
= 1 13575
* 6086 8519
+ 5 127
* 13603 10925
= 13604 1
+ 1 64
+ 13606 13598
+ 11205 1
+ 5 9027
= 13608 13609
spec 22 64 8300
spec 13610 13598 13611
* 1 8519
* 112 8519
+ 13613 13614
* 5 10925
* 127 10925
+ 13616 13617
= 13618 1
+ 13606 13614
+ 11205 13617
= 13621 13608
= 13617 1
+ 112 8986
spec 8756 8986 8757
+ 9198 148
* 127 51
+ 13627 146
= 13628 1
+ 112 148
+ 127 146
= 13631 128
refl 13630
law 13633
subst 13632 148 8986 9741 13634
= 13628 11515
spec 53 112 1434
refl 13626
law 13638
subst 13636 9198 112 13637 13639
subst 13629 13630 13624 13635 13640
* 127 313
+ 13627 8859
= 13642 13643
spec 11283 51 11284
spec 13644 5 13645
subst 13623 13626 13624 13641 13646
subst 13623 13624 13598 13625 13647
refl 13620
law 13649
subst 13622 13614 13598 13648 13650
+ 1 13617
= 13618 13652
= 13616 1
+ 52 64
+ 8351 1613
+ 1 1613
= 13656 13657
refl 13655
law 13659
subst 13658 52 1 8413 13660
spec 8420 5 8421
subst 13654 13655 13606 13661 13662
refl 13615
law 13664
subst 13653 13613 13606 13663 13665
subst 13619 13620 13607 13651 13666
* 13603 1
+ 59 8859
= 13668 13669
spec 79 112 8431
spec 13670 8519 13671
subst 13605 13615 13607 13667 13672
subst 13605 13607 13600 13612 13673
* 6086 6
* 13603 168
= 13676 13668
refl 13675
law 13678
subst 13677 6 8519 10962 13679
spec 8756 1 8757
subst 13593 113 6086 13681 13595
subst 13576 13675 13602 13680 13682
subst 13576 13602 13600 13674 13683
subst 13601 13574 13600 13684 13595
+ 13598 13606
+ 9009 127
+ 13687 11205
= 13688 1
+ 64 112
+ 1 13690
+ 8986 13691
+ 1613 127
+ 5 13693
+ 9009 13694
= 13695 1
+ 8986 13690
+ 1 13697
+ 9009 13693
+ 5 13699
= 13700 8
+ 9009 9027
+ 1613 10376
= 13702 13703
spec 11407 64 11408
spec 13704 112 13705
refl 13698
law 13707
subst 13701 13697 13599 13706 13708
spec 11407 1 11408
spec 10378 13690 13710
subst 13696 13698 13600 13709 13711
+ 112 13606
+ 8986 13713
+ 127 11205
+ 9009 13715
= 13716 10376
= 13715 1
+ 112 64
+ 1 13719
+ 127 1613
+ 5 13721
= 13722 8
spec 8756 64 8757
refl 13720
law 13725
subst 13723 13719 13690 13724 13726
spec 8778 64 8779
subst 13718 13720 13691 13727 13728
refl 13714
law 13730
subst 13717 13713 13691 13729 13731
+ 13687 1
+ 9009 128
= 13733 13734
+ 9124 5
+ 13736 1
= 13737 11403
all 13738
spec 23 8986 1434
spec 13739 112 13740
spec 13735 13606 13741
subst 13689 13714 13692 13732 13742
subst 13689 13692 13600 13712 13743
+ 13598 12172
+ 13687 12893
= 13746 13733
= 12893 1
= 12893 59
subst 13749 6 8519 10962 13550
subst 13748 13613 13606 13663 13750
refl 13745
law 13752
subst 13747 12172 13606 13751 13753
= 13572 13559
= 13571 1
= 13571 8859
subst 13757 6 8519 10962 13589
subst 13756 13614 13598 13648 13758
refl 13556
law 13760
subst 13755 13496 13598 13759 13761
subst 13573 13745 13686 13754 13762
subst 13573 13686 13600 13744 13763
subst 13573 13600 13574 13685 13764
subst 13573 13574 13557 13597 13765
mp 13558 13570 13766
mp 13530 13555 13767
mp 1477 1434 13768
intro 13769
gen 13770
mp 116 1434 13771
intro 13772
dne 13773
intro 13774
intro 13775
gen 13776
gen 13777
gen 13778
mp 227 13529 13779
intro 13780
+ 5 193
= 13782 0
= 193 0
imp 13783 13784
imp 217 13785
all 13786
= 10978 0
= 0 0
imp 13788 13789
ind 217
refl 0
law 13792
intro 13793
mp 13790 13791 13794
= 9 0
nz 8
law 13797
s 18
= 13799 1
+ 17 6
= 1 13801
addS 5 1
law 13803
refl 13782
law 13805
subst 13802 13782 9 13804 13806
subst 13800 13782 0 1434 13807
mp 13796 13798 13808
intro 13809
dne 13810
intro 13811
intro 13812
gen 13813
mp 13787 13795 13814
gen 13815
mp 219 13781 13816
intro 13817
spec 4193 1 4194
spec 9984 5 13819
spec 5210 1 5211
mp 108 13821 1434
mp 187 13822 1434
mp 186 13820 13823
mp 204 13824 1434
mp 6330 6331 13825
intro 13826
dne 13827
intro 13828
intro 13829
gen 13830
gen 13831
mp 215 13818 13832
intro 13833
mp 192 12487 1434
spec 1303 1 1434
+ 636 5
= 13837 1
= 1 133
refl 135
law 13840
subst 13839 135 17 1434 13841
subst 3802 17 135 13842 3810
= 13837 128
+ 51 6086
+ 112 193
+ 127 6
= 1 13847
= 13847 1
+ 112 313
+ 127 8519
= 13851 1
+ 51 113
+ 51 5891
= 13854 313
refl 13853
law 13856
subst 13855 113 6086 13681 13857
+ 127 313
+ 51 128
= 13859 13860
spec 8768 51 8769
spec 13861 1 13862
subst 13852 13853 13845 13858 13863
= 13847 128
refl 13846
law 13866
subst 13865 193 313 10992 13867
subst 13849 13850 13845 13864 13868
subst 13848 13846 13845 13869 13867
+ 9153 1
+ 8500 5
= 13872 1
+ 8500 1
= 13874 13860
spec 10391 112 10392
spec 13875 1 13876
subst 13873 13853 13845 13858 13877
= 13837 13
refl 740
law 13880
subst 13879 380 9153 9378 13881
subst 13838 13871 13845 13878 13882
subst 13838 13845 13846 13870 13883
subst 13844 193 5 11726 13884
subst 13838 135 17 13843 13885
mp 1264 13836 13886
intro 13887
mp 1305 1434 13888
intro 13889
gen 13890
mp 196 13835 13891
intro 13892
dne 13893
mp 1267 1434 13894
intro 13895
= 112 113
= 1 9364
refl 10948
law 13899
subst 13898 10948 17 11353 13900
subst 13897 0 1 12490 13901
subst 4477 25 5 1434 13902
mp 37 1434 13903
intro 13904
dne 13905
mp 1267 1434 13906
intro 13907
mp 192 13896 13908
intro 13909
dne 13910
mp 1267 1434 13911
intro 13912
gen 13913
mp 107 1434 13914
intro 13915
dne 13916
intro 13917
intro 13918
gen 13919
gen 13920
mp 211 13834 13921
intro 13922
= 8 168
imp 13924 89
all 13925
imp 13926 89
imp 238 13927
all 13928
imp 206 13929
all 13930
imp 97 89
imp 13932 12823
all 13933
ind 206
mp 97 1434 9990
intro 13936
dne 13937
intro 13938
gen 13939
mp 13934 13935 13940
= 25 380
imp 13942 89
all 13943
imp 13944 89
spec 175 1 1434
spec 174 17 13946
spec 13491 1 1434
= 637 6
imp 13949 89
all 13950
imp 13951 89
imp 710 13952
spec 175 17 1434
spec 13953 1 13954
mp 121 13955 1434
subst 4190 193 5 11726 13956
mp 1267 1434 13957
intro 13958
mp 369 13948 13959
mp 361 13947 13960
subst 12880 193 5 11726 13961
mp 13945 1434 13962
intro 13963
gen 13964
mp 196 13835 13965
intro 13966
dne 13967
mp 13927 1434 13968
intro 13969
spec 97 6 1434
subst 12807 0 1 12490 13971
mp 13927 1434 13972
intro 13973
mp 192 13970 13974
intro 13975
dne 13976
intro 13977
gen 13978
intro 13979
gen 13980
mp 13931 13941 13981
mp 207 13923 13982
intro 13983
imp 13784 89
= 6 193
imp 13986 89
all 13987
imp 13988 89
imp 13985 13989
imp 198 13990
all 13991
imp 13789 89
= 0 193
imp 13994 89
all 13995
imp 13996 89
imp 13993 13997
ind 198
mp 13789 1434 13793
intro 14000
dne 14001
intro 14002
mp 13998 13999 14003
= 193 193
spec 13987 1 1434
refl 193
law 14007
mp 14005 14006 14008
intro 14009
intro 14010
intro 14011
gen 14012
mp 13992 14004 14013
mp 199 13984 14014
intro 14015
mp 186 13820 1434
spec 110 1 1434
spec 109 5 14018
subst 3916 5 1 1434 3918
mp 2910 14019 14020
mp 204 14017 14021
mp 6330 6331 14022
intro 14023
intro 14024
gen 14025
gen 14026
mp 190 14016 14027
intro 14028
nz 1
law 14030
= 13782 10946
+ 1 6
= 14033 10978
= 6 0
imp 14034 14035
+ 1 168
= 14037 13
= 168 5
imp 14038 14039
all 14040
spec 46 193 1434
spec 14041 0 14042
spec 14036 5 14043
= 13801 1
= 1 10948
refl 10946
law 14047
subst 14046 10946 5 10952 14048
subst 10924 5 10946 14049 1434
+ 17 8519
= 14051 1
+ 17 313
= 14053 10934
spec 8609 51 8610
spec 14054 1 14055
subst 14052 9842 10921 10932 14056
= 13801 25
subst 14058 193 313 10992 13806
subst 14045 9841 10921 14057 14059
subst 14045 10921 7 10967 14060
subst 14045 7 10946 14050 14061
mp 14032 14044 14062
mp 13784 14031 14063
mp 89 1434 14064
intro 14065
gen 14066
mp 179 1434 14067
intro 14068
dne 14069
intro 14070
gen 14071
mp 182 14029 14072
intro 14073
spec 13164 1 1434
+ 380 5
= 14076 193
= 1 135
refl 25
law 14079
subst 14078 25 5 1434 14080
subst 3916 5 25 14081 3918
= 14076 1
+ 51 42
s 25
s 135
= 1 14086
= 14086 1
+ 42 51
+ 5 112
+ 14090 51
= 14091 1
+ 1 10925
spec 9843 17 9845
+ 1 10943
+ 5 9360
= 14096 8
refl 14095
law 14098
subst 14097 10943 10925 11348 14099
+ 14090 1
= 14101 8607
spec 22 17 8300
spec 14102 51 14103
subst 14092 14095 14093 14100 14104
subst 14092 14093 14084 14094 14105
s 42
= 1 14091
+ 42 0
s 14109
+ 14090 0
s 14111
= 14112 193
add0 42
law 14114
refl 14110
law 14116
subst 14113 14109 42 14115 14117
addS 42 0
law 14119
subst 14092 14110 14107 14118 14120
refl 14089
law 14122
subst 14108 14089 14107 14121 14123
= 14086 193
spec 6087 1 6088
refl 14085
law 14127
subst 14125 25 42 14126 14128
subst 14088 14107 14089 14124 14129
subst 14088 14089 14084 14106 14130
subst 14087 14085 14084 14131 14128
+ 9153 5
= 14133 1
+ 51 135
= 14135 313
refl 10934
law 14137
subst 14136 25 42 14126 14138
= 13871 13853
spec 10391 17 10392
spec 14140 1 14141
subst 14134 10934 14084 14139 14142
= 14076 13
refl 169
law 14145
subst 14144 168 10925 11363 14146
subst 14083 10933 14084 14143 14147
subst 14083 14084 14085 14132 14148
subst 14077 25 5 14082 14149
mp 170 14075 14150
intro 14151
mp 13166 1434 14152
intro 14153
gen 14154
mp 107 1434 14155
intro 14156
dne 14157
intro 14158
gen 14159
gen 14160
mp 176 14074 14161
intro 14162
spec 130 1 1434
+ 113 5
= 14165 18
= 9076 113
= 5891 112
imp 14167 14168
= 5764 8
= 5763 5
imp 14170 14171
all 14172
spec 40 113 1434
spec 14173 17 14174
spec 14169 5 14175
+ 5891 17
= 14177 1
+ 1 14090
+ 133 5
= 1 14180
= 14180 1
+ 17 127
+ 14183 5
= 14184 1
+ 5 6086
spec 32 112 8625
+ 17 5891
= 14188 25
refl 8607
law 14190
subst 14189 113 6086 13681 14191
+ 14183 1
+ 17 128
= 14193 14194
spec 8258 112 8259
spec 14195 1 14196
subst 14185 8607 14186 14192 14197
subst 14185 14186 14179 14187 14198
= 14180 13
spec 8756 5 8757
refl 159
law 14202
subst 14200 135 14090 14201 14203
subst 14182 14101 14179 14199 14204
subst 14181 159 14179 14205 14203
+ 6086 5
+ 13603 17
= 14208 1
+ 1 135
+ 5 133
= 14211 8
refl 14210
law 14213
subst 14212 135 14090 14201 14214
+ 13603 1
= 14216 8777
spec 22 112 8300
spec 14217 5 14218
subst 14209 14210 14179 14215 14219
= 14177 42
refl 14165
law 14222
subst 14221 113 6086 13681 14223
subst 14178 14207 14179 14220 14224
subst 14178 14179 159 14206 14225
subst 14178 159 18 1434 14226
mp 14166 14176 14227
mp 114 14164 14228
intro 14229
mp 132 1434 14230
intro 14231
gen 14232
mp 162 1434 14233
intro 14234
dne 14235
intro 14236
gen 14237
gen 14238
gen 14239
mp 167 14163 14240
intro 14241
* 446 112
+ 14243 1
= 14244 146
imp 14245 89
all 14246
imp 14247 89
* 590 127
+ 14249 1
= 14250 14243
imp 14251 89
all 14252
imp 14253 89
+ 8986 8859
+ 14243 14255
= 14256 146
spec 14252 14255 1434
+ 9009 64
+ 14249 14259
= 14260 1647
= 1 8149
refl 553
law 14263
subst 14262 553 127 1434 14264
subst 3293 127 553 14265 3457
* 8149 5
+ 9009 14267
+ 14249 14268
* 8149 1
= 14269 14270
= 1 5891
refl 113
law 14273
subst 14272 113 17 1434 14274
subst 3802 17 113 14275 3810
= 14269 1
+ 8986 9124
+ 3225 14278
+ 64 14279
* 553 113
* 8149 5891
= 1 14282
= 14282 1
+ 5 446
* 14285 6086
+ 17 590
* 14287 13603
= 14288 1
+ 64 8986
+ 3225 9124
+ 14290 14291
+ 1613 9009
* 127 590
+ 2834 14294
+ 14293 14295
= 14296 1
+ 8986 14291
+ 64 14298
+ 9009 14295
+ 1613 14300
= 14301 9027
+ 9009 8228
+ 2834 10376
= 14303 14304
spec 11407 3225 11408
spec 14305 9124 14306
refl 14299
law 14308
subst 14302 14298 14279 14307 14309
+ 14293 1
= 14311 13703
spec 9144 8986 9145
spec 14312 14291 14313
subst 14297 14299 14280 14310 14314
* 5 6086
* 446 6086
+ 14316 14317
* 17 13603
* 590 13603
+ 14319 14320
= 14321 1
+ 14290 14317
+ 14293 14320
= 14324 14311
= 14320 1
+ 8516 14243
+ 2842 14249
= 14328 1
+ 3225 14243
+ 2834 14249
= 14331 8228
spec 1624 112 1625
refl 14330
law 14334
subst 14332 14243 9124 14333 14335
+ 1 14249
= 14328 14337
refl 14327
law 14339
subst 14338 8516 3225 8841 14340
subst 14329 14330 14291 14336 14341
* 590 8
+ 2842 1596
= 14343 14344
* 597 8
+ 1657 1595
= 14346 14347
all 14348
spec 74 446 1434
spec 14349 1 14350
spec 14345 112 14351
subst 14326 14327 14291 14342 14352
refl 14323
law 14354
subst 14325 14317 14291 14353 14355
+ 1 14320
= 14321 14357
= 14319 1
+ 59 8986
+ 69 9009
= 14361 11227
refl 14360
law 14363
subst 14362 59 64 10436 14364
spec 8368 1 8369
spec 72 112 14366
subst 14359 14360 14290 14365 14367
refl 14318
law 14369
subst 14358 14316 14290 14368 14370
subst 14322 14323 14292 14356 14371
* 14287 1
+ 70 1596
= 14373 14374
* 135 1
+ 335 59
= 14376 14377
all 14378
spec 80 5 1434
spec 14379 446 14380
spec 14375 6086 14381
subst 14289 14318 14292 14372 14382
subst 14289 14292 14280 14315 14383
* 14285 113
* 14287 5891
= 14386 14373
refl 14385
law 14388
subst 14387 113 6086 13681 14389
* 1 5891
= 14282 14391
spec 8462 5 8463
refl 14281
law 14394
subst 14392 553 14285 14393 14395
subst 14284 14385 14286 14390 14396
subst 14284 14286 14280 14384 14397
subst 14283 14281 14280 14398 14395
+ 3225 8986
+ 64 14400
+ 9124 14401
+ 2834 9009
+ 1613 14403
+ 14294 14404
= 14405 1
+ 9124 14400
+ 64 14407
+ 14294 14403
+ 1613 14409
= 14410 9027
= 14409 1
+ 9124 8986
+ 3225 14413
+ 14294 9009
+ 2834 14415
= 14416 8228
+ 14294 1
+ 1 14294
= 14418 14419
spec 15 9124 1434
spec 14420 8986 14421
refl 14414
law 14423
subst 14417 14413 14278 14422 14424
+ 14294 8228
+ 2834 14418
= 14426 14427
* 446 597
+ 14429 8
+ 14429 1
+ 5 14431
= 14430 14432
all 14433
spec 34 9124 1434
spec 14434 3225 14435
spec 14428 8986 14436
subst 14412 14414 14279 14425 14437
refl 14408
law 14439
subst 14411 14407 14279 14438 14440
+ 14294 9027
+ 1613 14418
= 14442 14443
spec 14434 64 14435
spec 14444 14400 14445
subst 14406 14408 14280 14441 14446
* 553 1
+ 8986 14448
+ 9124 14449
+ 14294 14268
= 14451 14418
= 14268 1
+ 64 3225
+ 8986 14454
+ 1613 2834
+ 9009 14456
= 14457 1
+ 8986 3225
+ 64 14459
+ 9009 2834
+ 1613 14461
= 14462 9027
spec 11228 3225 11229
refl 14460
law 14465
subst 14463 14459 14400 14464 14466
spec 13704 3225 13705
subst 14458 14460 14401 14467 14468
= 14268 10376
= 14267 1
* 14285 1
* 14287 5
= 14473 1
+ 59 8516
+ 69 2842
= 14476 1
+ 64 8516
+ 1613 2842
= 14479 9027
refl 14478
law 14481
subst 14480 8516 3225 8841 14482
= 14476 8845
refl 14475
law 14485
subst 14484 59 64 10436 14486
subst 14477 14478 14454 14483 14487
spec 14375 1 14381
subst 14474 14475 14454 14488 14489
= 14267 64
refl 14448
law 14492
subst 14491 553 14285 14393 14493
subst 14471 14472 14454 14490 14494
refl 14449
law 14496
subst 14470 14448 14454 14495 14497
subst 14453 14455 14401 14469 14498
refl 14450
law 14500
subst 14452 14449 14401 14499 14501
+ 1 14268
= 14269 14503
+ 14243 14449
refl 14505
law 14506
subst 14504 14243 9124 14333 14507
subst 14277 14450 14402 14502 14508
subst 14277 14402 14280 14447 14509
subst 14277 14280 14281 14399 14510
subst 14271 113 17 14276 14511
subst 14261 553 127 14266 14512
mp 14257 14258 14513
intro 14514
mp 14254 1434 14515
intro 14516
gen 14517
mp 116 1434 14518
intro 14519
dne 14520
mp 14248 1434 14521
intro 14522
gen 14523
mp 131 1434 14524
intro 14525
dne 14526
intro 14527
intro 14528
gen 14529
gen 14530
gen 14531
gen 14532
mp 158 14242 14533
intro 14534
+ 1177 1
= 14536 133
imp 14537 89
all 14538
imp 14539 89
+ 590 127
+ 14541 1
= 14542 1177
imp 14543 89
all 14544
imp 14545 89
+ 1177 8
= 14547 133
spec 14544 8 1434
+ 14541 18
= 14550 6086
+ 8149 1
= 14550 14552
= 14550 1
+ 112 446
+ 5 14555
+ 1 14556
+ 553 113
+ 8149 5891
= 1 14559
= 14559 1
+ 14285 6086
+ 14287 13603
= 14563 1
+ 1 14555
+ 5 14565
spec 32 14555 8625
+ 446 6086
+ 5 14568
+ 590 13603
+ 17 14570
= 14571 25
= 14570 1
+ 1 1177
+ 5 14541
= 14575 8
spec 8462 112 8463
refl 14574
law 14578
subst 14576 1177 14555 14577 14579
+ 590 8
+ 5 1030
= 14581 14582
+ 597 8
+ 5 4164
= 14584 14585
all 14586
spec 34 446 1434
spec 14587 1 14588
spec 14583 112 14589
subst 14573 14574 14565 14580 14590
refl 14569
law 14592
subst 14572 14568 14565 14591 14593
+ 14287 1
+ 17 1030
= 14595 14596
spec 8258 446 8259
spec 14597 6086 14598
subst 14564 14569 14566 14594 14599
subst 14564 14566 14557 14567 14600
+ 14285 113
+ 14287 5891
= 14603 14595
refl 14602
law 14605
subst 14604 113 6086 13681 14606
+ 1 5891
= 14559 14608
refl 14558
law 14610
subst 14609 553 14285 14393 14611
subst 14561 14602 14562 14607 14612
subst 14561 14562 14557 14601 14613
subst 14560 14558 14557 14614 14611
+ 14555 13
+ 127 590
+ 14617 8309
= 14618 1
+ 1 14285
+ 112 14620
+ 5 14287
+ 127 14622
= 14623 1
+ 112 14285
+ 1 14625
+ 127 14287
+ 5 14627
= 14628 8
+ 127 25
= 14630 14194
spec 8768 5 8769
spec 14631 446 14632
refl 14626
law 14634
subst 14629 14625 14556 14633 14635
spec 8778 14285 8779
subst 14624 14626 14557 14636 14637
+ 446 13
+ 112 14639
+ 590 8309
+ 127 14641
= 14642 128
= 14641 1
+ 1 553
+ 5 8149
= 14646 8
refl 14645
law 14648
subst 14647 553 14285 14393 14649
spec 14583 5 14589
subst 14644 14645 14620 14650 14651
refl 14640
law 14653
subst 14643 14639 14620 14652 14654
+ 14617 1
+ 127 1030
= 14656 14657
+ 553 1
= 14659 8765
all 14660
spec 23 112 1434
spec 14661 446 14662
spec 14658 13 14663
subst 14619 14640 14621 14655 14664
subst 14619 14621 14557 14638 14665
+ 14555 8
+ 14617 18
= 14668 14656
refl 14667
law 14670
subst 14669 8 13 8567 14671
+ 1 18
= 14550 14673
refl 14547
law 14675
subst 14674 1177 14555 14577 14676
subst 14554 14667 14616 14672 14677
subst 14554 14616 14557 14666 14678
subst 14554 14557 14558 14615 14679
subst 14553 113 17 14276 14680
subst 14551 553 127 14266 14681
mp 14548 14549 14682
intro 14683
mp 14546 1434 14684
intro 14685
gen 14686
mp 116 1434 14687
intro 14688
dne 14689
mp 14540 1434 14690
intro 14691
gen 14692
mp 131 1434 14693
intro 14694
dne 14695
intro 14696
intro 14697
gen 14698
gen 14699
gen 14700
gen 14701
mp 145 14535 14702
intro 14703
= 8776 17
spec 13079 8 1434
+ 446 18
= 14707 1
= 14707 13
= 1 5763
subst 14710 5891 112 1434 5898
refl 112
law 14712
subst 10177 112 5891 14711 14713
+ 1 13603
+ 5763 5
= 1 14716
= 14716 1
+ 6083 5
= 14719 1
+ 5 3432
spec 32 127 8625
+ 17 553
= 14723 25
spec 8532 1 8533
refl 8777
law 14726
subst 14724 128 3432 14725 14727
+ 6083 1
+ 17 5812
= 14729 14730
spec 8258 127 8259
spec 14731 1 14732
subst 14720 8777 14721 14728 14733
subst 14720 14721 14715 14722 14734
= 14716 13
spec 8532 5 8533
refl 9076
law 14738
subst 14736 5891 13603 14737 14739
subst 14718 14216 14715 14735 14740
subst 14717 9076 14715 14741 14739
+ 127 13
+ 446 8309
= 14744 1
+ 5 5763
= 14746 8
refl 14608
law 14748
subst 14747 5891 13603 14737 14749
all 14583
spec 34 127 1434
spec 14751 1 14752
spec 8767 5 14753
subst 14745 14608 14715 14750 14754
= 14707 5812
refl 8776
law 14757
subst 14756 8 13 8567 14758
subst 14708 14743 14715 14755 14759
subst 14708 14715 9076 14742 14760
subst 14709 5891 112 14714 14761
subst 14708 113 17 14276 14762
mp 14705 14706 14763
intro 14764
mp 13081 1434 14765
intro 14766
gen 14767
mp 116 1434 14768
intro 14769
dne 14770
mp 7825 1434 14771
intro 14772
gen 14773
mp 116 1434 14774
intro 14775
dne 14776
intro 14777
intro 14778
gen 14779
gen 14780
gen 14781
mp 126 14704 14782
intro 14783
= 10946 1
spec 106 0 1434
= 10948 1
subst 14787 5 1 1434 10952
mp 14785 14786 14788
intro 14789
intro 14790
gen 14791
gen 14792
mp 111 14784 14793
intro 14794
= 10973 193
spec 100 51 1434
= 1 6
subst 14798 193 313 10992 14008
subst 10977 313 193 14799 10975
mp 14796 14797 14800
intro 14801
gen 14802
mp 103 14795 14803
intro 14804
spec 95 1 1434
spec 3 1 1434
mp 3 14806 14807
intro 14808
gen 14809
mp 98 14805 14810
intro 14811
= 10978 1
spec 90 0 1434
mp 14813 14814 10982
intro 14815
gen 14816
mp 93 14812 14817
intro 14818
* 69 193
* 17 221
= 14820 14821
imp 84 14822
all 14823
* 59 0
* 1 0
* 5 14826
= 14825 14827
ind 84
* 69 0
= 14830 1
* 5 0
* 17 0
= 14833 70
= 1 14832
mul0 1
law 14836
refl 14826
law 14838
subst 14835 14826 0 14837 14839
refl 14832
law 14841
subst 14834 0 14826 14840 14842
= 1 14833
mul0 5
law 14845
subst 14844 14832 0 14846 14842
subst 1490 14832 14827 14843 14847
mul0 59
law 14849
subst 14831 0 14827 14848 14850
mp 14828 14829 14851
* 430 6
= 14853 1
+ 82 69
* 430 5
+ 14856 430
= 14857 1
+ 83 69
+ 11649 430
= 14860 1
+ 59 5
* 17 14862
+ 69 17
* 112 14864
= 14865 335
= 1 13577
mulS 5 1
law 14868
refl 221
law 14870
subst 14867 221 14862 14869 14871
refl 14863
law 14873
subst 14866 14862 221 14872 14874
= 1 14865
+ 69 1
* 112 14877
+ 11649 335
= 14878 14879
spec 9212 59 9213
spec 14880 5 14881
subst 14876 14863 14859 14882 14874
subst 14861 14863 14821 14875 14883
= 14857 10730
refl 14855
law 14886
subst 14885 82 83 1434 14887
subst 14858 14859 14821 14884 14888
mulS 69 1
law 14890
subst 14854 14855 14821 14889 14891
intro 14892
gen 14893
mp 14824 14852 14894
gen 14895
gen 14896
mp 87 14819 14897
intro 14898
+ 112 17
* 14900 5
= 14901 1
* 1 18
* 5 14900
= 14904 1
+ 10344 64
+ 8986 1613
= 14907 1
+ 70 64
+ 148 1613
+ 148 1
= 14910 14911
spec 66 1 1434
spec 65 5 14913
refl 14909
law 14915
subst 14912 64 59 14914 14916
= 14907 13657
spec 65 17 14913
refl 14906
law 14920
subst 14918 10344 70 14919 14921
subst 14908 14909 77 14917 14922
* 5 113
+ 8986 59
= 14924 14925
spec 73 17 8405
spec 14926 5 14927
subst 14905 14906 77 14923 14928
* 14900 1
* 1 14900
= 14930 14931
spec 66 18 1434
spec 14932 1 14933
subst 14902 14903 77 14929 14934
gen 14935
gen 14936
gen 14937
mp 81 14899 14938
intro 14939
* 17 13782
+ 69 220
= 14941 14942
imp 72 14943
all 14944
* 5 10978
+ 59 14832
= 14946 14947
ind 72
* 17 10946
= 14950 1
= 69 1
+ 59 0
+ 69 0
= 14954 14877
refl 14953
law 14956
subst 14955 0 14832 14847 14957
= 1 14954
add0 59
law 14960
subst 14959 14953 59 14961 14957
subst 14952 14953 14947 14958 14962
= 14950 70
refl 14946
law 14965
subst 14964 10978 1 10982 14966
subst 14951 59 14947 14963 14967
mp 14948 14949 14968
* 112 13801
= 14970 1
* 17 9
* 112 13799
= 14973 1
+ 68 17
* 112 18
+ 14976 112
= 14977 1
+ 71 17
+ 430 148
+ 14980 112
= 14981 1
+ 70 17
+ 69 14983
+ 148 112
+ 430 14985
+ 430 1
= 14986 14987
mulS 17 1
law 14989
subst 13497 220 14983 14990 13499
refl 14984
law 14992
subst 14988 14983 220 14991 14993
+ 14980 1
+ 430 14911
= 14995 14996
+ 3105 5
+ 14998 1
+ 3105 8
= 14999 15000
all 15001
spec 23 69 1434
spec 15002 70 15003
spec 14997 17 15004
subst 14982 14984 14942 14994 15005
= 14977 6086
refl 14975
law 15008
subst 15007 68 71 1434 15009
subst 14978 14979 14942 15006 15010
mulS 17 8
law 15012
subst 14974 14975 14942 15011 15013
= 14970 335
refl 14941
law 15016
subst 15015 13782 9 13804 15017
subst 14971 14972 14942 15014 15018
intro 15019
gen 15020
mp 14945 14969 15021
gen 15022
gen 15023
mp 75 14940 15024
intro 15025
= 221 12510
imp 65 15027
all 15028
= 14826 48
ind 65
= 14832 1
* 0 5
= 1 15033
spec 49 1 1434
refl 48
law 15036
subst 15034 48 0 15035 15037
subst 15032 0 48 15038 14837
mp 15030 15031 15039
= 13577 1
= 14864 1
+ 64 5
= 1 5226
spec 62 1 1434
spec 61 5 15045
refl 12510
law 15047
subst 15044 12510 15043 15046 15048
= 14864 42
refl 14862
law 15051
subst 15050 59 64 1434 15052
subst 15042 15043 12510 15049 15053
subst 15041 14862 12510 15054 14869
intro 15055
gen 15056
mp 15029 15040 15057
gen 15058
mp 67 15026 15059
intro 15060
* 6 193
+ 221 193
= 15062 15063
imp 61 15064
all 15065
+ 14826 0
= 12633 15067
ind 61
= 12637 1
+ 14832 0
= 1 15071
add0 14826
law 15073
refl 15067
law 15075
subst 15072 15067 14826 15074 15076
subst 1490 14826 15067 15077 14840
subst 15070 0 15067 15078 12641
mp 15068 15069 15079
* 168 6
= 15081 1
+ 278 168
= 15083 1
+ 60 6
+ 69 5
+ 15086 168
= 15087 1
+ 60 5
s 15089
+ 15086 17
s 15091
= 15092 1
+ 14862 1
s 15094
+ 14864 5
s 15096
= 15097 1
+ 14862 193
+ 14864 6
= 15100 14033
refl 15099
law 15102
subst 15101 14862 221 14872 15103
= 1 15100
addS 14862 1
law 15106
subst 15105 15099 15095 15107 15103
subst 15098 15099 15063 15104 15108
= 15092 193
+ 15086 1
+ 14877 5
= 15111 15112
+ 523 1
+ 14987 5
= 15114 15115
all 15116
spec 29 59 1434
spec 15117 1 15118
spec 15113 5 15119
refl 15090
law 15121
subst 15110 15089 15094 15120 15122
subst 15093 15095 15063 15109 15123
addS 60 5
law 15125
subst 15088 15090 15063 15124 15126
= 15083 14037
subst 15128 58 60 1434 12761
subst 15084 15085 15063 15127 15129
mulS 6 1
law 15131
subst 15082 12759 15063 15130 15132
intro 15133
gen 15134
mp 15066 15080 15135
gen 15136
mp 63 15061 15137
intro 15138
* 51 193
= 15140 193
imp 56 15141
all 15142
* 51 0
= 15144 0
ind 56
mul0 51
law 15147
mp 15145 15146 15148
* 51 6
= 15150 1
+ 55 51
+ 244 51
= 15153 1
+ 55 0
s 15155
+ 244 0
s 15157
= 15158 1
s 55
= 245 193
refl 15160
law 15162
subst 15161 55 1 1434 15163
= 15158 193
add0 55
law 15166
refl 15156
law 15168
subst 15165 15155 55 15167 15169
subst 15159 15160 193 15164 15170
addS 55 0
law 15172
subst 15154 15156 193 15171 15173
mulS 51 1
law 15175
subst 15151 15152 193 15174 15176
intro 15177
gen 15178
mp 15143 15149 15179
mp 57 15139 15180
intro 15181
= 8351 1
+ 14826 1
+ 14832 5
= 15185 1
= 15185 13
refl 15184
law 15188
subst 15187 14826 0 14837 15189
subst 15186 2 1 14807 15190
mulS 1 0
law 15192
subst 15183 15184 1 15191 15193
gen 15194
mp 54 15182 15195
intro 15196
* 0 193
= 15198 0
imp 49 15199
all 15200
* 0 0
= 15202 0
ind 49
mul0 0
law 15205
mp 15203 15204 15206
* 0 6
= 15208 1
+ 48 0
+ 15033 0
= 15211 1
add0 48
law 15213
subst 15212 48 0 1434 15214
mulS 0 1
law 15216
subst 15209 15210 0 15215 15217
intro 15218
gen 15219
mp 15201 15207 15220
mp 50 15197 15221
intro 15222
= 113 25
imp 15224 1477
= 128 8
imp 15226 13510
all 15227
spec 40 17 1434
spec 15228 5 15229
spec 15225 1 15230
= 135 1
= 14090 1
spec 14 5 10974
subst 15233 13 8 15234 1434
subst 15232 42 8 15235 14126
mp 36 15231 15236
intro 15237
gen 15238
gen 15239
gen 15240
mp 47 15223 15241
intro 15242
+ 17 193
= 15244 13782
imp 15245 37
imp 38 15246
all 15247
= 10946 10978
imp 15249 104
ind 38
subst 14787 10978 1 10982 1434
subst 2909 10946 1 15252 14049
intro 15253
mp 15250 15251 15254
= 14085 9
inj 25 8
law 15257
+ 112 6
= 15259 1
subst 15260 13782 9 13804 1434
= 1 15259
addS 17 1
law 15263
refl 15244
law 15265
subst 15262 15244 14085 15264 15266
subst 14088 15244 9 15261 15267
mp 15256 15258 15268
mp 36 1434 15269
intro 15270
intro 15271
gen 15272
mp 15248 15255 15273
gen 15274
gen 15275
mp 41 15243 15276
intro 15277
+ 112 18
= 15279 1
+ 14900 5
= 15281 1
+ 8309 1
+ 17 112
+ 15284 1
= 15285 9054
spec 8258 17 8259
spec 15286 1 15287
= 15281 13
spec 6087 5 6088
refl 19
law 15291
subst 15289 18 8309 15290 15292
subst 15282 15283 31 15288 15293
= 1 15281
+ 14900 1
= 15296 9053
spec 9078 5 9079
spec 15297 1 15298
subst 15295 19 20 15299 15292
subst 15280 19 31 15294 15300
gen 15301
gen 15302
gen 15303
mp 35 15278 15304
intro 15305
+ 17 13
+ 135 17
= 1 15308
spec 9078 1 9079
spec 8257 5 15310
refl 26
law 15312
subst 15309 26 15307 15311 15313
= 15279 113
refl 20
law 15316
subst 15315 8 13 8567 15317
subst 15280 15307 26 15314 15318
subst 15282 20 26 15319 15299
gen 15320
gen 15321
gen 15322
mp 30 15306 15323
intro 15324
+ 18 193
+ 17 13782
= 15326 15327
imp 21 15328
all 15329
+ 8 0
+ 5 10978
= 15331 15332
ind 21
+ 18 0
= 15335 1
= 18 25
= 1 10946
refl 10978
law 15339
subst 15338 10978 1 10982 15340
refl 8
law 15342
subst 15337 1 10978 15341 15343
add0 8
law 15345
subst 15336 8 15332 15344 15346
mp 15333 15334 15347
+ 14900 6
= 15349 1
s 19
s 15281
= 15352 1
s 20
s 15279
= 15355 1
+ 17 9
+ 112 13799
= 15358 113
refl 15357
law 15360
subst 15359 9 13782 13807 15361
= 1 15358
addS 17 8
law 15364
subst 15363 15357 15354 15365 15361
subst 15356 15357 15327 15362 15366
= 15352 193
refl 15351
law 15369
subst 15368 19 20 1434 15370
subst 15353 15354 15327 15367 15371
addS 18 1
law 15373
subst 15350 15351 15327 15372 15374
intro 15375
gen 15376
mp 15330 15348 15377
gen 15378
gen 15379
mp 24 15325 15380
intro 15381
= 13782 10916
imp 14 15383
all 15384
= 10978 2
ind 14
+ 0 5
= 1 15388
refl 2
law 15390
subst 15389 2 1 14807 15391
subst 14785 1 2 15392 10982
mp 15386 15387 15393
s 13
= 1 10919
spec 11 1 1434
spec 10 5 15397
subst 15396 10916 15395 15398 10994
= 13799 193
refl 9
law 15401
subst 15400 8 13 1434 15402
subst 13800 15395 10916 15399 15403
subst 14045 9 10916 15404 13804
intro 15405
gen 15406
mp 15385 15394 15407
gen 15408
mp 16 15382 15409
intro 15410
+ 6 193
s 13782
= 15412 15413
imp 10 15414
all 15415
+ 193 0
= 15417 10979
ind 10
+ 6 0
= 15420 1
subst 13986 1 10978 15341 14008
add0 193
law 15423
subst 15421 193 10979 15422 15424
mp 15418 15419 15425
+ 168 6
= 15427 1
s 7
s 10922
= 15430 1
s 9
s 13799
= 15433 193
refl 15432
law 15435
subst 15434 9 13782 13807 15436
= 15430 193
refl 15429
law 15439
subst 15438 7 9 1434 15440
subst 15431 15432 15413 15437 15441
addS 6 1
law 15443
subst 15428 15429 15413 15442 15444
intro 15445
gen 15446
mp 15416 15426 15447
gen 15448
mp 12 15411 15449
intro 15450
+ 0 193
= 15452 193
imp 3 15453
all 15454
+ 0 0
= 15456 0
ind 3
add0 0
law 15459
mp 15457 15458 15460
+ 0 6
= 15462 1
s 2
s 15388
= 15465 193
refl 15464
law 15467
subst 15466 2 1 1434 15468
addS 0 1
law 15470
subst 15463 15464 193 15469 15471
intro 15472
gen 15473
mp 15455 15461 15474
mp 4 15451 15475"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n3) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n2 = n3))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))) → ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n3 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n3) = n5))))))))))) → (n2 = n3))))))) :=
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
