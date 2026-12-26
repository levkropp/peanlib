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
  peanis_table% "v n3
v n2
* 0 1
z
= 2 3
v n1
v n0
* 5 6
= 7 3
* 0 0
* 1 1
+ 9 10
* 5 5
* 6 6
+ 12 13
* 3 14
v n4
* 6 5
+ 17 7
* 16 18
+ 15 19
+ 11 20
+ 21 3
* 1 0
+ 23 2
* 16 14
* 3 18
+ 25 26
+ 24 27
s 3
+ 28 29
= 22 30
+ 0 1
* 32 32
+ 5 6
* 34 34
* 16 35
+ 36 29
= 33 37
imp 31 38
imp 8 39
imp 4 40
all 41
all 42
all 43
all 44
all 45
* 16 6
* 3 5
+ 47 48
* 49 5
* 3 6
* 16 5
+ 51 52
* 53 6
+ 50 54
+ 11 55
+ 56 3
* 53 5
* 49 6
+ 58 59
+ 24 60
+ 61 29
= 57 62
imp 63 38
imp 8 64
imp 4 65
all 66
all 67
all 68
all 69
all 70
imp 46 71"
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
* 0 1
= 42 0
all 43
* 6 1
* 5 1
+ 46 1
= 45 47
all 48
all 49
* 1 5
= 46 51
all 52
all 53
* 17 8
* 17 5
* 17 1
+ 56 57
= 55 58
all 59
all 60
all 61
* 56 1
* 17 46
= 63 64
all 65
all 66
all 67
v n5
+ 69 17
v n4
v n3
+ 71 72
= 70 73
+ 72 1
= 75 18
+ 69 1
+ 71 5
= 77 78
imp 76 79
imp 74 80
all 81
all 82
all 83
all 84
all 85
all 86
* 72 17
= 88 0
= 46 0
* 72 72
* 17 17
+ 91 92
* 5 5
* 1 1
+ 94 95
* 0 96
+ 51 46
* 71 98
+ 97 99
+ 93 100
+ 101 0
* 17 72
+ 103 88
* 71 96
* 0 98
+ 105 106
+ 104 107
s 0
+ 108 109
= 102 110
+ 72 17
* 112 112
* 8 8
* 71 114
+ 115 109
= 113 116
imp 111 117
imp 90 118
imp 89 119
all 120
all 121
all 122
all 123
all 124
imp 125 125
* 71 72
= 127 0
= 57 0
* 71 71
+ 130 91
+ 92 95
* 0 132
* 1 17
+ 134 57
* 69 135
+ 133 136
+ 131 137
+ 138 0
* 72 71
+ 140 127
* 69 132
* 0 135
+ 142 143
+ 141 144
+ 145 109
= 139 146
* 73 73
* 25 25
* 69 149
+ 150 109
= 148 151
imp 147 152
imp 129 153
imp 128 154
* 69 71
= 156 0
* 69 69
+ 158 130
v n6
* 160 98
+ 97 161
+ 159 162
+ 163 0
* 71 69
+ 165 156
* 160 96
+ 167 106
+ 166 168
+ 169 109
= 164 170
+ 69 71
* 172 172
* 160 114
+ 174 109
= 173 175
imp 171 176
imp 90 177
imp 157 178
all 179
* 160 17
= 181 0
* 160 160
+ 183 92
v n7
* 185 98
+ 97 186
+ 184 187
+ 188 0
* 17 160
+ 190 181
* 185 96
+ 192 106
+ 191 193
+ 194 109
= 189 195
+ 160 17
* 197 197
* 185 114
+ 199 109
= 198 200
imp 196 201
imp 90 202
imp 182 203
all 204
all 205
v n8
* 207 98
+ 97 208
+ 93 209
+ 210 0
* 207 96
+ 212 106
+ 104 213
+ 214 109
= 211 215
* 207 114
+ 217 109
= 113 218
imp 216 219
imp 90 220
imp 89 221
all 222
all 223
all 224
hyp
mp 125 226 226
spec 124 71 227
spec 225 72 228
spec 206 17 229
spec 180 5 230
spec 155 1 231
mp 89 232 226
mp 90 233 226
mp 111 234 226
intro 235
* 71 1
* 0 5
+ 237 238
* 239 5
* 71 5
+ 42 241
* 242 1
+ 240 243
+ 93 244
+ 245 0
* 242 5
* 239 1
+ 247 248
+ 104 249
+ 250 109
= 246 251
+ 101 250
+ 108 245
= 253 254
+ 92 94
* 0 256
* 5 17
+ 258 56
* 69 259
+ 257 260
+ 131 261
* 69 17
+ 238 263
* 264 17
* 69 5
* 0 17
+ 266 267
* 268 5
+ 265 269
+ 141 270
+ 262 271
* 69 256
* 0 259
+ 273 274
+ 141 275
* 268 17
* 264 5
+ 277 278
+ 131 279
+ 276 280
= 272 281
+ 280 1
+ 271 109
= 283 284
+ 262 1
+ 276 109
= 286 287
imp 285 288
imp 282 289
* 0 93
* 160 104
+ 291 292
+ 159 293
* 160 72
+ 267 295
* 296 72
* 0 72
+ 181 298
* 299 17
+ 297 300
+ 166 301
+ 294 302
* 160 93
* 0 104
+ 304 305
+ 166 306
* 299 72
* 296 17
+ 308 309
+ 159 310
+ 307 311
= 303 312
+ 311 1
+ 302 5
= 314 315
+ 294 1
+ 307 5
= 317 318
imp 316 319
imp 313 320
all 321
+ 183 158
* 0 131
* 185 141
+ 324 325
+ 323 326
+ 327 17
* 69 160
* 160 69
+ 329 330
* 185 131
* 0 141
+ 332 333
+ 331 334
* 185 72
* 0 71
+ 336 337
* 338 71
* 185 71
+ 298 340
* 341 72
+ 339 342
+ 323 343
+ 335 344
= 328 345
+ 344 1
= 347 18
+ 327 1
+ 335 5
= 349 350
imp 348 351
imp 346 352
all 353
all 354
* 185 185
+ 356 183
* 0 159
* 207 166
+ 358 359
+ 357 360
+ 361 17
* 160 185
* 185 160
+ 363 364
* 207 159
* 0 166
+ 366 367
+ 365 368
+ 369 72
= 362 370
+ 361 1
+ 369 5
= 372 373
imp 76 374
imp 371 375
all 376
all 377
all 378
* 207 207
+ 380 356
* 0 323
v n9
* 383 331
+ 382 384
+ 381 385
+ 386 17
= 387 73
+ 386 1
= 389 78
imp 76 390
imp 388 391
all 392
all 393
all 394
all 395
spec 86 101 226
spec 396 108 397
spec 379 245 398
spec 355 250 399
spec 322 109 400
spec 290 0 401
= 272 1
* 1 71
* 1 404
* 5 71
* 1 406
* 5 406
+ 103 91
+ 103 409
+ 92 410
+ 408 411
+ 407 412
+ 407 413
+ 405 414
= 1 281
= 281 1
+ 103 103
+ 408 418
+ 405 419
+ 92 91
+ 407 421
+ 407 422
+ 420 423
* 5 69
* 5 425
* 17 69
* 17 427
+ 140 140
+ 428 429
+ 426 430
* 5 427
+ 91 130
+ 432 433
+ 432 434
+ 431 435
= 436 1
+ 419 423
+ 405 438
+ 430 435
+ 426 440
+ 426 1
= 441 442
= 440 1
+ 407 411
+ 407 445
+ 408 446
+ 140 130
+ 140 448
+ 91 449
+ 432 450
+ 432 451
+ 428 452
= 453 1
+ 408 445
+ 407 455
+ 428 451
+ 432 457
+ 432 1
= 458 459
+ 428 459
+ 428 1
+ 432 462
= 461 463
* 72 160
* 72 465
+ 466 8
+ 466 1
+ 5 468
= 467 469
all 470
spec 34 408 226
spec 471 407 472
spec 464 411 473
refl 456
law 475
subst 460 455 413 474 476
spec 464 445 473
subst 454 456 414 477 478
+ 418 423
+ 408 480
+ 429 435
+ 428 482
= 483 462
= 482 1
+ 92 409
+ 407 486
+ 407 487
+ 103 488
+ 91 448
+ 432 490
+ 432 491
+ 140 492
= 493 1
+ 103 487
+ 407 495
+ 140 491
+ 432 497
= 498 459
= 497 1
+ 103 486
+ 407 501
+ 140 490
+ 432 503
= 504 459
+ 91 1
+ 140 506
+ 140 1
+ 91 508
= 507 509
+ 165 8
+ 165 1
+ 5 512
= 511 513
all 514
spec 34 103 226
spec 515 92 516
spec 510 409 517
refl 502
law 519
subst 505 501 411 518 520
+ 140 459
+ 432 508
= 522 523
spec 515 407 516
spec 524 486 525
subst 500 502 445 521 526
refl 496
law 528
subst 499 495 445 527 529
spec 524 487 525
subst 494 496 446 530 531
+ 103 423
+ 103 533
+ 140 435
+ 140 535
= 536 508
= 535 1
+ 103 422
+ 407 539
+ 140 434
+ 432 541
= 542 459
= 541 1
+ 103 421
+ 407 545
+ 140 433
+ 432 547
= 548 459
spec 510 91 517
refl 546
law 551
subst 549 545 486 550 552
spec 524 421 525
subst 544 546 487 553 554
refl 540
law 556
subst 543 539 487 555 557
spec 524 422 525
subst 538 540 488 558 559
refl 534
law 561
subst 537 533 488 560 562
+ 429 1
+ 140 508
= 564 565
+ 165 5
+ 567 1
= 568 511
all 569
spec 23 103 226
spec 570 103 571
spec 566 423 572
subst 485 534 489 563 573
subst 485 489 446 532 574
refl 481
law 576
subst 484 480 446 575 577
+ 430 1
+ 428 564
= 579 580
+ 466 5
+ 582 1
= 583 467
all 584
spec 23 408 226
spec 585 418 586
spec 581 423 587
subst 444 481 447 578 588
subst 444 447 414 479 589
refl 439
law 591
subst 443 438 414 590 592
+ 431 1
+ 426 579
= 594 595
* 17 190
+ 597 5
+ 598 1
+ 597 8
= 599 600
all 601
spec 23 405 226
spec 602 419 603
spec 596 423 604
subst 437 439 415 593 605
+ 420 245
+ 431 280
= 608 594
= 280 1
+ 407 407
+ 421 611
+ 432 432
+ 433 613
= 614 1
+ 407 91
+ 407 616
+ 92 617
+ 432 130
+ 432 619
+ 91 620
= 621 1
+ 92 616
+ 407 623
+ 91 619
+ 432 625
= 626 459
+ 91 459
+ 432 506
= 628 629
+ 130 8
+ 130 1
+ 5 632
= 631 633
all 634
spec 34 92 226
spec 635 407 636
spec 630 91 637
refl 624
law 639
subst 627 623 422 638 640
spec 630 616 637
subst 622 624 423 641 642
+ 91 611
+ 92 644
+ 130 613
+ 91 646
= 647 506
= 646 1
+ 91 407
+ 407 650
+ 130 432
+ 432 652
= 653 459
+ 1 130
= 632 655
spec 15 91 226
spec 656 407 657
refl 651
law 659
subst 654 650 616 658 660
+ 130 459
+ 432 632
= 662 663
+ 158 8
+ 158 1
+ 5 666
= 665 667
all 668
spec 34 91 226
spec 669 407 670
spec 664 407 671
subst 649 651 617 661 672
refl 645
law 674
subst 648 644 617 673 675
+ 433 1
+ 91 632
= 677 678
+ 130 5
+ 680 1
= 681 631
all 682
spec 23 92 226
spec 683 91 684
spec 679 611 685
subst 615 645 618 676 686
subst 615 618 423 643 687
+ 421 244
+ 433 279
= 690 677
= 279 1
+ 407 243
+ 432 278
= 694 459
= 278 1
* 406 1
* 427 5
= 698 1
* 5 404
* 17 425
= 701 1
* 51 71
* 258 1
* 5 57
= 704 705
spec 67 1 226
spec 66 5 707
spec 706 71 708
* 46 71
* 56 69
* 1 69
= 711 712
= 57 134
spec 53 5 226
spec 714 1 715
refl 710
law 717
subst 713 46 51 716 718
= 1 711
* 72 5
* 721 1
* 72 46
= 722 723
all 724
spec 67 5 226
spec 725 1 726
spec 65 71 727
subst 720 710 700 728 718
subst 702 710 703 719 729
subst 702 703 407 709 730
* 5 237
* 17 266
= 733 57
* 69 1
= 735 712
spec 53 71 226
spec 736 1 737
refl 732
law 739
subst 734 237 404 738 740
* 427 1
* 17 735
= 742 743
spec 725 71 726
spec 744 1 745
subst 699 732 700 741 746
subst 699 700 407 731 747
= 278 51
= 264 1
+ 0 406
spec 3 406 226
+ 0 241
+ 0 263
= 754 2
spec 736 5 737
refl 753
law 757
subst 755 241 406 756 758
+ 1 263
= 264 760
spec 43 1 226
refl 242
law 763
subst 761 42 0 762 764
subst 750 753 751 759 765
subst 750 751 406 752 766
refl 243
law 768
subst 749 242 406 767 769
subst 696 697 407 748 770
refl 693
law 772
subst 695 243 407 771 773
+ 1 278
= 279 775
= 277 1
* 404 5
* 425 17
= 779 1
* 1 241
* 5 263
= 782 46
refl 781
law 784
subst 783 241 406 756 785
* 425 1
* 5 735
= 787 788
spec 66 71 707
spec 789 5 790
subst 780 781 407 786 791
= 277 134
= 268 1
+ 404 0
add0 404
law 796
+ 404 238
+ 425 267
+ 425 1
= 799 800
spec 43 5 226
refl 798
law 803
subst 801 238 0 802 804
+ 1 267
= 268 806
refl 239
law 808
subst 807 237 404 738 809
subst 794 798 795 805 810
subst 794 795 404 797 811
refl 240
law 813
subst 793 239 404 812 814
subst 777 778 407 792 815
refl 244
law 817
subst 776 240 407 816 818
subst 692 693 611 774 819
refl 689
law 821
subst 691 244 611 820 822
+ 1 279
= 280 824
spec 656 92 657
refl 245
law 827
subst 825 93 421 826 828
subst 610 689 612 823 829
subst 610 612 423 688 830
refl 607
law 832
subst 609 245 423 831 833
+ 1 280
= 281 835
= 276 1
+ 405 408
+ 418 838
+ 426 428
+ 429 840
= 841 1
+ 408 103
+ 405 843
+ 103 844
+ 428 140
+ 426 846
+ 140 847
= 848 1
+ 103 843
+ 405 850
+ 140 846
+ 426 852
= 853 442
+ 140 462
+ 428 508
= 855 856
spec 515 408 516
spec 857 103 858
refl 851
law 860
subst 854 850 419 859 861
+ 140 442
+ 426 508
= 863 864
spec 515 405 516
spec 865 843 866
subst 849 851 420 862 867
+ 103 838
+ 103 869
+ 140 840
+ 140 871
= 872 508
= 871 1
+ 103 408
+ 405 875
+ 140 428
+ 426 877
= 878 442
+ 1 140
= 508 880
spec 15 103 226
spec 881 408 882
refl 876
law 884
subst 879 875 843 883 885
spec 865 408 866
subst 874 876 844 886 887
refl 870
law 889
subst 873 869 844 888 890
spec 566 838 572
subst 842 870 845 891 892
subst 842 845 420 868 893
+ 418 107
+ 429 275
= 896 564
= 275 1
+ 838 0
add0 838
law 900
+ 838 106
+ 840 274
+ 840 1
= 903 904
= 274 1
+ 51 51
* 0 907
spec 43 907 226
= 274 42
+ 258 1
= 259 911
refl 98
law 913
subst 912 46 51 716 914
refl 106
law 916
subst 910 98 907 915 917
subst 906 908 0 909 918
refl 902
law 920
subst 905 106 0 919 921
+ 1 274
= 275 923
= 273 1
+ 95 94
* 71 926
+ 94 92
* 69 928
= 929 1
* 71 95
* 71 94
+ 931 932
* 69 94
* 69 92
+ 934 935
= 936 1
+ 405 932
+ 426 935
= 939 442
= 935 1
* 5 241
* 17 263
= 943 57
refl 942
law 945
subst 944 241 406 756 946
* 406 5
spec 744 5 745
* 241 5
* 263 17
= 951 134
refl 950
law 953
subst 952 241 406 756 954
= 1 951
* 263 1
* 69 57
= 957 958
* 160 5
* 960 1
* 160 46
= 961 962
all 963
spec 67 71 226
spec 964 5 965
spec 959 5 966
subst 956 950 932 967 954
subst 941 950 948 955 968
subst 941 948 942 949 969
subst 941 942 408 947 970
refl 938
law 972
subst 940 932 408 971 973
+ 1 935
= 936 975
= 934 1
* 1 237
* 5 266
= 979 46
refl 978
law 981
subst 980 237 404 738 982
* 404 1
spec 789 1 790
* 237 1
* 266 5
= 987 51
refl 986
law 989
subst 988 237 404 738 990
= 1 987
* 266 1
* 69 46
= 993 994
spec 964 1 965
spec 995 1 996
subst 992 986 931 997 990
subst 977 986 984 991 998
subst 977 984 978 985 999
subst 977 978 405 983 1000
refl 933
law 1002
subst 976 931 405 1001 1003
subst 937 938 838 974 1004
+ 94 1
* 69 1006
+ 934 735
= 1007 1008
* 160 8
* 160 1
+ 960 1011
= 1010 1012
all 1013
spec 61 71 226
spec 1014 95 1015
spec 1009 94 1016
subst 930 933 838 1005 1017
= 273 735
+ 92 1
+ 1 92
= 1020 1021
spec 15 94 226
spec 1022 95 1023
refl 105
law 1025
subst 1019 96 926 1024 1026
subst 925 927 838 1018 1027
refl 107
law 1029
subst 924 105 838 1028 1030
subst 898 902 899 922 1031
subst 898 899 838 901 1032
refl 895
law 1034
subst 897 107 838 1033 1035
+ 1 275
= 276 1037
= 141 508
= 237 404
spec 53 72 226
spec 1040 17 1041
refl 104
law 1043
subst 1039 88 103 1042 1044
refl 108
law 1046
subst 1038 104 418 1045 1047
subst 837 895 839 1036 1048
subst 837 839 420 894 1049
refl 254
law 1051
subst 836 108 420 1050 1052
subst 417 607 424 834 1053
subst 417 424 415 606 1054
subst 416 254 415 1055 1052
+ 423 420
+ 435 431
= 1058 1
+ 405 413
+ 407 1060
+ 432 442
+ 426 459
= 1062 1063
* 17 465
+ 1065 8
+ 1065 1
+ 5 1067
= 1066 1068
all 1069
spec 34 407 226
spec 1070 405 1071
spec 1064 413 1072
+ 422 420
+ 407 1074
+ 434 431
+ 432 1076
= 1077 459
= 1076 1
+ 405 412
+ 407 1080
spec 1064 412 1072
+ 421 420
+ 407 1083
+ 433 431
+ 432 1085
= 1086 459
= 1085 1
+ 408 410
+ 405 1089
+ 92 1090
+ 428 449
+ 426 1092
+ 91 1093
= 1094 1
+ 92 1089
+ 405 1096
+ 91 1092
+ 426 1098
= 1099 442
+ 91 462
+ 428 506
= 1101 1102
spec 635 408 636
spec 1103 410 1104
refl 1097
law 1106
subst 1100 1096 412 1105 1107
+ 91 442
+ 426 506
= 1109 1110
spec 635 405 636
spec 1111 1089 1112
subst 1095 1097 1080 1108 1113
+ 91 420
+ 92 1115
+ 130 431
+ 91 1117
= 1118 506
= 1117 1
+ 91 419
+ 405 1121
+ 130 430
+ 426 1123
= 1124 442
= 1123 1
+ 91 418
+ 408 1127
+ 130 429
+ 428 1129
= 1130 462
= 1129 1
+ 91 103
+ 103 1133
+ 130 140
+ 140 1135
= 1136 508
spec 656 103 657
refl 1134
law 1139
subst 1137 1133 409 1138 1140
+ 130 508
+ 140 632
= 1142 1143
spec 669 103 670
spec 1144 103 1145
subst 1132 1134 410 1141 1146
refl 1128
law 1148
subst 1131 1127 410 1147 1149
+ 130 462
+ 428 632
= 1151 1152
spec 669 408 670
spec 1153 418 1154
subst 1126 1128 1089 1150 1155
refl 1122
law 1157
subst 1125 1121 1089 1156 1158
+ 130 442
+ 426 632
= 1160 1161
spec 669 405 670
spec 1162 419 1163
subst 1120 1122 1090 1159 1164
refl 1116
law 1166
subst 1119 1115 1090 1165 1167
spec 679 420 685
subst 1088 1116 1091 1168 1169
subst 1088 1091 1080 1114 1170
refl 1084
law 1172
subst 1087 1083 1080 1171 1173
+ 434 1
+ 432 677
= 1175 1176
+ 1065 5
+ 1178 1
= 1179 1066
all 1180
spec 23 407 226
spec 1181 421 1182
spec 1177 420 1183
subst 1079 1084 1081 1174 1184
subst 1079 1081 1060 1082 1185
refl 1075
law 1187
subst 1078 1074 1060 1186 1188
+ 435 1
+ 432 1175
= 1190 1191
spec 1181 422 1182
spec 1192 420 1193
subst 1059 1075 1061 1189 1194
subst 1059 1061 415 1073 1195
+ 423 250
+ 435 271
= 1198 1190
= 271 1
+ 418 249
+ 429 270
= 1202 564
= 270 1
+ 408 405
+ 1 428
= 462 1206
spec 15 408 226
spec 1207 405 1208
+ 408 248
+ 428 269
= 1211 462
= 269 1
* 425 5
= 1214 1
subst 1215 978 405 983 985
= 269 51
refl 248
law 1218
subst 1217 239 404 812 1219
subst 1213 984 405 1216 1220
refl 1210
law 1222
subst 1212 248 405 1221 1223
+ 1 269
= 270 1225
= 265 1
* 427 17
= 1228 1
subst 1229 942 408 947 949
= 265 134
refl 247
law 1232
subst 1231 242 406 767 1233
subst 1227 948 408 1230 1234
refl 249
law 1236
subst 1226 247 408 1235 1237
subst 1204 1210 1205 1224 1238
subst 1204 1205 838 1209 1239
refl 1201
law 1241
subst 1203 249 838 1240 1242
+ 1 270
= 271 1244
refl 250
law 1246
subst 1245 104 418 1045 1247
subst 1200 1201 839 1243 1248
subst 1200 839 420 894 1249
refl 1197
law 1251
subst 1199 250 420 1250 1252
+ 1 271
= 272 1254
= 262 1
+ 421 100
+ 433 261
= 1258 677
= 261 1
+ 0 611
spec 3 611 226
+ 0 99
+ 0 260
= 1264 2
= 260 1
* 71 907
+ 258 258
* 69 1268
= 1269 1
* 71 51
+ 1271 1271
* 69 258
+ 1273 1273
= 1274 1
+ 407 1271
+ 432 1273
= 1277 459
= 1273 1
* 237 5
* 266 17
= 1281 134
refl 1280
law 1283
subst 1282 237 404 738 1284
= 1 1281
spec 995 5 996
subst 1286 1280 1271 1287 1284
subst 1279 1280 778 1285 1288
subst 1279 778 781 791 1289
subst 1279 781 407 786 1290
refl 1276
law 1292
subst 1278 1271 407 1291 1293
+ 1 1273
= 1274 1295
refl 1272
law 1297
subst 1296 1271 407 1291 1298
subst 1275 1276 611 1294 1299
* 69 911
+ 1273 735
= 1301 1302
spec 1014 51 1015
spec 1303 51 1304
subst 1270 1272 611 1300 1305
= 260 735
refl 99
law 1308
subst 1307 98 907 915 1309
subst 1266 1267 611 1306 1310
refl 1263
law 1312
subst 1265 99 611 1311 1313
+ 1 260
= 261 1315
= 257 1
* 0 926
spec 43 926 226
= 257 42
refl 97
law 1321
subst 1320 96 926 1024 1322
subst 1317 1318 0 1319 1323
refl 100
law 1325
subst 1316 97 0 1324 1326
subst 1260 1263 1261 1314 1327
subst 1260 1261 611 1262 1328
refl 1257
law 1330
subst 1259 100 611 1329 1331
+ 1 261
= 262 1333
refl 101
law 1335
subst 1334 93 421 826 1336
subst 1256 1257 612 1332 1337
subst 1256 612 423 688 1338
refl 253
law 1340
subst 1255 101 423 1339 1341
subst 403 1197 1057 1253 1342
subst 403 1057 415 1196 1343
subst 403 415 254 1056 1344
mp 255 402 1345
mp 252 1346 226
mp 111 236 1347
intro 1348
intro 1349
intro 1350
gen 1351
gen 1352
gen 1353
gen 1354
gen 1355
intro 1356
intro 1357
intro 226
mp 126 1358 1359
intro 1360
+ 77 112
+ 78 112
= 1362 1363
+ 160 5
+ 1365 1
+ 70 1
= 1366 1367
= 1365 70
imp 1368 1369
+ 185 17
+ 1371 1
= 1372 8
= 1371 5
imp 1373 1374
all 1375
spec 40 77 226
spec 1376 78 1377
spec 1370 112 1378
mp 1364 1379 226
intro 1380
+ 1365 73
= 1382 1
+ 70 75
+ 160 72
+ 1385 78
= 1386 1
+ 73 18
+ 172 112
= 1389 1
+ 72 71
+ 17 1391
+ 5 1392
+ 70 73
= 1 1394
= 1394 1
+ 5 71
+ 17 72
+ 1397 1398
+ 17 69
+ 1400 1391
= 1401 1
+ 71 1398
+ 5 1403
+ 69 1391
+ 17 1405
= 1406 25
= 1405 1
+ 17 73
+ 72 172
= 1410 75
+ 1 69
= 77 1412
spec 15 71 226
spec 1413 72 1414
refl 1409
law 1416
subst 1411 73 1391 1415 1417
+ 69 75
+ 72 77
= 1419 1420
+ 160 8
+ 160 1
+ 5 1423
= 1422 1424
all 1425
spec 34 71 226
spec 1426 17 1427
spec 1421 72 1428
subst 1408 1409 1392 1418 1429
refl 1404
law 1431
subst 1407 1403 1392 1430 1432
+ 1400 1
+ 17 77
= 1434 1435
+ 72 5
+ 1437 1
+ 72 8
= 1438 1439
all 1440
spec 23 5 226
spec 1441 71 1442
spec 1436 1398 1443
subst 1402 1404 1393 1433 1444
+ 1397 112
+ 1400 73
= 1447 1434
+ 71 1
+ 1 71
= 1449 1450
spec 15 72 226
spec 1451 17 1452
refl 1446
law 1454
subst 1448 112 1398 1453 1455
+ 1 73
= 1394 1457
spec 1413 5 1414
refl 1363
law 1460
subst 1458 78 1397 1459 1461
subst 1396 1446 1399 1456 1462
subst 1396 1399 1393 1445 1463
subst 1395 1363 1393 1464 1461
+ 5 17
+ 1391 1466
+ 71 69
+ 1468 1398
= 1469 1
+ 17 71
+ 5 1471
+ 72 1472
+ 72 69
+ 17 1474
+ 71 1475
= 1476 1
+ 72 1471
+ 5 1478
+ 71 1474
+ 17 1480
= 1481 25
+ 71 75
+ 72 1449
= 1483 1484
+ 69 8
+ 5 77
= 1486 1487
all 1488
spec 34 72 226
spec 1489 17 1490
spec 1485 71 1491
refl 1479
law 1493
subst 1482 1478 1392 1492 1494
+ 71 25
+ 17 1449
= 1496 1497
spec 1489 5 1490
spec 1498 1471 1499
subst 1477 1479 1393 1495 1500
+ 71 1466
+ 72 1502
+ 69 1398
+ 71 1504
= 1505 1449
= 1504 1
+ 71 17
+ 5 1508
+ 69 72
+ 17 1510
= 1511 25
spec 1413 17 1414
refl 1509
law 1514
subst 1512 1508 1471 1513 1515
+ 69 25
= 1517 1435
spec 1426 5 1427
spec 1518 17 1519
subst 1507 1509 1472 1516 1520
refl 1503
law 1522
subst 1506 1502 1472 1521 1523
+ 1468 1
+ 71 77
= 1525 1526
+ 69 5
+ 1528 1
= 1529 1486
all 1530
spec 23 72 226
spec 1531 71 1532
spec 1527 1466 1533
subst 1470 1503 1473 1524 1534
subst 1470 1473 1393 1501 1535
+ 1391 18
+ 1468 112
= 1538 1525
+ 1 72
= 75 1540
spec 15 17 226
spec 1541 5 1542
refl 1537
law 1544
subst 1539 18 1466 1543 1545
+ 1 112
= 1389 1547
refl 1388
law 1549
subst 1548 73 1391 1415 1550
subst 1390 1537 1467 1546 1551
subst 1390 1467 1393 1536 1552
subst 1390 1393 1363 1465 1553
+ 1 78
= 1555 1389
= 1 1385
refl 70
law 1558
subst 1557 70 73 226 1559
+ 172 1
= 1561 1389
= 1 78
refl 75
law 1564
subst 1563 75 18 226 1565
subst 1562 18 75 1566 1550
subst 1556 73 70 1560 1567
subst 1387 1388 1363 1554 1568
+ 1 1475
= 1 1386
+ 1400 1540
+ 72 160
+ 1573 1397
= 1574 1
+ 1 1474
+ 17 1576
+ 5 75
= 1439 1578
+ 71 8
+ 5 1449
= 1580 1581
all 1582
spec 34 17 226
spec 1583 1 1584
spec 1579 1474 1585
+ 69 1540
+ 17 1587
+ 160 1397
+ 72 1589
= 1590 75
= 1589 1
+ 1 1510
+ 160 71
+ 5 1594
= 1595 8
+ 1 160
= 1423 1597
spec 15 69 226
spec 1598 72 1599
refl 1593
law 1601
subst 1596 1510 1474 1600 1602
+ 185 8
+ 185 1
+ 5 1605
= 1604 1606
all 1607
spec 34 69 226
spec 1608 1 1609
spec 1425 72 1610
subst 1592 1593 1576 1603 1611
refl 1588
law 1613
subst 1591 1587 1576 1612 1614
+ 1573 1
+ 72 1423
= 1616 1617
+ 78 1
= 1619 1580
all 1620
spec 23 17 226
spec 1621 69 1622
spec 1618 1540 1623
subst 1575 1588 1577 1615 1624
subst 1575 1577 1570 1586 1625
+ 1400 75
+ 1573 78
= 1628 1616
spec 1451 1 1452
refl 1627
law 1631
subst 1629 75 1540 1630 1632
= 1386 1555
spec 1598 17 1599
refl 1384
law 1636
subst 1634 70 1400 1635 1637
subst 1387 1627 1572 1633 1638
subst 1387 1572 1570 1626 1639
subst 1571 1384 1570 1640 1637
+ 1412 1398
+ 5 160
+ 1643 1391
= 1644 1
+ 1 1504
+ 160 1391
+ 5 1647
= 1648 8
= 1647 1
+ 72 1594
= 1651 75
refl 1511
law 1653
subst 1652 1510 1474 1600 1654
+ 160 75
= 1656 1617
spec 1608 17 1609
spec 1657 72 1658
subst 1650 1511 1475 1655 1659
refl 1646
law 1661
subst 1649 1504 1475 1660 1662
+ 1643 1
= 1664 1424
spec 23 1 226
spec 22 69 1666
spec 1665 1398 1667
subst 1645 1646 1570 1663 1668
+ 1412 112
+ 1643 73
= 1671 1664
refl 1670
law 1673
subst 1672 112 1398 1453 1674
= 1382 1457
spec 1598 1 1599
refl 1362
law 1678
subst 1676 77 1412 1677 1679
subst 1383 1670 1642 1675 1680
subst 1383 1642 1570 1669 1681
subst 1383 1570 1384 1641 1682
subst 1383 1384 1363 1569 1683
mp 1364 1381 1684
intro 1685
intro 1686
gen 1687
gen 1688
gen 1689
gen 1690
gen 1691
gen 1692
mp 87 1361 1693
intro 1694
s 1
* 56 1696
* 5 1696
* 17 1698
= 1697 1699
imp 65 1700
all 1701
* 46 0
* 1 0
* 5 1704
= 1703 1705
ind 65
* 56 0
= 1708 1
= 0 1
* 5 0
* 17 0
= 1712 57
= 1 1711
mul0 1
law 1715
refl 1704
law 1717
subst 1714 1704 0 1716 1718
refl 1711
law 1720
subst 1713 0 1704 1719 1721
= 1 1712
mul0 5
law 1724
subst 1723 1711 0 1725 1721
subst 1710 1711 1705 1722 1726
mul0 46
law 1728
subst 1709 0 1705 1727 1729
mp 1706 1707 1730
* 88 6
= 1732 1
+ 63 56
* 88 5
+ 1735 88
= 1736 1
+ 64 56
* 72 56
+ 1739 88
= 1740 1
+ 46 5
* 17 1742
+ 56 17
* 72 1744
* 72 1
= 1745 1746
* 17 6
= 1 1748
mulS 5 1
law 1750
refl 1698
law 1752
subst 1749 1698 1742 1751 1753
refl 1743
law 1755
subst 1747 1742 1698 1754 1756
= 1 1745
+ 56 1
* 72 1759
+ 1739 1746
= 1760 1761
* 71 8
+ 241 237
= 1763 1764
all 1765
spec 61 17 226
spec 1766 46 1767
spec 1762 5 1768
subst 1758 1743 1738 1769 1756
subst 1741 1743 1699 1757 1770
+ 1 88
= 1736 1772
refl 1734
law 1774
subst 1773 63 64 226 1775
subst 1737 1738 1699 1771 1776
mulS 56 1
law 1778
subst 1733 1734 1699 1777 1779
intro 1780
gen 1781
mp 1702 1731 1782
gen 1783
gen 1784
mp 68 1695 1785
intro 1786
+ 5 1696
* 17 1788
* 17 1696
+ 56 1790
= 1789 1791
imp 59 1792
all 1793
+ 1 0
* 5 1795
+ 46 1711
= 1796 1797
ind 59
+ 5 0
* 17 1800
= 1801 1
= 56 1
+ 46 0
+ 56 0
= 1805 1759
refl 1804
law 1807
subst 1806 0 1711 1726 1808
= 1 1805
add0 46
law 1811
subst 1810 1804 46 1812 1808
subst 1803 1804 1797 1809 1813
= 1801 57
add0 1
law 1816
refl 1796
law 1818
subst 1815 1795 1 1817 1819
subst 1802 46 1797 1814 1820
mp 1798 1799 1821
+ 17 6
* 72 1823
= 1824 1
* 17 9
s 18
* 72 1827
= 1828 1
+ 55 17
* 72 18
+ 1831 72
= 1832 1
+ 58 17
+ 88 721
+ 1835 72
= 1836 1
+ 57 17
+ 56 1838
+ 721 72
+ 88 1840
+ 88 1
= 1841 1842
* 72 6
= 1 1844
mulS 17 1
law 1846
refl 1790
law 1848
subst 1845 1790 1838 1847 1849
refl 1839
law 1851
subst 1843 1838 1790 1850 1852
+ 1835 1
+ 721 1
+ 88 1855
= 1854 1856
+ 127 5
+ 1858 1
+ 127 8
= 1859 1860
all 1861
spec 23 56 226
spec 1862 57 1863
spec 1857 17 1864
subst 1837 1839 1791 1853 1865
= 1832 1540
refl 1830
law 1868
subst 1867 55 58 226 1869
subst 1833 1834 1791 1866 1870
mulS 17 8
law 1872
subst 1829 1830 1791 1871 1873
= 1824 1746
addS 5 1
law 1876
refl 1789
law 1878
subst 1875 1788 9 1877 1879
subst 1825 1826 1791 1874 1880
intro 1881
gen 1882
mp 1794 1822 1883
gen 1884
gen 1885
mp 62 1787 1886
intro 1887
* 1696 5
= 1698 1889
imp 52 1890
all 1891
= 1704 42
ind 52
= 1711 1
= 1 238
refl 42
law 1897
subst 1896 42 0 762 1898
subst 1895 0 42 1899 1716
mp 1893 1894 1900
= 1748 1
= 1744 1
+ 51 5
* 6 17
= 1 1905
spec 49 1 226
spec 48 5 1907
refl 1889
law 1909
subst 1906 1889 1904 1908 1910
+ 1 17
= 1744 1912
refl 1742
law 1914
subst 1913 46 51 226 1915
subst 1903 1904 1889 1911 1916
subst 1902 1742 1889 1917 1751
intro 1918
gen 1919
mp 1892 1901 1920
gen 1921
mp 54 1888 1922
intro 1923
* 6 1696
+ 1698 1696
= 1925 1926
imp 48 1927
all 1928
* 1696 0
+ 1704 0
= 1930 1931
ind 48
* 6 0
= 1934 1
+ 1711 0
= 1 1936
add0 1704
law 1938
refl 1931
law 1940
subst 1937 1931 1704 1939 1941
subst 1710 1704 1931 1942 1719
mul0 1696
law 1944
subst 1935 0 1931 1943 1945
mp 1932 1933 1946
s 17
* 1948 6
= 1949 1
+ 45 6
* 1948 5
+ 1952 1948
= 1953 1
+ 47 6
+ 56 5
+ 1956 1948
= 1957 1
+ 47 5
s 1959
+ 1956 17
s 1961
= 1962 1
+ 1742 1
s 1964
+ 1744 5
s 1966
= 1967 1
+ 1742 1696
+ 1744 6
+ 1 6
= 1970 1971
refl 1969
law 1973
subst 1972 1742 1698 1754 1974
= 1 1970
addS 1742 1
law 1977
subst 1976 1969 1965 1978 1974
subst 1968 1969 1926 1975 1979
= 1962 1696
+ 1956 1
+ 1759 5
= 1982 1983
+ 88 5
+ 1985 1
+ 1842 5
= 1986 1987
all 1988
spec 29 46 226
spec 1989 1 1990
spec 1984 5 1991
refl 1960
law 1993
subst 1981 1959 1964 1992 1994
subst 1963 1965 1926 1980 1995
addS 47 5
law 1997
subst 1958 1960 1926 1996 1998
+ 1 1948
= 1953 2000
refl 1951
law 2002
subst 2001 45 47 226 2003
subst 1954 1955 1926 1999 2004
mulS 6 1
law 2006
subst 1950 1951 1926 2005 2007
intro 2008
gen 2009
mp 1929 1947 2010
gen 2011
mp 50 1924 2012
intro 2013
* 0 1696
= 2015 0
imp 43 2016
all 2017
* 0 0
= 2019 0
ind 43
mul0 0
law 2022
mp 2020 2021 2023
* 0 6
= 2025 1
+ 42 0
+ 238 0
= 2028 1
add0 42
law 2030
subst 2029 42 0 226 2031
mulS 0 1
law 2033
subst 2026 2027 0 2032 2034
intro 2035
gen 2036
mp 2018 2024 2037
mp 44 2014 2038
intro 2039
+ 17 1696
= 2041 1788
imp 2042 37
imp 38 2043
all 2044
= 1800 1795
= 5 1
imp 2046 2047
ind 38
= 17 1
+ 17 0
= 2051 1
subst 2052 1795 1 1817 226
= 1 2051
add0 5
law 2055
refl 1800
law 2057
subst 2054 1800 5 2056 2058
subst 2050 1800 1 2053 2059
intro 2060
mp 2048 2049 2061
s 25
= 2063 9
inj 25 8
law 2065
s 1437
= 2067 1
+ 72 6
= 2069 1
subst 2070 1788 9 1877 226
= 1 2069
addS 17 1
law 2073
refl 2041
law 2075
subst 2072 2041 2063 2074 2076
subst 2068 2041 9 2071 2077
mp 2064 2066 2078
mp 36 226 2079
intro 2080
intro 2081
gen 2082
mp 2045 2062 2083
gen 2084
gen 2085
mp 41 2040 2086
intro 2087
+ 72 18
= 2089 1
+ 112 5
= 2091 1
+ 1466 1
+ 1398 1
+ 17 75
= 2094 2095
spec 1441 17 1442
spec 2096 1 2097
= 2091 13
refl 19
law 2100
subst 2099 18 1466 1543 2101
subst 2092 2093 31 2098 2102
= 1 2091
+ 112 1
+ 72 25
= 2105 2106
spec 1621 5 1622
spec 2107 1 2108
subst 2104 19 20 2109 2101
subst 2090 19 31 2103 2110
gen 2111
gen 2112
gen 2113
mp 35 2088 2114
intro 2115
+ 17 13
+ 1437 17
= 1 2118
spec 1621 1 1622
spec 1440 5 2120
refl 26
law 2122
subst 2119 26 2117 2121 2123
= 2089 75
= 25 1912
spec 15 5 226
spec 2126 1 2127
refl 20
law 2129
subst 2125 8 13 2128 2130
subst 2090 2117 26 2124 2131
subst 2092 20 26 2132 2109
gen 2133
gen 2134
gen 2135
mp 30 2116 2136
intro 2137
+ 18 1696
+ 17 1788
= 2139 2140
imp 21 2141
all 2142
+ 8 0
+ 5 1795
= 2144 2145
ind 21
+ 18 0
= 2148 1
= 18 25
= 1 1800
refl 1795
law 2152
subst 2151 1795 1 1817 2153
refl 8
law 2155
subst 2150 1 1795 2154 2156
add0 8
law 2158
subst 2149 8 2145 2157 2159
mp 2146 2147 2160
+ 112 6
= 2162 1
s 19
s 2091
= 2165 1
s 20
s 2089
= 2168 1
+ 17 9
+ 72 1827
= 2171 75
= 1 1823
refl 1788
law 2174
subst 2173 1788 9 1877 2175
refl 2170
law 2177
subst 2172 9 1788 2176 2178
= 1 2171
addS 17 8
law 2181
subst 2180 2170 2167 2182 2178
subst 2169 2170 2140 2179 2183
= 2165 1696
refl 2164
law 2186
subst 2185 19 20 226 2187
subst 2166 2167 2140 2184 2188
addS 18 1
law 2190
subst 2163 2164 2140 2189 2191
intro 2192
gen 2193
mp 2143 2161 2194
gen 2195
gen 2196
mp 24 2138 2197
intro 2198
+ 1696 5
= 1788 2200
imp 14 2201
all 2202
= 1795 2
ind 14
= 1800 1
+ 0 5
= 1 2207
spec 3 1 226
refl 2
law 2210
subst 2208 2 1 2209 2211
subst 2206 1 2 2212 1817
mp 2204 2205 2213
= 1823 1
= 1827 1
s 13
+ 6 17
= 1 2218
spec 11 1 226
spec 10 5 2220
refl 2200
law 2222
subst 2219 2200 2217 2221 2223
= 1827 1696
refl 9
law 2226
subst 2225 8 13 226 2227
subst 2216 2217 2200 2224 2228
subst 2215 9 2200 2229 1877
intro 2230
gen 2231
mp 2203 2214 2232
gen 2233
mp 16 2199 2234
intro 2235
+ 6 1696
s 1788
= 2237 2238
imp 10 2239
all 2240
+ 1696 0
s 1795
= 2242 2243
ind 10
+ 6 0
= 2246 1
= 6 1696
refl 1696
law 2249
subst 2248 1 1795 2154 2250
add0 1696
law 2252
subst 2247 1696 2243 2251 2253
mp 2244 2245 2254
+ 1948 6
= 2256 1
s 7
+ 1948 5
s 2259
= 2260 1
s 9
s 1827
= 2263 1696
refl 2262
law 2265
subst 2264 9 1788 2176 2266
= 2260 1696
refl 2258
law 2269
subst 2268 7 9 226 2270
subst 2261 2262 2238 2267 2271
addS 6 1
law 2273
subst 2257 2258 2238 2272 2274
intro 2275
gen 2276
mp 2241 2255 2277
gen 2278
mp 12 2236 2279
intro 2280
+ 0 1696
= 2282 1696
imp 3 2283
all 2284
+ 0 0
= 2286 0
ind 3
add0 0
law 2289
mp 2287 2288 2290
+ 0 6
= 2292 1
s 2
s 2207
= 2295 1696
refl 2294
law 2297
subst 2296 2 1 226 2298
addS 0 1
law 2300
subst 2293 2294 1696 2299 2301
intro 2302
gen 2303
mp 2285 2291 2304
mp 4 2281 2305"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n1 * n2) = 0) → (((n3 * n4) = 0) → ((((((n1 * n1) + (n2 * n2)) + ((0 * ((n3 * n3) + (n4 * n4))) + (n0 * ((n4 * n3) + (n3 * n4))))) + 0) = ((((n2 * n1) + (n1 * n2)) + ((n0 * ((n3 * n3) + (n4 * n4))) + (0 * ((n4 * n3) + (n3 * n4))))) + (Nat.succ 0))) → (((n1 + n2) * (n1 + n2)) = ((n0 * ((n3 + n4) * (n3 + n4))) + (Nat.succ 0))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n1 * n2) = 0) → (((n3 * n4) = 0) → ((((((n1 * n1) + (n2 * n2)) + ((((n0 * n4) + (0 * n3)) * n3) + (((0 * n4) + (n0 * n3)) * n4))) + 0) = ((((n2 * n1) + (n1 * n2)) + ((((0 * n4) + (n0 * n3)) * n3) + (((n0 * n4) + (0 * n3)) * n4))) + (Nat.succ 0))) → (((n1 + n2) * (n1 + n2)) = ((n0 * ((n3 + n4) * (n3 + n4))) + (Nat.succ 0)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n1 * n2) = 0) → (((n3 * n4) = 0) → ((((((n1 * n1) + (n2 * n2)) + ((0 * ((n3 * n3) + (n4 * n4))) + (n0 * ((n4 * n3) + (n3 * n4))))) + 0) = ((((n2 * n1) + (n1 * n2)) + ((n0 * ((n3 * n3) + (n4 * n4))) + (0 * ((n4 * n3) + (n3 * n4))))) + (Nat.succ 0))) → (((n1 + n2) * (n1 + n2)) = ((n0 * ((n3 + n4) * (n3 + n4))) + (Nat.succ 0))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n1 * n2) = 0) → (((n3 * n4) = 0) → ((((((n1 * n1) + (n2 * n2)) + ((((n0 * n4) + (0 * n3)) * n3) + (((0 * n4) + (n0 * n3)) * n4))) + 0) = ((((n2 * n1) + (n1 * n2)) + ((((0 * n4) + (n0 * n3)) * n3) + (((n0 * n4) + (0 * n3)) * n4))) + (Nat.succ 0))) → (((n1 + n2) * (n1 + n2)) = ((n0 * ((n3 + n4) * (n3 + n4))) + (Nat.succ 0)))))))))))) :=
  exportedNegative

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
