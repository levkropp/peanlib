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
v n2
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 11
* 3 3
* 5 13
+ 14 1
= 12 15
+ 1 3
= 17 11
imp 18 7
all 19
imp 20 7
imp 16 21
imp 10 22
all 23
all 24
all 25"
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
* 51 1
= 52 1
all 53
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 2 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 5 1
= 25 5
imp 86 80
all 87
imp 88 80
imp 85 89
all 90
all 91
v n3
+ 93 1
= 94 17
imp 95 80
all 96
imp 97 80
= 94 5
imp 99 80
all 100
imp 101 80
imp 89 102
imp 98 103
all 104
all 105
all 106
v n4
+ 108 1
= 109 93
imp 110 80
all 111
imp 112 80
* 108 17
+ 114 1
* 93 5
= 115 116
imp 117 80
all 118
imp 119 80
imp 89 120
imp 113 121
all 122
all 123
all 124
all 125
= 7 5
imp 127 80
all 128
imp 129 80
imp 130 80
all 131
= 1 0
imp 133 80
s 1
= 5 135
imp 136 80
all 137
imp 138 80
imp 134 139
all 140
imp 85 80
s 17
+ 143 1
= 144 5
imp 145 80
all 146
imp 147 80
imp 142 148
imp 89 149
all 150
all 151
= 0 1
imp 153 80
+ 51 1
= 155 5
imp 156 80
all 157
imp 158 80
imp 154 159
imp 83 160
hyp
spec 151 0 162
spec 161 1 163
spec 83 1 162
mp 83 164 165
s 51
+ 167 1
= 168 51
imp 169 80
all 170
imp 171 80
spec 131 51 162
* 17 17
+ 174 1
= 175 51
imp 176 80
all 177
imp 178 80
= 168 174
imp 180 80
all 181
imp 182 80
* 93 93
= 168 184
imp 185 80
all 186
imp 187 80
+ 184 1
= 189 5
imp 190 80
all 191
imp 192 80
= 168 5
imp 194 80
all 195
imp 196 80
imp 193 197
imp 188 198
= 168 17
imp 200 80
all 201
imp 202 80
imp 89 197
imp 203 204
all 205
* 5 5
spec 106 167 162
spec 206 207 208
spec 199 51 209
* 167 167
+ 211 1
= 212 174
imp 213 80
all 214
imp 215 80
= 168 211
imp 217 80
all 218
imp 219 80
= 212 5
imp 221 80
all 222
imp 223 80
imp 224 197
imp 220 225
spec 206 211 208
spec 226 207 227
= 168 167
imp 229 80
all 230
imp 231 80
imp 197 197
imp 232 233
spec 206 167 208
spec 234 211 235
= 167 167
= 167 1
imp 238 197
spec 91 167 162
spec 239 167 240
refl 167
law 242
mp 237 241 243
mp 232 236 244
s 167
s 246
+ 247 1
= 248 211
imp 249 80
all 250
imp 251 80
= 168 247
imp 253 80
all 254
imp 255 80
= 248 5
imp 257 80
all 258
imp 259 80
imp 260 197
imp 256 261
spec 206 247 208
spec 262 211 263
+ 167 167
= 265 247
spec 254 167 162
= 265 1
+ 51 51
+ 51 269
+ 51 270
= 1 247
= 247 1
+ 270 51
= 274 1
+ 269 51
+ 51 276
= 277 155
+ 269 1
+ 51 155
= 279 280
+ 51 5
+ 282 1
+ 51 8
= 283 284
all 285
spec 23 51 162
spec 286 51 287
spec 281 51 288
refl 277
law 290
subst 278 276 270 289 291
+ 270 1
+ 51 279
= 293 294
spec 286 269 287
spec 295 51 296
subst 275 277 271 292 297
s 270
= 1 274
+ 270 0
s 301
= 302 135
add0 270
law 304
refl 302
law 306
subst 303 301 270 305 307
addS 270 0
law 309
subst 275 302 299 308 310
refl 274
law 312
subst 300 274 299 311 313
= 247 135
= 246 1
s 269
= 1 276
= 276 1
+ 269 0
s 320
= 321 135
add0 269
law 323
refl 321
law 325
subst 322 320 269 324 326
addS 269 0
law 328
subst 319 321 317 327 329
refl 276
law 331
subst 318 276 317 330 332
= 246 135
= 1 269
= 269 1
+ 51 0
s 337
= 338 135
add0 51
law 340
refl 338
law 342
subst 339 337 51 341 343
addS 51 0
law 345
subst 336 338 167 344 346
refl 269
law 348
subst 335 269 167 347 349
refl 246
law 351
subst 334 167 269 350 352
subst 316 317 276 333 353
subst 316 276 270 289 354
refl 247
law 356
subst 315 246 270 355 357
subst 273 299 274 314 358
subst 273 274 271 298 359
subst 272 247 271 360 357
+ 269 269
spec 281 269 288
+ 269 167
= 364 279
refl 364
law 366
subst 365 167 269 350 367
+ 1 167
= 265 369
refl 265
law 371
subst 370 167 269 350 372
subst 268 364 362 368 373
subst 268 362 271 363 374
subst 268 271 247 361 375
mp 266 267 376
intro 377
mp 256 264 378
= 247 211
imp 273 260
spec 91 247 162
spec 381 211 382
= 1 211
= 211 1
* 269 269
= 386 1
* 51 269
+ 388 388
= 389 1
+ 269 388
= 391 279
= 388 1
* 51 51
+ 394 394
= 395 1
+ 51 394
= 397 155
spec 53 51 162
refl 397
law 400
subst 398 394 51 399 401
+ 1 394
= 395 403
refl 395
law 405
subst 404 394 51 399 406
subst 396 397 269 402 407
* 51 155
+ 394 52
= 409 410
* 51 8
* 51 5
+ 413 52
= 412 414
all 415
spec 71 51 162
spec 416 51 417
spec 411 51 418
subst 393 395 269 408 419
refl 391
law 421
subst 392 388 269 420 422
+ 1 388
= 389 424
refl 389
law 426
subst 425 388 269 420 427
subst 390 391 362 423 428
* 269 1
+ 52 52
= 430 431
* 282 1
+ 52 56
= 433 434
all 435
spec 77 51 162
spec 436 51 437
spec 432 269 438
subst 387 389 362 429 439
subst 387 362 271 363 440
* 269 167
= 442 430
refl 442
law 444
subst 443 167 269 350 445
* 1 167
= 211 447
refl 211
law 449
subst 448 167 269 350 450
subst 385 442 386 446 451
subst 385 386 271 441 452
subst 384 211 271 453 450
subst 273 271 211 454 360
mp 380 383 455
mp 252 379 456
mp 220 245 457
mp 220 228 458
= 168 93
imp 460 80
all 461
imp 462 80
= 212 116
imp 464 80
all 465
imp 466 80
imp 197 467
imp 463 468
= 168 108
imp 470 80
all 471
imp 472 80
* 167 17
+ 474 1
* 108 5
= 475 476
imp 477 80
all 478
imp 479 80
imp 89 480
imp 473 481
all 482
= 475 116
imp 484 80
all 485
imp 486 80
imp 89 487
imp 463 488
all 489
all 490
spec 125 167 162
spec 491 5 492
spec 483 167 493
spec 469 5 494
mp 203 495 162
mp 203 496 162
mp 216 459 497
mp 183 210 498
= 207 51
= 174 1
imp 501 193
spec 91 207 162
spec 502 51 503
* 1 1
* 17 505
+ 506 51
* 93 505
+ 508 51
= 509 51
= 1 5
refl 0
law 512
subst 133 0 1 162 513
refl 1
law 515
subst 511 1 0 514 516
* 0 0
* 93 518
+ 519 51
= 520 1
+ 0 51
spec 3 51 162
+ 1 51
= 520 524
* 17 518
= 519 1
* 17 0
mul0 17
law 529
* 93 1
= 519 531
mul0 0
law 533
refl 526
law 535
subst 532 518 0 534 536
subst 527 528 0 530 537
+ 526 51
refl 539
law 540
subst 525 526 0 538 541
subst 521 522 51 523 542
subst 510 0 1 517 543
subst 501 507 51 544 162
mp 500 504 545
mp 179 499 546
mp 172 173 547
intro 548
mp 154 166 549
intro 550
intro 551
gen 552
gen 553
gen 554
intro 555
s 93
+ 557 1
= 558 17
imp 559 80
all 560
imp 561 80
spec 140 1 162
mp 134 563 162
s 108
+ 565 1
= 566 93
imp 567 80
all 568
imp 569 80
spec 568 1 162
+ 565 5
= 572 1
+ 93 5
= 1 93
+ 108 17
= 1 576
refl 574
law 578
subst 577 574 17 162 579
refl 17
law 581
subst 575 17 574 580 582
= 572 109
= 1 17
refl 5
law 586
subst 585 5 135 162 587
+ 1 93
+ 51 589
+ 93 135
+ 108 6
= 1 592
= 592 1
+ 93 155
+ 108 282
= 596 1
+ 51 94
+ 108 5
+ 51 599
= 600 155
+ 1 108
= 109 602
spec 15 93 162
spec 603 1 604
refl 598
law 606
subst 601 94 589 605 607
+ 108 155
+ 51 109
= 609 610
v n5
+ 612 8
+ 612 1
+ 5 614
= 613 615
all 616
spec 34 93 162
spec 617 51 618
spec 611 1 619
subst 597 598 590 608 620
= 592 109
= 6 1
spec 15 1 162
spec 14 51 624
+ 5 51
= 1 626
= 626 1
+ 1 0
s 629
+ 5 0
s 631
= 632 135
add0 1
law 634
refl 630
law 636
subst 633 629 1 635 637
addS 1 0
law 639
subst 628 630 135 638 640
refl 524
law 642
subst 627 524 135 641 643
subst 623 524 155 625 644
refl 591
law 646
subst 622 135 155 645 647
subst 594 595 590 621 648
subst 593 591 590 649 647
+ 51 93
+ 651 1
+ 51 108
+ 653 5
= 654 1
+ 653 1
= 656 610
spec 286 93 287
spec 657 1 658
subst 655 598 590 608 659
= 572 13
= 565 1
+ 93 51
spec 603 51 604
+ 108 51
= 1 665
= 665 1
+ 93 0
s 668
+ 108 0
s 670
= 671 135
add0 93
law 673
refl 669
law 675
subst 672 668 93 674 676
addS 93 0
law 678
subst 667 669 557 677 679
refl 663
law 681
subst 666 663 557 680 682
subst 662 663 651 664 683
refl 558
law 685
subst 661 557 651 684 686
subst 573 652 590 660 687
subst 573 590 591 650 688
subst 584 135 5 588 689
subst 573 574 17 583 690
mp 559 571 691
intro 692
mp 570 162 693
intro 694
gen 695
mp 138 564 696
intro 697
dne 698
mp 562 162 699
intro 700
= 93 1
= 93 94
subst 511 1 0 162 516
= 1 668
+ 17 0
add0 17
law 707
refl 706
law 709
subst 705 706 17 708 710
subst 703 0 1 704 711
subst 702 25 5 162 712
mp 37 162 713
intro 714
dne 715
mp 562 162 716
intro 717
mp 134 701 718
intro 719
dne 720
mp 562 162 721
intro 722
gen 723
mp 88 162 724
intro 725
dne 726
intro 727
intro 728
gen 729
gen 730
mp 152 556 731
intro 732
= 135 0
imp 734 80
= 6 135
imp 736 80
all 737
imp 738 80
imp 735 739
imp 140 740
all 741
= 0 0
imp 743 80
= 0 135
imp 745 80
all 746
imp 747 80
imp 744 748
ind 140
mp 743 162 513
intro 751
dne 752
intro 753
mp 749 750 754
= 135 135
spec 737 1 162
refl 135
law 758
mp 756 757 759
intro 760
intro 761
intro 762
gen 763
mp 742 755 764
mp 141 733 765
intro 766
nz 1
law 768
+ 5 135
= 770 631
+ 1 6
= 772 629
= 6 0
imp 773 774
+ 1 143
= 776 13
= 143 5
imp 777 778
all 779
spec 46 135 162
spec 780 0 781
spec 775 5 782
+ 17 6
= 784 1
+ 143 5
= 786 1
= 1 706
add0 5
law 789
refl 631
law 791
subst 788 631 5 790 792
subst 787 5 631 793 162
+ 51 13
= 1 786
+ 51 17
+ 797 5
= 798 1
+ 51 18
= 800 155
= 25 42
spec 15 5 162
spec 802 1 803
refl 284
law 805
subst 801 8 13 804 806
+ 797 1
+ 51 25
= 808 809
spec 286 5 287
spec 810 1 811
subst 799 284 795 807 812
= 786 13
= 143 1
spec 802 51 803
+ 17 51
= 1 817
= 817 1
s 706
= 820 135
refl 632
law 822
subst 821 631 5 790 823
addS 5 0
law 825
subst 819 632 6 824 826
refl 626
law 828
subst 818 626 6 827 829
subst 815 626 282 816 830
refl 7
law 832
subst 814 6 282 831 833
subst 787 283 795 813 834
subst 796 7 795 835 833
+ 5 155
+ 17 282
= 838 1
+ 17 155
= 840 809
+ 93 8
+ 5 94
= 842 843
all 844
spec 34 5 162
spec 845 51 846
spec 841 1 847
subst 839 284 795 807 848
= 784 25
refl 770
law 851
subst 850 135 155 645 852
subst 785 837 795 849 853
subst 785 795 7 836 854
subst 785 7 631 794 855
mp 771 783 856
mp 734 769 857
mp 80 162 858
intro 859
gen 860
mp 129 162 861
intro 862
dne 863
intro 864
gen 865
mp 132 767 866
intro 867
* 612 93
+ 869 1
= 870 114
imp 871 80
all 872
imp 873 80
v n6
* 875 108
+ 876 1
= 877 869
imp 878 80
all 879
imp 880 80
* 5 93
* 108 1
+ 882 883
+ 869 884
= 885 114
spec 879 884 162
* 17 108
+ 888 61
+ 876 889
* 1 93
= 890 891
+ 612 5
= 1 612
+ 875 17
= 1 895
refl 893
law 897
subst 896 893 108 162 898
refl 108
law 900
subst 894 108 893 899 901
* 895 5
+ 888 903
+ 876 904
* 895 1
= 905 906
= 1 599
refl 94
law 909
subst 908 94 17 162 910
subst 575 17 94 911 582
= 905 1
* 1 612
* 93 612
+ 882 915
+ 914 916
+ 61 917
* 893 94
* 895 599
= 1 920
= 920 1
+ 5 612
* 923 589
+ 17 875
+ 5 108
* 925 926
= 927 1
+ 61 882
+ 914 915
+ 929 930
* 5 17
+ 932 888
* 5 875
* 108 875
+ 934 935
+ 933 936
= 937 1
+ 882 930
+ 61 939
+ 888 936
+ 932 941
+ 932 1
= 942 943
+ 934 1
+ 888 945
+ 888 1
+ 934 947
= 946 948
+ 915 8
+ 915 1
+ 5 951
= 950 952
all 953
spec 34 882 162
spec 954 914 955
spec 949 915 956
refl 940
law 958
subst 944 939 917 957 959
+ 933 1
+ 932 947
= 961 962
* 17 93
+ 964 5
+ 965 1
+ 964 8
= 966 967
all 968
spec 23 61 162
spec 969 882 970
spec 963 930 971
subst 938 940 918 960 972
* 5 589
* 612 589
+ 974 975
* 17 926
* 875 926
+ 977 978
= 979 1
+ 929 975
+ 933 978
= 982 961
= 978 1
* 612 1
+ 985 869
* 875 5
+ 987 876
= 988 1
+ 914 869
+ 934 876
= 991 945
* 875 1
* 1 875
= 993 994
spec 63 612 162
spec 995 93 996
refl 990
law 998
subst 992 869 915 997 999
+ 1 876
= 988 1001
spec 995 1 996
refl 986
law 1004
subst 1002 985 914 1003 1005
subst 989 990 930 1000 1006
* 875 8
+ 987 993
= 1008 1009
v n7
* 1011 8
* 1011 5
* 1011 1
+ 1013 1014
= 1012 1015
all 1016
spec 71 612 162
spec 1017 1 1018
spec 1010 93 1019
subst 984 986 930 1007 1020
refl 981
law 1022
subst 983 975 930 1021 1023
+ 1 978
= 979 1025
= 977 1
+ 56 882
+ 66 888
+ 1 888
= 1029 1030
* 1 17
= 67 1032
spec 63 5 162
spec 1033 1 1034
refl 1028
law 1036
subst 1031 56 61 1035 1037
* 93 8
+ 116 531
= 1039 1040
all 1041
spec 71 5 162
spec 1042 1 1043
spec 69 93 1044
subst 1027 1028 929 1038 1045
refl 976
law 1047
subst 1026 974 929 1046 1048
subst 980 981 931 1024 1049
* 925 1
+ 67 993
= 1051 1052
* 574 1
+ 531 56
= 1054 1055
all 1056
spec 77 5 162
spec 1057 612 1058
spec 1053 589 1059
subst 928 976 931 1050 1060
subst 928 931 918 973 1061
* 923 94
* 925 599
= 1064 1051
refl 1063
law 1066
subst 1065 94 589 605 1067
* 1 599
= 920 1069
+ 875 1
+ 1 875
= 1071 1072
spec 15 612 162
spec 1073 5 1074
refl 919
law 1076
subst 1070 893 923 1075 1077
subst 922 1063 924 1068 1078
subst 922 924 918 1062 1079
subst 921 919 918 1080 1077
+ 914 882
+ 61 1082
+ 915 1083
+ 934 888
+ 932 1085
+ 935 1086
= 1087 1
+ 915 1082
+ 61 1089
+ 935 1085
+ 932 1091
= 1092 943
= 1091 1
+ 915 882
+ 914 1095
+ 935 888
+ 934 1097
= 1098 945
+ 935 1
+ 1 935
= 1100 1101
spec 15 915 162
spec 1102 882 1103
refl 1096
law 1105
subst 1099 1095 916 1104 1106
+ 935 945
+ 934 1100
= 1108 1109
* 612 1011
+ 1111 8
+ 1111 1
+ 5 1113
= 1112 1114
all 1115
spec 34 915 162
spec 1116 914 1117
spec 1110 882 1118
subst 1094 1096 917 1107 1119
refl 1090
law 1121
subst 1093 1089 917 1120 1122
+ 935 943
+ 932 1100
= 1124 1125
spec 1116 61 1117
spec 1126 1082 1127
subst 1088 1090 918 1123 1128
* 893 1
+ 882 1130
+ 915 1131
+ 935 904
= 1133 1100
= 904 1
+ 61 914
+ 882 1136
+ 932 934
+ 888 1138
= 1139 1
+ 882 914
+ 61 1141
+ 888 934
+ 932 1143
= 1144 943
= 947 1030
spec 15 882 162
spec 1146 914 1147
refl 1142
law 1149
subst 1145 1141 1082 1148 1150
+ 888 943
= 1152 962
spec 954 61 955
spec 1153 914 1154
subst 1140 1142 1083 1151 1155
= 904 947
= 903 1
* 923 1
* 925 5
= 1160 1
+ 56 985
+ 66 987
= 1163 1
+ 61 985
+ 932 987
= 1166 943
refl 1165
law 1168
subst 1167 985 914 1003 1169
+ 1 987
= 1163 1171
refl 1162
law 1173
subst 1172 56 61 1035 1174
subst 1164 1165 1136 1170 1175
spec 1053 1 1059
subst 1161 1162 1136 1176 1177
= 903 61
refl 1130
law 1180
subst 1179 893 923 1075 1181
subst 1158 1159 1136 1178 1182
refl 1131
law 1184
subst 1157 1130 1136 1183 1185
subst 1135 1137 1083 1156 1186
refl 1132
law 1188
subst 1134 1131 1083 1187 1189
+ 1 904
= 905 1191
+ 869 1131
refl 1193
law 1194
subst 1192 869 915 997 1195
subst 913 1132 1084 1190 1196
subst 913 1084 918 1129 1197
subst 913 918 919 1081 1198
subst 907 94 17 912 1199
subst 892 893 108 902 1200
mp 886 887 1201
intro 1202
mp 881 162 1203
intro 1204
gen 1205
mp 97 162 1206
intro 1207
dne 1208
mp 874 162 1209
intro 1210
gen 1211
mp 112 162 1212
intro 1213
dne 1214
intro 1215
intro 1216
gen 1217
gen 1218
gen 1219
gen 1220
mp 126 868 1221
intro 1222
= 109 17
imp 1224 80
all 1225
imp 1226 80
= 614 93
imp 1228 80
all 1229
imp 1230 80
+ 108 8
= 1232 17
spec 1229 8 162
+ 612 18
= 1235 1
= 1235 13
= 1 108
+ 612 17
= 1 1239
refl 599
law 1241
subst 1240 599 93 162 1242
refl 93
law 1244
subst 1238 93 599 1243 1245
+ 1 926
+ 599 1
+ 1239 5
= 1 1249
= 1249 1
+ 926 1
+ 17 612
+ 1253 5
= 1254 1
+ 5 602
spec 845 1 846
spec 32 108 1257
+ 5 109
+ 17 893
= 1260 25
+ 1 612
= 614 1262
spec 15 108 162
spec 1263 1 1264
refl 1259
law 1266
subst 1261 109 602 1265 1267
+ 1253 1
+ 17 614
= 1269 1270
+ 574 1
= 1272 842
all 1273
spec 23 5 162
spec 1274 108 1275
spec 1271 1 1276
subst 1255 1259 1256 1268 1277
subst 1255 1256 1247 1258 1278
= 1249 13
spec 1263 5 1264
refl 1248
law 1282
subst 1280 599 926 1281 1283
subst 1251 1252 1247 1279 1284
subst 1250 1248 1247 1285 1283
+ 108 13
+ 5 17
+ 612 1288
= 1289 1
+ 1 599
+ 5 1239
= 1292 8
refl 1291
law 1294
subst 1293 599 926 1281 1295
+ 875 8
+ 5 1071
= 1297 1298
all 1299
spec 34 108 162
spec 1300 1 1301
spec 616 5 1302
subst 1290 1291 1247 1296 1303
= 1235 614
refl 1232
law 1306
subst 1305 8 13 804 1307
subst 1236 1287 1247 1304 1308
subst 1236 1247 1248 1286 1309
subst 1237 599 93 1246 1310
subst 1236 94 17 912 1311
mp 1233 1234 1312
intro 1313
mp 1231 162 1314
intro 1315
gen 1316
mp 97 162 1317
intro 1318
dne 1319
mp 1227 162 1320
intro 1321
gen 1322
mp 97 162 1323
intro 1324
dne 1325
intro 1326
intro 1327
gen 1328
gen 1329
gen 1330
mp 107 1223 1331
intro 1332
= 631 1
spec 87 0 162
= 706 1
subst 1336 5 1 162 790
mp 1334 1335 1337
intro 1338
intro 1339
gen 1340
gen 1341
mp 92 1333 1342
intro 1343
spec 81 1 162
spec 3 1 162
mp 3 1345 1346
intro 1347
gen 1348
mp 84 1344 1349
intro 1350
+ 93 17
* 1352 5
= 1353 1
* 1 18
* 5 1352
= 1356 1
+ 1032 61
+ 882 932
= 1359 1
+ 67 61
+ 116 932
+ 116 1
= 1362 1363
spec 63 1 162
spec 62 5 1365
refl 1361
law 1367
subst 1364 61 56 1366 1368
+ 1 932
= 1359 1370
spec 62 17 1365
refl 1358
law 1373
subst 1371 1032 67 1372 1374
subst 1360 1361 74 1369 1375
* 5 94
+ 882 56
= 1377 1378
spec 71 1 162
spec 70 17 1380
spec 1379 5 1381
subst 1357 1358 74 1376 1382
* 1352 1
* 1 1352
= 1384 1385
spec 63 18 162
spec 1386 1 1387
subst 1354 1355 74 1383 1388
gen 1389
gen 1390
gen 1391
mp 78 1351 1392
intro 1393
* 17 770
* 17 135
+ 66 1396
= 1395 1397
imp 69 1398
all 1399
* 5 629
* 5 0
+ 56 1402
= 1401 1403
ind 69
* 17 631
= 1406 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 1410 1411
= 1 528
mul0 5
law 1414
refl 1402
law 1416
subst 1413 1402 0 1415 1417
refl 1409
law 1419
subst 1412 0 1402 1418 1420
= 1 1410
add0 56
law 1423
subst 1422 1409 56 1424 1420
subst 1408 1409 1403 1421 1425
= 1406 67
refl 1401
law 1428
subst 1427 629 1 635 1429
subst 1407 56 1403 1426 1430
mp 1404 1405 1431
* 93 784
= 1433 1
* 17 9
s 18
* 93 1436
= 1437 1
+ 65 17
* 93 18
+ 1440 93
= 1441 1
+ 68 17
* 93 17
+ 1444 116
+ 1445 93
= 1446 1
+ 67 17
+ 66 1448
+ 116 93
+ 1444 1450
+ 1444 1
= 1451 1452
* 93 6
= 1 1454
mulS 17 1
law 1456
refl 1396
law 1458
subst 1455 1396 1448 1457 1459
refl 1449
law 1461
subst 1453 1448 1396 1460 1462
+ 1445 1
+ 1444 1363
= 1464 1465
* 108 93
+ 1467 5
+ 1468 1
+ 1467 8
= 1469 1470
all 1471
spec 23 66 162
spec 1472 67 1473
spec 1466 17 1474
subst 1447 1449 1397 1463 1475
= 1441 589
refl 1439
law 1478
subst 1477 65 68 162 1479
subst 1442 1443 1397 1476 1480
mulS 17 8
law 1482
subst 1438 1439 1397 1481 1483
= 1433 531
addS 5 1
law 1486
refl 1395
law 1488
subst 1485 770 9 1487 1489
subst 1434 1435 1397 1484 1490
intro 1491
gen 1492
mp 1400 1432 1493
gen 1494
gen 1495
mp 72 1394 1496
intro 1497
* 5 135
* 135 5
= 1499 1500
imp 62 1501
all 1502
* 1 0
= 1504 48
ind 62
= 1402 1
* 0 5
= 1 1508
spec 49 1 162
refl 48
law 1511
subst 1509 48 0 1510 1512
mul0 1
law 1514
subst 1507 0 48 1513 1515
mp 1505 1506 1516
* 17 6
= 1518 1
+ 56 5
+ 66 17
= 1521 1
+ 61 5
* 6 17
= 1 1524
spec 59 1 162
spec 58 5 1526
refl 1500
law 1528
subst 1525 1500 1523 1527 1529
= 1521 42
refl 1520
law 1532
subst 1531 56 61 162 1533
subst 1522 1523 1500 1530 1534
mulS 5 1
law 1536
subst 1519 1520 1500 1535 1537
intro 1538
gen 1539
mp 1503 1517 1540
gen 1541
mp 64 1498 1542
intro 1543
* 6 135
+ 1499 135
= 1545 1546
imp 58 1547
all 1548
* 135 0
+ 1504 0
= 1550 1551
ind 58
* 6 0
= 1554 1
+ 1402 0
= 1 1556
add0 1504
law 1558
refl 1551
law 1560
subst 1557 1551 1504 1559 1561
= 1 1402
refl 1504
law 1564
subst 1563 1504 0 1515 1565
subst 153 1504 1551 1562 1566
mul0 135
law 1568
subst 1555 0 1551 1567 1569
mp 1552 1553 1570
* 143 6
= 1572 1
+ 55 6
* 143 5
+ 1575 143
= 1576 1
+ 57 6
+ 66 5
+ 1579 143
= 1580 1
+ 57 5
s 1582
+ 1579 17
s 1584
= 1585 1
+ 1520 1
s 1587
+ 1521 5
s 1589
= 1590 1
+ 1520 135
+ 1521 6
= 1593 772
= 1 1518
refl 1499
law 1596
subst 1595 1499 1520 1537 1597
refl 1592
law 1599
subst 1594 1520 1499 1598 1600
= 1 1593
addS 1520 1
law 1603
subst 1602 1592 1588 1604 1600
subst 1591 1592 1546 1601 1605
= 1585 135
+ 1579 1
+ 1411 5
= 1608 1609
+ 1444 5
+ 1611 1
+ 1452 5
= 1612 1613
all 1614
spec 29 56 162
spec 1615 1 1616
spec 1610 5 1617
refl 1583
law 1619
subst 1607 1582 1587 1618 1620
subst 1586 1588 1546 1606 1621
addS 57 5
law 1623
subst 1581 1583 1546 1622 1624
= 1576 776
refl 1574
law 1627
subst 1626 55 57 162 1628
subst 1577 1578 1546 1625 1629
mulS 6 1
law 1631
subst 1573 1574 1546 1630 1632
intro 1633
gen 1634
mp 1549 1571 1635
gen 1636
mp 60 1544 1637
intro 1638
* 51 135
= 1640 135
imp 53 1641
all 1642
* 51 0
= 1644 0
ind 53
mul0 51
law 1647
mp 1645 1646 1648
* 51 6
= 1650 1
+ 52 51
+ 413 51
= 1653 1
+ 52 0
s 1655
+ 413 0
s 1657
= 1658 1
s 52
s 413
= 1661 135
refl 1660
law 1663
subst 1662 52 1 162 1664
= 1658 135
add0 52
law 1667
refl 1656
law 1669
subst 1666 1655 52 1668 1670
subst 1659 1660 135 1665 1671
addS 52 0
law 1673
subst 1654 1656 135 1672 1674
mulS 51 1
law 1676
subst 1651 1652 135 1675 1677
intro 1678
gen 1679
mp 1643 1649 1680
mp 54 1639 1681
intro 1682
* 0 135
= 1684 0
imp 49 1685
all 1686
= 518 0
ind 49
mp 1688 1689 534
* 0 6
= 1691 1
+ 48 0
+ 1508 0
= 1694 1
add0 48
law 1696
subst 1695 48 0 162 1697
mulS 0 1
law 1699
subst 1692 1693 0 1698 1700
intro 1701
gen 1702
mp 1687 1690 1703
mp 50 1683 1704
intro 1705
= 94 25
= 93 17
imp 1707 1708
= 109 8
= 108 5
imp 1710 1711
all 1712
spec 40 17 162
spec 1713 5 1714
spec 1709 1 1715
= 574 1
+ 5 93
= 1718 1
spec 14 5 624
subst 1719 13 8 1720 162
= 94 589
spec 15 17 162
spec 1722 1 1723
subst 1717 42 8 1721 1724
mp 36 1716 1725
intro 1726
gen 1727
gen 1728
gen 1729
mp 47 1706 1730
intro 1731
+ 17 135
= 1733 770
imp 1734 37
imp 38 1735
all 1736
= 631 629
imp 1738 85
ind 38
= 17 1
subst 1336 629 1 635 162
subst 1741 631 1 1742 793
intro 1743
mp 1739 1740 1744
s 25
= 1746 9
inj 25 8
law 1748
s 574
= 1750 1
+ 93 6
= 1752 1
subst 1753 770 9 1487 162
= 1 1752
addS 17 1
law 1756
refl 1733
law 1758
subst 1755 1733 1746 1757 1759
subst 1751 1733 9 1754 1760
mp 1747 1749 1761
mp 36 162 1762
intro 1763
intro 1764
gen 1765
mp 1737 1745 1766
gen 1767
gen 1768
mp 41 1732 1769
intro 1770
+ 93 18
= 1772 1
+ 1352 5
= 1774 1
+ 1288 1
+ 17 93
+ 1777 1
+ 17 94
= 1778 1779
spec 1274 17 1275
spec 1780 1 1781
= 1774 13
spec 1722 5 1723
refl 19
law 1785
subst 1783 18 1288 1784 1786
subst 1775 1776 31 1782 1787
= 1 1774
+ 1352 1
+ 93 25
= 1790 1791
= 1248 1232
all 1793
spec 23 17 162
spec 1794 5 1795
spec 1792 1 1796
subst 1789 19 20 1797 1786
subst 1773 19 31 1788 1798
gen 1799
gen 1800
gen 1801
mp 35 1771 1802
intro 1803
+ 17 13
+ 574 17
= 1 1806
spec 1794 1 1795
spec 1273 5 1808
refl 26
law 1810
subst 1807 26 1805 1809 1811
= 1772 94
refl 20
law 1814
subst 1813 8 13 804 1815
subst 1773 1805 26 1812 1816
subst 1775 20 26 1817 1797
gen 1818
gen 1819
gen 1820
mp 30 1804 1821
intro 1822
+ 18 135
+ 17 770
= 1824 1825
imp 21 1826
all 1827
+ 8 0
+ 5 629
= 1829 1830
ind 21
+ 18 0
= 1833 1
= 18 25
= 1 631
refl 629
law 1837
subst 1836 629 1 635 1838
refl 8
law 1840
subst 1835 1 629 1839 1841
add0 8
law 1843
subst 1834 8 1830 1842 1844
mp 1831 1832 1845
+ 1352 6
= 1847 1
s 19
s 1774
= 1850 1
s 20
s 1772
= 1853 1
+ 17 9
+ 93 1436
= 1856 94
= 1 784
subst 1858 770 9 1487 852
refl 1855
law 1860
subst 1857 9 770 1859 1861
= 1 1856
addS 17 8
law 1864
subst 1863 1855 1852 1865 1861
subst 1854 1855 1825 1862 1866
= 1850 135
refl 1849
law 1869
subst 1868 19 20 162 1870
subst 1851 1852 1825 1867 1871
addS 18 1
law 1873
subst 1848 1849 1825 1872 1874
intro 1875
gen 1876
mp 1828 1846 1877
gen 1878
gen 1879
mp 24 1823 1880
intro 1881
+ 135 5
= 770 1883
imp 14 1884
all 1885
= 629 2
ind 14
+ 0 5
= 1 1889
refl 2
law 1891
subst 1890 2 1 1346 1892
subst 1334 1 2 1893 635
mp 1887 1888 1894
= 1436 1
s 13
+ 6 17
= 1 1898
spec 11 1 162
spec 10 5 1900
refl 1883
law 1902
subst 1899 1883 1897 1901 1903
= 1436 135
refl 9
law 1906
subst 1905 8 13 162 1907
subst 1896 1897 1883 1904 1908
subst 785 9 1883 1909 1487
intro 1910
gen 1911
mp 1886 1895 1912
gen 1913
mp 16 1882 1914
intro 1915
+ 6 135
s 770
= 1917 1918
imp 10 1919
all 1920
+ 135 0
= 1922 630
ind 10
+ 6 0
= 1925 1
subst 736 1 629 1839 759
add0 135
law 1928
subst 1926 135 630 1927 1929
mp 1923 1924 1930
+ 143 6
= 1932 1
s 7
s 786
= 1935 1
s 9
s 1436
= 1938 135
refl 1937
law 1940
subst 1939 9 770 1859 1941
= 1935 135
refl 1934
law 1944
subst 1943 7 9 162 1945
subst 1936 1937 1918 1942 1946
addS 6 1
law 1948
subst 1933 1934 1918 1947 1949
intro 1950
gen 1951
mp 1921 1931 1952
gen 1953
mp 12 1916 1954
intro 1955
+ 0 135
= 1957 135
imp 3 1958
all 1959
+ 0 0
= 1961 0
ind 3
add0 0
law 1964
mp 1962 1963 1965
+ 0 6
= 1967 1
s 2
s 1889
= 1970 135
refl 1969
law 1972
subst 1971 2 1 162 1973
addS 0 1
law 1975
subst 1968 1969 135 1974 1976
intro 1977
gen 1978
mp 1960 1966 1979
mp 4 1956 1980"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → (((n1 * n1) = ((n0 * (n2 * n2)) + (Nat.succ 0))) → ((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) → (((n1 * n1) = ((n0 * (n2 * n2)) + (Nat.succ 0))) → (∃ n3 : Nat, (((Nat.succ 0) + n3) = n2))))))) :=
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
