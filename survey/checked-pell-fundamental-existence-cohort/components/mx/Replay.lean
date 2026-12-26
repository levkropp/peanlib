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
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
= 3 10
imp 11 6
all 12
imp 13 6
* 10 10
v n2
* 2 2
* 16 17
+ 18 1
= 15 19
imp 20 6
imp 14 21
imp 22 6
s 1
+ 24 2
= 25 16
imp 26 6
all 27
imp 28 6
imp 23 29
imp 9 30
all 31
all 32
all 33"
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
= 8 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 2 5
imp 85 80
all 86
imp 87 80
all 88
= 5 1
= 25 5
imp 91 80
all 92
imp 93 80
imp 90 94
all 95
all 96
v n3
+ 98 1
= 99 17
imp 100 80
all 101
imp 102 80
= 99 5
imp 104 80
all 105
imp 106 80
imp 94 107
imp 103 108
all 109
all 110
all 111
v n4
+ 113 1
= 114 98
imp 115 80
all 116
imp 117 80
+ 113 17
+ 119 1
+ 98 5
= 120 121
imp 122 80
all 123
imp 124 80
imp 94 125
imp 118 126
all 127
all 128
all 129
all 130
* 113 17
+ 132 1
* 98 5
= 133 134
imp 135 80
all 136
imp 137 80
imp 94 138
imp 118 139
all 140
all 141
all 142
all 143
s 17
+ 145 1
= 146 6
imp 147 80
all 148
imp 149 80
imp 94 150
all 151
all 152
= 7 5
imp 154 80
all 155
imp 156 80
imp 157 80
all 158
= 1 0
imp 160 80
s 1
= 5 162
imp 163 80
all 164
imp 165 80
imp 161 166
all 167
imp 94 80
= 8 17
imp 170 80
all 171
imp 172 80
imp 169 173
all 174
all 175
imp 90 80
= 146 5
imp 178 80
all 179
imp 180 80
imp 177 181
imp 94 182
all 183
all 184
= 7 17
imp 186 80
all 187
imp 188 80
imp 169 189
all 190
all 191
+ 51 1
= 193 17
imp 194 80
all 195
imp 196 80
= 193 5
imp 198 80
all 199
imp 200 80
= 193 66
imp 202 80
all 203
imp 204 80
imp 201 205
imp 197 206
all 207
all 208
* 5 5
* 1 1
* 17 211
+ 212 51
= 210 213
imp 214 80
imp 201 215
imp 216 80
= 25 51
imp 218 80
all 219
imp 220 80
imp 221 80
imp 107 80
= 7 98
imp 224 80
all 225
imp 226 80
imp 223 227
hyp
spec 191 5 229
spec 228 51 230
s 51
+ 232 1
= 233 51
imp 234 80
all 235
imp 236 80
spec 158 51 229
* 17 17
+ 239 1
= 240 51
imp 241 80
all 242
imp 243 80
= 233 239
imp 245 80
all 246
imp 247 80
* 98 98
= 233 249
imp 250 80
all 251
imp 252 80
+ 249 1
= 254 5
imp 255 80
all 256
imp 257 80
= 233 5
imp 259 80
all 260
imp 261 80
imp 258 262
imp 253 263
= 233 17
imp 265 80
all 266
imp 267 80
imp 94 262
imp 268 269
all 270
spec 111 232 229
spec 271 210 272
spec 264 51 273
= 233 232
imp 275 80
all 276
imp 277 80
imp 262 262
imp 278 279
spec 271 232 272
spec 280 210 281
= 232 232
= 232 1
imp 284 262
spec 96 232 229
spec 285 232 286
refl 232
law 288
mp 283 287 289
mp 278 282 290
* 98 210
+ 292 51
+ 293 1
= 294 239
imp 295 80
all 296
imp 297 80
= 233 293
imp 299 80
all 300
imp 301 80
* 113 239
+ 303 51
= 233 304
imp 305 80
all 306
imp 307 80
+ 304 1
= 309 5
imp 310 80
all 311
imp 312 80
imp 313 262
imp 308 314
spec 271 213 272
spec 315 210 316
+ 51 51
+ 318 1
= 319 293
imp 320 80
all 321
imp 322 80
= 233 318
imp 324 80
all 325
imp 326 80
= 319 5
imp 328 80
all 329
imp 330 80
imp 331 262
imp 327 332
spec 271 318 272
spec 333 213 334
= 232 318
spec 285 318 286
= 1 318
= 318 1
+ 51 0
s 340
= 341 162
add0 51
law 343
refl 341
law 345
subst 342 340 51 344 346
addS 51 0
law 348
subst 339 341 232 347 349
refl 318
law 351
subst 338 318 232 350 352
mp 336 337 353
mp 327 335 354
= 294 293
imp 356 80
all 357
imp 358 80
= 319 304
imp 360 80
all 361
imp 362 80
imp 313 331
imp 363 364
= 319 17
imp 366 80
all 367
imp 368 80
imp 94 331
imp 369 370
all 371
spec 111 318 229
spec 372 213 373
spec 365 213 374
= 193 51
imp 376 80
all 377
imp 378 80
= 193 292
imp 380 80
all 381
imp 382 80
= 193 303
imp 384 80
all 385
imp 386 80
+ 303 5
= 319 388
imp 389 80
all 390
imp 391 80
imp 201 392
imp 387 393
v n5
* 395 249
= 193 396
imp 397 80
all 398
imp 399 80
+ 51 17
+ 401 1
+ 396 5
= 402 403
imp 404 80
all 405
imp 406 80
imp 94 407
imp 400 408
all 409
= 193 98
imp 411 80
all 412
imp 413 80
= 402 121
imp 415 80
all 416
imp 417 80
imp 94 418
imp 414 419
all 420
all 421
spec 130 51 229
spec 422 212 423
spec 410 51 424
spec 394 51 425
= 193 210
imp 427 80
all 428
imp 429 80
= 193 113
imp 431 80
all 432
imp 433 80
* 113 5
= 193 435
imp 436 80
all 437
imp 438 80
imp 201 439
imp 434 440
spec 208 17 229
spec 441 211 442
mp 414 443 229
spec 208 1 229
spec 207 1 445
mp 201 446 229
mp 201 447 229
mp 430 444 448
mp 383 426 449
spec 83 51 229
mp 379 450 451
mp 323 375 452
= 213 213
= 293 1
imp 455 313
spec 96 213 229
spec 456 213 457
refl 213
law 459
mp 454 458 460
mp 359 453 461
mp 323 355 462
mp 302 317 463
= 213 210
spec 456 210 457
= 1 239
refl 210
law 468
subst 467 210 213 229 469
mp 465 466 470
mp 298 464 471
mp 248 291 472
mp 248 274 473
= 240 239
imp 475 80
all 476
imp 477 80
= 254 249
imp 479 80
all 480
imp 481 80
imp 258 258
imp 482 483
* 113 113
+ 485 1
= 486 17
imp 487 80
all 488
imp 489 80
= 486 5
imp 491 80
all 492
imp 493 80
imp 94 494
imp 490 495
all 496
spec 111 210 229
spec 497 210 498
spec 484 51 499
= 210 210
= 239 1
imp 502 258
spec 96 210 229
spec 503 210 504
mp 501 505 469
mp 478 500 506
* 51 51
+ 508 1
= 509 51
imp 510 80
all 511
imp 512 80
= 240 508
imp 514 80
all 515
imp 516 80
= 254 508
imp 518 80
all 519
imp 520 80
= 509 5
imp 522 80
all 523
imp 524 80
imp 525 258
imp 521 526
spec 497 508 498
spec 527 51 528
= 99 51
imp 530 80
all 531
imp 532 80
* 51 5
= 254 534
imp 535 80
all 536
imp 537 80
imp 107 538
imp 533 539
= 114 51
imp 541 80
all 542
imp 543 80
= 133 534
imp 545 80
all 546
imp 547 80
imp 94 548
imp 544 549
all 550
+ 395 1
= 552 98
imp 553 80
all 554
imp 555 80
* 395 17
+ 557 1
= 558 134
imp 559 80
all 560
imp 561 80
imp 94 562
imp 556 563
all 564
all 565
spec 143 5 229
spec 566 51 567
spec 551 5 568
spec 540 51 569
mp 221 570 229
mp 221 571 229
mp 517 529 572
= 508 51
= 508 1
imp 575 525
spec 96 508 229
spec 576 51 577
spec 53 51 229
mp 574 578 579
mp 513 573 580
mp 244 507 581
mp 244 474 582
mp 237 238 583
intro 584
mp 222 231 585
intro 586
mp 214 229 229
intro 588
intro 589
mp 216 229 590
intro 591
dne 592
mp 214 587 593
intro 594
mp 201 229 229
intro 596
intro 597
mp 216 229 598
intro 599
dne 600
mp 201 595 601
intro 602
mp 217 603 229
intro 604
intro 605
gen 606
gen 607
gen 608
intro 609
= 509 66
imp 611 80
all 612
imp 613 80
= 193 508
imp 615 80
all 616
imp 617 80
imp 525 201
imp 618 619
imp 94 201
imp 197 621
all 622
spec 111 51 229
spec 623 508 624
spec 620 56 625
= 51 508
= 51 1
imp 628 201
spec 96 51 229
spec 629 508 630
= 1 508
refl 508
law 633
subst 632 508 51 579 634
mp 627 631 635
mp 618 626 636
= 509 134
imp 638 80
all 639
imp 640 80
imp 201 641
imp 414 642
* 51 17
+ 644 1
= 645 435
imp 646 80
all 647
imp 648 80
imp 94 649
imp 434 650
all 651
= 645 134
imp 653 80
all 654
imp 655 80
imp 94 656
imp 414 657
all 658
all 659
spec 143 51 229
spec 660 5 661
spec 652 51 662
spec 643 1 663
mp 197 664 229
mp 201 665 229
mp 614 637 666
intro 667
intro 668
gen 669
gen 670
mp 209 610 671
intro 672
= 1 5
imp 674 80
spec 184 1 229
spec 183 5 676
= 8 98
imp 678 80
all 679
imp 680 80
imp 223 681
spec 175 5 229
spec 682 1 683
mp 169 684 229
mp 173 677 685
= 17 1
imp 687 107
spec 96 5 229
spec 688 1 689
refl 1
law 691
subst 674 1 5 229 692
mp 90 690 693
mp 94 229 694
intro 695
mp 675 686 696
intro 697
gen 698
gen 699
mp 192 673 700
intro 701
s 98
+ 703 1
= 704 17
imp 705 80
all 706
imp 707 80
spec 167 1 229
mp 161 709 229
s 113
+ 711 1
= 712 98
imp 713 80
all 714
imp 715 80
spec 714 1 229
+ 711 5
= 718 1
= 1 98
= 1 119
refl 121
law 722
subst 721 121 17 229 723
refl 17
law 725
subst 720 17 121 724 726
= 718 114
= 1 17
refl 5
law 730
subst 729 5 162 229 731
+ 1 98
+ 51 733
+ 98 162
+ 113 6
= 1 736
= 736 1
+ 98 193
+ 51 5
+ 113 740
= 741 1
+ 51 99
+ 113 5
+ 51 744
= 745 193
+ 1 113
= 114 747
spec 15 98 229
spec 748 1 749
refl 743
law 751
subst 746 99 733 750 752
+ 113 193
+ 51 114
= 754 755
+ 395 8
+ 5 552
= 757 758
all 759
spec 34 98 229
spec 760 51 761
spec 756 1 762
subst 742 743 734 753 763
= 736 114
= 6 1
+ 1 51
spec 15 1 229
spec 14 51 768
+ 5 51
= 1 770
= 770 1
+ 1 0
s 773
+ 5 0
s 775
= 776 162
add0 1
law 778
refl 774
law 780
subst 777 773 1 779 781
addS 1 0
law 783
subst 772 774 162 782 784
refl 767
law 786
subst 771 767 162 785 787
subst 766 767 193 769 788
refl 735
law 790
subst 765 162 193 789 791
subst 738 739 734 764 792
subst 737 735 734 793 791
+ 51 98
+ 795 1
+ 51 113
+ 797 5
= 798 1
+ 797 1
= 800 755
+ 740 1
+ 51 8
= 802 803
all 804
spec 23 51 229
spec 805 98 806
spec 801 1 807
subst 799 743 734 753 808
= 718 13
= 711 1
+ 98 51
spec 748 51 749
+ 113 51
= 1 814
= 814 1
+ 98 0
s 817
+ 113 0
s 819
= 820 162
add0 98
law 822
refl 818
law 824
subst 821 817 98 823 825
addS 98 0
law 827
subst 816 818 703 826 828
refl 812
law 830
subst 815 812 703 829 831
subst 811 812 795 813 832
refl 704
law 834
subst 810 703 795 833 835
subst 719 796 734 809 836
subst 719 734 735 794 837
subst 728 162 5 732 838
subst 719 121 17 727 839
mp 705 717 840
intro 841
mp 716 229 842
intro 843
gen 844
mp 165 710 845
intro 846
dne 847
mp 708 229 848
intro 849
= 98 1
= 98 99
subst 674 1 0 229 692
= 1 817
+ 17 0
add0 17
law 856
refl 855
law 858
subst 854 855 17 857 859
subst 852 0 1 853 860
subst 851 25 5 229 861
mp 37 229 862
intro 863
dne 864
mp 708 229 865
intro 866
mp 161 850 867
intro 868
dne 869
mp 708 229 870
intro 871
gen 872
mp 93 229 873
intro 874
dne 875
intro 876
intro 877
gen 878
gen 879
mp 185 702 880
intro 881
imp 181 80
= 8 145
imp 884 80
all 885
imp 886 80
imp 883 887
all 888
imp 175 889
all 890
imp 88 80
= 8 0
imp 893 80
all 894
imp 895 80
imp 892 896
all 897
ind 175
spec 88 1 229
mp 88 229 900
intro 901
dne 902
intro 903
gen 904
mp 898 899 905
= 25 703
imp 907 80
all 908
imp 909 80
= 8 711
imp 911 80
all 912
imp 913 80
spec 152 1 229
spec 151 17 915
= 114 5
imp 917 80
all 918
imp 919 80
imp 920 80
= 8 113
imp 922 80
all 923
imp 924 80
imp 921 925
spec 926 1 229
= 712 5
imp 928 80
all 929
imp 930 80
= 712 6
imp 932 80
all 933
imp 934 80
imp 920 935
spec 152 17 229
spec 936 1 937
mp 107 938 229
subst 931 162 5 732 939
mp 708 229 940
intro 941
mp 223 927 942
mp 681 916 943
subst 914 162 5 732 944
mp 910 229 945
intro 946
gen 947
mp 165 710 948
intro 949
dne 950
mp 887 229 951
intro 952
= 8 703
imp 954 80
all 955
imp 956 80
spec 88 6 229
subst 957 0 1 853 958
mp 887 229 959
intro 960
mp 161 953 961
intro 962
dne 963
intro 964
gen 965
intro 966
gen 967
mp 891 906 968
mp 176 882 969
intro 970
= 162 0
imp 972 80
= 6 162
imp 974 80
all 975
imp 976 80
imp 973 977
imp 167 978
all 979
= 0 0
imp 981 80
= 0 162
imp 983 80
all 984
imp 985 80
imp 982 986
ind 167
refl 0
law 989
mp 981 229 990
intro 991
dne 992
intro 993
mp 987 988 994
= 162 162
spec 975 1 229
refl 162
law 998
mp 996 997 999
intro 1000
intro 1001
intro 1002
gen 1003
mp 980 995 1004
mp 168 971 1005
intro 1006
nz 1
law 1008
+ 5 162
= 1010 775
+ 1 6
= 1012 773
= 6 0
imp 1013 1014
+ 1 145
= 1016 13
= 145 5
imp 1017 1018
all 1019
spec 46 162 229
spec 1020 0 1021
spec 1015 5 1022
+ 17 6
= 1024 1
+ 145 5
= 1026 1
= 1 855
add0 5
law 1029
refl 775
law 1031
subst 1028 775 5 1030 1032
subst 1027 5 775 1033 229
+ 51 13
= 1 1026
+ 401 5
= 1037 1
+ 51 18
= 1039 193
= 25 42
spec 15 5 229
spec 1041 1 1042
refl 803
law 1044
subst 1040 8 13 1043 1045
+ 51 25
= 402 1047
spec 805 5 806
spec 1048 1 1049
subst 1038 803 1035 1046 1050
= 1026 13
= 145 1
spec 1041 51 1042
+ 17 51
= 1 1055
= 1055 1
s 855
= 1058 162
refl 776
law 1060
subst 1059 775 5 1030 1061
addS 5 0
law 1063
subst 1057 776 6 1062 1064
refl 770
law 1066
subst 1056 770 6 1065 1067
subst 1053 770 740 1054 1068
refl 7
law 1070
subst 1052 6 740 1069 1071
subst 1027 802 1035 1051 1072
subst 1036 7 1035 1073 1071
+ 5 193
+ 17 740
= 1076 1
+ 17 193
= 1078 1047
+ 98 8
+ 5 99
= 1080 1081
all 1082
spec 34 5 229
spec 1083 51 1084
spec 1079 1 1085
subst 1077 803 1035 1046 1086
= 1024 25
refl 1010
law 1089
subst 1088 162 193 789 1090
subst 1025 1075 1035 1087 1091
subst 1025 1035 7 1074 1092
subst 1025 7 775 1034 1093
mp 1011 1023 1094
mp 972 1009 1095
mp 80 229 1096
intro 1097
gen 1098
mp 156 229 1099
intro 1100
dne 1101
intro 1102
gen 1103
mp 159 1007 1104
intro 1105
= 704 145
imp 1107 80
all 1108
imp 1109 80
spec 1108 1 229
+ 703 5
= 1112 162
= 1 121
refl 25
law 1115
subst 1114 25 5 229 1116
subst 729 5 25 1117 731
= 1112 1
+ 51 42
s 25
s 121
= 1 1122
= 1122 1
+ 42 51
+ 5 98
+ 1126 51
= 1127 1
+ 1 401
= 1075 803
spec 34 1 229
spec 33 51 1131
spec 1130 17 1132
+ 1 1055
+ 5 812
= 1135 8
= 99 733
spec 15 17 229
spec 1137 51 1138
refl 1134
law 1140
subst 1136 1055 401 1139 1141
+ 1126 1
= 1143 1081
spec 23 1 229
spec 22 17 1145
spec 1144 51 1146
subst 1128 1134 1129 1142 1147
subst 1128 1129 1120 1133 1148
s 42
= 1 1127
+ 42 0
s 1152
+ 1126 0
s 1154
= 1155 162
add0 42
law 1157
refl 1153
law 1159
subst 1156 1152 42 1158 1160
addS 42 0
law 1162
subst 1128 1153 1150 1161 1163
refl 1125
law 1165
subst 1151 1125 1150 1164 1166
= 1122 162
spec 1137 1 1138
refl 1121
law 1170
subst 1168 25 42 1169 1171
subst 1124 1150 1125 1167 1172
subst 1124 1125 1120 1149 1173
subst 1123 1121 1120 1174 1171
+ 795 5
= 1176 1
+ 51 121
= 1178 193
refl 1047
law 1180
subst 1179 25 42 1169 1181
= 796 743
spec 805 17 806
spec 1183 1 1184
subst 1177 1047 1120 1182 1185
= 1112 13
= 703 1
= 1 812
= 812 1
= 818 162
refl 1058
law 1192
subst 1191 855 17 857 1193
addS 17 0
law 1195
subst 1190 1058 145 1194 1196
refl 1055
law 1198
subst 1189 1055 145 1197 1199
subst 1188 1055 401 1139 1200
refl 146
law 1202
subst 1187 145 401 1201 1203
subst 1119 402 1120 1186 1204
subst 1119 1120 1121 1175 1205
subst 1113 25 5 1118 1206
mp 147 1111 1207
intro 1208
mp 1110 229 1209
intro 1210
gen 1211
mp 93 229 1212
intro 1213
dne 1214
intro 1215
gen 1216
gen 1217
mp 153 1106 1218
intro 1219
* 395 98
+ 1221 1
= 1222 132
imp 1223 80
all 1224
imp 1225 80
v n6
* 1227 113
+ 1228 1
= 1229 1221
imp 1230 80
all 1231
imp 1232 80
* 5 98
* 113 1
+ 1234 1235
+ 1221 1236
= 1237 132
spec 1231 1236 229
* 17 113
+ 1240 61
+ 1228 1241
* 1 98
= 1242 1243
+ 395 5
= 1 395
+ 1227 17
= 1 1247
refl 1245
law 1249
subst 1248 1245 113 229 1250
refl 113
law 1252
subst 1246 113 1245 1251 1253
* 1247 5
+ 1240 1255
+ 1228 1256
* 1247 1
= 1257 1258
= 1 744
refl 99
law 1261
subst 1260 99 17 229 1262
subst 720 17 99 1263 726
= 1257 1
* 1 395
* 98 395
+ 1234 1267
+ 1266 1268
+ 61 1269
* 1245 99
* 1247 744
= 1 1272
= 1272 1
+ 5 395
* 1275 733
+ 17 1227
+ 5 113
* 1277 1278
= 1279 1
+ 61 1234
+ 1266 1267
+ 1281 1282
* 5 17
+ 1284 1240
* 5 1227
* 113 1227
+ 1286 1287
+ 1285 1288
= 1289 1
+ 1234 1282
+ 61 1291
+ 1240 1288
+ 1284 1293
+ 1284 1
= 1294 1295
+ 1286 1
+ 1240 1297
+ 1240 1
+ 1286 1299
= 1298 1300
+ 1267 8
+ 1267 1
+ 5 1303
= 1302 1304
all 1305
spec 34 1234 229
spec 1306 1266 1307
spec 1301 1267 1308
refl 1292
law 1310
subst 1296 1291 1269 1309 1311
+ 1285 1
+ 1284 1299
= 1313 1314
* 17 98
+ 1316 5
+ 1317 1
+ 1316 8
= 1318 1319
all 1320
spec 23 61 229
spec 1321 1234 1322
spec 1315 1282 1323
subst 1290 1292 1270 1312 1324
* 5 733
* 395 733
+ 1326 1327
* 17 1278
* 1227 1278
+ 1329 1330
= 1331 1
+ 1281 1327
+ 1285 1330
= 1334 1313
= 1330 1
* 395 1
+ 1337 1221
* 1227 5
+ 1339 1228
= 1340 1
+ 1266 1221
+ 1286 1228
= 1343 1297
* 1227 1
* 1 1227
= 1345 1346
spec 63 395 229
spec 1347 98 1348
refl 1342
law 1350
subst 1344 1221 1267 1349 1351
+ 1 1228
= 1340 1353
spec 1347 1 1348
refl 1338
law 1356
subst 1354 1337 1266 1355 1357
subst 1341 1342 1282 1352 1358
* 1227 8
+ 1339 1345
= 1360 1361
v n7
* 1363 8
* 1363 5
* 1363 1
+ 1365 1366
= 1364 1367
all 1368
spec 71 395 229
spec 1369 1 1370
spec 1362 98 1371
subst 1336 1338 1282 1359 1372
refl 1333
law 1374
subst 1335 1327 1282 1373 1375
+ 1 1330
= 1331 1377
= 1329 1
+ 56 1234
+ 66 1240
+ 1 1240
= 1381 1382
* 1 17
= 67 1384
spec 63 5 229
spec 1385 1 1386
refl 1380
law 1388
subst 1383 56 61 1387 1389
* 98 8
* 98 1
+ 134 1392
= 1391 1393
all 1394
spec 71 5 229
spec 1395 1 1396
spec 69 98 1397
subst 1379 1380 1281 1390 1398
refl 1328
law 1400
subst 1378 1326 1281 1399 1401
subst 1332 1333 1283 1376 1402
* 1277 1
+ 67 1345
= 1404 1405
* 121 1
+ 1392 56
= 1407 1408
all 1409
spec 77 5 229
spec 1410 395 1411
spec 1406 733 1412
subst 1280 1328 1283 1403 1413
subst 1280 1283 1270 1325 1414
* 1275 99
* 1277 744
= 1417 1404
refl 1416
law 1419
subst 1418 99 733 750 1420
* 1 744
= 1272 1422
+ 1227 1
+ 1 1227
= 1424 1425
spec 15 395 229
spec 1426 5 1427
refl 1271
law 1429
subst 1423 1245 1275 1428 1430
subst 1274 1416 1276 1421 1431
subst 1274 1276 1270 1415 1432
subst 1273 1271 1270 1433 1430
+ 1266 1234
+ 61 1435
+ 1267 1436
+ 1286 1240
+ 1284 1438
+ 1287 1439
= 1440 1
+ 1267 1435
+ 61 1442
+ 1287 1438
+ 1284 1444
= 1445 1295
= 1444 1
+ 1267 1234
+ 1266 1448
+ 1287 1240
+ 1286 1450
= 1451 1297
+ 1287 1
+ 1 1287
= 1453 1454
spec 15 1267 229
spec 1455 1234 1456
refl 1449
law 1458
subst 1452 1448 1268 1457 1459
+ 1287 1297
+ 1286 1453
= 1461 1462
* 395 1363
+ 1464 8
+ 1464 1
+ 5 1466
= 1465 1467
all 1468
spec 34 1267 229
spec 1469 1266 1470
spec 1463 1234 1471
subst 1447 1449 1269 1460 1472
refl 1443
law 1474
subst 1446 1442 1269 1473 1475
+ 1287 1295
+ 1284 1453
= 1477 1478
spec 1469 61 1470
spec 1479 1435 1480
subst 1441 1443 1270 1476 1481
* 1245 1
+ 1234 1483
+ 1267 1484
+ 1287 1256
= 1486 1453
= 1256 1
+ 61 1266
+ 1234 1489
+ 1284 1286
+ 1240 1491
= 1492 1
+ 1234 1266
+ 61 1494
+ 1240 1286
+ 1284 1496
= 1497 1295
= 1299 1382
spec 15 1234 229
spec 1499 1266 1500
refl 1495
law 1502
subst 1498 1494 1435 1501 1503
+ 1240 1295
= 1505 1314
spec 1306 61 1307
spec 1506 1266 1507
subst 1493 1495 1436 1504 1508
= 1256 1299
= 1255 1
* 1275 1
* 1277 5
= 1513 1
+ 56 1337
+ 66 1339
= 1516 1
+ 61 1337
+ 1284 1339
= 1519 1295
refl 1518
law 1521
subst 1520 1337 1266 1355 1522
+ 1 1339
= 1516 1524
refl 1515
law 1526
subst 1525 56 61 1387 1527
subst 1517 1518 1489 1523 1528
spec 1406 1 1412
subst 1514 1515 1489 1529 1530
= 1255 61
refl 1483
law 1533
subst 1532 1245 1275 1428 1534
subst 1511 1512 1489 1531 1535
refl 1484
law 1537
subst 1510 1483 1489 1536 1538
subst 1488 1490 1436 1509 1539
refl 1485
law 1541
subst 1487 1484 1436 1540 1542
+ 1 1256
= 1257 1544
+ 1221 1484
refl 1546
law 1547
subst 1545 1221 1267 1349 1548
subst 1265 1485 1437 1543 1549
subst 1265 1437 1270 1482 1550
subst 1265 1270 1271 1434 1551
subst 1259 99 17 1264 1552
subst 1244 1245 113 1254 1553
mp 1238 1239 1554
intro 1555
mp 1233 229 1556
intro 1557
gen 1558
mp 102 229 1559
intro 1560
dne 1561
mp 1226 229 1562
intro 1563
gen 1564
mp 117 229 1565
intro 1566
dne 1567
intro 1568
intro 1569
gen 1570
gen 1571
gen 1572
gen 1573
mp 144 1220 1574
intro 1575
+ 395 98
+ 1577 1
= 1578 119
imp 1579 80
all 1580
imp 1581 80
+ 1227 113
+ 1583 1
= 1584 1577
imp 1585 80
all 1586
imp 1587 80
+ 1577 8
= 1589 119
spec 1586 8 229
+ 1583 18
= 1592 733
+ 1247 1
= 1592 1594
= 1592 1
+ 98 395
+ 5 1597
+ 1 1598
+ 1245 99
+ 1247 744
= 1 1601
= 1601 1
+ 1275 733
+ 1277 1278
= 1605 1
+ 1 1597
+ 5 1607
spec 1083 1 1084
spec 32 1597 1609
+ 395 733
+ 5 1611
+ 1227 1278
+ 17 1613
= 1614 25
= 1613 1
+ 1 1577
+ 5 1583
= 1618 8
spec 1426 98 1427
refl 1617
law 1621
subst 1619 1577 1597 1620 1622
+ 1227 8
+ 5 1424
= 1624 1625
+ 1363 8
+ 1363 1
+ 5 1628
= 1627 1629
all 1630
spec 34 395 229
spec 1631 1 1632
spec 1626 98 1633
subst 1616 1617 1607 1623 1634
refl 1612
law 1636
subst 1615 1611 1607 1635 1637
+ 1277 1
+ 17 1424
= 1639 1640
+ 121 1
= 1642 1080
all 1643
spec 23 5 229
spec 1644 395 1645
spec 1641 733 1646
subst 1606 1612 1608 1638 1647
subst 1606 1608 1599 1610 1648
+ 1275 99
+ 1277 744
= 1651 1639
refl 1650
law 1653
subst 1652 99 733 750 1654
+ 1 744
= 1601 1656
refl 1600
law 1658
subst 1657 1245 1275 1428 1659
subst 1603 1650 1604 1655 1660
subst 1603 1604 1599 1649 1661
subst 1602 1600 1599 1662 1659
+ 1597 13
+ 113 1227
+ 5 17
+ 1665 1666
= 1667 1
+ 1 1275
+ 98 1669
+ 5 1277
+ 113 1671
= 1672 1
+ 98 1275
+ 1 1674
+ 113 1277
+ 5 1676
= 1677 8
+ 113 25
+ 17 114
= 1679 1680
spec 760 5 761
spec 1681 395 1682
refl 1675
law 1684
subst 1678 1674 1598 1683 1685
+ 113 8
+ 5 114
= 1687 1688
spec 760 1 761
spec 1689 1275 1690
subst 1673 1675 1599 1686 1691
+ 395 13
+ 98 1693
+ 1227 1666
+ 113 1695
= 1696 114
= 1695 1
+ 1 1245
+ 5 1247
= 1700 8
refl 1699
law 1702
subst 1701 1245 1275 1428 1703
spec 1626 5 1633
subst 1698 1699 1669 1704 1705
refl 1694
law 1707
subst 1697 1693 1669 1706 1708
+ 1665 1
+ 113 1424
= 1710 1711
+ 1245 1
= 1713 757
all 1714
spec 23 98 229
spec 1715 395 1716
spec 1712 13 1717
subst 1668 1694 1670 1709 1718
subst 1668 1670 1599 1692 1719
+ 1597 8
+ 1665 18
= 1722 1710
refl 1721
law 1724
subst 1723 8 13 1043 1725
+ 1 18
= 1592 1727
refl 1589
law 1729
subst 1728 1577 1597 1620 1730
subst 1596 1721 1664 1726 1731
subst 1596 1664 1599 1720 1732
subst 1596 1599 1600 1663 1733
subst 1595 99 17 1264 1734
subst 1593 1245 113 1254 1735
mp 1590 1591 1736
intro 1737
mp 1588 229 1738
intro 1739
gen 1740
mp 102 229 1741
intro 1742
dne 1743
mp 1582 229 1744
intro 1745
gen 1746
mp 117 229 1747
intro 1748
dne 1749
intro 1750
intro 1751
gen 1752
gen 1753
gen 1754
gen 1755
mp 131 1576 1756
intro 1757
= 114 17
imp 1759 80
all 1760
imp 1761 80
= 1687 17
spec 554 8 229
+ 395 18
= 1765 1
= 1765 13
= 1 113
+ 395 17
= 1 1769
refl 744
law 1771
subst 1770 744 98 229 1772
refl 98
law 1774
subst 1768 98 744 1773 1775
+ 1 1278
+ 744 1
+ 1769 5
= 1 1779
= 1779 1
+ 1278 1
+ 17 395
+ 1783 5
= 1784 1
+ 5 747
spec 32 113 1609
+ 17 1245
= 1788 25
+ 1 395
= 552 1790
spec 15 113 229
spec 1791 1 1792
refl 1688
law 1794
subst 1789 114 747 1793 1795
+ 1783 1
+ 17 552
= 1797 1798
spec 1644 113 1645
spec 1799 1 1800
subst 1785 1688 1786 1796 1801
subst 1785 1786 1777 1787 1802
= 1779 13
spec 1791 5 1792
refl 1778
law 1806
subst 1804 744 1278 1805 1807
subst 1781 1782 1777 1803 1808
subst 1780 1778 1777 1809 1807
+ 113 13
+ 395 1666
= 1812 1
+ 5 1769
= 1814 8
refl 1656
law 1816
subst 1815 744 1278 1805 1817
all 1626
spec 34 113 229
spec 1819 1 1820
spec 759 5 1821
subst 1813 1656 1777 1818 1822
= 1765 552
refl 1687
law 1825
subst 1824 8 13 1043 1826
subst 1766 1811 1777 1823 1827
subst 1766 1777 1778 1810 1828
subst 1767 744 98 1776 1829
subst 1766 99 17 1264 1830
mp 1763 1764 1831
intro 1832
mp 556 229 1833
intro 1834
gen 1835
mp 102 229 1836
intro 1837
dne 1838
mp 1762 229 1839
intro 1840
gen 1841
mp 102 229 1842
intro 1843
dne 1844
intro 1845
intro 1846
gen 1847
gen 1848
gen 1849
mp 112 1758 1850
intro 1851
= 775 1
spec 92 0 229
= 855 1
subst 1855 5 1 229 1030
mp 1853 1854 1856
intro 1857
intro 1858
gen 1859
gen 1860
mp 97 1852 1861
intro 1862
spec 86 1 229
spec 3 1 229
mp 3 1864 1865
intro 1866
gen 1867
mp 89 1863 1868
intro 1869
= 773 1
spec 81 0 229
mp 1871 1872 779
intro 1873
gen 1874
mp 84 1870 1875
intro 1876
+ 98 17
* 1878 5
= 1879 1
* 1 18
* 5 1878
= 1882 1
+ 1384 61
+ 1234 1284
= 1885 1
+ 67 61
+ 134 1284
+ 134 1
= 1888 1889
spec 63 1 229
spec 62 5 1891
refl 1887
law 1893
subst 1890 61 56 1892 1894
+ 1 1284
= 1885 1896
spec 62 17 1891
refl 1884
law 1899
subst 1897 1384 67 1898 1900
subst 1886 1887 74 1895 1901
* 5 99
+ 1234 56
= 1903 1904
spec 71 1 229
spec 70 17 1906
spec 1905 5 1907
subst 1883 1884 74 1902 1908
* 1878 1
* 1 1878
= 1910 1911
spec 63 18 229
spec 1912 1 1913
subst 1880 1881 74 1909 1914
gen 1915
gen 1916
gen 1917
mp 78 1877 1918
intro 1919
* 17 1010
* 17 162
+ 66 1922
= 1921 1923
imp 69 1924
all 1925
* 5 773
* 5 0
+ 56 1928
= 1927 1929
ind 69
* 17 775
= 1932 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 1936 1937
* 17 0
= 1 1939
mul0 5
law 1941
refl 1928
law 1943
subst 1940 1928 0 1942 1944
refl 1935
law 1946
subst 1938 0 1928 1945 1947
= 1 1936
add0 56
law 1950
subst 1949 1935 56 1951 1947
subst 1934 1935 1929 1948 1952
= 1932 67
refl 1927
law 1955
subst 1954 773 1 779 1956
subst 1933 56 1929 1953 1957
mp 1930 1931 1958
* 98 1024
= 1960 1
* 17 9
s 18
* 98 1963
= 1964 1
+ 65 17
* 98 18
+ 1967 98
= 1968 1
+ 68 17
* 98 17
+ 1971 134
+ 1972 98
= 1973 1
+ 67 17
+ 66 1975
+ 134 98
+ 1971 1977
+ 1971 1
= 1978 1979
* 98 6
= 1 1981
mulS 17 1
law 1983
refl 1922
law 1985
subst 1982 1922 1975 1984 1986
refl 1976
law 1988
subst 1980 1975 1922 1987 1989
+ 1972 1
+ 1971 1889
= 1991 1992
* 113 98
+ 1994 5
+ 1995 1
+ 1994 8
= 1996 1997
all 1998
spec 23 66 229
spec 1999 67 2000
spec 1993 17 2001
subst 1974 1976 1923 1990 2002
= 1968 733
refl 1966
law 2005
subst 2004 65 68 229 2006
subst 1969 1970 1923 2003 2007
mulS 17 8
law 2009
subst 1965 1966 1923 2008 2010
= 1960 1392
addS 5 1
law 2013
refl 1921
law 2015
subst 2012 1010 9 2014 2016
subst 1961 1962 1923 2011 2017
intro 2018
gen 2019
mp 1926 1959 2020
gen 2021
gen 2022
mp 72 1920 2023
intro 2024
* 5 162
* 162 5
= 2026 2027
imp 62 2028
all 2029
* 1 0
= 2031 48
ind 62
= 1928 1
* 0 5
= 1 2035
spec 49 1 229
refl 48
law 2038
subst 2036 48 0 2037 2039
mul0 1
law 2041
subst 2034 0 48 2040 2042
mp 2032 2033 2043
* 17 6
= 2045 1
+ 56 5
+ 66 17
= 2048 1
+ 61 5
* 6 17
= 1 2051
spec 59 1 229
spec 58 5 2053
refl 2027
law 2055
subst 2052 2027 2050 2054 2056
= 2048 42
refl 2047
law 2059
subst 2058 56 61 229 2060
subst 2049 2050 2027 2057 2061
mulS 5 1
law 2063
subst 2046 2047 2027 2062 2064
intro 2065
gen 2066
mp 2030 2044 2067
gen 2068
mp 64 2025 2069
intro 2070
* 6 162
+ 2026 162
= 2072 2073
imp 58 2074
all 2075
* 162 0
+ 2031 0
= 2077 2078
ind 58
* 6 0
= 2081 1
= 0 1
+ 1928 0
= 1 2084
add0 2031
law 2086
refl 2078
law 2088
subst 2085 2078 2031 2087 2089
= 1 1928
refl 2031
law 2092
subst 2091 2031 0 2042 2093
subst 2083 2031 2078 2090 2094
mul0 162
law 2096
subst 2082 0 2078 2095 2097
mp 2079 2080 2098
* 145 6
= 2100 1
+ 55 6
* 145 5
+ 2103 145
= 2104 1
+ 57 6
+ 66 5
+ 2107 145
= 2108 1
+ 57 5
s 2110
+ 2107 17
s 2112
= 2113 1
+ 2047 1
s 2115
+ 2048 5
s 2117
= 2118 1
+ 2047 162
+ 2048 6
= 2121 1012
= 1 2045
refl 2026
law 2124
subst 2123 2026 2047 2064 2125
refl 2120
law 2127
subst 2122 2047 2026 2126 2128
= 1 2121
addS 2047 1
law 2131
subst 2130 2120 2116 2132 2128
subst 2119 2120 2073 2129 2133
= 2113 162
+ 2107 1
+ 1937 5
= 2136 2137
+ 1971 5
+ 2139 1
+ 1979 5
= 2140 2141
all 2142
spec 29 56 229
spec 2143 1 2144
spec 2138 5 2145
refl 2111
law 2147
subst 2135 2110 2115 2146 2148
subst 2114 2116 2073 2134 2149
addS 57 5
law 2151
subst 2109 2111 2073 2150 2152
= 2104 1016
refl 2102
law 2155
subst 2154 55 57 229 2156
subst 2105 2106 2073 2153 2157
mulS 6 1
law 2159
subst 2101 2102 2073 2158 2160
intro 2161
gen 2162
mp 2076 2099 2163
gen 2164
mp 60 2071 2165
intro 2166
* 51 162
= 2168 162
imp 53 2169
all 2170
* 51 0
= 2172 0
ind 53
mul0 51
law 2175
mp 2173 2174 2176
* 51 6
= 2178 1
+ 52 51
+ 534 51
= 2181 1
+ 52 0
s 2183
+ 534 0
s 2185
= 2186 1
s 52
s 534
= 2189 162
refl 2188
law 2191
subst 2190 52 1 229 2192
= 2186 162
add0 52
law 2195
refl 2184
law 2197
subst 2194 2183 52 2196 2198
subst 2187 2188 162 2193 2199
addS 52 0
law 2201
subst 2182 2184 162 2200 2202
mulS 51 1
law 2204
subst 2179 2180 162 2203 2205
intro 2206
gen 2207
mp 2171 2177 2208
mp 54 2167 2209
intro 2210
* 0 162
= 2212 0
imp 49 2213
all 2214
* 0 0
= 2216 0
ind 49
mul0 0
law 2219
mp 2217 2218 2220
* 0 6
= 2222 1
+ 48 0
+ 2035 0
= 2225 1
add0 48
law 2227
subst 2226 48 0 229 2228
mulS 0 1
law 2230
subst 2223 2224 0 2229 2231
intro 2232
gen 2233
mp 2215 2221 2234
mp 50 2211 2235
intro 2236
= 99 25
= 98 17
imp 2238 2239
= 114 8
= 113 5
imp 2241 2242
all 2243
spec 40 17 229
spec 2244 5 2245
spec 2240 1 2246
= 121 1
= 1126 1
spec 14 5 768
subst 2249 13 8 2250 229
subst 2248 42 8 2251 1169
mp 36 2247 2252
intro 2253
gen 2254
gen 2255
gen 2256
mp 47 2237 2257
intro 2258
+ 17 162
= 2260 1010
imp 2261 37
imp 38 2262
all 2263
= 775 773
imp 2265 90
ind 38
subst 1855 773 1 779 229
subst 687 775 1 2268 1033
intro 2269
mp 2266 2267 2270
= 1121 9
inj 25 8
law 2273
+ 98 6
= 2275 1
subst 2276 1010 9 2014 229
= 1 2275
addS 17 1
law 2279
refl 2260
law 2281
subst 2278 2260 1121 2280 2282
subst 1124 2260 9 2277 2283
mp 2272 2274 2284
mp 36 229 2285
intro 2286
intro 2287
gen 2288
mp 2264 2271 2289
gen 2290
gen 2291
mp 41 2259 2292
intro 2293
+ 98 18
= 2295 1
+ 1878 5
= 2297 1
+ 1666 1
+ 17 98
+ 2300 1
+ 17 99
= 2301 2302
spec 1644 17 1645
spec 2303 1 2304
= 2297 13
spec 1137 5 1138
refl 19
law 2308
subst 2306 18 1666 2307 2309
subst 2298 2299 31 2305 2310
= 1 2297
+ 1878 1
+ 98 25
= 2313 2314
= 1778 1687
all 2316
spec 23 17 229
spec 2317 5 2318
spec 2315 1 2319
subst 2312 19 20 2320 2309
subst 2296 19 31 2311 2321
gen 2322
gen 2323
gen 2324
mp 35 2294 2325
intro 2326
+ 17 13
+ 121 17
= 1 2329
spec 2317 1 2318
spec 1643 5 2331
refl 26
law 2333
subst 2330 26 2328 2332 2334
= 2295 99
refl 20
law 2337
subst 2336 8 13 1043 2338
subst 2296 2328 26 2335 2339
subst 2298 20 26 2340 2320
gen 2341
gen 2342
gen 2343
mp 30 2327 2344
intro 2345
+ 18 162
+ 17 1010
= 2347 2348
imp 21 2349
all 2350
+ 8 0
+ 5 773
= 2352 2353
ind 21
+ 18 0
= 2356 1
= 18 25
= 1 775
refl 773
law 2360
subst 2359 773 1 779 2361
refl 8
law 2363
subst 2358 1 773 2362 2364
add0 8
law 2366
subst 2357 8 2353 2365 2367
mp 2354 2355 2368
+ 1878 6
= 2370 1
s 19
s 2297
= 2373 1
s 20
s 2295
= 2376 1
+ 17 9
+ 98 1963
= 2379 99
= 1 1024
subst 2381 1010 9 2014 1090
refl 2378
law 2383
subst 2380 9 1010 2382 2384
= 1 2379
addS 17 8
law 2387
subst 2386 2378 2375 2388 2384
subst 2377 2378 2348 2385 2389
= 2373 162
refl 2372
law 2392
subst 2391 19 20 229 2393
subst 2374 2375 2348 2390 2394
addS 18 1
law 2396
subst 2371 2372 2348 2395 2397
intro 2398
gen 2399
mp 2351 2369 2400
gen 2401
gen 2402
mp 24 2346 2403
intro 2404
+ 162 5
= 1010 2406
imp 14 2407
all 2408
= 773 2
ind 14
+ 0 5
= 1 2412
refl 2
law 2414
subst 2413 2 1 1865 2415
subst 1853 1 2 2416 779
mp 2410 2411 2417
= 1963 1
s 13
+ 6 17
= 1 2421
spec 11 1 229
spec 10 5 2423
refl 2406
law 2425
subst 2422 2406 2420 2424 2426
= 1963 162
refl 9
law 2429
subst 2428 8 13 229 2430
subst 2419 2420 2406 2427 2431
subst 1025 9 2406 2432 2014
intro 2433
gen 2434
mp 2409 2418 2435
gen 2436
mp 16 2405 2437
intro 2438
+ 6 162
s 1010
= 2440 2441
imp 10 2442
all 2443
+ 162 0
= 2445 774
ind 10
+ 6 0
= 2448 1
subst 974 1 773 2362 999
add0 162
law 2451
subst 2449 162 774 2450 2452
mp 2446 2447 2453
+ 145 6
= 2455 1
s 7
s 1026
= 2458 1
s 9
s 1963
= 2461 162
refl 2460
law 2463
subst 2462 9 1010 2382 2464
= 2458 162
refl 2457
law 2467
subst 2466 7 9 229 2468
subst 2459 2460 2441 2465 2469
addS 6 1
law 2471
subst 2456 2457 2441 2470 2472
intro 2473
gen 2474
mp 2444 2454 2475
gen 2476
mp 12 2439 2477
intro 2478
+ 0 162
= 2480 162
imp 3 2481
all 2482
+ 0 0
= 2484 0
ind 3
add0 0
law 2487
mp 2485 2486 2488
+ 0 6
= 2490 1
s 2
s 2412
= 2493 162
refl 2492
law 2495
subst 2494 2 1 229 2496
addS 0 1
law 2498
subst 2491 2492 162 2497 2499
intro 2500
gen 2501
mp 2483 2489 2502
mp 4 2479 2503"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((n1 * n1) = ((n0 * (n2 * n2)) + (Nat.succ 0))) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ ((n1 * n1) = ((n0 * (n2 * n2)) + (Nat.succ 0)))) → (∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1))))))) :=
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
