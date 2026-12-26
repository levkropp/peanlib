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
  peanis_table% "v n7
* 0 0
v n6
* 2 2
+ 1 3
v n8
v n5
* 6 6
v n4
* 8 8
+ 7 9
* 5 10
v n9
* 8 6
* 6 8
+ 13 14
* 12 15
+ 11 16
+ 4 17
z
+ 18 19
* 2 0
* 0 2
+ 21 22
* 12 10
* 5 15
+ 24 25
+ 23 26
s 19
+ 27 28
= 20 29
v n3
* 31 0
v n2
* 33 2
+ 32 34
v n1
* 36 8
v n0
* 38 6
+ 37 39
* 12 40
* 38 8
* 36 6
+ 42 43
* 5 44
+ 41 45
+ 35 46
* 47 0
* 33 0
* 31 2
+ 49 50
* 5 40
* 12 44
+ 52 53
+ 51 54
* 55 2
+ 48 56
* 31 8
* 33 6
+ 58 59
* 36 0
* 38 2
+ 61 62
+ 60 63
* 64 6
* 33 8
* 31 6
+ 66 67
* 38 0
* 36 2
+ 69 70
+ 68 71
* 72 8
+ 65 73
* 12 74
* 72 6
* 64 8
+ 76 77
* 5 78
+ 75 79
+ 57 80
+ 81 33
* 55 0
* 47 2
+ 83 84
* 5 74
* 12 78
+ 86 87
+ 85 88
+ 89 31
= 82 90
* 47 6
* 55 8
+ 92 93
* 64 0
* 72 2
+ 95 96
+ 94 97
+ 98 38
* 55 6
* 47 8
+ 100 101
* 72 0
* 64 2
+ 103 104
+ 102 105
+ 106 36
= 99 107
bot
imp 108 109
imp 91 110
imp 111 109
imp 30 112
all 113
all 114
all 115
all 116
all 117
all 118
all 119
all 120
all 121
all 122"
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
s 0
* 1 45
= 46 1
all 47
* 6 1
* 5 1
+ 50 1
= 49 51
all 52
all 53
* 1 5
= 50 55
all 56
all 57
* 17 8
* 17 5
* 17 1
+ 60 61
= 59 62
all 63
all 64
all 65
* 18 1
+ 61 50
= 67 68
all 69
all 70
all 71
* 60 1
* 17 50
= 73 74
all 75
all 76
all 77
v n5
+ 79 17
v n4
v n3
+ 81 82
= 80 83
+ 82 1
= 85 18
+ 79 1
+ 81 5
= 87 88
imp 86 89
imp 84 90
all 91
all 92
all 93
all 94
all 95
all 96
* 79 5
* 81 1
+ 98 99
* 82 1
+ 60 101
+ 100 102
* 81 5
* 79 1
+ 104 105
* 82 5
+ 107 61
+ 106 108
= 103 109
imp 84 110
all 111
all 112
all 113
all 114
all 115
all 116
v n7
+ 118 81
v n6
+ 120 79
= 119 121
* 118 82
* 120 17
+ 123 124
+ 125 106
* 120 82
* 118 17
+ 127 128
+ 129 100
= 126 130
imp 86 131
imp 122 132
all 133
all 134
all 135
all 136
all 137
all 138
all 139
all 140
* 82 118
* 17 120
+ 142 143
v n9
* 5 81
* 1 79
+ 146 147
* 145 148
v n8
* 1 81
* 5 79
+ 151 152
* 150 153
+ 149 154
+ 144 155
* 156 79
* 17 118
* 82 120
+ 158 159
* 150 148
* 145 153
+ 161 162
+ 160 163
* 164 81
+ 157 165
* 82 81
* 17 79
+ 167 168
* 5 118
* 1 120
+ 170 171
+ 169 172
* 173 118
* 17 81
* 82 79
+ 175 176
* 1 118
* 5 120
+ 178 179
+ 177 180
* 181 120
+ 174 182
+ 166 183
+ 184 1
* 164 79
* 156 81
+ 186 187
* 181 118
* 173 120
+ 189 190
+ 188 191
+ 192 5
= 185 193
* 156 118
* 164 120
+ 195 196
* 173 79
* 181 81
+ 198 199
* 145 200
* 181 79
* 173 81
+ 202 203
* 150 204
+ 201 205
+ 197 206
+ 207 17
* 164 118
* 156 120
+ 209 210
* 150 200
* 145 204
+ 212 213
+ 211 214
+ 215 82
= 208 216
hyp
* 118 118
* 120 120
+ 219 220
* 79 79
* 81 81
+ 222 223
* 150 224
* 81 79
* 79 81
+ 226 227
* 145 228
+ 225 229
+ 221 230
* 82 231
* 120 118
* 118 120
+ 233 234
* 145 224
* 150 228
+ 236 237
+ 235 238
* 17 239
+ 232 240
+ 241 17
* 17 231
* 82 239
+ 243 244
+ 245 82
= 242 246
+ 207 245
+ 215 241
= 248 249
* 81 150
+ 251 142
v n10
+ 168 179
* 253 254
+ 152 143
* 145 256
+ 255 257
+ 252 258
* 259 150
* 82 150
* 81 118
+ 261 262
* 145 254
* 253 256
+ 264 265
+ 263 266
* 267 118
+ 260 268
+ 226 159
* 17 150
+ 271 170
+ 270 272
* 273 120
* 81 120
+ 176 275
* 5 150
+ 277 158
+ 276 278
* 279 79
+ 274 280
* 253 281
* 279 120
* 273 79
+ 283 284
* 145 285
+ 282 286
+ 269 287
* 150 150
+ 289 219
+ 220 222
* 145 291
* 79 120
* 120 79
+ 293 294
* 253 295
+ 292 296
+ 290 297
* 82 298
* 118 150
* 150 118
+ 300 301
* 253 291
* 145 295
+ 303 304
+ 302 305
* 81 306
+ 299 307
+ 288 308
* 267 150
* 259 118
+ 310 311
* 145 281
* 253 285
+ 313 314
+ 312 315
* 81 298
* 82 306
+ 317 318
+ 316 319
= 309 320
+ 319 1
+ 308 81
= 322 323
+ 288 1
+ 316 81
= 325 326
imp 324 327
imp 321 328
* 79 145
+ 330 251
v n11
+ 159 158
* 332 333
+ 143 142
* 253 335
+ 334 336
+ 331 337
* 338 145
* 81 145
* 79 150
+ 340 341
* 253 333
* 332 335
+ 343 344
+ 342 345
* 346 150
+ 339 347
+ 293 262
* 82 145
+ 350 271
+ 349 351
* 352 118
* 79 118
+ 275 354
* 17 145
+ 356 261
+ 355 357
* 358 120
+ 353 359
* 332 360
* 358 118
* 352 120
+ 362 363
* 253 364
+ 361 365
+ 348 366
* 145 145
+ 368 289
* 253 221
* 332 235
+ 370 371
+ 369 372
* 81 373
* 150 145
* 145 150
+ 375 376
* 332 221
* 253 235
+ 378 379
+ 377 380
* 79 381
+ 374 382
+ 367 383
* 346 145
* 338 150
+ 385 386
* 253 360
* 332 364
+ 388 389
+ 387 390
* 79 373
* 81 381
+ 392 393
+ 391 394
= 384 395
+ 394 1
+ 383 5
= 397 398
+ 367 1
+ 391 5
= 400 401
imp 399 402
imp 396 403
all 404
* 120 253
+ 406 330
v n12
+ 262 261
* 408 409
+ 142 251
* 332 411
+ 410 412
+ 407 413
* 414 253
* 79 253
* 120 145
+ 416 417
* 332 409
* 408 411
+ 419 420
+ 418 421
* 422 145
+ 415 423
+ 233 341
* 81 253
+ 426 350
+ 425 427
* 428 150
* 120 150
+ 354 430
* 82 253
+ 432 340
+ 431 433
* 434 118
+ 429 435
* 408 436
* 434 150
* 428 118
+ 438 439
* 332 440
+ 437 441
+ 424 442
+ 443 17
* 422 253
* 414 145
+ 445 446
* 332 436
* 408 440
+ 448 449
+ 447 450
* 253 253
+ 452 368
* 332 290
* 408 302
+ 454 455
+ 453 456
* 120 457
* 145 253
* 253 145
+ 459 460
* 408 290
* 332 302
+ 462 463
+ 461 464
* 79 465
+ 458 466
+ 451 467
= 444 468
+ 467 1
= 470 18
+ 443 1
+ 451 5
= 472 473
imp 471 474
imp 469 475
all 476
all 477
* 118 332
+ 479 406
v n13
+ 341 340
* 481 482
+ 251 330
* 408 484
+ 483 485
+ 480 486
* 487 332
* 120 332
* 118 253
+ 489 490
* 408 482
* 481 484
+ 492 493
+ 491 494
* 495 253
+ 488 496
+ 300 417
* 79 332
+ 499 426
+ 498 500
* 501 145
* 118 145
+ 430 503
* 81 332
+ 505 416
+ 504 506
* 507 150
+ 502 508
* 481 509
* 507 145
* 501 150
+ 511 512
* 408 513
+ 510 514
+ 497 515
+ 516 17
* 495 332
* 487 253
+ 518 519
* 408 509
* 481 513
+ 521 522
+ 520 523
+ 524 82
= 517 525
+ 516 1
+ 524 5
= 527 528
imp 86 529
imp 526 530
all 531
all 532
all 533
* 150 408
+ 535 479
v n14
+ 417 416
* 537 538
+ 330 406
* 481 540
+ 539 541
+ 536 542
* 543 408
* 118 408
* 150 332
+ 545 546
* 481 538
* 537 540
+ 548 549
+ 547 550
* 551 332
+ 544 552
+ 375 490
* 120 408
+ 555 499
+ 554 556
* 557 253
* 150 253
+ 503 559
* 79 408
+ 561 489
+ 560 562
* 563 145
+ 558 564
* 537 565
* 563 253
* 557 145
+ 567 568
* 481 569
+ 566 570
+ 553 571
+ 572 17
= 573 83
+ 572 1
= 575 88
imp 86 576
imp 574 577
all 578
all 579
all 580
all 581
spec 96 207 218
spec 582 215 583
spec 534 241 584
spec 478 245 585
spec 405 82 586
spec 329 17 587
= 309 1
* 81 430
* 1 590
* 81 417
* 1 592
* 81 300
* 1 594
* 81 503
* 1 596
* 79 430
* 1 598
* 79 417
* 1 600
* 79 300
* 1 602
* 79 503
* 1 604
* 5 590
* 5 592
* 5 594
* 5 596
* 5 598
* 5 600
* 5 602
* 5 604
* 81 251
* 17 614
* 81 340
* 17 616
* 81 341
* 17 618
* 81 330
* 17 620
* 79 341
* 17 622
* 79 330
* 17 624
* 17 220
* 17 233
* 17 219
* 82 614
* 82 616
* 82 618
* 82 620
* 82 622
* 82 624
* 82 220
* 82 233
* 82 219
+ 636 637
+ 636 638
+ 635 639
+ 634 640
+ 633 641
+ 632 642
+ 632 643
+ 631 644
+ 631 645
+ 630 646
+ 629 647
+ 628 648
+ 627 649
+ 627 650
+ 626 651
+ 625 652
+ 623 653
+ 621 654
+ 621 655
+ 619 656
+ 619 657
+ 617 658
+ 615 659
+ 613 660
+ 612 661
+ 611 662
+ 610 663
+ 609 664
+ 608 665
+ 607 666
+ 606 667
+ 605 668
+ 603 669
+ 601 670
+ 599 671
+ 597 672
+ 595 673
+ 593 674
+ 591 675
= 1 320
= 320 1
+ 636 636
+ 634 679
+ 631 680
+ 631 681
+ 630 682
+ 628 683
+ 626 684
+ 623 685
+ 621 686
+ 621 687
+ 615 688
+ 613 689
+ 612 690
+ 611 691
+ 610 692
+ 609 693
+ 608 694
+ 607 695
+ 606 696
+ 605 697
+ 603 698
+ 601 699
+ 599 700
+ 597 701
+ 595 702
+ 593 703
+ 591 704
+ 635 637
+ 633 706
+ 632 707
+ 632 708
+ 629 709
+ 627 710
+ 627 711
+ 625 712
+ 619 713
+ 619 714
+ 617 715
+ 705 716
* 79 490
* 5 718
* 79 375
* 5 720
* 79 559
* 5 722
* 120 503
* 5 724
* 120 490
* 5 726
* 120 375
* 5 728
* 120 559
* 5 730
* 17 604
* 17 718
* 17 720
* 17 722
* 17 724
* 17 726
* 17 728
* 17 730
* 79 406
* 82 740
* 120 417
* 82 742
* 82 289
* 79 416
* 81 745
* 81 600
* 120 406
* 81 748
+ 594 594
+ 749 750
+ 747 751
+ 747 752
+ 746 753
+ 744 754
+ 637 755
+ 743 756
+ 741 757
+ 741 758
+ 634 759
+ 739 760
+ 738 761
+ 737 762
+ 736 763
+ 735 764
+ 734 765
+ 733 766
+ 732 767
+ 731 768
+ 729 769
+ 727 770
+ 725 771
+ 723 772
+ 721 773
+ 719 774
+ 613 775
* 82 745
* 82 600
* 82 748
* 82 300
* 81 624
* 81 740
* 81 742
* 81 219
* 81 289
+ 784 785
+ 783 786
+ 782 787
+ 782 788
+ 781 789
+ 780 790
+ 780 791
+ 779 792
+ 778 793
+ 778 794
+ 777 795
+ 776 796
= 797 1
+ 704 716
+ 591 799
+ 775 796
+ 613 801
+ 613 1
= 802 803
= 801 1
+ 703 716
+ 593 806
+ 774 796
+ 719 808
+ 719 1
= 809 810
= 808 1
+ 702 716
+ 595 813
+ 773 796
+ 721 815
+ 721 1
= 816 817
= 815 1
+ 701 716
+ 597 820
+ 772 796
+ 723 822
+ 723 1
= 823 824
= 822 1
+ 700 716
+ 599 827
+ 771 796
+ 725 829
+ 725 1
= 830 831
= 829 1
+ 699 716
+ 601 834
+ 770 796
+ 727 836
+ 727 1
= 837 838
= 836 1
+ 698 716
+ 603 841
+ 769 796
+ 729 843
+ 729 1
= 844 845
= 843 1
+ 697 716
+ 605 848
+ 768 796
+ 731 850
+ 731 1
= 851 852
= 850 1
+ 696 716
+ 606 855
+ 767 796
+ 732 857
+ 732 1
= 858 859
= 857 1
+ 695 716
+ 607 862
+ 766 796
+ 733 864
+ 733 1
= 865 866
= 864 1
+ 694 716
+ 608 869
+ 765 796
+ 734 871
+ 734 1
= 872 873
= 871 1
+ 693 716
+ 609 876
+ 764 796
+ 735 878
+ 735 1
= 879 880
= 878 1
+ 692 716
+ 610 883
+ 763 796
+ 736 885
+ 736 1
= 886 887
= 885 1
+ 691 716
+ 611 890
+ 762 796
+ 737 892
+ 737 1
= 893 894
= 892 1
+ 690 716
+ 612 897
+ 761 796
+ 738 899
+ 738 1
= 900 901
= 899 1
+ 689 716
+ 613 904
+ 760 796
+ 739 906
+ 739 1
= 907 908
= 906 1
+ 688 716
+ 615 911
+ 759 796
+ 634 913
+ 634 1
= 914 915
= 913 1
+ 619 655
+ 619 918
+ 617 919
+ 621 920
+ 594 785
+ 594 922
+ 784 923
+ 749 924
+ 783 925
+ 782 926
+ 782 927
+ 747 928
+ 747 929
+ 746 930
+ 781 931
+ 744 932
+ 780 933
+ 780 934
+ 637 935
+ 779 936
+ 743 937
+ 741 938
+ 778 939
+ 778 940
+ 777 941
+ 741 942
= 943 1
+ 621 919
+ 617 945
+ 741 941
+ 777 947
+ 777 1
= 948 949
= 947 1
+ 621 918
+ 619 952
+ 741 940
+ 778 954
+ 778 1
= 955 956
+ 741 956
+ 741 1
+ 778 959
= 958 960
* 120 479
* 81 962
+ 963 8
+ 963 1
+ 5 965
= 964 966
all 967
spec 34 621 218
spec 968 619 969
spec 961 655 970
refl 953
law 972
subst 957 952 657 971 973
spec 961 918 970
subst 951 953 658 974 975
refl 946
law 977
subst 950 945 658 976 978
+ 741 949
+ 777 959
= 980 981
spec 968 617 969
spec 982 919 983
subst 944 946 659 979 984
+ 687 716
+ 621 986
+ 758 796
+ 741 988
= 989 959
= 988 1
+ 619 654
+ 619 992
+ 617 993
+ 621 994
+ 778 938
+ 778 996
+ 777 997
+ 741 998
= 999 1
+ 621 993
+ 617 1001
+ 741 997
+ 777 1003
= 1004 949
= 1003 1
+ 621 992
+ 619 1007
+ 741 996
+ 778 1009
= 1010 956
spec 961 654 970
refl 1008
law 1013
subst 1011 1007 918 1012 1014
spec 961 992 970
subst 1006 1008 919 1015 1016
refl 1002
law 1018
subst 1005 1001 919 1017 1019
spec 982 993 983
subst 1000 1002 920 1020 1021
+ 686 716
+ 621 1023
+ 757 796
+ 741 1025
= 1026 959
= 1025 1
+ 619 653
+ 619 1029
+ 617 1030
+ 623 1031
+ 778 937
+ 778 1033
+ 777 1034
+ 743 1035
= 1036 1
+ 623 1030
+ 617 1038
+ 743 1034
+ 777 1040
= 1041 949
= 1040 1
+ 623 1029
+ 619 1044
+ 743 1033
+ 778 1046
= 1047 956
+ 743 956
+ 743 1
+ 778 1050
= 1049 1051
* 118 490
* 81 1053
+ 1054 8
+ 1054 1
+ 5 1056
= 1055 1057
all 1058
spec 34 623 218
spec 1059 619 1060
spec 1052 653 1061
refl 1045
law 1063
subst 1048 1044 992 1062 1064
spec 1052 1029 1061
subst 1043 1045 993 1065 1066
refl 1039
law 1068
subst 1042 1038 993 1067 1069
+ 743 949
+ 777 1050
= 1071 1072
spec 1059 617 1060
spec 1073 1030 1074
subst 1037 1039 994 1070 1075
+ 685 716
+ 623 1077
+ 756 796
+ 743 1079
= 1080 1050
= 1079 1
+ 625 651
+ 619 1083
+ 619 1084
+ 617 1085
+ 626 1086
+ 779 935
+ 778 1088
+ 778 1089
+ 777 1090
+ 637 1091
= 1092 1
+ 626 1085
+ 617 1094
+ 637 1090
+ 777 1096
= 1097 949
= 1096 1
+ 626 1084
+ 619 1100
+ 637 1089
+ 778 1102
= 1103 956
= 1102 1
+ 626 1083
+ 619 1106
+ 637 1088
+ 778 1108
= 1109 956
+ 779 1
+ 637 1111
+ 637 1
+ 779 1113
= 1112 1114
+ 785 8
+ 785 1
+ 5 1117
= 1116 1118
all 1119
spec 34 626 218
spec 1120 625 1121
spec 1115 651 1122
refl 1107
law 1124
subst 1110 1106 653 1123 1125
+ 637 956
+ 778 1113
= 1127 1128
spec 1120 619 1121
spec 1129 1083 1130
subst 1105 1107 1029 1126 1131
refl 1101
law 1133
subst 1104 1100 1029 1132 1134
spec 1129 1084 1130
subst 1099 1101 1030 1135 1136
refl 1095
law 1138
subst 1098 1094 1030 1137 1139
+ 637 949
+ 777 1113
= 1141 1142
spec 1120 617 1121
spec 1143 1085 1144
subst 1093 1095 1031 1140 1145
+ 684 716
+ 626 1147
+ 755 796
+ 637 1149
= 1150 1113
= 1149 1
+ 627 648
+ 627 1153
+ 625 1154
+ 619 1155
+ 619 1156
+ 617 1157
+ 628 1158
+ 780 932
+ 780 1160
+ 779 1161
+ 778 1162
+ 778 1163
+ 777 1164
+ 744 1165
= 1166 1
+ 628 1157
+ 617 1168
+ 744 1164
+ 777 1170
= 1171 949
= 1170 1
+ 628 1156
+ 619 1174
+ 744 1163
+ 778 1176
= 1177 956
= 1176 1
+ 628 1155
+ 619 1180
+ 744 1162
+ 778 1182
= 1183 956
= 1182 1
+ 628 1154
+ 625 1186
+ 744 1161
+ 779 1188
= 1189 1111
= 1188 1
+ 628 1153
+ 627 1192
+ 744 1160
+ 780 1194
+ 780 1
= 1195 1196
+ 744 1196
+ 744 1
+ 780 1199
= 1198 1200
* 81 368
+ 1202 8
+ 1202 1
+ 5 1204
= 1203 1205
all 1206
spec 34 628 218
spec 1207 627 1208
spec 1201 648 1209
refl 1193
law 1211
subst 1197 1192 650 1210 1212
spec 1201 1153 1209
subst 1191 1193 651 1213 1214
refl 1187
law 1216
subst 1190 1186 651 1215 1217
+ 744 1111
+ 779 1199
= 1219 1220
spec 1207 625 1208
spec 1221 1154 1222
subst 1185 1187 1083 1218 1223
refl 1181
law 1225
subst 1184 1180 1083 1224 1226
+ 744 956
+ 778 1199
= 1228 1229
spec 1207 619 1208
spec 1230 1155 1231
subst 1179 1181 1084 1227 1232
refl 1175
law 1234
subst 1178 1174 1084 1233 1235
spec 1230 1156 1231
subst 1173 1175 1085 1236 1237
refl 1169
law 1239
subst 1172 1168 1085 1238 1240
+ 744 949
+ 777 1199
= 1242 1243
spec 1207 617 1208
spec 1244 1157 1245
subst 1167 1169 1086 1241 1246
+ 683 716
+ 628 1248
+ 754 796
+ 744 1250
= 1251 1199
= 1250 1
+ 629 646
+ 627 1254
+ 627 1255
+ 625 1256
+ 619 1257
+ 619 1258
+ 617 1259
+ 630 1260
+ 781 930
+ 780 1262
+ 780 1263
+ 779 1264
+ 778 1265
+ 778 1266
+ 777 1267
+ 746 1268
= 1269 1
+ 630 1259
+ 617 1271
+ 746 1267
+ 777 1273
= 1274 949
= 1273 1
+ 630 1258
+ 619 1277
+ 746 1266
+ 778 1279
= 1280 956
= 1279 1
+ 630 1257
+ 619 1283
+ 746 1265
+ 778 1285
= 1286 956
= 1285 1
+ 630 1256
+ 625 1289
+ 746 1264
+ 779 1291
= 1292 1111
= 1291 1
+ 630 1255
+ 627 1295
+ 746 1263
+ 780 1297
= 1298 1196
= 1297 1
+ 630 1254
+ 627 1301
+ 746 1262
+ 780 1303
= 1304 1196
+ 781 1
+ 746 1306
+ 746 1
+ 781 1308
= 1307 1309
* 120 489
* 79 1311
+ 1312 8
+ 1312 1
+ 5 1314
= 1313 1315
all 1316
spec 34 630 218
spec 1317 629 1318
spec 1310 646 1319
refl 1302
law 1321
subst 1305 1301 648 1320 1322
+ 746 1196
+ 780 1308
= 1324 1325
spec 1317 627 1318
spec 1326 1254 1327
subst 1300 1302 1153 1323 1328
refl 1296
law 1330
subst 1299 1295 1153 1329 1331
spec 1326 1255 1327
subst 1294 1296 1154 1332 1333
refl 1290
law 1335
subst 1293 1289 1154 1334 1336
+ 746 1111
+ 779 1308
= 1338 1339
spec 1317 625 1318
spec 1340 1256 1341
subst 1288 1290 1155 1337 1342
refl 1284
law 1344
subst 1287 1283 1155 1343 1345
+ 746 956
+ 778 1308
= 1347 1348
spec 1317 619 1318
spec 1349 1257 1350
subst 1282 1284 1156 1346 1351
refl 1278
law 1353
subst 1281 1277 1156 1352 1354
spec 1349 1258 1350
subst 1276 1278 1157 1355 1356
refl 1272
law 1358
subst 1275 1271 1157 1357 1359
+ 746 949
+ 777 1308
= 1361 1362
spec 1317 617 1318
spec 1363 1259 1364
subst 1270 1272 1158 1360 1365
+ 682 716
+ 630 1367
+ 753 796
+ 746 1369
= 1370 1308
= 1369 1
+ 629 645
+ 627 1373
+ 627 1374
+ 625 1375
+ 619 1376
+ 619 1377
+ 617 1378
+ 631 1379
+ 781 929
+ 780 1381
+ 780 1382
+ 779 1383
+ 778 1384
+ 778 1385
+ 777 1386
+ 747 1387
= 1388 1
+ 631 1378
+ 617 1390
+ 747 1386
+ 777 1392
= 1393 949
= 1392 1
+ 631 1377
+ 619 1396
+ 747 1385
+ 778 1398
= 1399 956
= 1398 1
+ 631 1376
+ 619 1402
+ 747 1384
+ 778 1404
= 1405 956
= 1404 1
+ 631 1375
+ 625 1408
+ 747 1383
+ 779 1410
= 1411 1111
= 1410 1
+ 631 1374
+ 627 1414
+ 747 1382
+ 780 1416
= 1417 1196
= 1416 1
+ 631 1373
+ 627 1420
+ 747 1381
+ 780 1422
= 1423 1196
+ 747 1306
+ 747 1
+ 781 1426
= 1425 1427
* 79 726
+ 1429 8
+ 1429 1
+ 5 1431
= 1430 1432
all 1433
spec 34 631 218
spec 1434 629 1435
spec 1428 645 1436
refl 1421
law 1438
subst 1424 1420 1254 1437 1439
+ 747 1196
+ 780 1426
= 1441 1442
spec 1434 627 1435
spec 1443 1373 1444
subst 1419 1421 1255 1440 1445
refl 1415
law 1447
subst 1418 1414 1255 1446 1448
spec 1443 1374 1444
subst 1413 1415 1256 1449 1450
refl 1409
law 1452
subst 1412 1408 1256 1451 1453
+ 747 1111
+ 779 1426
= 1455 1456
spec 1434 625 1435
spec 1457 1375 1458
subst 1407 1409 1257 1454 1459
refl 1403
law 1461
subst 1406 1402 1257 1460 1462
+ 747 956
+ 778 1426
= 1464 1465
spec 1434 619 1435
spec 1466 1376 1467
subst 1401 1403 1258 1463 1468
refl 1397
law 1470
subst 1400 1396 1258 1469 1471
spec 1466 1377 1467
subst 1395 1397 1259 1472 1473
refl 1391
law 1475
subst 1394 1390 1259 1474 1476
+ 747 949
+ 777 1426
= 1478 1479
spec 1434 617 1435
spec 1480 1378 1481
subst 1389 1391 1260 1477 1482
+ 681 716
+ 631 1484
+ 752 796
+ 747 1486
= 1487 1426
= 1486 1
+ 629 644
+ 627 1490
+ 627 1491
+ 625 1492
+ 619 1493
+ 619 1494
+ 617 1495
+ 631 1496
+ 781 928
+ 780 1498
+ 780 1499
+ 779 1500
+ 778 1501
+ 778 1502
+ 777 1503
+ 747 1504
= 1505 1
+ 631 1495
+ 617 1507
+ 747 1503
+ 777 1509
= 1510 949
= 1509 1
+ 631 1494
+ 619 1513
+ 747 1502
+ 778 1515
= 1516 956
= 1515 1
+ 631 1493
+ 619 1519
+ 747 1501
+ 778 1521
= 1522 956
= 1521 1
+ 631 1492
+ 625 1525
+ 747 1500
+ 779 1527
= 1528 1111
= 1527 1
+ 631 1491
+ 627 1531
+ 747 1499
+ 780 1533
= 1534 1196
= 1533 1
+ 631 1490
+ 627 1537
+ 747 1498
+ 780 1539
= 1540 1196
spec 1428 644 1436
refl 1538
law 1543
subst 1541 1537 1373 1542 1544
spec 1443 1490 1444
subst 1536 1538 1374 1545 1546
refl 1532
law 1548
subst 1535 1531 1374 1547 1549
spec 1443 1491 1444
subst 1530 1532 1375 1550 1551
refl 1526
law 1553
subst 1529 1525 1375 1552 1554
spec 1457 1492 1458
subst 1524 1526 1376 1555 1556
refl 1520
law 1558
subst 1523 1519 1376 1557 1559
spec 1466 1493 1467
subst 1518 1520 1377 1560 1561
refl 1514
law 1563
subst 1517 1513 1377 1562 1564
spec 1466 1494 1467
subst 1512 1514 1378 1565 1566
refl 1508
law 1568
subst 1511 1507 1378 1567 1569
spec 1480 1495 1481
subst 1506 1508 1379 1570 1571
+ 680 716
+ 631 1573
+ 751 796
+ 747 1575
= 1576 1426
= 1575 1
+ 633 640
+ 632 1579
+ 632 1580
+ 629 1581
+ 627 1582
+ 627 1583
+ 625 1584
+ 619 1585
+ 619 1586
+ 617 1587
+ 634 1588
+ 783 924
+ 782 1590
+ 782 1591
+ 781 1592
+ 780 1593
+ 780 1594
+ 779 1595
+ 778 1596
+ 778 1597
+ 777 1598
+ 749 1599
= 1600 1
+ 634 1587
+ 617 1602
+ 749 1598
+ 777 1604
= 1605 949
= 1604 1
+ 634 1586
+ 619 1608
+ 749 1597
+ 778 1610
= 1611 956
= 1610 1
+ 634 1585
+ 619 1614
+ 749 1596
+ 778 1616
= 1617 956
= 1616 1
+ 634 1584
+ 625 1620
+ 749 1595
+ 779 1622
= 1623 1111
= 1622 1
+ 634 1583
+ 627 1626
+ 749 1594
+ 780 1628
= 1629 1196
= 1628 1
+ 634 1582
+ 627 1632
+ 749 1593
+ 780 1634
= 1635 1196
= 1634 1
+ 634 1581
+ 629 1638
+ 749 1592
+ 781 1640
= 1641 1306
= 1640 1
+ 634 1580
+ 632 1644
+ 749 1591
+ 782 1646
+ 782 1
= 1647 1648
= 1646 1
+ 634 1579
+ 632 1651
+ 749 1590
+ 782 1653
= 1654 1648
+ 783 1
+ 749 1656
+ 749 1
+ 783 1658
= 1657 1659
* 118 479
* 79 1661
+ 1662 8
+ 1662 1
+ 5 1664
= 1663 1665
all 1666
spec 34 634 218
spec 1667 633 1668
spec 1660 640 1669
refl 1652
law 1671
subst 1655 1651 642 1670 1672
+ 749 1648
+ 782 1658
= 1674 1675
spec 1667 632 1668
spec 1676 1579 1677
subst 1650 1652 643 1673 1678
refl 1645
law 1680
subst 1649 1644 643 1679 1681
spec 1676 1580 1677
subst 1643 1645 644 1682 1683
refl 1639
law 1685
subst 1642 1638 644 1684 1686
+ 749 1306
+ 781 1658
= 1688 1689
spec 1667 629 1668
spec 1690 1581 1691
subst 1637 1639 1490 1687 1692
refl 1633
law 1694
subst 1636 1632 1490 1693 1695
+ 749 1196
+ 780 1658
= 1697 1698
spec 1667 627 1668
spec 1699 1582 1700
subst 1631 1633 1491 1696 1701
refl 1627
law 1703
subst 1630 1626 1491 1702 1704
spec 1699 1583 1700
subst 1625 1627 1492 1705 1706
refl 1621
law 1708
subst 1624 1620 1492 1707 1709
+ 749 1111
+ 779 1658
= 1711 1712
spec 1667 625 1668
spec 1713 1584 1714
subst 1619 1621 1493 1710 1715
refl 1615
law 1717
subst 1618 1614 1493 1716 1718
+ 749 956
+ 778 1658
= 1720 1721
spec 1667 619 1668
spec 1722 1585 1723
subst 1613 1615 1494 1719 1724
refl 1609
law 1726
subst 1612 1608 1494 1725 1727
spec 1722 1586 1723
subst 1607 1609 1495 1728 1729
refl 1603
law 1731
subst 1606 1602 1495 1730 1732
+ 749 949
+ 777 1658
= 1734 1735
spec 1667 617 1668
spec 1736 1587 1737
subst 1601 1603 1496 1733 1738
+ 679 716
+ 634 1740
+ 750 796
+ 749 1742
= 1743 1658
= 1742 1
+ 635 638
+ 633 1746
+ 632 1747
+ 632 1748
+ 629 1749
+ 627 1750
+ 627 1751
+ 625 1752
+ 619 1753
+ 619 1754
+ 617 1755
+ 636 1756
+ 784 922
+ 783 1758
+ 782 1759
+ 782 1760
+ 781 1761
+ 780 1762
+ 780 1763
+ 779 1764
+ 778 1765
+ 778 1766
+ 777 1767
+ 594 1768
= 1769 1
+ 636 1755
+ 617 1771
+ 594 1767
+ 777 1773
= 1774 949
= 1773 1
+ 636 1754
+ 619 1777
+ 594 1766
+ 778 1779
= 1780 956
= 1779 1
+ 636 1753
+ 619 1783
+ 594 1765
+ 778 1785
= 1786 956
= 1785 1
+ 636 1752
+ 625 1789
+ 594 1764
+ 779 1791
= 1792 1111
= 1791 1
+ 636 1751
+ 627 1795
+ 594 1763
+ 780 1797
= 1798 1196
= 1797 1
+ 636 1750
+ 627 1801
+ 594 1762
+ 780 1803
= 1804 1196
= 1803 1
+ 636 1749
+ 629 1807
+ 594 1761
+ 781 1809
= 1810 1306
= 1809 1
+ 636 1748
+ 632 1813
+ 594 1760
+ 782 1815
= 1816 1648
= 1815 1
+ 636 1747
+ 632 1819
+ 594 1759
+ 782 1821
= 1822 1648
= 1821 1
+ 636 1746
+ 633 1825
+ 594 1758
+ 783 1827
= 1828 1656
+ 784 1
+ 594 1830
+ 594 1
+ 784 1832
= 1831 1833
+ 720 8
+ 720 1
+ 5 1836
= 1835 1837
all 1838
spec 34 636 218
spec 1839 635 1840
spec 1834 638 1841
refl 1826
law 1843
subst 1829 1825 640 1842 1844
+ 594 1656
+ 783 1832
= 1846 1847
spec 1839 633 1840
spec 1848 1746 1849
subst 1824 1826 1579 1845 1850
refl 1820
law 1852
subst 1823 1819 1579 1851 1853
+ 594 1648
+ 782 1832
= 1855 1856
spec 1839 632 1840
spec 1857 1747 1858
subst 1818 1820 1580 1854 1859
refl 1814
law 1861
subst 1817 1813 1580 1860 1862
spec 1857 1748 1858
subst 1812 1814 1581 1863 1864
refl 1808
law 1866
subst 1811 1807 1581 1865 1867
+ 594 1306
+ 781 1832
= 1869 1870
spec 1839 629 1840
spec 1871 1749 1872
subst 1806 1808 1582 1868 1873
refl 1802
law 1875
subst 1805 1801 1582 1874 1876
+ 594 1196
+ 780 1832
= 1878 1879
spec 1839 627 1840
spec 1880 1750 1881
subst 1800 1802 1583 1877 1882
refl 1796
law 1884
subst 1799 1795 1583 1883 1885
spec 1880 1751 1881
subst 1794 1796 1584 1886 1887
refl 1790
law 1889
subst 1793 1789 1584 1888 1890
+ 594 1111
+ 779 1832
= 1892 1893
spec 1839 625 1840
spec 1894 1752 1895
subst 1788 1790 1585 1891 1896
refl 1784
law 1898
subst 1787 1783 1585 1897 1899
+ 594 956
+ 778 1832
= 1901 1902
spec 1839 619 1840
spec 1903 1753 1904
subst 1782 1784 1586 1900 1905
refl 1778
law 1907
subst 1781 1777 1586 1906 1908
spec 1903 1754 1904
subst 1776 1778 1587 1909 1910
refl 1772
law 1912
subst 1775 1771 1587 1911 1913
+ 594 949
+ 777 1832
= 1915 1916
spec 1839 617 1840
spec 1917 1755 1918
subst 1770 1772 1588 1914 1919
+ 636 716
+ 636 1921
+ 594 796
+ 594 1923
= 1924 1832
= 1923 1
+ 636 715
+ 617 1927
+ 594 795
+ 777 1929
= 1930 949
= 1929 1
+ 636 714
+ 619 1933
+ 594 794
+ 778 1935
= 1936 956
= 1935 1
+ 636 713
+ 619 1939
+ 594 793
+ 778 1941
= 1942 956
= 1941 1
+ 636 712
+ 625 1945
+ 594 792
+ 779 1947
= 1948 1111
= 1947 1
+ 636 711
+ 627 1951
+ 594 791
+ 780 1953
= 1954 1196
= 1953 1
+ 636 710
+ 627 1957
+ 594 790
+ 780 1959
= 1960 1196
= 1959 1
+ 636 709
+ 629 1963
+ 594 789
+ 781 1965
= 1966 1306
= 1965 1
+ 636 708
+ 632 1969
+ 594 788
+ 782 1971
= 1972 1648
= 1971 1
+ 636 707
+ 632 1975
+ 594 787
+ 782 1977
= 1978 1648
= 1977 1
+ 636 706
+ 633 1981
+ 594 786
+ 783 1983
= 1984 1656
spec 1834 637 1841
refl 1982
law 1987
subst 1985 1981 1746 1986 1988
spec 1848 706 1849
subst 1980 1982 1747 1989 1990
refl 1976
law 1992
subst 1979 1975 1747 1991 1993
spec 1857 707 1858
subst 1974 1976 1748 1994 1995
refl 1970
law 1997
subst 1973 1969 1748 1996 1998
spec 1857 708 1858
subst 1968 1970 1749 1999 2000
refl 1964
law 2002
subst 1967 1963 1749 2001 2003
spec 1871 709 1872
subst 1962 1964 1750 2004 2005
refl 1958
law 2007
subst 1961 1957 1750 2006 2008
spec 1880 710 1881
subst 1956 1958 1751 2009 2010
refl 1952
law 2012
subst 1955 1951 1751 2011 2013
spec 1880 711 1881
subst 1950 1952 1752 2014 2015
refl 1946
law 2017
subst 1949 1945 1752 2016 2018
spec 1894 712 1895
subst 1944 1946 1753 2019 2020
refl 1940
law 2022
subst 1943 1939 1753 2021 2023
spec 1903 713 1904
subst 1938 1940 1754 2024 2025
refl 1934
law 2027
subst 1937 1933 1754 2026 2028
spec 1903 714 1904
subst 1932 1934 1755 2029 2030
refl 1928
law 2032
subst 1931 1927 1755 2031 2033
spec 1917 715 1918
subst 1926 1928 1756 2034 2035
refl 1922
law 2037
subst 1925 1921 1756 2036 2038
+ 750 1
+ 594 1832
= 2040 2041
+ 720 5
+ 2043 1
= 2044 1835
all 2045
spec 23 636 218
spec 2046 636 2047
spec 2042 716 2048
subst 1745 1922 1757 2039 2049
subst 1745 1757 1588 1920 2050
refl 1741
law 2052
subst 1744 1740 1588 2051 2053
+ 751 1
+ 749 2040
= 2055 2056
+ 1662 5
+ 2058 1
= 2059 1663
all 2060
spec 23 634 218
spec 2061 679 2062
spec 2057 716 2063
subst 1578 1741 1589 2054 2064
subst 1578 1589 1496 1739 2065
refl 1574
law 2067
subst 1577 1573 1496 2066 2068
+ 752 1
+ 747 2055
= 2070 2071
+ 1429 5
+ 2073 1
= 2074 1430
all 2075
spec 23 631 218
spec 2076 680 2077
spec 2072 716 2078
subst 1489 1574 1497 2069 2079
subst 1489 1497 1379 1572 2080
refl 1485
law 2082
subst 1488 1484 1379 2081 2083
+ 753 1
+ 747 2070
= 2085 2086
spec 2076 681 2077
spec 2087 716 2088
subst 1372 1485 1380 2084 2089
subst 1372 1380 1260 1483 2090
refl 1368
law 2092
subst 1371 1367 1260 2091 2093
+ 754 1
+ 746 2085
= 2095 2096
+ 1312 5
+ 2098 1
= 2099 1313
all 2100
spec 23 630 218
spec 2101 682 2102
spec 2097 716 2103
subst 1253 1368 1261 2094 2104
subst 1253 1261 1158 1366 2105
refl 1249
law 2107
subst 1252 1248 1158 2106 2108
+ 755 1
+ 744 2095
= 2110 2111
+ 1202 5
+ 2113 1
= 2114 1203
all 2115
spec 23 628 218
spec 2116 683 2117
spec 2112 716 2118
subst 1152 1249 1159 2109 2119
subst 1152 1159 1086 1247 2120
refl 1148
law 2122
subst 1151 1147 1086 2121 2123
+ 756 1
+ 637 2110
= 2125 2126
+ 785 5
+ 2128 1
= 2129 1116
all 2130
spec 23 626 218
spec 2131 684 2132
spec 2127 716 2133
subst 1082 1148 1087 2124 2134
subst 1082 1087 1031 1146 2135
refl 1078
law 2137
subst 1081 1077 1031 2136 2138
+ 757 1
+ 743 2125
= 2140 2141
+ 1054 5
+ 2143 1
= 2144 1055
all 2145
spec 23 623 218
spec 2146 685 2147
spec 2142 716 2148
subst 1028 1078 1032 2139 2149
subst 1028 1032 994 1076 2150
refl 1024
law 2152
subst 1027 1023 994 2151 2153
+ 758 1
+ 741 2140
= 2155 2156
+ 963 5
+ 2158 1
= 2159 964
all 2160
spec 23 621 218
spec 2161 686 2162
spec 2157 716 2163
subst 991 1024 995 2154 2164
subst 991 995 920 1022 2165
refl 987
law 2167
subst 990 986 920 2166 2168
+ 759 1
+ 741 2155
= 2170 2171
spec 2161 687 2162
spec 2172 716 2173
subst 917 987 921 2169 2174
subst 917 921 659 985 2175
refl 912
law 2177
subst 916 911 659 2176 2178
+ 760 1
+ 634 2170
= 2180 2181
+ 749 5
+ 2183 1
+ 749 8
= 2184 2185
all 2186
spec 23 615 218
spec 2187 688 2188
spec 2182 716 2189
subst 910 912 660 2179 2190
refl 905
law 2192
subst 909 904 660 2191 2193
+ 761 1
+ 739 2180
= 2195 2196
* 145 332
* 118 2198
* 82 2199
+ 2200 5
+ 2201 1
+ 2200 8
= 2202 2203
all 2204
spec 23 613 218
spec 2205 689 2206
spec 2197 716 2207
subst 903 905 661 2194 2208
refl 898
law 2210
subst 902 897 661 2209 2211
+ 762 1
+ 738 2195
= 2213 2214
* 118 459
* 82 2216
+ 2217 5
+ 2218 1
+ 2217 8
= 2219 2220
all 2221
spec 23 612 218
spec 2222 690 2223
spec 2215 716 2224
subst 896 898 662 2212 2225
refl 891
law 2227
subst 895 890 662 2226 2228
+ 763 1
+ 737 2213
= 2230 2231
* 118 546
* 82 2233
+ 2234 5
+ 2235 1
+ 2234 8
= 2236 2237
all 2238
spec 23 611 218
spec 2239 691 2240
spec 2232 716 2241
subst 889 891 663 2229 2242
refl 884
law 2244
subst 888 883 663 2243 2245
+ 764 1
+ 736 2230
= 2247 2248
* 118 559
* 82 2250
+ 2251 5
+ 2252 1
+ 2251 8
= 2253 2254
all 2255
spec 23 610 218
spec 2256 692 2257
spec 2249 716 2258
subst 882 884 664 2246 2259
refl 877
law 2261
subst 881 876 664 2260 2262
+ 765 1
+ 735 2247
= 2264 2265
* 120 2198
* 82 2267
+ 2268 5
+ 2269 1
+ 2268 8
= 2270 2271
all 2272
spec 23 609 218
spec 2273 693 2274
spec 2266 716 2275
subst 875 877 665 2263 2276
refl 870
law 2278
subst 874 869 665 2277 2279
+ 766 1
+ 734 2264
= 2281 2282
* 120 459
* 82 2284
+ 2285 5
+ 2286 1
+ 2285 8
= 2287 2288
all 2289
spec 23 608 218
spec 2290 694 2291
spec 2283 716 2292
subst 868 870 666 2280 2293
refl 863
law 2295
subst 867 862 666 2294 2296
+ 767 1
+ 733 2281
= 2298 2299
* 120 546
* 82 2301
+ 2302 5
+ 2303 1
+ 2302 8
= 2304 2305
all 2306
spec 23 607 218
spec 2307 695 2308
spec 2300 716 2309
subst 861 863 667 2297 2310
refl 856
law 2312
subst 860 855 667 2311 2313
+ 768 1
+ 732 2298
= 2315 2316
* 82 730
+ 2318 5
+ 2319 1
+ 2318 8
= 2320 2321
all 2322
spec 23 606 218
spec 2323 696 2324
spec 2317 716 2325
subst 854 856 668 2314 2326
refl 849
law 2328
subst 853 848 668 2327 2329
+ 769 1
+ 731 2315
= 2331 2332
* 17 2199
+ 2334 5
+ 2335 1
+ 2334 8
= 2336 2337
all 2338
spec 23 605 218
spec 2339 697 2340
spec 2333 716 2341
subst 847 849 669 2330 2342
refl 842
law 2344
subst 846 841 669 2343 2345
+ 770 1
+ 729 2331
= 2347 2348
* 17 2216
+ 2350 5
+ 2351 1
+ 2350 8
= 2352 2353
all 2354
spec 23 603 218
spec 2355 698 2356
spec 2349 716 2357
subst 840 842 670 2346 2358
refl 835
law 2360
subst 839 834 670 2359 2361
+ 771 1
+ 727 2347
= 2363 2364
* 17 2233
+ 2366 5
+ 2367 1
+ 2366 8
= 2368 2369
all 2370
spec 23 601 218
spec 2371 699 2372
spec 2365 716 2373
subst 833 835 671 2362 2374
refl 828
law 2376
subst 832 827 671 2375 2377
+ 772 1
+ 725 2363
= 2379 2380
* 17 2250
+ 2382 5
+ 2383 1
+ 2382 8
= 2384 2385
all 2386
spec 23 599 218
spec 2387 700 2388
spec 2381 716 2389
subst 826 828 672 2378 2390
refl 821
law 2392
subst 825 820 672 2391 2393
+ 773 1
+ 723 2379
= 2395 2396
* 17 2267
+ 2398 5
+ 2399 1
+ 2398 8
= 2400 2401
all 2402
spec 23 597 218
spec 2403 701 2404
spec 2397 716 2405
subst 819 821 673 2394 2406
refl 814
law 2408
subst 818 813 673 2407 2409
+ 774 1
+ 721 2395
= 2411 2412
* 17 2284
+ 2414 5
+ 2415 1
+ 2414 8
= 2416 2417
all 2418
spec 23 595 218
spec 2419 702 2420
spec 2413 716 2421
subst 812 814 674 2410 2422
refl 807
law 2424
subst 811 806 674 2423 2425
+ 775 1
+ 719 2411
= 2427 2428
* 17 2301
+ 2430 5
+ 2431 1
+ 2430 8
= 2432 2433
all 2434
spec 23 593 218
spec 2435 703 2436
spec 2429 716 2437
subst 805 807 675 2426 2438
refl 800
law 2440
subst 804 799 675 2439 2441
+ 776 1
+ 613 2427
= 2443 2444
+ 739 5
+ 2446 1
+ 739 8
= 2447 2448
all 2449
spec 23 591 218
spec 2450 704 2451
spec 2445 716 2452
subst 798 800 676 2442 2453
+ 705 241
+ 776 319
= 2456 2443
= 319 1
+ 627 627
+ 625 2459
+ 619 2460
+ 619 2461
+ 617 2462
+ 710 2463
+ 780 780
+ 779 2465
+ 778 2466
+ 778 2467
+ 777 2468
+ 790 2469
= 2470 1
+ 627 709
+ 627 2472
+ 625 2473
+ 619 2474
+ 619 2475
+ 617 2476
+ 629 2477
+ 780 789
+ 780 2479
+ 779 2480
+ 778 2481
+ 778 2482
+ 777 2483
+ 781 2484
= 2485 1
+ 629 2476
+ 617 2487
+ 781 2483
+ 777 2489
= 2490 949
= 2489 1
+ 629 2475
+ 619 2493
+ 781 2482
+ 778 2495
= 2496 956
= 2495 1
+ 629 2474
+ 619 2499
+ 781 2481
+ 778 2501
= 2502 956
= 2501 1
+ 629 2473
+ 625 2505
+ 781 2480
+ 779 2507
= 2508 1111
= 2507 1
+ 629 2472
+ 627 2511
+ 781 2479
+ 780 2513
= 2514 1196
+ 781 1196
+ 780 1306
= 2516 2517
* 79 748
+ 2519 8
+ 2519 1
+ 5 2521
= 2520 2522
all 2523
spec 34 629 218
spec 2524 627 2525
spec 2518 709 2526
refl 2512
law 2528
subst 2515 2511 711 2527 2529
spec 2518 2472 2526
subst 2510 2512 712 2530 2531
refl 2506
law 2533
subst 2509 2505 712 2532 2534
+ 781 1111
+ 779 1306
= 2536 2537
spec 2524 625 2525
spec 2538 2473 2539
subst 2504 2506 713 2535 2540
refl 2500
law 2542
subst 2503 2499 713 2541 2543
+ 781 956
+ 778 1306
= 2545 2546
spec 2524 619 2525
spec 2547 2474 2548
subst 2498 2500 714 2544 2549
refl 2494
law 2551
subst 2497 2493 714 2550 2552
spec 2547 2475 2548
subst 2492 2494 715 2553 2554
refl 2488
law 2556
subst 2491 2487 715 2555 2557
+ 781 949
+ 777 1306
= 2559 2560
spec 2524 617 2525
spec 2561 2476 2562
subst 2486 2488 716 2558 2563
+ 709 2463
+ 629 2565
+ 789 2469
+ 781 2567
= 2568 1306
= 2567 1
+ 627 708
+ 627 2571
+ 625 2572
+ 619 2573
+ 619 2574
+ 617 2575
+ 632 2576
+ 780 788
+ 780 2578
+ 779 2579
+ 778 2580
+ 778 2581
+ 777 2582
+ 782 2583
= 2584 1
+ 632 2575
+ 617 2586
+ 782 2582
+ 777 2588
= 2589 949
= 2588 1
+ 632 2574
+ 619 2592
+ 782 2581
+ 778 2594
= 2595 956
= 2594 1
+ 632 2573
+ 619 2598
+ 782 2580
+ 778 2600
= 2601 956
= 2600 1
+ 632 2572
+ 625 2604
+ 782 2579
+ 779 2606
= 2607 1111
= 2606 1
+ 632 2571
+ 627 2610
+ 782 2578
+ 780 2612
= 2613 1196
+ 782 1196
+ 780 1648
= 2615 2616
* 79 962
+ 2618 8
+ 2618 1
+ 5 2620
= 2619 2621
all 2622
spec 34 632 218
spec 2623 627 2624
spec 2617 708 2625
refl 2611
law 2627
subst 2614 2610 2472 2626 2628
spec 2617 2571 2625
subst 2609 2611 2473 2629 2630
refl 2605
law 2632
subst 2608 2604 2473 2631 2633
+ 782 1111
+ 779 1648
= 2635 2636
spec 2623 625 2624
spec 2637 2572 2638
subst 2603 2605 2474 2634 2639
refl 2599
law 2641
subst 2602 2598 2474 2640 2642
+ 782 956
+ 778 1648
= 2644 2645
spec 2623 619 2624
spec 2646 2573 2647
subst 2597 2599 2475 2643 2648
refl 2593
law 2650
subst 2596 2592 2475 2649 2651
spec 2646 2574 2647
subst 2591 2593 2476 2652 2653
refl 2587
law 2655
subst 2590 2586 2476 2654 2656
+ 782 949
+ 777 1648
= 2658 2659
spec 2623 617 2624
spec 2660 2575 2661
subst 2585 2587 2477 2657 2662
+ 708 2463
+ 632 2664
+ 788 2469
+ 782 2666
= 2667 1648
= 2666 1
+ 627 707
+ 627 2670
+ 625 2671
+ 619 2672
+ 619 2673
+ 617 2674
+ 632 2675
+ 780 787
+ 780 2677
+ 779 2678
+ 778 2679
+ 778 2680
+ 777 2681
+ 782 2682
= 2683 1
+ 632 2674
+ 617 2685
+ 782 2681
+ 777 2687
= 2688 949
= 2687 1
+ 632 2673
+ 619 2691
+ 782 2680
+ 778 2693
= 2694 956
= 2693 1
+ 632 2672
+ 619 2697
+ 782 2679
+ 778 2699
= 2700 956
= 2699 1
+ 632 2671
+ 625 2703
+ 782 2678
+ 779 2705
= 2706 1111
= 2705 1
+ 632 2670
+ 627 2709
+ 782 2677
+ 780 2711
= 2712 1196
spec 2617 707 2625
refl 2710
law 2715
subst 2713 2709 2571 2714 2716
spec 2617 2670 2625
subst 2708 2710 2572 2717 2718
refl 2704
law 2720
subst 2707 2703 2572 2719 2721
spec 2637 2671 2638
subst 2702 2704 2573 2722 2723
refl 2698
law 2725
subst 2701 2697 2573 2724 2726
spec 2646 2672 2647
subst 2696 2698 2574 2727 2728
refl 2692
law 2730
subst 2695 2691 2574 2729 2731
spec 2646 2673 2647
subst 2690 2692 2575 2732 2733
refl 2686
law 2735
subst 2689 2685 2575 2734 2736
spec 2660 2674 2661
subst 2684 2686 2576 2737 2738
+ 707 2463
+ 632 2740
+ 787 2469
+ 782 2742
= 2743 1648
= 2742 1
+ 627 706
+ 627 2746
+ 625 2747
+ 619 2748
+ 619 2749
+ 617 2750
+ 633 2751
+ 780 786
+ 780 2753
+ 779 2754
+ 778 2755
+ 778 2756
+ 777 2757
+ 783 2758
= 2759 1
+ 633 2750
+ 617 2761
+ 783 2757
+ 777 2763
= 2764 949
= 2763 1
+ 633 2749
+ 619 2767
+ 783 2756
+ 778 2769
= 2770 956
= 2769 1
+ 633 2748
+ 619 2773
+ 783 2755
+ 778 2775
= 2776 956
= 2775 1
+ 633 2747
+ 625 2779
+ 783 2754
+ 779 2781
= 2782 1111
= 2781 1
+ 633 2746
+ 627 2785
+ 783 2753
+ 780 2787
= 2788 1196
+ 783 1196
+ 780 1656
= 2790 2791
* 79 1053
+ 2793 8
+ 2793 1
+ 5 2795
= 2794 2796
all 2797
spec 34 633 218
spec 2798 627 2799
spec 2792 706 2800
refl 2786
law 2802
subst 2789 2785 2670 2801 2803
spec 2792 2746 2800
subst 2784 2786 2671 2804 2805
refl 2780
law 2807
subst 2783 2779 2671 2806 2808
+ 783 1111
+ 779 1656
= 2810 2811
spec 2798 625 2799
spec 2812 2747 2813
subst 2778 2780 2672 2809 2814
refl 2774
law 2816
subst 2777 2773 2672 2815 2817
+ 783 956
+ 778 1656
= 2819 2820
spec 2798 619 2799
spec 2821 2748 2822
subst 2772 2774 2673 2818 2823
refl 2768
law 2825
subst 2771 2767 2673 2824 2826
spec 2821 2749 2822
subst 2766 2768 2674 2827 2828
refl 2762
law 2830
subst 2765 2761 2674 2829 2831
+ 783 949
+ 777 1656
= 2833 2834
spec 2798 617 2799
spec 2835 2750 2836
subst 2760 2762 2675 2832 2837
+ 706 2463
+ 633 2839
+ 786 2469
+ 783 2841
= 2842 1656
= 2841 1
+ 627 637
+ 627 2845
+ 625 2846
+ 619 2847
+ 619 2848
+ 617 2849
+ 635 2850
+ 780 785
+ 780 2852
+ 779 2853
+ 778 2854
+ 778 2855
+ 777 2856
+ 784 2857
= 2858 1
+ 635 2849
+ 617 2860
+ 784 2856
+ 777 2862
= 2863 949
= 2862 1
+ 635 2848
+ 619 2866
+ 784 2855
+ 778 2868
= 2869 956
= 2868 1
+ 635 2847
+ 619 2872
+ 784 2854
+ 778 2874
= 2875 956
= 2874 1
+ 635 2846
+ 625 2878
+ 784 2853
+ 779 2880
= 2881 1111
= 2880 1
+ 635 2845
+ 627 2884
+ 784 2852
+ 780 2886
= 2887 1196
+ 784 1196
+ 780 1830
= 2889 2890
* 79 289
+ 2892 8
+ 2892 1
+ 5 2894
= 2893 2895
all 2896
spec 34 635 218
spec 2897 627 2898
spec 2891 637 2899
refl 2885
law 2901
subst 2888 2884 2746 2900 2902
spec 2891 2845 2899
subst 2883 2885 2747 2903 2904
refl 2879
law 2906
subst 2882 2878 2747 2905 2907
+ 784 1111
+ 779 1830
= 2909 2910
spec 2897 625 2898
spec 2911 2846 2912
subst 2877 2879 2748 2908 2913
refl 2873
law 2915
subst 2876 2872 2748 2914 2916
+ 784 956
+ 778 1830
= 2918 2919
spec 2897 619 2898
spec 2920 2847 2921
subst 2871 2873 2749 2917 2922
refl 2867
law 2924
subst 2870 2866 2749 2923 2925
spec 2920 2848 2921
subst 2865 2867 2750 2926 2927
refl 2861
law 2929
subst 2864 2860 2750 2928 2930
+ 784 949
+ 777 1830
= 2932 2933
spec 2897 617 2898
spec 2934 2849 2935
subst 2859 2861 2751 2931 2936
+ 637 2463
+ 635 2938
+ 785 2469
+ 784 2940
= 2941 1830
= 2940 1
+ 637 2462
+ 617 2944
+ 785 2468
+ 777 2946
= 2947 949
= 2946 1
+ 637 2461
+ 619 2950
+ 785 2467
+ 778 2952
= 2953 956
= 2952 1
+ 637 2460
+ 619 2956
+ 785 2466
+ 778 2958
= 2959 956
= 2958 1
+ 637 2459
+ 625 2962
+ 785 2465
+ 779 2964
= 2965 1111
= 2964 1
+ 637 627
+ 627 2968
+ 785 780
+ 780 2970
= 2971 1196
+ 1 785
= 1117 2973
spec 15 637 218
spec 2974 627 2975
refl 2969
law 2977
subst 2972 2968 2845 2976 2978
+ 785 1196
+ 780 1117
= 2980 2981
* 79 368
+ 2983 8
+ 2983 1
+ 5 2985
= 2984 2986
all 2987
spec 34 637 218
spec 2988 627 2989
spec 2982 627 2990
subst 2967 2969 2846 2979 2991
refl 2963
law 2993
subst 2966 2962 2846 2992 2994
+ 785 1111
+ 779 1117
= 2996 2997
spec 2988 625 2989
spec 2998 2459 2999
subst 2961 2963 2847 2995 3000
refl 2957
law 3002
subst 2960 2956 2847 3001 3003
+ 785 956
+ 778 1117
= 3005 3006
spec 2988 619 2989
spec 3007 2460 3008
subst 2955 2957 2848 3004 3009
refl 2951
law 3011
subst 2954 2950 2848 3010 3012
spec 3007 2461 3008
subst 2949 2951 2849 3013 3014
refl 2945
law 3016
subst 2948 2944 2849 3015 3017
+ 785 949
+ 777 1117
= 3019 3020
spec 2988 617 2989
spec 3021 2462 3022
subst 2943 2945 2850 3018 3023
refl 2939
law 3025
subst 2942 2938 2850 3024 3026
+ 786 1
+ 784 1117
= 3028 3029
+ 2892 5
+ 3031 1
= 3032 2893
all 3033
spec 23 635 218
spec 3034 637 3035
spec 3030 2463 3036
subst 2844 2939 2851 3027 3037
subst 2844 2851 2751 2937 3038
refl 2840
law 3040
subst 2843 2839 2751 3039 3041
+ 787 1
+ 783 3028
= 3043 3044
+ 2793 5
+ 3046 1
= 3047 2794
all 3048
spec 23 633 218
spec 3049 706 3050
spec 3045 2463 3051
subst 2745 2840 2752 3042 3052
subst 2745 2752 2675 2838 3053
refl 2741
law 3055
subst 2744 2740 2675 3054 3056
+ 788 1
+ 782 3043
= 3058 3059
+ 2618 5
+ 3061 1
= 3062 2619
all 3063
spec 23 632 218
spec 3064 707 3065
spec 3060 2463 3066
subst 2669 2741 2676 3057 3067
subst 2669 2676 2576 2739 3068
refl 2665
law 3070
subst 2668 2664 2576 3069 3071
+ 789 1
+ 782 3058
= 3073 3074
spec 3064 708 3065
spec 3075 2463 3076
subst 2570 2665 2577 3072 3077
subst 2570 2577 2477 2663 3078
refl 2566
law 3080
subst 2569 2565 2477 3079 3081
+ 790 1
+ 781 3073
= 3083 3084
+ 2519 5
+ 3086 1
= 3087 2520
all 3088
spec 23 629 218
spec 3089 709 3090
spec 3085 2463 3091
subst 2471 2566 2478 3082 3092
subst 2471 2478 716 2564 3093
+ 710 240
+ 790 318
= 3096 3083
= 318 1
+ 233 233
+ 624 3099
+ 618 3100
+ 618 3101
+ 616 3102
* 17 3103
+ 300 300
+ 748 3105
+ 600 3106
+ 600 3107
+ 745 3108
* 82 3109
= 3110 1
* 17 3102
+ 617 3112
* 82 3108
+ 777 3114
= 3115 949
= 3114 1
* 17 3101
+ 619 3118
* 82 3107
+ 778 3120
= 3121 956
= 3120 1
* 17 3100
+ 619 3124
* 82 3106
+ 778 3126
= 3127 956
= 3126 1
* 17 3099
+ 625 3130
* 82 3105
+ 779 3132
= 3133 1111
+ 300 1
* 82 3135
+ 780 101
= 3136 3137
* 81 8
+ 104 99
= 3139 3140
all 3141
spec 65 17 218
spec 3142 233 3143
spec 3138 233 3144
refl 3131
law 3146
subst 3134 3130 2459 3145 3147
+ 748 1
* 82 3149
+ 779 101
= 3150 3151
spec 3142 624 3143
spec 3152 3099 3153
subst 3129 3131 2460 3148 3154
refl 3125
law 3156
subst 3128 3124 2460 3155 3157
+ 600 1
* 82 3159
+ 778 101
= 3160 3161
spec 3142 618 3143
spec 3162 3100 3163
subst 3123 3125 2461 3158 3164
refl 3119
law 3166
subst 3122 3118 2461 3165 3167
spec 3162 3101 3163
subst 3117 3119 2462 3168 3169
refl 3113
law 3171
subst 3116 3112 2462 3170 3172
+ 745 1
* 82 3174
+ 777 101
= 3175 3176
spec 3142 616 3143
spec 3177 3102 3178
subst 3111 3113 2463 3173 3179
= 318 101
= 306 1
+ 618 624
+ 618 3183
+ 616 3184
+ 3099 3185
+ 600 748
+ 600 3187
+ 745 3188
+ 3105 3189
= 3190 1
+ 624 233
+ 618 3192
+ 618 3193
+ 616 3194
+ 233 3195
+ 748 300
+ 600 3197
+ 600 3198
+ 745 3199
+ 300 3200
= 3201 1
+ 233 3194
+ 616 3203
+ 300 3199
+ 745 3205
= 3206 3174
= 3205 1
+ 233 3193
+ 618 3209
+ 300 3198
+ 600 3211
= 3212 3159
= 3211 1
+ 233 3192
+ 618 3215
+ 300 3197
+ 600 3217
= 3218 3159
+ 300 3149
+ 748 3135
= 3220 3221
+ 375 8
+ 375 1
+ 5 3224
= 3223 3225
all 3226
spec 34 233 218
spec 3227 624 3228
spec 3222 233 3229
refl 3216
law 3231
subst 3219 3215 3100 3230 3232
+ 300 3159
+ 600 3135
= 3234 3235
spec 3227 618 3228
spec 3236 3192 3237
subst 3214 3216 3101 3233 3238
refl 3210
law 3240
subst 3213 3209 3101 3239 3241
spec 3236 3193 3237
subst 3208 3210 3102 3242 3243
refl 3204
law 3245
subst 3207 3203 3102 3244 3246
+ 300 3174
+ 745 3135
= 3248 3249
spec 3227 616 3228
spec 3250 3194 3251
subst 3202 3204 3103 3247 3252
+ 233 3185
+ 233 3254
+ 300 3189
+ 300 3256
= 3257 3135
= 3256 1
+ 233 3184
+ 616 3260
+ 300 3188
+ 745 3262
= 3263 3174
= 3262 1
+ 233 3183
+ 618 3266
+ 300 3187
+ 600 3268
= 3269 3159
= 3268 1
+ 233 624
+ 618 3272
+ 300 748
+ 600 3274
= 3275 3159
+ 1 300
= 3135 3277
spec 15 233 218
spec 3278 624 3279
refl 3273
law 3281
subst 3276 3272 3192 3280 3282
spec 3236 624 3237
subst 3271 3273 3193 3283 3284
refl 3267
law 3286
subst 3270 3266 3193 3285 3287
spec 3236 3183 3237
subst 3265 3267 3194 3288 3289
refl 3261
law 3291
subst 3264 3260 3194 3290 3292
spec 3250 3184 3251
subst 3259 3261 3195 3293 3294
refl 3255
law 3296
subst 3258 3254 3195 3295 3297
+ 3105 1
+ 300 3135
= 3299 3300
+ 375 5
+ 3302 1
= 3303 3223
all 3304
spec 23 233 218
spec 3305 233 3306
spec 3301 3185 3307
subst 3191 3255 3196 3298 3308
subst 3191 3196 3103 3253 3309
+ 3099 238
+ 3105 305
= 3312 3299
= 305 1
+ 616 624
+ 618 618
+ 3315 3316
+ 745 748
+ 600 600
+ 3318 3319
= 3320 1
+ 624 3316
+ 616 3322
+ 748 3319
+ 745 3324
= 3325 3174
= 3324 1
+ 624 618
+ 618 3328
+ 748 600
+ 600 3330
= 3331 3159
+ 1 748
= 3149 3333
spec 15 624 218
spec 3334 618 3335
refl 3329
law 3337
subst 3332 3328 3183 3336 3338
+ 748 3159
+ 600 3149
= 3340 3341
+ 1661 8
+ 1661 1
+ 5 3344
= 3343 3345
all 3346
spec 34 624 218
spec 3347 618 3348
spec 3342 618 3349
subst 3327 3329 3184 3339 3350
refl 3323
law 3352
subst 3326 3322 3184 3351 3353
+ 3318 1
+ 745 3149
= 3355 3356
+ 1311 5
+ 3358 1
+ 1311 8
= 3359 3360
all 3361
spec 23 616 218
spec 3362 624 3363
spec 3357 3316 3364
subst 3321 3323 3185 3354 3365
+ 3315 237
+ 3318 304
= 3368 3355
= 304 1
+ 226 226
* 150 3371
+ 293 293
* 145 3373
= 3374 1
* 150 226
+ 3376 3376
* 145 293
+ 3378 3378
= 3379 1
+ 618 3376
+ 600 3378
= 3382 3159
= 3378 1
* 150 79
* 81 3385
* 145 120
* 79 3387
= 3388 105
* 145 1
* 1 145
= 3390 3391
spec 57 150 218
spec 3392 79 3393
refl 3386
law 3395
subst 3389 3385 341 3394 3396
* 251 79
* 330 1
* 79 3390
= 3399 3400
* 120 5
* 3402 1
* 120 50
= 3403 3404
all 3405
spec 77 81 218
spec 3406 150 3407
spec 3401 79 3408
* 150 81
* 3410 79
* 145 79
* 3412 120
= 3413 171
spec 3392 81 3393
refl 3411
law 3416
subst 3414 3410 251 3415 3417
= 1 3413
* 3412 1
* 145 105
= 3420 3421
* 253 5
* 3423 1
* 253 50
= 3424 3425
all 3426
spec 77 150 218
spec 3427 81 3428
spec 3422 79 3429
subst 3419 3411 3376 3430 3417
subst 3384 3411 3398 3418 3431
subst 3384 3398 3386 3409 3432
subst 3384 3386 618 3397 3433
refl 3381
law 3435
subst 3383 3376 618 3434 3436
+ 1 3378
= 3379 3438
refl 3377
law 3440
subst 3439 3376 618 3434 3441
subst 3380 3381 3316 3437 3442
+ 293 1
* 145 3444
+ 3378 3390
= 3445 3446
* 253 8
* 253 1
+ 3423 3449
= 3448 3450
all 3451
spec 65 150 218
spec 3452 226 3453
spec 3447 226 3454
subst 3375 3377 3316 3443 3455
= 304 3390
= 295 3444
* 120 1
= 3459 171
spec 57 79 218
spec 3460 81 3461
refl 228
law 3463
subst 3458 227 226 3462 3464
refl 237
law 3466
subst 3457 228 3371 3465 3467
subst 3370 3372 3316 3456 3468
refl 3367
law 3470
subst 3369 237 3316 3469 3471
+ 1 304
= 305 3473
= 303 1
+ 223 222
* 145 3476
+ 222 220
* 253 3478
= 3479 1
* 145 223
* 145 222
+ 3481 3482
* 253 222
* 253 220
+ 3484 3485
= 3486 1
+ 616 3482
+ 745 3485
= 3489 3174
= 3485 1
* 79 3412
* 253 120
* 120 3493
= 3494 3459
* 1 253
= 3449 3496
spec 57 145 218
spec 3497 79 3498
refl 3492
law 3500
subst 3495 3412 330 3499 3501
* 330 79
* 406 1
* 120 3449
= 3504 3505
* 118 5
* 3507 1
* 118 50
= 3508 3509
all 3510
spec 77 79 218
spec 3511 145 3512
spec 3506 79 3513
* 3412 79
* 3493 120
= 3516 171
refl 3515
law 3518
subst 3517 3412 330 3499 3519
= 1 3516
* 3493 1
* 253 3459
= 3522 3523
* 332 5
* 3525 1
* 332 50
= 3526 3527
all 3528
spec 77 145 218
spec 3529 79 3530
spec 3524 79 3531
subst 3521 3515 3482 3532 3519
subst 3491 3515 3503 3520 3533
subst 3491 3503 3492 3514 3534
subst 3491 3492 624 3502 3535
refl 3488
law 3537
subst 3490 3482 624 3536 3538
+ 1 3485
= 3486 3540
= 3484 1
* 145 81
* 81 3543
* 253 79
* 79 3545
= 3546 105
spec 3497 81 3498
refl 3544
law 3549
subst 3547 3543 340 3548 3550
* 340 81
* 416 1
* 79 3449
= 3553 3554
spec 3406 145 3407
spec 3555 81 3556
* 3543 81
* 3545 79
= 3559 147
refl 3558
law 3561
subst 3560 3543 340 3548 3562
= 1 3559
* 3545 1
* 253 105
= 3565 3566
spec 3529 81 3530
spec 3567 81 3568
subst 3564 3558 3481 3569 3562
subst 3542 3558 3552 3563 3570
subst 3542 3552 3544 3557 3571
subst 3542 3544 616 3551 3572
refl 3483
law 3574
subst 3541 3481 616 3573 3575
subst 3487 3488 3315 3539 3576
+ 222 1
* 253 3578
+ 3484 3449
= 3579 3580
* 332 8
* 332 1
+ 3525 3583
= 3582 3584
all 3585
spec 65 145 218
spec 3586 223 3587
spec 3581 222 3588
subst 3480 3483 3315 3577 3589
= 303 3449
+ 220 1
+ 1 220
= 3592 3593
spec 15 222 218
spec 3594 223 3595
refl 236
law 3597
subst 3591 224 3476 3596 3598
subst 3475 3477 3315 3590 3599
refl 238
law 3601
subst 3474 236 3315 3600 3602
subst 3314 3367 3317 3472 3603
subst 3314 3317 3185 3366 3604
refl 3311
law 3606
subst 3313 238 3185 3605 3607
+ 1 305
= 306 3609
= 302 3135
* 150 1
* 1 150
= 3612 3613
spec 57 118 218
spec 3614 120 3615
refl 235
law 3617
subst 3611 234 233 3616 3618
refl 239
law 3620
subst 3610 235 3099 3619 3621
subst 3182 3311 3186 3608 3622
subst 3182 3186 3103 3310 3623
refl 240
law 3625
subst 3181 239 3103 3624 3626
subst 3098 3104 2463 3180 3627
refl 3095
law 3629
subst 3097 240 2463 3628 3630
+ 1 318
= 319 3632
= 317 1
+ 220 219
+ 622 3635
+ 620 3636
+ 620 3637
+ 614 3638
* 82 3639
+ 219 289
+ 742 3641
+ 740 3642
+ 740 3643
+ 624 3644
* 81 3645
= 3646 1
* 82 3638
+ 629 3648
* 81 3644
+ 781 3650
= 3651 1306
= 3650 1
* 82 3637
+ 632 3654
* 81 3643
+ 782 3656
= 3657 1648
= 3656 1
* 82 3636
+ 632 3660
* 81 3642
+ 782 3662
= 3663 1648
= 3662 1
* 82 3635
+ 633 3666
* 81 3641
+ 783 3668
= 3669 1656
+ 219 1
* 81 3671
+ 784 99
= 3672 3673
* 79 8
+ 98 105
= 3675 3676
all 3677
spec 65 82 218
spec 3678 220 3679
spec 3674 219 3680
refl 3667
law 3682
subst 3670 3666 706 3681 3683
+ 742 1
* 81 3685
+ 783 99
= 3686 3687
spec 3678 622 3679
spec 3688 3635 3689
subst 3665 3667 707 3684 3690
refl 3661
law 3692
subst 3664 3660 707 3691 3693
+ 740 1
* 81 3695
+ 782 99
= 3696 3697
spec 3678 620 3679
spec 3698 3636 3699
subst 3659 3661 708 3694 3700
refl 3655
law 3702
subst 3658 3654 708 3701 3703
spec 3698 3637 3699
subst 3653 3655 709 3704 3705
refl 3649
law 3707
subst 3652 3648 709 3706 3708
+ 624 1
* 81 3710
+ 781 99
= 3711 3712
spec 3678 614 3679
spec 3713 3638 3714
subst 3647 3649 710 3709 3715
= 317 99
= 298 1
+ 620 622
+ 620 3719
+ 614 3720
+ 3635 3721
+ 740 742
+ 740 3723
+ 624 3724
+ 3641 3725
= 3726 1
+ 622 219
+ 620 3728
+ 620 3729
+ 614 3730
+ 220 3731
+ 742 289
+ 740 3733
+ 740 3734
+ 624 3735
+ 219 3736
= 3737 1
+ 220 3730
+ 614 3739
+ 219 3735
+ 624 3741
= 3742 3710
= 3741 1
+ 220 3729
+ 620 3745
+ 219 3734
+ 740 3747
= 3748 3695
= 3747 1
+ 220 3728
+ 620 3751
+ 219 3733
+ 740 3753
= 3754 3695
+ 219 3685
+ 742 3671
= 3756 3757
+ 289 8
+ 289 1
+ 5 3760
= 3759 3761
all 3762
spec 34 220 218
spec 3763 622 3764
spec 3758 219 3765
refl 3752
law 3767
subst 3755 3751 3636 3766 3768
+ 219 3695
+ 740 3671
= 3770 3771
spec 3763 620 3764
spec 3772 3728 3773
subst 3750 3752 3637 3769 3774
refl 3746
law 3776
subst 3749 3745 3637 3775 3777
spec 3772 3729 3773
subst 3744 3746 3638 3778 3779
refl 3740
law 3781
subst 3743 3739 3638 3780 3782
+ 219 3710
+ 624 3671
= 3784 3785
spec 3763 614 3764
spec 3786 3730 3787
subst 3738 3740 3639 3783 3788
+ 219 3721
+ 220 3790
+ 289 3725
+ 219 3792
= 3793 3671
= 3792 1
+ 219 3720
+ 614 3796
+ 289 3724
+ 624 3798
= 3799 3710
= 3798 1
+ 219 3719
+ 620 3802
+ 289 3723
+ 740 3804
= 3805 3695
= 3804 1
+ 219 622
+ 620 3808
+ 289 742
+ 740 3810
= 3811 3695
+ 1 289
= 3760 3813
spec 15 219 218
spec 3814 622 3815
refl 3809
law 3817
subst 3812 3808 3728 3816 3818
+ 289 3695
+ 740 3760
= 3820 3821
+ 368 8
+ 368 1
+ 5 3824
= 3823 3825
all 3826
spec 34 219 218
spec 3827 620 3828
spec 3822 622 3829
subst 3807 3809 3729 3819 3830
refl 3803
law 3832
subst 3806 3802 3729 3831 3833
spec 3822 3719 3829
subst 3801 3803 3730 3834 3835
refl 3797
law 3837
subst 3800 3796 3730 3836 3838
+ 289 3710
+ 624 3760
= 3840 3841
spec 3827 614 3828
spec 3842 3720 3843
subst 3795 3797 3731 3839 3844
refl 3791
law 3846
subst 3794 3790 3731 3845 3847
+ 3641 1
+ 219 3760
= 3849 3850
+ 289 5
+ 3852 1
= 3853 3759
all 3854
spec 23 220 218
spec 3855 219 3856
spec 3851 3721 3857
subst 3727 3791 3732 3848 3858
subst 3727 3732 3639 3789 3859
+ 3635 230
+ 3641 297
= 3862 3849
= 297 1
+ 614 622
+ 620 620
+ 3865 3866
+ 624 742
+ 740 740
+ 3868 3869
= 3870 1
+ 622 3866
+ 614 3872
+ 742 3869
+ 624 3874
= 3875 3710
= 3874 1
+ 622 620
+ 620 3878
+ 742 740
+ 740 3880
= 3881 3695
+ 1 742
= 3685 3883
spec 15 622 218
spec 3884 620 3885
refl 3879
law 3887
subst 3882 3878 3719 3886 3888
+ 742 3695
+ 740 3685
= 3890 3891
+ 1053 8
+ 1053 1
+ 5 3894
= 3893 3895
all 3896
spec 34 622 218
spec 3897 620 3898
spec 3892 620 3899
subst 3877 3879 3720 3889 3900
refl 3873
law 3902
subst 3876 3872 3720 3901 3903
+ 3868 1
+ 624 3685
= 3905 3906
+ 748 5
+ 3908 1
+ 748 8
= 3909 3910
all 3911
spec 23 614 218
spec 3912 622 3913
spec 3907 3866 3914
subst 3871 3873 3721 3904 3915
+ 3865 229
+ 3868 296
= 3918 3905
= 296 1
* 145 3371
* 253 3373
= 3922 1
* 145 226
+ 3924 3924
* 253 293
+ 3926 3926
= 3927 1
+ 620 3924
+ 740 3926
= 3930 3695
= 3926 1
* 81 3412
* 79 3493
= 3934 105
refl 3933
law 3936
subst 3935 3412 330 3499 3937
* 340 79
spec 3555 79 3556
* 3543 79
* 3545 120
= 3942 171
refl 3941
law 3944
subst 3943 3543 340 3548 3945
= 1 3942
spec 3567 79 3568
subst 3947 3941 3924 3948 3945
subst 3932 3941 3939 3946 3949
subst 3932 3939 3933 3940 3950
subst 3932 3933 620 3938 3951
refl 3929
law 3953
subst 3931 3924 620 3952 3954
+ 1 3926
= 3927 3956
refl 3925
law 3958
subst 3957 3924 620 3952 3959
subst 3928 3929 3866 3955 3960
* 253 3444
+ 3926 3449
= 3962 3963
spec 3586 226 3587
spec 3964 226 3965
subst 3923 3925 3866 3961 3966
= 296 3449
refl 229
law 3969
subst 3968 228 3371 3465 3970
subst 3920 3921 3866 3967 3971
refl 3917
law 3973
subst 3919 229 3866 3972 3974
+ 1 296
= 297 3976
= 292 1
* 150 3476
* 145 3478
= 3980 1
* 150 223
* 150 222
+ 3982 3983
* 145 220
+ 3482 3985
= 3986 1
+ 614 3983
+ 624 3985
= 3989 3710
= 3985 1
* 79 3385
* 120 3387
= 3993 3459
refl 3992
law 3995
subst 3994 3385 341 3394 3996
* 341 79
* 417 1
* 120 3390
= 3999 4000
spec 3511 150 3512
spec 4001 79 4002
* 3385 79
* 3387 120
= 4005 171
refl 4004
law 4007
subst 4006 3385 341 3394 4008
= 1 4005
* 3387 1
* 145 3459
= 4011 4012
spec 3427 79 3428
spec 4013 79 4014
subst 4010 4004 3983 4015 4008
subst 3991 4004 3998 4009 4016
subst 3991 3998 3992 4003 4017
subst 3991 3992 622 3997 4018
refl 3988
law 4020
subst 3990 3983 622 4019 4021
+ 1 3985
= 3986 4023
= 3482 1
* 81 3410
= 3492 105
refl 4026
law 4028
subst 4027 3410 251 3415 4029
* 251 81
spec 3401 81 3408
* 3410 81
= 3515 147
refl 4033
law 4035
subst 4034 3410 251 3415 4036
= 1 3515
spec 3422 81 3429
subst 4038 4033 3982 4039 4036
subst 4025 4033 4031 4037 4040
subst 4025 4031 4026 4032 4041
subst 4025 4026 614 4030 4042
refl 3984
law 4044
subst 4024 3982 614 4043 4045
subst 3987 3988 3865 4022 4046
* 145 3578
+ 3482 3390
= 4048 4049
spec 3452 223 3453
spec 4050 222 4051
subst 3981 3984 3865 4047 4052
= 292 3390
refl 225
law 4055
subst 4054 224 3476 3596 4056
subst 3978 3979 3865 4053 4057
refl 230
law 4059
subst 3977 225 3865 4058 4060
subst 3864 3917 3867 3975 4061
subst 3864 3867 3721 3916 4062
refl 3861
law 4064
subst 3863 230 3721 4063 4065
+ 1 297
= 298 4067
spec 3814 220 3815
refl 231
law 4070
subst 4068 221 3635 4069 4071
subst 3718 3861 3722 4066 4072
subst 3718 3722 3639 3860 4073
refl 232
law 4075
subst 3717 231 3639 4074 4076
subst 3634 3640 710 3716 4077
refl 241
law 4079
subst 3633 232 710 4078 4080
subst 2458 3095 2464 3631 4081
subst 2458 2464 716 3094 4082
refl 2455
law 4084
subst 2457 241 716 4083 4085
+ 1 319
= 320 4087
= 316 1
+ 628 679
+ 626 4090
+ 613 4091
+ 610 4092
+ 608 4093
+ 607 4094
+ 603 4095
+ 601 4096
+ 597 4097
+ 591 4098
+ 631 634
+ 631 4100
+ 630 4101
+ 623 4102
+ 621 4103
+ 621 4104
+ 615 4105
+ 612 4106
+ 611 4107
+ 609 4108
+ 606 4109
+ 605 4110
+ 599 4111
+ 595 4112
+ 593 4113
+ 4099 4114
+ 744 750
+ 637 4116
+ 739 4117
+ 736 4118
+ 734 4119
+ 733 4120
+ 729 4121
+ 727 4122
+ 723 4123
+ 613 4124
+ 747 749
+ 747 4126
+ 746 4127
+ 743 4128
+ 741 4129
+ 741 4130
+ 634 4131
+ 738 4132
+ 737 4133
+ 735 4134
+ 732 4135
+ 731 4136
+ 725 4137
+ 721 4138
+ 719 4139
+ 4125 4140
= 4141 1
+ 4098 4114
+ 591 4143
+ 4124 4140
+ 613 4145
= 4146 803
= 4145 1
+ 595 701
+ 593 4149
+ 597 4150
+ 721 772
+ 719 4152
+ 723 4153
= 4154 1
+ 597 4149
+ 593 4156
+ 723 4152
+ 719 4158
= 4159 810
+ 723 817
+ 721 824
= 4161 4162
+ 2398 1
+ 5 4164
= 2401 4165
all 4166
spec 34 597 218
spec 4167 595 4168
spec 4163 701 4169
refl 4157
law 4171
subst 4160 4156 703 4170 4172
+ 723 810
+ 719 824
= 4174 4175
spec 4167 593 4168
spec 4176 4149 4177
subst 4155 4157 704 4173 4178
+ 4097 4114
+ 597 4180
+ 4123 4140
+ 723 4182
= 4183 824
= 4182 1
+ 599 699
+ 595 4186
+ 593 4187
+ 601 4188
+ 725 770
+ 721 4190
+ 719 4191
+ 727 4192
= 4193 1
+ 601 4187
+ 593 4195
+ 727 4191
+ 719 4197
= 4198 810
= 4197 1
+ 601 4186
+ 595 4201
+ 727 4190
+ 721 4203
= 4204 817
+ 727 831
+ 725 838
= 4206 4207
+ 2366 1
+ 5 4209
= 2369 4210
all 4211
spec 34 601 218
spec 4212 599 4213
spec 4208 699 4214
refl 4202
law 4216
subst 4205 4201 701 4215 4217
+ 727 817
+ 721 838
= 4219 4220
spec 4212 595 4213
spec 4221 4186 4222
subst 4200 4202 4149 4218 4223
refl 4196
law 4225
subst 4199 4195 4149 4224 4226
+ 727 810
+ 719 838
= 4228 4229
spec 4212 593 4213
spec 4230 4187 4231
subst 4194 4196 4150 4227 4232
+ 4096 4114
+ 601 4234
+ 4122 4140
+ 727 4236
= 4237 838
= 4236 1
+ 599 698
+ 595 4240
+ 593 4241
+ 603 4242
+ 725 769
+ 721 4244
+ 719 4245
+ 729 4246
= 4247 1
+ 603 4241
+ 593 4249
+ 729 4245
+ 719 4251
= 4252 810
= 4251 1
+ 603 4240
+ 595 4255
+ 729 4244
+ 721 4257
= 4258 817
+ 729 831
+ 725 845
= 4260 4261
+ 2350 1
+ 5 4263
= 2353 4264
all 4265
spec 34 603 218
spec 4266 599 4267
spec 4262 698 4268
refl 4256
law 4270
subst 4259 4255 4186 4269 4271
+ 729 817
+ 721 845
= 4273 4274
spec 4266 595 4267
spec 4275 4240 4276
subst 4254 4256 4187 4272 4277
refl 4250
law 4279
subst 4253 4249 4187 4278 4280
+ 729 810
+ 719 845
= 4282 4283
spec 4266 593 4267
spec 4284 4241 4285
subst 4248 4250 4188 4281 4286
+ 4095 4114
+ 603 4288
+ 4121 4140
+ 729 4290
= 4291 845
= 4290 1
+ 606 695
+ 605 4294
+ 599 4295
+ 595 4296
+ 593 4297
+ 607 4298
+ 732 766
+ 731 4300
+ 725 4301
+ 721 4302
+ 719 4303
+ 733 4304
= 4305 1
+ 607 4297
+ 593 4307
+ 733 4303
+ 719 4309
= 4310 810
= 4309 1
+ 607 4296
+ 595 4313
+ 733 4302
+ 721 4315
= 4316 817
= 4315 1
+ 607 4295
+ 599 4319
+ 733 4301
+ 725 4321
= 4322 831
= 4321 1
+ 607 4294
+ 605 4325
+ 733 4300
+ 731 4327
= 4328 852
+ 733 859
+ 732 866
= 4330 4331
+ 2302 1
+ 5 4333
= 2305 4334
all 4335
spec 34 607 218
spec 4336 606 4337
spec 4332 695 4338
refl 4326
law 4340
subst 4329 4325 697 4339 4341
+ 733 852
+ 731 866
= 4343 4344
spec 4336 605 4337
spec 4345 4294 4346
subst 4324 4326 698 4342 4347
refl 4320
law 4349
subst 4323 4319 698 4348 4350
+ 733 831
+ 725 866
= 4352 4353
spec 4336 599 4337
spec 4354 4295 4355
subst 4318 4320 4240 4351 4356
refl 4314
law 4358
subst 4317 4313 4240 4357 4359
+ 733 817
+ 721 866
= 4361 4362
spec 4336 595 4337
spec 4363 4296 4364
subst 4312 4314 4241 4360 4365
refl 4308
law 4367
subst 4311 4307 4241 4366 4368
+ 733 810
+ 719 866
= 4370 4371
spec 4336 593 4337
spec 4372 4297 4373
subst 4306 4308 4242 4369 4374
+ 4094 4114
+ 607 4376
+ 4120 4140
+ 733 4378
= 4379 866
= 4378 1
+ 606 694
+ 605 4382
+ 599 4383
+ 595 4384
+ 593 4385
+ 608 4386
+ 732 765
+ 731 4388
+ 725 4389
+ 721 4390
+ 719 4391
+ 734 4392
= 4393 1
+ 608 4385
+ 593 4395
+ 734 4391
+ 719 4397
= 4398 810
= 4397 1
+ 608 4384
+ 595 4401
+ 734 4390
+ 721 4403
= 4404 817
= 4403 1
+ 608 4383
+ 599 4407
+ 734 4389
+ 725 4409
= 4410 831
= 4409 1
+ 608 4382
+ 605 4413
+ 734 4388
+ 731 4415
= 4416 852
+ 734 859
+ 732 873
= 4418 4419
+ 2285 1
+ 5 4421
= 2288 4422
all 4423
spec 34 608 218
spec 4424 606 4425
spec 4420 694 4426
refl 4414
law 4428
subst 4417 4413 4294 4427 4429
+ 734 852
+ 731 873
= 4431 4432
spec 4424 605 4425
spec 4433 4382 4434
subst 4412 4414 4295 4430 4435
refl 4408
law 4437
subst 4411 4407 4295 4436 4438
+ 734 831
+ 725 873
= 4440 4441
spec 4424 599 4425
spec 4442 4383 4443
subst 4406 4408 4296 4439 4444
refl 4402
law 4446
subst 4405 4401 4296 4445 4447
+ 734 817
+ 721 873
= 4449 4450
spec 4424 595 4425
spec 4451 4384 4452
subst 4400 4402 4297 4448 4453
refl 4396
law 4455
subst 4399 4395 4297 4454 4456
+ 734 810
+ 719 873
= 4458 4459
spec 4424 593 4425
spec 4460 4385 4461
subst 4394 4396 4298 4457 4462
+ 4093 4114
+ 608 4464
+ 4119 4140
+ 734 4466
= 4467 873
= 4466 1
+ 609 692
+ 606 4470
+ 605 4471
+ 599 4472
+ 595 4473
+ 593 4474
+ 610 4475
+ 735 763
+ 732 4477
+ 731 4478
+ 725 4479
+ 721 4480
+ 719 4481
+ 736 4482
= 4483 1
+ 610 4474
+ 593 4485
+ 736 4481
+ 719 4487
= 4488 810
= 4487 1
+ 610 4473
+ 595 4491
+ 736 4480
+ 721 4493
= 4494 817
= 4493 1
+ 610 4472
+ 599 4497
+ 736 4479
+ 725 4499
= 4500 831
= 4499 1
+ 610 4471
+ 605 4503
+ 736 4478
+ 731 4505
= 4506 852
= 4505 1
+ 610 4470
+ 606 4509
+ 736 4477
+ 732 4511
= 4512 859
+ 736 880
+ 735 887
= 4514 4515
+ 2251 1
+ 5 4517
= 2254 4518
all 4519
spec 34 610 218
spec 4520 609 4521
spec 4516 692 4522
refl 4510
law 4524
subst 4513 4509 694 4523 4525
+ 736 859
+ 732 887
= 4527 4528
spec 4520 606 4521
spec 4529 4470 4530
subst 4508 4510 4382 4526 4531
refl 4504
law 4533
subst 4507 4503 4382 4532 4534
+ 736 852
+ 731 887
= 4536 4537
spec 4520 605 4521
spec 4538 4471 4539
subst 4502 4504 4383 4535 4540
refl 4498
law 4542
subst 4501 4497 4383 4541 4543
+ 736 831
+ 725 887
= 4545 4546
spec 4520 599 4521
spec 4547 4472 4548
subst 4496 4498 4384 4544 4549
refl 4492
law 4551
subst 4495 4491 4384 4550 4552
+ 736 817
+ 721 887
= 4554 4555
spec 4520 595 4521
spec 4556 4473 4557
subst 4490 4492 4385 4553 4558
refl 4486
law 4560
subst 4489 4485 4385 4559 4561
+ 736 810
+ 719 887
= 4563 4564
spec 4520 593 4521
spec 4565 4474 4566
subst 4484 4486 4386 4562 4567
+ 4092 4114
+ 610 4569
+ 4118 4140
+ 736 4571
= 4572 887
= 4571 1
+ 612 689
+ 611 4575
+ 609 4576
+ 606 4577
+ 605 4578
+ 599 4579
+ 595 4580
+ 593 4581
+ 613 4582
+ 738 760
+ 737 4584
+ 735 4585
+ 732 4586
+ 731 4587
+ 725 4588
+ 721 4589
+ 719 4590
+ 739 4591
= 4592 1
+ 613 4581
+ 593 4594
+ 739 4590
+ 719 4596
= 4597 810
= 4596 1
+ 613 4580
+ 595 4600
+ 739 4589
+ 721 4602
= 4603 817
= 4602 1
+ 613 4579
+ 599 4606
+ 739 4588
+ 725 4608
= 4609 831
= 4608 1
+ 613 4578
+ 605 4612
+ 739 4587
+ 731 4614
= 4615 852
= 4614 1
+ 613 4577
+ 606 4618
+ 739 4586
+ 732 4620
= 4621 859
= 4620 1
+ 613 4576
+ 609 4624
+ 739 4585
+ 735 4626
= 4627 880
= 4626 1
+ 613 4575
+ 611 4630
+ 739 4584
+ 737 4632
= 4633 894
+ 739 901
+ 738 908
= 4635 4636
+ 2200 1
+ 5 4638
= 2203 4639
all 4640
spec 34 613 218
spec 4641 612 4642
spec 4637 689 4643
refl 4631
law 4645
subst 4634 4630 691 4644 4646
+ 739 894
+ 737 908
= 4648 4649
spec 4641 611 4642
spec 4650 4575 4651
subst 4629 4631 692 4647 4652
refl 4625
law 4654
subst 4628 4624 692 4653 4655
+ 739 880
+ 735 908
= 4657 4658
spec 4641 609 4642
spec 4659 4576 4660
subst 4623 4625 4470 4656 4661
refl 4619
law 4663
subst 4622 4618 4470 4662 4664
+ 739 859
+ 732 908
= 4666 4667
spec 4641 606 4642
spec 4668 4577 4669
subst 4617 4619 4471 4665 4670
refl 4613
law 4672
subst 4616 4612 4471 4671 4673
+ 739 852
+ 731 908
= 4675 4676
spec 4641 605 4642
spec 4677 4578 4678
subst 4611 4613 4472 4674 4679
refl 4607
law 4681
subst 4610 4606 4472 4680 4682
+ 739 831
+ 725 908
= 4684 4685
spec 4641 599 4642
spec 4686 4579 4687
subst 4605 4607 4473 4683 4688
refl 4601
law 4690
subst 4604 4600 4473 4689 4691
+ 739 817
+ 721 908
= 4693 4694
spec 4641 595 4642
spec 4695 4580 4696
subst 4599 4601 4474 4692 4697
refl 4595
law 4699
subst 4598 4594 4474 4698 4700
+ 739 810
+ 719 908
= 4702 4703
spec 4641 593 4642
spec 4704 4581 4705
subst 4593 4595 4475 4701 4706
+ 4091 4114
+ 613 4708
+ 4117 4140
+ 739 4710
= 4711 908
= 4710 1
+ 623 684
+ 621 4714
+ 621 4715
+ 615 4716
+ 612 4717
+ 611 4718
+ 609 4719
+ 606 4720
+ 605 4721
+ 599 4722
+ 595 4723
+ 593 4724
+ 626 4725
+ 743 755
+ 741 4727
+ 741 4728
+ 634 4729
+ 738 4730
+ 737 4731
+ 735 4732
+ 732 4733
+ 731 4734
+ 725 4735
+ 721 4736
+ 719 4737
+ 637 4738
= 4739 1
+ 626 4724
+ 593 4741
+ 637 4737
+ 719 4743
= 4744 810
= 4743 1
+ 626 4723
+ 595 4747
+ 637 4736
+ 721 4749
= 4750 817
= 4749 1
+ 626 4722
+ 599 4753
+ 637 4735
+ 725 4755
= 4756 831
= 4755 1
+ 626 4721
+ 605 4759
+ 637 4734
+ 731 4761
= 4762 852
= 4761 1
+ 626 4720
+ 606 4765
+ 637 4733
+ 732 4767
= 4768 859
= 4767 1
+ 626 4719
+ 609 4771
+ 637 4732
+ 735 4773
= 4774 880
= 4773 1
+ 626 4718
+ 611 4777
+ 637 4731
+ 737 4779
= 4780 894
= 4779 1
+ 626 4717
+ 612 4783
+ 637 4730
+ 738 4785
= 4786 901
= 4785 1
+ 626 4716
+ 615 4789
+ 637 4729
+ 634 4791
= 4792 915
= 4791 1
+ 626 4715
+ 621 4795
+ 637 4728
+ 741 4797
= 4798 959
= 4797 1
+ 626 4714
+ 621 4801
+ 637 4727
+ 741 4803
= 4804 959
+ 637 1050
+ 743 1113
= 4806 4807
spec 1120 623 1121
spec 4808 684 4809
refl 4802
law 4811
subst 4805 4801 686 4810 4812
+ 637 959
+ 741 1113
= 4814 4815
spec 1120 621 1121
spec 4816 4714 4817
subst 4800 4802 687 4813 4818
refl 4796
law 4820
subst 4799 4795 687 4819 4821
spec 4816 4715 4817
subst 4794 4796 688 4822 4823
refl 4790
law 4825
subst 4793 4789 688 4824 4826
+ 637 915
+ 634 1113
= 4828 4829
spec 1120 615 1121
spec 4830 4716 4831
subst 4788 4790 689 4827 4832
refl 4784
law 4834
subst 4787 4783 689 4833 4835
+ 637 901
+ 738 1113
= 4837 4838
spec 1120 612 1121
spec 4839 4717 4840
subst 4782 4784 4575 4836 4841
refl 4778
law 4843
subst 4781 4777 4575 4842 4844
+ 637 894
+ 737 1113
= 4846 4847
spec 1120 611 1121
spec 4848 4718 4849
subst 4776 4778 4576 4845 4850
refl 4772
law 4852
subst 4775 4771 4576 4851 4853
+ 637 880
+ 735 1113
= 4855 4856
spec 1120 609 1121
spec 4857 4719 4858
subst 4770 4772 4577 4854 4859
refl 4766
law 4861
subst 4769 4765 4577 4860 4862
+ 637 859
+ 732 1113
= 4864 4865
spec 1120 606 1121
spec 4866 4720 4867
subst 4764 4766 4578 4863 4868
refl 4760
law 4870
subst 4763 4759 4578 4869 4871
+ 637 852
+ 731 1113
= 4873 4874
spec 1120 605 1121
spec 4875 4721 4876
subst 4758 4760 4579 4872 4877
refl 4754
law 4879
subst 4757 4753 4579 4878 4880
+ 637 831
+ 725 1113
= 4882 4883
spec 1120 599 1121
spec 4884 4722 4885
subst 4752 4754 4580 4881 4886
refl 4748
law 4888
subst 4751 4747 4580 4887 4889
+ 637 817
+ 721 1113
= 4891 4892
spec 1120 595 1121
spec 4893 4723 4894
subst 4746 4748 4581 4890 4895
refl 4742
law 4897
subst 4745 4741 4581 4896 4898
+ 637 810
+ 719 1113
= 4900 4901
spec 1120 593 1121
spec 4902 4724 4903
subst 4740 4742 4582 4899 4904
+ 4090 4114
+ 626 4906
+ 4116 4140
+ 637 4908
= 4909 1113
= 4908 1
+ 623 683
+ 621 4912
+ 621 4913
+ 615 4914
+ 612 4915
+ 611 4916
+ 609 4917
+ 606 4918
+ 605 4919
+ 599 4920
+ 595 4921
+ 593 4922
+ 628 4923
+ 743 754
+ 741 4925
+ 741 4926
+ 634 4927
+ 738 4928
+ 737 4929
+ 735 4930
+ 732 4931
+ 731 4932
+ 725 4933
+ 721 4934
+ 719 4935
+ 744 4936
= 4937 1
+ 628 4922
+ 593 4939
+ 744 4935
+ 719 4941
= 4942 810
= 4941 1
+ 628 4921
+ 595 4945
+ 744 4934
+ 721 4947
= 4948 817
= 4947 1
+ 628 4920
+ 599 4951
+ 744 4933
+ 725 4953
= 4954 831
= 4953 1
+ 628 4919
+ 605 4957
+ 744 4932
+ 731 4959
= 4960 852
= 4959 1
+ 628 4918
+ 606 4963
+ 744 4931
+ 732 4965
= 4966 859
= 4965 1
+ 628 4917
+ 609 4969
+ 744 4930
+ 735 4971
= 4972 880
= 4971 1
+ 628 4916
+ 611 4975
+ 744 4929
+ 737 4977
= 4978 894
= 4977 1
+ 628 4915
+ 612 4981
+ 744 4928
+ 738 4983
= 4984 901
= 4983 1
+ 628 4914
+ 615 4987
+ 744 4927
+ 634 4989
= 4990 915
= 4989 1
+ 628 4913
+ 621 4993
+ 744 4926
+ 741 4995
= 4996 959
= 4995 1
+ 628 4912
+ 621 4999
+ 744 4925
+ 741 5001
= 5002 959
+ 744 1050
+ 743 1199
= 5004 5005
spec 1207 623 1208
spec 5006 683 5007
refl 5000
law 5009
subst 5003 4999 4714 5008 5010
+ 744 959
+ 741 1199
= 5012 5013
spec 1207 621 1208
spec 5014 4912 5015
subst 4998 5000 4715 5011 5016
refl 4994
law 5018
subst 4997 4993 4715 5017 5019
spec 5014 4913 5015
subst 4992 4994 4716 5020 5021
refl 4988
law 5023
subst 4991 4987 4716 5022 5024
+ 744 915
+ 634 1199
= 5026 5027
spec 1207 615 1208
spec 5028 4914 5029
subst 4986 4988 4717 5025 5030
refl 4982
law 5032
subst 4985 4981 4717 5031 5033
+ 744 901
+ 738 1199
= 5035 5036
spec 1207 612 1208
spec 5037 4915 5038
subst 4980 4982 4718 5034 5039
refl 4976
law 5041
subst 4979 4975 4718 5040 5042
+ 744 894
+ 737 1199
= 5044 5045
spec 1207 611 1208
spec 5046 4916 5047
subst 4974 4976 4719 5043 5048
refl 4970
law 5050
subst 4973 4969 4719 5049 5051
+ 744 880
+ 735 1199
= 5053 5054
spec 1207 609 1208
spec 5055 4917 5056
subst 4968 4970 4720 5052 5057
refl 4964
law 5059
subst 4967 4963 4720 5058 5060
+ 744 859
+ 732 1199
= 5062 5063
spec 1207 606 1208
spec 5064 4918 5065
subst 4962 4964 4721 5061 5066
refl 4958
law 5068
subst 4961 4957 4721 5067 5069
+ 744 852
+ 731 1199
= 5071 5072
spec 1207 605 1208
spec 5073 4919 5074
subst 4956 4958 4722 5070 5075
refl 4952
law 5077
subst 4955 4951 4722 5076 5078
+ 744 831
+ 725 1199
= 5080 5081
spec 1207 599 1208
spec 5082 4920 5083
subst 4950 4952 4723 5079 5084
refl 4946
law 5086
subst 4949 4945 4723 5085 5087
+ 744 817
+ 721 1199
= 5089 5090
spec 1207 595 1208
spec 5091 4921 5092
subst 4944 4946 4724 5088 5093
refl 4940
law 5095
subst 4943 4939 4724 5094 5096
+ 744 810
+ 719 1199
= 5098 5099
spec 1207 593 1208
spec 5100 4922 5101
subst 4938 4940 4725 5097 5102
+ 679 4114
+ 628 5104
+ 750 4140
+ 744 5106
= 5107 1199
= 5106 1
+ 634 636
+ 631 5110
+ 631 5111
+ 630 5112
+ 623 5113
+ 621 5114
+ 621 5115
+ 615 5116
+ 612 5117
+ 611 5118
+ 609 5119
+ 606 5120
+ 605 5121
+ 599 5122
+ 595 5123
+ 593 5124
+ 636 5125
+ 749 594
+ 747 5127
+ 747 5128
+ 746 5129
+ 743 5130
+ 741 5131
+ 741 5132
+ 634 5133
+ 738 5134
+ 737 5135
+ 735 5136
+ 732 5137
+ 731 5138
+ 725 5139
+ 721 5140
+ 719 5141
+ 594 5142
= 5143 1
+ 636 5124
+ 593 5145
+ 594 5141
+ 719 5147
= 5148 810
= 5147 1
+ 636 5123
+ 595 5151
+ 594 5140
+ 721 5153
= 5154 817
= 5153 1
+ 636 5122
+ 599 5157
+ 594 5139
+ 725 5159
= 5160 831
= 5159 1
+ 636 5121
+ 605 5163
+ 594 5138
+ 731 5165
= 5166 852
= 5165 1
+ 636 5120
+ 606 5169
+ 594 5137
+ 732 5171
= 5172 859
= 5171 1
+ 636 5119
+ 609 5175
+ 594 5136
+ 735 5177
= 5178 880
= 5177 1
+ 636 5118
+ 611 5181
+ 594 5135
+ 737 5183
= 5184 894
= 5183 1
+ 636 5117
+ 612 5187
+ 594 5134
+ 738 5189
= 5190 901
= 5189 1
+ 636 5116
+ 615 5193
+ 594 5133
+ 634 5195
= 5196 915
= 5195 1
+ 636 5115
+ 621 5199
+ 594 5132
+ 741 5201
= 5202 959
= 5201 1
+ 636 5114
+ 621 5205
+ 594 5131
+ 741 5207
= 5208 959
= 5207 1
+ 636 5113
+ 623 5211
+ 594 5130
+ 743 5213
= 5214 1050
= 5213 1
+ 636 5112
+ 630 5217
+ 594 5129
+ 746 5219
= 5220 1308
= 5219 1
+ 636 5111
+ 631 5223
+ 594 5128
+ 747 5225
= 5226 1426
= 5225 1
+ 636 5110
+ 631 5229
+ 594 5127
+ 747 5231
= 5232 1426
+ 594 1658
+ 749 1832
= 5234 5235
spec 1839 634 1840
spec 5236 636 5237
refl 5230
law 5239
subst 5233 5229 680 5238 5240
+ 594 1426
+ 747 1832
= 5242 5243
spec 1839 631 1840
spec 5244 5110 5245
subst 5228 5230 681 5241 5246
refl 5224
law 5248
subst 5227 5223 681 5247 5249
spec 5244 5111 5245
subst 5222 5224 682 5250 5251
refl 5218
law 5253
subst 5221 5217 682 5252 5254
+ 594 1308
+ 746 1832
= 5256 5257
spec 1839 630 1840
spec 5258 5112 5259
subst 5216 5218 683 5255 5260
refl 5212
law 5262
subst 5215 5211 683 5261 5263
+ 594 1050
+ 743 1832
= 5265 5266
spec 1839 623 1840
spec 5267 5113 5268
subst 5210 5212 4912 5264 5269
refl 5206
law 5271
subst 5209 5205 4912 5270 5272
+ 594 959
+ 741 1832
= 5274 5275
spec 1839 621 1840
spec 5276 5114 5277
subst 5204 5206 4913 5273 5278
refl 5200
law 5280
subst 5203 5199 4913 5279 5281
spec 5276 5115 5277
subst 5198 5200 4914 5282 5283
refl 5194
law 5285
subst 5197 5193 4914 5284 5286
+ 594 915
+ 634 1832
= 5288 5289
spec 1839 615 1840
spec 5290 5116 5291
subst 5192 5194 4915 5287 5292
refl 5188
law 5294
subst 5191 5187 4915 5293 5295
+ 594 901
+ 738 1832
= 5297 5298
spec 1839 612 1840
spec 5299 5117 5300
subst 5186 5188 4916 5296 5301
refl 5182
law 5303
subst 5185 5181 4916 5302 5304
+ 594 894
+ 737 1832
= 5306 5307
spec 1839 611 1840
spec 5308 5118 5309
subst 5180 5182 4917 5305 5310
refl 5176
law 5312
subst 5179 5175 4917 5311 5313
+ 594 880
+ 735 1832
= 5315 5316
spec 1839 609 1840
spec 5317 5119 5318
subst 5174 5176 4918 5314 5319
refl 5170
law 5321
subst 5173 5169 4918 5320 5322
+ 594 859
+ 732 1832
= 5324 5325
spec 1839 606 1840
spec 5326 5120 5327
subst 5168 5170 4919 5323 5328
refl 5164
law 5330
subst 5167 5163 4919 5329 5331
+ 594 852
+ 731 1832
= 5333 5334
spec 1839 605 1840
spec 5335 5121 5336
subst 5162 5164 4920 5332 5337
refl 5158
law 5339
subst 5161 5157 4920 5338 5340
+ 594 831
+ 725 1832
= 5342 5343
spec 1839 599 1840
spec 5344 5122 5345
subst 5156 5158 4921 5341 5346
refl 5152
law 5348
subst 5155 5151 4921 5347 5349
+ 594 817
+ 721 1832
= 5351 5352
spec 1839 595 1840
spec 5353 5123 5354
subst 5150 5152 4922 5350 5355
refl 5146
law 5357
subst 5149 5145 4922 5356 5358
+ 594 810
+ 719 1832
= 5360 5361
spec 1839 593 1840
spec 5362 5124 5363
subst 5144 5146 4923 5359 5364
+ 636 4114
+ 636 5366
+ 594 4140
+ 594 5368
= 5369 1832
= 5368 1
+ 636 4113
+ 593 5372
+ 594 4139
+ 719 5374
= 5375 810
= 5374 1
+ 636 4112
+ 595 5378
+ 594 4138
+ 721 5380
= 5381 817
= 5380 1
+ 636 4111
+ 599 5384
+ 594 4137
+ 725 5386
= 5387 831
= 5386 1
+ 636 4110
+ 605 5390
+ 594 4136
+ 731 5392
= 5393 852
= 5392 1
+ 636 4109
+ 606 5396
+ 594 4135
+ 732 5398
= 5399 859
= 5398 1
+ 636 4108
+ 609 5402
+ 594 4134
+ 735 5404
= 5405 880
= 5404 1
+ 636 4107
+ 611 5408
+ 594 4133
+ 737 5410
= 5411 894
= 5410 1
+ 636 4106
+ 612 5414
+ 594 4132
+ 738 5416
= 5417 901
= 5416 1
+ 636 4105
+ 615 5420
+ 594 4131
+ 634 5422
= 5423 915
= 5422 1
+ 636 4104
+ 621 5426
+ 594 4130
+ 741 5428
= 5429 959
= 5428 1
+ 636 4103
+ 621 5432
+ 594 4129
+ 741 5434
= 5435 959
= 5434 1
+ 636 4102
+ 623 5438
+ 594 4128
+ 743 5440
= 5441 1050
= 5440 1
+ 636 4101
+ 630 5444
+ 594 4127
+ 746 5446
= 5447 1308
= 5446 1
+ 636 4100
+ 631 5450
+ 594 4126
+ 747 5452
= 5453 1426
= 5452 1
+ 636 634
+ 631 5456
+ 594 749
+ 747 5458
= 5459 1426
+ 1 594
= 1832 5461
spec 15 636 218
spec 5462 634 5463
refl 5457
law 5465
subst 5460 5456 5110 5464 5466
spec 5244 634 5245
subst 5455 5457 5111 5467 5468
refl 5451
law 5470
subst 5454 5450 5111 5469 5471
spec 5244 4100 5245
subst 5449 5451 5112 5472 5473
refl 5445
law 5475
subst 5448 5444 5112 5474 5476
spec 5258 4101 5259
subst 5443 5445 5113 5477 5478
refl 5439
law 5480
subst 5442 5438 5113 5479 5481
spec 5267 4102 5268
subst 5437 5439 5114 5482 5483
refl 5433
law 5485
subst 5436 5432 5114 5484 5486
spec 5276 4103 5277
subst 5431 5433 5115 5487 5488
refl 5427
law 5490
subst 5430 5426 5115 5489 5491
spec 5276 4104 5277
subst 5425 5427 5116 5492 5493
refl 5421
law 5495
subst 5424 5420 5116 5494 5496
spec 5290 4105 5291
subst 5419 5421 5117 5497 5498
refl 5415
law 5500
subst 5418 5414 5117 5499 5501
spec 5299 4106 5300
subst 5413 5415 5118 5502 5503
refl 5409
law 5505
subst 5412 5408 5118 5504 5506
spec 5308 4107 5309
subst 5407 5409 5119 5507 5508
refl 5403
law 5510
subst 5406 5402 5119 5509 5511
spec 5317 4108 5318
subst 5401 5403 5120 5512 5513
refl 5397
law 5515
subst 5400 5396 5120 5514 5516
spec 5326 4109 5327
subst 5395 5397 5121 5517 5518
refl 5391
law 5520
subst 5394 5390 5121 5519 5521
spec 5335 4110 5336
subst 5389 5391 5122 5522 5523
refl 5385
law 5525
subst 5388 5384 5122 5524 5526
spec 5344 4111 5345
subst 5383 5385 5123 5527 5528
refl 5379
law 5530
subst 5382 5378 5123 5529 5531
spec 5353 4112 5354
subst 5377 5379 5124 5532 5533
refl 5373
law 5535
subst 5376 5372 5124 5534 5536
spec 5362 4113 5363
subst 5371 5373 5125 5537 5538
refl 5367
law 5540
subst 5370 5366 5125 5539 5541
spec 2042 4114 2048
subst 5109 5367 5126 5542 5543
subst 5109 5126 4923 5365 5544
refl 5105
law 5546
subst 5108 5104 4923 5545 5547
+ 4116 1
+ 744 2040
= 5549 5550
spec 2116 679 2117
spec 5551 4114 5552
subst 4911 5105 4924 5548 5553
subst 4911 4924 4725 5103 5554
refl 4907
law 5556
subst 4910 4906 4725 5555 5557
+ 4117 1
+ 637 5549
= 5559 5560
spec 2131 4090 2132
spec 5561 4114 5562
subst 4713 4907 4726 5558 5563
subst 4713 4726 4582 4905 5564
refl 4709
law 5566
subst 4712 4708 4582 5565 5567
+ 4118 1
+ 739 5559
= 5569 5570
spec 2205 4091 2206
spec 5571 4114 5572
subst 4574 4709 4583 5568 5573
subst 4574 4583 4475 4707 5574
refl 4570
law 5576
subst 4573 4569 4475 5575 5577
+ 4119 1
+ 736 5569
= 5579 5580
spec 2256 4092 2257
spec 5581 4114 5582
subst 4469 4570 4476 5578 5583
subst 4469 4476 4386 4568 5584
refl 4465
law 5586
subst 4468 4464 4386 5585 5587
+ 4120 1
+ 734 5579
= 5589 5590
spec 2290 4093 2291
spec 5591 4114 5592
subst 4381 4465 4387 5588 5593
subst 4381 4387 4298 4463 5594
refl 4377
law 5596
subst 4380 4376 4298 5595 5597
+ 4121 1
+ 733 5589
= 5599 5600
spec 2307 4094 2308
spec 5601 4114 5602
subst 4293 4377 4299 5598 5603
subst 4293 4299 4242 4375 5604
refl 4289
law 5606
subst 4292 4288 4242 5605 5607
+ 4122 1
+ 729 5599
= 5609 5610
spec 2355 4095 2356
spec 5611 4114 5612
subst 4239 4289 4243 5608 5613
subst 4239 4243 4188 4287 5614
refl 4235
law 5616
subst 4238 4234 4188 5615 5617
+ 4123 1
+ 727 5609
= 5619 5620
spec 2371 4096 2372
spec 5621 4114 5622
subst 4185 4235 4189 5618 5623
subst 4185 4189 4150 4233 5624
refl 4181
law 5626
subst 4184 4180 4150 5625 5627
+ 4124 1
+ 723 5619
= 5629 5630
spec 2403 4097 2404
spec 5631 4114 5632
subst 4148 4181 4151 5628 5633
subst 4148 4151 704 4179 5634
refl 4144
law 5636
subst 4147 4143 704 5635 5637
+ 4125 1
+ 613 5629
= 5639 5640
spec 2450 4098 2451
spec 5641 4114 5642
subst 4142 4144 705 5638 5643
+ 4099 214
+ 4125 315
= 5646 5639
= 315 1
+ 631 631
+ 623 5649
+ 615 5650
+ 612 5651
+ 606 5652
+ 599 5653
+ 595 5654
+ 630 634
+ 621 5656
+ 621 5657
+ 611 5658
+ 609 5659
+ 605 5660
+ 593 5661
+ 5655 5662
+ 747 747
+ 743 5664
+ 634 5665
+ 738 5666
+ 732 5667
+ 725 5668
+ 721 5669
+ 746 749
+ 741 5671
+ 741 5672
+ 737 5673
+ 735 5674
+ 731 5675
+ 719 5676
+ 5670 5677
= 5678 1
+ 593 4112
+ 595 5680
+ 721 810
+ 719 817
= 5682 5683
+ 2414 1
+ 5 5685
= 2417 5686
all 5687
spec 34 595 218
spec 5688 593 5689
spec 5684 4112 5690
+ 5654 5662
+ 595 5692
+ 5669 5677
+ 721 5694
= 5695 817
= 5694 1
+ 593 4111
+ 599 5698
+ 725 810
+ 719 831
= 5700 5701
+ 2382 1
+ 5 5703
= 2385 5704
all 5705
spec 34 599 218
spec 5706 593 5707
spec 5702 4111 5708
+ 5653 5662
+ 599 5710
+ 5668 5677
+ 725 5712
= 5713 831
= 5712 1
+ 605 4109
+ 593 5716
+ 606 5717
+ 731 4135
+ 719 5719
+ 732 5720
= 5721 1
+ 606 5716
+ 593 5723
+ 732 5719
+ 719 5725
= 5726 810
+ 732 852
+ 731 859
= 5728 5729
+ 2318 1
+ 5 5731
= 2321 5732
all 5733
spec 34 606 218
spec 5734 605 5735
spec 5730 4109 5736
refl 5724
law 5738
subst 5727 5723 4111 5737 5739
+ 732 810
+ 719 859
= 5741 5742
spec 5734 593 5735
spec 5743 5716 5744
subst 5722 5724 5698 5740 5745
+ 5652 5662
+ 606 5747
+ 5667 5677
+ 732 5749
= 5750 859
= 5749 1
+ 611 4106
+ 609 5753
+ 605 5754
+ 593 5755
+ 612 5756
+ 737 4132
+ 735 5758
+ 731 5759
+ 719 5760
+ 738 5761
= 5762 1
+ 612 5755
+ 593 5764
+ 738 5760
+ 719 5766
= 5767 810
= 5766 1
+ 612 5754
+ 605 5770
+ 738 5759
+ 731 5772
= 5773 852
= 5772 1
+ 612 5753
+ 609 5776
+ 738 5758
+ 735 5778
= 5779 880
+ 738 894
+ 737 901
= 5781 5782
+ 2217 1
+ 5 5784
= 2220 5785
all 5786
spec 34 612 218
spec 5787 611 5788
spec 5783 4106 5789
refl 5777
law 5791
subst 5780 5776 4108 5790 5792
+ 738 880
+ 735 901
= 5794 5795
spec 5787 609 5788
spec 5796 5753 5797
subst 5775 5777 4109 5793 5798
refl 5771
law 5800
subst 5774 5770 4109 5799 5801
+ 738 852
+ 731 901
= 5803 5804
spec 5787 605 5788
spec 5805 5754 5806
subst 5769 5771 5716 5802 5807
refl 5765
law 5809
subst 5768 5764 5716 5808 5810
+ 738 810
+ 719 901
= 5812 5813
spec 5787 593 5788
spec 5814 5755 5815
subst 5763 5765 5717 5811 5816
+ 5651 5662
+ 612 5818
+ 5666 5677
+ 738 5820
= 5821 901
= 5820 1
+ 611 4105
+ 609 5824
+ 605 5825
+ 593 5826
+ 615 5827
+ 737 4131
+ 735 5829
+ 731 5830
+ 719 5831
+ 634 5832
= 5833 1
+ 615 5826
+ 593 5835
+ 634 5831
+ 719 5837
= 5838 810
= 5837 1
+ 615 5825
+ 605 5841
+ 634 5830
+ 731 5843
= 5844 852
= 5843 1
+ 615 5824
+ 609 5847
+ 634 5829
+ 735 5849
= 5850 880
+ 634 894
+ 737 915
= 5852 5853
+ 5 1658
= 2185 5855
all 5856
spec 34 615 218
spec 5857 611 5858
spec 5854 4105 5859
refl 5848
law 5861
subst 5851 5847 5753 5860 5862
+ 634 880
+ 735 915
= 5864 5865
spec 5857 609 5858
spec 5866 5824 5867
subst 5846 5848 5754 5863 5868
refl 5842
law 5870
subst 5845 5841 5754 5869 5871
+ 634 852
+ 731 915
= 5873 5874
spec 5857 605 5858
spec 5875 5825 5876
subst 5840 5842 5755 5872 5877
refl 5836
law 5879
subst 5839 5835 5755 5878 5880
+ 634 810
+ 719 915
= 5882 5883
spec 5857 593 5858
spec 5884 5826 5885
subst 5834 5836 5756 5881 5886
+ 5650 5662
+ 615 5888
+ 5665 5677
+ 634 5890
= 5891 915
= 5890 1
+ 621 4102
+ 621 5894
+ 611 5895
+ 609 5896
+ 605 5897
+ 593 5898
+ 623 5899
+ 741 4128
+ 741 5901
+ 737 5902
+ 735 5903
+ 731 5904
+ 719 5905
+ 743 5906
= 5907 1
+ 623 5898
+ 593 5909
+ 743 5905
+ 719 5911
= 5912 810
= 5911 1
+ 623 5897
+ 605 5915
+ 743 5904
+ 731 5917
= 5918 852
= 5917 1
+ 623 5896
+ 609 5921
+ 743 5903
+ 735 5923
= 5924 880
= 5923 1
+ 623 5895
+ 611 5927
+ 743 5902
+ 737 5929
= 5930 894
= 5929 1
+ 623 5894
+ 621 5933
+ 743 5901
+ 741 5935
= 5936 959
+ 743 959
+ 741 1050
= 5938 5939
spec 1059 621 1060
spec 5940 4102 5941
refl 5934
law 5943
subst 5937 5933 4104 5942 5944
spec 5940 5894 5941
subst 5932 5934 4105 5945 5946
refl 5928
law 5948
subst 5931 5927 4105 5947 5949
+ 743 894
+ 737 1050
= 5951 5952
spec 1059 611 1060
spec 5953 5895 5954
subst 5926 5928 5824 5950 5955
refl 5922
law 5957
subst 5925 5921 5824 5956 5958
+ 743 880
+ 735 1050
= 5960 5961
spec 1059 609 1060
spec 5962 5896 5963
subst 5920 5922 5825 5959 5964
refl 5916
law 5966
subst 5919 5915 5825 5965 5967
+ 743 852
+ 731 1050
= 5969 5970
spec 1059 605 1060
spec 5971 5897 5972
subst 5914 5916 5826 5968 5973
refl 5910
law 5975
subst 5913 5909 5826 5974 5976
+ 743 810
+ 719 1050
= 5978 5979
spec 1059 593 1060
spec 5980 5898 5981
subst 5908 5910 5827 5977 5982
+ 5649 5662
+ 623 5984
+ 5664 5677
+ 743 5986
= 5987 1050
= 5986 1
+ 630 4100
+ 621 5990
+ 621 5991
+ 611 5992
+ 609 5993
+ 605 5994
+ 593 5995
+ 631 5996
+ 746 4126
+ 741 5998
+ 741 5999
+ 737 6000
+ 735 6001
+ 731 6002
+ 719 6003
+ 747 6004
= 6005 1
+ 631 5995
+ 593 6007
+ 747 6003
+ 719 6009
= 6010 810
= 6009 1
+ 631 5994
+ 605 6013
+ 747 6002
+ 731 6015
= 6016 852
= 6015 1
+ 631 5993
+ 609 6019
+ 747 6001
+ 735 6021
= 6022 880
= 6021 1
+ 631 5992
+ 611 6025
+ 747 6000
+ 737 6027
= 6028 894
= 6027 1
+ 631 5991
+ 621 6031
+ 747 5999
+ 741 6033
= 6034 959
= 6033 1
+ 631 5990
+ 621 6037
+ 747 5998
+ 741 6039
= 6040 959
+ 747 1308
+ 746 1426
= 6042 6043
spec 1434 630 1435
spec 6044 4100 6045
refl 6038
law 6047
subst 6041 6037 4102 6046 6048
+ 747 959
+ 741 1426
= 6050 6051
spec 1434 621 1435
spec 6052 5990 6053
subst 6036 6038 5894 6049 6054
refl 6032
law 6056
subst 6035 6031 5894 6055 6057
spec 6052 5991 6053
subst 6030 6032 5895 6058 6059
refl 6026
law 6061
subst 6029 6025 5895 6060 6062
+ 747 894
+ 737 1426
= 6064 6065
spec 1434 611 1435
spec 6066 5992 6067
subst 6024 6026 5896 6063 6068
refl 6020
law 6070
subst 6023 6019 5896 6069 6071
+ 747 880
+ 735 1426
= 6073 6074
spec 1434 609 1435
spec 6075 5993 6076
subst 6018 6020 5897 6072 6077
refl 6014
law 6079
subst 6017 6013 5897 6078 6080
+ 747 852
+ 731 1426
= 6082 6083
spec 1434 605 1435
spec 6084 5994 6085
subst 6012 6014 5898 6081 6086
refl 6008
law 6088
subst 6011 6007 5898 6087 6089
+ 747 810
+ 719 1426
= 6091 6092
spec 1434 593 1435
spec 6093 5995 6094
subst 6006 6008 5899 6090 6095
+ 631 5662
+ 631 6097
+ 747 5677
+ 747 6099
= 6100 1426
= 6099 1
+ 631 5661
+ 593 6103
+ 747 5676
+ 719 6105
= 6106 810
= 6105 1
+ 631 5660
+ 605 6109
+ 747 5675
+ 731 6111
= 6112 852
= 6111 1
+ 631 5659
+ 609 6115
+ 747 5674
+ 735 6117
= 6118 880
= 6117 1
+ 631 5658
+ 611 6121
+ 747 5673
+ 737 6123
= 6124 894
= 6123 1
+ 631 5657
+ 621 6127
+ 747 5672
+ 741 6129
= 6130 959
= 6129 1
+ 631 5656
+ 621 6133
+ 747 5671
+ 741 6135
= 6136 959
spec 6044 634 6045
refl 6134
law 6139
subst 6137 6133 5990 6138 6140
spec 6052 5656 6053
subst 6132 6134 5991 6141 6142
refl 6128
law 6144
subst 6131 6127 5991 6143 6145
spec 6052 5657 6053
subst 6126 6128 5992 6146 6147
refl 6122
law 6149
subst 6125 6121 5992 6148 6150
spec 6066 5658 6067
subst 6120 6122 5993 6151 6152
refl 6116
law 6154
subst 6119 6115 5993 6153 6155
spec 6075 5659 6076
subst 6114 6116 5994 6156 6157
refl 6110
law 6159
subst 6113 6109 5994 6158 6160
spec 6084 5660 6085
subst 6108 6110 5995 6161 6162
refl 6104
law 6164
subst 6107 6103 5995 6163 6165
spec 6093 5661 6094
subst 6102 6104 5996 6166 6167
refl 6098
law 6169
subst 6101 6097 5996 6168 6170
+ 5664 1
+ 747 1426
= 6172 6173
spec 2076 631 2077
spec 6174 5662 6175
subst 5989 6098 5997 6171 6176
subst 5989 5997 5899 6096 6177
refl 5985
law 6179
subst 5988 5984 5899 6178 6180
+ 5665 1
+ 743 6172
= 6182 6183
spec 2146 5649 2147
spec 6184 5662 6185
subst 5893 5985 5900 6181 6186
subst 5893 5900 5827 5983 6187
refl 5889
law 6189
subst 5892 5888 5827 6188 6190
+ 5666 1
+ 634 6182
= 6192 6193
spec 2187 5650 2188
spec 6194 5662 6195
subst 5823 5889 5828 6191 6196
subst 5823 5828 5756 5887 6197
refl 5819
law 6199
subst 5822 5818 5756 6198 6200
+ 5667 1
+ 738 6192
= 6202 6203
spec 2222 5651 2223
spec 6204 5662 6205
subst 5752 5819 5757 6201 6206
subst 5752 5757 5717 5817 6207
refl 5748
law 6209
subst 5751 5747 5717 6208 6210
+ 5668 1
+ 732 6202
= 6212 6213
spec 2323 5652 2324
spec 6214 5662 6215
subst 5715 5748 5718 6211 6216
subst 5715 5718 5698 5746 6217
refl 5711
law 6219
subst 5714 5710 5698 6218 6220
+ 5669 1
+ 725 6212
= 6222 6223
spec 2387 5653 2388
spec 6224 5662 6225
subst 5697 5711 5699 6221 6226
subst 5697 5699 5680 5709 6227
refl 5693
law 6229
subst 5696 5692 5680 6228 6230
+ 5670 1
+ 721 6222
= 6232 6233
spec 2419 5654 2420
spec 6234 5662 6235
subst 5679 5693 5681 6231 6236
subst 5679 5681 4114 5691 6237
+ 5655 213
+ 5670 314
= 6240 6232
= 314 1
* 1 275
* 1 354
* 5 262
* 5 293
* 17 226
* 82 223
* 82 222
+ 6248 6249
+ 6247 6250
+ 6247 6251
+ 6246 6252
+ 6245 6253
+ 6244 6254
+ 6243 6255
* 145 6256
* 5 354
* 5 430
* 17 341
* 82 293
* 81 222
* 81 220
+ 6262 6263
+ 6261 6264
+ 6261 6265
+ 627 6266
+ 6260 6267
+ 6259 6268
+ 6258 6269
* 253 6270
= 6271 1
* 145 6243
* 145 6255
+ 6273 6274
* 253 6258
* 253 6269
+ 6276 6277
= 6278 1
+ 593 6274
+ 719 6277
= 6281 810
= 6277 1
* 145 6244
* 145 6254
+ 6284 6285
* 253 6259
* 253 6268
+ 6287 6288
= 6289 1
+ 605 6285
+ 731 6288
= 6292 852
= 6288 1
* 145 6245
* 145 6253
+ 6295 6296
* 253 6260
* 253 6267
+ 6298 6299
= 6300 1
+ 609 6296
+ 735 6299
= 6303 880
= 6299 1
* 145 6246
* 145 6252
+ 6306 6307
* 253 627
* 253 6266
+ 6309 6310
= 6311 1
+ 611 6307
+ 737 6310
= 6314 894
= 6310 1
* 145 6247
* 145 6251
+ 6317 6318
* 253 6261
* 253 6265
+ 6320 6321
= 6322 1
+ 621 6318
+ 741 6321
= 6325 959
= 6321 1
* 145 6250
+ 6317 6328
* 253 6264
+ 6320 6330
= 6331 1
+ 621 6328
+ 741 6330
= 6334 959
= 6330 1
* 145 6248
* 145 6249
+ 6337 6338
* 253 6262
* 253 6263
+ 6340 6341
= 6342 1
+ 630 6338
+ 746 6341
= 6345 1308
= 6341 1
* 82 3482
* 81 3485
= 6349 99
refl 6348
law 6351
subst 6350 3482 624 3536 6352
* 350 222
* 426 1
* 81 3449
= 6355 6356
* 98 1
* 79 50
= 6358 6359
all 6360
spec 77 82 218
spec 6361 145 6362
spec 6357 222 6363
* 145 82
* 6365 222
* 253 81
* 6367 220
* 1 220
= 6368 6369
spec 3497 82 3498
refl 6366
law 6372
subst 6370 6365 350 6371 6373
= 1 6368
* 6367 1
* 253 99
= 6376 6377
spec 3529 82 3530
spec 6378 222 6379
subst 6375 6366 6338 6380 6373
subst 6347 6366 6354 6374 6381
subst 6347 6354 6348 6364 6382
subst 6347 6348 634 6353 6383
refl 6344
law 6385
subst 6346 6338 634 6384 6386
+ 1 6341
= 6342 6388
= 6340 1
* 82 3481
* 81 3484
= 6392 99
refl 6391
law 6394
subst 6393 3481 616 3573 6395
* 350 223
spec 6357 223 6363
* 6365 223
* 6367 222
* 1 222
= 6400 6401
refl 6399
law 6403
subst 6402 6365 350 6371 6404
= 1 6400
spec 6378 223 6379
subst 6406 6399 6337 6407 6404
subst 6390 6399 6397 6405 6408
subst 6390 6397 6391 6398 6409
subst 6390 6391 630 6396 6410
refl 6339
law 6412
subst 6389 6337 630 6411 6413
subst 6343 6344 5656 6387 6414
+ 6262 1
* 253 6416
+ 6340 3449
= 6417 6418
spec 3586 6248 3587
spec 6419 6249 6420
subst 6336 6339 5656 6415 6421
refl 6333
law 6423
subst 6335 6328 5656 6422 6424
+ 1 6330
= 6331 6426
= 6320 1
* 17 3924
* 82 3926
= 6430 101
refl 6429
law 6432
subst 6431 3924 620 3952 6433
* 356 226
* 432 1
* 82 3449
= 6436 6437
* 104 1
* 81 50
= 6439 6440
all 6441
spec 77 17 218
spec 6442 145 6443
spec 6438 226 6444
* 145 17
* 6446 226
* 253 82
* 6448 293
* 1 293
= 6449 6450
spec 3497 17 3498
refl 6447
law 6453
subst 6451 6446 356 6452 6454
= 1 6449
* 6448 1
* 253 101
= 6457 6458
spec 3529 17 3530
spec 6459 226 6460
subst 6456 6447 6317 6461 6454
subst 6428 6447 6435 6455 6462
subst 6428 6435 6429 6445 6463
subst 6428 6429 621 6434 6464
refl 6329
law 6466
subst 6427 6317 621 6465 6467
subst 6332 6333 5657 6425 6468
+ 6261 1
* 253 6470
+ 6320 3449
= 6471 6472
spec 3586 6247 3587
spec 6473 6250 6474
subst 6327 6329 5657 6469 6475
refl 6324
law 6477
subst 6326 6318 5657 6476 6478
+ 1 6321
= 6322 6480
refl 6319
law 6482
subst 6481 6317 621 6465 6483
subst 6323 6324 5658 6479 6484
spec 6473 6251 6474
subst 6316 6319 5658 6485 6486
refl 6313
law 6488
subst 6315 6307 5658 6487 6489
+ 1 6310
= 6311 6491
= 6309 1
* 5 3378
* 253 233
* 17 6495
= 6496 61
= 6495 1
* 253 118
* 120 6499
= 6500 3459
spec 3497 120 3498
refl 3388
law 6503
subst 6501 3387 417 6502 6504
* 330 120
spec 3506 120 3513
* 3493 118
= 6508 178
refl 3413
law 6510
subst 6509 3412 330 3499 6511
= 1 6508
spec 3524 120 3531
subst 6513 3413 3378 6514 6511
subst 6498 3413 6506 6512 6515
subst 6498 6506 3388 6507 6516
subst 6498 3388 600 6505 6517
refl 6494
law 6519
subst 6497 3378 600 6518 6520
* 5 145
* 6522 293
* 17 253
* 6524 1
* 17 3449
= 6525 6526
* 107 1
* 82 50
= 6528 6529
all 6530
spec 77 5 218
spec 6531 145 6532
spec 6527 293 6533
* 145 5
* 6535 293
* 253 17
* 6537 233
* 1 233
= 6538 6539
spec 3497 5 3498
refl 6536
law 6542
subst 6540 6535 6522 6541 6543
= 1 6538
* 6537 1
* 253 61
= 6546 6547
spec 3529 5 3530
spec 6548 293 6549
subst 6545 6536 6306 6550 6543
subst 6493 6536 6523 6544 6551
subst 6493 6523 6494 6534 6552
subst 6493 6494 611 6521 6553
refl 6308
law 6555
subst 6492 6306 611 6554 6556
subst 6312 6313 5659 6490 6557
+ 627 1
* 253 6559
+ 6309 3449
= 6560 6561
spec 3586 6246 3587
spec 6562 6252 6563
subst 6305 6308 5659 6558 6564
refl 6302
law 6566
subst 6304 6296 5659 6565 6567
+ 1 6299
= 6300 6569
= 6298 1
* 145 262
* 5 6572
* 253 341
* 17 6574
= 6575 61
= 6574 1
* 145 118
* 81 6578
* 253 150
* 79 6580
= 6581 105
spec 3497 118 3498
refl 6579
law 6584
subst 6582 6578 503 6583 6585
* 340 118
spec 3555 118 3556
* 3543 118
* 3545 150
= 6590 3613
refl 6589
law 6592
subst 6591 3543 340 3548 6593
= 1 6590
spec 3567 118 3568
subst 6595 6589 6572 6596 6593
subst 6577 6589 6587 6594 6597
subst 6577 6587 6579 6588 6598
subst 6577 6579 596 6586 6599
refl 6573
law 6601
subst 6576 6572 596 6600 6602
* 6522 262
spec 6527 262 6533
* 6535 262
* 6537 341
* 1 341
= 6607 6608
refl 6606
law 6610
subst 6609 6535 6522 6541 6611
= 1 6607
spec 6548 262 6549
subst 6613 6606 6295 6614 6611
subst 6571 6606 6604 6612 6615
subst 6571 6604 6573 6605 6616
subst 6571 6573 609 6603 6617
refl 6297
law 6619
subst 6570 6295 609 6618 6620
subst 6301 6302 5660 6568 6621
+ 6260 1
* 253 6623
+ 6298 3449
= 6624 6625
spec 3586 6245 3587
spec 6626 6253 6627
subst 6294 6297 5660 6622 6628
refl 6291
law 6630
subst 6293 6285 5660 6629 6631
+ 1 6288
= 6289 6633
= 6287 1
* 145 354
* 1 6636
* 253 430
* 5 6638
= 6639 50
= 6638 1
* 79 6578
* 120 6580
= 6643 3459
refl 6642
law 6645
subst 6644 6578 503 6583 6646
* 330 118
spec 3506 118 3513
* 3412 118
* 3493 150
= 6651 3613
refl 6650
law 6653
subst 6652 3412 330 3499 6654
= 1 6651
spec 3524 118 3531
subst 6656 6650 6636 6657 6654
subst 6641 6650 6648 6655 6658
subst 6641 6648 6642 6649 6659
subst 6641 6642 604 6647 6660
refl 6637
law 6662
subst 6640 6636 604 6661 6663
* 3391 354
* 5 253
* 6666 1
* 5 3449
= 6667 6668
spec 77 1 218
spec 76 145 6670
spec 6669 354 6671
* 3390 354
* 3423 430
* 1 430
= 6674 6675
spec 3497 1 3498
refl 6673
law 6678
subst 6676 3390 3391 6677 6679
= 1 6674
spec 3529 1 3530
spec 3426 354 6682
subst 6681 6673 6284 6683 6679
subst 6635 6673 6665 6680 6684
subst 6635 6665 6637 6672 6685
subst 6635 6637 605 6664 6686
refl 6286
law 6688
subst 6634 6284 605 6687 6689
subst 6290 6291 5661 6632 6690
+ 6259 1
* 253 6692
+ 6287 3449
= 6693 6694
spec 3586 6244 3587
spec 6695 6254 6696
subst 6283 6286 5661 6691 6697
refl 6280
law 6699
subst 6282 6274 5661 6698 6700
+ 1 6277
= 6278 6702
= 6276 1
* 145 275
* 1 6705
* 253 354
* 5 6707
= 6708 50
= 6707 1
* 81 3387
* 79 6499
= 6712 105
refl 6711
law 6714
subst 6713 3387 417 6502 6715
* 340 120
spec 3555 120 3556
* 3543 120
* 3545 118
= 6720 178
refl 6719
law 6722
subst 6721 3543 340 3548 6723
= 1 6720
spec 3567 120 3568
subst 6725 6719 6705 6726 6723
subst 6710 6719 6717 6724 6727
subst 6710 6717 6711 6718 6728
subst 6710 6711 592 6716 6729
refl 6706
law 6731
subst 6709 6705 592 6730 6732
* 3391 275
spec 6669 275 6671
* 3390 275
* 3423 354
= 6737 6244
refl 6736
law 6739
subst 6738 3390 3391 6677 6740
= 1 6737
spec 3426 275 6682
subst 6742 6736 6273 6743 6740
subst 6704 6736 6734 6741 6744
subst 6704 6734 6706 6735 6745
subst 6704 6706 593 6733 6746
refl 6275
law 6748
subst 6703 6273 593 6747 6749
subst 6279 6280 5662 6701 6750
+ 6258 1
* 253 6752
+ 6276 3449
= 6753 6754
spec 3586 6243 3587
spec 6755 6255 6756
subst 6272 6275 5662 6751 6757
= 314 3449
= 285 1
+ 6247 6249
+ 6246 6761
+ 6244 6762
+ 6247 6248
+ 6245 6764
+ 6243 6765
+ 6763 6766
+ 6261 6263
+ 627 6768
+ 6259 6769
+ 6261 6262
+ 6260 6771
+ 6258 6772
+ 6770 6773
= 6774 1
+ 6243 6254
+ 6244 6776
+ 6259 6752
+ 6258 6692
= 6778 6779
* 17 503
+ 6781 8
+ 6781 1
+ 5 6783
= 6782 6784
all 6785
spec 34 6244 218
spec 6786 6243 6787
spec 6780 6254 6788
+ 6762 6766
+ 6244 6790
+ 6769 6773
+ 6259 6792
= 6793 6692
= 6792 1
+ 6245 6252
+ 6243 6796
+ 6246 6797
+ 6260 6266
+ 6258 6799
+ 627 6800
= 6801 1
+ 6246 6796
+ 6243 6803
+ 627 6799
+ 6258 6805
= 6806 6752
+ 627 6623
+ 6260 6559
= 6808 6809
+ 780 8
+ 5 1196
= 6811 6812
all 6813
spec 34 6246 218
spec 6814 6245 6815
spec 6810 6252 6816
refl 6804
law 6818
subst 6807 6803 6254 6817 6819
+ 627 6752
+ 6258 6559
= 6821 6822
spec 6814 6243 6815
spec 6823 6796 6824
subst 6802 6804 6776 6820 6825
+ 6761 6766
+ 6246 6827
+ 6768 6773
+ 627 6829
= 6830 6559
= 6829 1
+ 6245 6251
+ 6243 6833
+ 6247 6834
+ 6260 6265
+ 6258 6836
+ 6261 6837
= 6838 1
+ 6247 6833
+ 6243 6840
+ 6261 6836
+ 6258 6842
= 6843 6752
+ 6261 6623
+ 6260 6470
= 6845 6846
* 81 233
+ 6848 8
+ 6848 1
+ 5 6850
= 6849 6851
all 6852
spec 34 6247 218
spec 6853 6245 6854
spec 6847 6251 6855
refl 6841
law 6857
subst 6844 6840 6796 6856 6858
+ 6261 6752
+ 6258 6470
= 6860 6861
spec 6853 6243 6854
spec 6862 6833 6863
subst 6839 6841 6797 6859 6864
+ 6249 6766
+ 6247 6866
+ 6263 6773
+ 6261 6868
= 6869 6470
= 6868 1
+ 6249 6765
+ 6243 6872
+ 6263 6772
+ 6258 6874
= 6875 6752
= 6874 1
+ 6249 6764
+ 6245 6878
+ 6263 6771
+ 6260 6880
= 6881 6623
= 6880 1
+ 6249 6248
+ 6247 6884
+ 6263 6262
+ 6261 6886
= 6887 6470
+ 6263 1
+ 1 6263
= 6889 6890
spec 15 6249 218
spec 6891 6248 6892
refl 6885
law 6894
subst 6888 6884 6250 6893 6895
+ 6263 6470
+ 6261 6889
= 6897 6898
* 79 219
+ 6900 8
+ 6900 1
+ 5 6902
= 6901 6903
all 6904
spec 34 6249 218
spec 6905 6247 6906
spec 6899 6248 6907
subst 6883 6885 6251 6896 6908
refl 6879
law 6910
subst 6882 6878 6251 6909 6911
+ 6263 6623
+ 6260 6889
= 6913 6914
spec 6905 6245 6906
spec 6915 6764 6916
subst 6877 6879 6833 6912 6917
refl 6873
law 6919
subst 6876 6872 6833 6918 6920
+ 6263 6752
+ 6258 6889
= 6922 6923
spec 6905 6243 6906
spec 6924 6765 6925
subst 6871 6873 6834 6921 6926
refl 6867
law 6928
subst 6870 6866 6834 6927 6929
+ 6768 1
= 6931 6898
+ 6848 5
+ 6933 1
= 6934 6849
all 6935
spec 23 6247 218
spec 6936 6249 6937
spec 6932 6766 6938
subst 6832 6867 6835 6930 6939
subst 6832 6835 6797 6865 6940
refl 6828
law 6942
subst 6831 6827 6797 6941 6943
+ 6769 1
+ 627 6931
= 6945 6946
+ 780 5
+ 6948 1
= 6949 6811
all 6950
spec 23 6246 218
spec 6951 6761 6952
spec 6947 6766 6953
subst 6795 6828 6798 6944 6954
subst 6795 6798 6776 6826 6955
refl 6791
law 6957
subst 6794 6790 6776 6956 6958
+ 6770 1
+ 6259 6945
= 6960 6961
+ 6781 5
+ 6963 1
= 6964 6782
all 6965
spec 23 6244 218
spec 6966 6762 6967
spec 6962 6766 6968
subst 6775 6791 6777 6959 6969
subst 6775 6777 6256 6789 6970
+ 6763 203
+ 6770 284
= 6973 6960
= 284 1
+ 168 167
+ 170 6976
+ 171 6977
* 6978 81
+ 159 226
+ 271 6980
+ 170 6981
* 6982 79
= 6983 1
* 171 81
* 6977 81
+ 6985 6986
* 170 79
* 6981 79
+ 6988 6989
= 6990 1
+ 6243 6986
+ 6258 6989
= 6993 6752
= 6989 1
* 170 81
* 6976 81
+ 6996 6997
* 271 79
* 6980 79
+ 6999 7000
= 7001 1
+ 6245 6997
+ 6260 7000
= 7004 6623
= 7000 1
* 168 81
* 167 81
+ 7007 7008
* 159 79
* 226 79
+ 7010 7011
= 7012 1
+ 6247 7008
+ 6261 7011
= 7015 6470
* 226 1
* 81 105
= 7017 7018
spec 6361 81 6362
spec 7019 81 7020
refl 7014
law 7022
subst 7016 7008 6248 7021 7023
+ 1 7011
= 7012 7025
= 7010 1
* 17 227
* 82 294
= 7029 101
refl 7028
law 7031
subst 7030 227 226 3462 7032
* 159 1
* 82 3459
= 7034 7035
spec 6442 79 6443
spec 7036 81 7037
subst 7027 7028 6247 7033 7038
refl 7009
law 7040
subst 7026 7007 6247 7039 7041
subst 7013 7014 6764 7024 7042
* 6980 1
+ 7034 7017
= 7044 7045
+ 262 5
* 7047 1
* 262 1
+ 7049 50
= 7048 7050
all 7051
spec 71 168 218
spec 7052 167 7053
spec 7046 81 7054
subst 7006 7009 6764 7043 7055
refl 7003
law 7057
subst 7005 6997 6764 7056 7058
+ 1 7000
= 7001 7060
= 6999 1
* 118 81
* 5 7063
* 17 3385
= 7065 61
spec 3614 81 3615
refl 7064
law 7068
subst 7066 7063 262 7067 7069
* 271 1
* 17 3612
= 7071 7072
spec 6531 118 6532
spec 7073 81 7074
subst 7062 7064 6245 7070 7075
refl 6998
law 7077
subst 7061 6996 6245 7076 7078
subst 7002 7003 6765 7059 7079
* 6981 1
+ 7071 7044
= 7081 7082
+ 350 5
* 7084 1
* 350 1
+ 7086 50
= 7085 7087
all 7088
spec 71 170 218
spec 7089 6976 7090
spec 7083 81 7091
subst 6995 6998 6765 7080 7092
refl 6992
law 7094
subst 6994 6986 6765 7093 7095
+ 1 6989
= 6990 7097
= 6988 1
* 120 81
* 1 7100
* 118 79
* 5 7102
= 7103 50
* 118 1
= 7105 178
spec 57 120 218
spec 7106 81 7107
refl 7101
law 7109
subst 7104 7100 275 7108 7110
* 170 1
* 5 7105
= 7112 7113
spec 76 120 6670
spec 7114 81 7115
subst 7099 7101 6243 7111 7116
refl 6987
law 7118
subst 7098 6985 6243 7117 7119
subst 6991 6992 6766 7096 7120
* 6982 1
+ 7112 7081
= 7122 7123
+ 271 5
* 7125 1
+ 7071 50
= 7126 7127
all 7128
spec 71 171 218
spec 7129 6977 7130
spec 7124 81 7131
subst 6984 6987 6766 7121 7132
= 284 147
= 273 1
+ 171 170
+ 6976 7136
+ 170 271
+ 6980 7138
= 7139 1
+ 170 167
+ 171 7141
+ 168 7142
+ 271 226
+ 170 7144
+ 159 7145
= 7146 1
+ 168 7141
+ 171 7148
+ 159 7144
+ 170 7150
+ 170 1
= 7151 7152
+ 271 1
+ 159 7154
+ 159 1
+ 271 7156
= 7155 7157
+ 262 8
+ 262 1
+ 5 7160
= 7159 7161
all 7162
spec 34 168 218
spec 7163 170 7164
spec 7158 167 7165
refl 7149
law 7167
subst 7153 7148 6977 7166 7168
+ 159 7152
+ 170 7156
= 7170 7171
spec 7163 171 7164
spec 7172 7141 7173
subst 7147 7149 6978 7169 7174
+ 167 7136
+ 168 7176
+ 226 7138
+ 159 7178
= 7179 7156
= 7178 1
+ 167 170
+ 171 7182
+ 226 271
+ 170 7184
= 7185 7152
+ 226 1
+ 1 226
= 7187 7188
spec 15 167 218
spec 7189 170 7190
refl 7183
law 7192
subst 7186 7182 7141 7191 7193
+ 226 7152
+ 170 7187
= 7195 7196
+ 293 8
+ 5 3444
= 7198 7199
all 7200
spec 34 167 218
spec 7201 171 7202
spec 7197 170 7203
subst 7181 7183 7142 7194 7204
refl 7177
law 7206
subst 7180 7176 7142 7205 7207
+ 6980 1
+ 159 7187
= 7209 7210
+ 7047 1
= 7212 7159
all 7213
spec 23 168 218
spec 7214 167 7215
spec 7211 7136 7216
subst 7140 7177 7143 7208 7217
subst 7140 7143 6978 7175 7218
+ 6976 172
+ 6980 272
= 7221 7209
+ 1 271
= 7154 7223
spec 15 170 218
spec 7224 171 7225
refl 7220
law 7227
subst 7222 172 7136 7226 7228
+ 1 272
= 273 7230
spec 7189 168 7190
refl 173
law 7233
subst 7231 169 6976 7232 7234
subst 7135 7220 7137 7229 7235
subst 7135 7137 6978 7219 7236
refl 203
law 7238
subst 7134 173 6978 7237 7239
subst 6975 6979 6766 7133 7240
refl 6972
law 7242
subst 6974 203 6766 7241 7243
+ 1 284
= 285 7245
= 283 1
+ 179 177
+ 178 7248
* 7249 79
+ 158 276
+ 277 7251
* 7252 120
= 7253 1
* 178 79
* 7248 79
+ 7255 7256
* 277 120
* 7251 120
+ 7258 7259
= 7260 1
+ 6244 7256
+ 6259 7259
= 7263 6692
= 7259 1
* 179 79
* 177 79
+ 7266 7267
* 158 120
* 276 120
+ 7269 7270
= 7271 1
+ 6246 7267
+ 627 7270
= 7274 6559
= 7270 1
* 175 79
* 176 79
+ 7277 7278
* 176 120
* 275 120
+ 7280 7281
= 7282 1
+ 6247 7278
+ 6261 7281
= 7285 6470
* 275 1
* 81 3459
= 7287 7288
spec 6361 79 6362
spec 7289 79 7290
refl 7284
law 7292
subst 7286 7278 6249 7291 7293
+ 1 7281
= 7282 7295
* 176 1
* 82 105
= 7297 7298
spec 6442 81 6443
spec 7299 79 7300
refl 7279
law 7302
subst 7296 7277 6247 7301 7303
subst 7283 7284 6761 7294 7304
* 276 1
+ 7297 7287
= 7306 7307
+ 275 5
* 7309 1
+ 7287 50
= 7310 7311
all 7312
spec 71 175 218
spec 7313 176 7314
spec 7308 79 7315
subst 7276 7279 6761 7305 7316
refl 7273
law 7318
subst 7275 7267 6761 7317 7319
+ 1 7270
= 7271 7321
= 7269 1
* 5 294
* 17 234
= 7325 61
spec 7106 79 7107
refl 7324
law 7328
subst 7326 294 293 7327 7329
* 158 1
* 17 7105
= 7331 7332
spec 6531 120 6532
spec 7333 79 7334
subst 7323 7324 6246 7330 7335
refl 7268
law 7337
subst 7322 7266 6246 7336 7338
subst 7272 7273 6762 7320 7339
* 7251 1
+ 7331 7306
= 7341 7342
+ 261 5
* 7344 1
* 261 1
+ 7346 50
= 7345 7347
all 7348
spec 71 179 218
spec 7349 177 7350
spec 7343 79 7351
subst 7265 7268 6762 7340 7352
refl 7262
law 7354
subst 7264 7256 6762 7353 7355
+ 1 7259
= 7260 7357
= 7258 1
* 1 7102
* 150 120
* 5 7361
= 7362 50
spec 3614 79 3615
refl 7360
law 7365
subst 7363 7102 354 7364 7366
* 277 1
* 5 3612
= 7368 7369
spec 76 118 6670
spec 7370 79 7371
subst 7359 7360 6244 7367 7372
refl 7257
law 7374
subst 7358 7255 6244 7373 7375
subst 7261 7262 6763 7356 7376
* 7252 1
+ 7368 7341
= 7378 7379
+ 356 5
* 7381 1
* 356 1
+ 7383 50
= 7382 7384
all 7385
spec 71 178 218
spec 7386 7248 7387
spec 7380 79 7388
subst 7254 7257 6763 7377 7389
= 283 171
= 279 1
+ 179 176
+ 178 7393
+ 175 7394
+ 158 275
+ 277 7396
+ 176 7397
= 7398 1
+ 175 7393
+ 178 7400
+ 176 7396
+ 277 7402
+ 277 1
= 7403 7404
+ 158 1
+ 176 7406
+ 176 1
+ 158 7408
= 7407 7409
+ 275 8
+ 275 1
+ 5 7412
= 7411 7413
all 7414
spec 34 175 218
spec 7415 179 7416
spec 7410 176 7417
refl 7401
law 7419
subst 7405 7400 7248 7418 7420
+ 176 7404
+ 277 7408
= 7422 7423
spec 7415 178 7416
spec 7424 7393 7425
subst 7399 7401 7249 7421 7426
+ 176 180
+ 175 7428
+ 275 278
+ 176 7430
= 7431 7408
= 7430 1
+ 176 179
+ 178 7434
+ 275 158
+ 277 7436
= 7437 7404
+ 1 275
= 7412 7439
spec 15 176 218
spec 7440 179 7441
refl 7435
law 7443
subst 7438 7434 7393 7442 7444
+ 275 7404
+ 277 7412
= 7446 7447
+ 354 8
+ 354 1
+ 5 7450
= 7449 7451
all 7452
spec 34 176 218
spec 7453 178 7454
spec 7448 179 7455
subst 7433 7435 7394 7445 7456
refl 7429
law 7458
subst 7432 7428 7394 7457 7459
+ 276 1
+ 176 7412
= 7461 7462
+ 7309 1
= 7464 7411
all 7465
spec 23 175 218
spec 7466 176 7467
spec 7463 180 7468
subst 7392 7429 7395 7460 7469
subst 7392 7395 7249 7427 7470
refl 202
law 7472
subst 7391 181 7249 7471 7473
subst 7247 7250 6763 7390 7474
refl 204
law 7476
subst 7246 202 6763 7475 7477
subst 6760 6972 6767 7244 7478
subst 6760 6767 6256 6971 7479
refl 213
law 7481
subst 6759 204 6256 7480 7482
subst 6242 6257 5662 6758 7483
refl 6239
law 7485
subst 6241 213 5662 7484 7486
+ 1 314
= 315 7488
= 313 1
* 1 262
* 5 275
* 17 223
* 17 222
* 82 226
+ 7495 7495
+ 7494 7496
+ 7493 7497
+ 6258 7498
+ 7492 7499
+ 6450 7500
+ 7491 7501
* 150 7502
* 5 341
* 5 233
* 17 354
* 17 430
* 81 293
+ 7508 7508
+ 635 7509
+ 6249 7510
+ 7507 7511
+ 7506 7512
+ 7505 7513
+ 7504 7514
* 145 7515
= 7516 1
* 150 7491
* 150 7501
+ 7518 7519
* 145 7504
* 145 7514
+ 7521 7522
= 7523 1
+ 595 7519
+ 721 7522
= 7526 817
= 7522 1
* 150 6450
* 150 7500
+ 7529 7530
* 145 7505
* 145 7513
+ 7532 7533
= 7534 1
+ 599 7530
+ 725 7533
= 7537 831
= 7533 1
* 150 7492
* 150 7499
+ 7540 7541
* 145 7506
* 145 7512
+ 7543 7544
= 7545 1
+ 606 7541
+ 732 7544
= 7548 859
= 7544 1
* 150 6258
* 150 7498
+ 7551 7552
* 145 7507
* 145 7511
+ 7554 7555
= 7556 1
+ 612 7552
+ 738 7555
= 7559 901
= 7555 1
* 150 7493
* 150 7497
+ 7562 7563
* 145 7510
+ 6338 7565
= 7566 1
+ 615 7563
+ 634 7565
= 7569 915
= 7565 1
* 150 7494
* 150 7496
+ 7572 7573
* 145 635
* 145 7509
+ 7575 7576
= 7577 1
+ 623 7573
+ 743 7576
= 7580 1050
= 7576 1
* 150 7495
+ 7583 7583
* 145 7508
+ 7585 7585
= 7586 1
+ 631 7583
+ 747 7585
= 7589 1426
= 7585 1
* 82 3376
* 81 3378
= 7593 99
refl 7592
law 7595
subst 7594 3376 618 3434 7596
* 261 226
* 340 1
* 81 3390
= 7599 7600
spec 6361 150 6362
spec 7601 226 7602
* 150 82
* 7604 226
* 3543 293
= 7606 6450
spec 3392 82 3393
refl 7605
law 7609
subst 7607 7604 261 7608 7610
= 1 7606
* 3543 1
* 145 99
= 7613 7614
spec 3427 82 3428
spec 7615 226 7616
subst 7612 7605 7583 7617 7610
subst 7591 7605 7598 7611 7618
subst 7591 7598 7592 7603 7619
subst 7591 7592 631 7597 7620
refl 7588
law 7622
subst 7590 7583 631 7621 7623
+ 1 7585
= 7586 7625
refl 7584
law 7627
subst 7626 7583 631 7621 7628
subst 7587 7588 5649 7624 7629
+ 7508 1
* 145 7631
+ 7585 3390
= 7632 7633
spec 3452 7495 3453
spec 7634 7495 7635
subst 7582 7584 5649 7630 7636
refl 7579
law 7638
subst 7581 7573 5649 7637 7639
+ 1 7576
= 7577 7641
= 7575 1
* 17 3983
* 82 3985
= 7645 101
refl 7644
law 7647
subst 7646 3983 622 4019 7648
* 271 222
* 82 3390
= 7086 7651
spec 6442 150 6443
spec 7652 222 7653
* 150 17
* 7655 222
* 6365 220
= 7657 6369
spec 3392 17 3393
refl 7656
law 7660
subst 7658 7655 271 7659 7661
= 1 7657
* 6365 1
* 145 101
= 7664 7665
spec 3427 17 3428
spec 7666 222 7667
subst 7663 7656 7572 7668 7661
subst 7643 7656 7650 7662 7669
subst 7643 7650 7644 7654 7670
subst 7643 7644 623 7649 7671
refl 7574
law 7673
subst 7642 7572 623 7672 7674
subst 7578 7579 5650 7640 7675
+ 635 1
* 145 7677
+ 7575 3390
= 7678 7679
spec 3452 7494 3453
spec 7680 7496 7681
subst 7571 7574 5650 7676 7682
refl 7568
law 7684
subst 7570 7563 5650 7683 7685
+ 1 7565
= 7566 7687
= 6338 1
* 17 3982
= 6348 101
refl 7690
law 7692
subst 7691 3982 614 4043 7693
* 271 223
spec 7652 223 7653
* 7655 223
= 6366 6401
refl 7697
law 7699
subst 7698 7655 271 7659 7700
= 1 6366
spec 7666 223 7667
subst 7702 7697 7562 7703 7700
subst 7689 7697 7695 7701 7704
subst 7689 7695 7690 7696 7705
subst 7689 7690 615 7694 7706
refl 7564
law 7708
subst 7688 7562 615 7707 7709
subst 7567 7568 5651 7686 7710
+ 6249 1
* 145 7712
+ 6338 3390
= 7713 7714
spec 3452 7493 3453
spec 7715 7497 7716
subst 7561 7564 5651 7711 7717
refl 7558
law 7719
subst 7560 7552 5651 7718 7720
+ 1 7555
= 7556 7722
= 7554 1
* 150 354
* 5 7725
* 145 430
* 17 7727
= 7728 61
= 7727 1
* 79 301
* 120 376
= 7732 3459
spec 3392 118 3393
refl 7731
law 7735
subst 7733 301 300 7734 7736
* 341 118
spec 4001 118 4002
* 3385 118
* 3387 150
= 7741 3613
refl 7740
law 7743
subst 7742 3385 341 3394 7744
= 1 7741
spec 4013 118 4014
subst 7746 7740 7725 7747 7744
subst 7730 7740 7738 7745 7748
subst 7730 7738 7731 7739 7749
subst 7730 7731 602 7737 7750
refl 7726
law 7752
subst 7729 7725 602 7751 7753
* 277 354
* 17 3390
= 7383 7756
spec 6531 150 6532
spec 7757 354 7758
* 150 5
* 7760 354
* 6446 430
= 7762 6675
spec 3392 5 3393
refl 7761
law 7765
subst 7763 7760 277 7764 7766
= 1 7762
* 6446 1
* 145 61
= 7769 7770
spec 3427 5 3428
spec 7771 354 7772
subst 7768 7761 7551 7773 7766
subst 7724 7761 7755 7767 7774
subst 7724 7755 7726 7759 7775
subst 7724 7726 612 7754 7776
refl 7553
law 7778
subst 7723 7551 612 7777 7779
subst 7557 7558 5652 7721 7780
+ 7507 1
* 145 7782
+ 7554 3390
= 7783 7784
spec 3452 6258 3453
spec 7785 7498 7786
subst 7550 7553 5652 7781 7787
refl 7547
law 7789
subst 7549 7541 5652 7788 7790
+ 1 7544
= 7545 7792
= 7543 1
* 150 275
* 5 7795
* 17 6636
= 7797 61
= 6636 1
* 81 7361
= 6642 105
spec 3392 120 3393
refl 7800
law 7803
subst 7801 7361 430 7802 7804
* 251 120
spec 3401 120 3408
* 3410 120
= 6650 178
refl 7808
law 7810
subst 7809 3410 251 3415 7811
= 1 6650
spec 3422 120 3429
subst 7813 7808 7795 7814 7811
subst 7799 7808 7806 7812 7815
subst 7799 7806 7800 7807 7816
subst 7799 7800 590 7805 7817
refl 7796
law 7819
subst 7798 7795 590 7818 7820
* 277 275
spec 7757 275 7758
* 7760 275
* 6446 354
= 7825 6244
refl 7824
law 7827
subst 7826 7760 277 7764 7828
= 1 7825
spec 7771 275 7772
subst 7830 7824 7540 7831 7828
subst 7794 7824 7822 7829 7832
subst 7794 7822 7796 7823 7833
subst 7794 7796 606 7821 7834
refl 7542
law 7836
subst 7793 7540 606 7835 7837
subst 7546 7547 5653 7791 7838
+ 7506 1
* 145 7840
+ 7543 3390
= 7841 7842
spec 3452 7492 3453
spec 7843 7499 7844
subst 7539 7542 5653 7839 7845
refl 7536
law 7847
subst 7538 7530 5653 7846 7848
+ 1 7533
= 7534 7850
= 7532 1
* 150 293
* 1 7853
* 145 233
* 5 7855
= 7856 50
= 7855 1
* 79 7361
* 120 6578
= 7860 3459
refl 7859
law 7862
subst 7861 7361 430 7802 7863
* 341 120
spec 4001 120 4002
* 3385 120
* 3387 118
= 7868 178
refl 7867
law 7870
subst 7869 3385 341 3394 7871
= 1 7868
spec 4013 120 4014
subst 7873 7867 7853 7874 7871
subst 7858 7867 7865 7872 7875
subst 7858 7865 7859 7866 7876
subst 7858 7859 598 7864 7877
refl 7854
law 7879
subst 7857 7853 598 7878 7880
* 3613 293
* 6522 1
* 5 3390
= 7883 7884
spec 76 150 6670
spec 7885 293 7886
* 3612 293
* 6535 233
= 7889 6539
spec 3392 1 3393
refl 7888
law 7892
subst 7890 3612 3613 7891 7893
= 1 7889
* 6535 1
* 145 50
= 7896 7897
spec 3427 1 3428
spec 7898 293 7899
subst 7895 7888 7529 7900 7893
subst 7852 7888 7882 7894 7901
subst 7852 7882 7854 7887 7902
subst 7852 7854 599 7881 7903
refl 7531
law 7905
subst 7851 7529 599 7904 7906
subst 7535 7536 5654 7849 7907
+ 7505 1
* 145 7909
+ 7532 3390
= 7910 7911
spec 3452 6450 3453
spec 7912 7500 7913
subst 7528 7531 5654 7908 7914
refl 7525
law 7916
subst 7527 7519 5654 7915 7917
+ 1 7522
= 7523 7919
= 7521 1
* 150 262
* 1 7922
* 145 341
* 5 7924
= 7925 50
= 7924 1
* 81 301
* 79 376
= 7929 105
refl 7928
law 7931
subst 7930 301 300 7734 7932
* 251 118
spec 3401 118 3408
* 3410 118
* 3412 150
= 7937 3613
refl 7936
law 7939
subst 7938 3410 251 3415 7940
= 1 7937
spec 3422 118 3429
subst 7942 7936 7922 7943 7940
subst 7927 7936 7934 7941 7944
subst 7927 7934 7928 7935 7945
subst 7927 7928 594 7933 7946
refl 7923
law 7948
subst 7926 7922 594 7947 7949
* 3613 262
spec 7885 262 7886
* 3612 262
* 6535 341
= 7954 6608
refl 7953
law 7956
subst 7955 3612 3613 7891 7957
= 1 7954
spec 7898 262 7899
subst 7959 7953 7518 7960 7957
subst 7921 7953 7951 7958 7961
subst 7921 7951 7923 7952 7962
subst 7921 7923 595 7950 7963
refl 7520
law 7965
subst 7920 7518 595 7964 7966
subst 7524 7525 5655 7918 7967
+ 7504 1
* 145 7969
+ 7521 3390
= 7970 7971
spec 3452 7491 3453
spec 7972 7501 7973
subst 7517 7520 5655 7968 7974
= 313 3390
= 281 1
+ 7494 7495
+ 6258 7978
+ 6450 7979
+ 7493 7495
+ 7492 7981
+ 7491 7982
+ 7980 7983
+ 635 7508
+ 7507 7985
+ 7505 7986
+ 6249 7508
+ 7506 7988
+ 7504 7989
+ 7987 7990
= 7991 1
+ 7491 7500
+ 6450 7993
+ 7505 7969
+ 7504 7909
= 7995 7996
* 17 300
+ 7998 8
+ 7998 1
+ 5 8000
= 7999 8001
all 8002
spec 34 6450 218
spec 8003 7491 8004
spec 7997 7500 8005
+ 7979 7983
+ 6450 8007
+ 7986 7990
+ 7505 8009
= 8010 7909
= 8009 1
+ 7492 7498
+ 7491 8013
+ 6258 8014
+ 7506 7511
+ 7504 8016
+ 7507 8017
= 8018 1
+ 6258 8013
+ 7491 8020
+ 7507 8016
+ 7504 8022
= 8023 7969
+ 7507 7840
+ 7506 7782
= 8025 8026
* 82 503
+ 8028 8
+ 8028 1
+ 5 8030
= 8029 8031
all 8032
spec 34 6258 218
spec 8033 7492 8034
spec 8027 7498 8035
refl 8021
law 8037
subst 8024 8020 7500 8036 8038
+ 7507 7969
+ 7504 7782
= 8040 8041
spec 8033 7491 8034
spec 8042 8013 8043
subst 8019 8021 7993 8039 8044
+ 7978 7983
+ 6258 8046
+ 7985 7990
+ 7507 8048
= 8049 7782
= 8048 1
+ 7493 7496
+ 7492 8052
+ 7491 8053
+ 7494 8054
+ 6249 7509
+ 7506 8056
+ 7504 8057
+ 635 8058
= 8059 1
+ 7494 8053
+ 7491 8061
+ 635 8057
+ 7504 8063
= 8064 7969
= 8063 1
+ 7494 8052
+ 7492 8067
+ 635 8056
+ 7506 8069
= 8070 7840
+ 635 7712
+ 6249 7677
= 8072 8073
+ 784 8
+ 5 1830
= 8075 8076
all 8077
spec 34 7494 218
spec 8078 7493 8079
spec 8074 7496 8080
refl 8068
law 8082
subst 8071 8067 7498 8081 8083
+ 635 7840
+ 7506 7677
= 8085 8086
spec 8078 7492 8079
spec 8087 8052 8088
subst 8066 8068 8013 8084 8089
refl 8062
law 8091
subst 8065 8061 8013 8090 8092
+ 635 7969
+ 7504 7677
= 8094 8095
spec 8078 7491 8079
spec 8096 8053 8097
subst 8060 8062 8014 8093 8098
+ 7495 7983
+ 7494 8100
+ 7508 7990
+ 635 8102
= 8103 7677
= 8102 1
+ 7495 7982
+ 7491 8106
+ 7508 7989
+ 7504 8108
= 8109 7969
= 8108 1
+ 7495 7981
+ 7492 8112
+ 7508 7988
+ 7506 8114
= 8115 7840
+ 7508 7712
+ 6249 7631
= 8117 8118
* 79 233
+ 8120 8
+ 8120 1
+ 5 8122
= 8121 8123
all 8124
spec 34 7495 218
spec 8125 7493 8126
spec 8119 7495 8127
refl 8113
law 8129
subst 8116 8112 8052 8128 8130
+ 7508 7840
+ 7506 7631
= 8132 8133
spec 8125 7492 8126
spec 8134 7981 8135
subst 8111 8113 8053 8131 8136
refl 8107
law 8138
subst 8110 8106 8053 8137 8139
+ 7508 7969
+ 7504 7631
= 8141 8142
spec 8125 7491 8126
spec 8143 7982 8144
subst 8105 8107 8054 8140 8145
refl 8101
law 8147
subst 8104 8100 8054 8146 8148
+ 7985 1
+ 635 7631
= 8150 8151
+ 784 5
+ 8153 1
= 8154 8075
all 8155
spec 23 7494 218
spec 8156 7495 8157
spec 8152 7983 8158
subst 8051 8101 8055 8149 8159
subst 8051 8055 8014 8099 8160
refl 8047
law 8162
subst 8050 8046 8014 8161 8163
+ 7986 1
+ 7507 8150
= 8165 8166
+ 8028 5
+ 8168 1
= 8169 8029
all 8170
spec 23 6258 218
spec 8171 7978 8172
spec 8167 7983 8173
subst 8012 8047 8015 8164 8174
subst 8012 8015 7993 8045 8175
refl 8008
law 8177
subst 8011 8007 7993 8176 8178
+ 7987 1
+ 7505 8165
= 8180 8181
+ 7998 5
+ 8183 1
= 8184 7999
all 8185
spec 23 6450 218
spec 8186 7979 8187
spec 8182 7983 8188
subst 7992 8008 7994 8179 8189
subst 7992 7994 7502 8006 8190
+ 7980 199
+ 7987 280
= 8193 8180
= 280 1
* 7249 81
* 7252 79
= 8197 1
* 178 81
* 7248 81
+ 8199 8200
* 277 79
* 7251 79
+ 8202 8203
= 8204 1
+ 7491 8200
+ 7504 8203
= 8207 7969
= 8203 1
* 179 81
* 177 81
+ 8210 8211
* 158 79
* 276 79
+ 8213 8214
= 8215 1
+ 7492 8211
+ 7506 8214
= 8218 7840
= 8214 1
* 175 81
* 176 81
+ 8221 8222
* 275 79
+ 7278 8224
= 8225 1
+ 7493 8222
+ 6249 8224
= 8228 7712
= 8224 1
* 82 227
* 81 294
= 8232 99
refl 8231
law 8234
subst 8233 227 226 3462 8235
spec 7289 81 7290
subst 8230 8231 7495 8236 8237
refl 8227
law 8239
subst 8229 8222 7495 8238 8240
+ 1 8224
= 8225 8242
spec 7299 81 7300
refl 8223
law 8245
subst 8243 8221 7493 8244 8246
subst 8226 8227 7981 8241 8247
spec 7308 81 7315
subst 8220 8223 7981 8248 8249
refl 8217
law 8251
subst 8219 8211 7981 8250 8252
+ 1 8214
= 8215 8254
= 8213 1
* 5 7100
* 17 7102
= 8258 61
refl 8257
law 8260
subst 8259 7100 275 7108 8261
spec 7333 81 7334
subst 8256 8257 7492 8262 8263
refl 8212
law 8265
subst 8255 8210 7492 8264 8266
subst 8216 8217 7982 8253 8267
spec 7343 81 7351
subst 8209 8212 7982 8268 8269
refl 8206
law 8271
subst 8208 8200 7982 8270 8272
+ 1 8203
= 8204 8274
= 8202 1
* 1 7063
* 5 3385
= 8278 50
refl 8277
law 8280
subst 8279 7063 262 7067 8281
spec 7370 81 7371
subst 8276 8277 7491 8282 8283
refl 8201
law 8285
subst 8275 8199 7491 8284 8286
subst 8205 8206 7983 8273 8287
spec 7380 81 7388
subst 8198 8201 7983 8288 8289
= 280 147
refl 199
law 8292
subst 8291 181 7249 7471 8293
subst 8195 8196 7983 8290 8294
refl 8192
law 8296
subst 8194 199 7983 8295 8297
+ 1 280
= 281 8299
= 274 1
* 6978 79
* 6982 120
= 8303 1
* 171 79
* 6977 79
+ 8305 8306
* 170 120
* 6981 120
+ 8308 8309
= 8310 1
+ 6450 8306
+ 7505 8309
= 8313 7909
= 8309 1
* 6976 79
+ 6988 8316
* 271 120
* 6980 120
+ 8318 8319
= 8320 1
+ 6258 8316
+ 7507 8319
= 8323 7782
= 8319 1
* 168 79
* 167 79
+ 8326 8327
* 159 120
* 226 120
+ 8329 8330
= 8331 1
+ 7494 8327
+ 635 8330
= 8334 7677
spec 7019 79 7020
refl 8333
law 8337
subst 8335 8327 7495 8336 8338
+ 1 8330
= 8331 8340
spec 7036 79 7037
refl 8328
law 8343
subst 8341 8326 7494 8342 8344
subst 8332 8333 7978 8339 8345
spec 7046 79 7054
subst 8325 8328 7978 8346 8347
refl 8322
law 8349
subst 8324 8316 7978 8348 8350
+ 1 8319
= 8320 8352
= 8318 1
* 17 7361
= 8355 61
refl 7103
law 8357
subst 8356 7102 354 7364 8358
spec 7073 79 7074
subst 8354 7103 6258 8359 8360
refl 8317
law 8362
subst 8353 6988 6258 8361 8363
subst 8321 8322 7979 8351 8364
spec 7083 79 7091
subst 8315 8317 7979 8365 8366
refl 8312
law 8368
subst 8314 8306 7979 8367 8369
+ 1 8309
= 8310 8371
= 8308 1
* 1 294
* 5 234
= 8375 50
refl 8374
law 8377
subst 8376 294 293 7327 8378
spec 7114 79 7115
subst 8373 8374 6450 8379 8380
refl 8307
law 8382
subst 8372 8305 6450 8381 8383
subst 8311 8312 7980 8370 8384
spec 7124 79 7131
subst 8304 8307 7980 8385 8386
= 274 171
refl 198
law 8389
subst 8388 173 6978 7237 8390
subst 8301 8302 7980 8387 8391
refl 200
law 8393
subst 8300 198 7980 8392 8394
subst 7977 8192 7984 8298 8395
subst 7977 7984 7502 8191 8396
refl 212
law 8398
subst 7976 200 7502 8397 8399
subst 7490 7503 5655 7975 8400
refl 214
law 8402
subst 7489 212 5655 8401 8403
subst 5648 6239 5663 7487 8404
subst 5648 5663 4114 6238 8405
refl 5645
law 8407
subst 5647 214 4114 8406 8408
+ 1 315
= 316 8410
= 312 1
+ 628 636
+ 613 8413
+ 608 8414
+ 603 8415
+ 597 8416
+ 626 636
+ 610 8418
+ 607 8419
+ 601 8420
+ 591 8421
+ 8417 8422
+ 744 594
+ 739 8424
+ 734 8425
+ 729 8426
+ 723 8427
+ 637 594
+ 736 8429
+ 733 8430
+ 727 8431
+ 613 8432
+ 8428 8433
= 8434 1
+ 591 4097
+ 597 8436
+ 723 803
+ 613 824
= 8438 8439
spec 4167 591 4168
spec 8440 4097 8441
+ 8416 8422
+ 597 8443
+ 8427 8433
+ 723 8445
= 8446 824
= 8445 1
+ 601 4095
+ 591 8449
+ 603 8450
+ 727 4121
+ 613 8452
+ 729 8453
= 8454 1
+ 603 8449
+ 591 8456
+ 729 8452
+ 613 8458
= 8459 803
+ 729 838
+ 727 845
= 8461 8462
spec 4266 601 4267
spec 8463 4095 8464
refl 8457
law 8466
subst 8460 8456 4097 8465 8467
+ 729 803
+ 613 845
= 8469 8470
spec 4266 591 4267
spec 8471 8449 8472
subst 8455 8457 8436 8468 8473
+ 8415 8422
+ 603 8475
+ 8426 8433
+ 729 8477
= 8478 845
= 8477 1
+ 607 4093
+ 601 8481
+ 591 8482
+ 608 8483
+ 733 4119
+ 727 8485
+ 613 8486
+ 734 8487
= 8488 1
+ 608 8482
+ 591 8490
+ 734 8486
+ 613 8492
= 8493 803
= 8492 1
+ 608 8481
+ 601 8496
+ 734 8485
+ 727 8498
= 8499 838
+ 734 866
+ 733 873
= 8501 8502
spec 4424 607 4425
spec 8503 4093 8504
refl 8497
law 8506
subst 8500 8496 4095 8505 8507
+ 734 838
+ 727 873
= 8509 8510
spec 4424 601 4425
spec 8511 8481 8512
subst 8495 8497 8449 8508 8513
refl 8491
law 8515
subst 8494 8490 8449 8514 8516
+ 734 803
+ 613 873
= 8518 8519
spec 4424 591 4425
spec 8520 8482 8521
subst 8489 8491 8450 8517 8522
+ 8414 8422
+ 608 8524
+ 8425 8433
+ 734 8526
= 8527 873
= 8526 1
+ 610 4091
+ 607 8530
+ 601 8531
+ 591 8532
+ 613 8533
+ 736 4117
+ 733 8535
+ 727 8536
+ 613 8537
+ 739 8538
= 8539 1
+ 613 8532
+ 591 8541
+ 739 8537
+ 613 8543
= 8544 803
= 8543 1
+ 613 8531
+ 601 8547
+ 739 8536
+ 727 8549
= 8550 838
= 8549 1
+ 613 8530
+ 607 8553
+ 739 8535
+ 733 8555
= 8556 866
+ 739 887
+ 736 908
= 8558 8559
spec 4641 610 4642
spec 8560 4091 8561
refl 8554
law 8563
subst 8557 8553 4093 8562 8564
+ 739 866
+ 733 908
= 8566 8567
spec 4641 607 4642
spec 8568 8530 8569
subst 8552 8554 8481 8565 8570
refl 8548
law 8572
subst 8551 8547 8481 8571 8573
+ 739 838
+ 727 908
= 8575 8576
spec 4641 601 4642
spec 8577 8531 8578
subst 8546 8548 8482 8574 8579
refl 8542
law 8581
subst 8545 8541 8482 8580 8582
+ 739 803
+ 613 908
= 8584 8585
spec 4641 591 4642
spec 8586 8532 8587
subst 8540 8542 8483 8583 8588
+ 8413 8422
+ 613 8590
+ 8424 8433
+ 739 8592
= 8593 908
= 8592 1
+ 626 679
+ 610 8596
+ 607 8597
+ 601 8598
+ 591 8599
+ 628 8600
+ 637 750
+ 736 8602
+ 733 8603
+ 727 8604
+ 613 8605
+ 744 8606
= 8607 1
+ 628 8599
+ 591 8609
+ 744 8605
+ 613 8611
= 8612 803
= 8611 1
+ 628 8598
+ 601 8615
+ 744 8604
+ 727 8617
= 8618 838
= 8617 1
+ 628 8597
+ 607 8621
+ 744 8603
+ 733 8623
= 8624 866
= 8623 1
+ 628 8596
+ 610 8627
+ 744 8602
+ 736 8629
= 8630 887
+ 744 1113
+ 637 1199
= 8632 8633
spec 1207 626 1208
spec 8634 679 8635
refl 8628
law 8637
subst 8631 8627 4091 8636 8638
+ 744 887
+ 736 1199
= 8640 8641
spec 1207 610 1208
spec 8642 8596 8643
subst 8626 8628 8530 8639 8644
refl 8622
law 8646
subst 8625 8621 8530 8645 8647
+ 744 866
+ 733 1199
= 8649 8650
spec 1207 607 1208
spec 8651 8597 8652
subst 8620 8622 8531 8648 8653
refl 8616
law 8655
subst 8619 8615 8531 8654 8656
+ 744 838
+ 727 1199
= 8658 8659
spec 1207 601 1208
spec 8660 8598 8661
subst 8614 8616 8532 8657 8662
refl 8610
law 8664
subst 8613 8609 8532 8663 8665
+ 744 803
+ 613 1199
= 8667 8668
spec 1207 591 1208
spec 8669 8599 8670
subst 8608 8610 8533 8666 8671
+ 636 8422
+ 628 8673
+ 594 8433
+ 744 8675
= 8676 1199
= 8675 1
+ 636 8421
+ 591 8679
+ 594 8432
+ 613 8681
= 8682 803
= 8681 1
+ 636 8420
+ 601 8685
+ 594 8431
+ 727 8687
= 8688 838
= 8687 1
+ 636 8419
+ 607 8691
+ 594 8430
+ 733 8693
= 8694 866
= 8693 1
+ 636 8418
+ 610 8697
+ 594 8429
+ 736 8699
= 8700 887
+ 594 1113
+ 637 1832
= 8702 8703
spec 1839 626 1840
spec 8704 636 8705
refl 8698
law 8707
subst 8701 8697 8596 8706 8708
+ 594 887
+ 736 1832
= 8710 8711
spec 1839 610 1840
spec 8712 8418 8713
subst 8696 8698 8597 8709 8714
refl 8692
law 8716
subst 8695 8691 8597 8715 8717
+ 594 866
+ 733 1832
= 8719 8720
spec 1839 607 1840
spec 8721 8419 8722
subst 8690 8692 8598 8718 8723
refl 8686
law 8725
subst 8689 8685 8598 8724 8726
+ 594 838
+ 727 1832
= 8728 8729
spec 1839 601 1840
spec 8730 8420 8731
subst 8684 8686 8599 8727 8732
refl 8680
law 8734
subst 8683 8679 8599 8733 8735
+ 594 803
+ 613 1832
= 8737 8738
spec 1839 591 1840
spec 8739 8421 8740
subst 8678 8680 8600 8736 8741
refl 8674
law 8743
subst 8677 8673 8600 8742 8744
+ 8424 1
+ 744 1832
= 8746 8747
spec 2116 636 2117
spec 8748 8422 8749
subst 8595 8674 8601 8745 8750
subst 8595 8601 8533 8672 8751
refl 8591
law 8753
subst 8594 8590 8533 8752 8754
+ 8425 1
+ 739 8746
= 8756 8757
spec 2205 8413 2206
spec 8758 8422 8759
subst 8529 8591 8534 8755 8760
subst 8529 8534 8483 8589 8761
refl 8525
law 8763
subst 8528 8524 8483 8762 8764
+ 8426 1
+ 734 8756
= 8766 8767
spec 2290 8414 2291
spec 8768 8422 8769
subst 8480 8525 8484 8765 8770
subst 8480 8484 8450 8523 8771
refl 8476
law 8773
subst 8479 8475 8450 8772 8774
+ 8427 1
+ 729 8766
= 8776 8777
spec 2355 8415 2356
spec 8778 8422 8779
subst 8448 8476 8451 8775 8780
subst 8448 8451 8436 8474 8781
refl 8444
law 8783
subst 8447 8443 8436 8782 8784
+ 8428 1
+ 723 8776
= 8786 8787
spec 2403 8416 2404
spec 8788 8422 8789
subst 8435 8444 8437 8785 8790
subst 8435 8437 4099 8442 8791
+ 8417 210
+ 8428 311
= 8794 8786
= 311 1
* 1 251
* 1 330
* 5 340
+ 7504 335
+ 8799 8800
+ 8798 8801
+ 8797 8802
* 8803 120
* 5 330
* 5 406
* 17 416
* 17 417
+ 8808 411
+ 8807 8809
+ 8806 8810
+ 8805 8811
* 8812 118
= 8813 1
* 8797 120
* 8802 120
+ 8815 8816
* 8805 118
* 8811 118
+ 8818 8819
= 8820 1
+ 591 8816
+ 613 8819
= 8823 803
= 8819 1
* 8798 120
* 8801 120
+ 8826 8827
* 8806 118
* 8810 118
+ 8829 8830
= 8831 1
+ 601 8827
+ 727 8830
= 8834 838
= 8830 1
* 8799 120
* 8800 120
+ 8837 8838
* 8807 118
* 8809 118
+ 8840 8841
= 8842 1
+ 607 8838
+ 733 8841
= 8845 866
= 8841 1
* 7504 120
* 335 120
+ 8848 8849
* 8808 118
* 411 118
+ 8851 8852
= 8853 1
+ 610 8849
+ 736 8852
= 8856 887
= 8852 1
* 143 120
* 142 120
+ 8859 8860
* 142 118
+ 8862 7934
= 8863 1
+ 626 8860
+ 637 7934
= 8866 1113
= 7934 1
* 82 234
= 7928 99
refl 8869
law 8871
subst 8870 234 233 3616 8872
* 251 1
* 81 3612
= 8874 8875
spec 6361 118 6362
spec 8876 120 8877
subst 8868 8869 636 8873 8878
refl 8865
law 8880
subst 8867 8860 636 8879 8881
+ 1 7934
= 8863 8883
* 142 1
* 82 7105
= 8885 8886
spec 6442 120 6443
spec 8887 120 8888
refl 8861
law 8890
subst 8884 8859 626 8889 8891
subst 8864 8865 8418 8882 8892
* 411 1
+ 8885 8874
= 8894 8895
+ 251 5
* 8897 1
+ 8874 50
= 8898 8899
all 8900
spec 71 143 218
spec 8901 142 8902
spec 8896 120 8903
subst 8858 8861 8418 8893 8904
refl 8855
law 8906
subst 8857 8849 8418 8905 8907
+ 1 8852
= 8853 8909
= 8851 1
* 5 7865
* 417 118
* 17 8913
= 8914 61
= 8913 1
subst 8916 7859 598 7864 7866
refl 8912
law 8918
subst 8915 7865 598 8917 8919
* 8808 1
* 17 3999
= 8921 8922
spec 6531 341 6532
spec 8923 120 8924
subst 8911 8912 610 8920 8925
refl 8850
law 8927
subst 8910 8848 610 8926 8928
subst 8854 8855 8419 8908 8929
* 8809 1
+ 8921 8894
= 8931 8932
* 82 490
+ 8934 5
* 8935 1
* 8934 1
+ 8937 50
= 8936 8938
all 8939
spec 71 7504 218
spec 8940 335 8941
spec 8933 120 8942
subst 8847 8850 8419 8930 8943
refl 8844
law 8945
subst 8846 8838 8419 8944 8946
+ 1 8841
= 8842 8948
= 8840 1
* 5 6717
* 416 118
* 17 8952
= 8953 61
= 8952 1
subst 8955 6711 592 6716 6718
refl 8951
law 8957
subst 8954 6717 592 8956 8958
* 8807 1
* 17 3553
= 8960 8961
spec 6531 340 6532
spec 8962 120 8963
subst 8950 8951 607 8959 8964
refl 8839
law 8966
subst 8949 8837 607 8965 8967
subst 8843 8844 8420 8947 8968
* 8810 1
+ 8960 8931
= 8970 8971
* 82 489
+ 8973 5
* 8974 1
* 8973 1
+ 8976 50
= 8975 8977
all 8978
spec 71 8799 218
spec 8979 8800 8980
spec 8972 120 8981
subst 8836 8839 8420 8969 8982
refl 8833
law 8984
subst 8835 8827 8420 8983 8985
+ 1 8830
= 8831 8987
= 8829 1
* 1 6506
* 406 118
* 5 8991
= 8992 50
= 8991 1
subst 8994 3388 600 6505 6507
refl 8990
law 8996
subst 8993 6506 600 8995 8997
* 8806 1
* 5 3504
= 8999 9000
spec 76 330 6670
spec 9001 120 9002
subst 8989 8990 601 8998 9003
refl 8828
law 9005
subst 8988 8826 601 9004 9006
subst 8832 8833 8421 8986 9007
* 8811 1
+ 8999 8970
= 9009 9010
* 17 479
+ 9012 5
* 9013 1
* 9012 1
+ 9015 50
= 9014 9016
all 9017
spec 71 8798 218
spec 9018 8801 9019
spec 9011 120 9020
subst 8825 8828 8421 9008 9021
refl 8822
law 9023
subst 8824 8816 8421 9022 9024
+ 1 8819
= 8820 9026
= 8818 1
* 1 7806
* 5 6648
= 9030 50
= 6648 1
subst 9032 7800 590 7805 7807
refl 9029
law 9034
subst 9031 7806 590 9033 9035
* 8805 1
* 5 3399
= 9037 9038
spec 76 251 6670
spec 9039 120 9040
subst 9028 9029 591 9036 9041
refl 8817
law 9043
subst 9027 8815 591 9042 9044
subst 8821 8822 8422 9025 9045
* 8812 1
+ 9037 9009
= 9047 9048
* 17 406
+ 9050 5
* 9051 1
* 9050 1
+ 9053 50
= 9052 9054
all 9055
spec 71 8797 218
spec 9056 8802 9057
spec 9049 120 9058
subst 8814 8817 8422 9046 9059
= 311 178
= 259 1
+ 8799 7504
+ 8798 9063
+ 8797 9064
+ 335 9065
+ 8807 8808
+ 8806 9067
+ 8805 9068
+ 411 9069
= 9070 1
+ 7504 142
+ 8799 9072
+ 8798 9073
+ 8797 9074
+ 143 9075
+ 8808 251
+ 8807 9077
+ 8806 9078
+ 8805 9079
+ 142 9080
= 9081 1
+ 143 9074
+ 8797 9083
+ 142 9079
+ 8805 9085
+ 8805 1
= 9086 9087
= 9085 1
+ 143 9073
+ 8798 9090
+ 142 9078
+ 8806 9092
+ 8806 1
= 9093 9094
= 9092 1
+ 143 9072
+ 8799 9097
+ 142 9077
+ 8807 9099
+ 8807 1
= 9100 9101
+ 8808 1
+ 142 9103
+ 142 1
+ 8808 9105
= 9104 9106
+ 251 8
+ 251 1
+ 5 9109
= 9108 9110
all 9111
spec 34 143 218
spec 9112 7504 9113
spec 9107 142 9114
refl 9098
law 9116
subst 9102 9097 8800 9115 9117
+ 142 9101
+ 8807 9105
= 9119 9120
spec 9112 8799 9113
spec 9121 9072 9122
subst 9096 9098 8801 9118 9123
refl 9091
law 9125
subst 9095 9090 8801 9124 9126
+ 142 9094
+ 8806 9105
= 9128 9129
spec 9112 8798 9113
spec 9130 9073 9131
subst 9089 9091 8802 9127 9132
refl 9084
law 9134
subst 9088 9083 8802 9133 9135
+ 142 9087
+ 8805 9105
= 9137 9138
spec 9112 8797 9113
spec 9139 9074 9140
subst 9082 9084 8803 9136 9141
+ 142 9065
+ 143 9143
+ 251 9069
+ 142 9145
= 9146 9105
= 9145 1
+ 142 9064
+ 8797 9149
+ 251 9068
+ 8805 9151
= 9152 9087
= 9151 1
+ 142 9063
+ 8798 9155
+ 251 9067
+ 8806 9157
= 9158 9094
= 9157 1
+ 142 7504
+ 8799 9161
+ 251 8808
+ 8807 9163
= 9164 9101
+ 1 251
= 9109 9166
spec 15 142 218
spec 9167 7504 9168
refl 9162
law 9170
subst 9165 9161 9072 9169 9171
+ 251 9101
+ 8807 9109
= 9173 9174
+ 330 8
+ 330 1
+ 5 9177
= 9176 9178
all 9179
spec 34 142 218
spec 9180 8799 9181
spec 9175 7504 9182
subst 9160 9162 9073 9172 9183
refl 9156
law 9185
subst 9159 9155 9073 9184 9186
+ 251 9094
+ 8806 9109
= 9188 9189
spec 9180 8798 9181
spec 9190 9063 9191
subst 9154 9156 9074 9187 9192
refl 9150
law 9194
subst 9153 9149 9074 9193 9195
+ 251 9087
+ 8805 9109
= 9197 9198
spec 9180 8797 9181
spec 9199 9064 9200
subst 9148 9150 9075 9196 9201
refl 9144
law 9203
subst 9147 9143 9075 9202 9204
+ 411 1
+ 142 9109
= 9206 9207
+ 8897 1
= 9209 9108
all 9210
spec 23 143 218
spec 9211 142 9212
spec 9208 9065 9213
subst 9071 9144 9076 9205 9214
subst 9071 9076 8803 9142 9215
+ 335 155
+ 411 258
= 9218 9206
= 258 1
+ 8798 8799
+ 8797 7504
+ 9221 9222
+ 8806 8807
+ 8805 8808
+ 9224 9225
= 9226 1
+ 8797 9063
+ 8798 9228
+ 8806 9087
+ 8805 9094
= 9230 9231
+ 9012 8
+ 9012 1
+ 5 9234
= 9233 9235
all 9236
spec 34 8798 218
spec 9237 8797 9238
spec 9232 9063 9239
+ 8799 9222
+ 8798 9241
+ 8807 9225
+ 8806 9243
= 9244 9094
+ 8807 9087
+ 8805 9101
= 9246 9247
+ 8973 8
+ 8973 1
+ 5 9250
= 9249 9251
all 9252
spec 34 8799 218
spec 9253 8797 9254
spec 9248 7504 9255
refl 9242
law 9257
subst 9245 9241 9228 9256 9258
+ 9224 1
+ 8806 9101
= 9260 9261
+ 9013 1
= 9263 9233
all 9264
spec 23 8798 218
spec 9265 8799 9266
spec 9262 9222 9267
subst 9227 9242 9229 9259 9268
subst 9227 9229 9065 9240 9269
+ 9221 154
+ 9224 257
= 9272 9260
= 257 1
* 150 151
* 150 152
+ 9275 9276
* 145 152
* 145 143
+ 9278 9279
= 9280 1
+ 8797 9276
+ 8805 9279
= 9283 9087
= 9279 1
* 17 3387
= 9286 61
refl 8278
law 9288
subst 9287 3385 341 3394 9289
spec 7757 79 7758
* 7760 79
* 6446 120
= 9293 171
refl 9292
law 9295
subst 9294 7760 277 7764 9296
= 1 9293
spec 7771 79 7772
subst 9298 9292 9276 9299 9296
subst 9285 9292 8202 9297 9300
subst 9285 8202 8278 9291 9301
subst 9285 8278 7504 9290 9302
refl 9282
law 9304
subst 9284 9276 7504 9303 9305
+ 1 9279
= 9280 9307
= 9278 1
* 1 3410
* 5 3412
= 9311 50
refl 9310
law 9313
subst 9312 3410 251 3415 9314
* 3613 81
spec 7885 81 7886
* 3612 81
* 6535 79
= 9319 147
refl 9318
law 9321
subst 9320 3612 3613 7891 9322
= 1 9319
spec 7898 81 7899
subst 9324 9318 9275 9325 9322
subst 9309 9318 9316 9323 9326
subst 9309 9316 9310 9317 9327
subst 9309 9310 8797 9315 9328
refl 9277
law 9330
subst 9308 9275 8797 9329 9331
subst 9281 9282 9222 9306 9332
+ 152 1
* 145 9334
+ 9278 3390
= 9335 9336
spec 3452 151 3453
spec 9337 152 9338
subst 9274 9277 9222 9333 9339
refl 9271
law 9341
subst 9273 154 9222 9340 9342
+ 1 257
= 258 9344
= 255 1
+ 147 146
* 145 9347
+ 179 168
* 253 9349
= 9350 1
* 145 147
* 145 146
+ 9352 9353
* 253 179
* 253 168
+ 9355 9356
= 9357 1
+ 8798 9353
+ 8806 9356
= 9360 9094
= 9356 1
* 5 3543
* 17 3545
= 9364 61
refl 9363
law 9366
subst 9365 3543 340 3548 9367
* 6522 81
spec 6527 81 6533
* 6535 81
* 6537 79
= 9372 147
refl 9371
law 9374
subst 9373 6535 6522 6541 9375
= 1 9372
spec 6548 81 6549
subst 9377 9371 9353 9378 9375
subst 9362 9371 9369 9376 9379
subst 9362 9369 9363 9370 9380
subst 9362 9363 8799 9368 9381
refl 9359
law 9383
subst 9361 9353 8799 9382 9384
+ 1 9356
= 9357 9386
= 9355 1
* 1 3412
* 5 3493
= 9390 50
refl 9389
law 9392
subst 9391 3412 330 3499 9393
* 3391 79
spec 6669 79 6671
* 3390 79
* 3423 120
= 9398 171
refl 9397
law 9400
subst 9399 3390 3391 6677 9401
= 1 9398
spec 3426 79 6682
subst 9403 9397 9352 9404 9401
subst 9388 9397 9395 9402 9405
subst 9388 9395 9389 9396 9406
subst 9388 9389 8798 9394 9407
refl 9354
law 9409
subst 9387 9352 8798 9408 9410
subst 9358 9359 9221 9385 9411
+ 179 1
* 253 9413
+ 9355 3449
= 9414 9415
spec 3586 147 3587
spec 9416 146 9417
subst 9351 9354 9221 9412 9418
= 255 3449
+ 168 1
+ 1 168
= 9421 9422
spec 15 146 218
spec 9423 147 9424
refl 149
law 9426
subst 9420 148 9347 9425 9427
subst 9346 9348 9221 9419 9428
refl 155
law 9430
subst 9345 149 9221 9429 9431
subst 9220 9271 9223 9343 9432
subst 9220 9223 9065 9270 9433
refl 9217
law 9435
subst 9219 155 9065 9434 9436
+ 1 258
= 259 9438
spec 9167 143 9168
refl 156
law 9441
subst 9439 144 335 9440 9442
subst 9062 9217 9066 9437 9443
subst 9062 9066 8803 9216 9444
refl 210
law 9446
subst 9061 156 8803 9445 9447
subst 8796 8804 8422 9060 9448
refl 8793
law 9450
subst 8795 210 8422 9449 9451
+ 1 311
= 312 9453
= 310 1
* 1 340
* 5 251
+ 8805 160
+ 9457 9458
+ 6608 9459
+ 9456 9460
* 9461 118
* 5 416
* 5 417
* 17 330
+ 9050 263
+ 9465 9466
+ 9464 9467
+ 9463 9468
* 9469 150
= 9470 1
* 9456 118
* 9460 118
+ 9472 9473
* 9463 150
* 9468 150
+ 9475 9476
= 9477 1
+ 597 9473
+ 723 9476
= 9480 824
= 9476 1
* 6608 118
* 9459 118
+ 9483 9484
* 9464 150
* 9467 150
+ 9486 9487
= 9488 1
+ 603 9484
+ 729 9487
= 9491 845
= 9487 1
* 9457 118
* 9458 118
+ 9494 9495
* 9465 150
* 9466 150
+ 9497 9498
= 9499 1
+ 608 9495
+ 734 9498
= 9502 873
= 9498 1
* 160 118
+ 8818 9505
* 9050 150
* 263 150
+ 9507 9508
= 9509 1
+ 613 9505
+ 739 9508
= 9512 908
= 9508 1
* 158 118
* 159 118
+ 9515 9516
* 261 150
* 262 150
+ 9518 9519
= 9520 1
+ 628 9516
+ 744 9519
= 9523 1199
* 81 7105
= 7049 9525
spec 6361 120 6362
spec 9526 118 9527
refl 9522
law 9529
subst 9524 9516 636 9528 9530
+ 1 9519
= 9520 9532
* 82 3612
= 7346 9534
spec 6442 118 6443
spec 9535 118 9536
refl 9517
law 9538
subst 9533 9515 628 9537 9539
subst 9521 9522 8413 9531 9540
* 263 1
+ 7346 7049
= 9542 9543
+ 340 5
* 9545 1
+ 7599 50
= 9546 9547
all 9548
spec 71 158 218
spec 9549 159 9550
spec 9544 118 9551
subst 9514 9517 8413 9541 9552
refl 9511
law 9554
subst 9513 9505 8413 9553 9555
+ 1 9508
= 9509 9557
= 9507 1
* 406 150
* 17 9560
= 9561 61
= 9560 1
subst 9563 6642 604 6647 6649
refl 9030
law 9565
subst 9562 6648 604 9564 9566
* 17 3504
= 9053 9568
spec 6531 330 6532
spec 9569 118 9570
subst 9559 9030 613 9567 9571
refl 9506
law 9573
subst 9558 8818 613 9572 9574
subst 9510 9511 8414 9556 9575
* 9466 1
+ 9053 9542
= 9577 9578
* 82 479
+ 9580 5
* 9581 1
* 9580 1
+ 9583 50
= 9582 9584
all 9585
spec 71 8805 218
spec 9586 160 9587
spec 9579 118 9588
subst 9504 9506 8414 9576 9589
refl 9501
law 9591
subst 9503 9495 8414 9590 9592
+ 1 9498
= 9499 9594
= 9497 1
* 5 7934
* 330 150
* 17 9598
= 9599 61
= 9598 1
subst 9601 7928 594 7933 7935
refl 9597
law 9603
subst 9600 7934 594 9602 9604
* 9465 1
* 17 3399
= 9606 9607
spec 6531 251 6532
spec 9608 118 9609
subst 9596 9597 608 9605 9610
refl 9496
law 9612
subst 9595 9494 608 9611 9613
subst 9500 9501 8415 9593 9614
* 9467 1
+ 9606 9577
= 9616 9617
* 82 406
+ 9619 5
* 9620 1
* 9619 1
+ 9622 50
= 9621 9623
all 9624
spec 71 9457 218
spec 9625 9458 9626
spec 9618 118 9627
subst 9493 9496 8415 9615 9628
refl 9490
law 9630
subst 9492 9484 8415 9629 9631
+ 1 9487
= 9488 9633
= 9486 1
* 1 7738
* 417 150
* 5 9637
= 9638 50
= 9637 1
subst 9640 7731 602 7737 7739
refl 9636
law 9642
subst 9639 7738 602 9641 9643
* 9464 1
* 5 3999
= 9645 9646
spec 76 341 6670
spec 9647 118 9648
subst 9635 9636 603 9644 9649
refl 9485
law 9651
subst 9634 9483 603 9650 9652
subst 9489 9490 8416 9632 9653
* 9468 1
+ 9645 9616
= 9655 9656
* 17 490
+ 9658 5
* 9659 1
* 9658 1
+ 9661 50
= 9660 9662
all 9663
spec 71 6608 218
spec 9664 9459 9665
spec 9657 118 9666
subst 9482 9485 8416 9654 9667
refl 9479
law 9669
subst 9481 9473 8416 9668 9670
+ 1 9476
= 9477 9672
= 9475 1
* 1 6587
* 416 150
* 5 9676
= 9677 50
= 9676 1
subst 9679 6579 596 6586 6588
refl 9675
law 9681
subst 9678 6587 596 9680 9682
* 9463 1
* 5 3553
= 9684 9685
spec 76 340 6670
spec 9686 118 9687
subst 9674 9675 597 9683 9688
refl 9474
law 9690
subst 9673 9472 597 9689 9691
subst 9478 9479 8417 9671 9692
* 9469 1
+ 9684 9655
= 9694 9695
* 17 489
+ 9697 5
* 9698 1
* 9697 1
+ 9700 50
= 9699 9701
all 9702
spec 71 9456 218
spec 9703 9460 9704
spec 9696 118 9705
subst 9471 9474 8417 9693 9706
= 310 3613
= 267 1
+ 9457 8805
+ 6608 9710
+ 9456 9711
+ 160 9712
+ 9465 9050
+ 9464 9714
+ 9463 9715
+ 263 9716
= 9717 1
+ 8805 159
+ 9457 9719
+ 6608 9720
+ 9456 9721
+ 158 9722
+ 9050 262
+ 9465 9724
+ 9464 9725
+ 9463 9726
+ 261 9727
= 9728 1
+ 158 9721
+ 9456 9730
+ 261 9726
+ 9463 9732
+ 9463 1
= 9733 9734
= 9732 1
+ 158 9720
+ 6608 9737
+ 261 9725
+ 9464 9739
+ 9464 1
= 9740 9741
= 9739 1
+ 158 9719
+ 9457 9744
+ 261 9724
+ 9465 9746
+ 9465 1
= 9747 9748
+ 9050 1
+ 261 9750
+ 261 1
+ 9050 9752
= 9751 9753
+ 340 8
+ 340 1
+ 5 9756
= 9755 9757
all 9758
spec 34 158 218
spec 9759 8805 9760
spec 9754 159 9761
refl 9745
law 9763
subst 9749 9744 9458 9762 9764
+ 261 9748
+ 9465 9752
= 9766 9767
spec 9759 9457 9760
spec 9768 9719 9769
subst 9743 9745 9459 9765 9770
refl 9738
law 9772
subst 9742 9737 9459 9771 9773
+ 261 9741
+ 9464 9752
= 9775 9776
spec 9759 6608 9760
spec 9777 9720 9778
subst 9736 9738 9460 9774 9779
refl 9731
law 9781
subst 9735 9730 9460 9780 9782
+ 261 9734
+ 9463 9752
= 9784 9785
spec 9759 9456 9760
spec 9786 9721 9787
subst 9729 9731 9461 9783 9788
+ 159 9712
+ 158 9790
+ 262 9716
+ 261 9792
= 9793 9752
= 9792 1
+ 159 9711
+ 9456 9796
+ 262 9715
+ 9463 9798
= 9799 9734
= 9798 1
+ 159 9710
+ 6608 9802
+ 262 9714
+ 9464 9804
= 9805 9741
= 9804 1
+ 159 8805
+ 9457 9808
+ 262 9050
+ 9465 9810
= 9811 9748
+ 1 262
= 7160 9813
spec 15 159 218
spec 9814 8805 9815
refl 9809
law 9817
subst 9812 9808 9719 9816 9818
+ 262 9748
+ 9465 7160
= 9820 9821
+ 341 8
+ 341 1
+ 5 9824
= 9823 9825
all 9826
spec 34 159 218
spec 9827 9457 9828
spec 9822 8805 9829
subst 9807 9809 9720 9819 9830
refl 9803
law 9832
subst 9806 9802 9720 9831 9833
+ 262 9741
+ 9464 7160
= 9835 9836
spec 9827 6608 9828
spec 9837 9710 9838
subst 9801 9803 9721 9834 9839
refl 9797
law 9841
subst 9800 9796 9721 9840 9842
+ 262 9734
+ 9463 7160
= 9844 9845
spec 9827 9456 9828
spec 9846 9711 9847
subst 9795 9797 9722 9843 9848
refl 9791
law 9850
subst 9794 9790 9722 9849 9851
+ 263 1
+ 261 7160
= 9853 9854
+ 9545 1
= 9856 9755
all 9857
spec 23 158 218
spec 9858 159 9859
spec 9855 9712 9860
subst 9718 9791 9723 9852 9861
subst 9718 9723 9461 9789 9862
= 267 9853
= 266 1
+ 6608 9457
+ 9456 8805
+ 9866 9867
+ 9464 9465
+ 9463 9050
+ 9869 9870
= 9871 1
+ 9456 9710
+ 6608 9873
+ 9464 9734
+ 9463 9741
= 9875 9876
+ 9658 8
+ 9658 1
+ 5 9879
= 9878 9880
all 9881
spec 34 6608 218
spec 9882 9456 9883
spec 9877 9710 9884
+ 9457 9867
+ 6608 9886
+ 9465 9870
+ 9464 9888
= 9889 9741
+ 9465 9734
+ 9463 9748
= 9891 9892
+ 9619 8
+ 9619 1
+ 5 9895
= 9894 9896
all 9897
spec 34 9457 218
spec 9898 9456 9899
spec 9893 8805 9900
refl 9887
law 9902
subst 9890 9886 9873 9901 9903
+ 9869 1
+ 9464 9748
= 9905 9906
+ 9659 1
= 9908 9878
all 9909
spec 23 6608 218
spec 9910 9457 9911
spec 9907 9867 9912
subst 9872 9887 9874 9904 9913
subst 9872 9874 9712 9885 9914
+ 9866 162
+ 9869 265
= 9917 9905
= 265 1
* 145 151
+ 9920 9278
* 253 152
* 253 143
+ 9922 9923
= 9924 1
+ 9456 9278
+ 9463 9923
= 9927 9734
= 9923 1
* 17 3493
= 9930 61
refl 9311
law 9932
subst 9931 3412 330 3499 9933
* 6522 79
spec 6527 79 6533
* 6537 120
= 9937 171
refl 9319
law 9939
subst 9938 6535 6522 6541 9940
= 1 9937
spec 6548 79 6549
subst 9942 9319 9278 9943 9940
subst 9929 9319 9935 9941 9944
subst 9929 9935 9311 9936 9945
subst 9929 9311 8805 9934 9946
refl 9926
law 9948
subst 9928 9278 8805 9947 9949
+ 1 9923
= 9924 9951
= 9922 1
* 1 3543
* 5 3545
= 9955 50
refl 9954
law 9957
subst 9956 3543 340 3548 9958
* 3391 81
spec 6669 81 6671
* 3390 81
* 3423 79
= 9963 147
refl 9962
law 9965
subst 9964 3390 3391 6677 9966
= 1 9963
spec 3426 81 6682
subst 9968 9962 9920 9969 9966
subst 9953 9962 9960 9967 9970
subst 9953 9960 9954 9961 9971
subst 9953 9954 9456 9959 9972
refl 9921
law 9974
subst 9952 9920 9456 9973 9975
subst 9925 9926 9867 9950 9976
* 253 9334
+ 9922 3449
= 9978 9979
spec 3586 151 3587
spec 9980 152 9981
subst 9919 9921 9867 9977 9982
refl 9916
law 9984
subst 9918 162 9867 9983 9985
+ 1 265
= 266 9987
= 264 1
* 150 9347
* 145 9349
= 9991 1
* 150 147
* 150 146
+ 9993 9994
* 145 179
* 145 168
+ 9996 9997
= 9998 1
+ 6608 9994
+ 9464 9997
= 10001 9741
= 9997 1
* 5 3410
* 17 3412
= 10005 61
refl 10004
law 10007
subst 10006 3410 251 3415 10008
* 277 81
spec 7757 81 7758
* 7760 81
* 6446 79
= 10013 147
refl 10012
law 10015
subst 10014 7760 277 7764 10016
= 1 10013
spec 7771 81 7772
subst 10018 10012 9994 10019 10016
subst 10003 10012 10010 10017 10020
subst 10003 10010 10004 10011 10021
subst 10003 10004 9457 10009 10022
refl 10000
law 10024
subst 10002 9994 9457 10023 10025
+ 1 9997
= 9998 10027
= 9996 1
* 1 3385
* 5 3387
= 10031 50
refl 10030
law 10033
subst 10032 3385 341 3394 10034
* 3613 79
spec 7885 79 7886
* 3612 79
* 6535 120
= 10039 171
refl 10038
law 10041
subst 10040 3612 3613 7891 10042
= 1 10039
spec 7898 79 7899
subst 10044 10038 9993 10045 10042
subst 10029 10038 10036 10043 10046
subst 10029 10036 10030 10037 10047
subst 10029 10030 6608 10035 10048
refl 9995
law 10050
subst 10028 9993 6608 10049 10051
subst 9999 10000 9866 10026 10052
* 145 9413
+ 9996 3390
= 10054 10055
spec 3452 147 3453
spec 10056 146 10057
subst 9992 9995 9866 10053 10058
= 264 3390
refl 161
law 10061
subst 10060 148 9347 9425 10062
subst 9989 9990 9866 10059 10063
refl 163
law 10065
subst 9988 161 9866 10064 10066
subst 9865 9916 9868 9986 10067
subst 9865 9868 9712 9915 10068
refl 164
law 10070
subst 9864 163 9712 10069 10071
subst 9709 9713 9461 9863 10072
refl 209
law 10074
subst 9708 164 9461 10073 10075
subst 9455 9462 8417 9707 10076
refl 211
law 10078
subst 9454 209 8417 10077 10079
subst 8412 8793 8423 9452 10080
subst 8412 8423 4099 8792 10081
refl 215
law 10083
subst 8411 211 4099 10082 10084
subst 4089 5645 4115 8409 10085
subst 4089 4115 705 5644 10086
refl 249
law 10088
subst 4088 215 705 10087 10089
subst 678 2455 717 4086 10090
subst 678 717 676 2454 10091
subst 677 249 676 10092 10089
+ 613 716
+ 612 10094
+ 611 10095
+ 610 10096
+ 609 10097
+ 608 10098
+ 607 10099
+ 606 10100
+ 605 10101
+ 603 10102
+ 601 10103
+ 599 10104
+ 597 10105
+ 595 10106
+ 593 10107
+ 591 10108
+ 10109 689
+ 739 796
+ 738 10111
+ 737 10112
+ 736 10113
+ 735 10114
+ 734 10115
+ 733 10116
+ 732 10117
+ 731 10118
+ 729 10119
+ 727 10120
+ 725 10121
+ 723 10122
+ 721 10123
+ 719 10124
+ 613 10125
+ 10126 760
= 10127 1
+ 10108 689
+ 591 10129
+ 10125 760
+ 613 10131
= 10132 803
= 10131 1
+ 10107 689
+ 593 10135
+ 10124 760
+ 719 10137
= 10138 810
= 10137 1
+ 10106 689
+ 595 10141
+ 10123 760
+ 721 10143
= 10144 817
= 10143 1
+ 10105 689
+ 597 10147
+ 10122 760
+ 723 10149
= 10150 824
= 10149 1
+ 10104 689
+ 599 10153
+ 10121 760
+ 725 10155
= 10156 831
= 10155 1
+ 10103 689
+ 601 10159
+ 10120 760
+ 727 10161
= 10162 838
= 10161 1
+ 10102 689
+ 603 10165
+ 10119 760
+ 729 10167
= 10168 845
= 10167 1
+ 10101 689
+ 605 10171
+ 10118 760
+ 731 10173
= 10174 852
= 10173 1
+ 10100 689
+ 606 10177
+ 10117 760
+ 732 10179
= 10180 859
= 10179 1
+ 10099 689
+ 607 10183
+ 10116 760
+ 733 10185
= 10186 866
= 10185 1
+ 10098 689
+ 608 10189
+ 10115 760
+ 734 10191
= 10192 873
= 10191 1
+ 10097 689
+ 609 10195
+ 10114 760
+ 735 10197
= 10198 880
= 10197 1
+ 10096 689
+ 610 10201
+ 10113 760
+ 736 10203
= 10204 887
= 10203 1
+ 10095 689
+ 611 10207
+ 10112 760
+ 737 10209
= 10210 894
= 10209 1
+ 10094 689
+ 612 10213
+ 10111 760
+ 738 10215
= 10216 901
= 10215 1
+ 716 689
+ 613 10219
+ 796 760
+ 739 10221
= 10222 908
= 10221 1
+ 615 658
+ 617 10225
+ 777 915
+ 634 949
= 10227 10228
* 81 1311
+ 10230 8
+ 10230 1
+ 5 10232
= 10231 10233
all 10234
spec 34 617 218
spec 10235 615 10236
spec 10229 658 10237
+ 715 689
+ 617 10239
+ 795 760
+ 777 10241
= 10242 949
= 10241 1
+ 615 657
+ 619 10245
+ 778 915
+ 634 956
= 10247 10248
* 81 726
+ 10250 8
+ 10250 1
+ 5 10252
= 10251 10253
all 10254
spec 34 619 218
spec 10255 615 10256
spec 10249 657 10257
+ 714 689
+ 619 10259
+ 794 760
+ 778 10261
= 10262 956
= 10261 1
+ 615 656
+ 619 10265
spec 10249 656 10257
+ 713 689
+ 619 10268
+ 793 760
+ 778 10270
= 10271 956
= 10270 1
+ 623 652
+ 621 10274
+ 621 10275
+ 615 10276
+ 625 10277
+ 743 936
+ 741 10279
+ 741 10280
+ 634 10281
+ 779 10282
= 10283 1
+ 625 10276
+ 615 10285
+ 779 10281
+ 634 10287
= 10288 915
= 10287 1
+ 625 10275
+ 621 10291
+ 779 10280
+ 741 10293
= 10294 959
= 10293 1
+ 625 10274
+ 621 10297
+ 779 10279
+ 741 10299
= 10300 959
+ 779 1050
+ 743 1111
= 10302 10303
* 81 1661
+ 10305 8
+ 10305 1
+ 5 10307
= 10306 10308
all 10309
spec 34 625 218
spec 10310 623 10311
spec 10304 652 10312
refl 10298
law 10314
subst 10301 10297 654 10313 10315
+ 779 959
+ 741 1111
= 10317 10318
spec 10310 621 10311
spec 10319 10274 10320
subst 10296 10298 655 10316 10321
refl 10292
law 10323
subst 10295 10291 655 10322 10324
spec 10319 10275 10320
subst 10290 10292 656 10325 10326
refl 10286
law 10328
subst 10289 10285 656 10327 10329
+ 779 915
+ 634 1111
= 10331 10332
spec 10310 615 10311
spec 10333 10276 10334
subst 10284 10286 10265 10330 10335
+ 712 689
+ 625 10337
+ 792 760
+ 779 10339
= 10340 1111
= 10339 1
+ 626 650
+ 623 10343
+ 621 10344
+ 621 10345
+ 615 10346
+ 627 10347
+ 637 934
+ 743 10349
+ 741 10350
+ 741 10351
+ 634 10352
+ 780 10353
= 10354 1
+ 627 10346
+ 615 10356
+ 780 10352
+ 634 10358
= 10359 915
= 10358 1
+ 627 10345
+ 621 10362
+ 780 10351
+ 741 10364
= 10365 959
= 10364 1
+ 627 10344
+ 621 10368
+ 780 10350
+ 741 10370
= 10371 959
= 10370 1
+ 627 10343
+ 623 10374
+ 780 10349
+ 743 10376
= 10377 1050
+ 780 1113
+ 637 1196
= 10379 10380
* 81 375
+ 10382 8
+ 10382 1
+ 5 10384
= 10383 10385
all 10386
spec 34 627 218
spec 10387 626 10388
spec 10381 650 10389
refl 10375
law 10391
subst 10378 10374 652 10390 10392
+ 780 1050
+ 743 1196
= 10394 10395
spec 10387 623 10388
spec 10396 10343 10397
subst 10373 10375 10274 10393 10398
refl 10369
law 10400
subst 10372 10368 10274 10399 10401
+ 780 959
+ 741 1196
= 10403 10404
spec 10387 621 10388
spec 10405 10344 10406
subst 10367 10369 10275 10402 10407
refl 10363
law 10409
subst 10366 10362 10275 10408 10410
spec 10405 10345 10406
subst 10361 10363 10276 10411 10412
refl 10357
law 10414
subst 10360 10356 10276 10413 10415
+ 780 915
+ 634 1196
= 10417 10418
spec 10387 615 10388
spec 10419 10346 10420
subst 10355 10357 10277 10416 10421
+ 711 689
+ 627 10423
+ 791 760
+ 780 10425
= 10426 1196
= 10425 1
+ 626 649
+ 623 10429
+ 621 10430
+ 621 10431
+ 615 10432
+ 627 10433
+ 637 933
+ 743 10435
+ 741 10436
+ 741 10437
+ 634 10438
+ 780 10439
= 10440 1
+ 627 10432
+ 615 10442
+ 780 10438
+ 634 10444
= 10445 915
= 10444 1
+ 627 10431
+ 621 10448
+ 780 10437
+ 741 10450
= 10451 959
= 10450 1
+ 627 10430
+ 621 10454
+ 780 10436
+ 741 10456
= 10457 959
= 10456 1
+ 627 10429
+ 623 10460
+ 780 10435
+ 743 10462
= 10463 1050
spec 10381 649 10389
refl 10461
law 10466
subst 10464 10460 10343 10465 10467
spec 10396 10429 10397
subst 10459 10461 10344 10468 10469
refl 10455
law 10471
subst 10458 10454 10344 10470 10472
spec 10405 10430 10406
subst 10453 10455 10345 10473 10474
refl 10449
law 10476
subst 10452 10448 10345 10475 10477
spec 10405 10431 10406
subst 10447 10449 10346 10478 10479
refl 10443
law 10481
subst 10446 10442 10346 10480 10482
spec 10419 10432 10420
subst 10441 10443 10347 10483 10484
+ 710 689
+ 627 10486
+ 790 760
+ 780 10488
= 10489 1196
= 10488 1
+ 628 647
+ 626 10492
+ 623 10493
+ 621 10494
+ 621 10495
+ 615 10496
+ 629 10497
+ 744 931
+ 637 10499
+ 743 10500
+ 741 10501
+ 741 10502
+ 634 10503
+ 781 10504
= 10505 1
+ 629 10496
+ 615 10507
+ 781 10503
+ 634 10509
= 10510 915
= 10509 1
+ 629 10495
+ 621 10513
+ 781 10502
+ 741 10515
= 10516 959
= 10515 1
+ 629 10494
+ 621 10519
+ 781 10501
+ 741 10521
= 10522 959
= 10521 1
+ 629 10493
+ 623 10525
+ 781 10500
+ 743 10527
= 10528 1050
= 10527 1
+ 629 10492
+ 626 10531
+ 781 10499
+ 637 10533
= 10534 1113
+ 781 1199
+ 744 1306
= 10536 10537
spec 2524 628 2525
spec 10538 647 10539
refl 10532
law 10541
subst 10535 10531 649 10540 10542
+ 781 1113
+ 637 1306
= 10544 10545
spec 2524 626 2525
spec 10546 10492 10547
subst 10530 10532 10429 10543 10548
refl 10526
law 10550
subst 10529 10525 10429 10549 10551
+ 781 1050
+ 743 1306
= 10553 10554
spec 2524 623 2525
spec 10555 10493 10556
subst 10524 10526 10430 10552 10557
refl 10520
law 10559
subst 10523 10519 10430 10558 10560
+ 781 959
+ 741 1306
= 10562 10563
spec 2524 621 2525
spec 10564 10494 10565
subst 10518 10520 10431 10561 10566
refl 10514
law 10568
subst 10517 10513 10431 10567 10569
spec 10564 10495 10565
subst 10512 10514 10432 10570 10571
refl 10508
law 10573
subst 10511 10507 10432 10572 10574
+ 781 915
+ 634 1306
= 10576 10577
spec 2524 615 2525
spec 10578 10496 10579
subst 10506 10508 10433 10575 10580
+ 709 689
+ 629 10582
+ 789 760
+ 781 10584
= 10585 1306
= 10584 1
+ 631 643
+ 631 10588
+ 630 10589
+ 628 10590
+ 626 10591
+ 623 10592
+ 621 10593
+ 621 10594
+ 615 10595
+ 632 10596
+ 747 927
+ 747 10598
+ 746 10599
+ 744 10600
+ 637 10601
+ 743 10602
+ 741 10603
+ 741 10604
+ 634 10605
+ 782 10606
= 10607 1
+ 632 10595
+ 615 10609
+ 782 10605
+ 634 10611
= 10612 915
= 10611 1
+ 632 10594
+ 621 10615
+ 782 10604
+ 741 10617
= 10618 959
= 10617 1
+ 632 10593
+ 621 10621
+ 782 10603
+ 741 10623
= 10624 959
= 10623 1
+ 632 10592
+ 623 10627
+ 782 10602
+ 743 10629
= 10630 1050
= 10629 1
+ 632 10591
+ 626 10633
+ 782 10601
+ 637 10635
= 10636 1113
= 10635 1
+ 632 10590
+ 628 10639
+ 782 10600
+ 744 10641
= 10642 1199
= 10641 1
+ 632 10589
+ 630 10645
+ 782 10599
+ 746 10647
= 10648 1308
= 10647 1
+ 632 10588
+ 631 10651
+ 782 10598
+ 747 10653
= 10654 1426
+ 782 1426
+ 747 1648
= 10656 10657
spec 2623 631 2624
spec 10658 643 10659
refl 10652
law 10661
subst 10655 10651 645 10660 10662
spec 10658 10588 10659
subst 10650 10652 646 10663 10664
refl 10646
law 10666
subst 10649 10645 646 10665 10667
+ 782 1308
+ 746 1648
= 10669 10670
spec 2623 630 2624
spec 10671 10589 10672
subst 10644 10646 647 10668 10673
refl 10640
law 10675
subst 10643 10639 647 10674 10676
+ 782 1199
+ 744 1648
= 10678 10679
spec 2623 628 2624
spec 10680 10590 10681
subst 10638 10640 10492 10677 10682
refl 10634
law 10684
subst 10637 10633 10492 10683 10685
+ 782 1113
+ 637 1648
= 10687 10688
spec 2623 626 2624
spec 10689 10591 10690
subst 10632 10634 10493 10686 10691
refl 10628
law 10693
subst 10631 10627 10493 10692 10694
+ 782 1050
+ 743 1648
= 10696 10697
spec 2623 623 2624
spec 10698 10592 10699
subst 10626 10628 10494 10695 10700
refl 10622
law 10702
subst 10625 10621 10494 10701 10703
+ 782 959
+ 741 1648
= 10705 10706
spec 2623 621 2624
spec 10707 10593 10708
subst 10620 10622 10495 10704 10709
refl 10616
law 10711
subst 10619 10615 10495 10710 10712
spec 10707 10594 10708
subst 10614 10616 10496 10713 10714
refl 10610
law 10716
subst 10613 10609 10496 10715 10717
+ 782 915
+ 634 1648
= 10719 10720
spec 2623 615 2624
spec 10721 10595 10722
subst 10608 10610 10497 10718 10723
+ 708 689
+ 632 10725
+ 788 760
+ 782 10727
= 10728 1648
= 10727 1
+ 631 642
+ 631 10731
+ 630 10732
+ 628 10733
+ 626 10734
+ 623 10735
+ 621 10736
+ 621 10737
+ 615 10738
+ 632 10739
+ 747 926
+ 747 10741
+ 746 10742
+ 744 10743
+ 637 10744
+ 743 10745
+ 741 10746
+ 741 10747
+ 634 10748
+ 782 10749
= 10750 1
+ 632 10738
+ 615 10752
+ 782 10748
+ 634 10754
= 10755 915
= 10754 1
+ 632 10737
+ 621 10758
+ 782 10747
+ 741 10760
= 10761 959
= 10760 1
+ 632 10736
+ 621 10764
+ 782 10746
+ 741 10766
= 10767 959
= 10766 1
+ 632 10735
+ 623 10770
+ 782 10745
+ 743 10772
= 10773 1050
= 10772 1
+ 632 10734
+ 626 10776
+ 782 10744
+ 637 10778
= 10779 1113
= 10778 1
+ 632 10733
+ 628 10782
+ 782 10743
+ 744 10784
= 10785 1199
= 10784 1
+ 632 10732
+ 630 10788
+ 782 10742
+ 746 10790
= 10791 1308
= 10790 1
+ 632 10731
+ 631 10794
+ 782 10741
+ 747 10796
= 10797 1426
spec 10658 642 10659
refl 10795
law 10800
subst 10798 10794 10588 10799 10801
spec 10658 10731 10659
subst 10793 10795 10589 10802 10803
refl 10789
law 10805
subst 10792 10788 10589 10804 10806
spec 10671 10732 10672
subst 10787 10789 10590 10807 10808
refl 10783
law 10810
subst 10786 10782 10590 10809 10811
spec 10680 10733 10681
subst 10781 10783 10591 10812 10813
refl 10777
law 10815
subst 10780 10776 10591 10814 10816
spec 10689 10734 10690
subst 10775 10777 10592 10817 10818
refl 10771
law 10820
subst 10774 10770 10592 10819 10821
spec 10698 10735 10699
subst 10769 10771 10593 10822 10823
refl 10765
law 10825
subst 10768 10764 10593 10824 10826
spec 10707 10736 10708
subst 10763 10765 10594 10827 10828
refl 10759
law 10830
subst 10762 10758 10594 10829 10831
spec 10707 10737 10708
subst 10757 10759 10595 10832 10833
refl 10753
law 10835
subst 10756 10752 10595 10834 10836
spec 10721 10738 10722
subst 10751 10753 10596 10837 10838
+ 707 689
+ 632 10840
+ 787 760
+ 782 10842
= 10843 1648
= 10842 1
+ 631 641
+ 631 10846
+ 630 10847
+ 628 10848
+ 626 10849
+ 623 10850
+ 621 10851
+ 621 10852
+ 615 10853
+ 633 10854
+ 747 925
+ 747 10856
+ 746 10857
+ 744 10858
+ 637 10859
+ 743 10860
+ 741 10861
+ 741 10862
+ 634 10863
+ 783 10864
= 10865 1
+ 633 10853
+ 615 10867
+ 783 10863
+ 634 10869
= 10870 915
= 10869 1
+ 633 10852
+ 621 10873
+ 783 10862
+ 741 10875
= 10876 959
= 10875 1
+ 633 10851
+ 621 10879
+ 783 10861
+ 741 10881
= 10882 959
= 10881 1
+ 633 10850
+ 623 10885
+ 783 10860
+ 743 10887
= 10888 1050
= 10887 1
+ 633 10849
+ 626 10891
+ 783 10859
+ 637 10893
= 10894 1113
= 10893 1
+ 633 10848
+ 628 10897
+ 783 10858
+ 744 10899
= 10900 1199
= 10899 1
+ 633 10847
+ 630 10903
+ 783 10857
+ 746 10905
= 10906 1308
= 10905 1
+ 633 10846
+ 631 10909
+ 783 10856
+ 747 10911
= 10912 1426
+ 783 1426
+ 747 1656
= 10914 10915
spec 2798 631 2799
spec 10916 641 10917
refl 10910
law 10919
subst 10913 10909 10731 10918 10920
spec 10916 10846 10917
subst 10908 10910 10732 10921 10922
refl 10904
law 10924
subst 10907 10903 10732 10923 10925
+ 783 1308
+ 746 1656
= 10927 10928
spec 2798 630 2799
spec 10929 10847 10930
subst 10902 10904 10733 10926 10931
refl 10898
law 10933
subst 10901 10897 10733 10932 10934
+ 783 1199
+ 744 1656
= 10936 10937
spec 2798 628 2799
spec 10938 10848 10939
subst 10896 10898 10734 10935 10940
refl 10892
law 10942
subst 10895 10891 10734 10941 10943
+ 783 1113
+ 637 1656
= 10945 10946
spec 2798 626 2799
spec 10947 10849 10948
subst 10890 10892 10735 10944 10949
refl 10886
law 10951
subst 10889 10885 10735 10950 10952
+ 783 1050
+ 743 1656
= 10954 10955
spec 2798 623 2799
spec 10956 10850 10957
subst 10884 10886 10736 10953 10958
refl 10880
law 10960
subst 10883 10879 10736 10959 10961
+ 783 959
+ 741 1656
= 10963 10964
spec 2798 621 2799
spec 10965 10851 10966
subst 10878 10880 10737 10962 10967
refl 10874
law 10969
subst 10877 10873 10737 10968 10970
spec 10965 10852 10966
subst 10872 10874 10738 10971 10972
refl 10868
law 10974
subst 10871 10867 10738 10973 10975
+ 783 915
+ 634 1656
= 10977 10978
spec 2798 615 2799
spec 10979 10853 10980
subst 10866 10868 10739 10976 10981
+ 706 689
+ 633 10983
+ 786 760
+ 783 10985
= 10986 1656
= 10985 1
+ 634 639
+ 631 10989
+ 631 10990
+ 630 10991
+ 628 10992
+ 626 10993
+ 623 10994
+ 621 10995
+ 621 10996
+ 615 10997
+ 635 10998
+ 749 923
+ 747 11000
+ 747 11001
+ 746 11002
+ 744 11003
+ 637 11004
+ 743 11005
+ 741 11006
+ 741 11007
+ 634 11008
+ 784 11009
= 11010 1
+ 635 10997
+ 615 11012
+ 784 11008
+ 634 11014
= 11015 915
= 11014 1
+ 635 10996
+ 621 11018
+ 784 11007
+ 741 11020
= 11021 959
= 11020 1
+ 635 10995
+ 621 11024
+ 784 11006
+ 741 11026
= 11027 959
= 11026 1
+ 635 10994
+ 623 11030
+ 784 11005
+ 743 11032
= 11033 1050
= 11032 1
+ 635 10993
+ 626 11036
+ 784 11004
+ 637 11038
= 11039 1113
= 11038 1
+ 635 10992
+ 628 11042
+ 784 11003
+ 744 11044
= 11045 1199
= 11044 1
+ 635 10991
+ 630 11048
+ 784 11002
+ 746 11050
= 11051 1308
= 11050 1
+ 635 10990
+ 631 11054
+ 784 11001
+ 747 11056
= 11057 1426
= 11056 1
+ 635 10989
+ 631 11060
+ 784 11000
+ 747 11062
= 11063 1426
+ 784 1658
+ 749 1830
= 11065 11066
spec 2897 634 2898
spec 11067 639 11068
refl 11061
law 11070
subst 11064 11060 641 11069 11071
+ 784 1426
+ 747 1830
= 11073 11074
spec 2897 631 2898
spec 11075 10989 11076
subst 11059 11061 10846 11072 11077
refl 11055
law 11079
subst 11058 11054 10846 11078 11080
spec 11075 10990 11076
subst 11053 11055 10847 11081 11082
refl 11049
law 11084
subst 11052 11048 10847 11083 11085
+ 784 1308
+ 746 1830
= 11087 11088
spec 2897 630 2898
spec 11089 10991 11090
subst 11047 11049 10848 11086 11091
refl 11043
law 11093
subst 11046 11042 10848 11092 11094
+ 784 1199
+ 744 1830
= 11096 11097
spec 2897 628 2898
spec 11098 10992 11099
subst 11041 11043 10849 11095 11100
refl 11037
law 11102
subst 11040 11036 10849 11101 11103
+ 784 1113
+ 637 1830
= 11105 11106
spec 2897 626 2898
spec 11107 10993 11108
subst 11035 11037 10850 11104 11109
refl 11031
law 11111
subst 11034 11030 10850 11110 11112
+ 784 1050
+ 743 1830
= 11114 11115
spec 2897 623 2898
spec 11116 10994 11117
subst 11029 11031 10851 11113 11118
refl 11025
law 11120
subst 11028 11024 10851 11119 11121
+ 784 959
+ 741 1830
= 11123 11124
spec 2897 621 2898
spec 11125 10995 11126
subst 11023 11025 10852 11122 11127
refl 11019
law 11129
subst 11022 11018 10852 11128 11130
spec 11125 10996 11126
subst 11017 11019 10853 11131 11132
refl 11013
law 11134
subst 11016 11012 10853 11133 11135
+ 784 915
+ 634 1830
= 11137 11138
spec 2897 615 2898
spec 11139 10997 11140
subst 11011 11013 10854 11136 11141
+ 637 689
+ 635 11143
+ 785 760
+ 784 11145
= 11146 1830
= 11145 1
+ 637 688
+ 615 11149
+ 785 759
+ 634 11151
= 11152 915
= 11151 1
+ 637 687
+ 621 11155
+ 785 758
+ 741 11157
= 11158 959
= 11157 1
+ 637 686
+ 621 11161
+ 785 757
+ 741 11163
= 11164 959
= 11163 1
+ 637 685
+ 623 11167
+ 785 756
+ 743 11169
= 11170 1050
= 11169 1
+ 637 684
+ 626 11173
+ 785 755
+ 637 11175
= 11176 1113
= 11175 1
+ 637 683
+ 628 11179
+ 785 754
+ 744 11181
= 11182 1199
= 11181 1
+ 637 682
+ 630 11185
+ 785 753
+ 746 11187
= 11188 1308
= 11187 1
+ 637 681
+ 631 11191
+ 785 752
+ 747 11193
= 11194 1426
= 11193 1
+ 637 680
+ 631 11197
+ 785 751
+ 747 11199
= 11200 1426
= 11199 1
+ 637 679
+ 634 11203
+ 785 750
+ 749 11205
= 11206 1658
= 11205 1
+ 637 636
+ 636 11209
+ 785 594
+ 594 11211
= 11212 1832
spec 2974 636 2975
refl 11210
law 11215
subst 11213 11209 638 11214 11216
+ 785 1832
+ 594 1117
= 11218 11219
spec 2988 636 2989
spec 11220 636 11221
subst 11208 11210 639 11217 11222
refl 11204
law 11224
subst 11207 11203 639 11223 11225
+ 785 1658
+ 749 1117
= 11227 11228
spec 2988 634 2989
spec 11229 679 11230
subst 11202 11204 10989 11226 11231
refl 11198
law 11233
subst 11201 11197 10989 11232 11234
+ 785 1426
+ 747 1117
= 11236 11237
spec 2988 631 2989
spec 11238 680 11239
subst 11196 11198 10990 11235 11240
refl 11192
law 11242
subst 11195 11191 10990 11241 11243
spec 11238 681 11239
subst 11190 11192 10991 11244 11245
refl 11186
law 11247
subst 11189 11185 10991 11246 11248
+ 785 1308
+ 746 1117
= 11250 11251
spec 2988 630 2989
spec 11252 682 11253
subst 11184 11186 10992 11249 11254
refl 11180
law 11256
subst 11183 11179 10992 11255 11257
+ 785 1199
+ 744 1117
= 11259 11260
spec 2988 628 2989
spec 11261 683 11262
subst 11178 11180 10993 11258 11263
refl 11174
law 11265
subst 11177 11173 10993 11264 11266
+ 785 1113
+ 637 1117
= 11268 11269
spec 2988 626 2989
spec 11270 684 11271
subst 11172 11174 10994 11267 11272
refl 11168
law 11274
subst 11171 11167 10994 11273 11275
+ 785 1050
+ 743 1117
= 11277 11278
spec 2988 623 2989
spec 11279 685 11280
subst 11166 11168 10995 11276 11281
refl 11162
law 11283
subst 11165 11161 10995 11282 11284
+ 785 959
+ 741 1117
= 11286 11287
spec 2988 621 2989
spec 11288 686 11289
subst 11160 11162 10996 11285 11290
refl 11156
law 11292
subst 11159 11155 10996 11291 11293
spec 11288 687 11289
subst 11154 11156 10997 11294 11295
refl 11150
law 11297
subst 11153 11149 10997 11296 11298
+ 785 915
+ 634 1117
= 11300 11301
spec 2988 615 2989
spec 11302 688 11303
subst 11148 11150 10998 11299 11304
refl 11144
law 11306
subst 11147 11143 10998 11305 11307
spec 3030 689 3036
subst 10988 11144 10999 11308 11309
subst 10988 10999 10854 11142 11310
refl 10984
law 11312
subst 10987 10983 10854 11311 11313
spec 3045 689 3051
subst 10845 10984 10855 11314 11315
subst 10845 10855 10739 10982 11316
refl 10841
law 11318
subst 10844 10840 10739 11317 11319
spec 3060 689 3066
subst 10730 10841 10740 11320 11321
subst 10730 10740 10596 10839 11322
refl 10726
law 11324
subst 10729 10725 10596 11323 11325
spec 3075 689 3076
subst 10587 10726 10597 11326 11327
subst 10587 10597 10497 10724 11328
refl 10583
law 11330
subst 10586 10582 10497 11329 11331
spec 3085 689 3091
subst 10491 10583 10498 11332 11333
subst 10491 10498 10433 10581 11334
refl 10487
law 11336
subst 10490 10486 10433 11335 11337
+ 791 1
+ 780 3083
= 11339 11340
+ 10382 5
+ 11342 1
= 11343 10383
all 11344
spec 23 627 218
spec 11345 710 11346
spec 11341 689 11347
subst 10428 10487 10434 11338 11348
subst 10428 10434 10347 10485 11349
refl 10424
law 11351
subst 10427 10423 10347 11350 11352
+ 792 1
+ 780 11339
= 11354 11355
spec 11345 711 11346
spec 11356 689 11357
subst 10342 10424 10348 11353 11358
subst 10342 10348 10277 10422 11359
refl 10338
law 11361
subst 10341 10337 10277 11360 11362
+ 793 1
+ 779 11354
= 11364 11365
+ 10305 5
+ 11367 1
= 11368 10306
all 11369
spec 23 625 218
spec 11370 712 11371
spec 11366 689 11372
subst 10273 10338 10278 11363 11373
subst 10273 10278 10265 10336 11374
refl 10269
law 11376
subst 10272 10268 10265 11375 11377
+ 794 1
+ 778 11364
= 11379 11380
+ 10250 5
+ 11382 1
= 11383 10251
all 11384
spec 23 619 218
spec 11385 713 11386
spec 11381 689 11387
subst 10264 10269 10266 11378 11388
subst 10264 10266 10245 10267 11389
refl 10260
law 11391
subst 10263 10259 10245 11390 11392
+ 795 1
+ 778 11379
= 11394 11395
spec 11385 714 11386
spec 11396 689 11397
subst 10244 10260 10246 11393 11398
subst 10244 10246 10225 10258 11399
refl 10240
law 11401
subst 10243 10239 10225 11400 11402
+ 796 1
+ 777 11394
= 11404 11405
+ 10230 5
+ 11407 1
= 11408 10231
all 11409
spec 23 617 218
spec 11410 715 11411
spec 11406 689 11412
subst 10224 10240 10226 11403 11413
subst 10224 10226 660 10238 11414
refl 10220
law 11416
subst 10223 10219 660 11415 11417
+ 10111 1
+ 739 11404
= 11419 11420
spec 2205 716 2206
spec 11421 689 11422
subst 10218 10220 661 11418 11423
refl 10214
law 11425
subst 10217 10213 661 11424 11426
+ 10112 1
+ 738 11419
= 11428 11429
spec 2222 10094 2223
spec 11430 689 11431
subst 10212 10214 662 11427 11432
refl 10208
law 11434
subst 10211 10207 662 11433 11435
+ 10113 1
+ 737 11428
= 11437 11438
spec 2239 10095 2240
spec 11439 689 11440
subst 10206 10208 663 11436 11441
refl 10202
law 11443
subst 10205 10201 663 11442 11444
+ 10114 1
+ 736 11437
= 11446 11447
spec 2256 10096 2257
spec 11448 689 11449
subst 10200 10202 664 11445 11450
refl 10196
law 11452
subst 10199 10195 664 11451 11453
+ 10115 1
+ 735 11446
= 11455 11456
spec 2273 10097 2274
spec 11457 689 11458
subst 10194 10196 665 11454 11459
refl 10190
law 11461
subst 10193 10189 665 11460 11462
+ 10116 1
+ 734 11455
= 11464 11465
spec 2290 10098 2291
spec 11466 689 11467
subst 10188 10190 666 11463 11468
refl 10184
law 11470
subst 10187 10183 666 11469 11471
+ 10117 1
+ 733 11464
= 11473 11474
spec 2307 10099 2308
spec 11475 689 11476
subst 10182 10184 667 11472 11477
refl 10178
law 11479
subst 10181 10177 667 11478 11480
+ 10118 1
+ 732 11473
= 11482 11483
spec 2323 10100 2324
spec 11484 689 11485
subst 10176 10178 668 11481 11486
refl 10172
law 11488
subst 10175 10171 668 11487 11489
+ 10119 1
+ 731 11482
= 11491 11492
spec 2339 10101 2340
spec 11493 689 11494
subst 10170 10172 669 11490 11495
refl 10166
law 11497
subst 10169 10165 669 11496 11498
+ 10120 1
+ 729 11491
= 11500 11501
spec 2355 10102 2356
spec 11502 689 11503
subst 10164 10166 670 11499 11504
refl 10160
law 11506
subst 10163 10159 670 11505 11507
+ 10121 1
+ 727 11500
= 11509 11510
spec 2371 10103 2372
spec 11511 689 11512
subst 10158 10160 671 11508 11513
refl 10154
law 11515
subst 10157 10153 671 11514 11516
+ 10122 1
+ 725 11509
= 11518 11519
spec 2387 10104 2388
spec 11520 689 11521
subst 10152 10154 672 11517 11522
refl 10148
law 11524
subst 10151 10147 672 11523 11525
+ 10123 1
+ 723 11518
= 11527 11528
spec 2403 10105 2404
spec 11529 689 11530
subst 10146 10148 673 11526 11531
refl 10142
law 11533
subst 10145 10141 673 11532 11534
+ 10124 1
+ 721 11527
= 11536 11537
spec 2419 10106 2420
spec 11538 689 11539
subst 10140 10142 674 11535 11540
refl 10136
law 11542
subst 10139 10135 674 11541 11543
+ 10125 1
+ 719 11536
= 11545 11546
spec 2435 10107 2436
spec 11547 689 11548
subst 10134 10136 675 11544 11549
refl 10130
law 11551
subst 10133 10129 675 11550 11552
+ 10126 1
+ 613 11545
= 11554 11555
spec 2450 10108 2451
spec 11556 689 11557
subst 10128 10130 676 11553 11558
+ 10109 245
+ 10126 308
= 11561 11554
= 308 1
+ 626 628
+ 623 11564
+ 621 11565
+ 621 11566
+ 615 11567
+ 11568 683
+ 637 744
+ 743 11570
+ 741 11571
+ 741 11572
+ 634 11573
+ 11574 754
= 11575 1
+ 11567 683
+ 615 11577
+ 11573 754
+ 634 11579
= 11580 915
= 11579 1
+ 11566 683
+ 621 11583
+ 11572 754
+ 741 11585
= 11586 959
= 11585 1
+ 11565 683
+ 621 11589
+ 11571 754
+ 741 11591
= 11592 959
= 11591 1
+ 11564 683
+ 623 11595
+ 11570 754
+ 743 11597
= 11598 1050
+ 11570 1
= 11600 8633
spec 2131 628 2132
spec 11601 683 11602
refl 11596
law 11604
subst 11599 11595 685 11603 11605
+ 11571 1
+ 743 11600
= 11607 11608
spec 2146 11564 2147
spec 11609 683 11610
subst 11594 11596 686 11606 11611
refl 11590
law 11613
subst 11593 11589 686 11612 11614
+ 11572 1
+ 741 11607
= 11616 11617
spec 2161 11565 2162
spec 11618 683 11619
subst 11588 11590 687 11615 11620
refl 11584
law 11622
subst 11587 11583 687 11621 11623
+ 11573 1
+ 741 11616
= 11625 11626
spec 2161 11566 2162
spec 11627 683 11628
subst 11582 11584 688 11624 11629
refl 11578
law 11631
subst 11581 11577 688 11630 11632
+ 11574 1
+ 634 11625
= 11634 11635
spec 2187 11567 2188
spec 11636 683 11637
subst 11576 11578 689 11633 11638
+ 11568 244
+ 11574 307
= 11641 11634
= 307 1
* 82 3103
* 81 3109
= 11645 1
* 82 3102
+ 630 11647
* 81 3108
+ 746 11649
= 11650 1308
= 11649 1
* 82 3101
+ 631 11653
* 81 3107
+ 747 11655
= 11656 1426
= 11655 1
* 82 3100
+ 631 11659
* 81 3106
+ 747 11661
= 11662 1426
= 11661 1
* 82 3099
+ 634 11665
* 81 3105
+ 749 11667
= 11668 1658
* 81 3135
+ 594 99
= 11670 11671
spec 3678 233 3679
spec 11672 233 11673
refl 11666
law 11675
subst 11669 11665 679 11674 11676
* 81 3149
+ 749 99
= 11678 11679
spec 3678 624 3679
spec 11680 3099 11681
subst 11664 11666 680 11677 11682
refl 11660
law 11684
subst 11663 11659 680 11683 11685
* 81 3159
+ 747 99
= 11687 11688
spec 3678 618 3679
spec 11689 3100 11690
subst 11658 11660 681 11686 11691
refl 11654
law 11693
subst 11657 11653 681 11692 11694
spec 11689 3101 11690
subst 11652 11654 682 11695 11696
refl 11648
law 11698
subst 11651 11647 682 11697 11699
* 81 3174
+ 746 99
= 11701 11702
spec 3678 616 3679
spec 11703 3102 11704
subst 11646 11648 683 11700 11705
= 307 99
refl 244
law 11708
subst 11707 239 3103 3624 11709
subst 11643 11644 683 11706 11710
refl 11640
law 11712
subst 11642 244 683 11711 11713
+ 1 307
= 308 11715
= 299 1
* 17 3639
* 82 3645
= 11719 1
* 17 3638
+ 615 11721
* 82 3644
+ 634 11723
= 11724 915
= 11723 1
* 17 3637
+ 621 11727
* 82 3643
+ 741 11729
= 11730 959
= 11729 1
* 17 3636
+ 621 11733
* 82 3642
+ 741 11735
= 11736 959
= 11735 1
* 17 3635
+ 623 11739
* 82 3641
+ 743 11741
= 11742 1050
* 82 3671
+ 637 101
= 11744 11745
spec 3142 220 3143
spec 11746 219 11747
refl 11740
law 11749
subst 11743 11739 11564 11748 11750
* 82 3685
+ 743 101
= 11752 11753
spec 3142 622 3143
spec 11754 3635 11755
subst 11738 11740 11565 11751 11756
refl 11734
law 11758
subst 11737 11733 11565 11757 11759
* 82 3695
+ 741 101
= 11761 11762
spec 3142 620 3143
spec 11763 3636 11764
subst 11732 11734 11566 11760 11765
refl 11728
law 11767
subst 11731 11727 11566 11766 11768
spec 11763 3637 11764
subst 11726 11728 11567 11769 11770
refl 11722
law 11772
subst 11725 11721 11567 11771 11773
* 82 3710
+ 634 101
= 11775 11776
spec 3142 614 3143
spec 11777 3638 11778
subst 11720 11722 11568 11774 11779
= 299 101
refl 243
law 11782
subst 11781 231 3639 4074 11783
subst 11717 11718 11568 11780 11784
refl 245
law 11786
subst 11716 243 11568 11785 11787
subst 11563 11640 11569 11714 11788
subst 11563 11569 689 11639 11789
refl 11560
law 11791
subst 11562 245 689 11790 11792
+ 1 308
= 309 11794
= 288 1
+ 612 2747
+ 611 11797
+ 609 11798
+ 606 11799
+ 605 11800
+ 599 11801
+ 595 11802
+ 593 11803
+ 632 633
+ 632 11805
+ 629 11806
+ 625 11807
+ 619 11808
+ 619 11809
+ 617 11810
+ 613 11811
+ 610 11812
+ 608 11813
+ 607 11814
+ 603 11815
+ 601 11816
+ 597 11817
+ 591 11818
+ 11804 11819
+ 738 2754
+ 737 11821
+ 735 11822
+ 732 11823
+ 731 11824
+ 725 11825
+ 721 11826
+ 719 11827
+ 782 783
+ 782 11829
+ 781 11830
+ 779 11831
+ 778 11832
+ 778 11833
+ 777 11834
+ 739 11835
+ 736 11836
+ 734 11837
+ 733 11838
+ 729 11839
+ 727 11840
+ 723 11841
+ 613 11842
+ 11828 11843
= 11844 1
+ 591 10107
+ 593 11846
+ 719 803
+ 613 810
= 11848 11849
+ 2430 1
+ 5 11851
= 2433 11852
all 11853
spec 34 593 218
spec 11854 591 11855
spec 11850 10107 11856
+ 11803 11819
+ 593 11858
+ 11827 11843
+ 719 11860
= 11861 810
= 11860 1
+ 591 10106
+ 595 11864
+ 721 803
+ 613 817
= 11866 11867
spec 5688 591 5689
spec 11868 10106 11869
+ 11802 11819
+ 595 11871
+ 11826 11843
+ 721 11873
= 11874 817
= 11873 1
+ 597 10104
+ 591 11877
+ 599 11878
+ 723 10121
+ 613 11880
+ 725 11881
= 11882 1
+ 599 11877
+ 591 11884
+ 725 11880
+ 613 11886
= 11887 803
+ 725 824
+ 723 831
= 11889 11890
spec 5706 597 5707
spec 11891 10104 11892
refl 11885
law 11894
subst 11888 11884 10106 11893 11895
+ 725 803
+ 613 831
= 11897 11898
spec 5706 591 5707
spec 11899 11877 11900
subst 11883 11885 11864 11896 11901
+ 11801 11819
+ 599 11903
+ 11825 11843
+ 725 11905
= 11906 831
= 11905 1
+ 603 10101
+ 601 11909
+ 597 11910
+ 591 11911
+ 605 11912
+ 729 10118
+ 727 11914
+ 723 11915
+ 613 11916
+ 731 11917
= 11918 1
+ 605 11911
+ 591 11920
+ 731 11916
+ 613 11922
= 11923 803
= 11922 1
+ 605 11910
+ 597 11926
+ 731 11915
+ 723 11928
= 11929 824
= 11928 1
+ 605 11909
+ 601 11932
+ 731 11914
+ 727 11934
= 11935 838
+ 731 845
+ 729 852
= 11937 11938
+ 2334 1
+ 5 11940
= 2337 11941
all 11942
spec 34 605 218
spec 11943 603 11944
spec 11939 10101 11945
refl 11933
law 11947
subst 11936 11932 10103 11946 11948
+ 731 838
+ 727 852
= 11950 11951
spec 11943 601 11944
spec 11952 11909 11953
subst 11931 11933 10104 11949 11954
refl 11927
law 11956
subst 11930 11926 10104 11955 11957
+ 731 824
+ 723 852
= 11959 11960
spec 11943 597 11944
spec 11961 11910 11962
subst 11925 11927 11877 11958 11963
refl 11921
law 11965
subst 11924 11920 11877 11964 11966
+ 731 803
+ 613 852
= 11968 11969
spec 11943 591 11944
spec 11970 11911 11971
subst 11919 11921 11878 11967 11972
+ 11800 11819
+ 605 11974
+ 11824 11843
+ 731 11976
= 11977 852
= 11976 1
+ 603 10100
+ 601 11980
+ 597 11981
+ 591 11982
+ 606 11983
+ 729 10117
+ 727 11985
+ 723 11986
+ 613 11987
+ 732 11988
= 11989 1
+ 606 11982
+ 591 11991
+ 732 11987
+ 613 11993
= 11994 803
= 11993 1
+ 606 11981
+ 597 11997
+ 732 11986
+ 723 11999
= 12000 824
= 11999 1
+ 606 11980
+ 601 12003
+ 732 11985
+ 727 12005
= 12006 838
+ 732 845
+ 729 859
= 12008 12009
spec 5734 603 5735
spec 12010 10100 12011
refl 12004
law 12013
subst 12007 12003 11909 12012 12014
+ 732 838
+ 727 859
= 12016 12017
spec 5734 601 5735
spec 12018 11980 12019
subst 12002 12004 11910 12015 12020
refl 11998
law 12022
subst 12001 11997 11910 12021 12023
+ 732 824
+ 723 859
= 12025 12026
spec 5734 597 5735
spec 12027 11981 12028
subst 11996 11998 11911 12024 12029
refl 11992
law 12031
subst 11995 11991 11911 12030 12032
+ 732 803
+ 613 859
= 12034 12035
spec 5734 591 5735
spec 12036 11982 12037
subst 11990 11992 11912 12033 12038
+ 11799 11819
+ 606 12040
+ 11823 11843
+ 732 12042
= 12043 859
= 12042 1
+ 608 10097
+ 607 12046
+ 603 12047
+ 601 12048
+ 597 12049
+ 591 12050
+ 609 12051
+ 734 10114
+ 733 12053
+ 729 12054
+ 727 12055
+ 723 12056
+ 613 12057
+ 735 12058
= 12059 1
+ 609 12050
+ 591 12061
+ 735 12057
+ 613 12063
= 12064 803
= 12063 1
+ 609 12049
+ 597 12067
+ 735 12056
+ 723 12069
= 12070 824
= 12069 1
+ 609 12048
+ 601 12073
+ 735 12055
+ 727 12075
= 12076 838
= 12075 1
+ 609 12047
+ 603 12079
+ 735 12054
+ 729 12081
= 12082 845
= 12081 1
+ 609 12046
+ 607 12085
+ 735 12053
+ 733 12087
= 12088 866
+ 735 873
+ 734 880
= 12090 12091
+ 2268 1
+ 5 12093
= 2271 12094
all 12095
spec 34 609 218
spec 12096 608 12097
spec 12092 10097 12098
refl 12086
law 12100
subst 12089 12085 10099 12099 12101
+ 735 866
+ 733 880
= 12103 12104
spec 12096 607 12097
spec 12105 12046 12106
subst 12084 12086 10100 12102 12107
refl 12080
law 12109
subst 12083 12079 10100 12108 12110
+ 735 845
+ 729 880
= 12112 12113
spec 12096 603 12097
spec 12114 12047 12115
subst 12078 12080 11980 12111 12116
refl 12074
law 12118
subst 12077 12073 11980 12117 12119
+ 735 838
+ 727 880
= 12121 12122
spec 12096 601 12097
spec 12123 12048 12124
subst 12072 12074 11981 12120 12125
refl 12068
law 12127
subst 12071 12067 11981 12126 12128
+ 735 824
+ 723 880
= 12130 12131
spec 12096 597 12097
spec 12132 12049 12133
subst 12066 12068 11982 12129 12134
refl 12062
law 12136
subst 12065 12061 11982 12135 12137
+ 735 803
+ 613 880
= 12139 12140
spec 12096 591 12097
spec 12141 12050 12142
subst 12060 12062 11983 12138 12143
+ 11798 11819
+ 609 12145
+ 11822 11843
+ 735 12147
= 12148 880
= 12147 1
+ 610 10095
+ 608 12151
+ 607 12152
+ 603 12153
+ 601 12154
+ 597 12155
+ 591 12156
+ 611 12157
+ 736 10112
+ 734 12159
+ 733 12160
+ 729 12161
+ 727 12162
+ 723 12163
+ 613 12164
+ 737 12165
= 12166 1
+ 611 12156
+ 591 12168
+ 737 12164
+ 613 12170
= 12171 803
= 12170 1
+ 611 12155
+ 597 12174
+ 737 12163
+ 723 12176
= 12177 824
= 12176 1
+ 611 12154
+ 601 12180
+ 737 12162
+ 727 12182
= 12183 838
= 12182 1
+ 611 12153
+ 603 12186
+ 737 12161
+ 729 12188
= 12189 845
= 12188 1
+ 611 12152
+ 607 12192
+ 737 12160
+ 733 12194
= 12195 866
= 12194 1
+ 611 12151
+ 608 12198
+ 737 12159
+ 734 12200
= 12201 873
+ 737 887
+ 736 894
= 12203 12204
+ 2234 1
+ 5 12206
= 2237 12207
all 12208
spec 34 611 218
spec 12209 610 12210
spec 12205 10095 12211
refl 12199
law 12213
subst 12202 12198 10097 12212 12214
+ 737 873
+ 734 894
= 12216 12217
spec 12209 608 12210
spec 12218 12151 12219
subst 12197 12199 12046 12215 12220
refl 12193
law 12222
subst 12196 12192 12046 12221 12223
+ 737 866
+ 733 894
= 12225 12226
spec 12209 607 12210
spec 12227 12152 12228
subst 12191 12193 12047 12224 12229
refl 12187
law 12231
subst 12190 12186 12047 12230 12232
+ 737 845
+ 729 894
= 12234 12235
spec 12209 603 12210
spec 12236 12153 12237
subst 12185 12187 12048 12233 12238
refl 12181
law 12240
subst 12184 12180 12048 12239 12241
+ 737 838
+ 727 894
= 12243 12244
spec 12209 601 12210
spec 12245 12154 12246
subst 12179 12181 12049 12242 12247
refl 12175
law 12249
subst 12178 12174 12049 12248 12250
+ 737 824
+ 723 894
= 12252 12253
spec 12209 597 12210
spec 12254 12155 12255
subst 12173 12175 12050 12251 12256
refl 12169
law 12258
subst 12172 12168 12050 12257 12259
+ 737 803
+ 613 894
= 12261 12262
spec 12209 591 12210
spec 12263 12156 12264
subst 12167 12169 12051 12260 12265
+ 11797 11819
+ 611 12267
+ 11821 11843
+ 737 12269
= 12270 894
= 12269 1
+ 610 10094
+ 608 12273
+ 607 12274
+ 603 12275
+ 601 12276
+ 597 12277
+ 591 12278
+ 612 12279
+ 736 10111
+ 734 12281
+ 733 12282
+ 729 12283
+ 727 12284
+ 723 12285
+ 613 12286
+ 738 12287
= 12288 1
+ 612 12278
+ 591 12290
+ 738 12286
+ 613 12292
= 12293 803
= 12292 1
+ 612 12277
+ 597 12296
+ 738 12285
+ 723 12298
= 12299 824
= 12298 1
+ 612 12276
+ 601 12302
+ 738 12284
+ 727 12304
= 12305 838
= 12304 1
+ 612 12275
+ 603 12308
+ 738 12283
+ 729 12310
= 12311 845
= 12310 1
+ 612 12274
+ 607 12314
+ 738 12282
+ 733 12316
= 12317 866
= 12316 1
+ 612 12273
+ 608 12320
+ 738 12281
+ 734 12322
= 12323 873
+ 738 887
+ 736 901
= 12325 12326
spec 5787 610 5788
spec 12327 10094 12328
refl 12321
law 12330
subst 12324 12320 12151 12329 12331
+ 738 873
+ 734 901
= 12333 12334
spec 5787 608 5788
spec 12335 12273 12336
subst 12319 12321 12152 12332 12337
refl 12315
law 12339
subst 12318 12314 12152 12338 12340
+ 738 866
+ 733 901
= 12342 12343
spec 5787 607 5788
spec 12344 12274 12345
subst 12313 12315 12153 12341 12346
refl 12309
law 12348
subst 12312 12308 12153 12347 12349
+ 738 845
+ 729 901
= 12351 12352
spec 5787 603 5788
spec 12353 12275 12354
subst 12307 12309 12154 12350 12355
refl 12303
law 12357
subst 12306 12302 12154 12356 12358
+ 738 838
+ 727 901
= 12360 12361
spec 5787 601 5788
spec 12362 12276 12363
subst 12301 12303 12155 12359 12364
refl 12297
law 12366
subst 12300 12296 12155 12365 12367
+ 738 824
+ 723 901
= 12369 12370
spec 5787 597 5788
spec 12371 12277 12372
subst 12295 12297 12156 12368 12373
refl 12291
law 12375
subst 12294 12290 12156 12374 12376
+ 738 803
+ 613 901
= 12378 12379
spec 5787 591 5788
spec 12380 12278 12381
subst 12289 12291 12157 12377 12382
+ 2747 11819
+ 612 12384
+ 2754 11843
+ 738 12386
= 12387 901
= 12386 1
+ 625 711
+ 619 12390
+ 619 12391
+ 617 12392
+ 613 12393
+ 610 12394
+ 608 12395
+ 607 12396
+ 603 12397
+ 601 12398
+ 597 12399
+ 591 12400
+ 627 12401
+ 779 791
+ 778 12403
+ 778 12404
+ 777 12405
+ 739 12406
+ 736 12407
+ 734 12408
+ 733 12409
+ 729 12410
+ 727 12411
+ 723 12412
+ 613 12413
+ 780 12414
= 12415 1
+ 627 12400
+ 591 12417
+ 780 12413
+ 613 12419
= 12420 803
= 12419 1
+ 627 12399
+ 597 12423
+ 780 12412
+ 723 12425
= 12426 824
= 12425 1
+ 627 12398
+ 601 12429
+ 780 12411
+ 727 12431
= 12432 838
= 12431 1
+ 627 12397
+ 603 12435
+ 780 12410
+ 729 12437
= 12438 845
= 12437 1
+ 627 12396
+ 607 12441
+ 780 12409
+ 733 12443
= 12444 866
= 12443 1
+ 627 12395
+ 608 12447
+ 780 12408
+ 734 12449
= 12450 873
= 12449 1
+ 627 12394
+ 610 12453
+ 780 12407
+ 736 12455
= 12456 887
= 12455 1
+ 627 12393
+ 613 12459
+ 780 12406
+ 739 12461
= 12462 908
= 12461 1
+ 627 12392
+ 617 12465
+ 780 12405
+ 777 12467
= 12468 949
= 12467 1
+ 627 12391
+ 619 12471
+ 780 12404
+ 778 12473
= 12474 956
= 12473 1
+ 627 12390
+ 619 12477
+ 780 12403
+ 778 12479
= 12480 956
+ 780 1111
+ 779 1196
= 12482 12483
spec 10387 625 10388
spec 12484 711 12485
refl 12478
law 12487
subst 12481 12477 713 12486 12488
+ 780 956
+ 778 1196
= 12490 12491
spec 10387 619 10388
spec 12492 12390 12493
subst 12476 12478 714 12489 12494
refl 12472
law 12496
subst 12475 12471 714 12495 12497
spec 12492 12391 12493
subst 12470 12472 715 12498 12499
refl 12466
law 12501
subst 12469 12465 715 12500 12502
+ 780 949
+ 777 1196
= 12504 12505
spec 10387 617 10388
spec 12506 12392 12507
subst 12464 12466 716 12503 12508
refl 12460
law 12510
subst 12463 12459 716 12509 12511
+ 780 908
+ 739 1196
= 12513 12514
spec 10387 613 10388
spec 12515 12393 12516
subst 12458 12460 10094 12512 12517
refl 12454
law 12519
subst 12457 12453 10094 12518 12520
+ 780 887
+ 736 1196
= 12522 12523
spec 10387 610 10388
spec 12524 12394 12525
subst 12452 12454 12273 12521 12526
refl 12448
law 12528
subst 12451 12447 12273 12527 12529
+ 780 873
+ 734 1196
= 12531 12532
spec 10387 608 10388
spec 12533 12395 12534
subst 12446 12448 12274 12530 12535
refl 12442
law 12537
subst 12445 12441 12274 12536 12538
+ 780 866
+ 733 1196
= 12540 12541
spec 10387 607 10388
spec 12542 12396 12543
subst 12440 12442 12275 12539 12544
refl 12436
law 12546
subst 12439 12435 12275 12545 12547
+ 780 845
+ 729 1196
= 12549 12550
spec 10387 603 10388
spec 12551 12397 12552
subst 12434 12436 12276 12548 12553
refl 12430
law 12555
subst 12433 12429 12276 12554 12556
+ 780 838
+ 727 1196
= 12558 12559
spec 10387 601 10388
spec 12560 12398 12561
subst 12428 12430 12277 12557 12562
refl 12424
law 12564
subst 12427 12423 12277 12563 12565
+ 780 824
+ 723 1196
= 12567 12568
spec 10387 597 10388
spec 12569 12399 12570
subst 12422 12424 12278 12566 12571
refl 12418
law 12573
subst 12421 12417 12278 12572 12574
+ 780 803
+ 613 1196
= 12576 12577
spec 10387 591 10388
spec 12578 12400 12579
subst 12416 12418 12279 12575 12580
+ 2746 11819
+ 627 12582
+ 2753 11843
+ 780 12584
= 12585 1196
= 12584 1
+ 625 710
+ 619 12588
+ 619 12589
+ 617 12590
+ 613 12591
+ 610 12592
+ 608 12593
+ 607 12594
+ 603 12595
+ 601 12596
+ 597 12597
+ 591 12598
+ 627 12599
+ 779 790
+ 778 12601
+ 778 12602
+ 777 12603
+ 739 12604
+ 736 12605
+ 734 12606
+ 733 12607
+ 729 12608
+ 727 12609
+ 723 12610
+ 613 12611
+ 780 12612
= 12613 1
+ 627 12598
+ 591 12615
+ 780 12611
+ 613 12617
= 12618 803
= 12617 1
+ 627 12597
+ 597 12621
+ 780 12610
+ 723 12623
= 12624 824
= 12623 1
+ 627 12596
+ 601 12627
+ 780 12609
+ 727 12629
= 12630 838
= 12629 1
+ 627 12595
+ 603 12633
+ 780 12608
+ 729 12635
= 12636 845
= 12635 1
+ 627 12594
+ 607 12639
+ 780 12607
+ 733 12641
= 12642 866
= 12641 1
+ 627 12593
+ 608 12645
+ 780 12606
+ 734 12647
= 12648 873
= 12647 1
+ 627 12592
+ 610 12651
+ 780 12605
+ 736 12653
= 12654 887
= 12653 1
+ 627 12591
+ 613 12657
+ 780 12604
+ 739 12659
= 12660 908
= 12659 1
+ 627 12590
+ 617 12663
+ 780 12603
+ 777 12665
= 12666 949
= 12665 1
+ 627 12589
+ 619 12669
+ 780 12602
+ 778 12671
= 12672 956
= 12671 1
+ 627 12588
+ 619 12675
+ 780 12601
+ 778 12677
= 12678 956
spec 12484 710 12485
refl 12676
law 12681
subst 12679 12675 12390 12680 12682
spec 12492 12588 12493
subst 12674 12676 12391 12683 12684
refl 12670
law 12686
subst 12673 12669 12391 12685 12687
spec 12492 12589 12493
subst 12668 12670 12392 12688 12689
refl 12664
law 12691
subst 12667 12663 12392 12690 12692
spec 12506 12590 12507
subst 12662 12664 12393 12693 12694
refl 12658
law 12696
subst 12661 12657 12393 12695 12697
spec 12515 12591 12516
subst 12656 12658 12394 12698 12699
refl 12652
law 12701
subst 12655 12651 12394 12700 12702
spec 12524 12592 12525
subst 12650 12652 12395 12703 12704
refl 12646
law 12706
subst 12649 12645 12395 12705 12707
spec 12533 12593 12534
subst 12644 12646 12396 12708 12709
refl 12640
law 12711
subst 12643 12639 12396 12710 12712
spec 12542 12594 12543
subst 12638 12640 12397 12713 12714
refl 12634
law 12716
subst 12637 12633 12397 12715 12717
spec 12551 12595 12552
subst 12632 12634 12398 12718 12719
refl 12628
law 12721
subst 12631 12627 12398 12720 12722
spec 12560 12596 12561
subst 12626 12628 12399 12723 12724
refl 12622
law 12726
subst 12625 12621 12399 12725 12727
spec 12569 12597 12570
subst 12620 12622 12400 12728 12729
refl 12616
law 12731
subst 12619 12615 12400 12730 12732
spec 12578 12598 12579
subst 12614 12616 12401 12733 12734
+ 706 11819
+ 627 12736
+ 786 11843
+ 780 12738
= 12739 1196
= 12738 1
+ 633 637
+ 632 12742
+ 632 12743
+ 629 12744
+ 625 12745
+ 619 12746
+ 619 12747
+ 617 12748
+ 613 12749
+ 610 12750
+ 608 12751
+ 607 12752
+ 603 12753
+ 601 12754
+ 597 12755
+ 591 12756
+ 635 12757
+ 783 785
+ 782 12759
+ 782 12760
+ 781 12761
+ 779 12762
+ 778 12763
+ 778 12764
+ 777 12765
+ 739 12766
+ 736 12767
+ 734 12768
+ 733 12769
+ 729 12770
+ 727 12771
+ 723 12772
+ 613 12773
+ 784 12774
= 12775 1
+ 635 12756
+ 591 12777
+ 784 12773
+ 613 12779
= 12780 803
= 12779 1
+ 635 12755
+ 597 12783
+ 784 12772
+ 723 12785
= 12786 824
= 12785 1
+ 635 12754
+ 601 12789
+ 784 12771
+ 727 12791
= 12792 838
= 12791 1
+ 635 12753
+ 603 12795
+ 784 12770
+ 729 12797
= 12798 845
= 12797 1
+ 635 12752
+ 607 12801
+ 784 12769
+ 733 12803
= 12804 866
= 12803 1
+ 635 12751
+ 608 12807
+ 784 12768
+ 734 12809
= 12810 873
= 12809 1
+ 635 12750
+ 610 12813
+ 784 12767
+ 736 12815
= 12816 887
= 12815 1
+ 635 12749
+ 613 12819
+ 784 12766
+ 739 12821
= 12822 908
= 12821 1
+ 635 12748
+ 617 12825
+ 784 12765
+ 777 12827
= 12828 949
= 12827 1
+ 635 12747
+ 619 12831
+ 784 12764
+ 778 12833
= 12834 956
= 12833 1
+ 635 12746
+ 619 12837
+ 784 12763
+ 778 12839
= 12840 956
= 12839 1
+ 635 12745
+ 625 12843
+ 784 12762
+ 779 12845
= 12846 1111
= 12845 1
+ 635 12744
+ 629 12849
+ 784 12761
+ 781 12851
= 12852 1306
= 12851 1
+ 635 12743
+ 632 12855
+ 784 12760
+ 782 12857
= 12858 1648
= 12857 1
+ 635 12742
+ 632 12861
+ 784 12759
+ 782 12863
= 12864 1648
+ 784 1656
+ 783 1830
= 12866 12867
spec 2897 633 2898
spec 12868 637 12869
refl 12862
law 12871
subst 12865 12861 707 12870 12872
+ 784 1648
+ 782 1830
= 12874 12875
spec 2897 632 2898
spec 12876 12742 12877
subst 12860 12862 708 12873 12878
refl 12856
law 12880
subst 12859 12855 708 12879 12881
spec 12876 12743 12877
subst 12854 12856 709 12882 12883
refl 12850
law 12885
subst 12853 12849 709 12884 12886
+ 784 1306
+ 781 1830
= 12888 12889
spec 2897 629 2898
spec 12890 12744 12891
subst 12848 12850 710 12887 12892
refl 12844
law 12894
subst 12847 12843 710 12893 12895
spec 2911 12745 2912
subst 12842 12844 12588 12896 12897
refl 12838
law 12899
subst 12841 12837 12588 12898 12900
spec 2920 12746 2921
subst 12836 12838 12589 12901 12902
refl 12832
law 12904
subst 12835 12831 12589 12903 12905
spec 2920 12747 2921
subst 12830 12832 12590 12906 12907
refl 12826
law 12909
subst 12829 12825 12590 12908 12910
spec 2934 12748 2935
subst 12824 12826 12591 12911 12912
refl 12820
law 12914
subst 12823 12819 12591 12913 12915
+ 784 908
+ 739 1830
= 12917 12918
spec 2897 613 2898
spec 12919 12749 12920
subst 12818 12820 12592 12916 12921
refl 12814
law 12923
subst 12817 12813 12592 12922 12924
+ 784 887
+ 736 1830
= 12926 12927
spec 2897 610 2898
spec 12928 12750 12929
subst 12812 12814 12593 12925 12930
refl 12808
law 12932
subst 12811 12807 12593 12931 12933
+ 784 873
+ 734 1830
= 12935 12936
spec 2897 608 2898
spec 12937 12751 12938
subst 12806 12808 12594 12934 12939
refl 12802
law 12941
subst 12805 12801 12594 12940 12942
+ 784 866
+ 733 1830
= 12944 12945
spec 2897 607 2898
spec 12946 12752 12947
subst 12800 12802 12595 12943 12948
refl 12796
law 12950
subst 12799 12795 12595 12949 12951
+ 784 845
+ 729 1830
= 12953 12954
spec 2897 603 2898
spec 12955 12753 12956
subst 12794 12796 12596 12952 12957
refl 12790
law 12959
subst 12793 12789 12596 12958 12960
+ 784 838
+ 727 1830
= 12962 12963
spec 2897 601 2898
spec 12964 12754 12965
subst 12788 12790 12597 12961 12966
refl 12784
law 12968
subst 12787 12783 12597 12967 12969
+ 784 824
+ 723 1830
= 12971 12972
spec 2897 597 2898
spec 12973 12755 12974
subst 12782 12784 12598 12970 12975
refl 12778
law 12977
subst 12781 12777 12598 12976 12978
+ 784 803
+ 613 1830
= 12980 12981
spec 2897 591 2898
spec 12982 12756 12983
subst 12776 12778 12599 12979 12984
+ 637 11819
+ 635 12986
+ 785 11843
+ 784 12988
= 12989 1830
= 12988 1
+ 637 11818
+ 591 12992
+ 785 11842
+ 613 12994
= 12995 803
= 12994 1
+ 637 11817
+ 597 12998
+ 785 11841
+ 723 13000
= 13001 824
= 13000 1
+ 637 11816
+ 601 13004
+ 785 11840
+ 727 13006
= 13007 838
= 13006 1
+ 637 11815
+ 603 13010
+ 785 11839
+ 729 13012
= 13013 845
= 13012 1
+ 637 11814
+ 607 13016
+ 785 11838
+ 733 13018
= 13019 866
= 13018 1
+ 637 11813
+ 608 13022
+ 785 11837
+ 734 13024
= 13025 873
= 13024 1
+ 637 11812
+ 610 13028
+ 785 11836
+ 736 13030
= 13031 887
= 13030 1
+ 637 11811
+ 613 13034
+ 785 11835
+ 739 13036
= 13037 908
= 13036 1
+ 637 11810
+ 617 13040
+ 785 11834
+ 777 13042
= 13043 949
= 13042 1
+ 637 11809
+ 619 13046
+ 785 11833
+ 778 13048
= 13049 956
= 13048 1
+ 637 11808
+ 619 13052
+ 785 11832
+ 778 13054
= 13055 956
= 13054 1
+ 637 11807
+ 625 13058
+ 785 11831
+ 779 13060
= 13061 1111
= 13060 1
+ 637 11806
+ 629 13064
+ 785 11830
+ 781 13066
= 13067 1306
= 13066 1
+ 637 11805
+ 632 13070
+ 785 11829
+ 782 13072
= 13073 1648
= 13072 1
+ 637 633
+ 632 13076
+ 785 783
+ 782 13078
= 13079 1648
spec 2974 633 2975
refl 13077
law 13082
subst 13080 13076 12742 13081 13083
+ 785 1648
+ 782 1117
= 13085 13086
spec 2988 632 2989
spec 13087 633 13088
subst 13075 13077 12743 13084 13089
refl 13071
law 13091
subst 13074 13070 12743 13090 13092
spec 13087 11805 13088
subst 13069 13071 12744 13093 13094
refl 13065
law 13096
subst 13068 13064 12744 13095 13097
+ 785 1306
+ 781 1117
= 13099 13100
spec 2988 629 2989
spec 13101 11806 13102
subst 13063 13065 12745 13098 13103
refl 13059
law 13105
subst 13062 13058 12745 13104 13106
spec 2998 11807 2999
subst 13057 13059 12746 13107 13108
refl 13053
law 13110
subst 13056 13052 12746 13109 13111
spec 3007 11808 3008
subst 13051 13053 12747 13112 13113
refl 13047
law 13115
subst 13050 13046 12747 13114 13116
spec 3007 11809 3008
subst 13045 13047 12748 13117 13118
refl 13041
law 13120
subst 13044 13040 12748 13119 13121
spec 3021 11810 3022
subst 13039 13041 12749 13122 13123
refl 13035
law 13125
subst 13038 13034 12749 13124 13126
+ 785 908
+ 739 1117
= 13128 13129
spec 2988 613 2989
spec 13130 11811 13131
subst 13033 13035 12750 13127 13132
refl 13029
law 13134
subst 13032 13028 12750 13133 13135
+ 785 887
+ 736 1117
= 13137 13138
spec 2988 610 2989
spec 13139 11812 13140
subst 13027 13029 12751 13136 13141
refl 13023
law 13143
subst 13026 13022 12751 13142 13144
+ 785 873
+ 734 1117
= 13146 13147
spec 2988 608 2989
spec 13148 11813 13149
subst 13021 13023 12752 13145 13150
refl 13017
law 13152
subst 13020 13016 12752 13151 13153
+ 785 866
+ 733 1117
= 13155 13156
spec 2988 607 2989
spec 13157 11814 13158
subst 13015 13017 12753 13154 13159
refl 13011
law 13161
subst 13014 13010 12753 13160 13162
+ 785 845
+ 729 1117
= 13164 13165
spec 2988 603 2989
spec 13166 11815 13167
subst 13009 13011 12754 13163 13168
refl 13005
law 13170
subst 13008 13004 12754 13169 13171
+ 785 838
+ 727 1117
= 13173 13174
spec 2988 601 2989
spec 13175 11816 13176
subst 13003 13005 12755 13172 13177
refl 12999
law 13179
subst 13002 12998 12755 13178 13180
+ 785 824
+ 723 1117
= 13182 13183
spec 2988 597 2989
spec 13184 11817 13185
subst 12997 12999 12756 13181 13186
refl 12993
law 13188
subst 12996 12992 12756 13187 13189
+ 785 803
+ 613 1117
= 13191 13192
spec 2988 591 2989
spec 13193 11818 13194
subst 12991 12993 12757 13190 13195
refl 12987
law 13197
subst 12990 12986 12757 13196 13198
spec 3030 11819 3036
subst 12741 12987 12758 13199 13200
subst 12741 12758 12599 12985 13201
refl 12737
law 13203
subst 12740 12736 12599 13202 13204
+ 2753 1
+ 780 3028
= 13206 13207
spec 11345 706 11346
spec 13208 11819 13209
subst 12587 12737 12600 13205 13210
subst 12587 12600 12401 12735 13211
refl 12583
law 13213
subst 12586 12582 12401 13212 13214
+ 2754 1
+ 780 13206
= 13216 13217
spec 11345 2746 11346
spec 13218 11819 13219
subst 12389 12583 12402 13215 13220
subst 12389 12402 12279 12581 13221
refl 12385
law 13223
subst 12388 12384 12279 13222 13224
+ 11821 1
+ 738 13216
= 13226 13227
spec 2222 2747 2223
spec 13228 11819 13229
subst 12272 12385 12280 13225 13230
subst 12272 12280 12157 12383 13231
refl 12268
law 13233
subst 12271 12267 12157 13232 13234
+ 11822 1
+ 737 13226
= 13236 13237
spec 2239 11797 2240
spec 13238 11819 13239
subst 12150 12268 12158 13235 13240
subst 12150 12158 12051 12266 13241
refl 12146
law 13243
subst 12149 12145 12051 13242 13244
+ 11823 1
+ 735 13236
= 13246 13247
spec 2273 11798 2274
spec 13248 11819 13249
subst 12045 12146 12052 13245 13250
subst 12045 12052 11983 12144 13251
refl 12041
law 13253
subst 12044 12040 11983 13252 13254
+ 11824 1
+ 732 13246
= 13256 13257
spec 2323 11799 2324
spec 13258 11819 13259
subst 11979 12041 11984 13255 13260
subst 11979 11984 11912 12039 13261
refl 11975
law 13263
subst 11978 11974 11912 13262 13264
+ 11825 1
+ 731 13256
= 13266 13267
spec 2339 11800 2340
spec 13268 11819 13269
subst 11908 11975 11913 13265 13270
subst 11908 11913 11878 11973 13271
refl 11904
law 13273
subst 11907 11903 11878 13272 13274
+ 11826 1
+ 725 13266
= 13276 13277
spec 2387 11801 2388
spec 13278 11819 13279
subst 11876 11904 11879 13275 13280
subst 11876 11879 11864 11902 13281
refl 11872
law 13283
subst 11875 11871 11864 13282 13284
+ 11827 1
+ 721 13276
= 13286 13287
spec 2419 11802 2420
spec 13288 11819 13289
subst 11863 11872 11865 13285 13290
subst 11863 11865 11846 11870 13291
refl 11859
law 13293
subst 11862 11858 11846 13292 13294
+ 11828 1
+ 719 13286
= 13296 13297
spec 2435 11803 2436
spec 13298 11819 13299
subst 11845 11859 11847 13295 13300
subst 11845 11847 10109 11857 13301
+ 11804 206
+ 11828 287
= 13304 13296
= 287 1
+ 632 632
+ 625 13307
+ 617 13308
+ 613 13309
+ 607 13310
+ 601 13311
+ 597 13312
+ 629 633
+ 619 13314
+ 619 13315
+ 610 13316
+ 608 13317
+ 603 13318
+ 591 13319
+ 13313 13320
+ 782 782
+ 779 13322
+ 777 13323
+ 739 13324
+ 733 13325
+ 727 13326
+ 723 13327
+ 781 783
+ 778 13329
+ 778 13330
+ 736 13331
+ 734 13332
+ 729 13333
+ 613 13334
+ 13328 13335
= 13336 1
+ 591 11817
+ 597 13338
spec 8440 11817 8441
+ 13312 13320
+ 597 13341
+ 13327 13335
+ 723 13343
= 13344 824
= 13343 1
+ 591 11816
+ 601 13347
+ 727 803
+ 613 838
= 13349 13350
spec 4212 591 4213
spec 13351 11816 13352
+ 13311 13320
+ 601 13354
+ 13326 13335
+ 727 13356
= 13357 838
= 13356 1
+ 603 11814
+ 591 13360
+ 607 13361
+ 729 11838
+ 613 13363
+ 733 13364
= 13365 1
+ 607 13360
+ 591 13367
+ 733 13363
+ 613 13369
= 13370 803
+ 733 845
+ 729 866
= 13372 13373
spec 4336 603 4337
spec 13374 11814 13375
refl 13368
law 13377
subst 13371 13367 11816 13376 13378
+ 733 803
+ 613 866
= 13380 13381
spec 4336 591 4337
spec 13382 13360 13383
subst 13366 13368 13347 13379 13384
+ 13310 13320
+ 607 13386
+ 13325 13335
+ 733 13388
= 13389 866
= 13388 1
+ 610 11811
+ 608 13392
+ 603 13393
+ 591 13394
+ 613 13395
+ 736 11835
+ 734 13397
+ 729 13398
+ 613 13399
+ 739 13400
= 13401 1
+ 613 13394
+ 591 13403
+ 739 13399
+ 613 13405
= 13406 803
= 13405 1
+ 613 13393
+ 603 13409
+ 739 13398
+ 729 13411
= 13412 845
= 13411 1
+ 613 13392
+ 608 13415
+ 739 13397
+ 734 13417
= 13418 873
spec 8560 11811 8561
refl 13416
law 13421
subst 13419 13415 11813 13420 13422
+ 739 873
+ 734 908
= 13424 13425
spec 4641 608 4642
spec 13426 13392 13427
subst 13414 13416 11814 13423 13428
refl 13410
law 13430
subst 13413 13409 11814 13429 13431
+ 739 845
+ 729 908
= 13433 13434
spec 4641 603 4642
spec 13435 13393 13436
subst 13408 13410 13360 13432 13437
refl 13404
law 13439
subst 13407 13403 13360 13438 13440
spec 8586 13394 8587
subst 13402 13404 13361 13441 13442
+ 13309 13320
+ 613 13444
+ 13324 13335
+ 739 13446
= 13447 908
= 13446 1
+ 610 11810
+ 608 13450
+ 603 13451
+ 591 13452
+ 617 13453
+ 736 11834
+ 734 13455
+ 729 13456
+ 613 13457
+ 777 13458
= 13459 1
+ 617 13452
+ 591 13461
+ 777 13457
+ 613 13463
= 13464 803
= 13463 1
+ 617 13451
+ 603 13467
+ 777 13456
+ 729 13469
= 13470 845
= 13469 1
+ 617 13450
+ 608 13473
+ 777 13455
+ 734 13475
= 13476 873
+ 777 887
+ 736 949
= 13478 13479
spec 10235 610 10236
spec 13480 11810 13481
refl 13474
law 13483
subst 13477 13473 13392 13482 13484
+ 777 873
+ 734 949
= 13486 13487
spec 10235 608 10236
spec 13488 13450 13489
subst 13472 13474 13393 13485 13490
refl 13468
law 13492
subst 13471 13467 13393 13491 13493
+ 777 845
+ 729 949
= 13495 13496
spec 10235 603 10236
spec 13497 13451 13498
subst 13466 13468 13394 13494 13499
refl 13462
law 13501
subst 13465 13461 13394 13500 13502
+ 777 803
+ 613 949
= 13504 13505
spec 10235 591 10236
spec 13506 13452 13507
subst 13460 13462 13395 13503 13508
+ 13308 13320
+ 617 13510
+ 13323 13335
+ 777 13512
= 13513 949
= 13512 1
+ 619 11807
+ 619 13516
+ 610 13517
+ 608 13518
+ 603 13519
+ 591 13520
+ 625 13521
+ 778 11831
+ 778 13523
+ 736 13524
+ 734 13525
+ 729 13526
+ 613 13527
+ 779 13528
= 13529 1
+ 625 13520
+ 591 13531
+ 779 13527
+ 613 13533
= 13534 803
= 13533 1
+ 625 13519
+ 603 13537
+ 779 13526
+ 729 13539
= 13540 845
= 13539 1
+ 625 13518
+ 608 13543
+ 779 13525
+ 734 13545
= 13546 873
= 13545 1
+ 625 13517
+ 610 13549
+ 779 13524
+ 736 13551
= 13552 887
= 13551 1
+ 625 13516
+ 619 13555
+ 779 13523
+ 778 13557
= 13558 956
+ 779 956
+ 778 1111
= 13560 13561
spec 10310 619 10311
spec 13562 11807 13563
refl 13556
law 13565
subst 13559 13555 11809 13564 13566
spec 13562 13516 13563
subst 13554 13556 11810 13567 13568
refl 13550
law 13570
subst 13553 13549 11810 13569 13571
+ 779 887
+ 736 1111
= 13573 13574
spec 10310 610 10311
spec 13575 13517 13576
subst 13548 13550 13450 13572 13577
refl 13544
law 13579
subst 13547 13543 13450 13578 13580
+ 779 873
+ 734 1111
= 13582 13583
spec 10310 608 10311
spec 13584 13518 13585
subst 13542 13544 13451 13581 13586
refl 13538
law 13588
subst 13541 13537 13451 13587 13589
+ 779 845
+ 729 1111
= 13591 13592
spec 10310 603 10311
spec 13593 13519 13594
subst 13536 13538 13452 13590 13595
refl 13532
law 13597
subst 13535 13531 13452 13596 13598
+ 779 803
+ 613 1111
= 13600 13601
spec 10310 591 10311
spec 13602 13520 13603
subst 13530 13532 13453 13599 13604
+ 13307 13320
+ 625 13606
+ 13322 13335
+ 779 13608
= 13609 1111
= 13608 1
+ 629 11805
+ 619 13612
+ 619 13613
+ 610 13614
+ 608 13615
+ 603 13616
+ 591 13617
+ 632 13618
+ 781 11829
+ 778 13620
+ 778 13621
+ 736 13622
+ 734 13623
+ 729 13624
+ 613 13625
+ 782 13626
= 13627 1
+ 632 13617
+ 591 13629
+ 782 13625
+ 613 13631
= 13632 803
= 13631 1
+ 632 13616
+ 603 13635
+ 782 13624
+ 729 13637
= 13638 845
= 13637 1
+ 632 13615
+ 608 13641
+ 782 13623
+ 734 13643
= 13644 873
= 13643 1
+ 632 13614
+ 610 13647
+ 782 13622
+ 736 13649
= 13650 887
= 13649 1
+ 632 13613
+ 619 13653
+ 782 13621
+ 778 13655
= 13656 956
= 13655 1
+ 632 13612
+ 619 13659
+ 782 13620
+ 778 13661
= 13662 956
+ 782 1306
+ 781 1648
= 13664 13665
spec 2623 629 2624
spec 13666 11805 13667
refl 13660
law 13669
subst 13663 13659 11807 13668 13670
spec 2646 13612 2647
subst 13658 13660 13516 13671 13672
refl 13654
law 13674
subst 13657 13653 13516 13673 13675
spec 2646 13613 2647
subst 13652 13654 13517 13676 13677
refl 13648
law 13679
subst 13651 13647 13517 13678 13680
+ 782 887
+ 736 1648
= 13682 13683
spec 2623 610 2624
spec 13684 13614 13685
subst 13646 13648 13518 13681 13686
refl 13642
law 13688
subst 13645 13641 13518 13687 13689
+ 782 873
+ 734 1648
= 13691 13692
spec 2623 608 2624
spec 13693 13615 13694
subst 13640 13642 13519 13690 13695
refl 13636
law 13697
subst 13639 13635 13519 13696 13698
+ 782 845
+ 729 1648
= 13700 13701
spec 2623 603 2624
spec 13702 13616 13703
subst 13634 13636 13520 13699 13704
refl 13630
law 13706
subst 13633 13629 13520 13705 13707
+ 782 803
+ 613 1648
= 13709 13710
spec 2623 591 2624
spec 13711 13617 13712
subst 13628 13630 13521 13708 13713
+ 632 13320
+ 632 13715
+ 782 13335
+ 782 13717
= 13718 1648
= 13717 1
+ 632 13319
+ 591 13721
+ 782 13334
+ 613 13723
= 13724 803
= 13723 1
+ 632 13318
+ 603 13727
+ 782 13333
+ 729 13729
= 13730 845
= 13729 1
+ 632 13317
+ 608 13733
+ 782 13332
+ 734 13735
= 13736 873
= 13735 1
+ 632 13316
+ 610 13739
+ 782 13331
+ 736 13741
= 13742 887
= 13741 1
+ 632 13315
+ 619 13745
+ 782 13330
+ 778 13747
= 13748 956
= 13747 1
+ 632 13314
+ 619 13751
+ 782 13329
+ 778 13753
= 13754 956
spec 13666 633 13667
refl 13752
law 13757
subst 13755 13751 13612 13756 13758
spec 2646 13314 2647
subst 13750 13752 13613 13759 13760
refl 13746
law 13762
subst 13749 13745 13613 13761 13763
spec 2646 13315 2647
subst 13744 13746 13614 13764 13765
refl 13740
law 13767
subst 13743 13739 13614 13766 13768
spec 13684 13316 13685
subst 13738 13740 13615 13769 13770
refl 13734
law 13772
subst 13737 13733 13615 13771 13773
spec 13693 13317 13694
subst 13732 13734 13616 13774 13775
refl 13728
law 13777
subst 13731 13727 13616 13776 13778
spec 13702 13318 13703
subst 13726 13728 13617 13779 13780
refl 13722
law 13782
subst 13725 13721 13617 13781 13783
spec 13711 13319 13712
subst 13720 13722 13618 13784 13785
refl 13716
law 13787
subst 13719 13715 13618 13786 13788
+ 13322 1
+ 782 1648
= 13790 13791
spec 3064 632 3065
spec 13792 13320 13793
subst 13611 13716 13619 13789 13794
subst 13611 13619 13521 13714 13795
refl 13607
law 13797
subst 13610 13606 13521 13796 13798
+ 13323 1
+ 779 13790
= 13800 13801
spec 11370 13307 11371
spec 13802 13320 13803
subst 13515 13607 13522 13799 13804
subst 13515 13522 13453 13605 13805
refl 13511
law 13807
subst 13514 13510 13453 13806 13808
+ 13324 1
+ 777 13800
= 13810 13811
spec 11410 13308 11411
spec 13812 13320 13813
subst 13449 13511 13454 13809 13814
subst 13449 13454 13395 13509 13815
refl 13445
law 13817
subst 13448 13444 13395 13816 13818
+ 13325 1
+ 739 13810
= 13820 13821
spec 2205 13309 2206
spec 13822 13320 13823
subst 13391 13445 13396 13819 13824
subst 13391 13396 13361 13443 13825
refl 13387
law 13827
subst 13390 13386 13361 13826 13828
+ 13326 1
+ 733 13820
= 13830 13831
spec 2307 13310 2308
spec 13832 13320 13833
subst 13359 13387 13362 13829 13834
subst 13359 13362 13347 13385 13835
refl 13355
law 13837
subst 13358 13354 13347 13836 13838
+ 13327 1
+ 727 13830
= 13840 13841
spec 2371 13311 2372
spec 13842 13320 13843
subst 13346 13355 13348 13839 13844
subst 13346 13348 13338 13353 13845
refl 13342
law 13847
subst 13345 13341 13338 13846 13848
+ 13328 1
+ 723 13840
= 13850 13851
spec 2403 13312 2404
spec 13852 13320 13853
subst 13337 13342 13339 13849 13854
subst 13337 13339 11819 13340 13855
+ 13313 205
+ 13328 286
= 13858 13850
= 286 1
* 150 6256
* 145 6270
= 13862 1
* 150 6243
* 150 6255
+ 13864 13865
* 145 6258
* 145 6269
+ 13867 13868
= 13869 1
+ 591 13865
+ 613 13868
= 13872 803
= 13868 1
* 150 6244
* 150 6254
+ 13875 13876
* 145 6259
* 145 6268
+ 13878 13879
= 13880 1
+ 603 13876
+ 729 13879
= 13883 845
= 13879 1
* 150 6245
* 150 6253
+ 13886 13887
* 145 6260
* 145 6267
+ 13889 13890
= 13891 1
+ 608 13887
+ 734 13890
= 13894 873
= 13890 1
* 150 6246
* 150 6252
+ 13897 13898
* 145 627
* 145 6266
+ 13900 13901
= 13902 1
+ 610 13898
+ 736 13901
= 13905 887
= 13901 1
* 150 6247
* 150 6251
+ 13908 13909
* 145 6261
* 145 6265
+ 13911 13912
= 13913 1
+ 619 13909
+ 778 13912
= 13916 956
= 13912 1
* 150 6250
+ 13908 13919
* 145 6264
+ 13911 13921
= 13922 1
+ 619 13919
+ 778 13921
= 13925 956
= 13921 1
* 150 6248
* 150 6249
+ 13928 13929
* 145 6262
* 145 6263
+ 13931 13932
= 13933 1
+ 629 13929
+ 781 13932
= 13936 1306
= 13932 1
* 82 3983
* 81 3985
= 13940 99
refl 13939
law 13942
subst 13941 3983 622 4019 13943
* 261 222
spec 7601 222 7602
* 7604 222
* 3543 220
= 13948 6369
refl 13947
law 13950
subst 13949 7604 261 7608 13951
= 1 13948
spec 7615 222 7616
subst 13953 13947 13929 13954 13951
subst 13938 13947 13945 13952 13955
subst 13938 13945 13939 13946 13956
subst 13938 13939 633 13944 13957
refl 13935
law 13959
subst 13937 13929 633 13958 13960
+ 1 13932
= 13933 13962
= 13931 1
* 82 3982
* 81 3482
= 13966 99
refl 13965
law 13968
subst 13967 3982 614 4043 13969
* 261 223
spec 7601 223 7602
* 7604 223
* 3543 222
= 13974 6401
refl 13973
law 13976
subst 13975 7604 261 7608 13977
= 1 13974
spec 7615 223 7616
subst 13979 13973 13928 13980 13977
subst 13964 13973 13971 13978 13981
subst 13964 13971 13965 13972 13982
subst 13964 13965 629 13970 13983
refl 13930
law 13985
subst 13963 13928 629 13984 13986
subst 13934 13935 13314 13961 13987
* 145 6416
+ 13931 3390
= 13989 13990
spec 3452 6248 3453
spec 13991 6249 13992
subst 13927 13930 13314 13988 13993
refl 13924
law 13995
subst 13926 13919 13314 13994 13996
+ 1 13921
= 13922 13998
= 13911 1
* 17 3376
* 82 3378
= 14002 101
refl 14001
law 14004
subst 14003 3376 618 3434 14005
* 271 226
spec 7652 226 7653
* 7655 226
* 6365 293
= 14010 6450
refl 14009
law 14012
subst 14011 7655 271 7659 14013
= 1 14010
spec 7666 226 7667
subst 14015 14009 13908 14016 14013
subst 14000 14009 14007 14014 14017
subst 14000 14007 14001 14008 14018
subst 14000 14001 619 14006 14019
refl 13920
law 14021
subst 13999 13908 619 14020 14022
subst 13923 13924 13315 13997 14023
* 145 6470
+ 13911 3390
= 14025 14026
spec 3452 6247 3453
spec 14027 6250 14028
subst 13918 13920 13315 14024 14029
refl 13915
law 14031
subst 13917 13909 13315 14030 14032
+ 1 13912
= 13913 14034
refl 13910
law 14036
subst 14035 13908 619 14020 14037
subst 13914 13915 13316 14033 14038
spec 14027 6251 14028
subst 13907 13910 13316 14039 14040
refl 13904
law 14042
subst 13906 13898 13316 14041 14043
+ 1 13901
= 13902 14045
= 13900 1
* 5 7853
* 17 7855
= 14049 61
refl 14048
law 14051
subst 14050 7853 598 7878 14052
* 277 293
spec 7757 293 7758
* 7760 293
* 6446 233
= 14057 6539
refl 14056
law 14059
subst 14058 7760 277 7764 14060
= 1 14057
spec 7771 293 7772
subst 14062 14056 13897 14063 14060
subst 14047 14056 14054 14061 14064
subst 14047 14054 14048 14055 14065
subst 14047 14048 610 14053 14066
refl 13899
law 14068
subst 14046 13897 610 14067 14069
subst 13903 13904 13317 14044 14070
* 145 6559
+ 13900 3390
= 14072 14073
spec 3452 6246 3453
spec 14074 6252 14075
subst 13896 13899 13317 14071 14076
refl 13893
law 14078
subst 13895 13887 13317 14077 14079
+ 1 13890
= 13891 14081
= 13889 1
* 5 7922
* 17 7924
= 14085 61
refl 14084
law 14087
subst 14086 7922 594 7947 14088
* 277 262
spec 7757 262 7758
* 7760 262
* 6446 341
= 14093 6608
refl 14092
law 14095
subst 14094 7760 277 7764 14096
= 1 14093
spec 7771 262 7772
subst 14098 14092 13886 14099 14096
subst 14083 14092 14090 14097 14100
subst 14083 14090 14084 14091 14101
subst 14083 14084 608 14089 14102
refl 13888
law 14104
subst 14082 13886 608 14103 14105
subst 13892 13893 13318 14080 14106
* 145 6623
+ 13889 3390
= 14108 14109
spec 3452 6245 3453
spec 14110 6253 14111
subst 13885 13888 13318 14107 14112
refl 13882
law 14114
subst 13884 13876 13318 14113 14115
+ 1 13879
= 13880 14117
= 13878 1
* 1 7725
* 5 7727
= 14121 50
refl 14120
law 14123
subst 14122 7725 602 7751 14124
* 3613 354
spec 7885 354 7886
* 3612 354
* 6535 430
= 14129 6675
refl 14128
law 14131
subst 14130 3612 3613 7891 14132
= 1 14129
spec 7898 354 7899
subst 14134 14128 13875 14135 14132
subst 14119 14128 14126 14133 14136
subst 14119 14126 14120 14127 14137
subst 14119 14120 603 14125 14138
refl 13877
law 14140
subst 14118 13875 603 14139 14141
subst 13881 13882 13319 14116 14142
* 145 6692
+ 13878 3390
= 14144 14145
spec 3452 6244 3453
spec 14146 6254 14147
subst 13874 13877 13319 14143 14148
refl 13871
law 14150
subst 13873 13865 13319 14149 14151
+ 1 13868
= 13869 14153
= 13867 1
* 1 7795
* 5 6636
= 14157 50
refl 14156
law 14159
subst 14158 7795 590 7818 14160
* 3613 275
spec 7885 275 7886
* 3612 275
* 6535 354
= 14165 6244
refl 14164
law 14167
subst 14166 3612 3613 7891 14168
= 1 14165
spec 7898 275 7899
subst 14170 14164 13864 14171 14168
subst 14155 14164 14162 14169 14172
subst 14155 14162 14156 14163 14173
subst 14155 14156 591 14161 14174
refl 13866
law 14176
subst 14154 13864 591 14175 14177
subst 13870 13871 13320 14152 14178
* 145 6752
+ 13867 3390
= 14180 14181
spec 3452 6243 3453
spec 14182 6255 14183
subst 13863 13866 13320 14179 14184
= 286 3390
refl 205
law 14187
subst 14186 204 6256 7480 14188
subst 13860 13861 13320 14185 14189
refl 13857
law 14191
subst 13859 205 13320 14190 14192
+ 1 286
= 287 14194
= 282 1
* 145 7502
* 253 7515
= 14198 1
* 145 7491
* 145 7501
+ 14200 14201
* 253 7504
* 253 7514
+ 14203 14204
= 14205 1
+ 597 14201
+ 723 14204
= 14208 824
= 14204 1
* 145 6450
* 145 7500
+ 14211 14212
* 253 7505
* 253 7513
+ 14214 14215
= 14216 1
+ 601 14212
+ 727 14215
= 14219 838
= 14215 1
* 145 7492
* 145 7499
+ 14222 14223
* 253 7506
* 253 7512
+ 14225 14226
= 14227 1
+ 607 14223
+ 733 14226
= 14230 866
= 14226 1
* 145 7498
+ 13867 14233
* 253 7507
* 253 7511
+ 14235 14236
= 14237 1
+ 613 14233
+ 739 14236
= 14240 908
= 14236 1
* 145 7493
* 145 7497
+ 14243 14244
* 253 6249
* 253 7510
+ 14246 14247
= 14248 1
+ 617 14244
+ 777 14247
= 14251 949
= 14247 1
* 145 7494
* 145 7496
+ 14254 14255
* 253 635
* 253 7509
+ 14257 14258
= 14259 1
+ 625 14255
+ 779 14258
= 14262 1111
= 14258 1
* 145 7495
+ 14265 14265
* 253 7508
+ 14267 14267
= 14268 1
+ 632 14265
+ 782 14267
= 14271 1648
= 14267 1
* 82 3924
* 81 3926
= 14275 99
refl 14274
law 14277
subst 14276 3924 620 3952 14278
* 350 226
spec 6357 226 6363
* 6365 226
* 6367 293
= 14283 6450
refl 14282
law 14285
subst 14284 6365 350 6371 14286
= 1 14283
spec 6378 226 6379
subst 14288 14282 14265 14289 14286
subst 14273 14282 14280 14287 14290
subst 14273 14280 14274 14281 14291
subst 14273 14274 632 14279 14292
refl 14270
law 14294
subst 14272 14265 632 14293 14295
+ 1 14267
= 14268 14297
refl 14266
law 14299
subst 14298 14265 632 14293 14300
subst 14269 14270 13307 14296 14301
* 253 7631
+ 14267 3449
= 14303 14304
spec 3586 7495 3587
spec 14305 7495 14306
subst 14264 14266 13307 14302 14307
refl 14261
law 14309
subst 14263 14255 13307 14308 14310
+ 1 14258
= 14259 14312
= 14257 1
* 17 3482
* 82 3485
= 14316 101
refl 14315
law 14318
subst 14317 3482 624 3536 14319
* 356 222
spec 6438 222 6444
* 6446 222
* 6448 220
= 14324 6369
refl 14323
law 14326
subst 14325 6446 356 6452 14327
= 1 14324
spec 6459 222 6460
subst 14329 14323 14254 14330 14327
subst 14314 14323 14321 14328 14331
subst 14314 14321 14315 14322 14332
subst 14314 14315 625 14320 14333
refl 14256
law 14335
subst 14313 14254 625 14334 14336
subst 14260 14261 13308 14311 14337
* 253 7677
+ 14257 3449
= 14339 14340
spec 3586 7494 3587
spec 14341 7496 14342
subst 14253 14256 13308 14338 14343
refl 14250
law 14345
subst 14252 14244 13308 14344 14346
+ 1 14247
= 14248 14348
= 14246 1
* 17 3481
* 82 3484
= 14352 101
refl 14351
law 14354
subst 14353 3481 616 3573 14355
* 356 223
spec 6438 223 6444
* 6446 223
* 6448 222
= 14360 6401
refl 14359
law 14362
subst 14361 6446 356 6452 14363
= 1 14360
spec 6459 223 6460
subst 14365 14359 14243 14366 14363
subst 14350 14359 14357 14364 14367
subst 14350 14357 14351 14358 14368
subst 14350 14351 617 14356 14369
refl 14245
law 14371
subst 14349 14243 617 14370 14372
subst 14249 14250 13309 14347 14373
* 253 7712
+ 14246 3449
= 14375 14376
spec 3586 7493 3587
spec 14377 7497 14378
subst 14242 14245 13309 14374 14379
refl 14239
law 14381
subst 14241 14233 13309 14380 14382
+ 1 14236
= 14237 14384
= 14235 1
* 17 6638
= 14387 61
refl 14157
law 14389
subst 14388 6636 604 6661 14390
* 6522 354
spec 6527 354 6533
* 6537 430
= 14394 6675
refl 14165
law 14396
subst 14395 6535 6522 6541 14397
= 1 14394
spec 6548 354 6549
subst 14399 14165 13867 14400 14397
subst 14386 14165 14392 14398 14401
subst 14386 14392 14157 14393 14402
subst 14386 14157 613 14391 14403
refl 14234
law 14405
subst 14385 13867 613 14404 14406
subst 14238 14239 13310 14383 14407
* 253 7782
+ 14235 3449
= 14409 14410
spec 3586 6258 3587
spec 14411 7498 14412
subst 14232 14234 13310 14408 14413
refl 14229
law 14415
subst 14231 14223 13310 14414 14416
+ 1 14226
= 14227 14418
= 14225 1
* 5 6705
* 17 6707
= 14422 61
refl 14421
law 14424
subst 14423 6705 592 6730 14425
* 6522 275
spec 6527 275 6533
* 6535 275
* 6537 354
= 14430 6244
refl 14429
law 14432
subst 14431 6535 6522 6541 14433
= 1 14430
spec 6548 275 6549
subst 14435 14429 14222 14436 14433
subst 14420 14429 14427 14434 14437
subst 14420 14427 14421 14428 14438
subst 14420 14421 607 14426 14439
refl 14224
law 14441
subst 14419 14222 607 14440 14442
subst 14228 14229 13311 14417 14443
* 253 7840
+ 14225 3449
= 14445 14446
spec 3586 7492 3587
spec 14447 7499 14448
subst 14221 14224 13311 14444 14449
refl 14218
law 14451
subst 14220 14212 13311 14450 14452
+ 1 14215
= 14216 14454
= 14214 1
* 1 3378
* 5 6495
= 14458 50
refl 14457
law 14460
subst 14459 3378 600 6518 14461
* 3391 293
spec 6669 293 6671
* 3390 293
* 3423 233
= 14466 6539
refl 14465
law 14468
subst 14467 3390 3391 6677 14469
= 1 14466
spec 3426 293 6682
subst 14471 14465 14211 14472 14469
subst 14456 14465 14463 14470 14473
subst 14456 14463 14457 14464 14474
subst 14456 14457 601 14462 14475
refl 14213
law 14477
subst 14455 14211 601 14476 14478
subst 14217 14218 13312 14453 14479
* 253 7909
+ 14214 3449
= 14481 14482
spec 3586 6450 3587
spec 14483 7500 14484
subst 14210 14213 13312 14480 14485
refl 14207
law 14487
subst 14209 14201 13312 14486 14488
+ 1 14204
= 14205 14490
= 14203 1
* 1 6572
* 5 6574
= 14494 50
refl 14493
law 14496
subst 14495 6572 596 6600 14497
* 3391 262
spec 6669 262 6671
* 3390 262
* 3423 341
= 14502 6608
refl 14501
law 14504
subst 14503 3390 3391 6677 14505
= 1 14502
spec 3426 262 6682
subst 14507 14501 14200 14508 14505
subst 14492 14501 14499 14506 14509
subst 14492 14499 14493 14500 14510
subst 14492 14493 597 14498 14511
refl 14202
law 14513
subst 14491 14200 597 14512 14514
subst 14206 14207 13313 14489 14515
* 253 7969
+ 14203 3449
= 14517 14518
spec 3586 7491 3587
spec 14519 7501 14520
subst 14199 14202 13313 14516 14521
= 282 3449
refl 201
law 14524
subst 14523 200 7502 8397 14525
subst 14196 14197 13313 14522 14526
refl 206
law 14528
subst 14195 201 13313 14527 14529
subst 13306 13857 13321 14193 14530
subst 13306 13321 11819 13856 14531
refl 13303
law 14533
subst 13305 206 11819 14532 14534
+ 1 287
= 288 14536
= 269 1
+ 612 2845
+ 609 14539
+ 605 14540
+ 595 14541
+ 627 635
+ 611 14543
+ 606 14544
+ 599 14545
+ 593 14546
+ 14542 14547
+ 738 2852
+ 735 14549
+ 731 14550
+ 721 14551
+ 780 784
+ 737 14553
+ 732 14554
+ 725 14555
+ 719 14556
+ 14552 14557
= 14558 1
+ 593 11802
+ 595 14560
spec 5684 11802 5690
+ 14541 14547
+ 595 14563
+ 14551 14557
+ 721 14565
= 14566 817
= 14565 1
+ 599 11800
+ 593 14569
+ 605 14570
+ 725 11824
+ 719 14572
+ 731 14573
= 14574 1
+ 605 14569
+ 593 14576
+ 731 14572
+ 719 14578
= 14579 810
+ 731 831
+ 725 852
= 14581 14582
spec 11943 599 11944
spec 14583 11800 14584
refl 14577
law 14586
subst 14580 14576 11802 14585 14587
+ 731 810
+ 719 852
= 14589 14590
spec 11943 593 11944
spec 14591 14569 14592
subst 14575 14577 14560 14588 14593
+ 14540 14547
+ 605 14595
+ 14550 14557
+ 731 14597
= 14598 852
= 14597 1
+ 606 11798
+ 599 14601
+ 593 14602
+ 609 14603
+ 732 11822
+ 725 14605
+ 719 14606
+ 735 14607
= 14608 1
+ 609 14602
+ 593 14610
+ 735 14606
+ 719 14612
= 14613 810
= 14612 1
+ 609 14601
+ 599 14616
+ 735 14605
+ 725 14618
= 14619 831
+ 735 859
+ 732 880
= 14621 14622
spec 12096 606 12097
spec 14623 11798 14624
refl 14617
law 14626
subst 14620 14616 11800 14625 14627
+ 735 831
+ 725 880
= 14629 14630
spec 12096 599 12097
spec 14631 14601 14632
subst 14615 14617 14569 14628 14633
refl 14611
law 14635
subst 14614 14610 14569 14634 14636
+ 735 810
+ 719 880
= 14638 14639
spec 12096 593 12097
spec 14640 14602 14641
subst 14609 14611 14570 14637 14642
+ 14539 14547
+ 609 14644
+ 14549 14557
+ 735 14646
= 14647 880
= 14646 1
+ 611 2747
+ 606 14650
+ 599 14651
+ 593 14652
+ 612 14653
+ 737 2754
+ 732 14655
+ 725 14656
+ 719 14657
+ 738 14658
= 14659 1
+ 612 14652
+ 593 14661
+ 738 14657
+ 719 14663
= 14664 810
= 14663 1
+ 612 14651
+ 599 14667
+ 738 14656
+ 725 14669
= 14670 831
= 14669 1
+ 612 14650
+ 606 14673
+ 738 14655
+ 732 14675
= 14676 859
spec 5783 2747 5789
refl 14674
law 14679
subst 14677 14673 11798 14678 14680
+ 738 859
+ 732 901
= 14682 14683
spec 5787 606 5788
spec 14684 14650 14685
subst 14672 14674 14601 14681 14686
refl 14668
law 14688
subst 14671 14667 14601 14687 14689
+ 738 831
+ 725 901
= 14691 14692
spec 5787 599 5788
spec 14693 14651 14694
subst 14666 14668 14602 14690 14695
refl 14662
law 14697
subst 14665 14661 14602 14696 14698
spec 5814 14652 5815
subst 14660 14662 14603 14699 14700
+ 2845 14547
+ 612 14702
+ 2852 14557
+ 738 14704
= 14705 901
= 14704 1
+ 611 2746
+ 606 14708
+ 599 14709
+ 593 14710
+ 627 14711
+ 737 2753
+ 732 14713
+ 725 14714
+ 719 14715
+ 780 14716
= 14717 1
+ 627 14710
+ 593 14719
+ 780 14715
+ 719 14721
= 14722 810
= 14721 1
+ 627 14709
+ 599 14725
+ 780 14714
+ 725 14727
= 14728 831
= 14727 1
+ 627 14708
+ 606 14731
+ 780 14713
+ 732 14733
= 14734 859
+ 780 894
+ 737 1196
= 14736 14737
spec 10387 611 10388
spec 14738 2746 14739
refl 14732
law 14741
subst 14735 14731 14650 14740 14742
+ 780 859
+ 732 1196
= 14744 14745
spec 10387 606 10388
spec 14746 14708 14747
subst 14730 14732 14651 14743 14748
refl 14726
law 14750
subst 14729 14725 14651 14749 14751
+ 780 831
+ 725 1196
= 14753 14754
spec 10387 599 10388
spec 14755 14709 14756
subst 14724 14726 14652 14752 14757
refl 14720
law 14759
subst 14723 14719 14652 14758 14760
+ 780 810
+ 719 1196
= 14762 14763
spec 10387 593 10388
spec 14764 14710 14765
subst 14718 14720 14653 14761 14766
+ 637 14547
+ 627 14768
+ 785 14557
+ 780 14770
= 14771 1196
= 14770 1
+ 637 14546
+ 593 14774
+ 785 14556
+ 719 14776
= 14777 810
= 14776 1
+ 637 14545
+ 599 14780
+ 785 14555
+ 725 14782
= 14783 831
= 14782 1
+ 637 14544
+ 606 14786
+ 785 14554
+ 732 14788
= 14789 859
= 14788 1
+ 637 14543
+ 611 14792
+ 785 14553
+ 737 14794
= 14795 894
= 14794 1
+ 637 635
+ 627 14798
+ 785 784
+ 780 14800
= 14801 1196
spec 2974 635 2975
refl 14799
law 14804
subst 14802 14798 706 14803 14805
spec 2982 635 2990
subst 14797 14799 2746 14806 14807
refl 14793
law 14809
subst 14796 14792 2746 14808 14810
+ 785 894
+ 737 1117
= 14812 14813
spec 2988 611 2989
spec 14814 14543 14815
subst 14791 14793 14708 14811 14816
refl 14787
law 14818
subst 14790 14786 14708 14817 14819
+ 785 859
+ 732 1117
= 14821 14822
spec 2988 606 2989
spec 14823 14544 14824
subst 14785 14787 14709 14820 14825
refl 14781
law 14827
subst 14784 14780 14709 14826 14828
+ 785 831
+ 725 1117
= 14830 14831
spec 2988 599 2989
spec 14832 14545 14833
subst 14779 14781 14710 14829 14834
refl 14775
law 14836
subst 14778 14774 14710 14835 14837
+ 785 810
+ 719 1117
= 14839 14840
spec 2988 593 2989
spec 14841 14546 14842
subst 14773 14775 14711 14838 14843
refl 14769
law 14845
subst 14772 14768 14711 14844 14846
+ 2852 1
= 14848 2981
spec 11345 637 11346
spec 14849 14547 14850
subst 14707 14769 14712 14847 14851
subst 14707 14712 14653 14767 14852
refl 14703
law 14854
subst 14706 14702 14653 14853 14855
+ 14549 1
+ 738 14848
= 14857 14858
spec 2222 2845 2223
spec 14859 14547 14860
subst 14649 14703 14654 14856 14861
subst 14649 14654 14603 14701 14862
refl 14645
law 14864
subst 14648 14644 14603 14863 14865
+ 14550 1
+ 735 14857
= 14867 14868
spec 2273 14539 2274
spec 14869 14547 14870
subst 14600 14645 14604 14866 14871
subst 14600 14604 14570 14643 14872
refl 14596
law 14874
subst 14599 14595 14570 14873 14875
+ 14551 1
+ 731 14867
= 14877 14878
spec 2339 14540 2340
spec 14879 14547 14880
subst 14568 14596 14571 14876 14881
subst 14568 14571 14560 14594 14882
refl 14564
law 14884
subst 14567 14563 14560 14883 14885
+ 14552 1
+ 721 14877
= 14887 14888
spec 2419 14541 2420
spec 14889 14547 14890
subst 14559 14564 14561 14886 14891
subst 14559 14561 11804 14562 14892
+ 14542 196
+ 14552 268
= 14895 14887
= 268 1
* 9461 120
* 9469 118
= 14899 1
* 9456 120
* 9460 120
+ 14901 14902
* 9463 118
* 9468 118
+ 14904 14905
= 14906 1
+ 593 14902
+ 719 14905
= 14909 810
= 14905 1
* 6608 120
* 9459 120
+ 14912 14913
* 9464 118
* 9467 118
+ 14915 14916
= 14917 1
+ 599 14913
+ 725 14916
= 14920 831
= 14916 1
* 9457 120
* 9458 120
+ 14923 14924
* 9465 118
* 9466 118
+ 14926 14927
= 14928 1
+ 606 14924
+ 732 14927
= 14931 859
= 14927 1
* 8805 120
* 160 120
+ 14934 14935
* 9050 118
* 263 118
+ 14937 14938
= 14939 1
+ 611 14935
+ 737 14938
= 14942 894
= 14938 1
+ 7269 8329
* 261 118
* 262 118
+ 14946 14947
= 14948 1
+ 627 8329
+ 780 14947
= 14951 1196
spec 9526 120 9527
refl 14950
law 14954
subst 14952 8329 635 14953 14955
+ 1 14947
= 14948 14957
= 14946 1
* 82 301
= 14960 101
refl 7325
law 14962
subst 14961 234 233 3616 14963
spec 9535 120 9536
subst 14959 7325 627 14964 14965
refl 14945
law 14967
subst 14958 7269 627 14966 14968
subst 14949 14950 14543 14956 14969
spec 9544 120 9551
subst 14944 14945 14543 14970 14971
refl 14941
law 14973
subst 14943 14935 14543 14972 14974
+ 1 14938
= 14939 14976
= 14937 1
* 5 6506
* 17 8991
= 14980 61
refl 14979
law 14982
subst 14981 6506 600 8995 14983
spec 9569 120 9570
subst 14978 14979 611 14984 14985
refl 14936
law 14987
subst 14977 14934 611 14986 14988
subst 14940 14941 14544 14975 14989
spec 9579 120 9588
subst 14933 14936 14544 14990 14991
refl 14930
law 14993
subst 14932 14924 14544 14992 14994
+ 1 14927
= 14928 14996
= 14926 1
* 5 7806
* 17 6648
= 15000 61
refl 14999
law 15002
subst 15001 7806 590 9033 15003
spec 9608 120 9609
subst 14998 14999 606 15004 15005
refl 14925
law 15007
subst 14997 14923 606 15006 15008
subst 14929 14930 14545 14995 15009
spec 9618 120 9627
subst 14922 14925 14545 15010 15011
refl 14919
law 15013
subst 14921 14913 14545 15012 15014
+ 1 14916
= 14917 15016
= 14915 1
* 1 7865
* 5 8913
= 15020 50
refl 15019
law 15022
subst 15021 7865 598 8917 15023
spec 9647 120 9648
subst 15018 15019 599 15024 15025
refl 14914
law 15027
subst 15017 14912 599 15026 15028
subst 14918 14919 14546 15015 15029
spec 9657 120 9666
subst 14911 14914 14546 15030 15031
refl 14908
law 15033
subst 14910 14902 14546 15032 15034
+ 1 14905
= 14906 15036
= 14904 1
* 1 6717
* 5 8952
= 15040 50
refl 15039
law 15042
subst 15041 6717 592 8956 15043
spec 9686 120 9687
subst 15038 15039 593 15044 15045
refl 14903
law 15047
subst 15037 14901 593 15046 15048
subst 14907 14908 14547 15035 15049
spec 9696 120 9705
subst 14900 14903 14547 15050 15051
= 268 178
refl 196
law 15054
subst 15053 164 9461 10073 15055
subst 14897 14898 14547 15052 15056
refl 14894
law 15058
subst 14896 196 14547 15057 15059
+ 1 268
= 269 15061
= 260 1
* 8803 118
* 8812 150
= 15065 1
* 8797 118
* 8802 118
+ 15067 15068
* 8805 150
* 8811 150
+ 15070 15071
= 15072 1
+ 595 15068
+ 721 15071
= 15075 817
= 15071 1
* 8798 118
* 8801 118
+ 15078 15079
* 8806 150
* 8810 150
+ 15081 15082
= 15083 1
+ 605 15079
+ 731 15082
= 15086 852
= 15082 1
* 8799 118
* 8800 118
+ 15089 15090
* 8807 150
* 8809 150
+ 15092 15093
= 15094 1
+ 609 15090
+ 735 15093
= 15097 880
= 15093 1
* 7504 118
* 335 118
+ 15100 15101
* 8808 150
* 411 150
+ 15103 15104
= 15105 1
+ 612 15101
+ 738 15104
= 15108 901
= 15104 1
* 143 118
+ 15111 8862
* 142 150
* 251 150
+ 15113 15114
= 15115 1
+ 627 8862
+ 780 15114
= 15118 1196
spec 8876 118 8877
refl 15117
law 15121
subst 15119 8862 637 15120 15122
+ 1 15114
= 15115 15124
spec 8887 118 8888
refl 15112
law 15127
subst 15125 15111 627 15126 15128
subst 15116 15117 2845 15123 15129
spec 8896 118 8903
subst 15110 15112 2845 15130 15131
refl 15107
law 15133
subst 15109 15101 2845 15132 15134
+ 1 15104
= 15105 15136
= 15103 1
* 5 7738
* 17 9637
= 15140 61
refl 15139
law 15142
subst 15141 7738 602 9641 15143
spec 8923 118 8924
subst 15138 15139 612 15144 15145
refl 15102
law 15147
subst 15137 15100 612 15146 15148
subst 15106 15107 14539 15135 15149
spec 8933 118 8942
subst 15099 15102 14539 15150 15151
refl 15096
law 15153
subst 15098 15090 14539 15152 15154
+ 1 15093
= 15094 15156
= 15092 1
* 5 6587
* 17 9676
= 15160 61
refl 15159
law 15162
subst 15161 6587 596 9680 15163
spec 8962 118 8963
subst 15158 15159 609 15164 15165
refl 15091
law 15167
subst 15157 15089 609 15166 15168
subst 15095 15096 14540 15155 15169
spec 8972 118 8981
subst 15088 15091 14540 15170 15171
refl 15085
law 15173
subst 15087 15079 14540 15172 15174
+ 1 15082
= 15083 15176
= 15081 1
* 1 6648
* 5 9560
= 15180 50
refl 15179
law 15182
subst 15181 6648 604 9564 15183
spec 9001 118 9002
subst 15178 15179 605 15184 15185
refl 15080
law 15187
subst 15177 15078 605 15186 15188
subst 15084 15085 14541 15175 15189
spec 9011 118 9020
subst 15077 15080 14541 15190 15191
refl 15074
law 15193
subst 15076 15068 14541 15192 15194
+ 1 15071
= 15072 15196
= 15070 1
* 1 7934
* 5 9598
= 15200 50
refl 15199
law 15202
subst 15201 7934 594 9602 15203
spec 9039 118 9040
subst 15198 15199 595 15204 15205
refl 15069
law 15207
subst 15197 15067 595 15206 15208
subst 15073 15074 14542 15195 15209
spec 9049 118 9058
subst 15066 15069 14542 15210 15211
= 260 3613
refl 195
law 15214
subst 15213 156 8803 9445 15215
subst 15063 15064 14542 15212 15216
refl 197
law 15218
subst 15062 195 14542 15217 15219
subst 14538 14894 14548 15060 15220
subst 14538 14548 11804 14893 15221
refl 207
law 15223
subst 14537 197 11804 15222 15224
subst 11796 13303 11820 14535 15225
subst 11796 11820 10109 13302 15226
refl 248
law 15228
subst 11795 207 10109 15227 15229
subst 589 11560 10110 11793 15230
subst 589 10110 676 11559 15231
subst 589 676 249 10093 15232
mp 250 588 15233
* 82 45
* 17 0
+ 15235 15236
+ 15237 17
* 17 45
* 82 0
+ 15239 15240
+ 15241 82
= 15238 15242
+ 241 15241
+ 245 15237
= 15244 15245
* 81 0
+ 15235 15247
+ 319 15248
* 81 45
+ 15250 15240
+ 308 15251
= 15249 15252
+ 15251 1
+ 15248 81
= 15254 15255
imp 15256 324
imp 15253 15257
* 79 0
+ 15250 15259
+ 394 15260
* 79 45
+ 15262 15247
+ 383 15263
= 15261 15264
+ 15263 1
+ 15260 5
= 15266 15267
imp 15268 399
imp 15265 15269
all 15270
+ 467 17
* 79 457
* 120 465
+ 15273 15274
* 120 45
+ 15276 15259
+ 15275 15277
= 15272 15278
+ 15277 1
= 15280 18
+ 15275 5
= 470 15282
imp 15281 15283
imp 15279 15284
all 15285
all 15286
* 332 332
+ 15288 452
* 408 369
* 481 377
+ 15290 15291
+ 15289 15292
* 118 15293
* 253 332
* 332 253
+ 15295 15296
* 481 369
* 408 377
+ 15298 15299
+ 15297 15300
* 120 15301
+ 15294 15302
+ 15303 17
* 120 15293
* 118 15301
+ 15305 15306
+ 15307 82
= 15304 15308
+ 15303 1
+ 15307 5
= 15310 15311
imp 86 15312
imp 15309 15313
all 15314
all 15315
all 15316
* 408 408
+ 15318 15288
* 481 453
* 537 461
+ 15320 15321
+ 15319 15322
* 150 15323
* 332 408
* 408 332
+ 15325 15326
* 537 453
* 481 461
+ 15328 15329
+ 15327 15330
* 118 15331
+ 15324 15332
+ 15333 17
= 15334 83
+ 15333 1
= 15336 88
imp 86 15337
imp 15335 15338
all 15339
all 15340
all 15341
all 15342
spec 96 241 218
spec 15343 245 15344
spec 15317 15237 15345
spec 15287 15241 15346
spec 15271 82 15347
spec 15258 17 15348
+ 231 0
+ 239 45
= 15350 15351
+ 82 17
+ 17 82
= 15353 15354
+ 82 81
= 83 15356
+ 298 1
+ 306 45
= 15358 15359
+ 15235 99
+ 319 15361
+ 15250 101
+ 308 15363
= 15362 15364
imp 15360 15365
imp 15357 15366
+ 79 81
+ 81 79
= 15368 15369
+ 373 1
+ 381 5
= 15371 15372
+ 394 106
+ 383 100
= 15374 15375
imp 15373 15376
imp 15370 15377
all 15378
+ 79 120
= 121 15380
+ 457 1
= 15382 18
* 79 17
+ 458 15384
+ 98 3459
+ 15385 15386
+ 15273 124
+ 3402 105
+ 15388 15389
= 15387 15390
imp 15383 15391
imp 15381 15392
all 15393
all 15394
+ 118 120
+ 120 118
= 15396 15397
+ 3402 7105
+ 125 15399
+ 3507 3459
+ 129 15401
= 15400 15402
imp 86 15403
imp 15398 15404
all 15405
all 15406
all 15407
+ 150 81
+ 118 150
= 15409 15410
+ 7604 128
+ 104 3612
+ 15412 15413
+ 123 7655
+ 7760 99
+ 15415 15416
= 15414 15417
imp 86 15418
imp 15411 15419
all 15420
all 15421
all 15422
all 15423
+ 145 81
+ 150 79
= 15425 15426
+ 6365 7655
+ 15428 106
+ 7604 6446
+ 15430 100
= 15429 15431
imp 86 15432
imp 15427 15433
all 15434
all 15435
all 15436
all 15437
all 15438
+ 253 81
= 15440 121
+ 6448 124
+ 15442 106
+ 127 6537
+ 15444 100
= 15443 15445
imp 86 15446
imp 15441 15447
all 15448
all 15449
all 15450
all 15451
all 15452
all 15453
spec 140 82 218
spec 15454 17 15455
spec 15439 82 15456
spec 15424 17 15457
spec 15408 231 15458
spec 15395 239 15459
spec 15379 45 15460
spec 15367 0 15461
+ 81 1
+ 1 81
= 15463 15464
spec 15 82 218
spec 15465 17 15466
mp 15355 15462 15467
mp 15352 15468 218
mp 15246 15349 15469
+ 15251 82
= 15471 1
= 1 15255
= 15255 15464
= 15248 1
+ 17 0
add0 17
law 15477
+ 17 15240
+ 82 15247
= 15480 85
mul0 82
law 15482
refl 15479
law 15484
subst 15481 15240 0 15483 15485
+ 1 15247
= 15248 15487
spec 47 17 218
refl 15241
law 15490
subst 15488 15239 17 15489 15491
subst 15475 15479 15476 15486 15492
subst 15475 15476 17 15478 15493
refl 15242
law 15495
subst 15474 15241 17 15494 15496
subst 15473 15242 15354 15497 15496
+ 1 82
= 15471 15499
= 15251 1
+ 82 0
add0 82
law 15503
+ 82 15236
+ 81 15240
= 15506 15463
mul0 17
law 15508
refl 15505
law 15510
subst 15507 15236 0 15509 15511
+ 1 15240
= 15251 15513
spec 47 82 218
refl 15237
law 15516
subst 15514 15235 82 15515 15517
subst 15501 15505 15502 15512 15518
subst 15501 15502 82 15504 15519
refl 15238
law 15521
subst 15500 15237 82 15520 15522
subst 15472 15353 15354 15467 15523
subst 15472 15354 15242 15498 15524
mp 15243 15470 15525
mp 247 15234 15526
mp 217 218 15527
* 5 231
* 1 239
+ 15529 15530
+ 15531 1
* 1 231
* 5 239
+ 15533 15534
+ 15535 5
= 15532 15536
+ 184 15535
+ 192 15531
= 15538 15539
* 259 120
* 267 79
+ 15541 15542
* 273 150
* 279 118
+ 15544 15545
+ 15543 15546
* 5 298
* 17 306
+ 15548 15549
+ 15547 15550
* 267 120
* 259 79
+ 15552 15553
* 279 150
* 273 118
+ 15555 15556
+ 15554 15557
* 17 298
* 5 306
+ 15559 15560
+ 15558 15561
= 15551 15562
+ 15561 1
+ 15550 17
= 15564 15565
+ 15547 1
+ 15558 17
= 15567 15568
imp 15566 15569
imp 15563 15570
* 338 118
* 346 120
+ 15572 15573
* 352 145
* 358 150
+ 15575 15576
+ 15574 15577
* 17 373
* 82 381
+ 15579 15580
+ 15578 15581
* 346 118
* 338 120
+ 15583 15584
* 358 145
* 352 150
+ 15586 15587
+ 15585 15588
* 82 373
* 17 381
+ 15590 15591
+ 15589 15592
= 15582 15593
+ 15592 1
+ 15581 5
= 15595 15596
+ 15578 1
+ 15589 5
= 15598 15599
imp 15597 15600
imp 15594 15601
all 15602
* 414 150
* 422 118
+ 15604 15605
* 428 253
* 434 145
+ 15607 15608
+ 15606 15609
+ 15610 17
* 422 150
* 414 118
+ 15612 15613
* 434 253
* 428 145
+ 15615 15616
+ 15614 15617
* 81 457
* 82 465
+ 15619 15620
+ 15618 15621
= 15611 15622
+ 15621 1
= 15624 18
+ 15610 1
+ 15618 5
= 15626 15627
imp 15625 15628
imp 15623 15629
all 15630
all 15631
* 487 145
* 495 150
+ 15633 15634
* 501 332
* 507 253
+ 15636 15637
+ 15635 15638
+ 15639 17
* 495 145
* 487 150
+ 15641 15642
* 507 332
* 501 253
+ 15644 15645
+ 15643 15646
+ 15647 82
= 15640 15648
+ 15639 1
+ 15647 5
= 15650 15651
imp 86 15652
imp 15649 15653
all 15654
all 15655
all 15656
* 543 253
* 551 145
+ 15658 15659
* 557 408
* 563 332
+ 15661 15662
+ 15660 15663
+ 15664 17
= 15665 83
+ 15664 1
= 15667 88
imp 86 15668
imp 15666 15669
all 15670
all 15671
all 15672
all 15673
spec 96 184 218
spec 15674 192 15675
spec 15657 15531 15676
spec 15632 15535 15677
spec 15603 5 15678
spec 15571 1 15679
= 15551 1
* 1 614
* 1 616
* 1 618
* 1 620
* 1 622
* 1 624
* 1 219
* 5 614
* 5 616
* 5 618
* 5 620
* 5 622
* 5 624
* 5 220
* 5 219
* 17 275
* 17 262
* 17 293
* 82 275
* 82 262
* 82 354
+ 6261 15702
+ 15701 15703
+ 15700 15704
+ 7506 15705
+ 15699 15706
+ 15698 15707
+ 15697 15708
+ 15696 15709
+ 7505 15710
+ 7505 15711
+ 15695 15712
+ 15694 15713
+ 15693 15714
+ 15692 15715
+ 15692 15716
+ 15691 15717
+ 15691 15718
+ 15690 15719
+ 15689 15720
+ 15688 15721
+ 6539 15722
+ 6539 15723
+ 6369 15724
+ 15687 15725
+ 15686 15726
+ 15685 15727
+ 15685 15728
+ 15684 15729
+ 15684 15730
+ 15683 15731
+ 15682 15732
= 1 15562
= 15562 1
+ 7505 15709
+ 7505 15736
+ 15694 15737
+ 15691 15738
+ 15691 15739
+ 15690 15740
+ 15688 15741
+ 6369 15742
+ 15686 15743
+ 15685 15744
+ 15685 15745
+ 15682 15746
+ 15695 15696
+ 15693 15748
+ 15692 15749
+ 15692 15750
+ 15689 15751
+ 6539 15752
+ 6539 15753
+ 15687 15754
+ 15684 15755
+ 15684 15756
+ 15683 15757
+ 15747 15758
* 5 740
* 5 742
* 5 289
* 17 745
* 17 600
* 17 748
* 82 341
* 82 430
* 81 354
+ 6848 590
+ 618 15769
+ 15768 15770
+ 15767 15771
+ 636 15772
+ 15766 15773
+ 15702 15774
+ 7998 15775
+ 7998 15776
+ 15765 15777
+ 15764 15778
+ 15764 15779
+ 15763 15780
+ 15762 15781
+ 15696 15782
+ 15761 15783
+ 15760 15784
+ 15760 15785
+ 15694 15786
* 5 745
* 5 748
* 5 300
* 17 740
* 17 742
* 17 289
+ 628 15793
+ 15792 15794
+ 15791 15795
+ 15791 15796
+ 625 15797
+ 15790 15798
+ 15790 15799
+ 15789 15800
+ 611 15801
+ 611 15802
+ 15788 15803
+ 15787 15804
= 15805 1
+ 15746 15758
+ 15682 15807
+ 15786 15804
+ 15694 15809
+ 15694 1
= 15810 15811
= 15809 1
+ 15684 15728
+ 15684 15814
+ 15683 15815
+ 15685 15816
+ 15793 15775
+ 7998 15818
+ 7998 15819
+ 628 15820
+ 15765 15821
+ 15792 15822
+ 15791 15823
+ 15791 15824
+ 15764 15825
+ 15764 15826
+ 15763 15827
+ 625 15828
+ 15762 15829
+ 15790 15830
+ 15790 15831
+ 15696 15832
+ 15789 15833
+ 15761 15834
+ 15760 15835
+ 611 15836
+ 611 15837
+ 15788 15838
+ 15760 15839
= 15840 1
+ 15685 15815
+ 15683 15842
+ 15760 15838
+ 15788 15844
+ 15788 1
= 15845 15846
= 15844 1
+ 15685 15814
+ 15684 15849
+ 15760 15837
+ 611 15851
+ 611 1
= 15852 15853
+ 15760 15853
+ 15760 1
+ 611 15856
= 15855 15857
* 17 962
+ 15859 8
+ 15859 1
+ 5 15861
= 15860 15862
all 15863
spec 34 15685 218
spec 15864 15684 15865
spec 15858 15728 15866
refl 15850
law 15868
subst 15854 15849 15730 15867 15869
spec 15858 15814 15866
subst 15848 15850 15731 15870 15871
refl 15843
law 15873
subst 15847 15842 15731 15872 15874
+ 15760 15846
+ 15788 15856
= 15876 15877
spec 15864 15683 15865
spec 15878 15815 15879
subst 15841 15843 15732 15875 15880
+ 15745 15758
+ 15685 15882
+ 15785 15804
+ 15760 15884
= 15885 15856
= 15884 1
+ 15684 15727
+ 15684 15888
+ 15683 15889
+ 15685 15890
+ 611 15835
+ 611 15892
+ 15788 15893
+ 15760 15894
= 15895 1
+ 15685 15889
+ 15683 15897
+ 15760 15893
+ 15788 15899
= 15900 15846
= 15899 1
+ 15685 15888
+ 15684 15903
+ 15760 15892
+ 611 15905
= 15906 15853
spec 15858 15727 15866
refl 15904
law 15909
subst 15907 15903 15814 15908 15910
spec 15858 15888 15866
subst 15902 15904 15815 15911 15912
refl 15898
law 15914
subst 15901 15897 15815 15913 15915
spec 15878 15889 15879
subst 15896 15898 15816 15916 15917
+ 15744 15758
+ 15685 15919
+ 15784 15804
+ 15760 15921
= 15922 15856
= 15921 1
+ 15684 15726
+ 15684 15925
+ 15683 15926
+ 15686 15927
+ 611 15834
+ 611 15929
+ 15788 15930
+ 15761 15931
= 15932 1
+ 15686 15926
+ 15683 15934
+ 15761 15930
+ 15788 15936
= 15937 15846
= 15936 1
+ 15686 15925
+ 15684 15940
+ 15761 15929
+ 611 15942
= 15943 15853
+ 15761 15853
+ 15761 1
+ 611 15946
= 15945 15947
* 17 1053
+ 15949 8
+ 15949 1
+ 5 15951
= 15950 15952
all 15953
spec 34 15686 218
spec 15954 15684 15955
spec 15948 15726 15956
refl 15941
law 15958
subst 15944 15940 15888 15957 15959
spec 15948 15925 15956
subst 15939 15941 15889 15960 15961
refl 15935
law 15963
subst 15938 15934 15889 15962 15964
+ 15761 15846
+ 15788 15946
= 15966 15967
spec 15954 15683 15955
spec 15968 15926 15969
subst 15933 15935 15890 15965 15970
+ 15743 15758
+ 15686 15972
+ 15783 15804
+ 15761 15974
= 15975 15946
= 15974 1
+ 15687 15724
+ 15684 15978
+ 15684 15979
+ 15683 15980
+ 6369 15981
+ 15789 15832
+ 611 15983
+ 611 15984
+ 15788 15985
+ 15696 15986
= 15987 1
+ 6369 15980
+ 15683 15989
+ 15696 15985
+ 15788 15991
= 15992 15846
= 15991 1
+ 6369 15979
+ 15684 15995
+ 15696 15984
+ 611 15997
= 15998 15853
= 15997 1
+ 6369 15978
+ 15684 16001
+ 15696 15983
+ 611 16003
= 16004 15853
+ 15789 1
+ 15696 16006
+ 15696 1
+ 15789 16008
= 16007 16009
+ 15793 8
+ 15793 1
+ 5 16012
= 16011 16013
all 16014
spec 34 6369 218
spec 16015 15687 16016
spec 16010 15724 16017
refl 16002
law 16019
subst 16005 16001 15726 16018 16020
+ 15696 15853
+ 611 16008
= 16022 16023
spec 16015 15684 16016
spec 16024 15978 16025
subst 16000 16002 15925 16021 16026
refl 15996
law 16028
subst 15999 15995 15925 16027 16029
spec 16024 15979 16025
subst 15994 15996 15926 16030 16031
refl 15990
law 16033
subst 15993 15989 15926 16032 16034
+ 15696 15846
+ 15788 16008
= 16036 16037
spec 16015 15683 16016
spec 16038 15980 16039
subst 15988 15990 15927 16035 16040
+ 15742 15758
+ 6369 16042
+ 15782 15804
+ 15696 16044
= 16045 16008
= 16044 1
+ 6539 15721
+ 6539 16048
+ 15687 16049
+ 15684 16050
+ 15684 16051
+ 15683 16052
+ 15688 16053
+ 15790 15829
+ 15790 16055
+ 15789 16056
+ 611 16057
+ 611 16058
+ 15788 16059
+ 15762 16060
= 16061 1
+ 15688 16052
+ 15683 16063
+ 15762 16059
+ 15788 16065
= 16066 15846
= 16065 1
+ 15688 16051
+ 15684 16069
+ 15762 16058
+ 611 16071
= 16072 15853
= 16071 1
+ 15688 16050
+ 15684 16075
+ 15762 16057
+ 611 16077
= 16078 15853
= 16077 1
+ 15688 16049
+ 15687 16081
+ 15762 16056
+ 15789 16083
= 16084 16006
= 16083 1
+ 15688 16048
+ 6539 16087
+ 15762 16055
+ 15790 16089
+ 15790 1
= 16090 16091
+ 15762 16091
+ 15762 1
+ 15790 16094
= 16093 16095
* 17 368
+ 16097 8
+ 16097 1
+ 5 16099
= 16098 16100
all 16101
spec 34 15688 218
spec 16102 6539 16103
spec 16096 15721 16104
refl 16088
law 16106
subst 16092 16087 15723 16105 16107
spec 16096 16048 16104
subst 16086 16088 15724 16108 16109
refl 16082
law 16111
subst 16085 16081 15724 16110 16112
+ 15762 16006
+ 15789 16094
= 16114 16115
spec 16102 15687 16103
spec 16116 16049 16117
subst 16080 16082 15978 16113 16118
refl 16076
law 16120
subst 16079 16075 15978 16119 16121
+ 15762 15853
+ 611 16094
= 16123 16124
spec 16102 15684 16103
spec 16125 16050 16126
subst 16074 16076 15979 16122 16127
refl 16070
law 16129
subst 16073 16069 15979 16128 16130
spec 16125 16051 16126
subst 16068 16070 15980 16131 16132
refl 16064
law 16134
subst 16067 16063 15980 16133 16135
+ 15762 15846
+ 15788 16094
= 16137 16138
spec 16102 15683 16103
spec 16139 16052 16140
subst 16062 16064 15981 16136 16141
+ 15741 15758
+ 15688 16143
+ 15781 15804
+ 15762 16145
= 16146 16094
= 16145 1
+ 15689 15719
+ 6539 16149
+ 6539 16150
+ 15687 16151
+ 15684 16152
+ 15684 16153
+ 15683 16154
+ 15690 16155
+ 625 15827
+ 15790 16157
+ 15790 16158
+ 15789 16159
+ 611 16160
+ 611 16161
+ 15788 16162
+ 15763 16163
= 16164 1
+ 15690 16154
+ 15683 16166
+ 15763 16162
+ 15788 16168
= 16169 15846
= 16168 1
+ 15690 16153
+ 15684 16172
+ 15763 16161
+ 611 16174
= 16175 15853
= 16174 1
+ 15690 16152
+ 15684 16178
+ 15763 16160
+ 611 16180
= 16181 15853
= 16180 1
+ 15690 16151
+ 15687 16184
+ 15763 16159
+ 15789 16186
= 16187 16006
= 16186 1
+ 15690 16150
+ 6539 16190
+ 15763 16158
+ 15790 16192
= 16193 16091
= 16192 1
+ 15690 16149
+ 6539 16196
+ 15763 16157
+ 15790 16198
= 16199 16091
+ 625 1
+ 15763 16201
+ 15763 1
+ 625 16203
= 16202 16204
* 82 1311
+ 16206 8
+ 16206 1
+ 5 16208
= 16207 16209
all 16210
spec 34 15690 218
spec 16211 15689 16212
spec 16205 15719 16213
refl 16197
law 16215
subst 16200 16196 15721 16214 16216
+ 15763 16091
+ 15790 16203
= 16218 16219
spec 16211 6539 16212
spec 16220 16149 16221
subst 16195 16197 16048 16217 16222
refl 16191
law 16224
subst 16194 16190 16048 16223 16225
spec 16220 16150 16221
subst 16189 16191 16049 16226 16227
refl 16185
law 16229
subst 16188 16184 16049 16228 16230
+ 15763 16006
+ 15789 16203
= 16232 16233
spec 16211 15687 16212
spec 16234 16151 16235
subst 16183 16185 16050 16231 16236
refl 16179
law 16238
subst 16182 16178 16050 16237 16239
+ 15763 15853
+ 611 16203
= 16241 16242
spec 16211 15684 16212
spec 16243 16152 16244
subst 16177 16179 16051 16240 16245
refl 16173
law 16247
subst 16176 16172 16051 16246 16248
spec 16243 16153 16244
subst 16171 16173 16052 16249 16250
refl 16167
law 16252
subst 16170 16166 16052 16251 16253
+ 15763 15846
+ 15788 16203
= 16255 16256
spec 16211 15683 16212
spec 16257 16154 16258
subst 16165 16167 16053 16254 16259
+ 15740 15758
+ 15690 16261
+ 15780 15804
+ 15763 16263
= 16264 16203
= 16263 1
+ 15689 15718
+ 6539 16267
+ 6539 16268
+ 15687 16269
+ 15684 16270
+ 15684 16271
+ 15683 16272
+ 15691 16273
+ 625 15826
+ 15790 16275
+ 15790 16276
+ 15789 16277
+ 611 16278
+ 611 16279
+ 15788 16280
+ 15764 16281
= 16282 1
+ 15691 16272
+ 15683 16284
+ 15764 16280
+ 15788 16286
= 16287 15846
= 16286 1
+ 15691 16271
+ 15684 16290
+ 15764 16279
+ 611 16292
= 16293 15853
= 16292 1
+ 15691 16270
+ 15684 16296
+ 15764 16278
+ 611 16298
= 16299 15853
= 16298 1
+ 15691 16269
+ 15687 16302
+ 15764 16277
+ 15789 16304
= 16305 16006
= 16304 1
+ 15691 16268
+ 6539 16308
+ 15764 16276
+ 15790 16310
= 16311 16091
= 16310 1
+ 15691 16267
+ 6539 16314
+ 15764 16275
+ 15790 16316
= 16317 16091
+ 15764 16201
+ 15764 1
+ 625 16320
= 16319 16321
* 82 726
+ 16323 8
+ 16323 1
+ 5 16325
= 16324 16326
all 16327
spec 34 15691 218
spec 16328 15689 16329
spec 16322 15718 16330
refl 16315
law 16332
subst 16318 16314 16149 16331 16333
+ 15764 16091
+ 15790 16320
= 16335 16336
spec 16328 6539 16329
spec 16337 16267 16338
subst 16313 16315 16150 16334 16339
refl 16309
law 16341
subst 16312 16308 16150 16340 16342
spec 16337 16268 16338
subst 16307 16309 16151 16343 16344
refl 16303
law 16346
subst 16306 16302 16151 16345 16347
+ 15764 16006
+ 15789 16320
= 16349 16350
spec 16328 15687 16329
spec 16351 16269 16352
subst 16301 16303 16152 16348 16353
refl 16297
law 16355
subst 16300 16296 16152 16354 16356
+ 15764 15853
+ 611 16320
= 16358 16359
spec 16328 15684 16329
spec 16360 16270 16361
subst 16295 16297 16153 16357 16362
refl 16291
law 16364
subst 16294 16290 16153 16363 16365
spec 16360 16271 16361
subst 16289 16291 16154 16366 16367
refl 16285
law 16369
subst 16288 16284 16154 16368 16370
+ 15764 15846
+ 15788 16320
= 16372 16373
spec 16328 15683 16329
spec 16374 16272 16375
subst 16283 16285 16155 16371 16376
+ 15739 15758
+ 15691 16378
+ 15779 15804
+ 15764 16380
= 16381 16320
= 16380 1
+ 15689 15717
+ 6539 16384
+ 6539 16385
+ 15687 16386
+ 15684 16387
+ 15684 16388
+ 15683 16389
+ 15691 16390
+ 625 15825
+ 15790 16392
+ 15790 16393
+ 15789 16394
+ 611 16395
+ 611 16396
+ 15788 16397
+ 15764 16398
= 16399 1
+ 15691 16389
+ 15683 16401
+ 15764 16397
+ 15788 16403
= 16404 15846
= 16403 1
+ 15691 16388
+ 15684 16407
+ 15764 16396
+ 611 16409
= 16410 15853
= 16409 1
+ 15691 16387
+ 15684 16413
+ 15764 16395
+ 611 16415
= 16416 15853
= 16415 1
+ 15691 16386
+ 15687 16419
+ 15764 16394
+ 15789 16421
= 16422 16006
= 16421 1
+ 15691 16385
+ 6539 16425
+ 15764 16393
+ 15790 16427
= 16428 16091
= 16427 1
+ 15691 16384
+ 6539 16431
+ 15764 16392
+ 15790 16433
= 16434 16091
spec 16322 15717 16330
refl 16432
law 16437
subst 16435 16431 16267 16436 16438
spec 16337 16384 16338
subst 16430 16432 16268 16439 16440
refl 16426
law 16442
subst 16429 16425 16268 16441 16443
spec 16337 16385 16338
subst 16424 16426 16269 16444 16445
refl 16420
law 16447
subst 16423 16419 16269 16446 16448
spec 16351 16386 16352
subst 16418 16420 16270 16449 16450
refl 16414
law 16452
subst 16417 16413 16270 16451 16453
spec 16360 16387 16361
subst 16412 16414 16271 16454 16455
refl 16408
law 16457
subst 16411 16407 16271 16456 16458
spec 16360 16388 16361
subst 16406 16408 16272 16459 16460
refl 16402
law 16462
subst 16405 16401 16272 16461 16463
spec 16374 16389 16375
subst 16400 16402 16273 16464 16465
+ 15738 15758
+ 15691 16467
+ 15778 15804
+ 15764 16469
= 16470 16320
= 16469 1
+ 15693 15713
+ 15692 16473
+ 15692 16474
+ 15689 16475
+ 6539 16476
+ 6539 16477
+ 15687 16478
+ 15684 16479
+ 15684 16480
+ 15683 16481
+ 15694 16482
+ 15792 15821
+ 15791 16484
+ 15791 16485
+ 625 16486
+ 15790 16487
+ 15790 16488
+ 15789 16489
+ 611 16490
+ 611 16491
+ 15788 16492
+ 15765 16493
= 16494 1
+ 15694 16481
+ 15683 16496
+ 15765 16492
+ 15788 16498
= 16499 15846
= 16498 1
+ 15694 16480
+ 15684 16502
+ 15765 16491
+ 611 16504
= 16505 15853
= 16504 1
+ 15694 16479
+ 15684 16508
+ 15765 16490
+ 611 16510
= 16511 15853
= 16510 1
+ 15694 16478
+ 15687 16514
+ 15765 16489
+ 15789 16516
= 16517 16006
= 16516 1
+ 15694 16477
+ 6539 16520
+ 15765 16488
+ 15790 16522
= 16523 16091
= 16522 1
+ 15694 16476
+ 6539 16526
+ 15765 16487
+ 15790 16528
= 16529 16091
= 16528 1
+ 15694 16475
+ 15689 16532
+ 15765 16486
+ 625 16534
= 16535 16201
= 16534 1
+ 15694 16474
+ 15692 16538
+ 15765 16485
+ 15791 16540
+ 15791 1
= 16541 16542
= 16540 1
+ 15694 16473
+ 15692 16545
+ 15765 16484
+ 15791 16547
= 16548 16542
+ 15792 1
+ 15765 16550
+ 15765 1
+ 15792 16552
= 16551 16553
* 82 1661
+ 16555 8
+ 16555 1
+ 5 16557
= 16556 16558
all 16559
spec 34 15694 218
spec 16560 15693 16561
spec 16554 15713 16562
refl 16546
law 16564
subst 16549 16545 15715 16563 16565
+ 15765 16542
+ 15791 16552
= 16567 16568
spec 16560 15692 16561
spec 16569 16473 16570
subst 16544 16546 15716 16566 16571
refl 16539
law 16573
subst 16543 16538 15716 16572 16574
spec 16569 16474 16570
subst 16537 16539 15717 16575 16576
refl 16533
law 16578
subst 16536 16532 15717 16577 16579
+ 15765 16201
+ 625 16552
= 16581 16582
spec 16560 15689 16561
spec 16583 16475 16584
subst 16531 16533 16384 16580 16585
refl 16527
law 16587
subst 16530 16526 16384 16586 16588
+ 15765 16091
+ 15790 16552
= 16590 16591
spec 16560 6539 16561
spec 16592 16476 16593
subst 16525 16527 16385 16589 16594
refl 16521
law 16596
subst 16524 16520 16385 16595 16597
spec 16592 16477 16593
subst 16519 16521 16386 16598 16599
refl 16515
law 16601
subst 16518 16514 16386 16600 16602
+ 15765 16006
+ 15789 16552
= 16604 16605
spec 16560 15687 16561
spec 16606 16478 16607
subst 16513 16515 16387 16603 16608
refl 16509
law 16610
subst 16512 16508 16387 16609 16611
+ 15765 15853
+ 611 16552
= 16613 16614
spec 16560 15684 16561
spec 16615 16479 16616
subst 16507 16509 16388 16612 16617
refl 16503
law 16619
subst 16506 16502 16388 16618 16620
spec 16615 16480 16616
subst 16501 16503 16389 16621 16622
refl 16497
law 16624
subst 16500 16496 16389 16623 16625
+ 15765 15846
+ 15788 16552
= 16627 16628
spec 16560 15683 16561
spec 16629 16481 16630
subst 16495 16497 16390 16626 16631
+ 15737 15758
+ 15694 16633
+ 15777 15804
+ 15765 16635
= 16636 16552
= 16635 1
+ 15695 15711
+ 15693 16639
+ 15692 16640
+ 15692 16641
+ 15689 16642
+ 6539 16643
+ 6539 16644
+ 15687 16645
+ 15684 16646
+ 15684 16647
+ 15683 16648
+ 7505 16649
+ 628 15819
+ 15792 16651
+ 15791 16652
+ 15791 16653
+ 625 16654
+ 15790 16655
+ 15790 16656
+ 15789 16657
+ 611 16658
+ 611 16659
+ 15788 16660
+ 7998 16661
= 16662 1
+ 7505 16648
+ 15683 16664
+ 7998 16660
+ 15788 16666
= 16667 15846
= 16666 1
+ 7505 16647
+ 15684 16670
+ 7998 16659
+ 611 16672
= 16673 15853
= 16672 1
+ 7505 16646
+ 15684 16676
+ 7998 16658
+ 611 16678
= 16679 15853
= 16678 1
+ 7505 16645
+ 15687 16682
+ 7998 16657
+ 15789 16684
= 16685 16006
= 16684 1
+ 7505 16644
+ 6539 16688
+ 7998 16656
+ 15790 16690
= 16691 16091
= 16690 1
+ 7505 16643
+ 6539 16694
+ 7998 16655
+ 15790 16696
= 16697 16091
= 16696 1
+ 7505 16642
+ 15689 16700
+ 7998 16654
+ 625 16702
= 16703 16201
= 16702 1
+ 7505 16641
+ 15692 16706
+ 7998 16653
+ 15791 16708
= 16709 16542
= 16708 1
+ 7505 16640
+ 15692 16712
+ 7998 16652
+ 15791 16714
= 16715 16542
= 16714 1
+ 7505 16639
+ 15693 16718
+ 7998 16651
+ 15792 16720
= 16721 16550
+ 628 1
+ 7998 16723
+ 628 8000
= 16724 16725
* 82 375
+ 16727 8
+ 16727 1
+ 5 16729
= 16728 16730
all 16731
spec 34 7505 218
spec 16732 15695 16733
spec 16726 15711 16734
refl 16719
law 16736
subst 16722 16718 15713 16735 16737
+ 7998 16550
+ 15792 8000
= 16739 16740
spec 16732 15693 16733
spec 16741 16639 16742
subst 16717 16719 16473 16738 16743
refl 16713
law 16745
subst 16716 16712 16473 16744 16746
+ 7998 16542
+ 15791 8000
= 16748 16749
spec 16732 15692 16733
spec 16750 16640 16751
subst 16711 16713 16474 16747 16752
refl 16707
law 16754
subst 16710 16706 16474 16753 16755
spec 16750 16641 16751
subst 16705 16707 16475 16756 16757
refl 16701
law 16759
subst 16704 16700 16475 16758 16760
+ 7998 16201
+ 625 8000
= 16762 16763
spec 16732 15689 16733
spec 16764 16642 16765
subst 16699 16701 16476 16761 16766
refl 16695
law 16768
subst 16698 16694 16476 16767 16769
+ 7998 16091
+ 15790 8000
= 16771 16772
spec 16732 6539 16733
spec 16773 16643 16774
subst 16693 16695 16477 16770 16775
refl 16689
law 16777
subst 16692 16688 16477 16776 16778
spec 16773 16644 16774
subst 16687 16689 16478 16779 16780
refl 16683
law 16782
subst 16686 16682 16478 16781 16783
+ 7998 16006
+ 15789 8000
= 16785 16786
spec 16732 15687 16733
spec 16787 16645 16788
subst 16681 16683 16479 16784 16789
refl 16677
law 16791
subst 16680 16676 16479 16790 16792
+ 7998 15853
+ 611 8000
= 16794 16795
spec 16732 15684 16733
spec 16796 16646 16797
subst 16675 16677 16480 16793 16798
refl 16671
law 16800
subst 16674 16670 16480 16799 16801
spec 16796 16647 16797
subst 16669 16671 16481 16802 16803
refl 16665
law 16805
subst 16668 16664 16481 16804 16806
+ 7998 15846
+ 15788 8000
= 16808 16809
spec 16732 15683 16733
spec 16810 16648 16811
subst 16663 16665 16482 16807 16812
+ 15736 15758
+ 7505 16814
+ 15776 15804
+ 7998 16816
= 16817 8000
= 16816 1
+ 15695 15710
+ 15693 16820
+ 15692 16821
+ 15692 16822
+ 15689 16823
+ 6539 16824
+ 6539 16825
+ 15687 16826
+ 15684 16827
+ 15684 16828
+ 15683 16829
+ 7505 16830
+ 628 15818
+ 15792 16832
+ 15791 16833
+ 15791 16834
+ 625 16835
+ 15790 16836
+ 15790 16837
+ 15789 16838
+ 611 16839
+ 611 16840
+ 15788 16841
+ 7998 16842
= 16843 1
+ 7505 16829
+ 15683 16845
+ 7998 16841
+ 15788 16847
= 16848 15846
= 16847 1
+ 7505 16828
+ 15684 16851
+ 7998 16840
+ 611 16853
= 16854 15853
= 16853 1
+ 7505 16827
+ 15684 16857
+ 7998 16839
+ 611 16859
= 16860 15853
= 16859 1
+ 7505 16826
+ 15687 16863
+ 7998 16838
+ 15789 16865
= 16866 16006
= 16865 1
+ 7505 16825
+ 6539 16869
+ 7998 16837
+ 15790 16871
= 16872 16091
= 16871 1
+ 7505 16824
+ 6539 16875
+ 7998 16836
+ 15790 16877
= 16878 16091
= 16877 1
+ 7505 16823
+ 15689 16881
+ 7998 16835
+ 625 16883
= 16884 16201
= 16883 1
+ 7505 16822
+ 15692 16887
+ 7998 16834
+ 15791 16889
= 16890 16542
= 16889 1
+ 7505 16821
+ 15692 16893
+ 7998 16833
+ 15791 16895
= 16896 16542
= 16895 1
+ 7505 16820
+ 15693 16899
+ 7998 16832
+ 15792 16901
= 16902 16550
spec 16726 15710 16734
refl 16900
law 16905
subst 16903 16899 16639 16904 16906
spec 16741 16820 16742
subst 16898 16900 16640 16907 16908
refl 16894
law 16910
subst 16897 16893 16640 16909 16911
spec 16750 16821 16751
subst 16892 16894 16641 16912 16913
refl 16888
law 16915
subst 16891 16887 16641 16914 16916
spec 16750 16822 16751
subst 16886 16888 16642 16917 16918
refl 16882
law 16920
subst 16885 16881 16642 16919 16921
spec 16764 16823 16765
subst 16880 16882 16643 16922 16923
refl 16876
law 16925
subst 16879 16875 16643 16924 16926
spec 16773 16824 16774
subst 16874 16876 16644 16927 16928
refl 16870
law 16930
subst 16873 16869 16644 16929 16931
spec 16773 16825 16774
subst 16868 16870 16645 16932 16933
refl 16864
law 16935
subst 16867 16863 16645 16934 16936
spec 16787 16826 16788
subst 16862 16864 16646 16937 16938
refl 16858
law 16940
subst 16861 16857 16646 16939 16941
spec 16796 16827 16797
subst 16856 16858 16647 16942 16943
refl 16852
law 16945
subst 16855 16851 16647 16944 16946
spec 16796 16828 16797
subst 16850 16852 16648 16947 16948
refl 16846
law 16950
subst 16849 16845 16648 16949 16951
spec 16810 16829 16811
subst 16844 16846 16649 16952 16953
+ 15709 15758
+ 7505 16955
+ 15775 15804
+ 7998 16957
= 16958 8000
= 16957 1
+ 15696 15708
+ 15695 16961
+ 15693 16962
+ 15692 16963
+ 15692 16964
+ 15689 16965
+ 6539 16966
+ 6539 16967
+ 15687 16968
+ 15684 16969
+ 15684 16970
+ 15683 16971
+ 15697 16972
+ 15793 15774
+ 628 16974
+ 15792 16975
+ 15791 16976
+ 15791 16977
+ 625 16978
+ 15790 16979
+ 15790 16980
+ 15789 16981
+ 611 16982
+ 611 16983
+ 15788 16984
+ 15702 16985
= 16986 1
+ 15697 16971
+ 15683 16988
+ 15702 16984
+ 15788 16990
= 16991 15846
= 16990 1
+ 15697 16970
+ 15684 16994
+ 15702 16983
+ 611 16996
= 16997 15853
= 16996 1
+ 15697 16969
+ 15684 17000
+ 15702 16982
+ 611 17002
= 17003 15853
= 17002 1
+ 15697 16968
+ 15687 17006
+ 15702 16981
+ 15789 17008
= 17009 16006
= 17008 1
+ 15697 16967
+ 6539 17012
+ 15702 16980
+ 15790 17014
= 17015 16091
= 17014 1
+ 15697 16966
+ 6539 17018
+ 15702 16979
+ 15790 17020
= 17021 16091
= 17020 1
+ 15697 16965
+ 15689 17024
+ 15702 16978
+ 625 17026
= 17027 16201
= 17026 1
+ 15697 16964
+ 15692 17030
+ 15702 16977
+ 15791 17032
= 17033 16542
= 17032 1
+ 15697 16963
+ 15692 17036
+ 15702 16976
+ 15791 17038
= 17039 16542
= 17038 1
+ 15697 16962
+ 15693 17042
+ 15702 16975
+ 15792 17044
= 17045 16550
= 17044 1
+ 15697 16961
+ 15695 17048
+ 15702 16974
+ 628 17050
= 17051 16723
+ 15702 16012
+ 15702 1
+ 15793 17054
= 17053 17055
+ 590 8
+ 590 1
+ 5 17058
= 17057 17059
all 17060
spec 34 15697 218
spec 17061 15696 17062
spec 17056 15708 17063
refl 17049
law 17065
subst 17052 17048 15710 17064 17066
+ 15702 16723
+ 628 17054
= 17068 17069
spec 17061 15695 17062
spec 17070 16961 17071
subst 17047 17049 16820 17067 17072
refl 17043
law 17074
subst 17046 17042 16820 17073 17075
+ 15702 16550
+ 15792 17054
= 17077 17078
spec 17061 15693 17062
spec 17079 16962 17080
subst 17041 17043 16821 17076 17081
refl 17037
law 17083
subst 17040 17036 16821 17082 17084
+ 15702 16542
+ 15791 17054
= 17086 17087
spec 17061 15692 17062
spec 17088 16963 17089
subst 17035 17037 16822 17085 17090
refl 17031
law 17092
subst 17034 17030 16822 17091 17093
spec 17088 16964 17089
subst 17029 17031 16823 17094 17095
refl 17025
law 17097
subst 17028 17024 16823 17096 17098
+ 15702 16201
+ 625 17054
= 17100 17101
spec 17061 15689 17062
spec 17102 16965 17103
subst 17023 17025 16824 17099 17104
refl 17019
law 17106
subst 17022 17018 16824 17105 17107
+ 15702 16091
+ 15790 17054
= 17109 17110
spec 17061 6539 17062
spec 17111 16966 17112
subst 17017 17019 16825 17108 17113
refl 17013
law 17115
subst 17016 17012 16825 17114 17116
spec 17111 16967 17112
subst 17011 17013 16826 17117 17118
refl 17007
law 17120
subst 17010 17006 16826 17119 17121
+ 15702 16006
+ 15789 17054
= 17123 17124
spec 17061 15687 17062
spec 17125 16968 17126
subst 17005 17007 16827 17122 17127
refl 17001
law 17129
subst 17004 17000 16827 17128 17130
+ 15702 15853
+ 611 17054
= 17132 17133
spec 17061 15684 17062
spec 17134 16969 17135
subst 16999 17001 16828 17131 17136
refl 16995
law 17138
subst 16998 16994 16828 17137 17139
spec 17134 16970 17135
subst 16993 16995 16829 17140 17141
refl 16989
law 17143
subst 16992 16988 16829 17142 17144
+ 15702 15846
+ 15788 17054
= 17146 17147
spec 17061 15683 17062
spec 17148 16971 17149
subst 16987 16989 16830 17145 17150
+ 15708 15758
+ 15697 17152
+ 15774 15804
+ 15702 17154
= 17155 17054
= 17154 1
+ 15696 15707
+ 15695 17158
+ 15693 17159
+ 15692 17160
+ 15692 17161
+ 15689 17162
+ 6539 17163
+ 6539 17164
+ 15687 17165
+ 15684 17166
+ 15684 17167
+ 15683 17168
+ 15698 17169
+ 15793 15773
+ 628 17171
+ 15792 17172
+ 15791 17173
+ 15791 17174
+ 625 17175
+ 15790 17176
+ 15790 17177
+ 15789 17178
+ 611 17179
+ 611 17180
+ 15788 17181
+ 15766 17182
= 17183 1
+ 15698 17168
+ 15683 17185
+ 15766 17181
+ 15788 17187
= 17188 15846
= 17187 1
+ 15698 17167
+ 15684 17191
+ 15766 17180
+ 611 17193
= 17194 15853
= 17193 1
+ 15698 17166
+ 15684 17197
+ 15766 17179
+ 611 17199
= 17200 15853
= 17199 1
+ 15698 17165
+ 15687 17203
+ 15766 17178
+ 15789 17205
= 17206 16006
= 17205 1
+ 15698 17164
+ 6539 17209
+ 15766 17177
+ 15790 17211
= 17212 16091
= 17211 1
+ 15698 17163
+ 6539 17215
+ 15766 17176
+ 15790 17217
= 17218 16091
= 17217 1
+ 15698 17162
+ 15689 17221
+ 15766 17175
+ 625 17223
= 17224 16201
= 17223 1
+ 15698 17161
+ 15692 17227
+ 15766 17174
+ 15791 17229
= 17230 16542
= 17229 1
+ 15698 17160
+ 15692 17233
+ 15766 17173
+ 15791 17235
= 17236 16542
= 17235 1
+ 15698 17159
+ 15693 17239
+ 15766 17172
+ 15792 17241
= 17242 16550
= 17241 1
+ 15698 17158
+ 15695 17245
+ 15766 17171
+ 628 17247
= 17248 16723
+ 15766 16012
+ 15766 1
+ 15793 17251
= 17250 17252
+ 592 8
+ 592 1
+ 5 17255
= 17254 17256
all 17257
spec 34 15698 218
spec 17258 15696 17259
spec 17253 15707 17260
refl 17246
law 17262
subst 17249 17245 16961 17261 17263
+ 15766 16723
+ 628 17251
= 17265 17266
spec 17258 15695 17259
spec 17267 17158 17268
subst 17244 17246 16962 17264 17269
refl 17240
law 17271
subst 17243 17239 16962 17270 17272
+ 15766 16550
+ 15792 17251
= 17274 17275
spec 17258 15693 17259
spec 17276 17159 17277
subst 17238 17240 16963 17273 17278
refl 17234
law 17280
subst 17237 17233 16963 17279 17281
+ 15766 16542
+ 15791 17251
= 17283 17284
spec 17258 15692 17259
spec 17285 17160 17286
subst 17232 17234 16964 17282 17287
refl 17228
law 17289
subst 17231 17227 16964 17288 17290
spec 17285 17161 17286
subst 17226 17228 16965 17291 17292
refl 17222
law 17294
subst 17225 17221 16965 17293 17295
+ 15766 16201
+ 625 17251
= 17297 17298
spec 17258 15689 17259
spec 17299 17162 17300
subst 17220 17222 16966 17296 17301
refl 17216
law 17303
subst 17219 17215 16966 17302 17304
+ 15766 16091
+ 15790 17251
= 17306 17307
spec 17258 6539 17259
spec 17308 17163 17309
subst 17214 17216 16967 17305 17310
refl 17210
law 17312
subst 17213 17209 16967 17311 17313
spec 17308 17164 17309
subst 17208 17210 16968 17314 17315
refl 17204
law 17317
subst 17207 17203 16968 17316 17318
+ 15766 16006
+ 15789 17251
= 17320 17321
spec 17258 15687 17259
spec 17322 17165 17323
subst 17202 17204 16969 17319 17324
refl 17198
law 17326
subst 17201 17197 16969 17325 17327
+ 15766 15853
+ 611 17251
= 17329 17330
spec 17258 15684 17259
spec 17331 17166 17332
subst 17196 17198 16970 17328 17333
refl 17192
law 17335
subst 17195 17191 16970 17334 17336
spec 17331 17167 17332
subst 17190 17192 16971 17337 17338
refl 17186
law 17340
subst 17189 17185 16971 17339 17341
+ 15766 15846
+ 15788 17251
= 17343 17344
spec 17258 15683 17259
spec 17345 17168 17346
subst 17184 17186 16972 17342 17347
+ 15707 15758
+ 15698 17349
+ 15773 15804
+ 15766 17351
= 17352 17251
= 17351 1
+ 15696 15706
+ 15695 17355
+ 15693 17356
+ 15692 17357
+ 15692 17358
+ 15689 17359
+ 6539 17360
+ 6539 17361
+ 15687 17362
+ 15684 17363
+ 15684 17364
+ 15683 17365
+ 15699 17366
+ 15793 15772
+ 628 17368
+ 15792 17369
+ 15791 17370
+ 15791 17371
+ 625 17372
+ 15790 17373
+ 15790 17374
+ 15789 17375
+ 611 17376
+ 611 17377
+ 15788 17378
+ 636 17379
= 17380 1
+ 15699 17365
+ 15683 17382
+ 636 17378
+ 15788 17384
= 17385 15846
= 17384 1
+ 15699 17364
+ 15684 17388
+ 636 17377
+ 611 17390
= 17391 15853
= 17390 1
+ 15699 17363
+ 15684 17394
+ 636 17376
+ 611 17396
= 17397 15853
= 17396 1
+ 15699 17362
+ 15687 17400
+ 636 17375
+ 15789 17402
= 17403 16006
= 17402 1
+ 15699 17361
+ 6539 17406
+ 636 17374
+ 15790 17408
= 17409 16091
= 17408 1
+ 15699 17360
+ 6539 17412
+ 636 17373
+ 15790 17414
= 17415 16091
= 17414 1
+ 15699 17359
+ 15689 17418
+ 636 17372
+ 625 17420
= 17421 16201
= 17420 1
+ 15699 17358
+ 15692 17424
+ 636 17371
+ 15791 17426
= 17427 16542
= 17426 1
+ 15699 17357
+ 15692 17430
+ 636 17370
+ 15791 17432
= 17433 16542
= 17432 1
+ 15699 17356
+ 15693 17436
+ 636 17369
+ 15792 17438
= 17439 16550
= 17438 1
+ 15699 17355
+ 15695 17442
+ 636 17368
+ 628 17444
= 17445 16723
+ 636 16012
+ 636 1
+ 15793 17448
= 17447 17449
+ 594 8
+ 5 1832
= 17451 17452
all 17453
spec 34 15699 218
spec 17454 15696 17455
spec 17450 15706 17456
refl 17443
law 17458
subst 17446 17442 17158 17457 17459
+ 636 16723
+ 628 17448
= 17461 17462
spec 17454 15695 17455
spec 17463 17355 17464
subst 17441 17443 17159 17460 17465
refl 17437
law 17467
subst 17440 17436 17159 17466 17468
+ 636 16550
+ 15792 17448
= 17470 17471
spec 17454 15693 17455
spec 17472 17356 17473
subst 17435 17437 17160 17469 17474
refl 17431
law 17476
subst 17434 17430 17160 17475 17477
+ 636 16542
+ 15791 17448
= 17479 17480
spec 17454 15692 17455
spec 17481 17357 17482
subst 17429 17431 17161 17478 17483
refl 17425
law 17485
subst 17428 17424 17161 17484 17486
spec 17481 17358 17482
subst 17423 17425 17162 17487 17488
refl 17419
law 17490
subst 17422 17418 17162 17489 17491
+ 636 16201
+ 625 17448
= 17493 17494
spec 17454 15689 17455
spec 17495 17359 17496
subst 17417 17419 17163 17492 17497
refl 17413
law 17499
subst 17416 17412 17163 17498 17500
+ 636 16091
+ 15790 17448
= 17502 17503
spec 17454 6539 17455
spec 17504 17360 17505
subst 17411 17413 17164 17501 17506
refl 17407
law 17508
subst 17410 17406 17164 17507 17509
spec 17504 17361 17505
subst 17405 17407 17165 17510 17511
refl 17401
law 17513
subst 17404 17400 17165 17512 17514
+ 636 16006
+ 15789 17448
= 17516 17517
spec 17454 15687 17455
spec 17518 17362 17519
subst 17399 17401 17166 17515 17520
refl 17395
law 17522
subst 17398 17394 17166 17521 17523
+ 636 15853
+ 611 17448
= 17525 17526
spec 17454 15684 17455
spec 17527 17363 17528
subst 17393 17395 17167 17524 17529
refl 17389
law 17531
subst 17392 17388 17167 17530 17532
spec 17527 17364 17528
subst 17387 17389 17168 17533 17534
refl 17383
law 17536
subst 17386 17382 17168 17535 17537
+ 636 15846
+ 15788 17448
= 17539 17540
spec 17454 15683 17455
spec 17541 17365 17542
subst 17381 17383 17169 17538 17543
+ 15706 15758
+ 15699 17545
+ 15772 15804
+ 636 17547
= 17548 17448
= 17547 1
+ 15696 15705
+ 15695 17551
+ 15693 17552
+ 15692 17553
+ 15692 17554
+ 15689 17555
+ 6539 17556
+ 6539 17557
+ 15687 17558
+ 15684 17559
+ 15684 17560
+ 15683 17561
+ 7506 17562
+ 15793 15771
+ 628 17564
+ 15792 17565
+ 15791 17566
+ 15791 17567
+ 625 17568
+ 15790 17569
+ 15790 17570
+ 15789 17571
+ 611 17572
+ 611 17573
+ 15788 17574
+ 15767 17575
= 17576 1
+ 7506 17561
+ 15683 17578
+ 15767 17574
+ 15788 17580
= 17581 15846
= 17580 1
+ 7506 17560
+ 15684 17584
+ 15767 17573
+ 611 17586
= 17587 15853
= 17586 1
+ 7506 17559
+ 15684 17590
+ 15767 17572
+ 611 17592
= 17593 15853
= 17592 1
+ 7506 17558
+ 15687 17596
+ 15767 17571
+ 15789 17598
= 17599 16006
= 17598 1
+ 7506 17557
+ 6539 17602
+ 15767 17570
+ 15790 17604
= 17605 16091
= 17604 1
+ 7506 17556
+ 6539 17608
+ 15767 17569
+ 15790 17610
= 17611 16091
= 17610 1
+ 7506 17555
+ 15689 17614
+ 15767 17568
+ 625 17616
= 17617 16201
= 17616 1
+ 7506 17554
+ 15692 17620
+ 15767 17567
+ 15791 17622
= 17623 16542
= 17622 1
+ 7506 17553
+ 15692 17626
+ 15767 17566
+ 15791 17628
= 17629 16542
= 17628 1
+ 7506 17552
+ 15693 17632
+ 15767 17565
+ 15792 17634
= 17635 16550
= 17634 1
+ 7506 17551
+ 15695 17638
+ 15767 17564
+ 628 17640
= 17641 16723
+ 15767 16012
+ 15767 1
+ 15793 17644
= 17643 17645
+ 596 8
+ 596 1
+ 5 17648
= 17647 17649
all 17650
spec 34 7506 218
spec 17651 15696 17652
spec 17646 15705 17653
refl 17639
law 17655
subst 17642 17638 17355 17654 17656
+ 15767 16723
+ 628 17644
= 17658 17659
spec 17651 15695 17652
spec 17660 17551 17661
subst 17637 17639 17356 17657 17662
refl 17633
law 17664
subst 17636 17632 17356 17663 17665
+ 15767 16550
+ 15792 17644
= 17667 17668
spec 17651 15693 17652
spec 17669 17552 17670
subst 17631 17633 17357 17666 17671
refl 17627
law 17673
subst 17630 17626 17357 17672 17674
+ 15767 16542
+ 15791 17644
= 17676 17677
spec 17651 15692 17652
spec 17678 17553 17679
subst 17625 17627 17358 17675 17680
refl 17621
law 17682
subst 17624 17620 17358 17681 17683
spec 17678 17554 17679
subst 17619 17621 17359 17684 17685
refl 17615
law 17687
subst 17618 17614 17359 17686 17688
+ 15767 16201
+ 625 17644
= 17690 17691
spec 17651 15689 17652
spec 17692 17555 17693
subst 17613 17615 17360 17689 17694
refl 17609
law 17696
subst 17612 17608 17360 17695 17697
+ 15767 16091
+ 15790 17644
= 17699 17700
spec 17651 6539 17652
spec 17701 17556 17702
subst 17607 17609 17361 17698 17703
refl 17603
law 17705
subst 17606 17602 17361 17704 17706
spec 17701 17557 17702
subst 17601 17603 17362 17707 17708
refl 17597
law 17710
subst 17600 17596 17362 17709 17711
+ 15767 16006
+ 15789 17644
= 17713 17714
spec 17651 15687 17652
spec 17715 17558 17716
subst 17595 17597 17363 17712 17717
refl 17591
law 17719
subst 17594 17590 17363 17718 17720
+ 15767 15853
+ 611 17644
= 17722 17723
spec 17651 15684 17652
spec 17724 17559 17725
subst 17589 17591 17364 17721 17726
refl 17585
law 17728
subst 17588 17584 17364 17727 17729
spec 17724 17560 17725
subst 17583 17585 17365 17730 17731
refl 17579
law 17733
subst 17582 17578 17365 17732 17734
+ 15767 15846
+ 15788 17644
= 17736 17737
spec 17651 15683 17652
spec 17738 17561 17739
subst 17577 17579 17366 17735 17740
+ 15705 15758
+ 7506 17742
+ 15771 15804
+ 15767 17744
= 17745 17644
= 17744 1
+ 15696 15704
+ 15695 17748
+ 15693 17749
+ 15692 17750
+ 15692 17751
+ 15689 17752
+ 6539 17753
+ 6539 17754
+ 15687 17755
+ 15684 17756
+ 15684 17757
+ 15683 17758
+ 15700 17759
+ 15793 15770
+ 628 17761
+ 15792 17762
+ 15791 17763
+ 15791 17764
+ 625 17765
+ 15790 17766
+ 15790 17767
+ 15789 17768
+ 611 17769
+ 611 17770
+ 15788 17771
+ 15768 17772
= 17773 1
+ 15700 17758
+ 15683 17775
+ 15768 17771
+ 15788 17777
= 17778 15846
= 17777 1
+ 15700 17757
+ 15684 17781
+ 15768 17770
+ 611 17783
= 17784 15853
= 17783 1
+ 15700 17756
+ 15684 17787
+ 15768 17769
+ 611 17789
= 17790 15853
= 17789 1
+ 15700 17755
+ 15687 17793
+ 15768 17768
+ 15789 17795
= 17796 16006
= 17795 1
+ 15700 17754
+ 6539 17799
+ 15768 17767
+ 15790 17801
= 17802 16091
= 17801 1
+ 15700 17753
+ 6539 17805
+ 15768 17766
+ 15790 17807
= 17808 16091
= 17807 1
+ 15700 17752
+ 15689 17811
+ 15768 17765
+ 625 17813
= 17814 16201
= 17813 1
+ 15700 17751
+ 15692 17817
+ 15768 17764
+ 15791 17819
= 17820 16542
= 17819 1
+ 15700 17750
+ 15692 17823
+ 15768 17763
+ 15791 17825
= 17826 16542
= 17825 1
+ 15700 17749
+ 15693 17829
+ 15768 17762
+ 15792 17831
= 17832 16550
= 17831 1
+ 15700 17748
+ 15695 17835
+ 15768 17761
+ 628 17837
= 17838 16723
+ 15768 16012
+ 15768 1
+ 15793 17841
= 17840 17842
+ 598 8
+ 598 1
+ 5 17845
= 17844 17846
all 17847
spec 34 15700 218
spec 17848 15696 17849
spec 17843 15704 17850
refl 17836
law 17852
subst 17839 17835 17551 17851 17853
+ 15768 16723
+ 628 17841
= 17855 17856
spec 17848 15695 17849
spec 17857 17748 17858
subst 17834 17836 17552 17854 17859
refl 17830
law 17861
subst 17833 17829 17552 17860 17862
+ 15768 16550
+ 15792 17841
= 17864 17865
spec 17848 15693 17849
spec 17866 17749 17867
subst 17828 17830 17553 17863 17868
refl 17824
law 17870
subst 17827 17823 17553 17869 17871
+ 15768 16542
+ 15791 17841
= 17873 17874
spec 17848 15692 17849
spec 17875 17750 17876
subst 17822 17824 17554 17872 17877
refl 17818
law 17879
subst 17821 17817 17554 17878 17880
spec 17875 17751 17876
subst 17816 17818 17555 17881 17882
refl 17812
law 17884
subst 17815 17811 17555 17883 17885
+ 15768 16201
+ 625 17841
= 17887 17888
spec 17848 15689 17849
spec 17889 17752 17890
subst 17810 17812 17556 17886 17891
refl 17806
law 17893
subst 17809 17805 17556 17892 17894
+ 15768 16091
+ 15790 17841
= 17896 17897
spec 17848 6539 17849
spec 17898 17753 17899
subst 17804 17806 17557 17895 17900
refl 17800
law 17902
subst 17803 17799 17557 17901 17903
spec 17898 17754 17899
subst 17798 17800 17558 17904 17905
refl 17794
law 17907
subst 17797 17793 17558 17906 17908
+ 15768 16006
+ 15789 17841
= 17910 17911
spec 17848 15687 17849
spec 17912 17755 17913
subst 17792 17794 17559 17909 17914
refl 17788
law 17916
subst 17791 17787 17559 17915 17917
+ 15768 15853
+ 611 17841
= 17919 17920
spec 17848 15684 17849
spec 17921 17756 17922
subst 17786 17788 17560 17918 17923
refl 17782
law 17925
subst 17785 17781 17560 17924 17926
spec 17921 17757 17922
subst 17780 17782 17561 17927 17928
refl 17776
law 17930
subst 17779 17775 17561 17929 17931
+ 15768 15846
+ 15788 17841
= 17933 17934
spec 17848 15683 17849
spec 17935 17758 17936
subst 17774 17776 17562 17932 17937
+ 15704 15758
+ 15700 17939
+ 15770 15804
+ 15768 17941
= 17942 17841
= 17941 1
+ 15696 15703
+ 15695 17945
+ 15693 17946
+ 15692 17947
+ 15692 17948
+ 15689 17949
+ 6539 17950
+ 6539 17951
+ 15687 17952
+ 15684 17953
+ 15684 17954
+ 15683 17955
+ 15701 17956
+ 15793 15769
+ 628 17958
+ 15792 17959
+ 15791 17960
+ 15791 17961
+ 625 17962
+ 15790 17963
+ 15790 17964
+ 15789 17965
+ 611 17966
+ 611 17967
+ 15788 17968
+ 618 17969
= 17970 1
+ 15701 17955
+ 15683 17972
+ 618 17968
+ 15788 17974
= 17975 15846
= 17974 1
+ 15701 17954
+ 15684 17978
+ 618 17967
+ 611 17980
= 17981 15853
= 17980 1
+ 15701 17953
+ 15684 17984
+ 618 17966
+ 611 17986
= 17987 15853
= 17986 1
+ 15701 17952
+ 15687 17990
+ 618 17965
+ 15789 17992
= 17993 16006
= 17992 1
+ 15701 17951
+ 6539 17996
+ 618 17964
+ 15790 17998
= 17999 16091
= 17998 1
+ 15701 17950
+ 6539 18002
+ 618 17963
+ 15790 18004
= 18005 16091
= 18004 1
+ 15701 17949
+ 15689 18008
+ 618 17962
+ 625 18010
= 18011 16201
= 18010 1
+ 15701 17948
+ 15692 18014
+ 618 17961
+ 15791 18016
= 18017 16542
= 18016 1
+ 15701 17947
+ 15692 18020
+ 618 17960
+ 15791 18022
= 18023 16542
= 18022 1
+ 15701 17946
+ 15693 18026
+ 618 17959
+ 15792 18028
= 18029 16550
= 18028 1
+ 15701 17945
+ 15695 18032
+ 618 17958
+ 628 18034
= 18035 16723
+ 618 16012
+ 618 1
+ 15793 18038
= 18037 18039
+ 600 8
+ 5 3159
= 18041 18042
all 18043
spec 34 15701 218
spec 18044 15696 18045
spec 18040 15703 18046
refl 18033
law 18048
subst 18036 18032 17748 18047 18049
+ 618 16723
+ 628 18038
= 18051 18052
spec 18044 15695 18045
spec 18053 17945 18054
subst 18031 18033 17749 18050 18055
refl 18027
law 18057
subst 18030 18026 17749 18056 18058
+ 618 16550
+ 15792 18038
= 18060 18061
spec 18044 15693 18045
spec 18062 17946 18063
subst 18025 18027 17750 18059 18064
refl 18021
law 18066
subst 18024 18020 17750 18065 18067
+ 618 16542
+ 15791 18038
= 18069 18070
spec 18044 15692 18045
spec 18071 17947 18072
subst 18019 18021 17751 18068 18073
refl 18015
law 18075
subst 18018 18014 17751 18074 18076
spec 18071 17948 18072
subst 18013 18015 17752 18077 18078
refl 18009
law 18080
subst 18012 18008 17752 18079 18081
+ 618 16201
+ 625 18038
= 18083 18084
spec 18044 15689 18045
spec 18085 17949 18086
subst 18007 18009 17753 18082 18087
refl 18003
law 18089
subst 18006 18002 17753 18088 18090
+ 618 16091
+ 15790 18038
= 18092 18093
spec 18044 6539 18045
spec 18094 17950 18095
subst 18001 18003 17754 18091 18096
refl 17997
law 18098
subst 18000 17996 17754 18097 18099
spec 18094 17951 18095
subst 17995 17997 17755 18100 18101
refl 17991
law 18103
subst 17994 17990 17755 18102 18104
+ 618 16006
+ 15789 18038
= 18106 18107
spec 18044 15687 18045
spec 18108 17952 18109
subst 17989 17991 17756 18105 18110
refl 17985
law 18112
subst 17988 17984 17756 18111 18113
+ 618 15853
+ 611 18038
= 18115 18116
spec 18044 15684 18045
spec 18117 17953 18118
subst 17983 17985 17757 18114 18119
refl 17979
law 18121
subst 17982 17978 17757 18120 18122
spec 18117 17954 18118
subst 17977 17979 17758 18123 18124
refl 17973
law 18126
subst 17976 17972 17758 18125 18127
+ 618 15846
+ 15788 18038
= 18129 18130
spec 18044 15683 18045
spec 18131 17955 18132
subst 17971 17973 17759 18128 18133
+ 15703 15758
+ 15701 18135
+ 15769 15804
+ 618 18137
= 18138 18038
= 18137 1
+ 15696 15702
+ 15695 18141
+ 15693 18142
+ 15692 18143
+ 15692 18144
+ 15689 18145
+ 6539 18146
+ 6539 18147
+ 15687 18148
+ 15684 18149
+ 15684 18150
+ 15683 18151
+ 6261 18152
+ 15793 590
+ 628 18154
+ 15792 18155
+ 15791 18156
+ 15791 18157
+ 625 18158
+ 15790 18159
+ 15790 18160
+ 15789 18161
+ 611 18162
+ 611 18163
+ 15788 18164
+ 6848 18165
= 18166 1
+ 6261 18151
+ 15683 18168
+ 6848 18164
+ 15788 18170
= 18171 15846
= 18170 1
+ 6261 18150
+ 15684 18174
+ 6848 18163
+ 611 18176
= 18177 15853
= 18176 1
+ 6261 18149
+ 15684 18180
+ 6848 18162
+ 611 18182
= 18183 15853
= 18182 1
+ 6261 18148
+ 15687 18186
+ 6848 18161
+ 15789 18188
= 18189 16006
= 18188 1
+ 6261 18147
+ 6539 18192
+ 6848 18160
+ 15790 18194
= 18195 16091
= 18194 1
+ 6261 18146
+ 6539 18198
+ 6848 18159
+ 15790 18200
= 18201 16091
= 18200 1
+ 6261 18145
+ 15689 18204
+ 6848 18158
+ 625 18206
= 18207 16201
= 18206 1
+ 6261 18144
+ 15692 18210
+ 6848 18157
+ 15791 18212
= 18213 16542
= 18212 1
+ 6261 18143
+ 15692 18216
+ 6848 18156
+ 15791 18218
= 18219 16542
= 18218 1
+ 6261 18142
+ 15693 18222
+ 6848 18155
+ 15792 18224
= 18225 16550
= 18224 1
+ 6261 18141
+ 15695 18228
+ 6848 18154
+ 628 18230
= 18231 16723
+ 6848 16012
+ 15793 6850
= 18233 18234
+ 602 8
+ 602 1
+ 5 18237
= 18236 18238
all 18239
spec 34 6261 218
spec 18240 15696 18241
spec 18235 15702 18242
refl 18229
law 18244
subst 18232 18228 17945 18243 18245
+ 6848 16723
+ 628 6850
= 18247 18248
spec 18240 15695 18241
spec 18249 18141 18250
subst 18227 18229 17946 18246 18251
refl 18223
law 18253
subst 18226 18222 17946 18252 18254
+ 6848 16550
+ 15792 6850
= 18256 18257
spec 18240 15693 18241
spec 18258 18142 18259
subst 18221 18223 17947 18255 18260
refl 18217
law 18262
subst 18220 18216 17947 18261 18263
+ 6848 16542
+ 15791 6850
= 18265 18266
spec 18240 15692 18241
spec 18267 18143 18268
subst 18215 18217 17948 18264 18269
refl 18211
law 18271
subst 18214 18210 17948 18270 18272
spec 18267 18144 18268
subst 18209 18211 17949 18273 18274
refl 18205
law 18276
subst 18208 18204 17949 18275 18277
+ 6848 16201
+ 625 6850
= 18279 18280
spec 18240 15689 18241
spec 18281 18145 18282
subst 18203 18205 17950 18278 18283
refl 18199
law 18285
subst 18202 18198 17950 18284 18286
+ 6848 16091
+ 15790 6850
= 18288 18289
spec 18240 6539 18241
spec 18290 18146 18291
subst 18197 18199 17951 18287 18292
refl 18193
law 18294
subst 18196 18192 17951 18293 18295
spec 18290 18147 18291
subst 18191 18193 17952 18296 18297
refl 18187
law 18299
subst 18190 18186 17952 18298 18300
+ 6848 16006
+ 15789 6850
= 18302 18303
spec 18240 15687 18241
spec 18304 18148 18305
subst 18185 18187 17953 18301 18306
refl 18181
law 18308
subst 18184 18180 17953 18307 18309
+ 6848 15853
+ 611 6850
= 18311 18312
spec 18240 15684 18241
spec 18313 18149 18314
subst 18179 18181 17954 18310 18315
refl 18175
law 18317
subst 18178 18174 17954 18316 18318
spec 18313 18150 18314
subst 18173 18175 17955 18319 18320
refl 18169
law 18322
subst 18172 18168 17955 18321 18323
+ 6848 15846
+ 15788 6850
= 18325 18326
spec 18240 15683 18241
spec 18327 18151 18328
subst 18167 18169 17956 18324 18329
+ 15702 15758
+ 6261 18331
+ 590 15804
+ 6848 18333
= 18334 6850
= 18333 1
+ 15702 15757
+ 15683 18337
+ 590 15803
+ 15788 18339
= 18340 15846
= 18339 1
+ 15702 15756
+ 15684 18343
+ 590 15802
+ 611 18345
= 18346 15853
= 18345 1
+ 15702 15755
+ 15684 18349
+ 590 15801
+ 611 18351
= 18352 15853
= 18351 1
+ 15702 15754
+ 15687 18355
+ 590 15800
+ 15789 18357
= 18358 16006
= 18357 1
+ 15702 15753
+ 6539 18361
+ 590 15799
+ 15790 18363
= 18364 16091
= 18363 1
+ 15702 15752
+ 6539 18367
+ 590 15798
+ 15790 18369
= 18370 16091
= 18369 1
+ 15702 15751
+ 15689 18373
+ 590 15797
+ 625 18375
= 18376 16201
= 18375 1
+ 15702 15750
+ 15692 18379
+ 590 15796
+ 15791 18381
= 18382 16542
= 18381 1
+ 15702 15749
+ 15692 18385
+ 590 15795
+ 15791 18387
= 18388 16542
= 18387 1
+ 15702 15748
+ 15693 18391
+ 590 15794
+ 15792 18393
= 18394 16550
= 18393 1
+ 15702 15696
+ 15695 18397
+ 590 15793
+ 628 18399
= 18400 16723
+ 1 590
= 17058 18402
spec 15 15702 218
spec 18403 15696 18404
refl 18398
law 18406
subst 18401 18397 18141 18405 18407
+ 590 16723
+ 628 17058
= 18409 18410
+ 604 8
+ 604 1
+ 5 18413
= 18412 18414
all 18415
spec 34 15702 218
spec 18416 15695 18417
spec 18411 15696 18418
subst 18396 18398 18142 18408 18419
refl 18392
law 18421
subst 18395 18391 18142 18420 18422
+ 590 16550
+ 15792 17058
= 18424 18425
spec 18416 15693 18417
spec 18426 15748 18427
subst 18390 18392 18143 18423 18428
refl 18386
law 18430
subst 18389 18385 18143 18429 18431
+ 590 16542
+ 15791 17058
= 18433 18434
spec 18416 15692 18417
spec 18435 15749 18436
subst 18384 18386 18144 18432 18437
refl 18380
law 18439
subst 18383 18379 18144 18438 18440
spec 18435 15750 18436
subst 18378 18380 18145 18441 18442
refl 18374
law 18444
subst 18377 18373 18145 18443 18445
+ 590 16201
+ 625 17058
= 18447 18448
spec 18416 15689 18417
spec 18449 15751 18450
subst 18372 18374 18146 18446 18451
refl 18368
law 18453
subst 18371 18367 18146 18452 18454
+ 590 16091
+ 15790 17058
= 18456 18457
spec 18416 6539 18417
spec 18458 15752 18459
subst 18366 18368 18147 18455 18460
refl 18362
law 18462
subst 18365 18361 18147 18461 18463
spec 18458 15753 18459
subst 18360 18362 18148 18464 18465
refl 18356
law 18467
subst 18359 18355 18148 18466 18468
+ 590 16006
+ 15789 17058
= 18470 18471
spec 18416 15687 18417
spec 18472 15754 18473
subst 18354 18356 18149 18469 18474
refl 18350
law 18476
subst 18353 18349 18149 18475 18477
+ 590 15853
+ 611 17058
= 18479 18480
spec 18416 15684 18417
spec 18481 15755 18482
subst 18348 18350 18150 18478 18483
refl 18344
law 18485
subst 18347 18343 18150 18484 18486
spec 18481 15756 18482
subst 18342 18344 18151 18487 18488
refl 18338
law 18490
subst 18341 18337 18151 18489 18491
+ 590 15846
+ 15788 17058
= 18493 18494
spec 18416 15683 18417
spec 18495 15757 18496
subst 18336 18338 18152 18492 18497
refl 18332
law 18499
subst 18335 18331 18152 18498 18500
+ 15769 1
+ 6848 17058
= 18502 18503
+ 602 5
+ 18505 1
= 18506 18236
all 18507
spec 23 6261 218
spec 18508 15702 18509
spec 18504 15758 18510
subst 18140 18332 18153 18501 18511
subst 18140 18153 17956 18330 18512
refl 18136
law 18514
subst 18139 18135 17956 18513 18515
+ 15770 1
+ 618 18502
= 18517 18518
+ 600 5
+ 18520 1
= 18521 18041
all 18522
spec 23 15701 218
spec 18523 15703 18524
spec 18519 15758 18525
subst 17944 18136 17957 18516 18526
subst 17944 17957 17759 18134 18527
refl 17940
law 18529
subst 17943 17939 17759 18528 18530
+ 15771 1
+ 15768 18517
= 18532 18533
+ 598 5
+ 18535 1
= 18536 17844
all 18537
spec 23 15700 218
spec 18538 15704 18539
spec 18534 15758 18540
subst 17747 17940 17760 18531 18541
subst 17747 17760 17562 17938 18542
refl 17743
law 18544
subst 17746 17742 17562 18543 18545
+ 15772 1
+ 15767 18532
= 18547 18548
+ 596 5
+ 18550 1
= 18551 17647
all 18552
spec 23 7506 218
spec 18553 15705 18554
spec 18549 15758 18555
subst 17550 17743 17563 18546 18556
subst 17550 17563 17366 17741 18557
refl 17546
law 18559
subst 17549 17545 17366 18558 18560
+ 15773 1
+ 636 18547
= 18562 18563
+ 594 5
+ 18565 1
= 18566 17451
all 18567
spec 23 15699 218
spec 18568 15706 18569
spec 18564 15758 18570
subst 17354 17546 17367 18561 18571
subst 17354 17367 17169 17544 18572
refl 17350
law 18574
subst 17353 17349 17169 18573 18575
+ 15774 1
+ 15766 18562
= 18577 18578
+ 592 5
+ 18580 1
= 18581 17254
all 18582
spec 23 15698 218
spec 18583 15707 18584
spec 18579 15758 18585
subst 17157 17350 17170 18576 18586
subst 17157 17170 16972 17348 18587
refl 17153
law 18589
subst 17156 17152 16972 18588 18590
+ 15775 1
+ 15702 18577
= 18592 18593
+ 590 5
+ 18595 1
= 18596 17057
all 18597
spec 23 15697 218
spec 18598 15708 18599
spec 18594 15758 18600
subst 16960 17153 16973 18591 18601
subst 16960 16973 16830 17151 18602
refl 16956
law 18604
subst 16959 16955 16830 18603 18605
+ 15776 1
+ 7998 18592
= 18607 18608
+ 16727 5
+ 18610 1
= 18611 16728
all 18612
spec 23 7505 218
spec 18613 15709 18614
spec 18609 15758 18615
subst 16819 16956 16831 18606 18616
subst 16819 16831 16649 16954 18617
refl 16815
law 18619
subst 16818 16814 16649 18618 18620
+ 15777 1
+ 7998 18607
= 18622 18623
spec 18613 15736 18614
spec 18624 15758 18625
subst 16638 16815 16650 18621 18626
subst 16638 16650 16482 16813 18627
refl 16634
law 18629
subst 16637 16633 16482 18628 18630
+ 15778 1
+ 15765 18622
= 18632 18633
+ 16555 5
+ 18635 1
= 18636 16556
all 18637
spec 23 15694 218
spec 18638 15737 18639
spec 18634 15758 18640
subst 16472 16634 16483 18631 18641
subst 16472 16483 16390 16632 18642
refl 16468
law 18644
subst 16471 16467 16390 18643 18645
+ 15779 1
+ 15764 18632
= 18647 18648
+ 16323 5
+ 18650 1
= 18651 16324
all 18652
spec 23 15691 218
spec 18653 15738 18654
spec 18649 15758 18655
subst 16383 16468 16391 18646 18656
subst 16383 16391 16273 16466 18657
refl 16379
law 18659
subst 16382 16378 16273 18658 18660
+ 15780 1
+ 15764 18647
= 18662 18663
spec 18653 15739 18654
spec 18664 15758 18665
subst 16266 16379 16274 18661 18666
subst 16266 16274 16155 16377 18667
refl 16262
law 18669
subst 16265 16261 16155 18668 18670
+ 15781 1
+ 15763 18662
= 18672 18673
+ 16206 5
+ 18675 1
= 18676 16207
all 18677
spec 23 15690 218
spec 18678 15740 18679
spec 18674 15758 18680
subst 16148 16262 16156 18671 18681
subst 16148 16156 16053 16260 18682
refl 16144
law 18684
subst 16147 16143 16053 18683 18685
+ 15782 1
+ 15762 18672
= 18687 18688
+ 16097 5
+ 18690 1
= 18691 16098
all 18692
spec 23 15688 218
spec 18693 15741 18694
spec 18689 15758 18695
subst 16047 16144 16054 18686 18696
subst 16047 16054 15981 16142 18697
refl 16043
law 18699
subst 16046 16042 15981 18698 18700
+ 15783 1
+ 15696 18687
= 18702 18703
+ 15793 5
+ 18705 1
= 18706 16011
all 18707
spec 23 6369 218
spec 18708 15742 18709
spec 18704 15758 18710
subst 15977 16043 15982 18701 18711
subst 15977 15982 15927 16041 18712
refl 15973
law 18714
subst 15976 15972 15927 18713 18715
+ 15784 1
+ 15761 18702
= 18717 18718
+ 15949 5
+ 18720 1
= 18721 15950
all 18722
spec 23 15686 218
spec 18723 15743 18724
spec 18719 15758 18725
subst 15924 15973 15928 18716 18726
subst 15924 15928 15890 15971 18727
refl 15920
law 18729
subst 15923 15919 15890 18728 18730
+ 15785 1
+ 15760 18717
= 18732 18733
+ 15859 5
+ 18735 1
= 18736 15860
all 18737
spec 23 15685 218
spec 18738 15744 18739
spec 18734 15758 18740
subst 15887 15920 15891 18731 18741
subst 15887 15891 15816 15918 18742
refl 15883
law 18744
subst 15886 15882 15816 18743 18745
+ 15786 1
+ 15760 18732
= 18747 18748
spec 18738 15745 18739
spec 18749 15758 18750
subst 15813 15883 15817 18746 18751
subst 15813 15817 15732 15881 18752
refl 15808
law 18754
subst 15812 15807 15732 18753 18755
+ 15787 1
+ 15694 18747
= 18757 18758
+ 15765 5
+ 18760 1
+ 15765 8
= 18761 18762
all 18763
spec 23 15682 218
spec 18764 15746 18765
spec 18759 15758 18766
subst 15806 15808 15733 18756 18767
+ 15747 15531
+ 15787 15561
= 18770 18757
= 15561 1
+ 6539 6539
+ 15687 18773
+ 15684 18774
+ 15684 18775
+ 15683 18776
+ 15752 18777
+ 15790 15790
+ 15789 18779
+ 611 18780
+ 611 18781
+ 15788 18782
+ 15798 18783
= 18784 1
+ 6539 15751
+ 6539 18786
+ 15687 18787
+ 15684 18788
+ 15684 18789
+ 15683 18790
+ 15689 18791
+ 15790 15797
+ 15790 18793
+ 15789 18794
+ 611 18795
+ 611 18796
+ 15788 18797
+ 625 18798
= 18799 1
+ 15689 18790
+ 15683 18801
+ 625 18797
+ 15788 18803
= 18804 15846
= 18803 1
+ 15689 18789
+ 15684 18807
+ 625 18796
+ 611 18809
= 18810 15853
= 18809 1
+ 15689 18788
+ 15684 18813
+ 625 18795
+ 611 18815
= 18816 15853
= 18815 1
+ 15689 18787
+ 15687 18819
+ 625 18794
+ 15789 18821
= 18822 16006
= 18821 1
+ 15689 18786
+ 6539 18825
+ 625 18793
+ 15790 18827
= 18828 16091
+ 625 16091
+ 15790 16201
= 18830 18831
+ 779 8
+ 5 1111
= 18833 18834
all 18835
spec 34 15689 218
spec 18836 6539 18837
spec 18832 15751 18838
refl 18826
law 18840
subst 18829 18825 15753 18839 18841
spec 18832 18786 18838
subst 18824 18826 15754 18842 18843
refl 18820
law 18845
subst 18823 18819 15754 18844 18846
+ 625 16006
+ 15789 16201
= 18848 18849
spec 18836 15687 18837
spec 18850 18787 18851
subst 18818 18820 15755 18847 18852
refl 18814
law 18854
subst 18817 18813 15755 18853 18855
+ 625 15853
+ 611 16201
= 18857 18858
spec 18836 15684 18837
spec 18859 18788 18860
subst 18812 18814 15756 18856 18861
refl 18808
law 18863
subst 18811 18807 15756 18862 18864
spec 18859 18789 18860
subst 18806 18808 15757 18865 18866
refl 18802
law 18868
subst 18805 18801 15757 18867 18869
+ 625 15846
+ 15788 16201
= 18871 18872
spec 18836 15683 18837
spec 18873 18790 18874
subst 18800 18802 15758 18870 18875
+ 15751 18777
+ 15689 18877
+ 15797 18783
+ 625 18879
= 18880 16201
= 18879 1
+ 6539 15750
+ 6539 18883
+ 15687 18884
+ 15684 18885
+ 15684 18886
+ 15683 18887
+ 15692 18888
+ 15790 15796
+ 15790 18890
+ 15789 18891
+ 611 18892
+ 611 18893
+ 15788 18894
+ 15791 18895
= 18896 1
+ 15692 18887
+ 15683 18898
+ 15791 18894
+ 15788 18900
= 18901 15846
= 18900 1
+ 15692 18886
+ 15684 18904
+ 15791 18893
+ 611 18906
= 18907 15853
= 18906 1
+ 15692 18885
+ 15684 18910
+ 15791 18892
+ 611 18912
= 18913 15853
= 18912 1
+ 15692 18884
+ 15687 18916
+ 15791 18891
+ 15789 18918
= 18919 16006
= 18918 1
+ 15692 18883
+ 6539 18922
+ 15791 18890
+ 15790 18924
= 18925 16091
+ 15791 16091
+ 15790 16542
= 18927 18928
* 82 962
+ 18930 8
+ 18930 1
+ 5 18932
= 18931 18933
all 18934
spec 34 15692 218
spec 18935 6539 18936
spec 18929 15750 18937
refl 18923
law 18939
subst 18926 18922 18786 18938 18940
spec 18929 18883 18937
subst 18921 18923 18787 18941 18942
refl 18917
law 18944
subst 18920 18916 18787 18943 18945
+ 15791 16006
+ 15789 16542
= 18947 18948
spec 18935 15687 18936
spec 18949 18884 18950
subst 18915 18917 18788 18946 18951
refl 18911
law 18953
subst 18914 18910 18788 18952 18954
+ 15791 15853
+ 611 16542
= 18956 18957
spec 18935 15684 18936
spec 18958 18885 18959
subst 18909 18911 18789 18955 18960
refl 18905
law 18962
subst 18908 18904 18789 18961 18963
spec 18958 18886 18959
subst 18903 18905 18790 18964 18965
refl 18899
law 18967
subst 18902 18898 18790 18966 18968
+ 15791 15846
+ 15788 16542
= 18970 18971
spec 18935 15683 18936
spec 18972 18887 18973
subst 18897 18899 18791 18969 18974
+ 15750 18777
+ 15692 18976
+ 15796 18783
+ 15791 18978
= 18979 16542
= 18978 1
+ 6539 15749
+ 6539 18982
+ 15687 18983
+ 15684 18984
+ 15684 18985
+ 15683 18986
+ 15692 18987
+ 15790 15795
+ 15790 18989
+ 15789 18990
+ 611 18991
+ 611 18992
+ 15788 18993
+ 15791 18994
= 18995 1
+ 15692 18986
+ 15683 18997
+ 15791 18993
+ 15788 18999
= 19000 15846
= 18999 1
+ 15692 18985
+ 15684 19003
+ 15791 18992
+ 611 19005
= 19006 15853
= 19005 1
+ 15692 18984
+ 15684 19009
+ 15791 18991
+ 611 19011
= 19012 15853
= 19011 1
+ 15692 18983
+ 15687 19015
+ 15791 18990
+ 15789 19017
= 19018 16006
= 19017 1
+ 15692 18982
+ 6539 19021
+ 15791 18989
+ 15790 19023
= 19024 16091
spec 18929 15749 18937
refl 19022
law 19027
subst 19025 19021 18883 19026 19028
spec 18929 18982 18937
subst 19020 19022 18884 19029 19030
refl 19016
law 19032
subst 19019 19015 18884 19031 19033
spec 18949 18983 18950
subst 19014 19016 18885 19034 19035
refl 19010
law 19037
subst 19013 19009 18885 19036 19038
spec 18958 18984 18959
subst 19008 19010 18886 19039 19040
refl 19004
law 19042
subst 19007 19003 18886 19041 19043
spec 18958 18985 18959
subst 19002 19004 18887 19044 19045
refl 18998
law 19047
subst 19001 18997 18887 19046 19048
spec 18972 18986 18973
subst 18996 18998 18888 19049 19050
+ 15749 18777
+ 15692 19052
+ 15795 18783
+ 15791 19054
= 19055 16542
= 19054 1
+ 6539 15748
+ 6539 19058
+ 15687 19059
+ 15684 19060
+ 15684 19061
+ 15683 19062
+ 15693 19063
+ 15790 15794
+ 15790 19065
+ 15789 19066
+ 611 19067
+ 611 19068
+ 15788 19069
+ 15792 19070
= 19071 1
+ 15693 19062
+ 15683 19073
+ 15792 19069
+ 15788 19075
= 19076 15846
= 19075 1
+ 15693 19061
+ 15684 19079
+ 15792 19068
+ 611 19081
= 19082 15853
= 19081 1
+ 15693 19060
+ 15684 19085
+ 15792 19067
+ 611 19087
= 19088 15853
= 19087 1
+ 15693 19059
+ 15687 19091
+ 15792 19066
+ 15789 19093
= 19094 16006
= 19093 1
+ 15693 19058
+ 6539 19097
+ 15792 19065
+ 15790 19099
= 19100 16091
+ 15792 16091
+ 15790 16550
= 19102 19103
* 82 1053
+ 19105 8
+ 19105 1
+ 5 19107
= 19106 19108
all 19109
spec 34 15693 218
spec 19110 6539 19111
spec 19104 15748 19112
refl 19098
law 19114
subst 19101 19097 18982 19113 19115
spec 19104 19058 19112
subst 19096 19098 18983 19116 19117
refl 19092
law 19119
subst 19095 19091 18983 19118 19120
+ 15792 16006
+ 15789 16550
= 19122 19123
spec 19110 15687 19111
spec 19124 19059 19125
subst 19090 19092 18984 19121 19126
refl 19086
law 19128
subst 19089 19085 18984 19127 19129
+ 15792 15853
+ 611 16550
= 19131 19132
spec 19110 15684 19111
spec 19133 19060 19134
subst 19084 19086 18985 19130 19135
refl 19080
law 19137
subst 19083 19079 18985 19136 19138
spec 19133 19061 19134
subst 19078 19080 18986 19139 19140
refl 19074
law 19142
subst 19077 19073 18986 19141 19143
+ 15792 15846
+ 15788 16550
= 19145 19146
spec 19110 15683 19111
spec 19147 19062 19148
subst 19072 19074 18987 19144 19149
+ 15748 18777
+ 15693 19151
+ 15794 18783
+ 15792 19153
= 19154 16550
= 19153 1
+ 6539 15696
+ 6539 19157
+ 15687 19158
+ 15684 19159
+ 15684 19160
+ 15683 19161
+ 15695 19162
+ 15790 15793
+ 15790 19164
+ 15789 19165
+ 611 19166
+ 611 19167
+ 15788 19168
+ 628 19169
= 19170 1
+ 15695 19161
+ 15683 19172
+ 628 19168
+ 15788 19174
= 19175 15846
= 19174 1
+ 15695 19160
+ 15684 19178
+ 628 19167
+ 611 19180
= 19181 15853
= 19180 1
+ 15695 19159
+ 15684 19184
+ 628 19166
+ 611 19186
= 19187 15853
= 19186 1
+ 15695 19158
+ 15687 19190
+ 628 19165
+ 15789 19192
= 19193 16006
= 19192 1
+ 15695 19157
+ 6539 19196
+ 628 19164
+ 15790 19198
= 19199 16091
+ 628 16091
+ 15790 16723
= 19201 19202
+ 744 8
+ 5 1199
= 19204 19205
all 19206
spec 34 15695 218
spec 19207 6539 19208
spec 19203 15696 19209
refl 19197
law 19211
subst 19200 19196 19058 19210 19212
spec 19203 19157 19209
subst 19195 19197 19059 19213 19214
refl 19191
law 19216
subst 19194 19190 19059 19215 19217
+ 628 16006
+ 15789 16723
= 19219 19220
spec 19207 15687 19208
spec 19221 19158 19222
subst 19189 19191 19060 19218 19223
refl 19185
law 19225
subst 19188 19184 19060 19224 19226
+ 628 15853
+ 611 16723
= 19228 19229
spec 19207 15684 19208
spec 19230 19159 19231
subst 19183 19185 19061 19227 19232
refl 19179
law 19234
subst 19182 19178 19061 19233 19235
spec 19230 19160 19231
subst 19177 19179 19062 19236 19237
refl 19173
law 19239
subst 19176 19172 19062 19238 19240
+ 628 15846
+ 15788 16723
= 19242 19243
spec 19207 15683 19208
spec 19244 19161 19245
subst 19171 19173 19063 19241 19246
+ 15696 18777
+ 15695 19248
+ 15793 18783
+ 628 19250
= 19251 16723
= 19250 1
+ 15696 18776
+ 15683 19254
+ 15793 18782
+ 15788 19256
= 19257 15846
= 19256 1
+ 15696 18775
+ 15684 19260
+ 15793 18781
+ 611 19262
= 19263 15853
= 19262 1
+ 15696 18774
+ 15684 19266
+ 15793 18780
+ 611 19268
= 19269 15853
= 19268 1
+ 15696 18773
+ 15687 19272
+ 15793 18779
+ 15789 19274
= 19275 16006
= 19274 1
+ 15696 6539
+ 6539 19278
+ 15793 15790
+ 15790 19280
= 19281 16091
+ 1 15793
= 16012 19283
spec 15 15696 218
spec 19284 6539 19285
refl 19279
law 19287
subst 19282 19278 19157 19286 19288
+ 15793 16091
+ 15790 16012
= 19290 19291
* 82 368
+ 19293 8
+ 19293 1
+ 5 19295
= 19294 19296
all 19297
spec 34 15696 218
spec 19298 6539 19299
spec 19292 6539 19300
subst 19277 19279 19158 19289 19301
refl 19273
law 19303
subst 19276 19272 19158 19302 19304
+ 15793 16006
+ 15789 16012
= 19306 19307
spec 19298 15687 19299
spec 19308 18773 19309
subst 19271 19273 19159 19305 19310
refl 19267
law 19312
subst 19270 19266 19159 19311 19313
+ 15793 15853
+ 611 16012
= 19315 19316
spec 19298 15684 19299
spec 19317 18774 19318
subst 19265 19267 19160 19314 19319
refl 19261
law 19321
subst 19264 19260 19160 19320 19322
spec 19317 18775 19318
subst 19259 19261 19161 19323 19324
refl 19255
law 19326
subst 19258 19254 19161 19325 19327
+ 15793 15846
+ 15788 16012
= 19329 19330
spec 19298 15683 19299
spec 19331 18776 19332
subst 19253 19255 19162 19328 19333
refl 19249
law 19335
subst 19252 19248 19162 19334 19336
+ 15794 1
+ 628 16012
= 19338 19339
+ 744 5
+ 19341 1
= 19342 19204
all 19343
spec 23 15695 218
spec 19344 15696 19345
spec 19340 18777 19346
subst 19156 19249 19163 19337 19347
subst 19156 19163 19063 19247 19348
refl 19152
law 19350
subst 19155 19151 19063 19349 19351
+ 15795 1
+ 15792 19338
= 19353 19354
+ 19105 5
+ 19356 1
= 19357 19106
all 19358
spec 23 15693 218
spec 19359 15748 19360
spec 19355 18777 19361
subst 19057 19152 19064 19352 19362
subst 19057 19064 18987 19150 19363
refl 19053
law 19365
subst 19056 19052 18987 19364 19366
+ 15796 1
+ 15791 19353
= 19368 19369
+ 18930 5
+ 19371 1
= 19372 18931
all 19373
spec 23 15692 218
spec 19374 15749 19375
spec 19370 18777 19376
subst 18981 19053 18988 19367 19377
subst 18981 18988 18888 19051 19378
refl 18977
law 19380
subst 18980 18976 18888 19379 19381
+ 15797 1
+ 15791 19368
= 19383 19384
spec 19374 15750 19375
spec 19385 18777 19386
subst 18882 18977 18889 19382 19387
subst 18882 18889 18791 18975 19388
refl 18878
law 19390
subst 18881 18877 18791 19389 19391
+ 15798 1
+ 625 19383
= 19393 19394
+ 779 5
+ 19396 1
= 19397 18833
all 19398
spec 23 15689 218
spec 19399 15751 19400
spec 19395 18777 19401
subst 18785 18878 18792 19392 19402
subst 18785 18792 15758 18876 19403
+ 15752 15530
+ 15798 15560
= 19406 19393
= 15560 1
* 1 3103
* 5 3109
= 19410 1
* 1 3102
+ 15683 19412
* 5 3108
+ 15788 19414
= 19415 15846
= 19414 1
* 1 3101
+ 15684 19418
* 5 3107
+ 611 19420
= 19421 15853
= 19420 1
* 1 3100
+ 15684 19424
* 5 3106
+ 611 19426
= 19427 15853
= 19426 1
* 1 3099
+ 15687 19430
* 5 3105
+ 15789 19432
= 19433 16006
* 5 3135
+ 15790 50
= 19435 19436
spec 65 1 218
spec 64 233 19438
spec 19437 233 19439
refl 19431
law 19441
subst 19434 19430 18773 19440 19442
* 5 3149
+ 15789 50
= 19444 19445
spec 64 624 19438
spec 19446 3099 19447
subst 19429 19431 18774 19443 19448
refl 19425
law 19450
subst 19428 19424 18774 19449 19451
* 5 3159
+ 611 50
= 19453 19454
spec 64 618 19438
spec 19455 3100 19456
subst 19423 19425 18775 19452 19457
refl 19419
law 19459
subst 19422 19418 18775 19458 19460
spec 19455 3101 19456
subst 19417 19419 18776 19461 19462
refl 19413
law 19464
subst 19416 19412 18776 19463 19465
* 5 3174
+ 15788 50
= 19467 19468
spec 64 616 19438
spec 19469 3102 19470
subst 19411 19413 18777 19466 19471
= 15560 50
refl 15530
law 19474
subst 19473 239 3103 3624 19475
subst 19408 19409 18777 19472 19476
refl 19405
law 19478
subst 19407 15530 18777 19477 19479
+ 1 15560
= 15561 19481
= 15559 1
* 5 3639
* 17 3645
= 19485 1
* 5 3638
+ 15689 19487
* 17 3644
+ 625 19489
= 19490 16201
= 19489 1
* 5 3637
+ 15692 19493
* 17 3643
+ 15791 19495
= 19496 16542
= 19495 1
* 5 3636
+ 15692 19499
* 17 3642
+ 15791 19501
= 19502 16542
= 19501 1
* 5 3635
+ 15693 19505
* 17 3641
+ 15792 19507
= 19508 16550
* 17 3671
+ 628 61
= 19510 19511
* 82 8
+ 107 101
= 19513 19514
all 19515
spec 65 5 218
spec 19516 220 19517
spec 19512 219 19518
refl 19506
law 19520
subst 19509 19505 15748 19519 19521
* 17 3685
+ 15792 61
= 19523 19524
spec 19516 622 19517
spec 19525 3635 19526
subst 19504 19506 15749 19522 19527
refl 19500
law 19529
subst 19503 19499 15749 19528 19530
* 17 3695
+ 15791 61
= 19532 19533
spec 19516 620 19517
spec 19534 3636 19535
subst 19498 19500 15750 19531 19536
refl 19494
law 19538
subst 19497 19493 15750 19537 19539
spec 19534 3637 19535
subst 19492 19494 15751 19540 19541
refl 19488
law 19543
subst 19491 19487 15751 19542 19544
* 17 3710
+ 625 61
= 19546 19547
spec 19516 614 19517
spec 19548 3638 19549
subst 19486 19488 15752 19545 19550
= 15559 61
refl 15529
law 19553
subst 19552 231 3639 4074 19554
subst 19483 19484 15752 19551 19555
refl 15531
law 19557
subst 19482 15529 15752 19556 19558
subst 18772 19405 18778 19480 19559
subst 18772 18778 15758 19404 19560
refl 18769
law 19562
subst 18771 15531 15758 19561 19563
+ 1 15561
= 15562 19565
= 15558 1
+ 15701 6261
+ 7506 19568
+ 15697 19569
+ 15694 19570
+ 15691 19571
+ 15691 19572
+ 15690 19573
+ 15686 19574
+ 15685 19575
+ 15685 19576
+ 15682 19577
+ 15700 15702
+ 15699 19579
+ 15698 19580
+ 7505 19581
+ 7505 19582
+ 15688 19583
+ 6369 19584
+ 19578 19585
+ 618 6848
+ 15767 19587
+ 15702 19588
+ 15765 19589
+ 15764 19590
+ 15764 19591
+ 15763 19592
+ 15761 19593
+ 15760 19594
+ 15760 19595
+ 15694 19596
+ 15768 590
+ 636 19598
+ 15766 19599
+ 7998 19600
+ 7998 19601
+ 15762 19602
+ 15696 19603
+ 19597 19604
= 19605 1
+ 19577 19585
+ 15682 19607
+ 19596 19604
+ 15694 19609
= 19610 15811
= 19609 1
+ 19576 19585
+ 15685 19613
+ 19595 19604
+ 15760 19615
= 19616 15856
= 19615 1
+ 19575 19585
+ 15685 19619
+ 19594 19604
+ 15760 19621
= 19622 15856
= 19621 1
+ 19574 19585
+ 15686 19625
+ 19593 19604
+ 15761 19627
= 19628 15946
= 19627 1
+ 15688 15740
+ 6369 19631
+ 15690 19632
+ 15762 15780
+ 15696 19634
+ 15763 19635
= 19636 1
+ 15690 19631
+ 6369 19638
+ 15763 19634
+ 15696 19640
= 19641 16008
+ 15763 16094
+ 15762 16203
= 19643 19644
spec 16211 15688 16212
spec 19645 15740 19646
refl 19639
law 19648
subst 19642 19638 15742 19647 19649
+ 15763 16008
+ 15696 16203
= 19651 19652
spec 16211 6369 16212
spec 19653 19631 19654
subst 19637 19639 15743 19650 19655
+ 19573 19585
+ 15690 19657
+ 19592 19604
+ 15763 19659
= 19660 16203
= 19659 1
+ 15688 15739
+ 6369 19663
+ 15691 19664
+ 15762 15779
+ 15696 19666
+ 15764 19667
= 19668 1
+ 15691 19663
+ 6369 19670
+ 15764 19666
+ 15696 19672
= 19673 16008
+ 15764 16094
+ 15762 16320
= 19675 19676
spec 16328 15688 16329
spec 19677 15739 19678
refl 19671
law 19680
subst 19674 19670 19631 19679 19681
+ 15764 16008
+ 15696 16320
= 19683 19684
spec 16328 6369 16329
spec 19685 19663 19686
subst 19669 19671 19632 19682 19687
+ 19572 19585
+ 15691 19689
+ 19591 19604
+ 15764 19691
= 19692 16320
= 19691 1
+ 15688 15738
+ 6369 19695
+ 15691 19696
+ 15762 15778
+ 15696 19698
+ 15764 19699
= 19700 1
+ 15691 19695
+ 6369 19702
+ 15764 19698
+ 15696 19704
= 19705 16008
spec 19677 15738 19678
refl 19703
law 19708
subst 19706 19702 19663 19707 19709
spec 19685 19695 19686
subst 19701 19703 19664 19710 19711
+ 19571 19585
+ 15691 19713
+ 19590 19604
+ 15764 19715
= 19716 16320
= 19715 1
+ 15688 15737
+ 6369 19719
+ 15694 19720
+ 15762 15777
+ 15696 19722
+ 15765 19723
= 19724 1
+ 15694 19719
+ 6369 19726
+ 15765 19722
+ 15696 19728
= 19729 16008
+ 15765 16094
+ 15762 16552
= 19731 19732
spec 16560 15688 16561
spec 19733 15737 19734
refl 19727
law 19736
subst 19730 19726 19695 19735 19737
+ 15765 16008
+ 15696 16552
= 19739 19740
spec 16560 6369 16561
spec 19741 19719 19742
subst 19725 19727 19696 19738 19743
+ 19570 19585
+ 15694 19745
+ 19589 19604
+ 15765 19747
= 19748 16552
= 19747 1
+ 7505 15708
+ 7505 19751
+ 15688 19752
+ 6369 19753
+ 15697 19754
+ 7998 15774
+ 7998 19756
+ 15762 19757
+ 15696 19758
+ 15702 19759
= 19760 1
+ 15697 19753
+ 6369 19762
+ 15702 19758
+ 15696 19764
= 19765 16008
= 19764 1
+ 15697 19752
+ 15688 19768
+ 15702 19757
+ 15762 19770
= 19771 16094
= 19770 1
+ 15697 19751
+ 7505 19774
+ 15702 19756
+ 7998 19776
= 19777 8000
+ 15702 8000
+ 7998 17054
= 19779 19780
spec 17061 7505 17062
spec 19781 15708 19782
refl 19775
law 19784
subst 19778 19774 15736 19783 19785
spec 19781 19751 19782
subst 19773 19775 15737 19786 19787
refl 19769
law 19789
subst 19772 19768 15737 19788 19790
+ 15702 16094
+ 15762 17054
= 19792 19793
spec 17061 15688 17062
spec 19794 19752 19795
subst 19767 19769 19719 19791 19796
refl 19763
law 19798
subst 19766 19762 19719 19797 19799
+ 15702 16008
+ 15696 17054
= 19801 19802
spec 17061 6369 17062
spec 19803 19753 19804
subst 19761 19763 19720 19800 19805
+ 19569 19585
+ 15697 19807
+ 19588 19604
+ 15702 19809
= 19810 17054
= 19809 1
+ 15699 15705
+ 15698 19813
+ 7505 19814
+ 7505 19815
+ 15688 19816
+ 6369 19817
+ 7506 19818
+ 636 15771
+ 15766 19820
+ 7998 19821
+ 7998 19822
+ 15762 19823
+ 15696 19824
+ 15767 19825
= 19826 1
+ 7506 19817
+ 6369 19828
+ 15767 19824
+ 15696 19830
= 19831 16008
= 19830 1
+ 7506 19816
+ 15688 19834
+ 15767 19823
+ 15762 19836
= 19837 16094
= 19836 1
+ 7506 19815
+ 7505 19840
+ 15767 19822
+ 7998 19842
= 19843 8000
= 19842 1
+ 7506 19814
+ 7505 19846
+ 15767 19821
+ 7998 19848
= 19849 8000
= 19848 1
+ 7506 19813
+ 15698 19852
+ 15767 19820
+ 15766 19854
= 19855 17251
+ 15767 17448
+ 636 17644
= 19857 19858
spec 17651 15699 17652
spec 19859 15705 19860
refl 19853
law 19862
subst 19856 19852 15707 19861 19863
+ 15767 17251
+ 15766 17644
= 19865 19866
spec 17651 15698 17652
spec 19867 19813 19868
subst 19851 19853 15708 19864 19869
refl 19847
law 19871
subst 19850 19846 15708 19870 19872
+ 15767 8000
+ 7998 17644
= 19874 19875
spec 17651 7505 17652
spec 19876 19814 19877
subst 19845 19847 19751 19873 19878
refl 19841
law 19880
subst 19844 19840 19751 19879 19881
spec 19876 19815 19877
subst 19839 19841 19752 19882 19883
refl 19835
law 19885
subst 19838 19834 19752 19884 19886
+ 15767 16094
+ 15762 17644
= 19888 19889
spec 17651 15688 17652
spec 19890 19816 19891
subst 19833 19835 19753 19887 19892
refl 19829
law 19894
subst 19832 19828 19753 19893 19895
+ 15767 16008
+ 15696 17644
= 19897 19898
spec 17651 6369 17652
spec 19899 19817 19900
subst 19827 19829 19754 19896 19901
+ 19568 19585
+ 7506 19903
+ 19587 19604
+ 15767 19905
= 19906 17644
= 19905 1
+ 15700 15703
+ 15699 19909
+ 15698 19910
+ 7505 19911
+ 7505 19912
+ 15688 19913
+ 6369 19914
+ 15701 19915
+ 15768 15769
+ 636 19917
+ 15766 19918
+ 7998 19919
+ 7998 19920
+ 15762 19921
+ 15696 19922
+ 618 19923
= 19924 1
+ 15701 19914
+ 6369 19926
+ 618 19922
+ 15696 19928
= 19929 16008
= 19928 1
+ 15701 19913
+ 15688 19932
+ 618 19921
+ 15762 19934
= 19935 16094
= 19934 1
+ 15701 19912
+ 7505 19938
+ 618 19920
+ 7998 19940
= 19941 8000
= 19940 1
+ 15701 19911
+ 7505 19944
+ 618 19919
+ 7998 19946
= 19947 8000
= 19946 1
+ 15701 19910
+ 15698 19950
+ 618 19918
+ 15766 19952
= 19953 17251
= 19952 1
+ 15701 19909
+ 15699 19956
+ 618 19917
+ 636 19958
= 19959 17448
+ 618 17841
+ 15768 18038
= 19961 19962
spec 18044 15700 18045
spec 19963 15703 19964
refl 19957
law 19966
subst 19960 19956 15705 19965 19967
+ 618 17448
+ 636 18038
= 19969 19970
spec 18044 15699 18045
spec 19971 19909 19972
subst 19955 19957 19813 19968 19973
refl 19951
law 19975
subst 19954 19950 19813 19974 19976
+ 618 17251
+ 15766 18038
= 19978 19979
spec 18044 15698 18045
spec 19980 19910 19981
subst 19949 19951 19814 19977 19982
refl 19945
law 19984
subst 19948 19944 19814 19983 19985
+ 618 8000
+ 7998 18038
= 19987 19988
spec 18044 7505 18045
spec 19989 19911 19990
subst 19943 19945 19815 19986 19991
refl 19939
law 19993
subst 19942 19938 19815 19992 19994
spec 19989 19912 19990
subst 19937 19939 19816 19995 19996
refl 19933
law 19998
subst 19936 19932 19816 19997 19999
+ 618 16094
+ 15762 18038
= 20001 20002
spec 18044 15688 18045
spec 20003 19913 20004
subst 19931 19933 19817 20000 20005
refl 19927
law 20007
subst 19930 19926 19817 20006 20008
+ 618 16008
+ 15696 18038
= 20010 20011
spec 18044 6369 18045
spec 20012 19914 20013
subst 19925 19927 19818 20009 20014
+ 6261 19585
+ 15701 20016
+ 6848 19604
+ 618 20018
= 20019 18038
= 20018 1
+ 6261 19584
+ 6369 20022
+ 6848 19603
+ 15696 20024
= 20025 16008
= 20024 1
+ 6261 19583
+ 15688 20028
+ 6848 19602
+ 15762 20030
= 20031 16094
= 20030 1
+ 6261 19582
+ 7505 20034
+ 6848 19601
+ 7998 20036
= 20037 8000
= 20036 1
+ 6261 19581
+ 7505 20040
+ 6848 19600
+ 7998 20042
= 20043 8000
= 20042 1
+ 6261 19580
+ 15698 20046
+ 6848 19599
+ 15766 20048
= 20049 17251
= 20048 1
+ 6261 19579
+ 15699 20052
+ 6848 19598
+ 636 20054
= 20055 17448
+ 6848 17841
+ 15768 6850
= 20057 20058
spec 18240 15700 18241
spec 20059 15702 20060
refl 20053
law 20062
subst 20056 20052 19909 20061 20063
+ 6848 17448
+ 636 6850
= 20065 20066
spec 18240 15699 18241
spec 20067 19579 20068
subst 20051 20053 19910 20064 20069
refl 20047
law 20071
subst 20050 20046 19910 20070 20072
+ 6848 17251
+ 15766 6850
= 20074 20075
spec 18240 15698 18241
spec 20076 19580 20077
subst 20045 20047 19911 20073 20078
refl 20041
law 20080
subst 20044 20040 19911 20079 20081
+ 6848 8000
+ 7998 6850
= 20083 20084
spec 18240 7505 18241
spec 20085 19581 20086
subst 20039 20041 19912 20082 20087
refl 20035
law 20089
subst 20038 20034 19912 20088 20090
spec 20085 19582 20086
subst 20033 20035 19913 20091 20092
refl 20029
law 20094
subst 20032 20028 19913 20093 20095
+ 6848 16094
+ 15762 6850
= 20097 20098
spec 18240 15688 18241
spec 20099 19583 20100
subst 20027 20029 19914 20096 20101
refl 20023
law 20103
subst 20026 20022 19914 20102 20104
+ 6848 16008
+ 15696 6850
= 20106 20107
spec 18240 6369 18241
spec 20108 19584 20109
subst 20021 20023 19915 20105 20110
refl 20017
law 20112
subst 20020 20016 19915 20111 20113
+ 19587 1
+ 618 6850
= 20115 20116
spec 18523 6261 18524
spec 20117 19585 20118
subst 19908 20017 19916 20114 20119
subst 19908 19916 19818 20015 20120
refl 19904
law 20122
subst 19907 19903 19818 20121 20123
+ 19588 1
+ 15767 20115
= 20125 20126
spec 18553 19568 18554
spec 20127 19585 20128
subst 19812 19904 19819 20124 20129
subst 19812 19819 19754 19902 20130
refl 19808
law 20132
subst 19811 19807 19754 20131 20133
+ 19589 1
+ 15702 20125
= 20135 20136
spec 18598 19569 18599
spec 20137 19585 20138
subst 19750 19808 19755 20134 20139
subst 19750 19755 19720 19806 20140
refl 19746
law 20142
subst 19749 19745 19720 20141 20143
+ 19590 1
+ 15765 20135
= 20145 20146
spec 18638 19570 18639
spec 20147 19585 20148
subst 19718 19746 19721 20144 20149
subst 19718 19721 19696 19744 20150
refl 19714
law 20152
subst 19717 19713 19696 20151 20153
+ 19591 1
+ 15764 20145
= 20155 20156
spec 18653 19571 18654
spec 20157 19585 20158
subst 19694 19714 19697 20154 20159
subst 19694 19697 19664 19712 20160
refl 19690
law 20162
subst 19693 19689 19664 20161 20163
+ 19592 1
+ 15764 20155
= 20165 20166
spec 18653 19572 18654
spec 20167 19585 20168
subst 19662 19690 19665 20164 20169
subst 19662 19665 19632 19688 20170
refl 19658
law 20172
subst 19661 19657 19632 20171 20173
+ 19593 1
+ 15763 20165
= 20175 20176
spec 18678 19573 18679
spec 20177 19585 20178
subst 19630 19658 19633 20174 20179
subst 19630 19633 15743 19656 20180
refl 19626
law 20182
subst 19629 19625 15743 20181 20183
+ 19594 1
+ 15761 20175
= 20185 20186
spec 18723 19574 18724
spec 20187 19585 20188
subst 19624 19626 15744 20184 20189
refl 19620
law 20191
subst 19623 19619 15744 20190 20192
+ 19595 1
+ 15760 20185
= 20194 20195
spec 18738 19575 18739
spec 20196 19585 20197
subst 19618 19620 15745 20193 20198
refl 19614
law 20200
subst 19617 19613 15745 20199 20201
+ 19596 1
+ 15760 20194
= 20203 20204
spec 18738 19576 18739
spec 20205 19585 20206
subst 19612 19614 15746 20202 20207
refl 19608
law 20209
subst 19611 19607 15746 20208 20210
+ 19597 1
+ 15694 20203
= 20212 20213
spec 18764 19577 18765
spec 20214 19585 20215
subst 19606 19608 15747 20211 20216
+ 19578 191
+ 19597 15557
= 20219 20212
= 15557 1
+ 15698 15702
+ 7505 20222
+ 15688 20223
+ 15699 15700
+ 7505 20225
+ 6369 20226
+ 20224 20227
+ 15766 590
+ 7998 20229
+ 15762 20230
+ 636 15768
+ 7998 20232
+ 15696 20233
+ 20231 20234
= 20235 1
+ 6369 19583
+ 15688 20237
+ 15762 16008
+ 15696 16094
= 20239 20240
spec 16102 6369 16103
spec 20241 19583 20242
+ 20223 20227
+ 15688 20244
+ 20230 20234
+ 15762 20246
= 20247 16094
= 20246 1
+ 6369 19582
+ 7505 20250
+ 7998 16008
+ 15696 8000
= 20252 20253
spec 16732 6369 16733
spec 20254 19582 20255
+ 20222 20227
+ 7505 20257
+ 20229 20234
+ 7998 20259
= 20260 8000
= 20259 1
+ 7505 19580
+ 6369 20263
+ 15698 20264
+ 7998 19599
+ 15696 20266
+ 15766 20267
= 20268 1
+ 15698 20263
+ 6369 20270
+ 15766 20266
+ 15696 20272
= 20273 16008
+ 15766 8000
+ 7998 17251
= 20275 20276
spec 17258 7505 17259
spec 20277 19580 20278
refl 20271
law 20280
subst 20274 20270 19582 20279 20281
+ 15766 16008
+ 15696 17251
= 20283 20284
spec 17258 6369 17259
spec 20285 20263 20286
subst 20269 20271 20250 20282 20287
+ 15702 20227
+ 15698 20289
+ 590 20234
+ 15766 20291
= 20292 17251
= 20291 1
+ 15702 20226
+ 6369 20295
+ 590 20233
+ 15696 20297
= 20298 16008
= 20297 1
+ 15702 20225
+ 7505 20301
+ 590 20232
+ 7998 20303
= 20304 8000
= 20303 1
+ 15702 15700
+ 15699 20307
+ 590 15768
+ 636 20309
= 20310 17448
spec 18403 15700 18404
refl 20308
law 20313
subst 20311 20307 19579 20312 20314
+ 590 17448
+ 636 17058
= 20316 20317
spec 18416 15699 18417
spec 20318 15700 20319
subst 20306 20308 19580 20315 20320
refl 20302
law 20322
subst 20305 20301 19580 20321 20323
+ 590 8000
+ 7998 17058
= 20325 20326
spec 18416 7505 18417
spec 20327 20225 20328
subst 20300 20302 20263 20324 20329
refl 20296
law 20331
subst 20299 20295 20263 20330 20332
+ 590 16008
+ 15696 17058
= 20334 20335
spec 18416 6369 18417
spec 20336 20226 20337
subst 20294 20296 20264 20333 20338
refl 20290
law 20340
subst 20293 20289 20264 20339 20341
+ 20229 1
+ 15766 17058
= 20343 20344
spec 18583 15702 18584
spec 20345 20227 20346
subst 20262 20290 20265 20342 20347
subst 20262 20265 20250 20288 20348
refl 20258
law 20350
subst 20261 20257 20250 20349 20351
+ 20230 1
+ 7998 20343
= 20353 20354
spec 18613 20222 18614
spec 20355 20227 20356
subst 20249 20258 20251 20352 20357
subst 20249 20251 20237 20256 20358
refl 20245
law 20360
subst 20248 20244 20237 20359 20361
+ 20231 1
+ 15762 20353
= 20363 20364
spec 18693 20223 18694
spec 20365 20227 20366
subst 20236 20245 20238 20362 20367
subst 20236 20238 19585 20243 20368
+ 20224 190
+ 20231 15556
= 20371 20363
= 15556 1
* 6978 120
* 6982 118
= 20375 1
* 171 120
* 6977 120
+ 20377 20378
* 170 118
* 6981 118
+ 20380 20381
= 20382 1
+ 6369 20378
+ 15696 20381
= 20385 16008
= 20381 1
* 6976 120
+ 8308 20388
* 271 118
* 6980 118
+ 20390 20391
= 20392 1
+ 7505 20388
+ 7998 20391
= 20395 8000
= 20391 1
* 168 120
* 167 120
+ 20398 20399
* 226 118
+ 9516 20401
= 20402 1
+ 15699 20399
+ 636 20401
= 20405 17448
spec 7019 120 7020
refl 20404
law 20408
subst 20406 20399 15700 20407 20409
+ 1 20401
= 20402 20411
spec 7036 120 7037
refl 20400
law 20414
subst 20412 20398 15699 20413 20415
subst 20403 20404 20225 20410 20416
spec 7046 120 7054
subst 20397 20400 20225 20417 20418
refl 20394
law 20420
subst 20396 20388 20225 20419 20421
+ 1 20391
= 20392 20423
= 20390 1
* 17 301
= 20426 61
refl 8375
law 20428
subst 20427 234 233 3616 20429
spec 7073 120 7074
subst 20425 8375 7505 20430 20431
refl 20389
law 20433
subst 20424 8308 7505 20432 20434
subst 20393 20394 20226 20422 20435
spec 7083 120 7091
subst 20387 20389 20226 20436 20437
refl 20384
law 20439
subst 20386 20378 20226 20438 20440
+ 1 20381
= 20382 20442
spec 7114 120 7115
refl 20379
law 20445
subst 20443 20377 6369 20444 20446
subst 20383 20384 20227 20441 20447
spec 7124 120 7131
subst 20376 20379 20227 20448 20449
= 15556 178
refl 190
law 20452
subst 20451 173 6978 7237 20453
subst 20373 20374 20227 20450 20454
refl 20370
law 20456
subst 20372 190 20227 20455 20457
+ 1 15556
= 15557 20459
= 15555 1
* 7249 118
* 7252 150
= 20463 1
* 178 118
* 7248 118
+ 20465 20466
* 277 150
* 7251 150
+ 20468 20469
= 20470 1
+ 15688 20466
+ 15762 20469
= 20473 16094
= 20469 1
* 179 118
* 177 118
+ 20476 20477
* 158 150
* 276 150
+ 20479 20480
= 20481 1
+ 7505 20477
+ 7998 20480
= 20484 8000
= 20480 1
* 175 118
* 176 118
+ 20487 20488
* 176 150
* 275 150
+ 20490 20491
= 20492 1
+ 15698 20488
+ 15766 20491
= 20495 17251
spec 7289 118 7290
refl 20494
law 20498
subst 20496 20488 15702 20497 20499
+ 1 20491
= 20492 20501
spec 7299 118 7300
refl 20489
law 20504
subst 20502 20487 15698 20503 20505
subst 20493 20494 20222 20500 20506
spec 7308 118 7315
subst 20486 20489 20222 20507 20508
refl 20483
law 20510
subst 20485 20477 20222 20509 20511
+ 1 20480
= 20481 20513
spec 7333 118 7334
refl 20478
law 20516
subst 20514 20476 7505 20515 20517
subst 20482 20483 20223 20512 20518
spec 7343 118 7351
subst 20475 20478 20223 20519 20520
refl 20472
law 20522
subst 20474 20466 20223 20521 20523
+ 1 20469
= 20470 20525
spec 7370 118 7371
refl 20467
law 20528
subst 20526 20465 15688 20527 20529
subst 20471 20472 20224 20524 20530
spec 7380 118 7388
subst 20464 20467 20224 20531 20532
= 15555 3613
refl 189
law 20535
subst 20534 181 7249 7471 20536
subst 20461 20462 20224 20533 20537
refl 191
law 20539
subst 20460 189 20224 20538 20540
subst 20221 20370 20228 20458 20541
subst 20221 20228 19585 20369 20542
refl 20218
law 20544
subst 20220 191 19585 20543 20545
+ 1 15557
= 15558 20547
= 15554 1
+ 7506 6261
+ 15694 20550
+ 15691 20551
+ 15686 20552
+ 15685 20553
+ 15697 15701
+ 15691 20555
+ 15690 20556
+ 15685 20557
+ 15682 20558
+ 20554 20559
+ 15767 6848
+ 15765 20561
+ 15764 20562
+ 15761 20563
+ 15760 20564
+ 15702 618
+ 15764 20566
+ 15763 20567
+ 15760 20568
+ 15694 20569
+ 20565 20570
= 20571 1
+ 15682 19576
+ 15685 20573
+ 15760 15811
+ 15694 15856
= 20575 20576
spec 15864 15682 15865
spec 20577 19576 20578
+ 20553 20559
+ 15685 20580
+ 20564 20570
+ 15760 20582
= 20583 15856
= 20582 1
+ 15685 19574
+ 15682 20586
+ 15686 20587
+ 15760 19593
+ 15694 20589
+ 15761 20590
= 20591 1
+ 15686 20586
+ 15682 20593
+ 15761 20589
+ 15694 20595
= 20596 15811
+ 15761 15856
+ 15760 15946
= 20598 20599
spec 15954 15685 15955
spec 20600 19574 20601
refl 20594
law 20603
subst 20597 20593 19576 20602 20604
+ 15761 15811
+ 15694 15946
= 20606 20607
spec 15954 15682 15955
spec 20608 20586 20609
subst 20592 20594 20573 20605 20610
+ 20552 20559
+ 15686 20612
+ 20563 20570
+ 15761 20614
= 20615 15946
= 20614 1
+ 15690 19572
+ 15685 20618
+ 15682 20619
+ 15691 20620
+ 15763 19591
+ 15760 20622
+ 15694 20623
+ 15764 20624
= 20625 1
+ 15691 20619
+ 15682 20627
+ 15764 20623
+ 15694 20629
= 20630 15811
= 20629 1
+ 15691 20618
+ 15685 20633
+ 15764 20622
+ 15760 20635
= 20636 15856
+ 15764 16203
+ 15763 16320
= 20638 20639
spec 16328 15690 16329
spec 20640 19572 20641
refl 20634
law 20643
subst 20637 20633 19574 20642 20644
+ 15764 15856
+ 15760 16320
= 20646 20647
spec 16328 15685 16329
spec 20648 20618 20649
subst 20632 20634 20586 20645 20650
refl 20628
law 20652
subst 20631 20627 20586 20651 20653
+ 15764 15811
+ 15694 16320
= 20655 20656
spec 16328 15682 16329
spec 20657 20619 20658
subst 20626 20628 20587 20654 20659
+ 20551 20559
+ 15691 20661
+ 20562 20570
+ 15764 20663
= 20664 16320
= 20663 1
+ 15691 19570
+ 15690 20667
+ 15685 20668
+ 15682 20669
+ 15694 20670
+ 15764 19589
+ 15763 20672
+ 15760 20673
+ 15694 20674
+ 15765 20675
= 20676 1
+ 15694 20669
+ 15682 20678
+ 15765 20674
+ 15694 20680
= 20681 15811
= 20680 1
+ 15694 20668
+ 15685 20684
+ 15765 20673
+ 15760 20686
= 20687 15856
= 20686 1
+ 15694 20667
+ 15690 20690
+ 15765 20672
+ 15763 20692
= 20693 16203
+ 15765 16320
+ 15764 16552
= 20695 20696
spec 16560 15691 16561
spec 20697 19570 20698
refl 20691
law 20700
subst 20694 20690 19572 20699 20701
+ 15765 16203
+ 15763 16552
= 20703 20704
spec 16560 15690 16561
spec 20705 20667 20706
subst 20689 20691 20618 20702 20707
refl 20685
law 20709
subst 20688 20684 20618 20708 20710
+ 15765 15856
+ 15760 16552
= 20712 20713
spec 16560 15685 16561
spec 20714 20668 20715
subst 20683 20685 20619 20711 20716
refl 20679
law 20718
subst 20682 20678 20619 20717 20719
+ 15765 15811
+ 15694 16552
= 20721 20722
spec 16560 15682 16561
spec 20723 20669 20724
subst 20677 20679 20620 20720 20725
+ 20550 20559
+ 15694 20727
+ 20561 20570
+ 15765 20729
= 20730 16552
= 20729 1
+ 15697 19568
+ 15691 20733
+ 15690 20734
+ 15685 20735
+ 15682 20736
+ 7506 20737
+ 15702 19587
+ 15764 20739
+ 15763 20740
+ 15760 20741
+ 15694 20742
+ 15767 20743
= 20744 1
+ 7506 20736
+ 15682 20746
+ 15767 20742
+ 15694 20748
= 20749 15811
= 20748 1
+ 7506 20735
+ 15685 20752
+ 15767 20741
+ 15760 20754
= 20755 15856
= 20754 1
+ 7506 20734
+ 15690 20758
+ 15767 20740
+ 15763 20760
= 20761 16203
= 20760 1
+ 7506 20733
+ 15691 20764
+ 15767 20739
+ 15764 20766
= 20767 16320
+ 15767 17054
+ 15702 17644
= 20769 20770
spec 17651 15697 17652
spec 20771 19568 20772
refl 20765
law 20774
subst 20768 20764 19570 20773 20775
+ 15767 16320
+ 15764 17644
= 20777 20778
spec 17651 15691 17652
spec 20779 20733 20780
subst 20763 20765 20667 20776 20781
refl 20759
law 20783
subst 20762 20758 20667 20782 20784
+ 15767 16203
+ 15763 17644
= 20786 20787
spec 17651 15690 17652
spec 20788 20734 20789
subst 20757 20759 20668 20785 20790
refl 20753
law 20792
subst 20756 20752 20668 20791 20793
+ 15767 15856
+ 15760 17644
= 20795 20796
spec 17651 15685 17652
spec 20797 20735 20798
subst 20751 20753 20669 20794 20799
refl 20747
law 20801
subst 20750 20746 20669 20800 20802
+ 15767 15811
+ 15694 17644
= 20804 20805
spec 17651 15682 17652
spec 20806 20736 20807
subst 20745 20747 20670 20803 20808
+ 6261 20559
+ 7506 20810
+ 6848 20570
+ 15767 20812
= 20813 17644
= 20812 1
+ 6261 20558
+ 15682 20816
+ 6848 20569
+ 15694 20818
= 20819 15811
= 20818 1
+ 6261 20557
+ 15685 20822
+ 6848 20568
+ 15760 20824
= 20825 15856
= 20824 1
+ 6261 20556
+ 15690 20828
+ 6848 20567
+ 15763 20830
= 20831 16203
= 20830 1
+ 6261 20555
+ 15691 20834
+ 6848 20566
+ 15764 20836
= 20837 16320
= 20836 1
+ 6261 15701
+ 15697 20840
+ 6848 618
+ 15702 20842
= 20843 17054
+ 1 6848
= 6850 20845
spec 15 6261 218
spec 20846 15701 20847
refl 20841
law 20849
subst 20844 20840 19568 20848 20850
+ 6848 17054
+ 15702 6850
= 20852 20853
spec 18240 15697 18241
spec 20854 15701 20855
subst 20839 20841 20733 20851 20856
refl 20835
law 20858
subst 20838 20834 20733 20857 20859
+ 6848 16320
+ 15764 6850
= 20861 20862
spec 18240 15691 18241
spec 20863 20555 20864
subst 20833 20835 20734 20860 20865
refl 20829
law 20867
subst 20832 20828 20734 20866 20868
+ 6848 16203
+ 15763 6850
= 20870 20871
spec 18240 15690 18241
spec 20872 20556 20873
subst 20827 20829 20735 20869 20874
refl 20823
law 20876
subst 20826 20822 20735 20875 20877
+ 6848 15856
+ 15760 6850
= 20879 20880
spec 18240 15685 18241
spec 20881 20557 20882
subst 20821 20823 20736 20878 20883
refl 20817
law 20885
subst 20820 20816 20736 20884 20886
+ 6848 15811
+ 15694 6850
= 20888 20889
spec 18240 15682 18241
spec 20890 20558 20891
subst 20815 20817 20737 20887 20892
refl 20811
law 20894
subst 20814 20810 20737 20893 20895
+ 20561 1
+ 15767 6850
= 20897 20898
spec 18553 6261 18554
spec 20899 20559 20900
subst 20732 20811 20738 20896 20901
subst 20732 20738 20670 20809 20902
refl 20728
law 20904
subst 20731 20727 20670 20903 20905
+ 20562 1
+ 15765 20897
= 20907 20908
spec 18638 20550 18639
spec 20909 20559 20910
subst 20666 20728 20671 20906 20911
subst 20666 20671 20620 20726 20912
refl 20662
law 20914
subst 20665 20661 20620 20913 20915
+ 20563 1
+ 15764 20907
= 20917 20918
spec 18653 20551 18654
spec 20919 20559 20920
subst 20617 20662 20621 20916 20921
subst 20617 20621 20587 20660 20922
refl 20613
law 20924
subst 20616 20612 20587 20923 20925
+ 20564 1
+ 15761 20917
= 20927 20928
spec 18723 20552 18724
spec 20929 20559 20930
subst 20585 20613 20588 20926 20931
subst 20585 20588 20573 20611 20932
refl 20581
law 20934
subst 20584 20580 20573 20933 20935
+ 20565 1
+ 15760 20927
= 20937 20938
spec 18738 20553 18739
spec 20939 20559 20940
subst 20572 20581 20574 20936 20941
subst 20572 20574 19578 20579 20942
+ 20554 187
+ 20565 15553
= 20945 20937
= 15553 1
* 8803 81
* 8812 79
= 20949 1
* 8797 81
* 8802 81
+ 20951 20952
* 8805 79
* 8811 79
+ 20954 20955
= 20956 1
+ 15682 20952
+ 15694 20955
= 20959 15811
= 20955 1
* 8798 81
* 8801 81
+ 20962 20963
* 8806 79
* 8810 79
+ 20965 20966
= 20967 1
+ 15685 20963
+ 15760 20966
= 20970 15856
= 20966 1
* 8799 81
* 8800 81
+ 20973 20974
* 8807 79
* 8809 79
+ 20976 20977
= 20978 1
+ 15690 20974
+ 15763 20977
= 20981 16203
= 20977 1
* 7504 81
* 335 81
+ 20984 20985
* 8808 79
* 411 79
+ 20987 20988
= 20989 1
+ 15691 20985
+ 15764 20988
= 20992 16320
= 20988 1
* 143 81
* 142 81
+ 20995 20996
* 142 79
+ 20998 3398
= 20999 1
+ 15697 20996
+ 15702 3398
= 21002 17054
= 3398 1
* 82 7063
= 3386 99
refl 21005
law 21007
subst 21006 7063 262 7067 21008
spec 8876 81 8877
subst 21004 21005 15701 21009 21010
refl 21001
law 21012
subst 21003 20996 15701 21011 21013
+ 1 3398
= 20999 21015
= 20998 1
* 17 7100
* 82 7102
= 21019 101
refl 21018
law 21021
subst 21020 7100 275 7108 21022
spec 8887 81 8888
subst 21017 21018 15697 21023 21024
refl 20997
law 21026
subst 21016 20995 15697 21025 21027
subst 21000 21001 20555 21014 21028
spec 8896 81 8903
subst 20994 20997 20555 21029 21030
refl 20991
law 21032
subst 20993 20985 20555 21031 21033
+ 1 20988
= 20989 21035
= 20987 1
* 341 81
* 5 21038
* 417 79
* 17 21040
= 21041 61
= 21040 1
* 79 251
* 120 330
= 21045 1
* 226 150
* 293 1
* 79 3459
= 21048 21049
spec 3406 79 3407
spec 21050 150 21051
* 227 150
* 294 145
= 21054 3391
refl 21053
law 21056
subst 21055 227 226 3462 21057
= 1 21054
* 294 1
* 120 105
= 21060 21061
spec 3511 81 3512
spec 21062 150 21063
subst 21059 21053 21044 21064 21057
subst 21046 21053 21047 21058 21065
subst 21046 21047 618 21052 21066
* 79 3410
* 120 3412
= 21069 3459
refl 21068
law 21071
subst 21070 3410 251 3415 21072
spec 4001 81 4002
subst 21043 21068 21044 21073 21074
subst 21043 21044 618 21067 21075
refl 21039
law 21077
subst 21042 21038 618 21076 21078
spec 8923 81 8924
subst 21037 21039 15691 21079 21080
refl 20986
law 21082
subst 21036 20984 15691 21081 21083
subst 20990 20991 20556 21034 21084
spec 8933 81 8942
subst 20983 20986 20556 21085 21086
refl 20980
law 21088
subst 20982 20974 20556 21087 21089
+ 1 20977
= 20978 21091
= 20976 1
* 5 3552
* 416 79
* 17 21095
= 21096 61
= 21095 1
subst 21098 3544 616 3551 3557
refl 21094
law 21100
subst 21097 3552 616 21099 21101
spec 8962 81 8963
subst 21093 21094 15690 21102 21103
refl 20975
law 21105
subst 21092 20973 15690 21104 21106
subst 20979 20980 20557 21090 21107
spec 8972 81 8981
subst 20972 20975 20557 21108 21109
refl 20969
law 21111
subst 20971 20963 20557 21110 21112
+ 1 20966
= 20967 21114
= 20965 1
* 330 81
* 1 21117
* 406 79
* 5 21119
= 21120 50
= 21119 1
* 79 340
* 120 416
= 21124 1
* 226 145
spec 21050 145 21051
* 227 145
* 294 253
= 21129 3496
refl 21128
law 21131
subst 21130 227 226 3462 21132
= 1 21129
spec 21062 145 21063
subst 21134 21128 21123 21135 21132
subst 21125 21128 21126 21133 21136
subst 21125 21126 620 21127 21137
* 79 3543
* 120 3545
= 21140 3459
refl 21139
law 21142
subst 21141 3543 340 3548 21143
spec 3506 81 3513
subst 21122 21139 21123 21144 21145
subst 21122 21123 620 21138 21146
refl 21118
law 21148
subst 21121 21117 620 21147 21149
spec 9001 81 9002
subst 21116 21118 15685 21150 21151
refl 20964
law 21153
subst 21115 20962 15685 21152 21154
subst 20968 20969 20558 21113 21155
spec 9011 81 9020
subst 20961 20964 20558 21156 21157
refl 20958
law 21159
subst 20960 20952 20558 21158 21160
+ 1 20955
= 20956 21162
= 20954 1
* 1 4031
* 5 3503
= 21166 50
= 3503 1
subst 21168 4026 614 4030 4032
refl 21165
law 21170
subst 21167 4031 614 21169 21171
spec 9039 81 9040
subst 21164 21165 15682 21172 21173
refl 20953
law 21175
subst 21163 20951 15682 21174 21176
subst 20957 20958 20559 21161 21177
spec 9049 81 9058
subst 20950 20953 20559 21178 21179
= 15553 147
refl 187
law 21182
subst 21181 156 8803 9445 21183
subst 20947 20948 20559 21180 21184
refl 20944
law 21186
subst 20946 187 20559 21185 21187
+ 1 15553
= 15554 21189
= 15552 1
* 9461 79
* 9469 120
= 21193 1
* 9456 79
* 9460 79
+ 21195 21196
* 9463 120
* 9468 120
+ 21198 21199
= 21200 1
+ 15685 21196
+ 15760 21199
= 21203 15856
= 21199 1
* 6608 79
* 9459 79
+ 21206 21207
* 9464 120
* 9467 120
+ 21209 21210
= 21211 1
+ 15686 21207
+ 15761 21210
= 21214 15946
= 21210 1
* 9457 79
* 9458 79
+ 21217 21218
* 9465 120
* 9466 120
+ 21220 21221
= 21222 1
+ 15691 21218
+ 15764 21221
= 21225 16320
= 21221 1
* 160 79
+ 20954 21228
* 9050 120
* 263 120
+ 21230 21231
= 21232 1
+ 15694 21228
+ 15765 21231
= 21235 16552
= 21231 1
+ 8213 7010
* 261 120
* 262 120
+ 21239 21240
= 21241 1
+ 7506 7010
+ 15767 21240
= 21244 17644
= 21240 1
* 81 234
= 21247 99
refl 7029
law 21249
subst 21248 294 293 7327 21250
spec 9526 79 9527
subst 21246 7029 6261 21251 21252
refl 21243
law 21254
subst 21245 7010 6261 21253 21255
+ 1 21240
= 21241 21257
= 21239 1
* 82 7361
= 21260 101
refl 8258
law 21262
subst 21261 7102 354 7364 21263
spec 9535 79 9536
subst 21259 8258 7506 21264 21265
refl 21238
law 21267
subst 21258 8213 7506 21266 21268
subst 21242 21243 20550 21256 21269
spec 9544 79 9551
subst 21237 21238 20550 21270 21271
refl 21234
law 21273
subst 21236 21228 20550 21272 21274
+ 1 21231
= 21232 21276
= 21230 1
* 406 120
* 17 21279
= 21280 61
= 21279 1
subst 21282 3492 624 3502 3514
refl 21166
law 21284
subst 21281 3503 624 21283 21285
spec 9569 79 9570
subst 21278 21166 15694 21286 21287
refl 21229
law 21289
subst 21277 20954 15694 21288 21290
subst 21233 21234 20551 21275 21291
spec 9579 79 9588
subst 21227 21229 20551 21292 21293
refl 21224
law 21295
subst 21226 21218 20551 21294 21296
+ 1 21221
= 21222 21298
= 21220 1
* 5 3398
* 17 6506
= 21302 61
= 6506 1
subst 21304 3386 618 3397 3409
refl 21301
law 21306
subst 21303 3398 618 21305 21307
spec 9608 79 9609
subst 21300 21301 15691 21308 21309
refl 21219
law 21311
subst 21299 21217 15691 21310 21312
subst 21223 21224 20552 21297 21313
spec 9618 79 9627
subst 21216 21219 20552 21314 21315
refl 21213
law 21317
subst 21215 21207 20552 21316 21318
+ 1 21210
= 21211 21320
= 21209 1
* 1 3998
* 417 120
* 5 21324
= 21325 50
= 21324 1
subst 21327 3992 622 3997 4003
refl 21323
law 21329
subst 21326 3998 622 21328 21330
spec 9647 79 9648
subst 21322 21323 15686 21331 21332
refl 21208
law 21334
subst 21321 21206 15686 21333 21335
subst 21212 21213 20553 21319 21336
spec 9657 79 9666
subst 21205 21208 20553 21337 21338
refl 21202
law 21340
subst 21204 21196 20553 21339 21341
+ 1 21199
= 21200 21343
= 21198 1
* 1 3939
* 416 120
* 5 21347
= 21348 50
= 21347 1
subst 21350 3933 620 3938 3940
refl 21346
law 21352
subst 21349 3939 620 21351 21353
spec 9686 79 9687
subst 21345 21346 15685 21354 21355
refl 21197
law 21357
subst 21344 21195 15685 21356 21358
subst 21201 21202 20554 21342 21359
spec 9696 79 9705
subst 21194 21197 20554 21360 21361
= 15552 171
refl 186
law 21364
subst 21363 164 9461 10073 21365
subst 21191 21192 20554 21362 21366
refl 188
law 21368
subst 21190 186 20554 21367 21369
subst 20549 20944 20560 21188 21370
subst 20549 20560 19578 20943 21371
refl 192
law 21373
subst 20548 188 19578 21372 21374
subst 19567 20218 19586 20546 21375
subst 19567 19586 15747 20217 21376
refl 15539
law 21378
subst 19566 192 15747 21377 21379
subst 15735 18769 15759 19564 21380
subst 15735 15759 15733 18768 21381
subst 15734 15539 15733 21382 21379
+ 7505 7505
+ 15694 21384
+ 15691 21385
+ 15691 21386
+ 15690 21387
+ 15688 21388
+ 6369 21389
+ 15686 21390
+ 15685 21391
+ 15685 21392
+ 15682 21393
+ 16830 21394
+ 7998 7998
+ 15765 21396
+ 15764 21397
+ 15764 21398
+ 15763 21399
+ 15762 21400
+ 15696 21401
+ 15761 21402
+ 15760 21403
+ 15760 21404
+ 15694 21405
+ 16842 21406
= 21407 1
+ 15682 15731
+ 15683 21409
+ 15788 15811
+ 15694 15846
= 21411 21412
* 17 1311
+ 21414 8
+ 21414 1
+ 5 21416
= 21415 21417
all 21418
spec 34 15683 218
spec 21419 15682 21420
spec 21413 15731 21421
+ 16829 21394
+ 15683 21423
+ 16841 21406
+ 15788 21425
= 21426 15846
= 21425 1
+ 15682 15730
+ 15684 21429
+ 611 15811
+ 15694 15853
= 21431 21432
+ 737 8
+ 5 894
= 21434 21435
all 21436
spec 34 15684 218
spec 21437 15682 21438
spec 21433 15730 21439
+ 16828 21394
+ 15684 21441
+ 16840 21406
+ 611 21443
= 21444 15853
= 21443 1
+ 15682 15729
+ 15684 21447
spec 21433 15729 21439
+ 16827 21394
+ 15684 21450
+ 16839 21406
+ 611 21452
= 21453 15853
= 21452 1
+ 15686 15725
+ 15685 21456
+ 15685 21457
+ 15682 21458
+ 15687 21459
+ 15761 15833
+ 15760 21461
+ 15760 21462
+ 15694 21463
+ 15789 21464
= 21465 1
+ 15687 21458
+ 15682 21467
+ 15789 21463
+ 15694 21469
= 21470 15811
= 21469 1
+ 15687 21457
+ 15685 21473
+ 15789 21462
+ 15760 21475
= 21476 15856
= 21475 1
+ 15687 21456
+ 15685 21479
+ 15789 21461
+ 15760 21481
= 21482 15856
+ 15789 15946
+ 15761 16006
= 21484 21485
* 17 1661
+ 21487 8
+ 21487 1
+ 5 21489
= 21488 21490
all 21491
spec 34 15687 218
spec 21492 15686 21493
spec 21486 15725 21494
refl 21480
law 21496
subst 21483 21479 15727 21495 21497
+ 15789 15856
+ 15760 16006
= 21499 21500
spec 21492 15685 21493
spec 21501 21456 21502
subst 21478 21480 15728 21498 21503
refl 21474
law 21505
subst 21477 21473 15728 21504 21506
spec 21501 21457 21502
subst 21472 21474 15729 21507 21508
refl 21468
law 21510
subst 21471 21467 15729 21509 21511
+ 15789 15811
+ 15694 16006
= 21513 21514
spec 21492 15682 21493
spec 21515 21458 21516
subst 21466 21468 21447 21512 21517
+ 16826 21394
+ 15687 21519
+ 16838 21406
+ 15789 21521
= 21522 16006
= 21521 1
+ 6369 15723
+ 15686 21525
+ 15685 21526
+ 15685 21527
+ 15682 21528
+ 6539 21529
+ 15696 15831
+ 15761 21531
+ 15760 21532
+ 15760 21533
+ 15694 21534
+ 15790 21535
= 21536 1
+ 6539 21528
+ 15682 21538
+ 15790 21534
+ 15694 21540
= 21541 15811
= 21540 1
+ 6539 21527
+ 15685 21544
+ 15790 21533
+ 15760 21546
= 21547 15856
= 21546 1
+ 6539 21526
+ 15685 21550
+ 15790 21532
+ 15760 21552
= 21553 15856
= 21552 1
+ 6539 21525
+ 15686 21556
+ 15790 21531
+ 15761 21558
= 21559 15946
+ 15790 16008
+ 15696 16091
= 21561 21562
* 17 375
+ 21564 8
+ 21564 1
+ 5 21566
= 21565 21567
all 21568
spec 34 6539 218
spec 21569 6369 21570
spec 21563 15723 21571
refl 21557
law 21573
subst 21560 21556 15725 21572 21574
+ 15790 15946
+ 15761 16091
= 21576 21577
spec 21569 15686 21570
spec 21578 21525 21579
subst 21555 21557 21456 21575 21580
refl 21551
law 21582
subst 21554 21550 21456 21581 21583
+ 15790 15856
+ 15760 16091
= 21585 21586
spec 21569 15685 21570
spec 21587 21526 21588
subst 21549 21551 21457 21584 21589
refl 21545
law 21591
subst 21548 21544 21457 21590 21592
spec 21587 21527 21588
subst 21543 21545 21458 21593 21594
refl 21539
law 21596
subst 21542 21538 21458 21595 21597
+ 15790 15811
+ 15694 16091
= 21599 21600
spec 21569 15682 21570
spec 21601 21528 21602
subst 21537 21539 21459 21598 21603
+ 16825 21394
+ 6539 21605
+ 16837 21406
+ 15790 21607
= 21608 16091
= 21607 1
+ 6369 15722
+ 15686 21611
+ 15685 21612
+ 15685 21613
+ 15682 21614
+ 6539 21615
+ 15696 15830
+ 15761 21617
+ 15760 21618
+ 15760 21619
+ 15694 21620
+ 15790 21621
= 21622 1
+ 6539 21614
+ 15682 21624
+ 15790 21620
+ 15694 21626
= 21627 15811
= 21626 1
+ 6539 21613
+ 15685 21630
+ 15790 21619
+ 15760 21632
= 21633 15856
= 21632 1
+ 6539 21612
+ 15685 21636
+ 15790 21618
+ 15760 21638
= 21639 15856
= 21638 1
+ 6539 21611
+ 15686 21642
+ 15790 21617
+ 15761 21644
= 21645 15946
spec 21563 15722 21571
refl 21643
law 21648
subst 21646 21642 21525 21647 21649
spec 21578 21611 21579
subst 21641 21643 21526 21650 21651
refl 21637
law 21653
subst 21640 21636 21526 21652 21654
spec 21587 21612 21588
subst 21635 21637 21527 21655 21656
refl 21631
law 21658
subst 21634 21630 21527 21657 21659
spec 21587 21613 21588
subst 21629 21631 21528 21660 21661
refl 21625
law 21663
subst 21628 21624 21528 21662 21664
spec 21601 21614 21602
subst 21623 21625 21529 21665 21666
+ 16824 21394
+ 6539 21668
+ 16836 21406
+ 15790 21670
= 21671 16091
= 21670 1
+ 15688 15720
+ 6369 21674
+ 15686 21675
+ 15685 21676
+ 15685 21677
+ 15682 21678
+ 15689 21679
+ 15762 15828
+ 15696 21681
+ 15761 21682
+ 15760 21683
+ 15760 21684
+ 15694 21685
+ 625 21686
= 21687 1
+ 15689 21678
+ 15682 21689
+ 625 21685
+ 15694 21691
= 21692 15811
= 21691 1
+ 15689 21677
+ 15685 21695
+ 625 21684
+ 15760 21697
= 21698 15856
= 21697 1
+ 15689 21676
+ 15685 21701
+ 625 21683
+ 15760 21703
= 21704 15856
= 21703 1
+ 15689 21675
+ 15686 21707
+ 625 21682
+ 15761 21709
= 21710 15946
= 21709 1
+ 15689 21674
+ 6369 21713
+ 625 21681
+ 15696 21715
= 21716 16008
+ 625 16094
+ 15762 16201
= 21718 21719
spec 18836 15688 18837
spec 21720 15720 21721
refl 21714
law 21723
subst 21717 21713 15722 21722 21724
+ 625 16008
+ 15696 16201
= 21726 21727
spec 18836 6369 18837
spec 21728 21674 21729
subst 21712 21714 21611 21725 21730
refl 21708
law 21732
subst 21711 21707 21611 21731 21733
+ 625 15946
+ 15761 16201
= 21735 21736
spec 18836 15686 18837
spec 21737 21675 21738
subst 21706 21708 21612 21734 21739
refl 21702
law 21741
subst 21705 21701 21612 21740 21742
+ 625 15856
+ 15760 16201
= 21744 21745
spec 18836 15685 18837
spec 21746 21676 21747
subst 21700 21702 21613 21743 21748
refl 21696
law 21750
subst 21699 21695 21613 21749 21751
spec 21746 21677 21747
subst 21694 21696 21614 21752 21753
refl 21690
law 21755
subst 21693 21689 21614 21754 21756
+ 625 15811
+ 15694 16201
= 21758 21759
spec 18836 15682 18837
spec 21760 21678 21761
subst 21688 21690 21615 21757 21762
+ 16823 21394
+ 15689 21764
+ 16835 21406
+ 625 21766
= 21767 16201
= 21766 1
+ 15691 15716
+ 15691 21770
+ 15690 21771
+ 15688 21772
+ 6369 21773
+ 15686 21774
+ 15685 21775
+ 15685 21776
+ 15682 21777
+ 15692 21778
+ 15764 15824
+ 15764 21780
+ 15763 21781
+ 15762 21782
+ 15696 21783
+ 15761 21784
+ 15760 21785
+ 15760 21786
+ 15694 21787
+ 15791 21788
= 21789 1
+ 15692 21777
+ 15682 21791
+ 15791 21787
+ 15694 21793
= 21794 15811
= 21793 1
+ 15692 21776
+ 15685 21797
+ 15791 21786
+ 15760 21799
= 21800 15856
= 21799 1
+ 15692 21775
+ 15685 21803
+ 15791 21785
+ 15760 21805
= 21806 15856
= 21805 1
+ 15692 21774
+ 15686 21809
+ 15791 21784
+ 15761 21811
= 21812 15946
= 21811 1
+ 15692 21773
+ 6369 21815
+ 15791 21783
+ 15696 21817
= 21818 16008
= 21817 1
+ 15692 21772
+ 15688 21821
+ 15791 21782
+ 15762 21823
= 21824 16094
= 21823 1
+ 15692 21771
+ 15690 21827
+ 15791 21781
+ 15763 21829
= 21830 16203
= 21829 1
+ 15692 21770
+ 15691 21833
+ 15791 21780
+ 15764 21835
= 21836 16320
+ 15791 16320
+ 15764 16542
= 21838 21839
spec 18935 15691 18936
spec 21840 15716 21841
refl 21834
law 21843
subst 21837 21833 15718 21842 21844
spec 21840 21770 21841
subst 21832 21834 15719 21845 21846
refl 21828
law 21848
subst 21831 21827 15719 21847 21849
+ 15791 16203
+ 15763 16542
= 21851 21852
spec 18935 15690 18936
spec 21853 21771 21854
subst 21826 21828 15720 21850 21855
refl 21822
law 21857
subst 21825 21821 15720 21856 21858
+ 15791 16094
+ 15762 16542
= 21860 21861
spec 18935 15688 18936
spec 21862 21772 21863
subst 21820 21822 21674 21859 21864
refl 21816
law 21866
subst 21819 21815 21674 21865 21867
+ 15791 16008
+ 15696 16542
= 21869 21870
spec 18935 6369 18936
spec 21871 21773 21872
subst 21814 21816 21675 21868 21873
refl 21810
law 21875
subst 21813 21809 21675 21874 21876
+ 15791 15946
+ 15761 16542
= 21878 21879
spec 18935 15686 18936
spec 21880 21774 21881
subst 21808 21810 21676 21877 21882
refl 21804
law 21884
subst 21807 21803 21676 21883 21885
+ 15791 15856
+ 15760 16542
= 21887 21888
spec 18935 15685 18936
spec 21889 21775 21890
subst 21802 21804 21677 21886 21891
refl 21798
law 21893
subst 21801 21797 21677 21892 21894
spec 21889 21776 21890
subst 21796 21798 21678 21895 21896
refl 21792
law 21898
subst 21795 21791 21678 21897 21899
+ 15791 15811
+ 15694 16542
= 21901 21902
spec 18935 15682 18936
spec 21903 21777 21904
subst 21790 21792 21679 21900 21905
+ 16822 21394
+ 15692 21907
+ 16834 21406
+ 15791 21909
= 21910 16542
= 21909 1
+ 15691 15715
+ 15691 21913
+ 15690 21914
+ 15688 21915
+ 6369 21916
+ 15686 21917
+ 15685 21918
+ 15685 21919
+ 15682 21920
+ 15692 21921
+ 15764 15823
+ 15764 21923
+ 15763 21924
+ 15762 21925
+ 15696 21926
+ 15761 21927
+ 15760 21928
+ 15760 21929
+ 15694 21930
+ 15791 21931
= 21932 1
+ 15692 21920
+ 15682 21934
+ 15791 21930
+ 15694 21936
= 21937 15811
= 21936 1
+ 15692 21919
+ 15685 21940
+ 15791 21929
+ 15760 21942
= 21943 15856
= 21942 1
+ 15692 21918
+ 15685 21946
+ 15791 21928
+ 15760 21948
= 21949 15856
= 21948 1
+ 15692 21917
+ 15686 21952
+ 15791 21927
+ 15761 21954
= 21955 15946
= 21954 1
+ 15692 21916
+ 6369 21958
+ 15791 21926
+ 15696 21960
= 21961 16008
= 21960 1
+ 15692 21915
+ 15688 21964
+ 15791 21925
+ 15762 21966
= 21967 16094
= 21966 1
+ 15692 21914
+ 15690 21970
+ 15791 21924
+ 15763 21972
= 21973 16203
= 21972 1
+ 15692 21913
+ 15691 21976
+ 15791 21923
+ 15764 21978
= 21979 16320
spec 21840 15715 21841
refl 21977
law 21982
subst 21980 21976 21770 21981 21983
spec 21840 21913 21841
subst 21975 21977 21771 21984 21985
refl 21971
law 21987
subst 21974 21970 21771 21986 21988
spec 21853 21914 21854
subst 21969 21971 21772 21989 21990
refl 21965
law 21992
subst 21968 21964 21772 21991 21993
spec 21862 21915 21863
subst 21963 21965 21773 21994 21995
refl 21959
law 21997
subst 21962 21958 21773 21996 21998
spec 21871 21916 21872
subst 21957 21959 21774 21999 22000
refl 21953
law 22002
subst 21956 21952 21774 22001 22003
spec 21880 21917 21881
subst 21951 21953 21775 22004 22005
refl 21947
law 22007
subst 21950 21946 21775 22006 22008
spec 21889 21918 21890
subst 21945 21947 21776 22009 22010
refl 21941
law 22012
subst 21944 21940 21776 22011 22013
spec 21889 21919 21890
subst 21939 21941 21777 22014 22015
refl 21935
law 22017
subst 21938 21934 21777 22016 22018
spec 21903 21920 21904
subst 21933 21935 21778 22019 22020
+ 16821 21394
+ 15692 22022
+ 16833 21406
+ 15791 22024
= 22025 16542
= 22024 1
+ 15691 15714
+ 15691 22028
+ 15690 22029
+ 15688 22030
+ 6369 22031
+ 15686 22032
+ 15685 22033
+ 15685 22034
+ 15682 22035
+ 15693 22036
+ 15764 15822
+ 15764 22038
+ 15763 22039
+ 15762 22040
+ 15696 22041
+ 15761 22042
+ 15760 22043
+ 15760 22044
+ 15694 22045
+ 15792 22046
= 22047 1
+ 15693 22035
+ 15682 22049
+ 15792 22045
+ 15694 22051
= 22052 15811
= 22051 1
+ 15693 22034
+ 15685 22055
+ 15792 22044
+ 15760 22057
= 22058 15856
= 22057 1
+ 15693 22033
+ 15685 22061
+ 15792 22043
+ 15760 22063
= 22064 15856
= 22063 1
+ 15693 22032
+ 15686 22067
+ 15792 22042
+ 15761 22069
= 22070 15946
= 22069 1
+ 15693 22031
+ 6369 22073
+ 15792 22041
+ 15696 22075
= 22076 16008
= 22075 1
+ 15693 22030
+ 15688 22079
+ 15792 22040
+ 15762 22081
= 22082 16094
= 22081 1
+ 15693 22029
+ 15690 22085
+ 15792 22039
+ 15763 22087
= 22088 16203
= 22087 1
+ 15693 22028
+ 15691 22091
+ 15792 22038
+ 15764 22093
= 22094 16320
+ 15792 16320
+ 15764 16550
= 22096 22097
spec 19110 15691 19111
spec 22098 15714 22099
refl 22092
law 22101
subst 22095 22091 21913 22100 22102
spec 22098 22028 22099
subst 22090 22092 21914 22103 22104
refl 22086
law 22106
subst 22089 22085 21914 22105 22107
+ 15792 16203
+ 15763 16550
= 22109 22110
spec 19110 15690 19111
spec 22111 22029 22112
subst 22084 22086 21915 22108 22113
refl 22080
law 22115
subst 22083 22079 21915 22114 22116
+ 15792 16094
+ 15762 16550
= 22118 22119
spec 19110 15688 19111
spec 22120 22030 22121
subst 22078 22080 21916 22117 22122
refl 22074
law 22124
subst 22077 22073 21916 22123 22125
+ 15792 16008
+ 15696 16550
= 22127 22128
spec 19110 6369 19111
spec 22129 22031 22130
subst 22072 22074 21917 22126 22131
refl 22068
law 22133
subst 22071 22067 21917 22132 22134
+ 15792 15946
+ 15761 16550
= 22136 22137
spec 19110 15686 19111
spec 22138 22032 22139
subst 22066 22068 21918 22135 22140
refl 22062
law 22142
subst 22065 22061 21918 22141 22143
+ 15792 15856
+ 15760 16550
= 22145 22146
spec 19110 15685 19111
spec 22147 22033 22148
subst 22060 22062 21919 22144 22149
refl 22056
law 22151
subst 22059 22055 21919 22150 22152
spec 22147 22034 22148
subst 22054 22056 21920 22153 22154
refl 22050
law 22156
subst 22053 22049 21920 22155 22157
+ 15792 15811
+ 15694 16550
= 22159 22160
spec 19110 15682 19111
spec 22161 22035 22162
subst 22048 22050 21921 22158 22163
+ 16820 21394
+ 15693 22165
+ 16832 21406
+ 15792 22167
= 22168 16550
= 22167 1
+ 15694 15712
+ 15691 22171
+ 15691 22172
+ 15690 22173
+ 15688 22174
+ 6369 22175
+ 15686 22176
+ 15685 22177
+ 15685 22178
+ 15682 22179
+ 15695 22180
+ 15765 15820
+ 15764 22182
+ 15764 22183
+ 15763 22184
+ 15762 22185
+ 15696 22186
+ 15761 22187
+ 15760 22188
+ 15760 22189
+ 15694 22190
+ 628 22191
= 22192 1
+ 15695 22179
+ 15682 22194
+ 628 22190
+ 15694 22196
= 22197 15811
= 22196 1
+ 15695 22178
+ 15685 22200
+ 628 22189
+ 15760 22202
= 22203 15856
= 22202 1
+ 15695 22177
+ 15685 22206
+ 628 22188
+ 15760 22208
= 22209 15856
= 22208 1
+ 15695 22176
+ 15686 22212
+ 628 22187
+ 15761 22214
= 22215 15946
= 22214 1
+ 15695 22175
+ 6369 22218
+ 628 22186
+ 15696 22220
= 22221 16008
= 22220 1
+ 15695 22174
+ 15688 22224
+ 628 22185
+ 15762 22226
= 22227 16094
= 22226 1
+ 15695 22173
+ 15690 22230
+ 628 22184
+ 15763 22232
= 22233 16203
= 22232 1
+ 15695 22172
+ 15691 22236
+ 628 22183
+ 15764 22238
= 22239 16320
= 22238 1
+ 15695 22171
+ 15691 22242
+ 628 22182
+ 15764 22244
= 22245 16320
+ 628 16552
+ 15765 16723
= 22247 22248
spec 19207 15694 19208
spec 22249 15712 22250
refl 22243
law 22252
subst 22246 22242 15714 22251 22253
+ 628 16320
+ 15764 16723
= 22255 22256
spec 19207 15691 19208
spec 22257 22171 22258
subst 22241 22243 22028 22254 22259
refl 22237
law 22261
subst 22240 22236 22028 22260 22262
spec 22257 22172 22258
subst 22235 22237 22029 22263 22264
refl 22231
law 22266
subst 22234 22230 22029 22265 22267
+ 628 16203
+ 15763 16723
= 22269 22270
spec 19207 15690 19208
spec 22271 22173 22272
subst 22229 22231 22030 22268 22273
refl 22225
law 22275
subst 22228 22224 22030 22274 22276
+ 628 16094
+ 15762 16723
= 22278 22279
spec 19207 15688 19208
spec 22280 22174 22281
subst 22223 22225 22031 22277 22282
refl 22219
law 22284
subst 22222 22218 22031 22283 22285
+ 628 16008
+ 15696 16723
= 22287 22288
spec 19207 6369 19208
spec 22289 22175 22290
subst 22217 22219 22032 22286 22291
refl 22213
law 22293
subst 22216 22212 22032 22292 22294
+ 628 15946
+ 15761 16723
= 22296 22297
spec 19207 15686 19208
spec 22298 22176 22299
subst 22211 22213 22033 22295 22300
refl 22207
law 22302
subst 22210 22206 22033 22301 22303
+ 628 15856
+ 15760 16723
= 22305 22306
spec 19207 15685 19208
spec 22307 22177 22308
subst 22205 22207 22034 22304 22309
refl 22201
law 22311
subst 22204 22200 22034 22310 22312
spec 22307 22178 22308
subst 22199 22201 22035 22313 22314
refl 22195
law 22316
subst 22198 22194 22035 22315 22317
+ 628 15811
+ 15694 16723
= 22319 22320
spec 19207 15682 19208
spec 22321 22179 22322
subst 22193 22195 22036 22318 22323
+ 15710 21394
+ 15695 22325
+ 15818 21406
+ 628 22327
= 22328 16723
= 22327 1
+ 15696 15747
+ 15793 15787
= 22332 1
+ 15696 15746
+ 15682 22334
+ 15793 15786
+ 15694 22336
= 22337 15811
= 22336 1
+ 15696 15745
+ 15685 22340
+ 15793 15785
+ 15760 22342
= 22343 15856
= 22342 1
+ 15696 15744
+ 15685 22346
+ 15793 15784
+ 15760 22348
= 22349 15856
= 22348 1
+ 15696 15743
+ 15686 22352
+ 15793 15783
+ 15761 22354
= 22355 15946
= 22354 1
+ 15696 15742
+ 6369 22358
+ 15793 15782
+ 15696 22360
= 22361 16008
= 22360 1
+ 15696 15741
+ 15688 22364
+ 15793 15781
+ 15762 22366
= 22367 16094
= 22366 1
+ 15696 15740
+ 15690 22370
+ 15793 15780
+ 15763 22372
= 22373 16203
= 22372 1
+ 15696 15739
+ 15691 22376
+ 15793 15779
+ 15764 22378
= 22379 16320
= 22378 1
+ 15696 15738
+ 15691 22382
+ 15793 15778
+ 15764 22384
= 22385 16320
= 22384 1
+ 15696 15737
+ 15694 22388
+ 15793 15777
+ 15765 22390
= 22391 16552
= 22390 1
+ 15696 15736
+ 7505 22394
+ 15793 15776
+ 7998 22396
= 22397 8000
+ 15793 8000
+ 7998 16012
= 22399 22400
spec 19298 7505 19299
spec 22401 15709 22402
refl 22395
law 22404
subst 22398 22394 15711 22403 22405
spec 22401 15736 22402
subst 22393 22395 15712 22406 22407
refl 22389
law 22409
subst 22392 22388 15712 22408 22410
+ 15793 16552
+ 15765 16012
= 22412 22413
spec 19298 15694 19299
spec 22414 15737 22415
subst 22387 22389 22171 22411 22416
refl 22383
law 22418
subst 22386 22382 22171 22417 22419
+ 15793 16320
+ 15764 16012
= 22421 22422
spec 19298 15691 19299
spec 22423 15738 22424
subst 22381 22383 22172 22420 22425
refl 22377
law 22427
subst 22380 22376 22172 22426 22428
spec 22423 15739 22424
subst 22375 22377 22173 22429 22430
refl 22371
law 22432
subst 22374 22370 22173 22431 22433
+ 15793 16203
+ 15763 16012
= 22435 22436
spec 19298 15690 19299
spec 22437 15740 22438
subst 22369 22371 22174 22434 22439
refl 22365
law 22441
subst 22368 22364 22174 22440 22442
+ 15793 16094
+ 15762 16012
= 22444 22445
spec 19298 15688 19299
spec 22446 15741 22447
subst 22363 22365 22175 22443 22448
refl 22359
law 22450
subst 22362 22358 22175 22449 22451
+ 15793 16008
+ 15696 16012
= 22453 22454
spec 19298 6369 19299
spec 22455 15742 22456
subst 22357 22359 22176 22452 22457
refl 22353
law 22459
subst 22356 22352 22176 22458 22460
+ 15793 15946
+ 15761 16012
= 22462 22463
spec 19298 15686 19299
spec 22464 15743 22465
subst 22351 22353 22177 22461 22466
refl 22347
law 22468
subst 22350 22346 22177 22467 22469
+ 15793 15856
+ 15760 16012
= 22471 22472
spec 19298 15685 19299
spec 22473 15744 22474
subst 22345 22347 22178 22470 22475
refl 22341
law 22477
subst 22344 22340 22178 22476 22478
spec 22473 15745 22474
subst 22339 22341 22179 22479 22480
refl 22335
law 22482
subst 22338 22334 22179 22481 22483
+ 15793 15811
+ 15694 16012
= 22485 22486
spec 19298 15682 19299
spec 22487 15746 22488
subst 22333 22335 22180 22484 22489
+ 15709 21394
+ 15696 22491
+ 15775 21406
+ 15793 22493
= 22494 16012
= 22493 1
+ 15694 19752
+ 15691 22497
+ 15691 22498
+ 15690 22499
+ 15688 22500
+ 6369 22501
+ 15686 22502
+ 15685 22503
+ 15685 22504
+ 15682 22505
+ 15697 22506
+ 15765 19757
+ 15764 22508
+ 15764 22509
+ 15763 22510
+ 15762 22511
+ 15696 22512
+ 15761 22513
+ 15760 22514
+ 15760 22515
+ 15694 22516
+ 15702 22517
= 22518 1
+ 15697 22505
+ 15682 22520
+ 15702 22516
+ 15694 22522
= 22523 15811
= 22522 1
+ 15697 22504
+ 15685 22526
+ 15702 22515
+ 15760 22528
= 22529 15856
= 22528 1
+ 15697 22503
+ 15685 22532
+ 15702 22514
+ 15760 22534
= 22535 15856
= 22534 1
+ 15697 22502
+ 15686 22538
+ 15702 22513
+ 15761 22540
= 22541 15946
= 22540 1
+ 15697 22501
+ 6369 22544
+ 15702 22512
+ 15696 22546
= 22547 16008
= 22546 1
+ 15697 22500
+ 15688 22550
+ 15702 22511
+ 15762 22552
= 22553 16094
= 22552 1
+ 15697 22499
+ 15690 22556
+ 15702 22510
+ 15763 22558
= 22559 16203
= 22558 1
+ 15697 22498
+ 15691 22562
+ 15702 22509
+ 15764 22564
= 22565 16320
= 22564 1
+ 15697 22497
+ 15691 22568
+ 15702 22508
+ 15764 22570
= 22571 16320
= 22570 1
+ 15694 19768
+ 15765 19770
= 22575 16552
refl 22574
law 22577
subst 22576 19768 15737 19788 22578
+ 15702 16552
+ 15765 17054
= 22580 22581
spec 17061 15694 17062
spec 22582 19752 22583
subst 22573 22574 15738 22579 22584
refl 22569
law 22586
subst 22572 22568 15738 22585 22587
+ 15702 16320
+ 15764 17054
= 22589 22590
spec 17061 15691 17062
spec 22591 22497 22592
subst 22567 22569 15739 22588 22593
refl 22563
law 22595
subst 22566 22562 15739 22594 22596
spec 22591 22498 22592
subst 22561 22563 15740 22597 22598
refl 22557
law 22600
subst 22560 22556 15740 22599 22601
+ 15702 16203
+ 15763 17054
= 22603 22604
spec 17061 15690 17062
spec 22605 22499 22606
subst 22555 22557 15741 22602 22607
refl 22551
law 22609
subst 22554 22550 15741 22608 22610
spec 19794 22500 19795
subst 22549 22551 15742 22611 22612
refl 22545
law 22614
subst 22548 22544 15742 22613 22615
spec 19803 22501 19804
subst 22543 22545 15743 22616 22617
refl 22539
law 22619
subst 22542 22538 15743 22618 22620
+ 15702 15946
+ 15761 17054
= 22622 22623
spec 17061 15686 17062
spec 22624 22502 22625
subst 22537 22539 15744 22621 22626
refl 22533
law 22628
subst 22536 22532 15744 22627 22629
+ 15702 15856
+ 15760 17054
= 22631 22632
spec 17061 15685 17062
spec 22633 22503 22634
subst 22531 22533 15745 22630 22635
refl 22527
law 22637
subst 22530 22526 15745 22636 22638
spec 22633 22504 22634
subst 22525 22527 15746 22639 22640
refl 22521
law 22642
subst 22524 22520 15746 22641 22643
+ 15702 15811
+ 15694 17054
= 22645 22646
spec 17061 15682 17062
spec 22647 22505 22648
subst 22519 22521 15747 22644 22649
+ 15708 21394
+ 15697 22651
+ 15774 21406
+ 15702 22653
= 22654 17054
= 22653 1
+ 7505 15707
+ 7505 22657
+ 15694 22658
+ 15691 22659
+ 15691 22660
+ 15690 22661
+ 15688 22662
+ 6369 22663
+ 15686 22664
+ 15685 22665
+ 15685 22666
+ 15682 22667
+ 15698 22668
+ 7998 15773
+ 7998 22670
+ 15765 22671
+ 15764 22672
+ 15764 22673
+ 15763 22674
+ 15762 22675
+ 15696 22676
+ 15761 22677
+ 15760 22678
+ 15760 22679
+ 15694 22680
+ 15766 22681
= 22682 1
+ 15698 22667
+ 15682 22684
+ 15766 22680
+ 15694 22686
= 22687 15811
= 22686 1
+ 15698 22666
+ 15685 22690
+ 15766 22679
+ 15760 22692
= 22693 15856
= 22692 1
+ 15698 22665
+ 15685 22696
+ 15766 22678
+ 15760 22698
= 22699 15856
= 22698 1
+ 15698 22664
+ 15686 22702
+ 15766 22677
+ 15761 22704
= 22705 15946
= 22704 1
+ 15698 22663
+ 6369 22708
+ 15766 22676
+ 15696 22710
= 22711 16008
= 22710 1
+ 15698 22662
+ 15688 22714
+ 15766 22675
+ 15762 22716
= 22717 16094
= 22716 1
+ 15698 22661
+ 15690 22720
+ 15766 22674
+ 15763 22722
= 22723 16203
= 22722 1
+ 15698 22660
+ 15691 22726
+ 15766 22673
+ 15764 22728
= 22729 16320
= 22728 1
+ 15698 22659
+ 15691 22732
+ 15766 22672
+ 15764 22734
= 22735 16320
= 22734 1
+ 15698 22658
+ 15694 22738
+ 15766 22671
+ 15765 22740
= 22741 16552
= 22740 1
+ 15698 22657
+ 7505 22744
+ 15766 22670
+ 7998 22746
= 22747 8000
spec 20277 15707 20278
refl 22745
law 22750
subst 22748 22744 19751 22749 22751
spec 20277 22657 20278
subst 22743 22745 19752 22752 22753
refl 22739
law 22755
subst 22742 22738 19752 22754 22756
+ 15766 16552
+ 15765 17251
= 22758 22759
spec 17258 15694 17259
spec 22760 22658 22761
subst 22737 22739 22497 22757 22762
refl 22733
law 22764
subst 22736 22732 22497 22763 22765
+ 15766 16320
+ 15764 17251
= 22767 22768
spec 17258 15691 17259
spec 22769 22659 22770
subst 22731 22733 22498 22766 22771
refl 22727
law 22773
subst 22730 22726 22498 22772 22774
spec 22769 22660 22770
subst 22725 22727 22499 22775 22776
refl 22721
law 22778
subst 22724 22720 22499 22777 22779
+ 15766 16203
+ 15763 17251
= 22781 22782
spec 17258 15690 17259
spec 22783 22661 22784
subst 22719 22721 22500 22780 22785
refl 22715
law 22787
subst 22718 22714 22500 22786 22788
+ 15766 16094
+ 15762 17251
= 22790 22791
spec 17258 15688 17259
spec 22792 22662 22793
subst 22713 22715 22501 22789 22794
refl 22709
law 22796
subst 22712 22708 22501 22795 22797
spec 20285 22663 20286
subst 22707 22709 22502 22798 22799
refl 22703
law 22801
subst 22706 22702 22502 22800 22802
+ 15766 15946
+ 15761 17251
= 22804 22805
spec 17258 15686 17259
spec 22806 22664 22807
subst 22701 22703 22503 22803 22808
refl 22697
law 22810
subst 22700 22696 22503 22809 22811
+ 15766 15856
+ 15760 17251
= 22813 22814
spec 17258 15685 17259
spec 22815 22665 22816
subst 22695 22697 22504 22812 22817
refl 22691
law 22819
subst 22694 22690 22504 22818 22820
spec 22815 22666 22816
subst 22689 22691 22505 22821 22822
refl 22685
law 22824
subst 22688 22684 22505 22823 22825
+ 15766 15811
+ 15694 17251
= 22827 22828
spec 17258 15682 17259
spec 22829 22667 22830
subst 22683 22685 22506 22826 22831
+ 15707 21394
+ 15698 22833
+ 15773 21406
+ 15766 22835
= 22836 17251
= 22835 1
+ 7505 15706
+ 7505 22839
+ 15694 22840
+ 15691 22841
+ 15691 22842
+ 15690 22843
+ 15688 22844
+ 6369 22845
+ 15686 22846
+ 15685 22847
+ 15685 22848
+ 15682 22849
+ 15699 22850
+ 7998 15772
+ 7998 22852
+ 15765 22853
+ 15764 22854
+ 15764 22855
+ 15763 22856
+ 15762 22857
+ 15696 22858
+ 15761 22859
+ 15760 22860
+ 15760 22861
+ 15694 22862
+ 636 22863
= 22864 1
+ 15699 22849
+ 15682 22866
+ 636 22862
+ 15694 22868
= 22869 15811
= 22868 1
+ 15699 22848
+ 15685 22872
+ 636 22861
+ 15760 22874
= 22875 15856
= 22874 1
+ 15699 22847
+ 15685 22878
+ 636 22860
+ 15760 22880
= 22881 15856
= 22880 1
+ 15699 22846
+ 15686 22884
+ 636 22859
+ 15761 22886
= 22887 15946
= 22886 1
+ 15699 22845
+ 6369 22890
+ 636 22858
+ 15696 22892
= 22893 16008
= 22892 1
+ 15699 22844
+ 15688 22896
+ 636 22857
+ 15762 22898
= 22899 16094
= 22898 1
+ 15699 22843
+ 15690 22902
+ 636 22856
+ 15763 22904
= 22905 16203
= 22904 1
+ 15699 22842
+ 15691 22908
+ 636 22855
+ 15764 22910
= 22911 16320
= 22910 1
+ 15699 22841
+ 15691 22914
+ 636 22854
+ 15764 22916
= 22917 16320
= 22916 1
+ 15699 22840
+ 15694 22920
+ 636 22853
+ 15765 22922
= 22923 16552
= 22922 1
+ 15699 22839
+ 7505 22926
+ 636 22852
+ 7998 22928
= 22929 8000
+ 636 8000
+ 7998 17448
= 22931 22932
spec 17454 7505 17455
spec 22933 15706 22934
refl 22927
law 22936
subst 22930 22926 22657 22935 22937
spec 22933 22839 22934
subst 22925 22927 22658 22938 22939
refl 22921
law 22941
subst 22924 22920 22658 22940 22942
+ 636 16552
+ 15765 17448
= 22944 22945
spec 17454 15694 17455
spec 22946 22840 22947
subst 22919 22921 22659 22943 22948
refl 22915
law 22950
subst 22918 22914 22659 22949 22951
+ 636 16320
+ 15764 17448
= 22953 22954
spec 17454 15691 17455
spec 22955 22841 22956
subst 22913 22915 22660 22952 22957
refl 22909
law 22959
subst 22912 22908 22660 22958 22960
spec 22955 22842 22956
subst 22907 22909 22661 22961 22962
refl 22903
law 22964
subst 22906 22902 22661 22963 22965
+ 636 16203
+ 15763 17448
= 22967 22968
spec 17454 15690 17455
spec 22969 22843 22970
subst 22901 22903 22662 22966 22971
refl 22897
law 22973
subst 22900 22896 22662 22972 22974
+ 636 16094
+ 15762 17448
= 22976 22977
spec 17454 15688 17455
spec 22978 22844 22979
subst 22895 22897 22663 22975 22980
refl 22891
law 22982
subst 22894 22890 22663 22981 22983
+ 636 16008
+ 15696 17448
= 22985 22986
spec 17454 6369 17455
spec 22987 22845 22988
subst 22889 22891 22664 22984 22989
refl 22885
law 22991
subst 22888 22884 22664 22990 22992
+ 636 15946
+ 15761 17448
= 22994 22995
spec 17454 15686 17455
spec 22996 22846 22997
subst 22883 22885 22665 22993 22998
refl 22879
law 23000
subst 22882 22878 22665 22999 23001
+ 636 15856
+ 15760 17448
= 23003 23004
spec 17454 15685 17455
spec 23005 22847 23006
subst 22877 22879 22666 23002 23007
refl 22873
law 23009
subst 22876 22872 22666 23008 23010
spec 23005 22848 23006
subst 22871 22873 22667 23011 23012
refl 22867
law 23014
subst 22870 22866 22667 23013 23015
+ 636 15811
+ 15694 17448
= 23017 23018
spec 17454 15682 17455
spec 23019 22849 23020
subst 22865 22867 22668 23016 23021
+ 15706 21394
+ 15699 23023
+ 15772 21406
+ 636 23025
= 23026 17448
= 23025 1
+ 7505 15705
+ 7505 23029
+ 15694 23030
+ 15691 23031
+ 15691 23032
+ 15690 23033
+ 15688 23034
+ 6369 23035
+ 15686 23036
+ 15685 23037
+ 15685 23038
+ 15682 23039
+ 7506 23040
+ 7998 15771
+ 7998 23042
+ 15765 23043
+ 15764 23044
+ 15764 23045
+ 15763 23046
+ 15762 23047
+ 15696 23048
+ 15761 23049
+ 15760 23050
+ 15760 23051
+ 15694 23052
+ 15767 23053
= 23054 1
+ 7506 23039
+ 15682 23056
+ 15767 23052
+ 15694 23058
= 23059 15811
= 23058 1
+ 7506 23038
+ 15685 23062
+ 15767 23051
+ 15760 23064
= 23065 15856
= 23064 1
+ 7506 23037
+ 15685 23068
+ 15767 23050
+ 15760 23070
= 23071 15856
= 23070 1
+ 7506 23036
+ 15686 23074
+ 15767 23049
+ 15761 23076
= 23077 15946
= 23076 1
+ 7506 23035
+ 6369 23080
+ 15767 23048
+ 15696 23082
= 23083 16008
= 23082 1
+ 7506 23034
+ 15688 23086
+ 15767 23047
+ 15762 23088
= 23089 16094
= 23088 1
+ 7506 23033
+ 15690 23092
+ 15767 23046
+ 15763 23094
= 23095 16203
= 23094 1
+ 7506 23032
+ 15691 23098
+ 15767 23045
+ 15764 23100
= 23101 16320
= 23100 1
+ 7506 23031
+ 15691 23104
+ 15767 23044
+ 15764 23106
= 23107 16320
= 23106 1
+ 7506 23030
+ 15694 23110
+ 15767 23043
+ 15765 23112
= 23113 16552
= 23112 1
+ 7506 23029
+ 7505 23116
+ 15767 23042
+ 7998 23118
= 23119 8000
spec 19876 15705 19877
refl 23117
law 23122
subst 23120 23116 22839 23121 23123
spec 19876 23029 19877
subst 23115 23117 22840 23124 23125
refl 23111
law 23127
subst 23114 23110 22840 23126 23128
+ 15767 16552
+ 15765 17644
= 23130 23131
spec 17651 15694 17652
spec 23132 23030 23133
subst 23109 23111 22841 23129 23134
refl 23105
law 23136
subst 23108 23104 22841 23135 23137
spec 20779 23031 20780
subst 23103 23105 22842 23138 23139
refl 23099
law 23141
subst 23102 23098 22842 23140 23142
spec 20779 23032 20780
subst 23097 23099 22843 23143 23144
refl 23093
law 23146
subst 23096 23092 22843 23145 23147
spec 20788 23033 20789
subst 23091 23093 22844 23148 23149
refl 23087
law 23151
subst 23090 23086 22844 23150 23152
spec 19890 23034 19891
subst 23085 23087 22845 23153 23154
refl 23081
law 23156
subst 23084 23080 22845 23155 23157
spec 19899 23035 19900
subst 23079 23081 22846 23158 23159
refl 23075
law 23161
subst 23078 23074 22846 23160 23162
+ 15767 15946
+ 15761 17644
= 23164 23165
spec 17651 15686 17652
spec 23166 23036 23167
subst 23073 23075 22847 23163 23168
refl 23069
law 23170
subst 23072 23068 22847 23169 23171
spec 20797 23037 20798
subst 23067 23069 22848 23172 23173
refl 23063
law 23175
subst 23066 23062 22848 23174 23176
spec 20797 23038 20798
subst 23061 23063 22849 23177 23178
refl 23057
law 23180
subst 23060 23056 22849 23179 23181
spec 20806 23039 20807
subst 23055 23057 22850 23182 23183
+ 15705 21394
+ 7506 23185
+ 15771 21406
+ 15767 23187
= 23188 17644
= 23187 1
+ 7505 15704
+ 7505 23191
+ 15694 23192
+ 15691 23193
+ 15691 23194
+ 15690 23195
+ 15688 23196
+ 6369 23197
+ 15686 23198
+ 15685 23199
+ 15685 23200
+ 15682 23201
+ 15700 23202
+ 7998 15770
+ 7998 23204
+ 15765 23205
+ 15764 23206
+ 15764 23207
+ 15763 23208
+ 15762 23209
+ 15696 23210
+ 15761 23211
+ 15760 23212
+ 15760 23213
+ 15694 23214
+ 15768 23215
= 23216 1
+ 15700 23201
+ 15682 23218
+ 15768 23214
+ 15694 23220
= 23221 15811
= 23220 1
+ 15700 23200
+ 15685 23224
+ 15768 23213
+ 15760 23226
= 23227 15856
= 23226 1
+ 15700 23199
+ 15685 23230
+ 15768 23212
+ 15760 23232
= 23233 15856
= 23232 1
+ 15700 23198
+ 15686 23236
+ 15768 23211
+ 15761 23238
= 23239 15946
= 23238 1
+ 15700 23197
+ 6369 23242
+ 15768 23210
+ 15696 23244
= 23245 16008
= 23244 1
+ 15700 23196
+ 15688 23248
+ 15768 23209
+ 15762 23250
= 23251 16094
= 23250 1
+ 15700 23195
+ 15690 23254
+ 15768 23208
+ 15763 23256
= 23257 16203
= 23256 1
+ 15700 23194
+ 15691 23260
+ 15768 23207
+ 15764 23262
= 23263 16320
= 23262 1
+ 15700 23193
+ 15691 23266
+ 15768 23206
+ 15764 23268
= 23269 16320
= 23268 1
+ 15700 23192
+ 15694 23272
+ 15768 23205
+ 15765 23274
= 23275 16552
= 23274 1
+ 15700 23191
+ 7505 23278
+ 15768 23204
+ 7998 23280
= 23281 8000
+ 15768 8000
+ 7998 17841
= 23283 23284
spec 17848 7505 17849
spec 23285 15704 23286
refl 23279
law 23288
subst 23282 23278 23029 23287 23289
spec 23285 23191 23286
subst 23277 23279 23030 23290 23291
refl 23273
law 23293
subst 23276 23272 23030 23292 23294
+ 15768 16552
+ 15765 17841
= 23296 23297
spec 17848 15694 17849
spec 23298 23192 23299
subst 23271 23273 23031 23295 23300
refl 23267
law 23302
subst 23270 23266 23031 23301 23303
+ 15768 16320
+ 15764 17841
= 23305 23306
spec 17848 15691 17849
spec 23307 23193 23308
subst 23265 23267 23032 23304 23309
refl 23261
law 23311
subst 23264 23260 23032 23310 23312
spec 23307 23194 23308
subst 23259 23261 23033 23313 23314
refl 23255
law 23316
subst 23258 23254 23033 23315 23317
+ 15768 16203
+ 15763 17841
= 23319 23320
spec 17848 15690 17849
spec 23321 23195 23322
subst 23253 23255 23034 23318 23323
refl 23249
law 23325
subst 23252 23248 23034 23324 23326
+ 15768 16094
+ 15762 17841
= 23328 23329
spec 17848 15688 17849
spec 23330 23196 23331
subst 23247 23249 23035 23327 23332
refl 23243
law 23334
subst 23246 23242 23035 23333 23335
+ 15768 16008
+ 15696 17841
= 23337 23338
spec 17848 6369 17849
spec 23339 23197 23340
subst 23241 23243 23036 23336 23341
refl 23237
law 23343
subst 23240 23236 23036 23342 23344
+ 15768 15946
+ 15761 17841
= 23346 23347
spec 17848 15686 17849
spec 23348 23198 23349
subst 23235 23237 23037 23345 23350
refl 23231
law 23352
subst 23234 23230 23037 23351 23353
+ 15768 15856
+ 15760 17841
= 23355 23356
spec 17848 15685 17849
spec 23357 23199 23358
subst 23229 23231 23038 23354 23359
refl 23225
law 23361
subst 23228 23224 23038 23360 23362
spec 23357 23200 23358
subst 23223 23225 23039 23363 23364
refl 23219
law 23366
subst 23222 23218 23039 23365 23367
+ 15768 15811
+ 15694 17841
= 23369 23370
spec 17848 15682 17849
spec 23371 23201 23372
subst 23217 23219 23040 23368 23373
+ 15704 21394
+ 15700 23375
+ 15770 21406
+ 15768 23377
= 23378 17841
= 23377 1
+ 7505 15703
+ 7505 23381
+ 15694 23382
+ 15691 23383
+ 15691 23384
+ 15690 23385
+ 15688 23386
+ 6369 23387
+ 15686 23388
+ 15685 23389
+ 15685 23390
+ 15682 23391
+ 15701 23392
+ 7998 15769
+ 7998 23394
+ 15765 23395
+ 15764 23396
+ 15764 23397
+ 15763 23398
+ 15762 23399
+ 15696 23400
+ 15761 23401
+ 15760 23402
+ 15760 23403
+ 15694 23404
+ 618 23405
= 23406 1
+ 15701 23391
+ 15682 23408
+ 618 23404
+ 15694 23410
= 23411 15811
= 23410 1
+ 15701 23390
+ 15685 23414
+ 618 23403
+ 15760 23416
= 23417 15856
= 23416 1
+ 15701 23389
+ 15685 23420
+ 618 23402
+ 15760 23422
= 23423 15856
= 23422 1
+ 15701 23388
+ 15686 23426
+ 618 23401
+ 15761 23428
= 23429 15946
= 23428 1
+ 15701 23387
+ 6369 23432
+ 618 23400
+ 15696 23434
= 23435 16008
= 23434 1
+ 15701 23386
+ 15688 23438
+ 618 23399
+ 15762 23440
= 23441 16094
= 23440 1
+ 15701 23385
+ 15690 23444
+ 618 23398
+ 15763 23446
= 23447 16203
= 23446 1
+ 15701 23384
+ 15691 23450
+ 618 23397
+ 15764 23452
= 23453 16320
= 23452 1
+ 15701 23383
+ 15691 23456
+ 618 23396
+ 15764 23458
= 23459 16320
= 23458 1
+ 15701 23382
+ 15694 23462
+ 618 23395
+ 15765 23464
= 23465 16552
= 23464 1
+ 15701 23381
+ 7505 23468
+ 618 23394
+ 7998 23470
= 23471 8000
spec 19989 15703 19990
refl 23469
law 23474
subst 23472 23468 23191 23473 23475
spec 19989 23381 19990
subst 23467 23469 23192 23476 23477
refl 23463
law 23479
subst 23466 23462 23192 23478 23480
+ 618 16552
+ 15765 18038
= 23482 23483
spec 18044 15694 18045
spec 23484 23382 23485
subst 23461 23463 23193 23481 23486
refl 23457
law 23488
subst 23460 23456 23193 23487 23489
+ 618 16320
+ 15764 18038
= 23491 23492
spec 18044 15691 18045
spec 23493 23383 23494
subst 23455 23457 23194 23490 23495
refl 23451
law 23497
subst 23454 23450 23194 23496 23498
spec 23493 23384 23494
subst 23449 23451 23195 23499 23500
refl 23445
law 23502
subst 23448 23444 23195 23501 23503
+ 618 16203
+ 15763 18038
= 23505 23506
spec 18044 15690 18045
spec 23507 23385 23508
subst 23443 23445 23196 23504 23509
refl 23439
law 23511
subst 23442 23438 23196 23510 23512
spec 20003 23386 20004
subst 23437 23439 23197 23513 23514
refl 23433
law 23516
subst 23436 23432 23197 23515 23517
spec 20012 23387 20013
subst 23431 23433 23198 23518 23519
refl 23427
law 23521
subst 23430 23426 23198 23520 23522
+ 618 15946
+ 15761 18038
= 23524 23525
spec 18044 15686 18045
spec 23526 23388 23527
subst 23425 23427 23199 23523 23528
refl 23421
law 23530
subst 23424 23420 23199 23529 23531
+ 618 15856
+ 15760 18038
= 23533 23534
spec 18044 15685 18045
spec 23535 23389 23536
subst 23419 23421 23200 23532 23537
refl 23415
law 23539
subst 23418 23414 23200 23538 23540
spec 23535 23390 23536
subst 23413 23415 23201 23541 23542
refl 23409
law 23544
subst 23412 23408 23201 23543 23545
+ 618 15811
+ 15694 18038
= 23547 23548
spec 18044 15682 18045
spec 23549 23391 23550
subst 23407 23409 23202 23546 23551
+ 15703 21394
+ 15701 23553
+ 15769 21406
+ 618 23555
= 23556 18038
= 23555 1
+ 7505 15702
+ 7505 23559
+ 15694 23560
+ 15691 23561
+ 15691 23562
+ 15690 23563
+ 15688 23564
+ 6369 23565
+ 15686 23566
+ 15685 23567
+ 15685 23568
+ 15682 23569
+ 6261 23570
+ 7998 590
+ 7998 23572
+ 15765 23573
+ 15764 23574
+ 15764 23575
+ 15763 23576
+ 15762 23577
+ 15696 23578
+ 15761 23579
+ 15760 23580
+ 15760 23581
+ 15694 23582
+ 6848 23583
= 23584 1
+ 6261 23569
+ 15682 23586
+ 6848 23582
+ 15694 23588
= 23589 15811
= 23588 1
+ 6261 23568
+ 15685 23592
+ 6848 23581
+ 15760 23594
= 23595 15856
= 23594 1
+ 6261 23567
+ 15685 23598
+ 6848 23580
+ 15760 23600
= 23601 15856
= 23600 1
+ 6261 23566
+ 15686 23604
+ 6848 23579
+ 15761 23606
= 23607 15946
= 23606 1
+ 6261 23565
+ 6369 23610
+ 6848 23578
+ 15696 23612
= 23613 16008
= 23612 1
+ 6261 23564
+ 15688 23616
+ 6848 23577
+ 15762 23618
= 23619 16094
= 23618 1
+ 6261 23563
+ 15690 23622
+ 6848 23576
+ 15763 23624
= 23625 16203
= 23624 1
+ 6261 23562
+ 15691 23628
+ 6848 23575
+ 15764 23630
= 23631 16320
= 23630 1
+ 6261 23561
+ 15691 23634
+ 6848 23574
+ 15764 23636
= 23637 16320
= 23636 1
+ 6261 23560
+ 15694 23640
+ 6848 23573
+ 15765 23642
= 23643 16552
= 23642 1
+ 6261 23559
+ 7505 23646
+ 6848 23572
+ 7998 23648
= 23649 8000
spec 20085 15702 20086
refl 23647
law 23652
subst 23650 23646 23381 23651 23653
spec 20085 23559 20086
subst 23645 23647 23382 23654 23655
refl 23641
law 23657
subst 23644 23640 23382 23656 23658
+ 6848 16552
+ 15765 6850
= 23660 23661
spec 18240 15694 18241
spec 23662 23560 23663
subst 23639 23641 23383 23659 23664
refl 23635
law 23666
subst 23638 23634 23383 23665 23667
spec 20863 23561 20864
subst 23633 23635 23384 23668 23669
refl 23629
law 23671
subst 23632 23628 23384 23670 23672
spec 20863 23562 20864
subst 23627 23629 23385 23673 23674
refl 23623
law 23676
subst 23626 23622 23385 23675 23677
spec 20872 23563 20873
subst 23621 23623 23386 23678 23679
refl 23617
law 23681
subst 23620 23616 23386 23680 23682
spec 20099 23564 20100
subst 23615 23617 23387 23683 23684
refl 23611
law 23686
subst 23614 23610 23387 23685 23687
spec 20108 23565 20109
subst 23609 23611 23388 23688 23689
refl 23605
law 23691
subst 23608 23604 23388 23690 23692
+ 6848 15946
+ 15761 6850
= 23694 23695
spec 18240 15686 18241
spec 23696 23566 23697
subst 23603 23605 23389 23693 23698
refl 23599
law 23700
subst 23602 23598 23389 23699 23701
spec 20881 23567 20882
subst 23597 23599 23390 23702 23703
refl 23593
law 23705
subst 23596 23592 23390 23704 23706
spec 20881 23568 20882
subst 23591 23593 23391 23707 23708
refl 23587
law 23710
subst 23590 23586 23391 23709 23711
spec 20890 23569 20891
subst 23585 23587 23392 23712 23713
+ 15702 21394
+ 6261 23715
+ 590 21406
+ 6848 23717
= 23718 6850
= 23717 1
+ 15702 21393
+ 15682 23721
+ 590 21405
+ 15694 23723
= 23724 15811
= 23723 1
+ 15702 21392
+ 15685 23727
+ 590 21404
+ 15760 23729
= 23730 15856
= 23729 1
+ 15702 21391
+ 15685 23733
+ 590 21403
+ 15760 23735
= 23736 15856
= 23735 1
+ 15702 21390
+ 15686 23739
+ 590 21402
+ 15761 23741
= 23742 15946
= 23741 1
+ 15702 21389
+ 6369 23745
+ 590 21401
+ 15696 23747
= 23748 16008
= 23747 1
+ 15702 21388
+ 15688 23751
+ 590 21400
+ 15762 23753
= 23754 16094
= 23753 1
+ 15702 21387
+ 15690 23757
+ 590 21399
+ 15763 23759
= 23760 16203
= 23759 1
+ 15702 21386
+ 15691 23763
+ 590 21398
+ 15764 23765
= 23766 16320
= 23765 1
+ 15702 21385
+ 15691 23769
+ 590 21397
+ 15764 23771
= 23772 16320
= 23771 1
+ 15702 21384
+ 15694 23775
+ 590 21396
+ 15765 23777
= 23778 16552
= 23777 1
+ 15702 7505
+ 7505 23781
+ 590 7998
+ 7998 23783
= 23784 8000
spec 18403 7505 18404
refl 23782
law 23787
subst 23785 23781 23559 23786 23788
spec 20327 7505 20328
subst 23780 23782 23560 23789 23790
refl 23776
law 23792
subst 23779 23775 23560 23791 23793
+ 590 16552
+ 15765 17058
= 23795 23796
spec 18416 15694 18417
spec 23797 21384 23798
subst 23774 23776 23561 23794 23799
refl 23770
law 23801
subst 23773 23769 23561 23800 23802
+ 590 16320
+ 15764 17058
= 23804 23805
spec 18416 15691 18417
spec 23806 21385 23807
subst 23768 23770 23562 23803 23808
refl 23764
law 23810
subst 23767 23763 23562 23809 23811
spec 23806 21386 23807
subst 23762 23764 23563 23812 23813
refl 23758
law 23815
subst 23761 23757 23563 23814 23816
+ 590 16203
+ 15763 17058
= 23818 23819
spec 18416 15690 18417
spec 23820 21387 23821
subst 23756 23758 23564 23817 23822
refl 23752
law 23824
subst 23755 23751 23564 23823 23825
+ 590 16094
+ 15762 17058
= 23827 23828
spec 18416 15688 18417
spec 23829 21388 23830
subst 23750 23752 23565 23826 23831
refl 23746
law 23833
subst 23749 23745 23565 23832 23834
spec 20336 21389 20337
subst 23744 23746 23566 23835 23836
refl 23740
law 23838
subst 23743 23739 23566 23837 23839
+ 590 15946
+ 15761 17058
= 23841 23842
spec 18416 15686 18417
spec 23843 21390 23844
subst 23738 23740 23567 23840 23845
refl 23734
law 23847
subst 23737 23733 23567 23846 23848
+ 590 15856
+ 15760 17058
= 23850 23851
spec 18416 15685 18417
spec 23852 21391 23853
subst 23732 23734 23568 23849 23854
refl 23728
law 23856
subst 23731 23727 23568 23855 23857
spec 23852 21392 23853
subst 23726 23728 23569 23858 23859
refl 23722
law 23861
subst 23725 23721 23569 23860 23862
+ 590 15811
+ 15694 17058
= 23864 23865
spec 18416 15682 18417
spec 23866 21393 23867
subst 23720 23722 23570 23863 23868
refl 23716
law 23870
subst 23719 23715 23570 23869 23871
spec 18504 21394 18510
subst 23558 23716 23571 23872 23873
subst 23558 23571 23392 23714 23874
refl 23554
law 23876
subst 23557 23553 23392 23875 23877
spec 18519 21394 18525
subst 23380 23554 23393 23878 23879
subst 23380 23393 23202 23552 23880
refl 23376
law 23882
subst 23379 23375 23202 23881 23883
spec 18534 21394 18540
subst 23190 23376 23203 23884 23885
subst 23190 23203 23040 23374 23886
refl 23186
law 23888
subst 23189 23185 23040 23887 23889
spec 18549 21394 18555
subst 23028 23186 23041 23890 23891
subst 23028 23041 22850 23184 23892
refl 23024
law 23894
subst 23027 23023 22850 23893 23895
spec 18564 21394 18570
subst 22838 23024 22851 23896 23897
subst 22838 22851 22668 23022 23898
refl 22834
law 23900
subst 22837 22833 22668 23899 23901
spec 18579 21394 18585
subst 22656 22834 22669 23902 23903
subst 22656 22669 22506 22832 23904
refl 22652
law 23906
subst 22655 22651 22506 23905 23907
spec 18594 21394 18600
subst 22496 22652 22507 23908 23909
subst 22496 22507 15747 22650 23910
refl 22492
law 23912
subst 22495 22491 15747 23911 23913
+ 15818 1
+ 15793 18592
= 23915 23916
+ 19293 5
+ 23918 1
= 23919 19294
all 23920
spec 23 15696 218
spec 23921 15709 23922
spec 23917 21394 23923
subst 22330 22492 22331 23914 23924
subst 22330 22331 22180 22490 23925
refl 22326
law 23927
subst 22329 22325 22180 23926 23928
+ 16832 1
+ 628 23915
= 23930 23931
spec 19344 15710 19345
spec 23932 21394 23933
subst 22170 22326 22181 23929 23934
subst 22170 22181 22036 22324 23935
refl 22166
law 23937
subst 22169 22165 22036 23936 23938
+ 16833 1
+ 15792 23930
= 23940 23941
spec 19359 16820 19360
spec 23942 21394 23943
subst 22027 22166 22037 23939 23944
subst 22027 22037 21921 22164 23945
refl 22023
law 23947
subst 22026 22022 21921 23946 23948
+ 16834 1
+ 15791 23940
= 23950 23951
spec 19374 16821 19375
spec 23952 21394 23953
subst 21912 22023 21922 23949 23954
subst 21912 21922 21778 22021 23955
refl 21908
law 23957
subst 21911 21907 21778 23956 23958
+ 16835 1
+ 15791 23950
= 23960 23961
spec 19374 16822 19375
spec 23962 21394 23963
subst 21769 21908 21779 23959 23964
subst 21769 21779 21679 21906 23965
refl 21765
law 23967
subst 21768 21764 21679 23966 23968
+ 16836 1
+ 625 23960
= 23970 23971
spec 19399 16823 19400
spec 23972 21394 23973
subst 21673 21765 21680 23969 23974
subst 21673 21680 21615 21763 23975
refl 21669
law 23977
subst 21672 21668 21615 23976 23978
+ 16837 1
+ 15790 23970
= 23980 23981
+ 21564 5
+ 23983 1
= 23984 21565
all 23985
spec 23 6539 218
spec 23986 16824 23987
spec 23982 21394 23988
subst 21610 21669 21616 23979 23989
subst 21610 21616 21529 21667 23990
refl 21606
law 23992
subst 21609 21605 21529 23991 23993
+ 16838 1
+ 15790 23980
= 23995 23996
spec 23986 16825 23987
spec 23997 21394 23998
subst 21524 21606 21530 23994 23999
subst 21524 21530 21459 21604 24000
refl 21520
law 24002
subst 21523 21519 21459 24001 24003
+ 16839 1
+ 15789 23995
= 24005 24006
+ 21487 5
+ 24008 1
= 24009 21488
all 24010
spec 23 15687 218
spec 24011 16826 24012
spec 24007 21394 24013
subst 21455 21520 21460 24004 24014
subst 21455 21460 21447 21518 24015
refl 21451
law 24017
subst 21454 21450 21447 24016 24018
+ 16840 1
+ 611 24005
= 24020 24021
+ 737 5
+ 24023 1
= 24024 21434
all 24025
spec 23 15684 218
spec 24026 16827 24027
spec 24022 21394 24028
subst 21446 21451 21448 24019 24029
subst 21446 21448 21429 21449 24030
refl 21442
law 24032
subst 21445 21441 21429 24031 24033
+ 16841 1
+ 611 24020
= 24035 24036
spec 24026 16828 24027
spec 24037 21394 24038
subst 21428 21442 21430 24034 24039
subst 21428 21430 21409 21440 24040
refl 21424
law 24042
subst 21427 21423 21409 24041 24043
+ 16842 1
+ 15788 24035
= 24045 24046
+ 21414 5
+ 24048 1
= 24049 21415
all 24050
spec 23 15683 218
spec 24051 16829 24052
spec 24047 21394 24053
subst 21408 21424 21410 24044 24054
subst 21408 21410 15733 21422 24055
+ 16830 15535
+ 16842 15550
= 24058 24045
= 15550 1
+ 6369 15688
+ 15686 24061
+ 15685 24062
+ 15685 24063
+ 15682 24064
+ 24065 21388
+ 15696 15762
+ 15761 24067
+ 15760 24068
+ 15760 24069
+ 15694 24070
+ 24071 21400
= 24072 1
+ 24064 21388
+ 15682 24074
+ 24070 21400
+ 15694 24076
= 24077 15811
= 24076 1
+ 24063 21388
+ 15685 24080
+ 24069 21400
+ 15760 24082
= 24083 15856
= 24082 1
+ 24062 21388
+ 15685 24086
+ 24068 21400
+ 15760 24088
= 24089 15856
= 24088 1
+ 24061 21388
+ 15686 24092
+ 24067 21400
+ 15761 24094
= 24095 15946
+ 24067 1
= 24097 20240
spec 18708 15688 18709
spec 24098 21388 24099
refl 24093
law 24101
subst 24096 24092 21390 24100 24102
+ 24068 1
+ 15761 24097
= 24104 24105
spec 18723 24061 18724
spec 24106 21388 24107
subst 24091 24093 21391 24103 24108
refl 24087
law 24110
subst 24090 24086 21391 24109 24111
+ 24069 1
+ 15760 24104
= 24113 24114
spec 18738 24062 18739
spec 24115 21388 24116
subst 24085 24087 21392 24112 24117
refl 24081
law 24119
subst 24084 24080 21392 24118 24120
+ 24070 1
+ 15760 24113
= 24122 24123
spec 18738 24063 18739
spec 24124 21388 24125
subst 24079 24081 21393 24121 24126
refl 24075
law 24128
subst 24078 24074 21393 24127 24129
+ 24071 1
+ 15694 24122
= 24131 24132
spec 18764 24064 18765
spec 24133 21388 24134
subst 24073 24075 21394 24130 24135
+ 24065 15534
+ 24071 15549
= 24138 24131
= 15549 1
* 5 3103
* 17 3109
= 24142 1
* 5 3102
+ 15690 24144
* 17 3108
+ 15763 24146
= 24147 16203
= 24146 1
* 5 3101
+ 15691 24150
* 17 3107
+ 15764 24152
= 24153 16320
= 24152 1
* 5 3100
+ 15691 24156
* 17 3106
+ 15764 24158
= 24159 16320
= 24158 1
* 5 3099
+ 15694 24162
* 17 3105
+ 15765 24164
= 24165 16552
* 17 3135
+ 7998 61
= 24167 24168
spec 19516 233 19517
spec 24169 233 24170
refl 24163
law 24172
subst 24166 24162 21384 24171 24173
* 17 3149
+ 15765 61
= 24175 24176
spec 19516 624 19517
spec 24177 3099 24178
subst 24161 24163 21385 24174 24179
refl 24157
law 24181
subst 24160 24156 21385 24180 24182
* 17 3159
+ 15764 61
= 24184 24185
spec 19516 618 19517
spec 24186 3100 24187
subst 24155 24157 21386 24183 24188
refl 24151
law 24190
subst 24154 24150 21386 24189 24191
spec 24186 3101 24187
subst 24149 24151 21387 24192 24193
refl 24145
law 24195
subst 24148 24144 21387 24194 24196
* 17 3174
+ 15763 61
= 24198 24199
spec 19516 616 19517
spec 24200 3102 24201
subst 24143 24145 21388 24197 24202
= 15549 61
refl 15534
law 24205
subst 24204 239 3103 3624 24206
subst 24140 24141 21388 24203 24207
refl 24137
law 24209
subst 24139 15534 21388 24208 24210
+ 1 15549
= 15550 24212
= 15548 1
* 1 3639
* 5 3645
= 24216 1
* 1 3638
+ 15682 24218
* 5 3644
+ 15694 24220
= 24221 15811
= 24220 1
* 1 3637
+ 15685 24224
* 5 3643
+ 15760 24226
= 24227 15856
= 24226 1
* 1 3636
+ 15685 24230
* 5 3642
+ 15760 24232
= 24233 15856
= 24232 1
* 1 3635
+ 15686 24236
* 5 3641
+ 15761 24238
= 24239 15946
* 5 3671
+ 15696 50
= 24241 24242
spec 64 220 19438
spec 24243 219 24244
refl 24237
law 24246
subst 24240 24236 24061 24245 24247
* 5 3685
+ 15761 50
= 24249 24250
spec 64 622 19438
spec 24251 3635 24252
subst 24235 24237 24062 24248 24253
refl 24231
law 24255
subst 24234 24230 24062 24254 24256
* 5 3695
+ 15760 50
= 24258 24259
spec 64 620 19438
spec 24260 3636 24261
subst 24229 24231 24063 24257 24262
refl 24225
law 24264
subst 24228 24224 24063 24263 24265
spec 24260 3637 24261
subst 24223 24225 24064 24266 24267
refl 24219
law 24269
subst 24222 24218 24064 24268 24270
* 5 3710
+ 15694 50
= 24272 24273
spec 64 614 19438
spec 24274 3638 24275
subst 24217 24219 24065 24271 24276
= 15548 50
refl 15533
law 24279
subst 24278 231 3639 4074 24280
subst 24214 24215 24065 24277 24281
refl 15535
law 24283
subst 24213 15533 24065 24282 24284
subst 24060 24137 24066 24211 24285
subst 24060 24066 21394 24136 24286
refl 24057
law 24288
subst 24059 15535 21394 24287 24289
+ 1 15550
= 15551 24291
= 15547 1
+ 15693 19581
+ 15692 24294
+ 15692 24295
+ 15689 24296
+ 15687 24297
+ 15684 24298
+ 15684 24299
+ 15683 24300
+ 15696 19570
+ 15695 24302
+ 6539 24303
+ 6539 24304
+ 24301 24305
+ 15792 19600
+ 15791 24307
+ 15791 24308
+ 625 24309
+ 15789 24310
+ 611 24311
+ 611 24312
+ 15788 24313
+ 15793 19589
+ 628 24315
+ 15790 24316
+ 15790 24317
+ 24314 24318
= 24319 1
+ 24300 24305
+ 15683 24321
+ 24313 24318
+ 15788 24323
= 24324 15846
= 24323 1
+ 24299 24305
+ 15684 24327
+ 24312 24318
+ 611 24329
= 24330 15853
= 24329 1
+ 24298 24305
+ 15684 24333
+ 24311 24318
+ 611 24335
= 24336 15853
= 24335 1
+ 24297 24305
+ 15687 24339
+ 24310 24318
+ 15789 24341
= 24342 16006
= 24341 1
+ 6539 16823
+ 6539 24345
+ 15689 24346
+ 15790 16835
+ 15790 24348
+ 625 24349
= 24350 1
+ 15689 24345
+ 6539 24352
+ 625 24348
+ 15790 24354
= 24355 16091
spec 18832 16823 18838
refl 24353
law 24358
subst 24356 24352 16825 24357 24359
spec 18832 24345 18838
subst 24351 24353 16826 24360 24361
+ 24296 24305
+ 15689 24363
+ 24309 24318
+ 625 24365
= 24366 16201
= 24365 1
+ 6539 16822
+ 6539 24369
+ 15692 24370
+ 15790 16834
+ 15790 24372
+ 15791 24373
= 24374 1
+ 15692 24369
+ 6539 24376
+ 15791 24372
+ 15790 24378
= 24379 16091
spec 18929 16822 18937
refl 24377
law 24382
subst 24380 24376 24345 24381 24383
spec 18929 24369 18937
subst 24375 24377 24346 24384 24385
+ 24295 24305
+ 15692 24387
+ 24308 24318
+ 15791 24389
= 24390 16542
= 24389 1
+ 6539 16821
+ 6539 24393
+ 15692 24394
+ 15790 16833
+ 15790 24396
+ 15791 24397
= 24398 1
+ 15692 24393
+ 6539 24400
+ 15791 24396
+ 15790 24402
= 24403 16091
spec 18929 16821 18937
refl 24401
law 24406
subst 24404 24400 24369 24405 24407
spec 18929 24393 18937
subst 24399 24401 24370 24408 24409
+ 24294 24305
+ 15692 24411
+ 24307 24318
+ 15791 24413
= 24414 16542
= 24413 1
+ 6539 16820
+ 6539 24417
+ 15693 24418
+ 15790 16832
+ 15790 24420
+ 15792 24421
= 24422 1
+ 15693 24417
+ 6539 24424
+ 15792 24420
+ 15790 24426
= 24427 16091
spec 19104 16820 19112
refl 24425
law 24430
subst 24428 24424 24393 24429 24431
spec 19104 24417 19112
subst 24423 24425 24394 24432 24433
+ 19581 24305
+ 15693 24435
+ 19600 24318
+ 15792 24437
= 24438 16550
= 24437 1
+ 15697 15707
+ 15696 24441
+ 15695 24442
+ 6539 24443
+ 6539 24444
+ 15698 24445
+ 15702 15773
+ 15793 24447
+ 628 24448
+ 15790 24449
+ 15790 24450
+ 15766 24451
= 24452 1
+ 15698 24444
+ 6539 24454
+ 15766 24450
+ 15790 24456
= 24457 16091
= 24456 1
+ 15698 24443
+ 6539 24460
+ 15766 24449
+ 15790 24462
= 24463 16091
= 24462 1
+ 15698 24442
+ 15695 24466
+ 15766 24448
+ 628 24468
= 24469 16723
= 24468 1
+ 15698 24441
+ 15696 24472
+ 15766 24447
+ 15793 24474
= 24475 16012
+ 15766 17054
+ 15702 17251
= 24477 24478
spec 17258 15697 17259
spec 24479 15707 24480
refl 24473
law 24482
subst 24476 24472 15709 24481 24483
spec 17253 24441 17260
subst 24471 24473 15710 24484 24485
refl 24467
law 24487
subst 24470 24466 15710 24486 24488
spec 17267 24442 17268
subst 24465 24467 16820 24489 24490
refl 24461
law 24492
subst 24464 24460 16820 24491 24493
spec 17308 24443 17309
subst 24459 24461 24417 24494 24495
refl 24455
law 24497
subst 24458 24454 24417 24496 24498
spec 17308 24444 17309
subst 24453 24455 24418 24499 24500
+ 19580 24305
+ 15698 24502
+ 19599 24318
+ 15766 24504
= 24505 17251
= 24504 1
+ 15697 15706
+ 15696 24508
+ 15695 24509
+ 6539 24510
+ 6539 24511
+ 15699 24512
+ 15702 15772
+ 15793 24514
+ 628 24515
+ 15790 24516
+ 15790 24517
+ 636 24518
= 24519 1
+ 15699 24511
+ 6539 24521
+ 636 24517
+ 15790 24523
= 24524 16091
= 24523 1
+ 15699 24510
+ 6539 24527
+ 636 24516
+ 15790 24529
= 24530 16091
= 24529 1
+ 15699 24509
+ 15695 24533
+ 636 24515
+ 628 24535
= 24536 16723
= 24535 1
+ 15699 24508
+ 15696 24539
+ 636 24514
+ 15793 24541
= 24542 16012
+ 636 17054
+ 15702 17448
= 24544 24545
spec 17454 15697 17455
spec 24546 15706 24547
refl 24540
law 24549
subst 24543 24539 24441 24548 24550
spec 17450 24508 17456
subst 24538 24540 24442 24551 24552
refl 24534
law 24554
subst 24537 24533 24442 24553 24555
spec 17463 24509 17464
subst 24532 24534 24443 24556 24557
refl 24528
law 24559
subst 24531 24527 24443 24558 24560
spec 17504 24510 17505
subst 24526 24528 24444 24561 24562
refl 24522
law 24564
subst 24525 24521 24444 24563 24565
spec 17504 24511 17505
subst 24520 24522 24445 24566 24567
+ 19579 24305
+ 15699 24569
+ 19598 24318
+ 636 24571
= 24572 17448
= 24571 1
+ 7506 15704
+ 15697 24575
+ 15696 24576
+ 15695 24577
+ 6539 24578
+ 6539 24579
+ 15700 24580
+ 15767 15770
+ 15702 24582
+ 15793 24583
+ 628 24584
+ 15790 24585
+ 15790 24586
+ 15768 24587
= 24588 1
+ 15700 24579
+ 6539 24590
+ 15768 24586
+ 15790 24592
= 24593 16091
= 24592 1
+ 15700 24578
+ 6539 24596
+ 15768 24585
+ 15790 24598
= 24599 16091
= 24598 1
+ 15700 24577
+ 15695 24602
+ 15768 24584
+ 628 24604
= 24605 16723
= 24604 1
+ 15700 24576
+ 15696 24608
+ 15768 24583
+ 15793 24610
= 24611 16012
= 24610 1
+ 15700 24575
+ 15697 24614
+ 15768 24582
+ 15702 24616
= 24617 17054
+ 15768 17644
+ 15767 17841
= 24619 24620
spec 17848 7506 17849
spec 24621 15704 24622
refl 24615
law 24624
subst 24618 24614 15706 24623 24625
+ 15768 17054
+ 15702 17841
= 24627 24628
spec 17848 15697 17849
spec 24629 24575 24630
subst 24613 24615 24508 24626 24631
refl 24609
law 24633
subst 24612 24608 24508 24632 24634
spec 17843 24576 17850
subst 24607 24609 24509 24635 24636
refl 24603
law 24638
subst 24606 24602 24509 24637 24639
spec 17857 24577 17858
subst 24601 24603 24510 24640 24641
refl 24597
law 24643
subst 24600 24596 24510 24642 24644
spec 17898 24578 17899
subst 24595 24597 24511 24645 24646
refl 24591
law 24648
subst 24594 24590 24511 24647 24649
spec 17898 24579 17899
subst 24589 24591 24512 24650 24651
+ 15702 24305
+ 15700 24653
+ 590 24318
+ 15768 24655
= 24656 17841
= 24655 1
+ 15702 24304
+ 6539 24659
+ 590 24317
+ 15790 24661
= 24662 16091
= 24661 1
+ 15702 24303
+ 6539 24665
+ 590 24316
+ 15790 24667
= 24668 16091
= 24667 1
+ 15702 24302
+ 15695 24671
+ 590 24315
+ 628 24673
= 24674 16723
= 24673 1
+ 15702 19570
+ 15696 24677
+ 590 19589
+ 15793 24679
= 24680 16012
= 24679 1
+ 15702 19569
+ 15697 24683
+ 590 19588
+ 15702 24685
= 24686 17054
= 24685 1
+ 15702 19568
+ 7506 24689
+ 590 19587
+ 15767 24691
= 24692 17644
= 24691 1
+ 15702 6261
+ 15701 24695
+ 590 6848
+ 618 24697
= 24698 18038
spec 18403 6261 18404
refl 24696
law 24701
subst 24699 24695 15703 24700 24702
+ 590 18038
+ 618 17058
= 24704 24705
spec 18416 15701 18417
spec 24706 6261 24707
subst 24694 24696 15704 24703 24708
refl 24690
law 24710
subst 24693 24689 15704 24709 24711
+ 590 17644
+ 15767 17058
= 24713 24714
spec 18416 7506 18417
spec 24715 19568 24716
subst 24688 24690 24575 24712 24717
refl 24684
law 24719
subst 24687 24683 24575 24718 24720
+ 590 17054
+ 15702 17058
= 24722 24723
spec 18416 15697 18417
spec 24724 19569 24725
subst 24682 24684 24576 24721 24726
refl 24678
law 24728
subst 24681 24677 24576 24727 24729
+ 590 16012
+ 15793 17058
= 24731 24732
spec 18416 15696 18417
spec 24733 19570 24734
subst 24676 24678 24577 24730 24735
refl 24672
law 24737
subst 24675 24671 24577 24736 24738
spec 18411 24302 18418
subst 24670 24672 24578 24739 24740
refl 24666
law 24742
subst 24669 24665 24578 24741 24743
spec 18458 24303 18459
subst 24664 24666 24579 24744 24745
refl 24660
law 24747
subst 24663 24659 24579 24746 24748
spec 18458 24304 18459
subst 24658 24660 24580 24749 24750
refl 24654
law 24752
subst 24657 24653 24580 24751 24753
+ 19598 1
+ 15768 17058
= 24755 24756
spec 18538 15702 18539
spec 24757 24305 24758
subst 24574 24654 24581 24754 24759
subst 24574 24581 24512 24652 24760
refl 24570
law 24762
subst 24573 24569 24512 24761 24763
+ 19599 1
+ 636 24755
= 24765 24766
spec 18568 19579 18569
spec 24767 24305 24768
subst 24507 24570 24513 24764 24769
subst 24507 24513 24445 24568 24770
refl 24503
law 24772
subst 24506 24502 24445 24771 24773
+ 19600 1
+ 15766 24765
= 24775 24776
spec 18583 19580 18584
spec 24777 24305 24778
subst 24440 24503 24446 24774 24779
subst 24440 24446 24418 24501 24780
refl 24436
law 24782
subst 24439 24435 24418 24781 24783
+ 24307 1
+ 15792 24775
= 24785 24786
spec 19359 19581 19360
spec 24787 24305 24788
subst 24416 24436 24419 24784 24789
subst 24416 24419 24394 24434 24790
refl 24412
law 24792
subst 24415 24411 24394 24791 24793
+ 24308 1
+ 15791 24785
= 24795 24796
spec 19374 24294 19375
spec 24797 24305 24798
subst 24392 24412 24395 24794 24799
subst 24392 24395 24370 24410 24800
refl 24388
law 24802
subst 24391 24387 24370 24801 24803
+ 24309 1
+ 15791 24795
= 24805 24806
spec 19374 24295 19375
spec 24807 24305 24808
subst 24368 24388 24371 24804 24809
subst 24368 24371 24346 24386 24810
refl 24364
law 24812
subst 24367 24363 24346 24811 24813
+ 24310 1
+ 625 24805
= 24815 24816
spec 19399 24296 19400
spec 24817 24305 24818
subst 24344 24364 24347 24814 24819
subst 24344 24347 16826 24362 24820
refl 24340
law 24822
subst 24343 24339 16826 24821 24823
+ 24311 1
+ 15789 24815
= 24825 24826
spec 24011 24297 24012
spec 24827 24305 24828
subst 24338 24340 16827 24824 24829
refl 24334
law 24831
subst 24337 24333 16827 24830 24832
+ 24312 1
+ 611 24825
= 24834 24835
spec 24026 24298 24027
spec 24836 24305 24837
subst 24332 24334 16828 24833 24838
refl 24328
law 24840
subst 24331 24327 16828 24839 24841
+ 24313 1
+ 611 24834
= 24843 24844
spec 24026 24299 24027
spec 24845 24305 24846
subst 24326 24328 16829 24842 24847
refl 24322
law 24849
subst 24325 24321 16829 24848 24850
+ 24314 1
+ 15788 24843
= 24852 24853
spec 24051 24300 24052
spec 24854 24305 24855
subst 24320 24322 16830 24851 24856
+ 24301 183
+ 24314 15546
= 24859 24852
= 15546 1
+ 7506 15701
+ 15696 24862
+ 6539 24863
+ 15697 6261
+ 15695 24865
+ 6539 24866
+ 24864 24867
+ 15767 618
+ 15793 24869
+ 15790 24870
+ 15702 6848
+ 628 24872
+ 15790 24873
+ 24871 24874
= 24875 1
+ 24863 24867
+ 6539 24877
+ 24870 24874
+ 15790 24879
= 24880 16091
= 24879 1
+ 15695 19570
+ 6539 24883
+ 15696 24884
+ 628 19589
+ 15790 24886
+ 15793 24887
= 24888 1
+ 15696 24883
+ 6539 24890
+ 15793 24886
+ 15790 24892
= 24893 16091
+ 15793 16723
= 24895 19339
spec 19298 15695 19299
spec 24896 19570 24897
refl 24891
law 24899
subst 24894 24890 24303 24898 24900
spec 19292 24883 19300
subst 24889 24891 24304 24901 24902
+ 24862 24867
+ 15696 24904
+ 24869 24874
+ 15793 24906
= 24907 16012
= 24906 1
+ 15695 20733
+ 6539 24910
+ 7506 24911
+ 628 20739
+ 15790 24913
+ 15767 24914
= 24915 1
+ 7506 24910
+ 6539 24917
+ 15767 24913
+ 15790 24919
= 24920 16091
= 24919 1
+ 15695 20764
+ 628 20766
= 24924 16723
refl 24923
law 24926
subst 24925 20764 19570 20773 24927
spec 17660 20733 17661
subst 24922 24923 24883 24928 24929
refl 24918
law 24931
subst 24921 24917 24883 24930 24932
spec 17701 24910 17702
subst 24916 24918 24884 24933 24934
+ 15701 24867
+ 7506 24936
+ 618 24874
+ 15767 24938
= 24939 17644
= 24938 1
+ 15701 24866
+ 6539 24942
+ 618 24873
+ 15790 24944
= 24945 16091
= 24944 1
+ 15701 24865
+ 15695 24948
+ 618 24872
+ 628 24950
= 24951 16723
+ 618 17054
+ 15702 18038
= 24953 24954
spec 18044 15697 18045
spec 24955 6261 24956
refl 24949
law 24958
subst 24952 24948 20733 24957 24959
spec 18053 24865 18054
subst 24947 24949 24910 24960 24961
refl 24943
law 24963
subst 24946 24942 24910 24962 24964
spec 18094 24866 18095
subst 24941 24943 24911 24965 24966
refl 24937
law 24968
subst 24940 24936 24911 24967 24969
+ 24869 1
+ 15767 18038
= 24971 24972
spec 18553 15701 18554
spec 24973 24867 24974
subst 24909 24937 24912 24970 24975
subst 24909 24912 24884 24935 24976
refl 24905
law 24978
subst 24908 24904 24884 24977 24979
+ 24870 1
+ 15793 24971
= 24981 24982
spec 23921 24862 23922
spec 24983 24867 24984
subst 24882 24905 24885 24980 24985
subst 24882 24885 24304 24903 24986
refl 24878
law 24988
subst 24881 24877 24304 24987 24989
+ 24871 1
+ 15790 24981
= 24991 24992
spec 23986 24863 23987
spec 24993 24867 24994
subst 24876 24878 24305 24990 24995
+ 24864 182
+ 24871 15545
= 24998 24991
= 15545 1
* 7249 120
* 7252 118
= 25002 1
* 178 120
* 7248 120
+ 25004 25005
* 277 118
* 7251 118
+ 25007 25008
= 25009 1
+ 6539 25005
+ 15790 25008
= 25012 16091
= 25008 1
* 179 120
* 177 120
+ 25015 25016
* 276 118
+ 9515 25018
= 25019 1
+ 15695 25016
+ 628 25018
= 25022 16723
= 25018 1
* 175 120
+ 25025 7280
* 275 118
+ 20488 25027
= 25028 1
+ 15697 7280
+ 15702 25027
= 25031 17054
spec 7289 120 7290
refl 25030
law 25034
subst 25032 7280 6261 25033 25035
+ 1 25027
= 25028 25037
spec 7299 120 7300
refl 25026
law 25040
subst 25038 25025 15697 25039 25041
subst 25029 25030 24865 25036 25042
spec 7308 120 7315
subst 25024 25026 24865 25043 25044
refl 25021
law 25046
subst 25023 25016 24865 25045 25047
+ 1 25018
= 25019 25049
spec 7333 120 7334
refl 25017
law 25052
subst 25050 25015 15695 25051 25053
subst 25020 25021 24866 25048 25054
spec 7343 120 7351
subst 25014 25017 24866 25055 25056
refl 25011
law 25058
subst 25013 25005 24866 25057 25059
+ 1 25008
= 25009 25061
= 25007 1
* 1 234
* 5 301
= 25065 50
refl 25064
law 25067
subst 25066 234 233 3616 25068
spec 7370 120 7371
subst 25063 25064 6539 25069 25070
refl 25006
law 25072
subst 25062 25004 6539 25071 25073
subst 25010 25011 24867 25060 25074
spec 7380 120 7388
subst 25003 25006 24867 25075 25076
= 15545 178
refl 182
law 25079
subst 25078 181 7249 7471 25080
subst 25000 25001 24867 25077 25081
refl 24997
law 25083
subst 24999 182 24867 25082 25084
+ 1 15545
= 15546 25086
= 15544 1
* 6978 118
* 6982 150
= 25090 1
* 171 118
* 6977 118
+ 25092 25093
* 170 150
* 6981 150
+ 25095 25096
= 25097 1
+ 6539 25093
+ 15790 25096
= 25100 16091
= 25096 1
* 6976 118
+ 20380 25103
* 271 150
* 6980 150
+ 25105 25106
= 25107 1
+ 15696 25103
+ 15793 25106
= 25110 16012
= 25106 1
* 168 118
* 167 118
+ 25113 25114
* 159 150
+ 25116 21047
= 25117 1
+ 7506 25114
+ 15767 21047
= 25120 17644
spec 7019 118 7020
refl 25119
law 25123
subst 25121 25114 15701 25122 25124
+ 1 21047
= 25117 25126
spec 7036 118 7037
refl 25115
law 25129
subst 25127 25113 7506 25128 25130
subst 25118 25119 24862 25125 25131
spec 7046 118 7054
subst 25112 25115 24862 25132 25133
refl 25109
law 25135
subst 25111 25103 24862 25134 25136
+ 1 25106
= 25107 25138
spec 7073 118 7074
refl 25104
law 25141
subst 25139 20380 15696 25140 25142
subst 25108 25109 24863 25137 25143
spec 7083 118 7091
subst 25102 25104 24863 25144 25145
refl 25099
law 25147
subst 25101 25093 24863 25146 25148
+ 1 25096
= 25097 25150
spec 7114 118 7115
refl 25094
law 25153
subst 25151 25092 6539 25152 25154
subst 25098 25099 24864 25149 25155
spec 7124 118 7131
subst 25091 25094 24864 25156 25157
= 15544 3613
refl 174
law 25160
subst 25159 173 6978 7237 25161
subst 25088 25089 24864 25158 25162
refl 183
law 25164
subst 25087 174 24864 25163 25165
subst 24861 24997 24868 25085 25166
subst 24861 24868 24305 24996 25167
refl 24858
law 25169
subst 24860 183 24305 25168 25170
+ 1 15546
= 15547 25172
= 15543 1
+ 15699 15702
+ 15693 25175
+ 15692 25176
+ 15687 25177
+ 15684 25178
+ 15698 15700
+ 15692 25180
+ 15689 25181
+ 15684 25182
+ 15683 25183
+ 25179 25184
+ 636 590
+ 15792 25186
+ 15791 25187
+ 15789 25188
+ 611 25189
+ 15766 15768
+ 15791 25191
+ 625 25192
+ 611 25193
+ 15788 25194
+ 25190 25195
= 25196 1
+ 15683 24299
+ 15684 25198
+ 611 15846
+ 15788 15853
= 25200 25201
spec 21437 15683 21438
spec 25202 24299 25203
+ 25178 25184
+ 15684 25205
+ 25189 25195
+ 611 25207
= 25208 15853
= 25207 1
+ 15684 24297
+ 15683 25211
+ 15687 25212
+ 611 24310
+ 15788 25214
+ 15789 25215
= 25216 1
+ 15687 25211
+ 15683 25218
+ 15789 25214
+ 15788 25220
= 25221 15846
+ 15789 15853
+ 611 16006
= 25223 25224
spec 21492 15684 21493
spec 25225 24297 25226
refl 25219
law 25228
subst 25222 25218 24299 25227 25229
+ 15789 15846
+ 15788 16006
= 25231 25232
spec 21492 15683 21493
spec 25233 25211 25234
subst 25217 25219 25198 25230 25235
+ 25177 25184
+ 15687 25237
+ 25188 25195
+ 15789 25239
= 25240 16006
= 25239 1
+ 15689 24295
+ 15684 25243
+ 15683 25244
+ 15692 25245
+ 625 24308
+ 611 25247
+ 15788 25248
+ 15791 25249
= 25250 1
+ 15692 25244
+ 15683 25252
+ 15791 25248
+ 15788 25254
= 25255 15846
= 25254 1
+ 15692 25243
+ 15684 25258
+ 15791 25247
+ 611 25260
= 25261 15853
+ 15791 16201
+ 625 16542
= 25263 25264
spec 18935 15689 18936
spec 25265 24295 25266
refl 25259
law 25268
subst 25262 25258 24297 25267 25269
spec 18958 25243 18959
subst 25257 25259 25211 25270 25271
refl 25253
law 25273
subst 25256 25252 25211 25272 25274
spec 18972 25244 18973
subst 25251 25253 25212 25275 25276
+ 25176 25184
+ 15692 25278
+ 25187 25195
+ 15791 25280
= 25281 16542
= 25280 1
+ 15692 19581
+ 15689 25284
+ 15684 25285
+ 15683 25286
+ 15693 25287
+ 15791 19600
+ 625 25289
+ 611 25290
+ 15788 25291
+ 15792 25292
= 25293 1
+ 15693 25286
+ 15683 25295
+ 15792 25291
+ 15788 25297
= 25298 15846
= 25297 1
+ 15693 25285
+ 15684 25301
+ 15792 25290
+ 611 25303
= 25304 15853
= 25303 1
+ 15693 25284
+ 15689 25307
+ 15792 25289
+ 625 25309
= 25310 16201
+ 15792 16542
+ 15791 16550
= 25312 25313
spec 19110 15692 19111
spec 25314 19581 25315
refl 25308
law 25317
subst 25311 25307 24295 25316 25318
+ 15792 16201
+ 625 16550
= 25320 25321
spec 19110 15689 19111
spec 25322 25284 25323
subst 25306 25308 25243 25319 25324
refl 25302
law 25326
subst 25305 25301 25243 25325 25327
spec 19133 25285 19134
subst 25300 25302 25244 25328 25329
refl 25296
law 25331
subst 25299 25295 25244 25330 25332
spec 19147 25286 19148
subst 25294 25296 25245 25333 25334
+ 25175 25184
+ 15693 25336
+ 25186 25195
+ 15792 25338
= 25339 16550
= 25338 1
+ 15698 19579
+ 15692 25342
+ 15689 25343
+ 15684 25344
+ 15683 25345
+ 15699 25346
+ 15766 19598
+ 15791 25348
+ 625 25349
+ 611 25350
+ 15788 25351
+ 636 25352
= 25353 1
+ 15699 25345
+ 15683 25355
+ 636 25351
+ 15788 25357
= 25358 15846
= 25357 1
+ 15699 25344
+ 15684 25361
+ 636 25350
+ 611 25363
= 25364 15853
= 25363 1
+ 15699 25343
+ 15689 25367
+ 636 25349
+ 625 25369
= 25370 16201
= 25369 1
+ 15699 25342
+ 15692 25373
+ 636 25348
+ 15791 25375
= 25376 16542
+ 636 17251
+ 15766 17448
= 25378 25379
spec 17454 15698 17455
spec 25380 19579 25381
refl 25374
law 25383
subst 25377 25373 19581 25382 25384
spec 17481 25342 17482
subst 25372 25374 25284 25385 25386
refl 25368
law 25388
subst 25371 25367 25284 25387 25389
spec 17495 25343 17496
subst 25366 25368 25285 25390 25391
refl 25362
law 25393
subst 25365 25361 25285 25392 25394
spec 17527 25344 17528
subst 25360 25362 25286 25395 25396
refl 25356
law 25398
subst 25359 25355 25286 25397 25399
spec 17541 25345 17542
subst 25354 25356 25287 25400 25401
+ 15702 25184
+ 15699 25403
+ 590 25195
+ 636 25405
= 25406 17448
= 25405 1
+ 15702 25183
+ 15683 25409
+ 590 25194
+ 15788 25411
= 25412 15846
= 25411 1
+ 15702 25182
+ 15684 25415
+ 590 25193
+ 611 25417
= 25418 15853
= 25417 1
+ 15702 25181
+ 15689 25421
+ 590 25192
+ 625 25423
= 25424 16201
= 25423 1
+ 15702 25180
+ 15692 25427
+ 590 25191
+ 15791 25429
= 25430 16542
= 25429 1
+ 15698 20307
+ 15766 20309
= 25434 17251
refl 25433
law 25436
subst 25435 20307 19579 20312 25437
+ 590 17251
= 25439 20344
spec 18416 15698 18417
spec 25440 15700 25441
subst 25432 25433 25342 25438 25442
refl 25428
law 25444
subst 25431 25427 25342 25443 25445
spec 18435 25180 18436
subst 25426 25428 25343 25446 25447
refl 25422
law 25449
subst 25425 25421 25343 25448 25450
spec 18449 25181 18450
subst 25420 25422 25344 25451 25452
refl 25416
law 25454
subst 25419 25415 25344 25453 25455
spec 18481 25182 18482
subst 25414 25416 25345 25456 25457
refl 25410
law 25459
subst 25413 25409 25345 25458 25460
spec 18495 25183 18496
subst 25408 25410 25346 25461 25462
refl 25404
law 25464
subst 25407 25403 25346 25463 25465
+ 25186 1
= 25467 20317
spec 18568 15702 18569
spec 25468 25184 25469
subst 25341 25404 25347 25466 25470
subst 25341 25347 25287 25402 25471
refl 25337
law 25473
subst 25340 25336 25287 25472 25474
+ 25187 1
+ 15792 25467
= 25476 25477
spec 19359 25175 19360
spec 25478 25184 25479
subst 25283 25337 25288 25475 25480
subst 25283 25288 25245 25335 25481
refl 25279
law 25483
subst 25282 25278 25245 25482 25484
+ 25188 1
+ 15791 25476
= 25486 25487
spec 19374 25176 19375
spec 25488 25184 25489
subst 25242 25279 25246 25485 25490
subst 25242 25246 25212 25277 25491
refl 25238
law 25493
subst 25241 25237 25212 25492 25494
+ 25189 1
+ 15789 25486
= 25496 25497
spec 24011 25177 24012
spec 25498 25184 25499
subst 25210 25238 25213 25495 25500
subst 25210 25213 25198 25236 25501
refl 25206
law 25503
subst 25209 25205 25198 25502 25504
+ 25190 1
+ 611 25496
= 25506 25507
spec 24026 25178 24027
spec 25508 25184 25509
subst 25197 25206 25199 25505 25510
subst 25197 25199 24301 25204 25511
+ 25179 165
+ 25190 15542
= 25514 25506
= 15542 1
* 9461 81
* 9469 79
= 25518 1
* 9456 81
* 9460 81
+ 25520 25521
* 9463 79
* 9468 79
+ 25523 25524
= 25525 1
+ 15683 25521
+ 15788 25524
= 25528 15846
= 25524 1
* 6608 81
* 9459 81
+ 25531 25532
* 9464 79
* 9467 79
+ 25534 25535
= 25536 1
+ 15684 25532
+ 611 25535
= 25539 15853
= 25535 1
* 9457 81
* 9458 81
+ 25542 25543
* 9465 79
* 9466 79
+ 25545 25546
= 25547 1
+ 15689 25543
+ 625 25546
= 25550 16201
= 25546 1
* 8805 81
* 160 81
+ 25553 25554
* 9050 79
* 263 79
+ 25556 25557
= 25558 1
+ 15692 25554
+ 15791 25557
= 25561 16542
= 25557 1
* 158 81
* 159 81
+ 25564 25565
* 261 79
* 262 79
+ 25567 25568
= 25569 1
+ 15698 25565
+ 15766 25568
= 25572 17251
= 25568 1
* 82 7100
* 81 7102
= 25576 99
refl 25575
law 25578
subst 25577 7100 275 7108 25579
spec 9526 81 9527
subst 25574 25575 15700 25580 25581
refl 25571
law 25583
subst 25573 25565 15700 25582 25584
+ 1 25568
= 25569 25586
= 25567 1
* 17 7063
* 82 3385
= 25590 101
refl 25589
law 25592
subst 25591 7063 262 7067 25593
spec 9535 81 9536
subst 25588 25589 15698 25594 25595
refl 25566
law 25597
subst 25587 25564 15698 25596 25598
subst 25570 25571 25180 25585 25599
spec 9544 81 9551
subst 25563 25566 25180 25600 25601
refl 25560
law 25603
subst 25562 25554 25180 25602 25604
+ 1 25557
= 25558 25606
= 25556 1
* 5 21117
* 17 21119
= 25610 61
refl 25609
law 25612
subst 25611 21117 620 21147 25613
spec 9569 81 9570
subst 25608 25609 15692 25614 25615
refl 25555
law 25617
subst 25607 25553 15692 25616 25618
subst 25559 25560 25181 25605 25619
spec 9579 81 9588
subst 25552 25555 25181 25620 25621
refl 25549
law 25623
subst 25551 25543 25181 25622 25624
+ 1 25546
= 25547 25626
= 25545 1
* 5 4031
* 17 3503
= 25630 61
refl 25629
law 25632
subst 25631 4031 614 21169 25633
spec 9608 81 9609
subst 25628 25629 15689 25634 25635
refl 25544
law 25637
subst 25627 25542 15689 25636 25638
subst 25548 25549 25182 25625 25639
spec 9618 81 9627
subst 25541 25544 25182 25640 25641
refl 25538
law 25643
subst 25540 25532 25182 25642 25644
+ 1 25535
= 25536 25646
= 25534 1
* 1 21038
* 5 21040
= 25650 50
refl 25649
law 25652
subst 25651 21038 618 21076 25653
spec 9647 81 9648
subst 25648 25649 15684 25654 25655
refl 25533
law 25657
subst 25647 25531 15684 25656 25658
subst 25537 25538 25183 25645 25659
spec 9657 81 9666
subst 25530 25533 25183 25660 25661
refl 25527
law 25663
subst 25529 25521 25183 25662 25664
+ 1 25524
= 25525 25666
= 25523 1
* 1 3552
* 5 21095
= 25670 50
refl 25669
law 25672
subst 25671 3552 616 21099 25673
spec 9686 81 9687
subst 25668 25669 15683 25674 25675
refl 25522
law 25677
subst 25667 25520 15683 25676 25678
subst 25526 25527 25184 25665 25679
spec 9696 81 9705
subst 25519 25522 25184 25680 25681
= 15542 147
refl 165
law 25684
subst 25683 164 9461 10073 25685
subst 25516 25517 25184 25682 25686
refl 25513
law 25688
subst 25515 165 25184 25687 25689
+ 1 15542
= 15543 25691
= 15541 1
* 8803 79
* 8812 120
= 25695 1
* 8797 79
* 8802 79
+ 25697 25698
* 8811 120
+ 14934 25700
= 25701 1
+ 15684 25698
+ 611 25700
= 25704 15853
= 25700 1
* 8798 79
* 8801 79
+ 25707 25708
* 8806 120
* 8810 120
+ 25710 25711
= 25712 1
+ 15687 25708
+ 15789 25711
= 25715 16006
= 25711 1
* 8799 79
* 8800 79
+ 25718 25719
* 8807 120
* 8809 120
+ 25721 25722
= 25723 1
+ 15692 25719
+ 15791 25722
= 25726 16542
= 25722 1
* 7504 79
* 335 79
+ 25729 25730
* 8808 120
* 411 120
+ 25732 25733
= 25734 1
+ 15693 25730
+ 15792 25733
= 25737 16550
= 25733 1
* 143 79
+ 25740 20998
+ 8860 7806
= 25742 1
+ 15699 20998
+ 636 7806
= 25745 17448
= 7806 1
= 7800 99
refl 21019
law 25749
subst 25748 7102 354 7364 25750
spec 8876 79 8877
subst 25747 21019 15702 25751 25752
refl 25744
law 25754
subst 25746 20998 15702 25753 25755
+ 1 7806
= 25742 25757
= 8860 1
* 17 294
= 8869 101
refl 25760
law 25762
subst 25761 294 293 7327 25763
spec 8887 79 8888
subst 25759 25760 15699 25764 25765
refl 25741
law 25767
subst 25758 25740 15699 25766 25768
subst 25743 25744 25175 25756 25769
spec 8896 79 8903
subst 25739 25741 25175 25770 25771
refl 25736
law 25773
subst 25738 25730 25175 25772 25774
+ 1 25733
= 25734 25776
= 25732 1
* 5 3998
* 17 21324
= 25780 61
refl 25779
law 25782
subst 25781 3998 622 21328 25783
spec 8923 79 8924
subst 25778 25779 15693 25784 25785
refl 25731
law 25787
subst 25777 25729 15693 25786 25788
subst 25735 25736 25176 25775 25789
spec 8933 79 8942
subst 25728 25731 25176 25790 25791
refl 25725
law 25793
subst 25727 25719 25176 25792 25794
+ 1 25722
= 25723 25796
= 25721 1
* 5 3939
* 17 21347
= 25800 61
refl 25799
law 25802
subst 25801 3939 620 21351 25803
spec 8962 79 8963
subst 25798 25799 15692 25804 25805
refl 25720
law 25807
subst 25797 25718 15692 25806 25808
subst 25724 25725 25177 25795 25809
spec 8972 79 8981
subst 25717 25720 25177 25810 25811
refl 25714
law 25813
subst 25716 25708 25177 25812 25814
+ 1 25711
= 25712 25816
= 25710 1
* 1 3503
* 5 21279
= 25820 50
refl 25819
law 25822
subst 25821 3503 624 21283 25823
spec 9001 79 9002
subst 25818 25819 15687 25824 25825
refl 25709
law 25827
subst 25817 25707 15687 25826 25828
subst 25713 25714 25178 25815 25829
spec 9011 79 9020
subst 25706 25709 25178 25830 25831
refl 25703
law 25833
subst 25705 25698 25178 25832 25834
+ 1 25700
= 25701 25836
= 14934 1
* 1 3398
= 14979 50
refl 25839
law 25841
subst 25840 3398 618 21305 25842
spec 9039 79 9040
subst 25838 25839 15684 25843 25844
refl 25699
law 25846
subst 25837 25697 15684 25845 25847
subst 25702 25703 25179 25835 25848
spec 9049 79 9058
subst 25696 25699 25179 25849 25850
= 15541 171
refl 157
law 25853
subst 25852 156 8803 9445 25854
subst 25693 25694 25179 25851 25855
refl 166
law 25857
subst 25692 157 25179 25856 25858
subst 25174 25513 25185 25690 25859
subst 25174 25185 24301 25512 25860
refl 184
law 25862
subst 25173 166 24301 25861 25863
subst 24293 24858 24306 25171 25864
subst 24293 24306 16830 24857 25865
refl 15538
law 25867
subst 24292 184 16830 25866 25868
subst 15681 24057 21395 24290 25869
subst 15681 21395 15733 24056 25870
subst 15681 15733 15539 21383 25871
mp 15540 15680 25872
* 5 45
* 1 0
+ 25874 25875
+ 25876 1
* 5 0
+ 46 25878
+ 25879 5
= 25877 25880
+ 15531 25879
+ 15535 25876
= 25882 25883
+ 25874 15236
+ 15561 25885
+ 15239 25878
+ 15550 25887
= 25886 25888
+ 25887 1
+ 25885 17
= 25890 25891
imp 25892 15566
imp 25889 25893
+ 15592 15241
+ 15581 15237
= 25895 25896
+ 15237 1
+ 15241 5
= 25898 25899
imp 25900 15597
imp 25897 25901
all 25902
+ 15621 17
* 82 457
* 81 465
+ 25905 25906
+ 25907 15251
= 25904 25908
= 15254 18
+ 25907 5
= 15624 25911
imp 25910 25912
imp 25909 25913
all 25914
all 25915
* 79 15293
* 81 15301
+ 25917 25918
+ 25919 17
* 81 15293
* 79 15301
+ 25921 25922
+ 25923 82
= 25920 25924
+ 25919 1
+ 25923 5
= 25926 25927
imp 86 25928
imp 25925 25929
all 25930
all 25931
all 25932
* 120 15323
* 79 15331
+ 25934 25935
+ 25936 17
= 25937 83
+ 25936 1
= 25939 88
imp 86 25940
imp 25938 25941
all 25942
all 25943
all 25944
all 25945
spec 96 15531 218
spec 25946 15535 25947
spec 25933 25876 25948
spec 25916 25879 25949
spec 25903 5 25950
spec 25894 1 25951
+ 5 17
= 18 25953
+ 25874 61
+ 15561 25955
+ 15239 50
+ 15550 25957
= 25956 25958
imp 15360 25959
imp 25954 25960
+ 15592 102
+ 15581 108
= 25962 25963
imp 15373 25964
imp 15355 25965
all 25966
* 82 17
+ 15619 25968
+ 107 99
+ 25969 25970
* 81 17
+ 25905 25972
+ 104 101
+ 25973 25974
= 25971 25975
imp 15383 25976
imp 15357 25977
all 25978
all 25979
* 79 82
+ 25981 25972
+ 25982 106
* 81 82
+ 25984 15384
+ 25985 100
= 25983 25986
imp 86 25987
imp 15370 25988
all 25989
all 25990
all 25991
+ 120 81
= 25993 15380
+ 127 15384
+ 104 3459
+ 25995 25996
+ 25981 124
+ 3402 99
+ 25998 25999
= 25997 26000
imp 86 26001
imp 25994 26002
all 26003
all 26004
all 26005
all 26006
= 15409 121
+ 7604 124
+ 26009 106
+ 127 7655
+ 26011 100
= 26010 26012
imp 86 26013
imp 26008 26014
all 26015
all 26016
all 26017
all 26018
all 26019
all 26020
spec 140 5 218
spec 26021 1 26022
spec 138 5 26023
spec 26007 1 26024
spec 25992 231 26025
spec 25980 239 26026
spec 25967 45 26027
spec 25961 0 26028
+ 1 17
= 25 26030
spec 15 5 218
spec 26031 1 26032
mp 14 26029 26033
mp 15352 26034 218
mp 25884 25952 26035
+ 25887 5
= 26037 1
= 1 25891
= 25891 26030
= 25885 1
+ 1 0
add0 1
law 26043
+ 1 25878
+ 5 15236
= 26046 8
mul0 5
law 26048
refl 26045
law 26050
subst 26047 25878 0 26049 26051
+ 1 15236
= 25885 26053
spec 47 1 218
refl 25879
law 26056
subst 26054 46 1 26055 26057
subst 26041 26045 26042 26052 26058
subst 26041 26042 1 26044 26059
refl 25880
law 26061
subst 26040 25879 1 26060 26062
subst 26039 25880 13 26063 26062
= 26037 13
= 25887 1
+ 5 0
add0 5
law 26068
+ 5 25875
+ 17 25878
= 26071 25
mul0 1
law 26073
refl 26070
law 26075
subst 26072 25875 0 26074 26076
= 25887 26045
spec 47 5 218
refl 25876
law 26080
subst 26078 25874 5 26079 26081
subst 26066 26070 26067 26077 26082
subst 26066 26067 5 26069 26083
refl 25877
law 26085
subst 26065 25876 5 26084 26086
subst 26038 8 13 26033 26087
subst 26038 13 25880 26064 26088
mp 25881 26036 26089
mp 15537 25873 26090
mp 194 15528 26091
intro 26092
intro 26093
gen 26094
gen 26095
gen 26096
gen 26097
gen 26098
gen 26099
gen 26100
gen 26101
gen 26102
gen 26103
intro 26104
+ 125 25985
+ 129 25982
= 26106 26107
+ 3410 123
+ 227 127
+ 26109 26110
+ 7063 7604
+ 7100 25981
+ 26112 26113
= 26111 26114
+ 26113 1
+ 124 98
+ 26110 26117
= 26116 26118
+ 26109 1
+ 26112 26117
= 26120 26121
imp 26119 26122
imp 26115 26123
+ 3412 3410
+ 294 7063
+ 26125 26126
+ 3385 3543
+ 7102 7100
+ 26128 26129
= 26127 26130
+ 26129 1
+ 26126 5
= 26132 26133
+ 26125 1
+ 26128 5
= 26135 26136
imp 26134 26137
imp 26131 26138
all 26139
+ 3493 3412
+ 26141 17
+ 3387 3545
+ 7361 7102
+ 26143 26144
= 26142 26145
+ 26144 1
= 26147 18
+ 26141 1
+ 26143 5
= 26149 26150
imp 26148 26151
imp 26146 26152
all 26153
all 26154
* 332 118
+ 26156 3493
+ 26157 17
* 332 120
+ 6499 26159
+ 26160 82
= 26158 26161
+ 26157 1
+ 26160 5
= 26163 26164
imp 86 26165
imp 26162 26166
all 26167
all 26168
all 26169
* 408 150
+ 26171 26156
+ 26172 17
= 26173 83
+ 26172 1
= 26175 88
imp 86 26176
imp 26174 26177
all 26178
all 26179
all 26180
all 26181
spec 96 125 218
spec 26182 129 26183
spec 26170 25982 26184
spec 26155 25985 26185
spec 26140 100 26186
spec 26124 106 26187
= 15426 15396
+ 3410 7105
+ 227 3459
+ 26190 26191
+ 7063 3612
+ 7100 105
+ 26193 26194
= 26192 26195
imp 26189 26196
+ 145 120
+ 150 118
= 26198 26199
+ 6535 3612
+ 26201 15399
+ 7760 3390
+ 26203 15401
= 26202 26204
imp 26200 26205
all 26206
+ 253 17
+ 145 150
= 26208 26209
+ 3423 3390
+ 60 3612
+ 26211 26212
+ 6535 3449
+ 7760 61
+ 26214 26215
= 26213 26216
imp 26210 26217
all 26218
all 26219
+ 332 17
+ 253 82
= 26221 26222
+ 3525 3449
+ 26224 102
+ 3423 3583
+ 26226 108
= 26225 26227
imp 26223 26228
all 26229
all 26230
all 26231
+ 408 17
= 26233 83
* 408 5
+ 26235 99
+ 26236 102
* 408 1
+ 104 26238
+ 26239 108
= 26237 26240
imp 26234 26241
all 26242
all 26243
all 26244
all 26245
spec 116 118 218
spec 26246 120 26247
spec 26232 79 26248
spec 26220 81 26249
spec 26207 82 26250
spec 26197 17 26251
mp 122 26252 218
mp 26108 26188 26253
+ 176 175
+ 26255 106
+ 6976 100
= 26256 26257
+ 25982 6976
+ 25985 26255
= 26259 26260
+ 26113 6980
+ 275 176
+ 26110 26263
= 26262 26264
+ 26263 1
+ 6980 26117
= 26266 26267
imp 26268 26119
imp 26265 26269
+ 262 293
+ 26129 26271
+ 354 275
+ 26126 26273
= 26272 26274
+ 26273 1
+ 26271 5
= 26276 26277
imp 26278 26134
imp 26275 26279
all 26280
+ 26144 17
+ 234 3385
+ 430 354
+ 26283 26284
= 26282 26285
+ 26284 1
= 26287 18
+ 26283 5
= 26147 26289
imp 26288 26290
imp 26286 26291
all 26292
all 26293
+ 6578 7361
+ 26295 17
+ 301 3387
+ 26297 82
= 26296 26298
+ 26295 1
+ 26297 5
= 26300 26301
imp 86 26302
imp 26299 26303
all 26304
all 26305
all 26306
+ 6580 6578
+ 26308 17
= 26309 83
+ 26308 1
= 26311 88
imp 86 26312
imp 26310 26313
all 26314
all 26315
all 26316
all 26317
spec 96 25982 218
spec 26318 25985 26319
spec 26307 26255 26320
spec 26294 6976 26321
spec 26281 100 26322
spec 26270 106 26323
= 26262 1
+ 167 176
+ 168 26326
+ 175 26327
= 1 26264
= 26264 1
+ 6976 177
+ 6980 276
= 26332 1
+ 175 26326
+ 168 26334
+ 159 7408
+ 176 7156
= 26336 26337
spec 7163 175 7164
spec 26338 26326 26339
+ 167 177
+ 168 26341
+ 226 276
+ 159 26343
= 26344 7156
+ 226 7408
+ 176 7187
= 26346 26347
spec 7201 175 7202
spec 26348 176 26349
refl 26342
law 26351
subst 26345 26341 26334 26350 26352
spec 7211 177 7216
subst 26333 26342 26335 26353 26354
subst 26333 26335 26328 26340 26355
+ 6976 26255
+ 6980 26263
= 26358 7209
spec 7440 175 7441
refl 26357
law 26361
subst 26359 26255 177 26360 26362
+ 1 26263
= 26264 26364
= 26110 1
+ 167 15384
+ 226 127
= 26368 7187
spec 3460 17 3461
refl 26367
law 26371
subst 26369 15384 168 26370 26372
+ 1 127
= 26110 26374
= 105 147
spec 57 81 218
spec 26376 82 26377
refl 25985
law 26379
subst 26375 25984 167 26378 26380
subst 26366 26367 169 26373 26381
subst 26366 169 6976 7232 26382
refl 26260
law 26384
subst 26365 25985 6976 26383 26385
subst 26330 26357 26331 26363 26386
subst 26330 26331 26328 26356 26387
subst 26329 26260 26328 26388 26385
+ 177 6976
+ 276 6980
= 26391 1
+ 176 6976
+ 175 26393
+ 275 6980
+ 176 26395
= 26396 7408
= 26395 1
+ 176 167
+ 168 26399
+ 275 226
+ 159 26401
= 26402 7156
spec 7440 167 7441
refl 26400
law 26405
subst 26403 26399 26326 26404 26406
+ 275 7156
+ 159 7412
= 26408 26409
spec 7453 168 7454
spec 26410 167 26411
subst 26398 26400 26327 26407 26412
refl 26394
law 26414
subst 26397 26393 26327 26413 26415
spec 7463 6976 7468
subst 26392 26394 26328 26416 26417
+ 1 6980
= 26262 26419
= 26113 1
+ 176 25972
+ 275 25981
= 26423 7412
spec 26376 17 26377
refl 26422
law 26426
subst 26424 25972 175 26425 26427
+ 1 25981
= 26113 26429
spec 3460 82 3461
refl 25982
law 26432
subst 26430 25981 176 26431 26433
subst 26421 26422 26255 26428 26434
subst 26421 26255 177 26360 26435
refl 26259
law 26437
subst 26420 25982 177 26436 26438
subst 26325 26390 26328 26418 26439
subst 26325 26328 26260 26389 26440
mp 26261 26324 26441
+ 152 151
+ 26443 106
+ 9347 100
= 26444 26445
+ 26255 9347
+ 6976 26443
= 26447 26448
+ 26263 9349
+ 143 152
+ 6980 26451
= 26450 26452
+ 26451 1
+ 9349 26117
= 26454 26455
imp 26456 26268
imp 26453 26457
+ 26273 160
+ 26271 144
= 26459 26460
+ 144 1
+ 160 5
= 26462 26463
imp 26464 26278
imp 26461 26465
all 26466
+ 26284 17
+ 341 233
+ 26469 252
= 26468 26470
+ 252 1
= 26472 18
+ 26469 5
= 26287 26474
imp 26473 26475
imp 26471 26476
all 26477
all 26478
+ 503 430
+ 26480 17
+ 417 300
+ 26482 82
= 26481 26483
+ 26480 1
+ 26482 5
= 26485 26486
imp 86 26487
imp 26484 26488
all 26489
all 26490
all 26491
+ 559 503
+ 26493 17
= 26494 83
+ 26493 1
= 26496 88
imp 86 26497
imp 26495 26498
all 26499
all 26500
all 26501
all 26502
spec 96 26255 218
spec 26503 6976 26504
spec 26492 26443 26505
spec 26479 9347 26506
spec 26467 100 26507
spec 26458 106 26508
= 88 15353
+ 275 101
+ 179 61
+ 26511 26512
+ 159 99
+ 143 50
+ 26514 26515
= 26513 26516
imp 26510 26517
+ 120 17
= 26519 15368
+ 60 99
+ 15389 26521
+ 104 61
+ 15386 26523
= 26522 26524
imp 26520 26525
all 26526
all 26527
+ 118 17
+ 120 82
= 26529 26530
+ 15401 102
+ 15399 108
= 26532 26533
imp 26531 26534
all 26535
all 26536
all 26537
+ 150 17
= 26539 83
+ 15416 102
+ 15413 108
= 26541 26542
imp 26540 26543
all 26544
all 26545
all 26546
all 26547
spec 116 82 218
spec 26548 17 26549
spec 26538 5 26550
spec 26528 1 26551
spec 112 79 26552
spec 26518 81 26553
mp 86 26554 218
mp 26449 26509 26555
+ 15384 3402
+ 26451 26557
= 26558 1
+ 146 152
+ 147 26560
+ 151 26561
= 1 26455
= 26455 1
+ 9347 153
+ 9349 256
= 26566 1
+ 151 26560
+ 147 26568
+ 179 9334
+ 152 9413
= 26570 26571
+ 158 8
+ 5 7406
= 26573 26574
all 26575
spec 34 147 218
spec 26576 151 26577
spec 26572 26560 26578
+ 146 153
+ 147 26580
+ 168 256
+ 179 26582
= 26583 9413
+ 168 9334
+ 152 9421
= 26585 26586
+ 159 8
+ 5 7156
= 26588 26589
all 26590
spec 34 146 218
spec 26591 151 26592
spec 26587 152 26593
refl 26581
law 26595
subst 26584 26580 26568 26594 26596
+ 9349 1
+ 179 9421
= 26598 26599
+ 158 5
+ 26601 1
= 26602 26573
all 26603
spec 23 147 218
spec 26604 146 26605
spec 26600 153 26606
subst 26567 26581 26569 26597 26607
subst 26567 26569 26562 26579 26608
= 26455 26598
= 26117 1
+ 143 1
+ 1 143
= 26612 26613
spec 15 152 218
spec 26614 151 26615
+ 152 99
+ 143 98
= 26618 26612
spec 26376 1 26377
refl 26617
law 26621
subst 26619 99 151 26620 26622
+ 1 98
= 26117 26624
spec 3460 5 3461
refl 100
law 26627
subst 26625 98 152 26626 26628
subst 26611 26617 26443 26623 26629
subst 26611 26443 153 26616 26630
refl 26445
law 26632
subst 26610 100 153 26631 26633
subst 26564 26565 26562 26609 26634
subst 26563 26445 26562 26635 26633
+ 153 9347
+ 256 9349
= 26638 1
+ 152 9347
+ 151 26640
+ 143 9349
+ 152 26642
= 26643 9334
= 26642 1
+ 152 146
+ 147 26646
+ 143 168
+ 179 26648
= 26649 9413
spec 26614 146 26615
refl 26647
law 26652
subst 26650 26646 26560 26651 26653
+ 143 9413
+ 179 26612
= 26655 26656
+ 142 8
+ 5 9105
= 26658 26659
all 26660
spec 34 152 218
spec 26661 147 26662
spec 26657 146 26663
subst 26645 26647 26561 26654 26664
refl 26641
law 26666
subst 26644 26640 26561 26665 26667
+ 256 1
+ 152 26612
= 26669 26670
+ 143 5
+ 26672 1
+ 143 8
= 26673 26674
all 26675
spec 23 151 218
spec 26676 152 26677
spec 26671 9347 26678
subst 26639 26641 26562 26668 26679
+ 153 106
+ 256 26557
= 26682 26669
= 26557 1
+ 146 105
+ 168 3402
= 26686 9421
spec 3460 1 3461
refl 26685
law 26689
subst 26687 105 147 26688 26690
+ 1 3402
= 26557 26692
spec 26376 5 26377
refl 106
law 26695
subst 26693 104 146 26694 26696
subst 26684 26685 148 26691 26697
subst 26684 148 9347 9425 26698
refl 26681
law 26700
subst 26683 106 9347 26699 26701
+ 1 26557
= 26558 26703
refl 26444
law 26705
subst 26704 26443 153 26616 26706
subst 26559 26681 26637 26702 26707
subst 26559 26637 26562 26680 26708
subst 26559 26562 26445 26636 26709
mp 26446 26556 26710
mp 26258 26442 26711
mp 25987 26254 26712
intro 26713
intro 26714
gen 26715
gen 26716
gen 26717
gen 26718
gen 26719
gen 26720
gen 26721
gen 26722
mp 141 26105 26723
intro 26724
+ 25968 104
+ 26117 26726
= 26727 1
* 80 5
* 83 1
+ 26729 26730
* 26530 17
* 15368 5
+ 26732 26733
= 26734 1
* 83 5
+ 26736 26730
* 15368 17
+ 26738 26733
= 26739 1
* 80 1
+ 26736 26741
* 26530 5
+ 26738 26743
= 26744 1
* 1 17
* 5 82
+ 26747 146
+ 147 26748
+ 26746 26749
+ 25972 107
+ 26557 26751
= 1 26752
= 26752 1
+ 26746 26747
+ 9347 26755
+ 26747 175
+ 9349 26757
= 26758 1
+ 26746 26748
+ 147 26760
+ 26747 1
+ 179 26762
+ 26747 9413
= 26763 26764
spec 26576 26746 26577
spec 26765 26748 26766
+ 146 26755
+ 147 26768
+ 168 26757
+ 179 26770
= 26771 9413
= 26770 1
+ 146 26747
+ 26746 26774
+ 168 175
+ 26747 26776
= 26777 26762
spec 9423 26747 9424
refl 26775
law 26780
subst 26778 26774 26748 26779 26781
+ 168 26762
+ 26747 9421
= 26783 26784
spec 26591 26746 26592
spec 26785 26747 26786
subst 26773 26775 26760 26782 26787
refl 26769
law 26789
subst 26772 26768 26760 26788 26790
spec 26600 26755 26606
subst 26759 26769 26761 26791 26792
subst 26759 26761 26750 26767 26793
+ 9347 108
+ 9349 26751
= 26796 26598
= 26751 1
+ 26747 26746
+ 175 1
+ 1 175
= 26800 26801
spec 15 26747 218
spec 26802 26746 26803
+ 26747 61
+ 175 107
= 26806 26800
* 1 82
= 101 26808
spec 57 17 218
spec 26809 1 26810
refl 26805
law 26812
subst 26807 61 26746 26811 26813
+ 1 107
= 26751 26815
= 99 151
spec 57 82 218
spec 26817 5 26818
refl 108
law 26820
subst 26816 107 26747 26819 26821
subst 26798 26805 26799 26814 26822
subst 26798 26799 26755 26804 26823
refl 26795
law 26825
subst 26797 108 26755 26824 26826
+ 1 26751
= 26752 26828
refl 109
law 26830
subst 26829 106 9347 26699 26831
subst 26754 26795 26756 26827 26832
subst 26754 26756 26750 26794 26833
subst 26753 109 26750 26834 26831
+ 26746 147
+ 26748 26836
+ 175 168
+ 26747 179
+ 26838 26839
= 26840 1
+ 26746 9347
+ 26747 26842
+ 26747 9349
+ 175 26844
= 26845 1
+ 26747 9347
+ 26746 26847
+ 175 9349
+ 26747 26849
= 26850 26762
+ 175 9413
+ 179 26800
= 26852 26853
+ 176 8
+ 5 7408
= 26855 26856
all 26857
spec 34 26747 218
spec 26858 147 26859
spec 26854 146 26860
refl 26848
law 26862
subst 26851 26847 26749 26861 26863
+ 175 26762
+ 26747 26800
= 26865 26866
spec 26858 26746 26859
spec 26867 9347 26868
subst 26846 26848 26750 26864 26869
+ 146 26836
+ 26747 26871
+ 168 26839
+ 175 26873
= 26874 26800
= 26873 1
+ 26746 148
+ 26747 254
= 26878 26762
refl 26877
law 26880
subst 26879 148 9347 9425 26881
spec 26785 147 26786
subst 26876 26877 26842 26882 26883
refl 26872
law 26885
subst 26875 26871 26842 26884 26886
+ 26838 1
+ 175 9421
= 26888 26889
+ 176 5
+ 26891 1
= 26892 26855
all 26893
spec 23 26747 218
spec 26894 146 26895
spec 26890 26836 26896
subst 26841 26872 26843 26887 26897
subst 26841 26843 26750 26870 26898
+ 26748 26741
+ 26838 26743
= 26901 26888
= 26743 1
+ 17 79
* 26904 1
+ 82 120
* 26906 5
= 26907 1
+ 61 105
+ 107 3402
= 26910 1
+ 26746 105
+ 26747 3402
= 26913 26762
refl 26912
law 26915
subst 26914 105 147 26688 26916
= 26910 26692
refl 26909
law 26919
subst 26918 61 26746 26811 26920
subst 26911 26912 26836 26917 26921
* 26906 1
+ 101 3459
= 26923 26924
* 88 1
+ 99 50
= 26926 26927
all 26928
spec 71 17 218
spec 26929 79 26930
spec 26925 1 26931
subst 26908 26909 26836 26922 26932
= 26743 55
+ 120 1
+ 1 120
= 26935 26936
spec 15 79 218
spec 26937 17 26938
refl 26741
law 26940
subst 26934 80 26904 26939 26941
subst 26903 26905 26836 26933 26942
refl 26900
law 26944
subst 26902 26741 26836 26943 26945
+ 1 26743
= 26744 26947
= 26738 1
* 15356 5
* 15369 17
= 26951 1
+ 107 104
+ 25972 15384
= 26954 1
+ 26747 104
+ 175 15384
= 26957 26800
refl 26956
law 26959
subst 26958 104 146 26694 26960
+ 1 15384
= 26954 26962
refl 26953
law 26964
subst 26963 107 26747 26819 26965
subst 26955 26956 26748 26961 26966
* 15369 1
+ 99 105
= 26968 26969
+ 79 5
* 26971 1
+ 105 50
= 26972 26973
all 26974
spec 71 82 218
spec 26975 81 26976
spec 26970 5 26977
subst 26952 26953 26748 26967 26978
= 26738 26746
+ 1 79
= 87 26981
spec 15 81 218
spec 26982 82 26983
refl 26736
law 26985
subst 26980 83 15356 26984 26986
subst 26949 26950 26748 26979 26987
refl 26742
law 26989
subst 26948 26736 26748 26988 26990
subst 26745 26900 26837 26946 26991
subst 26745 26837 26750 26899 26992
subst 26745 26750 109 26835 26993
+ 26738 55
= 26739 26995
= 1 26530
refl 80
law 26998
subst 26997 80 83 218 26999
refl 26737
law 27001
subst 26996 83 80 27000 27002
subst 26740 26742 109 26994 27003
+ 26746 26733
= 26734 27005
refl 26731
law 27007
subst 27006 80 83 218 27008
subst 26735 26737 109 27004 27009
* 5 17
+ 27011 152
+ 151 27012
+ 26808 27013
= 1 26734
+ 26808 151
+ 27012 27016
* 17 82
+ 27018 143
+ 27019 26560
= 27020 1
+ 26808 153
+ 27011 27022
+ 146 256
+ 27018 27024
= 27025 1
+ 27011 153
+ 26808 27027
+ 27018 256
+ 146 27029
+ 146 1
= 27030 27031
+ 27018 9334
+ 27018 1
+ 152 27034
= 27033 27035
+ 167 8
+ 167 1
+ 5 27038
= 27037 27039
all 27040
spec 34 27011 218
spec 27041 151 27042
spec 27036 152 27043
refl 27028
law 27045
subst 27032 27027 27013 27044 27046
+ 27018 27031
+ 146 27034
= 27048 27049
spec 27041 26808 27042
spec 27050 153 27051
subst 27026 27028 27014 27047 27052
+ 152 27016
+ 27011 27054
+ 143 26560
+ 27018 27056
= 27057 27034
= 27056 1
+ 26808 26443
+ 146 26451
= 27061 27031
refl 27060
law 27063
subst 27062 26443 153 26616 27064
+ 143 27031
+ 146 26612
= 27066 27067
spec 26661 26808 26662
spec 27068 151 27069
subst 27059 27060 27022 27065 27070
refl 27055
law 27072
subst 27058 27054 27022 27071 27073
+ 27019 1
+ 27018 26612
= 27075 27076
+ 167 5
+ 27078 1
= 27079 27037
all 27080
spec 23 27011 218
spec 27081 152 27082
spec 27077 27016 27083
subst 27021 27055 27023 27074 27084
subst 27021 27023 27014 27053 27085
+ 27012 26730
+ 27019 26733
= 27088 27075
= 26733 1
* 15356 1
* 15369 5
= 27092 1
+ 101 99
+ 104 98
= 27095 1
+ 26808 99
+ 146 98
= 27098 27031
refl 27097
law 27100
subst 27099 99 151 26620 27101
= 27095 26624
spec 26817 1 26818
refl 27094
law 27105
subst 27103 101 26808 27104 27106
subst 27096 27097 27016 27102 27107
spec 26970 1 26977
subst 27093 27094 27016 27108 27109
= 26733 55
refl 26730
law 27112
subst 27111 83 15356 26984 27113
subst 27090 27091 27016 27110 27114
refl 27087
law 27116
subst 27089 26730 27016 27115 27117
+ 1 26733
= 26734 27119
= 26732 1
* 26904 5
* 26906 17
= 27123 1
+ 60 98
+ 25968 124
= 27126 1
+ 27011 98
+ 27018 124
= 27129 27034
refl 27128
law 27131
subst 27130 98 152 26626 27132
+ 1 124
= 27126 27134
spec 26809 5 26810
refl 27125
law 27137
subst 27135 60 27011 27136 27138
subst 27127 27128 27012 27133 27139
spec 26925 5 26931
subst 27124 27125 27012 27140 27141
= 26732 26746
refl 26729
law 27144
subst 27143 80 26904 26939 27145
subst 27121 27122 27012 27142 27146
subst 27120 26729 27012 27147 27008
subst 26735 27087 27017 27118 27148
subst 26735 27017 27014 27086 27149
subst 27015 26731 27014 27150 27008
+ 26808 27011
+ 153 27152
+ 146 27018
+ 256 27154
= 27155 1
+ 26808 27012
+ 151 27157
+ 152 27031
+ 146 9334
= 27159 27160
+ 5 26612
= 26674 27162
all 27163
spec 34 151 218
spec 27164 26808 27165
spec 27161 27012 27166
+ 152 27152
+ 151 27168
+ 143 27154
+ 152 27170
= 27171 9334
= 27170 1
+ 152 27011
+ 26808 27174
+ 143 27018
+ 146 27176
= 27177 27031
spec 26614 27011 26615
refl 27175
law 27180
subst 27178 27174 27012 27179 27181
spec 27068 27011 27069
subst 27173 27175 27157 27182 27183
refl 27169
law 27185
subst 27172 27168 27157 27184 27186
spec 26671 27152 26678
subst 27156 27169 27158 27187 27188
subst 27156 27158 27014 27167 27189
+ 153 102
+ 256 26726
= 27192 26669
= 26726 1
+ 27011 26808
+ 1 27018
= 27034 27196
spec 15 27011 218
spec 27197 26808 27198
+ 27011 101
+ 27018 104
= 27201 27034
refl 27200
law 27203
subst 27202 101 26808 27104 27204
+ 1 104
= 26726 27206
refl 102
law 27208
subst 27207 60 27011 27136 27209
subst 27194 27200 27195 27205 27210
subst 27194 27195 27152 27199 27211
refl 27191
law 27213
subst 27193 102 27152 27212 27214
+ 1 26726
= 26727 27216
refl 103
law 27218
subst 27217 100 153 26631 27219
subst 26728 27191 27153 27215 27220
subst 26728 27153 27014 27190 27221
subst 26728 27014 26731 27151 27222
subst 26728 26731 109 27010 27223
intro 27224
gen 27225
gen 27226
gen 27227
gen 27228
gen 27229
gen 27230
mp 117 26725 27231
intro 27232
+ 87 15353
+ 88 15353
= 27234 27235
+ 120 5
+ 27237 1
+ 80 1
= 27238 27239
= 27237 80
imp 27240 27241
+ 26529 1
= 27243 8
= 26529 5
imp 27244 27245
all 27246
spec 40 87 218
spec 27247 88 27248
spec 27242 15353 27249
mp 27236 27250 218
intro 27251
+ 27237 83
= 27253 1
+ 80 85
+ 26530 88
= 27256 1
+ 83 18
+ 15368 15353
= 27259 1
+ 17 15356
+ 5 27261
+ 80 83
= 1 27263
= 27263 1
+ 5 81
+ 27266 15354
+ 26904 15356
= 27268 1
+ 81 15354
+ 5 27270
+ 79 15356
+ 17 27272
= 27273 25
= 27272 1
+ 17 83
+ 82 15368
= 27277 85
refl 27276
law 27279
subst 27278 83 15356 26984 27280
+ 79 85
+ 82 87
= 27282 27283
+ 120 8
+ 5 26935
= 27285 27286
all 27287
spec 34 81 218
spec 27288 17 27289
spec 27284 82 27290
subst 27275 27276 27261 27281 27291
refl 27271
law 27293
subst 27274 27270 27261 27292 27294
+ 26904 1
+ 17 87
= 27296 27297
+ 82 5
+ 27299 1
+ 82 8
= 27300 27301
all 27302
spec 23 5 218
spec 27303 81 27304
spec 27298 15354 27305
subst 27269 27271 27262 27295 27306
+ 27266 15353
+ 26904 83
= 27309 27296
refl 27308
law 27311
subst 27310 15353 15354 15467 27312
+ 1 83
= 27263 27314
spec 26982 5 26983
refl 27235
law 27317
subst 27315 88 27266 27316 27318
subst 27265 27308 27267 27313 27319
subst 27265 27267 27262 27307 27320
subst 27264 27235 27262 27321 27318
+ 15356 25953
+ 15369 15354
= 27324 1
+ 17 81
+ 5 27326
+ 82 27327
+ 82 79
+ 17 27329
+ 81 27330
= 27331 1
+ 82 27326
+ 5 27333
+ 81 27329
+ 17 27335
= 27336 25
+ 81 85
+ 82 15463
= 27338 27339
+ 79 8
+ 5 87
= 27341 27342
all 27343
spec 34 82 218
spec 27344 17 27345
spec 27340 81 27346
refl 27334
law 27348
subst 27337 27333 27261 27347 27349
+ 81 25
+ 17 15463
= 27351 27352
spec 27344 5 27345
spec 27353 27326 27354
subst 27332 27334 27262 27350 27355
+ 81 25953
+ 82 27357
+ 79 15354
+ 81 27359
= 27360 15463
= 27359 1
+ 81 17
+ 5 27363
+ 79 82
+ 17 27365
= 27366 25
spec 26982 17 26983
refl 27364
law 27369
subst 27367 27363 27326 27368 27370
+ 79 25
= 27372 27297
spec 27288 5 27289
spec 27373 17 27374
subst 27362 27364 27327 27371 27375
refl 27358
law 27377
subst 27361 27357 27327 27376 27378
+ 15369 1
+ 81 87
= 27380 27381
+ 26971 1
= 27383 27341
all 27384
spec 23 82 218
spec 27385 81 27386
spec 27382 25953 27387
subst 27325 27358 27328 27379 27388
subst 27325 27328 27262 27356 27389
+ 15356 18
+ 15369 15353
= 27392 27380
= 85 15499
spec 15 17 218
spec 27394 5 27395
refl 27391
law 27397
subst 27393 18 25953 27396 27398
+ 1 15353
= 27259 27400
refl 27258
law 27402
subst 27401 83 15356 26984 27403
subst 27260 27391 27323 27399 27404
subst 27260 27323 27262 27390 27405
subst 27260 27262 27235 27322 27406
+ 1 88
= 27408 27259
+ 15368 1
= 27410 27259
= 1 88
refl 85
law 27413
subst 27412 85 18 218 27414
subst 27411 18 85 27415 27403
subst 27409 83 80 27000 27416
subst 27257 27258 27235 27407 27417
+ 1 27330
= 1 27256
+ 26904 15499
+ 26906 27266
= 27422 1
+ 1 27329
+ 17 27424
+ 5 85
= 27301 27426
+ 81 8
+ 5 15463
= 27428 27429
all 27430
spec 34 17 218
spec 27431 1 27432
spec 27427 27329 27433
+ 79 15499
+ 17 27435
+ 120 27266
+ 82 27437
= 27438 85
= 27437 1
+ 1 27365
+ 5 25993
= 27442 8
spec 26937 82 26938
refl 27441
law 27445
subst 27443 27365 27329 27444 27446
+ 118 8
+ 118 1
+ 5 27449
= 27448 27450
all 27451
spec 34 79 218
spec 27452 1 27453
spec 27287 82 27454
subst 27440 27441 27424 27447 27455
refl 27436
law 27457
subst 27439 27435 27424 27456 27458
+ 26906 1
+ 82 26935
= 27460 27461
+ 88 1
= 27463 27428
all 27464
spec 23 17 218
spec 27465 79 27466
spec 27462 15499 27467
subst 27423 27436 27425 27459 27468
subst 27423 27425 27419 27434 27469
+ 26904 85
+ 26906 88
= 27472 27460
spec 15465 1 15466
refl 27471
law 27475
subst 27473 85 15499 27474 27476
= 27256 27408
refl 27255
law 27479
subst 27478 80 26904 26939 27480
subst 27257 27471 27421 27477 27481
subst 27257 27421 27419 27470 27482
subst 27420 27255 27419 27483 27480
+ 26981 15354
+ 5 120
+ 27486 15356
= 27487 1
+ 1 27359
+ 120 15356
+ 5 27490
= 27491 8
= 27490 1
+ 82 25993
= 27494 85
refl 27366
law 27496
subst 27495 27365 27329 27444 27497
+ 120 85
= 27499 27461
spec 27452 17 27453
spec 27500 82 27501
subst 27493 27366 27330 27498 27502
refl 27489
law 27504
subst 27492 27359 27330 27503 27505
+ 27486 1
= 27507 27286
spec 23 1 218
spec 22 79 27509
spec 27508 15354 27510
subst 27488 27489 27419 27506 27511
+ 26981 15353
+ 27486 83
= 27514 27507
refl 27513
law 27516
subst 27515 15353 15354 15467 27517
= 27253 27314
spec 26937 1 26938
refl 27234
law 27521
subst 27519 87 26981 27520 27522
subst 27254 27513 27485 27518 27523
subst 27254 27485 27419 27512 27524
subst 27254 27419 27255 27484 27525
subst 27254 27255 27235 27418 27526
mp 27236 27252 27527
intro 27528
intro 27529
gen 27530
gen 27531
gen 27532
gen 27533
gen 27534
gen 27535
mp 97 27233 27536
intro 27537
s 1
* 60 27539
* 5 27539
* 17 27541
= 27540 27542
imp 75 27543
all 27544
* 50 0
* 5 25875
= 27546 27547
ind 75
* 60 0
= 27550 1
= 0 1
= 15236 61
= 1 25878
refl 25875
law 27555
subst 27554 25875 0 26074 27556
refl 25878
law 27558
subst 27553 0 25875 27557 27559
= 1 15236
subst 27561 25878 0 26049 27559
subst 27552 25878 27547 27560 27562
mul0 50
law 27564
subst 27551 0 27547 27563 27565
mp 27548 27549 27566
* 25968 6
= 27568 1
+ 73 60
* 25968 5
+ 27571 25968
= 27572 1
+ 74 60
* 82 60
+ 27575 25968
= 27576 1
+ 50 5
* 17 27578
+ 60 17
* 82 27580
= 27581 101
* 17 6
= 1 27583
mulS 5 1
law 27585
refl 27541
law 27587
subst 27584 27541 27578 27586 27588
refl 27579
law 27590
subst 27582 27578 27541 27589 27591
= 1 27581
+ 60 1
* 82 27594
+ 27575 101
= 27595 27596
spec 3142 50 3143
spec 27597 5 27598
subst 27593 27579 27574 27599 27591
subst 27577 27579 27542 27592 27600
+ 1 25968
= 27572 27602
refl 27570
law 27604
subst 27603 73 74 218 27605
subst 27573 27574 27542 27601 27606
mulS 60 1
law 27608
subst 27569 27570 27542 27607 27609
intro 27610
gen 27611
mp 27545 27567 27612
gen 27613
gen 27614
mp 78 27538 27615
intro 27616
* 15353 5
= 27618 1
* 1 18
* 5 15353
= 27621 1
+ 26746 55
+ 26747 27011
= 27624 1
+ 61 55
+ 107 27011
+ 107 1
= 27627 27628
spec 57 1 218
spec 56 5 27630
refl 27626
law 27632
subst 27629 55 50 27631 27633
+ 1 27011
= 27624 27635
spec 56 17 27630
refl 27623
law 27638
subst 27636 26746 61 27637 27639
subst 27625 27626 68 27634 27640
* 5 85
+ 26747 50
= 27642 27643
spec 64 17 19438
spec 27644 5 27645
subst 27622 27623 68 27641 27646
* 15353 1
* 1 15353
= 27648 27649
spec 57 18 218
spec 27650 1 27651
subst 27619 27620 68 27647 27652
gen 27653
gen 27654
gen 27655
mp 72 27617 27656
intro 27657
+ 5 27539
* 17 27659
* 17 27539
+ 60 27661
= 27660 27662
imp 63 27663
all 27664
* 5 26042
+ 50 25878
= 27666 27667
ind 63
* 17 26067
= 27670 1
= 60 1
+ 50 0
+ 60 0
= 27674 27594
refl 27673
law 27676
subst 27675 0 25878 27562 27677
= 1 27674
add0 50
law 27680
subst 27679 27673 50 27681 27677
subst 27672 27673 27667 27678 27682
= 27670 61
refl 27666
law 27685
subst 27684 26042 1 26044 27686
subst 27671 50 27667 27683 27687
mp 27668 27669 27688
+ 17 6
* 82 27690
= 27691 1
* 17 9
s 18
* 82 27694
= 27695 1
+ 59 17
* 82 18
+ 27698 82
= 27699 1
+ 62 17
+ 25968 107
+ 27702 82
= 27703 1
+ 61 17
+ 60 27705
+ 107 82
+ 25968 27707
+ 25968 1
= 27708 27709
* 82 6
= 1 27711
mulS 17 1
law 27713
refl 27661
law 27715
subst 27712 27661 27705 27714 27716
refl 27706
law 27718
subst 27710 27705 27661 27717 27719
+ 27702 1
+ 25968 27628
= 27721 27722
+ 25984 5
+ 27724 1
+ 25984 8
= 27725 27726
all 27727
spec 23 60 218
spec 27728 61 27729
spec 27723 17 27730
subst 27704 27706 27662 27720 27731
= 27699 15499
refl 27697
law 27734
subst 27733 59 62 218 27735
subst 27700 27701 27662 27732 27736
mulS 17 8
law 27738
subst 27696 27697 27662 27737 27739
= 27691 101
addS 5 1
law 27742
refl 27660
law 27744
subst 27741 27659 9 27743 27745
subst 27692 27693 27662 27740 27746
intro 27747
gen 27748
mp 27665 27689 27749
gen 27750
gen 27751
mp 66 27658 27752
intro 27753
* 27539 5
= 27541 27755
imp 56 27756
all 27757
= 25875 42
ind 56
= 25878 1
* 0 5
= 1 27762
spec 43 1 218
refl 42
law 27765
subst 27763 42 0 27764 27766
subst 27761 0 42 27767 26074
mp 27759 27760 27768
= 27583 1
= 27580 1
+ 55 5
* 6 17
= 1 27773
spec 53 1 218
spec 52 5 27775
refl 27755
law 27777
subst 27774 27755 27772 27776 27778
= 27580 26030
refl 27578
law 27781
subst 27780 50 55 218 27782
subst 27771 27772 27755 27779 27783
subst 27770 27578 27755 27784 27586
intro 27785
gen 27786
mp 27758 27769 27787
gen 27788
mp 58 27754 27789
intro 27790
* 6 27539
+ 27541 27539
= 27792 27793
imp 52 27794
all 27795
* 27539 0
+ 25875 0
= 27797 27798
ind 52
* 6 0
= 27801 1
+ 25878 0
= 1 27803
add0 25875
law 27805
refl 27798
law 27807
subst 27804 27798 25875 27806 27808
subst 27552 25875 27798 27809 27557
mul0 27539
law 27811
subst 27802 0 27798 27810 27812
mp 27799 27800 27813
s 17
* 27815 6
= 27816 1
+ 49 6
* 27815 5
+ 27819 27815
= 27820 1
+ 51 6
+ 60 5
+ 27823 27815
= 27824 1
+ 51 5
s 27826
+ 27823 17
s 27828
= 27829 1
+ 27578 1
s 27831
+ 27580 5
s 27833
= 27834 1
+ 27578 27539
+ 27580 6
+ 1 6
= 27837 27838
refl 27836
law 27840
subst 27839 27578 27541 27589 27841
= 1 27837
addS 27578 1
law 27844
subst 27843 27836 27832 27845 27841
subst 27835 27836 27793 27842 27846
= 27829 27539
+ 27823 1
+ 27594 5
= 27849 27850
+ 25968 5
+ 27852 1
+ 27709 5
= 27853 27854
all 27855
spec 29 50 218
spec 27856 1 27857
spec 27851 5 27858
refl 27827
law 27860
subst 27848 27826 27831 27859 27861
subst 27830 27832 27793 27847 27862
addS 51 5
law 27864
subst 27825 27827 27793 27863 27865
+ 1 27815
= 27820 27867
refl 27818
law 27869
subst 27868 49 51 218 27870
subst 27821 27822 27793 27866 27871
mulS 6 1
law 27873
subst 27817 27818 27793 27872 27874
intro 27875
gen 27876
mp 27796 27814 27877
gen 27878
mp 54 27791 27879
intro 27880
= 25874 1
+ 25875 1
+ 25878 5
= 27884 1
spec 3 1 218
= 27884 13
refl 27883
law 27888
subst 27887 25875 0 26074 27889
subst 27885 2 1 27886 27890
mulS 1 0
law 27892
subst 27882 27883 1 27891 27893
gen 27894
mp 48 27881 27895
intro 27896
* 0 27539
= 27898 0
imp 43 27899
all 27900
* 0 0
= 27902 0
ind 43
mul0 0
law 27905
mp 27903 27904 27906
* 0 6
= 27908 1
+ 42 0
+ 27762 0
= 27911 1
add0 42
law 27913
subst 27912 42 0 218 27914
mulS 0 1
law 27916
subst 27909 27910 0 27915 27917
intro 27918
gen 27919
mp 27901 27907 27920
mp 44 27897 27921
intro 27922
+ 17 27539
= 27924 27659
imp 27925 37
imp 38 27926
all 27927
= 26067 26042
= 5 1
imp 27929 27930
ind 38
= 17 1
= 15476 1
subst 27934 26042 1 26044 218
= 1 15476
refl 26067
law 27937
subst 27936 26067 5 26069 27938
subst 27933 26067 1 27935 27939
intro 27940
mp 27931 27932 27941
s 25
= 27943 9
inj 25 8
law 27945
s 27299
= 27947 1
+ 82 6
= 27949 1
subst 27950 27659 9 27743 218
= 1 27949
addS 17 1
law 27953
refl 27924
law 27955
subst 27952 27924 27943 27954 27956
subst 27948 27924 9 27951 27957
mp 27944 27946 27958
mp 36 218 27959
intro 27960
intro 27961
gen 27962
mp 27928 27942 27963
gen 27964
gen 27965
mp 41 27923 27966
intro 27967
+ 82 18
= 27969 1
+ 15353 5
= 27971 1
+ 25953 1
+ 15354 1
+ 17 85
= 27974 27975
spec 27303 17 27304
spec 27976 1 27977
= 27971 13
refl 19
law 27980
subst 27979 18 25953 27396 27981
subst 27972 27973 31 27978 27982
= 1 27971
+ 15353 1
+ 82 25
= 27985 27986
spec 27465 5 27466
spec 27987 1 27988
subst 27984 19 20 27989 27981
subst 27970 19 31 27983 27990
gen 27991
gen 27992
gen 27993
mp 35 27968 27994
intro 27995
+ 17 13
+ 27299 17
= 1 27998
spec 27465 1 27466
spec 27302 5 28000
refl 26
law 28002
subst 27999 26 27997 28001 28003
= 27969 85
refl 20
law 28006
subst 28005 8 13 26033 28007
subst 27970 27997 26 28004 28008
subst 27972 20 26 28009 27989
gen 28010
gen 28011
gen 28012
mp 30 27996 28013
intro 28014
+ 18 27539
+ 17 27659
= 28016 28017
imp 21 28018
all 28019
+ 8 0
+ 5 26042
= 28021 28022
ind 21
+ 18 0
= 28025 1
= 18 25
= 1 26067
refl 26042
law 28029
subst 28028 26042 1 26044 28030
refl 8
law 28032
subst 28027 1 26042 28031 28033
add0 8
law 28035
subst 28026 8 28022 28034 28036
mp 28023 28024 28037
+ 15353 6
= 28039 1
s 19
s 27971
= 28042 1
s 20
s 27969
= 28045 1
+ 17 9
+ 82 27694
= 28048 85
= 1 27690
refl 27659
law 28051
subst 28050 27659 9 27743 28052
refl 28047
law 28054
subst 28049 9 27659 28053 28055
= 1 28048
addS 17 8
law 28058
subst 28057 28047 28044 28059 28055
subst 28046 28047 28017 28056 28060
= 28042 27539
refl 28041
law 28063
subst 28062 19 20 218 28064
subst 28043 28044 28017 28061 28065
addS 18 1
law 28067
subst 28040 28041 28017 28066 28068
intro 28069
gen 28070
mp 28020 28038 28071
gen 28072
gen 28073
mp 24 28015 28074
intro 28075
+ 27539 5
= 27659 28077
imp 14 28078
all 28079
= 26042 2
ind 14
= 26067 1
+ 0 5
= 1 28084
refl 2
law 28086
subst 28085 2 1 27886 28087
subst 28083 1 2 28088 26044
mp 28081 28082 28089
= 27690 1
= 27694 1
s 13
+ 6 17
= 1 28094
spec 11 1 218
spec 10 5 28096
refl 28077
law 28098
subst 28095 28077 28093 28097 28099
= 27694 27539
refl 9
law 28102
subst 28101 8 13 218 28103
subst 28092 28093 28077 28100 28104
subst 28091 9 28077 28105 27743
intro 28106
gen 28107
mp 28080 28090 28108
gen 28109
mp 16 28076 28110
intro 28111
+ 6 27539
s 27659
= 28113 28114
imp 10 28115
all 28116
+ 27539 0
s 26042
= 28118 28119
ind 10
+ 6 0
= 28122 1
= 6 27539
refl 27539
law 28125
subst 28124 1 26042 28031 28126
add0 27539
law 28128
subst 28123 27539 28119 28127 28129
mp 28120 28121 28130
+ 27815 6
= 28132 1
s 7
+ 27815 5
s 28135
= 28136 1
s 9
s 27694
= 28139 27539
refl 28138
law 28141
subst 28140 9 27659 28053 28142
= 28136 27539
refl 28134
law 28145
subst 28144 7 9 218 28146
subst 28137 28138 28114 28143 28147
addS 6 1
law 28149
subst 28133 28134 28114 28148 28150
intro 28151
gen 28152
mp 28117 28131 28153
gen 28154
mp 12 28112 28155
intro 28156
+ 0 27539
= 28158 27539
imp 3 28159
all 28160
+ 0 0
= 28162 0
ind 3
add0 0
law 28165
mp 28163 28164 28166
+ 0 6
= 28168 1
s 2
s 28084
= 28171 27539
refl 28170
law 28173
subst 28172 2 1 218 28174
addS 0 1
law 28176
subst 28169 28170 27539 28175 28177
intro 28178
gen 28179
mp 28161 28167 28180
mp 4 28157 28181"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → ((((((((((n6 * n2) + (n7 * n3)) + ((n0 * ((n8 * n5) + (n9 * n4))) + (n1 * ((n9 * n5) + (n8 * n4))))) * n2) + ((((n7 * n2) + (n6 * n3)) + ((n1 * ((n8 * n5) + (n9 * n4))) + (n0 * ((n9 * n5) + (n8 * n4))))) * n3)) + ((n0 * (((((n6 * n5) + (n7 * n4)) + ((n8 * n2) + (n9 * n3))) * n4) + ((((n7 * n5) + (n6 * n4)) + ((n9 * n2) + (n8 * n3))) * n5))) + (n1 * (((((n7 * n5) + (n6 * n4)) + ((n9 * n2) + (n8 * n3))) * n4) + ((((n6 * n5) + (n7 * n4)) + ((n8 * n2) + (n9 * n3))) * n5))))) + n7) = (((((((n7 * n2) + (n6 * n3)) + ((n1 * ((n8 * n5) + (n9 * n4))) + (n0 * ((n9 * n5) + (n8 * n4))))) * n2) + ((((n6 * n2) + (n7 * n3)) + ((n0 * ((n8 * n5) + (n9 * n4))) + (n1 * ((n9 * n5) + (n8 * n4))))) * n3)) + ((n1 * (((((n6 * n5) + (n7 * n4)) + ((n8 * n2) + (n9 * n3))) * n4) + ((((n7 * n5) + (n6 * n4)) + ((n9 * n2) + (n8 * n3))) * n5))) + (n0 * (((((n7 * n5) + (n6 * n4)) + ((n9 * n2) + (n8 * n3))) * n4) + ((((n6 * n5) + (n7 * n4)) + ((n8 * n2) + (n9 * n3))) * n5))))) + n6)) → (((((((((n6 * n2) + (n7 * n3)) + ((n0 * ((n8 * n5) + (n9 * n4))) + (n1 * ((n9 * n5) + (n8 * n4))))) * n4) + ((((n7 * n2) + (n6 * n3)) + ((n1 * ((n8 * n5) + (n9 * n4))) + (n0 * ((n9 * n5) + (n8 * n4))))) * n5)) + (((((n6 * n5) + (n7 * n4)) + ((n8 * n2) + (n9 * n3))) * n2) + ((((n7 * n5) + (n6 * n4)) + ((n9 * n2) + (n8 * n3))) * n3))) + n9) = (((((((n7 * n2) + (n6 * n3)) + ((n1 * ((n8 * n5) + (n9 * n4))) + (n0 * ((n9 * n5) + (n8 * n4))))) * n4) + ((((n6 * n2) + (n7 * n3)) + ((n0 * ((n8 * n5) + (n9 * n4))) + (n1 * ((n9 * n5) + (n8 * n4))))) * n5)) + (((((n7 * n5) + (n6 * n4)) + ((n9 * n2) + (n8 * n3))) * n2) + ((((n6 * n5) + (n7 * n4)) + ((n8 * n2) + (n9 * n3))) * n3))) + n8)) → False)) → False)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((((((n6 * n2) + (n7 * n3)) + ((n0 * ((n8 * n5) + (n9 * n4))) + (n1 * ((n9 * n5) + (n8 * n4))))) * n2) + ((((n7 * n2) + (n6 * n3)) + ((n1 * ((n8 * n5) + (n9 * n4))) + (n0 * ((n9 * n5) + (n8 * n4))))) * n3)) + ((n0 * (((((n6 * n5) + (n7 * n4)) + ((n8 * n2) + (n9 * n3))) * n4) + ((((n7 * n5) + (n6 * n4)) + ((n9 * n2) + (n8 * n3))) * n5))) + (n1 * (((((n7 * n5) + (n6 * n4)) + ((n9 * n2) + (n8 * n3))) * n4) + ((((n6 * n5) + (n7 * n4)) + ((n8 * n2) + (n9 * n3))) * n5))))) + n7) = (((((((n7 * n2) + (n6 * n3)) + ((n1 * ((n8 * n5) + (n9 * n4))) + (n0 * ((n9 * n5) + (n8 * n4))))) * n2) + ((((n6 * n2) + (n7 * n3)) + ((n0 * ((n8 * n5) + (n9 * n4))) + (n1 * ((n9 * n5) + (n8 * n4))))) * n3)) + ((n1 * (((((n6 * n5) + (n7 * n4)) + ((n8 * n2) + (n9 * n3))) * n4) + ((((n7 * n5) + (n6 * n4)) + ((n9 * n2) + (n8 * n3))) * n5))) + (n0 * (((((n7 * n5) + (n6 * n4)) + ((n9 * n2) + (n8 * n3))) * n4) + ((((n6 * n5) + (n7 * n4)) + ((n8 * n2) + (n9 * n3))) * n5))))) + n6)) ∧ ((((((((n6 * n2) + (n7 * n3)) + ((n0 * ((n8 * n5) + (n9 * n4))) + (n1 * ((n9 * n5) + (n8 * n4))))) * n4) + ((((n7 * n2) + (n6 * n3)) + ((n1 * ((n8 * n5) + (n9 * n4))) + (n0 * ((n9 * n5) + (n8 * n4))))) * n5)) + (((((n6 * n5) + (n7 * n4)) + ((n8 * n2) + (n9 * n3))) * n2) + ((((n7 * n5) + (n6 * n4)) + ((n9 * n2) + (n8 * n3))) * n3))) + n9) = (((((((n7 * n2) + (n6 * n3)) + ((n1 * ((n8 * n5) + (n9 * n4))) + (n0 * ((n9 * n5) + (n8 * n4))))) * n4) + ((((n6 * n2) + (n7 * n3)) + ((n0 * ((n8 * n5) + (n9 * n4))) + (n1 * ((n9 * n5) + (n8 * n4))))) * n5)) + (((((n7 * n5) + (n6 * n4)) + ((n9 * n2) + (n8 * n3))) * n2) + ((((n6 * n5) + (n7 * n4)) + ((n8 * n2) + (n9 * n3))) * n3))) + n8)))))))))))))) :=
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
