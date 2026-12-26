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
  peanis_table% "v n9
v n8
* 0 1
z
= 2 3
v n7
v n6
* 5 6
= 7 3
v n5
v n4
* 9 10
= 11 3
* 5 5
* 6 6
+ 13 14
* 9 9
* 10 10
+ 16 17
* 1 18
* 10 9
+ 20 11
* 0 21
+ 19 22
+ 15 23
+ 24 3
* 6 5
+ 26 7
* 0 18
* 1 21
+ 28 29
+ 27 30
s 3
+ 31 32
= 25 33
+ 32 5
s 35
v n0
+ 36 37
= 38 1
bot
imp 39 40
all 41
imp 42 40
s 9
+ 44 37
= 45 6
imp 46 40
all 47
imp 48 40
v n3
v n2
* 50 51
= 52 3
v n1
* 54 37
= 55 3
* 50 50
* 51 51
+ 57 58
v n12
* 54 54
* 37 37
+ 61 62
* 60 63
v n13
* 37 54
+ 66 55
* 65 67
+ 64 68
+ 59 69
+ 70 3
* 51 50
+ 72 52
* 65 63
* 60 67
+ 74 75
+ 73 76
+ 77 32
= 71 78
+ 32 50
s 80
+ 81 37
= 82 10
imp 83 40
all 84
imp 85 40
v n11
+ 60 87
+ 88 37
+ 10 50
= 89 90
imp 91 40
all 92
imp 93 40
imp 86 94
imp 79 95
imp 56 96
imp 53 97
all 98
all 99
all 100
all 101
imp 102 40
imp 49 103
imp 104 40
imp 105 40
imp 43 106
imp 107 40
* 1 63
* 0 67
+ 109 110
+ 59 111
+ 112 3
* 0 63
* 1 67
+ 114 115
+ 73 116
+ 117 32
= 113 118
s 54
+ 120 37
= 121 51
imp 122 40
all 123
imp 124 40
* 50 1
* 10 5
+ 126 127
* 51 9
* 54 6
+ 129 130
* 0 131
v n10
* 54 9
* 51 6
+ 134 135
* 133 136
+ 132 137
+ 128 138
s 139
+ 140 37
* 10 1
* 50 5
+ 142 143
* 133 131
* 0 136
+ 145 146
+ 144 147
= 141 148
imp 149 40
all 150
imp 151 40
imp 125 152
imp 86 153
imp 119 154
imp 56 155
imp 53 156
imp 108 157
imp 34 158
imp 12 159
imp 8 160
imp 4 161
all 162
all 163
all 164
all 165
all 166
all 167
all 168
all 169
all 170
all 171
+ 148 50
s 173
+ 174 37
+ 139 10
= 175 176
imp 177 40
all 178
imp 179 40
imp 125 180
imp 86 181
imp 119 182
imp 56 183
imp 53 184
imp 108 185
imp 34 186
imp 12 187
imp 8 188
imp 4 189
all 190
all 191
all 192
all 193
all 194
all 195
all 196
all 197
all 198
all 199
imp 200 40
imp 172 201
imp 202 40
* 65 60
= 204 3
* 87 133
= 206 3
* 87 87
* 133 133
+ 208 209
* 0 0
* 1 1
+ 211 212
* 60 213
* 1 0
+ 215 2
* 65 216
+ 214 217
+ 210 218
+ 219 3
* 133 87
+ 221 206
* 65 213
* 60 216
+ 223 224
+ 222 225
+ 226 32
= 220 227
+ 32 87
s 229
+ 230 37
= 231 60
imp 232 40
all 233
imp 234 40
s 0
+ 236 37
= 237 133
imp 238 40
all 239
imp 240 40
v n16
* 242 63
v n17
* 244 67
+ 243 245
+ 59 246
+ 247 3
* 244 63
* 242 67
+ 249 250
+ 73 251
+ 252 32
= 248 253
v n15
+ 242 255
+ 256 37
= 257 90
imp 258 40
all 259
imp 260 40
imp 86 261
imp 254 262
imp 56 263
imp 53 264
all 265
all 266
all 267
all 268
imp 269 40
imp 241 270
imp 271 40
imp 272 40
imp 235 273
imp 274 40
* 60 18
* 65 21
+ 276 277
+ 15 278
+ 279 3
* 65 18
* 60 21
+ 281 282
+ 27 283
+ 284 32
= 280 285
* 5 87
* 6 133
+ 287 288
* 9 1
* 10 0
+ 290 291
* 65 292
* 9 0
+ 142 294
* 60 295
+ 293 296
+ 289 297
+ 298 51
* 6 87
* 5 133
+ 300 301
* 60 292
* 65 295
+ 303 304
+ 302 305
+ 306 50
= 299 307
* 5 1
* 6 0
+ 309 310
* 9 87
* 10 133
+ 312 313
+ 311 314
+ 315 37
* 6 1
* 5 0
+ 317 318
* 10 87
* 9 133
+ 320 321
+ 319 322
+ 323 54
= 316 324
s 90
+ 326 37
+ 1 5
= 327 328
imp 329 40
all 330
imp 331 40
imp 325 332
imp 56 333
imp 308 334
imp 53 335
imp 49 336
imp 43 337
imp 286 338
imp 12 339
imp 8 340
imp 275 341
imp 228 342
imp 4 343
imp 207 344
imp 205 345
all 346
all 347
all 348
all 349
all 350
all 351
all 352
all 353
all 354
all 355
all 356
all 357
all 358
all 359
imp 203 360"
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
* 66 1
* 17 56
= 79 80
all 81
all 82
all 83
= 2 5
bot
imp 85 86
all 87
imp 88 86
all 89
= 5 1
= 25 5
imp 92 86
all 93
imp 94 86
imp 91 95
all 96
all 97
v n3
+ 99 1
= 100 17
imp 101 86
all 102
imp 103 86
= 100 5
imp 105 86
all 106
imp 107 86
imp 95 108
imp 104 109
all 110
all 111
all 112
v n4
+ 114 1
= 115 99
imp 116 86
all 117
imp 118 86
+ 114 17
+ 120 1
+ 99 5
= 121 122
imp 123 86
all 124
imp 125 86
imp 95 126
imp 119 127
all 128
all 129
all 130
all 131
+ 122 1
= 133 18
imp 134 86
all 135
imp 136 86
imp 137 104
all 138
all 139
all 140
s 17
+ 142 1
= 143 6
imp 144 86
all 145
imp 146 86
imp 95 147
all 148
all 149
= 7 5
imp 151 86
all 152
imp 153 86
imp 154 86
all 155
= 143 5
imp 157 86
all 158
imp 159 86
imp 91 86
imp 160 161
all 162
all 163
= 1 0
imp 165 86
s 1
= 5 167
imp 168 86
all 169
imp 170 86
imp 166 171
all 172
imp 95 86
= 8 17
imp 175 86
all 176
imp 177 86
imp 174 178
all 179
all 180
imp 161 160
imp 95 182
all 183
all 184
= 8 0
imp 186 165
all 187
all 188
* 17 167
* 5 167
= 190 191
imp 192 37
imp 104 193
all 194
all 195
all 196
all 193
all 198
all 199
+ 51 5
s 201
+ 202 1
= 203 17
imp 204 86
all 205
imp 206 86
= 7 17
imp 208 86
all 209
imp 210 86
imp 207 211
all 212
all 213
imp 174 211
all 215
all 216
s 114
+ 218 1
= 219 99
imp 220 86
all 221
imp 222 86
s 120
+ 224 1
= 225 122
imp 226 86
all 227
imp 228 86
imp 95 229
imp 223 230
all 231
all 232
all 233
all 234
= 100 18
s 99
+ 237 1
= 238 114
imp 239 86
all 240
imp 241 86
imp 242 211
imp 236 243
all 244
all 245
all 246
all 247
v n9
v n8
* 249 250
= 251 0
v n7
v n6
* 253 254
= 255 0
v n5
* 257 114
= 258 0
* 253 253
* 254 254
+ 260 261
* 257 257
* 114 114
+ 263 264
* 250 265
* 114 257
+ 267 258
* 249 268
+ 266 269
+ 262 270
+ 271 0
* 254 253
+ 273 255
* 249 265
* 250 268
+ 275 276
+ 274 277
+ 278 51
= 272 279
+ 51 253
s 281
+ 282 1
= 283 250
imp 284 86
all 285
imp 286 86
s 257
+ 288 1
= 289 254
imp 290 86
all 291
imp 292 86
* 99 17
= 294 0
= 56 0
* 99 99
* 17 17
+ 297 298
v n12
* 5 5
* 1 1
+ 301 302
* 300 303
v n13
+ 61 56
* 305 306
+ 304 307
+ 299 308
+ 309 0
* 17 99
+ 311 294
* 305 303
* 300 306
+ 313 314
+ 312 315
+ 316 51
= 310 317
+ 51 99
s 319
+ 320 1
= 321 114
imp 322 86
all 323
imp 324 86
v n11
+ 300 326
+ 327 1
+ 114 99
= 328 329
imp 330 86
all 331
imp 332 86
imp 325 333
imp 318 334
imp 296 335
imp 295 336
all 337
all 338
all 339
all 340
imp 341 86
imp 293 342
imp 343 86
imp 344 86
imp 287 345
imp 346 86
* 250 303
* 249 306
+ 348 349
+ 299 350
+ 351 0
* 249 303
* 250 306
+ 353 354
+ 312 355
+ 356 51
= 352 357
* 99 250
* 114 253
+ 359 360
* 17 257
* 5 254
+ 362 363
* 249 364
v n10
* 5 257
* 17 254
+ 367 368
* 366 369
+ 365 370
+ 361 371
s 372
+ 373 1
* 114 250
* 99 253
+ 375 376
* 366 364
* 249 369
+ 378 379
+ 377 380
= 374 381
imp 382 86
all 383
imp 384 86
imp 211 385
imp 325 386
imp 358 387
imp 296 388
imp 295 389
imp 347 390
imp 280 391
imp 259 392
imp 256 393
imp 252 394
all 395
all 396
all 397
all 398
all 399
all 400
all 401
all 402
all 403
all 404
+ 381 99
s 406
+ 407 1
+ 372 114
= 408 409
imp 410 86
all 411
imp 412 86
imp 211 413
imp 325 414
imp 358 415
imp 296 416
imp 295 417
imp 347 418
imp 280 419
imp 259 420
imp 256 421
imp 252 422
all 423
all 424
all 425
all 426
all 427
all 428
all 429
all 430
all 431
all 432
imp 433 86
imp 405 434
imp 435 86
imp 436 405
= 5 0
imp 166 438
imp 296 439
all 440
all 441
imp 211 165
imp 296 443
all 444
all 445
s 122
+ 447 1
= 448 18
imp 449 86
all 450
imp 451 86
= 238 17
imp 453 86
all 454
imp 455 86
imp 452 456
all 457
all 458
all 459
imp 436 433
s 253
+ 462 1
= 463 250
imp 464 86
all 465
imp 466 86
= 254 0
= 17 0
* 253 326
* 254 366
+ 470 471
* 257 250
* 114 249
+ 473 474
* 305 475
* 257 249
+ 375 477
* 300 478
+ 476 479
+ 472 480
* 254 326
* 253 366
+ 482 483
* 300 475
* 305 478
+ 485 486
+ 484 487
+ 488 99
= 481 489
+ 250 253
= 219 491
imp 492 86
all 493
imp 494 86
s 329
+ 496 1
= 497 218
imp 498 86
all 499
imp 500 86
+ 257 114
s 502
+ 503 1
= 504 288
imp 505 86
all 506
imp 507 86
= 289 5
imp 509 86
all 510
imp 511 86
= 504 5
imp 513 86
all 514
imp 515 86
imp 512 516
imp 508 517
+ 253 254
+ 254 257
s 520
+ 521 1
= 522 17
imp 523 86
all 524
imp 525 86
= 522 5
imp 527 86
all 528
imp 529 86
imp 95 530
imp 526 531
all 532
+ 99 17
s 534
hyp
spec 112 535 536
spec 533 237 537
spec 518 519 538
= 535 237
= 496 1
imp 541 516
spec 97 535 536
spec 542 237 543
s 115
= 545 218
= 1 99
refl 17
law 548
subst 547 17 0 536 549
+ 114 0
s 551
= 552 1
= 1 218
= 218 1
+ 99 51
+ 1 114
= 115 557
spec 15 99 536
spec 558 51 559
+ 114 51
= 1 561
= 561 1
+ 99 0
s 564
= 552 167
add0 99
law 567
refl 565
law 569
subst 566 564 99 568 570
addS 99 0
law 572
subst 563 565 237 571 573
refl 556
law 575
subst 562 556 237 574 576
subst 555 556 319 560 577
refl 237
law 579
subst 554 237 319 578 580
subst 553 237 556 577 571
subst 553 556 319 560 582
subst 553 319 237 581 583
subst 546 0 17 550 584
mp 540 544 585
mp 501 539 586
+ 250 1
= 588 491
imp 589 86
all 590
imp 591 86
= 219 250
imp 593 86
all 594
imp 595 86
= 289 249
imp 597 86
all 598
imp 599 86
+ 249 1
= 601 5
imp 602 86
all 603
imp 604 86
imp 605 512
imp 600 606
s 254
+ 608 1
= 609 17
imp 610 86
all 611
imp 612 86
= 609 5
imp 614 86
all 615
imp 616 86
imp 95 617
imp 613 618
all 619
spec 112 237 536
spec 620 253 621
spec 607 519 622
* 253 300
* 250 326
+ 624 625
* 254 249
* 257 366
+ 627 628
* 305 629
v n14
+ 477 471
* 631 632
+ 630 633
+ 626 634
+ 114 635
s 636
+ 637 1
+ 250 635
= 638 639
imp 640 86
all 641
imp 642 86
+ 257 5
s 644
+ 645 1
+ 249 5
= 646 647
imp 648 86
all 649
imp 650 86
imp 651 600
+ 254 5
s 653
+ 654 1
= 655 18
imp 656 86
all 657
imp 658 86
imp 659 613
all 660
spec 459 99 536
spec 661 253 662
spec 652 488 663
* 250 300
+ 665 470
* 631 629
* 305 632
+ 667 668
+ 666 669
+ 670 253
s 671
+ 672 1
= 673 639
imp 674 86
all 675
imp 676 86
= 638 672
imp 678 86
all 679
imp 680 86
* 250 305
* 249 300
+ 682 683
+ 483 482
* 631 685
v n15
+ 471 470
* 687 688
+ 686 689
+ 684 690
+ 257 691
s 692
+ 693 1
* 249 305
+ 695 665
* 687 685
* 631 688
+ 697 698
+ 696 699
+ 700 250
s 701
= 694 702
imp 703 86
all 704
imp 705 86
+ 702 1
= 707 5
imp 708 86
all 709
imp 710 86
= 694 5
imp 712 86
all 713
imp 714 86
imp 711 715
imp 706 716
+ 253 488
* 249 631
* 366 305
+ 719 720
+ 625 624
* 687 722
v n16
+ 470 665
* 724 725
+ 723 726
+ 721 727
+ 254 728
s 729
+ 730 1
= 731 17
imp 732 86
all 733
imp 734 86
= 731 5
imp 736 86
all 737
imp 738 86
imp 95 739
imp 735 740
all 741
+ 481 254
s 743
+ 99 488
s 745
spec 112 746 536
spec 742 744 747
spec 717 718 748
= 746 744
= 637 1
imp 751 715
spec 97 746 536
spec 752 744 753
+ 1 253
s 755
= 637 756
= 1 670
refl 481
law 759
subst 758 481 489 536 760
* 1 300
+ 762 625
+ 763 634
+ 114 764
s 765
+ 764 114
+ 767 1
s 768
= 766 769
= 1 253
refl 254
law 772
subst 771 254 0 536 773
* 0 300
+ 775 625
+ 776 634
+ 114 777
s 778
= 779 1
* 114 682
* 114 683
* 257 665
* 257 695
+ 784 483
+ 783 785
+ 782 786
+ 781 787
+ 99 788
+ 51 789
* 0 326
+ 791 483
+ 792 487
+ 793 99
+ 794 0
s 795
+ 777 114
+ 797 0
s 798
= 1 799
= 799 1
+ 789 51
* 257 719
* 257 720
* 254 695
* 366 631
* 254 806
+ 807 625
+ 805 808
+ 804 809
+ 803 810
+ 114 811
+ 812 51
= 813 1
+ 51 788
+ 99 815
+ 51 1
+ 114 817
+ 51 115
= 818 819
+ 257 8
+ 257 1
+ 5 822
= 821 823
all 824
spec 34 99 536
spec 825 51 826
spec 820 788 827
+ 788 51
+ 99 829
+ 811 51
+ 114 831
= 832 115
= 831 1
+ 51 787
+ 781 835
+ 803 817
+ 803 1
+ 51 838
= 837 839
* 366 687
* 254 841
+ 842 8
+ 842 1
+ 5 844
= 843 845
all 846
spec 34 781 536
spec 847 51 848
spec 840 787 849
+ 787 51
+ 781 851
+ 810 51
+ 803 853
= 854 838
= 853 1
+ 51 786
+ 782 857
+ 804 817
+ 804 1
+ 51 860
= 859 861
* 326 631
* 254 863
+ 864 8
+ 864 1
+ 5 866
= 865 867
all 868
spec 34 782 536
spec 869 51 870
spec 862 786 871
+ 786 51
+ 782 873
+ 809 51
+ 804 875
= 876 860
= 875 1
+ 51 785
+ 783 879
+ 805 817
+ 805 1
+ 51 882
= 881 883
* 253 806
+ 885 8
+ 885 1
+ 5 887
= 886 888
all 889
spec 34 783 536
spec 890 51 891
spec 884 785 892
+ 785 51
+ 783 894
+ 808 51
+ 805 896
= 897 882
= 896 1
+ 51 483
+ 784 900
+ 807 817
+ 807 1
+ 51 903
= 902 904
* 326 687
* 253 906
+ 907 8
+ 907 1
+ 5 909
= 908 910
all 911
spec 34 784 536
spec 912 51 913
spec 905 483 914
+ 483 51
+ 784 916
+ 625 51
+ 807 918
= 919 903
+ 625 1
+ 1 625
= 921 922
spec 15 483 536
spec 923 51 924
refl 917
law 926
subst 920 916 900 925 927
+ 808 1
+ 807 921
= 929 930
+ 907 5
+ 932 1
= 933 908
all 934
spec 23 784 536
spec 935 483 936
spec 931 51 937
subst 899 917 901 928 938
subst 899 901 879 915 939
refl 895
law 941
subst 898 894 879 940 942
+ 809 1
+ 805 929
= 944 945
+ 885 5
+ 947 1
= 948 886
all 949
spec 23 783 536
spec 950 785 951
spec 946 51 952
subst 878 895 880 943 953
subst 878 880 857 893 954
refl 874
law 956
subst 877 873 857 955 957
+ 810 1
+ 804 944
= 959 960
+ 864 5
+ 962 1
= 963 865
all 964
spec 23 782 536
spec 965 786 966
spec 961 51 967
subst 856 874 858 958 968
subst 856 858 835 872 969
refl 852
law 971
subst 855 851 835 970 972
+ 811 1
+ 803 959
= 974 975
+ 842 5
+ 977 1
= 978 843
all 979
spec 23 781 536
spec 980 787 981
spec 976 51 982
subst 834 852 836 973 983
subst 834 836 815 850 984
refl 830
law 986
subst 833 829 815 985 987
+ 812 1
+ 114 974
= 989 990
+ 644 1
= 992 821
all 993
spec 23 99 536
spec 994 788 995
spec 991 51 996
subst 814 830 816 988 997
subst 814 816 790 828 998
s 789
= 1 813
+ 789 0
s 1002
+ 812 0
s 1004
= 1005 167
add0 789
law 1007
refl 1003
law 1009
subst 1006 1002 789 1008 1010
addS 789 0
law 1012
subst 814 1003 1000 1011 1013
refl 802
law 1015
subst 1001 802 1000 1014 1016
= 799 167
= 798 1
+ 1 0
= 798 1020
= 797 1
+ 788 99
+ 811 114
= 1024 1
+ 99 787
+ 781 1026
+ 803 115
+ 114 838
= 1028 1029
spec 847 99 848
spec 1030 787 1031
+ 787 99
+ 781 1033
+ 810 114
+ 803 1035
= 1036 838
= 1035 1
+ 99 786
+ 782 1039
+ 804 115
+ 114 860
= 1041 1042
spec 869 99 870
spec 1043 786 1044
+ 786 99
+ 782 1046
+ 809 114
+ 804 1048
= 1049 860
= 1048 1
+ 99 785
+ 783 1052
+ 805 115
+ 114 882
= 1054 1055
spec 890 99 891
spec 1056 785 1057
+ 785 99
+ 783 1059
+ 808 114
+ 805 1061
= 1062 882
= 1061 1
+ 99 483
+ 784 1065
+ 807 115
+ 114 903
= 1067 1068
spec 912 99 913
spec 1069 483 1070
+ 483 99
+ 784 1072
+ 625 114
+ 807 1074
= 1075 903
spec 923 99 924
refl 1073
law 1078
subst 1076 1072 1065 1077 1079
spec 931 99 937
subst 1064 1073 1066 1080 1081
subst 1064 1066 1052 1071 1082
refl 1060
law 1084
subst 1063 1059 1052 1083 1085
spec 946 99 952
subst 1051 1060 1053 1086 1087
subst 1051 1053 1039 1058 1088
refl 1047
law 1090
subst 1050 1046 1039 1089 1091
spec 961 99 967
subst 1038 1047 1040 1092 1093
subst 1038 1040 1026 1045 1094
refl 1034
law 1096
subst 1037 1033 1026 1095 1097
spec 976 99 982
subst 1025 1034 1027 1098 1099
subst 1025 1027 789 1032 1100
= 797 557
= 777 1
+ 783 784
+ 782 1104
+ 781 1105
+ 483 1106
+ 805 807
+ 804 1108
+ 803 1109
+ 625 1110
= 1111 1
+ 483 1105
+ 781 1113
+ 625 1109
+ 803 1115
= 1116 838
= 1115 1
+ 483 1104
+ 782 1119
+ 625 1108
+ 804 1121
= 1122 860
= 1121 1
+ 483 784
+ 783 1125
+ 625 807
+ 805 1127
= 1128 882
spec 923 784 924
refl 1126
law 1131
subst 1129 1125 785 1130 1132
+ 625 882
+ 805 921
= 1134 1135
+ 683 8
+ 683 1
+ 5 1138
= 1137 1139
all 1140
spec 34 483 536
spec 1141 783 1142
spec 1136 784 1143
subst 1124 1126 786 1133 1144
refl 1120
law 1146
subst 1123 1119 786 1145 1147
+ 625 860
+ 804 921
= 1149 1150
spec 1141 782 1142
spec 1151 1104 1152
subst 1118 1120 787 1148 1153
refl 1114
law 1155
subst 1117 1113 787 1154 1156
+ 625 838
+ 803 921
= 1158 1159
spec 1141 781 1142
spec 1160 1105 1161
subst 1112 1114 788 1157 1162
+ 483 487
+ 625 634
= 1165 921
= 634 1
+ 782 783
+ 781 784
+ 1168 1169
+ 804 805
+ 803 807
+ 1171 1172
= 1173 1
+ 781 1104
+ 782 1175
+ 804 838
+ 803 860
= 1177 1178
spec 869 781 870
spec 1179 1104 1180
+ 783 1169
+ 782 1182
+ 805 1172
+ 804 1184
= 1185 860
+ 805 838
+ 803 882
= 1187 1188
spec 890 781 891
spec 1189 784 1190
refl 1183
law 1192
subst 1186 1182 1175 1191 1193
+ 1171 1
+ 804 882
= 1195 1196
spec 965 783 966
spec 1197 1169 1198
subst 1174 1183 1176 1194 1199
subst 1174 1176 1106 1181 1200
+ 1168 486
+ 1171 633
= 1203 1195
= 633 1
* 305 375
* 305 477
+ 1206 1207
* 631 477
* 631 471
+ 1209 1210
= 1211 1
+ 781 1207
+ 803 1210
= 1214 838
= 1210 1
* 305 249
* 257 1217
* 631 366
* 254 1219
* 254 1
= 1220 1221
* 631 1
* 1 631
= 1223 1224
spec 63 305 536
spec 1225 249 1226
refl 1218
law 1228
subst 1222 1217 695 1227 1229
* 257 305
* 1231 249
* 254 631
* 1233 1
* 254 1223
= 1234 1235
* 253 5
* 1237 1
* 253 56
= 1238 1239
all 1240
spec 83 257 536
spec 1241 305 1242
spec 1236 249 1243
* 305 257
* 1245 249
* 631 254
* 1247 366
* 1 366
= 1248 1249
spec 1225 257 1226
refl 1246
law 1252
subst 1250 1245 1231 1251 1253
= 1 1248
* 1247 1
* 631 1221
= 1256 1257
* 687 5
* 1259 1
* 687 56
= 1260 1261
all 1262
spec 83 305 536
spec 1263 257 1264
spec 1258 249 1265
subst 1255 1246 1207 1266 1253
subst 1216 1246 1232 1254 1267
subst 1216 1232 1218 1244 1268
subst 1216 1218 784 1230 1269
refl 1213
law 1271
subst 1215 1207 784 1270 1272
+ 1 1210
= 1211 1274
= 1209 1
* 305 250
* 114 1277
* 631 249
* 257 1279
* 257 1
= 1280 1281
spec 1225 250 1226
refl 1278
law 1284
subst 1282 1277 682 1283 1285
* 114 305
* 1287 250
* 257 631
* 1289 1
* 257 1223
= 1290 1291
* 254 5
* 1293 1
* 254 56
= 1294 1295
all 1296
spec 83 114 536
spec 1297 305 1298
spec 1292 250 1299
* 305 114
* 1301 250
* 631 257
* 1303 249
* 1 249
= 1304 1305
spec 1225 114 1226
refl 1302
law 1308
subst 1306 1301 1287 1307 1309
= 1 1304
* 1303 1
* 631 1281
= 1312 1313
spec 1263 114 1264
spec 1314 250 1315
subst 1311 1302 1206 1316 1309
subst 1276 1302 1288 1310 1317
subst 1276 1288 1278 1300 1318
subst 1276 1278 781 1286 1319
refl 1208
law 1321
subst 1275 1206 781 1320 1322
subst 1212 1213 1169 1273 1323
+ 477 1
* 631 1325
+ 1209 1223
= 1326 1327
* 687 8
* 687 1
+ 1259 1330
= 1329 1331
all 1332
spec 71 305 536
spec 1333 375 1334
spec 1328 477 1335
subst 1205 1208 1169 1324 1336
refl 1202
law 1338
subst 1204 486 1169 1337 1339
+ 1 633
= 634 1341
= 630 1
+ 474 473
* 300 1344
+ 628 627
* 305 1346
= 1347 1
* 300 474
* 300 473
+ 1349 1350
* 305 628
* 305 627
+ 1352 1353
= 1354 1
+ 782 1350
+ 804 1353
= 1357 860
= 1353 1
* 300 250
* 257 1360
* 254 1217
= 1362 1221
* 305 1
* 1 305
= 1364 1365
spec 63 300 536
spec 1366 250 1367
refl 1361
law 1369
subst 1363 1360 665 1368 1370
* 257 300
* 1372 250
* 254 305
* 1374 1
* 254 1364
= 1375 1376
spec 1241 300 1242
spec 1377 250 1378
* 300 257
* 1380 250
* 305 254
* 1382 249
= 1383 1305
spec 1366 257 1367
refl 1381
law 1386
subst 1384 1380 1372 1385 1387
= 1 1383
* 1382 1
* 305 1221
= 1390 1391
* 631 5
* 1393 1
* 631 56
= 1394 1395
all 1396
spec 83 300 536
spec 1397 257 1398
spec 1392 250 1399
subst 1389 1381 1350 1400 1387
subst 1359 1381 1373 1388 1401
subst 1359 1373 1361 1379 1402
subst 1359 1361 783 1371 1403
refl 1356
law 1405
subst 1358 1350 783 1404 1406
+ 1 1353
= 1354 1408
= 1352 1
* 300 249
* 114 1411
* 305 366
* 257 1413
= 1414 1281
spec 1366 249 1367
refl 1412
law 1417
subst 1415 1411 683 1416 1418
* 114 300
* 1420 249
* 1231 1
* 257 1364
= 1422 1423
spec 1297 300 1298
spec 1424 249 1425
* 300 114
* 1427 249
* 1245 366
= 1429 1249
spec 1366 114 1367
refl 1428
law 1432
subst 1430 1427 1420 1431 1433
= 1 1429
* 1245 1
* 305 1281
= 1436 1437
spec 1397 114 1398
spec 1438 249 1439
subst 1435 1428 1349 1440 1433
subst 1410 1428 1421 1434 1441
subst 1410 1421 1412 1426 1442
subst 1410 1412 782 1419 1443
refl 1351
law 1445
subst 1409 1349 782 1444 1446
subst 1355 1356 1168 1407 1447
+ 628 1
* 305 1449
+ 1352 1364
= 1450 1451
* 631 8
+ 1393 1223
= 1453 1454
all 1455
spec 71 300 536
spec 1456 474 1457
spec 1452 473 1458
subst 1348 1351 1168 1448 1459
= 630 1364
+ 627 1
+ 1 627
= 1462 1463
spec 15 473 536
spec 1464 474 1465
refl 485
law 1467
subst 1461 475 1344 1466 1468
subst 1343 1345 1168 1460 1469
refl 487
law 1471
subst 1342 485 1168 1470 1472
subst 1167 1202 1170 1340 1473
subst 1167 1170 1106 1201 1474
refl 1164
law 1476
subst 1166 487 1106 1475 1477
+ 1 634
= 777 1479
= 776 1
+ 0 483
spec 3 483 536
= 776 922
spec 49 326 536
refl 792
law 1486
subst 1484 791 0 1485 1487
subst 1481 1482 483 1483 1488
refl 793
law 1490
subst 1480 792 483 1489 1491
subst 1103 1164 1107 1478 1492
subst 1103 1107 788 1163 1493
refl 794
law 1495
subst 1102 793 788 1494 1496
subst 1022 1023 789 1101 1497
refl 795
law 1499
subst 1021 794 789 1498 1500
subst 1019 1002 789 1008 1501
refl 796
law 1503
subst 1018 795 789 1502 1504
subst 801 1000 802 1017 1505
subst 801 802 790 999 1506
subst 800 796 790 1507 1504
= 779 167
+ 99 793
= 778 115
refl 1510
law 1512
subst 1511 793 788 1494 1513
s 1510
refl 1515
law 1516
subst 1509 1510 789 1514 1517
subst 780 1000 802 1017 1518
subst 780 802 790 999 1519
subst 780 790 796 1508 1520
subst 770 0 254 774 1521
subst 757 489 481 761 1522
mp 750 754 1523
mp 681 749 1524
+ 635 250
+ 1526 1
= 1527 639
imp 1528 86
all 1529
imp 1530 86
= 673 1526
imp 1532 86
all 1533
imp 1534 86
+ 691 249
= 707 1536
imp 1537 86
all 1538
imp 1539 86
+ 1536 1
= 1541 5
imp 1542 86
all 1543
imp 1544 86
imp 1545 711
imp 1540 1546
+ 806 695
* 724 722
* 687 725
+ 1549 1550
+ 1548 1551
+ 1552 249
s 1553
+ 1554 1
= 1555 17
imp 1556 86
all 1557
imp 1558 86
= 1555 5
imp 1560 86
all 1561
imp 1562 86
imp 95 1563
imp 1559 1564
all 1565
+ 488 253
spec 112 744 536
spec 1566 1567 1568
spec 1547 718 1569
* 300 265
* 305 268
+ 1571 1572
+ 262 1573
+ 1574 0
* 305 265
* 300 268
+ 1576 1577
+ 274 1578
+ 1579 51
= 1575 1580
+ 51 326
s 1582
+ 1583 1
= 1584 300
imp 1585 86
all 1586
imp 1587 86
s 249
+ 1589 1
= 1590 366
imp 1591 86
all 1592
imp 1593 86
* 724 303
v n17
* 1596 306
+ 1595 1597
+ 299 1598
+ 1599 0
* 1596 303
* 724 306
+ 1601 1602
+ 312 1603
+ 1604 51
= 1600 1605
+ 724 687
+ 1607 1
= 1608 329
imp 1609 86
all 1610
imp 1611 86
imp 325 1612
imp 1606 1613
imp 296 1614
imp 295 1615
all 1616
all 1617
all 1618
all 1619
imp 1620 86
imp 1594 1621
imp 1622 86
imp 1623 86
imp 1588 1624
imp 1625 86
* 326 326
* 366 366
+ 1627 1628
* 249 249
* 250 250
+ 1630 1631
* 300 1632
* 250 249
+ 1634 251
* 305 1635
+ 1633 1636
+ 1629 1637
+ 1638 0
* 366 326
* 326 366
+ 1640 1641
* 305 1632
* 300 1635
+ 1643 1644
+ 1642 1645
+ 1646 51
= 1639 1647
= 1641 0
* 305 300
= 1650 0
* 631 305
= 1652 0
* 300 326
= 1654 0
* 366 249
= 1656 0
* 300 300
+ 1658 1627
+ 1628 1630
* 305 1660
* 249 366
+ 1662 1656
* 631 1663
+ 1661 1664
+ 1659 1665
+ 1666 0
* 326 300
+ 1668 1654
* 631 1660
* 305 1663
+ 1670 1671
+ 1669 1672
+ 1673 51
= 1667 1674
+ 51 300
s 1676
+ 1677 1
= 1678 305
imp 1679 86
all 1680
imp 1681 86
s 366
+ 1683 1
= 1684 326
imp 1685 86
all 1686
imp 1687 86
v n18
* 1689 306
+ 1601 1690
+ 299 1691
+ 1692 0
* 1689 303
+ 1694 1597
+ 312 1695
+ 1696 51
= 1693 1697
+ 1596 724
+ 1699 1
= 1700 329
imp 1701 86
all 1702
imp 1703 86
imp 325 1704
imp 1698 1705
imp 296 1706
imp 295 1707
all 1708
all 1709
all 1710
all 1711
imp 1712 86
imp 1688 1713
imp 1714 86
imp 1715 86
imp 1682 1716
imp 1717 86
* 250 253
= 1719 0
= 1221 0
+ 1631 260
+ 261 302
* 305 1723
* 1 254
+ 1725 1221
* 631 1726
+ 1724 1727
+ 1722 1728
+ 1729 0
* 253 250
+ 1731 1719
* 631 1723
* 305 1726
+ 1733 1734
+ 1732 1735
+ 1736 51
= 1730 1737
+ 51 250
s 1739
+ 1740 1
= 1741 249
imp 1742 86
all 1743
imp 1744 86
= 7 253
imp 1746 86
all 1747
imp 1748 86
* 5 326
+ 483 1750
* 687 1751
* 5 366
+ 1753 470
* 631 1754
+ 1752 1755
+ 696 1756
+ 1757 250
s 1758
+ 1759 1
* 631 1751
* 687 1754
+ 1761 1762
+ 684 1763
+ 1764 249
= 1760 1765
imp 1766 86
all 1767
imp 1768 86
imp 1749 1769
imp 1745 1770
imp 1738 1771
imp 1721 1772
imp 1720 1773
imp 1718 1774
imp 1675 1775
imp 1657 1776
imp 1655 1777
imp 1653 1778
* 687 631
= 1780 0
* 305 305
+ 1782 1658
* 631 1629
* 687 1642
+ 1784 1785
+ 1783 1786
+ 1787 0
* 300 305
+ 1789 1650
* 687 1629
* 631 1642
+ 1791 1792
+ 1790 1793
+ 1794 51
= 1788 1795
+ 51 305
s 1797
+ 1798 1
= 1799 631
imp 1800 86
all 1801
imp 1802 86
s 326
+ 1804 1
= 1805 300
imp 1806 86
all 1807
imp 1808 86
v n19
* 1810 306
+ 1694 1811
+ 299 1812
+ 1813 0
* 1810 303
+ 1815 1690
+ 312 1816
+ 1817 51
= 1814 1818
+ 1689 1596
+ 1820 1
= 1821 329
imp 1822 86
all 1823
imp 1824 86
imp 325 1825
imp 1819 1826
imp 296 1827
imp 295 1828
all 1829
all 1830
all 1831
all 1832
imp 1833 86
imp 1809 1834
imp 1835 86
imp 1836 86
imp 1803 1837
imp 1838 86
* 631 303
* 687 306
+ 1840 1841
+ 1632 1842
+ 1843 0
* 687 303
* 631 306
+ 1845 1846
+ 1635 1847
+ 1848 51
= 1844 1849
+ 51 249
s 1851
+ 1852 1
= 1853 366
imp 1854 86
all 1855
imp 1856 86
* 17 326
* 5 300
+ 1858 1859
* 724 1860
* 17 300
+ 1750 1862
* 687 1863
+ 1861 1864
+ 1548 1865
+ 1866 249
s 1867
+ 1868 1
* 687 1860
* 724 1863
+ 1870 1871
+ 721 1872
+ 1873 366
= 1869 1874
imp 1875 86
all 1876
imp 1877 86
imp 211 1878
imp 1857 1879
imp 1850 1880
imp 296 1881
imp 252 1882
imp 1839 1883
imp 1796 1884
imp 1649 1885
imp 1651 1886
imp 1781 1887
all 1888
* 724 687
= 1890 0
* 631 631
+ 1892 1782
* 687 1659
* 724 1669
+ 1894 1895
+ 1893 1896
+ 1897 0
* 305 631
+ 1899 1652
* 724 1659
* 687 1669
+ 1901 1902
+ 1900 1903
+ 1904 51
= 1898 1905
+ 51 631
s 1907
+ 1908 1
= 1909 687
imp 1910 86
all 1911
imp 1912 86
s 300
+ 1914 1
= 1915 305
imp 1916 86
all 1917
imp 1918 86
v n20
* 1920 306
+ 1815 1921
+ 299 1922
+ 1923 0
* 1920 303
+ 1925 1811
+ 312 1926
+ 1927 51
= 1924 1928
+ 1810 1689
+ 1930 1
= 1931 329
imp 1932 86
all 1933
imp 1934 86
imp 325 1935
imp 1929 1936
imp 296 1937
imp 295 1938
all 1939
all 1940
all 1941
all 1942
imp 1943 86
imp 1919 1944
imp 1945 86
imp 1946 86
imp 1913 1947
imp 1948 86
* 366 17
= 1950 0
+ 1628 298
+ 1845 1602
+ 1952 1953
+ 1954 0
* 17 366
+ 1956 1950
+ 1595 1841
+ 1957 1958
+ 1959 51
= 1955 1960
= 321 326
imp 1962 86
all 1963
imp 1964 86
* 99 631
+ 906 1966
* 5 305
+ 1862 1968
* 1596 1969
* 17 305
+ 1859 1971
* 724 1972
+ 1970 1973
+ 1967 1974
+ 1975 99
s 1976
+ 1977 1
* 99 687
+ 1979 863
* 724 1969
* 1596 1972
+ 1981 1982
+ 1980 1983
+ 1984 326
= 1978 1985
imp 1986 86
all 1987
imp 1988 86
imp 211 1989
imp 1965 1990
imp 1961 1991
imp 296 1992
imp 1951 1993
imp 1949 1994
imp 1906 1995
imp 1655 1996
imp 1653 1997
imp 1891 1998
all 1999
all 2000
* 1596 724
= 2002 0
* 687 687
+ 2004 1892
* 724 1783
* 1596 1790
+ 2006 2007
+ 2005 2008
+ 2009 0
* 631 687
+ 2011 1780
* 1596 1783
* 724 1790
+ 2013 2014
+ 2012 2015
+ 2016 51
= 2010 2017
+ 51 687
s 2019
+ 2020 1
= 2021 724
imp 2022 86
all 2023
imp 2024 86
s 305
+ 2026 1
= 2027 631
imp 2028 86
all 2029
imp 2030 86
v n21
* 2032 306
+ 1925 2033
+ 299 2034
+ 2035 0
* 2032 303
+ 2037 1921
+ 312 2038
+ 2039 51
= 2036 2040
+ 1920 1810
+ 2042 1
= 2043 329
imp 2044 86
all 2045
imp 2046 86
imp 325 2047
imp 2041 2048
imp 296 2049
imp 295 2050
all 2051
all 2052
all 2053
all 2054
imp 2055 86
imp 2031 2056
imp 2057 86
imp 2058 86
imp 2025 2059
imp 2060 86
* 114 724
+ 2062 1979
* 5 631
+ 1971 2064
* 1689 2065
* 17 631
+ 1968 2067
* 1596 2068
+ 2066 2069
+ 2063 2070
+ 2071 99
s 2072
+ 2073 1
* 99 724
* 114 687
+ 2075 2076
* 1596 2065
* 1689 2068
+ 2078 2079
+ 2077 2080
+ 2081 114
= 2074 2082
imp 2083 86
all 2084
imp 2085 86
imp 211 2086
imp 325 2087
imp 1606 2088
imp 296 2089
imp 295 2090
imp 2061 2091
imp 2018 2092
imp 1651 2093
imp 1781 2094
imp 2003 2095
all 2096
all 2097
all 2098
* 1689 1596
= 2100 0
* 631 114
= 2102 0
* 724 724
+ 2104 2004
+ 1892 264
* 1596 2106
* 114 631
+ 2108 2102
* 1689 2109
+ 2107 2110
+ 2105 2111
+ 2112 0
* 687 724
+ 2114 1890
* 1689 2106
* 1596 2109
+ 2116 2117
+ 2115 2118
+ 2119 51
= 2113 2120
+ 51 724
s 2122
+ 2123 1
= 2124 1596
imp 2125 86
all 2126
imp 2127 86
= 289 687
imp 2129 86
all 2130
imp 2131 86
v n22
* 2133 306
+ 2037 2134
+ 299 2135
+ 2136 0
* 2133 303
+ 2138 2033
+ 312 2139
+ 2140 51
= 2137 2141
+ 2032 1920
+ 2143 1
= 2144 329
imp 2145 86
all 2146
imp 2147 86
imp 325 2148
imp 2142 2149
imp 296 2150
imp 295 2151
all 2152
all 2153
all 2154
all 2155
imp 2156 86
imp 2132 2157
imp 2158 86
imp 2159 86
imp 2128 2160
imp 2161 86
* 114 1596
+ 2163 2075
* 5 687
+ 362 2165
* 1810 2166
* 17 687
+ 367 2168
* 1689 2169
+ 2167 2170
+ 2164 2171
+ 2172 99
s 2173
+ 2174 1
* 99 1596
+ 2176 2062
* 1689 2166
* 1810 2169
+ 2178 2179
+ 2177 2180
+ 2181 114
= 2175 2182
imp 2183 86
all 2184
imp 2185 86
imp 211 2186
imp 325 2187
imp 1698 2188
imp 296 2189
imp 295 2190
imp 2162 2191
imp 2121 2192
imp 2103 2193
imp 1891 2194
imp 2101 2195
all 2196
all 2197
all 2198
all 2199
* 1810 1689
= 2201 0
* 1596 1596
+ 2203 2104
* 1689 265
* 1810 268
+ 2205 2206
+ 2204 2207
+ 2208 0
* 724 1596
+ 2210 2002
* 1810 265
* 1689 268
+ 2212 2213
+ 2211 2214
+ 2215 51
= 2209 2216
+ 51 1596
s 2218
+ 2219 1
= 2220 1689
imp 2221 86
all 2222
imp 2223 86
v n23
* 2225 306
+ 2138 2226
+ 299 2227
+ 2228 0
* 2225 303
+ 2230 2134
+ 312 2231
+ 2232 51
= 2229 2233
+ 2133 2032
+ 2235 1
= 2236 329
imp 2237 86
all 2238
imp 2239 86
imp 325 2240
imp 2234 2241
imp 296 2242
imp 295 2243
all 2244
all 2245
all 2246
all 2247
imp 2248 86
imp 293 2249
imp 2250 86
imp 2251 86
imp 2224 2252
imp 2253 86
* 114 1689
+ 2255 2176
* 1920 364
* 1810 369
+ 2257 2258
+ 2256 2259
+ 2260 99
s 2261
+ 2262 1
* 99 1689
+ 2264 2163
* 1810 364
* 1920 369
+ 2266 2267
+ 2265 2268
+ 2269 114
= 2263 2270
imp 2271 86
all 2272
imp 2273 86
imp 211 2274
imp 325 2275
imp 1819 2276
imp 296 2277
imp 295 2278
imp 2254 2279
imp 2217 2280
imp 259 2281
imp 2003 2282
imp 2202 2283
all 2284
all 2285
all 2286
all 2287
all 2288
* 1920 1810
= 2290 0
* 1689 254
= 2292 0
* 1689 1689
+ 2294 261
* 1920 268
+ 2212 2296
+ 2295 2297
+ 2298 0
* 254 1689
+ 2300 2292
* 1920 265
+ 2302 2206
+ 2301 2303
+ 2304 51
= 2299 2305
= 283 1810
imp 2307 86
all 2308
imp 2309 86
v n24
* 2311 306
+ 2230 2312
+ 299 2313
+ 2314 0
* 2311 303
+ 2316 2226
+ 312 2317
+ 2318 51
= 2315 2319
+ 2225 326
+ 2321 1
= 2322 329
imp 2323 86
all 2324
imp 2325 86
imp 325 2326
imp 2320 2327
imp 296 2328
imp 295 2329
all 2330
all 2331
all 2332
all 2333
imp 2334 86
imp 293 2335
imp 2336 86
imp 2337 86
imp 2310 2338
imp 2339 86
* 114 1810
+ 2341 376
* 2032 364
+ 2343 2267
+ 2342 2344
+ 2345 99
s 2346
+ 2347 1
* 99 1810
+ 2349 360
* 2032 369
+ 2257 2351
+ 2350 2352
+ 2353 114
= 2348 2354
imp 2355 86
all 2356
imp 2357 86
imp 211 2358
imp 325 2359
imp 1929 2360
imp 296 2361
imp 295 2362
imp 2340 2363
imp 2306 2364
imp 259 2365
imp 2293 2366
imp 2291 2367
all 2368
all 2369
all 2370
all 2371
all 2372
all 2373
* 2032 1920
= 2375 0
* 2032 268
+ 2302 2377
+ 262 2378
+ 2379 0
* 2032 265
+ 2381 2296
+ 274 2382
+ 2383 51
= 2380 2384
v n25
* 2386 306
+ 2316 2387
+ 299 2388
+ 2389 0
* 2386 303
+ 2391 2312
+ 312 2392
+ 2393 51
= 2390 2394
imp 2395 334
imp 296 2396
imp 295 2397
all 2398
all 2399
all 2400
all 2401
imp 2402 86
imp 293 2403
imp 2404 86
imp 2405 86
imp 287 2406
imp 2407 86
* 2133 364
+ 2409 2351
+ 377 2410
+ 2411 99
s 2412
+ 2413 1
* 2133 369
+ 2343 2415
+ 361 2416
+ 2417 114
= 2414 2418
imp 2419 86
all 2420
imp 2421 86
imp 211 2422
imp 325 2423
imp 2041 2424
imp 296 2425
imp 295 2426
imp 2408 2427
imp 2385 2428
imp 259 2429
imp 256 2430
imp 2376 2431
all 2432
all 2433
all 2434
all 2435
all 2436
all 2437
all 2438
* 2133 250
= 2440 0
* 2133 268
+ 266 2442
+ 262 2443
+ 2444 0
* 2133 265
+ 2446 276
+ 274 2447
+ 2448 51
= 2445 2449
v n26
* 2451 306
+ 304 2452
+ 299 2453
+ 2454 0
* 2451 303
+ 2456 314
+ 312 2457
+ 2458 51
= 2455 2459
imp 2460 334
imp 296 2461
imp 295 2462
all 2463
all 2464
all 2465
all 2466
imp 2467 86
imp 293 2468
imp 2469 86
imp 2470 86
imp 287 2471
imp 2472 86
+ 348 2134
+ 299 2474
+ 2475 0
+ 2138 354
+ 312 2477
+ 2478 51
= 2476 2479
* 2225 364
+ 2481 379
+ 377 2482
+ 2483 99
s 2484
+ 2485 1
* 2225 369
+ 365 2487
+ 361 2488
+ 2489 114
= 2486 2490
imp 2491 86
all 2492
imp 2493 86
imp 211 2494
imp 325 2495
imp 2480 2496
imp 296 2497
imp 295 2498
imp 2473 2499
imp 2450 2500
imp 259 2501
imp 256 2502
imp 2441 2503
all 2504
all 2505
all 2506
all 2507
all 2508
all 2509
all 2510
all 2511
mp 436 536 536
spec 432 305 2513
spec 2512 300 2514
spec 2439 326 2515
spec 2374 366 2516
spec 2289 249 2517
spec 2200 250 2518
spec 2099 253 2519
spec 2001 254 2520
spec 1889 257 2521
spec 1779 114 2522
mp 1651 2523 536
mp 1649 2524 536
mp 252 2525 536
mp 1648 2526 536
mp 1626 2527 536
mp 256 2528 536
mp 259 2529 536
mp 1581 2530 536
mp 287 2531 536
mp 293 2532 536
mp 1535 1570 2533
= 1567 718
= 1526 1
imp 2536 1545
spec 97 1567 536
spec 2537 718 2538
+ 253 483
+ 482 2540
+ 784 2541
+ 783 2542
+ 782 2543
+ 781 2544
= 1 639
= 639 1
+ 784 484
+ 783 2548
+ 782 2549
+ 781 2550
+ 253 2551
+ 807 626
+ 805 2553
+ 804 2554
+ 803 2555
+ 250 2556
= 2557 1
+ 253 2550
+ 781 2559
+ 250 2555
+ 803 2561
= 2562 838
= 2561 1
+ 253 2549
+ 782 2565
+ 250 2554
+ 804 2567
= 2568 860
= 2567 1
+ 253 2548
+ 783 2571
+ 250 2553
+ 805 2573
= 2574 882
= 2573 1
+ 253 484
+ 784 2577
+ 250 626
+ 807 2579
= 2580 903
+ 624 1
+ 250 2582
+ 624 588
= 2583 2584
+ 249 8
+ 5 601
= 2586 2587
all 2588
spec 34 253 536
spec 2589 482 2590
spec 2585 483 2591
refl 2578
law 2593
subst 2581 2577 2541 2592 2594
+ 250 903
+ 807 588
= 2596 2597
spec 2589 784 2590
spec 2598 484 2599
subst 2576 2578 2542 2595 2600
refl 2572
law 2602
subst 2575 2571 2542 2601 2603
+ 250 882
+ 805 588
= 2605 2606
spec 2589 783 2590
spec 2607 2548 2608
subst 2570 2572 2543 2604 2609
refl 2566
law 2611
subst 2569 2565 2543 2610 2612
+ 250 860
+ 804 588
= 2614 2615
spec 2589 782 2590
spec 2616 2549 2617
subst 2564 2566 2544 2613 2618
refl 2560
law 2620
subst 2563 2559 2544 2619 2621
+ 250 838
+ 803 588
= 2623 2624
spec 2589 781 2590
spec 2625 2550 2626
subst 2558 2560 2545 2622 2627
= 639 588
= 635 1
+ 484 1106
+ 626 1110
= 2632 1
+ 482 788
+ 624 811
= 2635 1
+ 482 787
+ 781 2637
+ 624 810
+ 803 2639
= 2640 838
= 2639 1
+ 482 786
+ 782 2643
+ 624 809
+ 804 2645
= 2646 860
= 2645 1
+ 482 785
+ 783 2649
+ 624 808
+ 805 2651
= 2652 882
+ 624 903
+ 807 2582
= 2654 2655
+ 682 8
+ 682 1
+ 5 2658
= 2657 2659
all 2660
spec 34 482 536
spec 2661 784 2662
spec 2656 483 2663
refl 2650
law 2665
subst 2653 2649 2548 2664 2666
+ 624 882
+ 805 2582
= 2668 2669
spec 2661 783 2662
spec 2670 785 2671
subst 2648 2650 2549 2667 2672
refl 2644
law 2674
subst 2647 2643 2549 2673 2675
+ 624 860
+ 804 2582
= 2677 2678
spec 2661 782 2662
spec 2679 786 2680
subst 2642 2644 2550 2676 2681
refl 2638
law 2683
subst 2641 2637 2550 2682 2684
+ 624 838
+ 803 2582
= 2686 2687
spec 2661 781 2662
spec 2688 787 2689
subst 2636 2638 2551 2685 2690
+ 482 1107
+ 624 1111
= 2693 2582
refl 2692
law 2695
subst 2694 1107 788 1163 2696
+ 626 1
+ 624 921
= 2698 2699
+ 682 5
+ 2701 1
= 2702 2657
all 2703
spec 23 482 536
spec 2704 483 2705
spec 2700 1106 2706
subst 2633 2692 2634 2697 2707
subst 2633 2634 2551 2691 2708
= 635 2698
refl 488
law 2711
subst 2710 487 1106 1475 2712
subst 2630 2631 2551 2709 2713
refl 718
law 2715
subst 2629 488 2551 2714 2716
subst 2547 2552 2545 2628 2717
subst 2546 718 2545 2718 2716
+ 2551 253
+ 2556 250
= 2721 1
+ 2550 253
+ 781 2723
+ 2555 250
+ 803 2725
= 2726 838
= 2725 1
+ 2549 253
+ 782 2729
+ 2554 250
+ 804 2731
= 2732 860
= 2731 1
+ 2548 253
+ 783 2735
+ 2553 250
+ 805 2737
= 2738 882
= 2737 1
+ 484 253
+ 784 2741
+ 626 250
+ 807 2743
= 2744 903
= 2743 1
+ 483 253
+ 482 2747
+ 625 250
+ 624 2749
= 2750 2582
spec 923 253 924
refl 2748
law 2753
subst 2751 2747 2540 2752 2754
spec 2700 253 2706
subst 2746 2748 2541 2755 2756
refl 2742
law 2758
subst 2745 2741 2541 2757 2759
+ 2553 1
+ 807 2698
= 2761 2762
spec 935 484 936
spec 2763 253 2764
subst 2740 2742 2542 2760 2765
refl 2736
law 2767
subst 2739 2735 2542 2766 2768
+ 2554 1
+ 805 2761
= 2770 2771
spec 950 2548 951
spec 2772 253 2773
subst 2734 2736 2543 2769 2774
refl 2730
law 2776
subst 2733 2729 2543 2775 2777
+ 2555 1
+ 804 2770
= 2779 2780
spec 965 2549 966
spec 2781 253 2782
subst 2728 2730 2544 2778 2783
refl 2724
law 2785
subst 2727 2723 2544 2784 2786
+ 2556 1
+ 803 2779
= 2788 2789
spec 980 2550 981
spec 2790 253 2791
subst 2722 2724 2545 2787 2792
+ 1 250
= 1526 2794
refl 1567
law 2796
subst 2795 488 2551 2714 2797
subst 2536 2720 2545 2793 2798
subst 2536 2545 718 2719 2799
mp 2535 2539 2800
mp 1531 2534 2801
mp 677 1525 2802
mp 643 664 2803
mp 596 623 2804
= 253 519
= 250 1
imp 2807 605
spec 97 253 536
spec 2808 519 2809
= 250 588
+ 250 0
= 1 2812
+ 253 0
add0 253
law 2815
refl 2814
law 2817
subst 2813 2814 253 2816 2818
subst 2811 0 254 774 2819
mp 2806 2810 2820
mp 592 2805 2821
mp 495 587 2822
intro 2823
= 670 1
+ 481 17
+ 670 1
= 670 2827
* 114 665
* 114 695
* 257 682
* 257 683
+ 2832 688
+ 2831 2833
+ 2830 2834
+ 2829 2835
+ 481 0
+ 670 0
= 1 2838
= 2838 1
+ 2836 0
add0 2836
law 2842
= 2838 1020
+ 2831 2832
+ 2830 2845
+ 2829 2846
+ 688 2847
* 257 806
* 254 719
* 254 720
+ 2850 2851
+ 2849 2852
+ 784 2853
+ 725 2854
= 2855 1
+ 2832 470
+ 2831 2857
+ 2830 2858
+ 2829 2859
+ 471 2860
+ 2851 665
+ 2850 2862
+ 2849 2863
+ 784 2864
+ 470 2865
= 2866 1
+ 471 2859
+ 2829 2868
+ 470 2864
+ 784 2870
+ 784 1
= 2871 2872
= 2870 1
+ 471 2858
+ 2830 2875
+ 470 2863
+ 2849 2877
+ 2849 1
= 2878 2879
= 2877 1
+ 471 2857
+ 2831 2882
+ 470 2862
+ 2850 2884
+ 2850 1
= 2885 2886
+ 2851 1
+ 470 2888
+ 470 1
+ 2851 2890
= 2889 2891
+ 665 8
+ 665 1
+ 5 2894
= 2893 2895
all 2896
spec 34 471 536
spec 2897 2832 2898
spec 2892 470 2899
refl 2883
law 2901
subst 2887 2882 2833 2900 2902
+ 470 2886
+ 2850 2890
= 2904 2905
spec 2897 2831 2898
spec 2906 2857 2907
subst 2881 2883 2834 2903 2908
refl 2876
law 2910
subst 2880 2875 2834 2909 2911
+ 470 2879
+ 2849 2890
= 2913 2914
spec 2897 2830 2898
spec 2915 2858 2916
subst 2874 2876 2835 2912 2917
refl 2869
law 2919
subst 2873 2868 2835 2918 2920
+ 470 2872
+ 784 2890
= 2922 2923
spec 2897 2829 2898
spec 2924 2859 2925
subst 2867 2869 2836 2921 2926
+ 470 2847
+ 471 2928
+ 665 2854
+ 470 2930
= 2931 2890
= 2930 1
+ 470 2846
+ 2829 2934
+ 665 2853
+ 784 2936
= 2937 2872
= 2936 1
+ 470 2845
+ 2830 2940
+ 665 2852
+ 2849 2942
= 2943 2879
= 2942 1
+ 470 2832
+ 2831 2946
+ 665 2851
+ 2850 2948
= 2949 2886
+ 1 665
= 2894 2951
spec 15 470 536
spec 2952 2832 2953
refl 2947
law 2955
subst 2950 2946 2857 2954 2956
+ 665 2886
+ 2850 2894
= 2958 2959
+ 695 8
+ 695 1
+ 5 2962
= 2961 2963
all 2964
spec 34 470 536
spec 2965 2831 2966
spec 2960 2832 2967
subst 2945 2947 2858 2957 2968
refl 2941
law 2970
subst 2944 2940 2858 2969 2971
+ 665 2879
+ 2849 2894
= 2973 2974
spec 2965 2830 2966
spec 2975 2845 2976
subst 2939 2941 2859 2972 2977
refl 2935
law 2979
subst 2938 2934 2859 2978 2980
+ 665 2872
+ 784 2894
= 2982 2983
spec 2965 2829 2966
spec 2984 2846 2985
subst 2933 2935 2860 2981 2986
refl 2929
law 2988
subst 2932 2928 2860 2987 2989
+ 725 1
+ 470 2894
= 2991 2992
+ 665 5
+ 2994 1
= 2995 2893
all 2996
spec 23 471 536
spec 2997 470 2998
spec 2993 2847 2999
subst 2856 2929 2861 2990 3000
subst 2856 2861 2836 2927 3001
+ 688 480
+ 725 669
= 3004 2991
= 669 1
+ 2830 2831
+ 2829 2832
+ 3007 3008
+ 2849 2850
+ 784 2851
+ 3010 3011
= 3012 1
+ 2829 2845
+ 2830 3014
+ 2849 2872
+ 784 2879
= 3016 3017
* 254 906
+ 3019 8
+ 3019 1
+ 5 3021
= 3020 3022
all 3023
spec 34 2830 536
spec 3024 2829 3025
spec 3018 2845 3026
+ 2831 3008
+ 2830 3028
+ 2850 3011
+ 2849 3030
= 3031 2879
+ 2850 2872
+ 784 2886
= 3033 3034
* 253 841
+ 3036 8
+ 3036 1
+ 5 3038
= 3037 3039
all 3040
spec 34 2831 536
spec 3041 2829 3042
spec 3035 2832 3043
refl 3029
law 3045
subst 3032 3028 3014 3044 3046
+ 3010 1
+ 2849 2886
= 3048 3049
+ 3019 5
+ 3051 1
= 3052 3020
all 3053
spec 23 2830 536
spec 3054 2831 3055
spec 3050 3008 3056
subst 3013 3029 3015 3047 3057
subst 3013 3015 2847 3027 3058
+ 3007 479
+ 3010 668
= 3061 3048
= 668 1
* 300 375
* 300 477
+ 3064 3065
* 305 471
+ 1207 3067
= 3068 1
+ 2829 3065
+ 784 3067
= 3071 2872
= 3067 1
* 257 1411
* 254 1413
= 3075 1221
refl 3074
law 3077
subst 3076 1411 683 1416 3078
* 1372 249
spec 1377 249 1378
* 1380 249
* 1382 366
= 3083 1249
refl 3082
law 3085
subst 3084 1380 1372 1385 3086
= 1 3083
spec 1392 249 1399
subst 3088 3082 3065 3089 3086
subst 3073 3082 3080 3087 3090
subst 3073 3080 3074 3081 3091
subst 3073 3074 2832 3079 3092
refl 3070
law 3094
subst 3072 3065 2832 3093 3095
+ 1 3067
= 3068 3097
= 1207 1
* 114 1360
= 1218 1281
refl 3100
law 3102
subst 3101 1360 665 1368 3103
* 1420 250
spec 1424 250 1425
* 1427 250
= 1246 1305
refl 3107
law 3109
subst 3108 1427 1420 1431 3110
= 1 1246
spec 1438 250 1439
subst 3112 3107 3064 3113 3110
subst 3099 3107 3105 3111 3114
subst 3099 3105 3100 3106 3115
subst 3099 3100 2829 3104 3116
refl 3066
law 3118
subst 3098 3064 2829 3117 3119
subst 3069 3070 3008 3096 3120
* 305 1325
+ 1207 1364
= 3122 3123
spec 1456 375 1457
spec 3124 477 3125
subst 3063 3066 3008 3121 3126
refl 3060
law 3128
subst 3062 479 3008 3127 3129
+ 1 668
= 669 3131
= 667 1
* 305 1344
* 631 1346
= 3135 1
* 305 474
* 305 473
+ 3137 3138
* 631 628
* 631 627
+ 3140 3141
= 3142 1
+ 2830 3138
+ 2849 3141
= 3145 2879
= 3141 1
* 257 1277
* 254 1279
= 3149 1221
refl 3148
law 3151
subst 3150 1277 682 1283 3152
* 1231 250
spec 1236 250 1243
* 1245 250
* 1247 249
= 3157 1305
refl 3156
law 3159
subst 3158 1245 1231 1251 3160
= 1 3157
spec 1258 250 1265
subst 3162 3156 3138 3163 3160
subst 3147 3156 3154 3161 3164
subst 3147 3154 3148 3155 3165
subst 3147 3148 2831 3153 3166
refl 3144
law 3168
subst 3146 3138 2831 3167 3169
+ 1 3141
= 3142 3171
= 3140 1
* 114 1217
* 257 1219
= 3175 1281
refl 3174
law 3177
subst 3176 1217 695 1227 3178
* 1287 249
spec 1292 249 1299
* 1301 249
* 1303 366
= 3183 1249
refl 3182
law 3185
subst 3184 1301 1287 1307 3186
= 1 3183
spec 1314 249 1315
subst 3188 3182 3137 3189 3186
subst 3173 3182 3180 3187 3190
subst 3173 3180 3174 3181 3191
subst 3173 3174 2830 3179 3192
refl 3139
law 3194
subst 3172 3137 2830 3193 3195
subst 3143 3144 3007 3170 3196
* 631 1449
+ 3140 1223
= 3198 3199
spec 1333 474 1334
spec 3200 473 3201
subst 3136 3139 3007 3197 3202
= 667 1223
refl 476
law 3205
subst 3204 475 1344 1466 3206
subst 3133 3134 3007 3203 3207
refl 480
law 3209
subst 3132 476 3007 3208 3210
subst 3006 3060 3009 3130 3211
subst 3006 3009 2847 3059 3212
refl 3003
law 3214
subst 3005 480 2847 3213 3215
+ 1 669
= 670 3217
spec 2952 471 2953
subst 3218 472 688 3219 760
subst 2825 3003 2848 3216 3220
subst 2825 2848 2836 3002 3221
refl 2837
law 3223
subst 2844 481 2836 3222 3224
subst 2840 2841 2836 2843 3225
subst 2839 2837 2836 3226 3224
subst 2825 2836 2837 3227 3222
subst 2828 0 17 550 3228
subst 2825 2826 489 536 3229
mp 490 2824 3230
intro 3231
* 114 1
= 3233 0
= 7 257
imp 3235 86
all 3236
imp 3237 86
imp 3238 165
imp 3234 3239
spec 445 99 536
spec 3240 17 3241
mp 295 3242 536
mp 242 3243 536
mp 469 3232 3244
intro 3245
* 250 1
= 3247 0
= 7 249
imp 3249 86
all 3250
imp 3251 86
imp 3252 165
imp 3248 3253
spec 445 253 536
spec 3254 254 3255
mp 256 3256 536
mp 467 3257 536
mp 468 3246 3258
intro 3259
s 635
+ 3261 1
= 3262 670
imp 3263 86
all 3264
imp 3265 86
= 2826 489
+ 635 114
= 2827 3268
s 691
+ 3270 1
= 3271 700
imp 3272 86
all 3273
imp 3274 86
imp 3275 3238
imp 3269 3276
+ 700 1
+ 691 5
= 3278 3279
s 728
+ 3281 1
= 3282 1552
imp 3283 86
all 3284
imp 3285 86
imp 3286 211
imp 3280 3287
all 3288
+ 1552 1
= 3290 18
+ 906 806
+ 683 682
* 1596 3293
+ 665 695
* 724 3295
+ 3294 3296
+ 3292 3297
= 238 3298
imp 3299 86
all 3300
imp 3301 86
imp 3302 211
imp 3291 3303
all 3304
all 3305
spec 247 481 536
spec 3306 488 3307
spec 3289 99 3308
spec 3277 17 3309
mp 3267 3310 536
s 1764
+ 3312 1
= 3313 1757
imp 3314 86
all 3315
imp 3316 86
imp 1749 3317
imp 1745 3318
imp 1738 3319
imp 1721 3320
imp 1720 3321
imp 1718 3322
imp 1675 3323
imp 1657 3324
imp 1655 3325
imp 1653 3326
s 1873
+ 3328 1
= 3329 1866
imp 3330 86
all 3331
imp 3332 86
imp 211 3333
imp 1857 3334
imp 1850 3335
imp 296 3336
imp 252 3337
imp 1839 3338
imp 1796 3339
imp 1649 3340
imp 1651 3341
imp 1781 3342
all 3343
s 1984
+ 3345 1
= 3346 1975
imp 3347 86
all 3348
imp 3349 86
imp 211 3350
imp 1965 3351
imp 1961 3352
imp 296 3353
imp 1951 3354
imp 1949 3355
imp 1906 3356
imp 1655 3357
imp 1653 3358
imp 1891 3359
all 3360
all 3361
s 2081
+ 3363 1
= 3364 2071
imp 3365 86
all 3366
imp 3367 86
imp 211 3368
imp 325 3369
imp 1606 3370
imp 296 3371
imp 295 3372
imp 2061 3373
imp 2018 3374
imp 1651 3375
imp 1781 3376
imp 2003 3377
all 3378
all 3379
all 3380
s 2181
+ 3382 1
= 3383 2172
imp 3384 86
all 3385
imp 3386 86
imp 211 3387
imp 325 3388
imp 1698 3389
imp 296 3390
imp 295 3391
imp 2162 3392
imp 2121 3393
imp 2103 3394
imp 1891 3395
imp 2101 3396
all 3397
all 3398
all 3399
all 3400
s 2269
+ 3402 1
= 3403 2260
imp 3404 86
all 3405
imp 3406 86
imp 211 3407
imp 325 3408
imp 1819 3409
imp 296 3410
imp 295 3411
imp 2254 3412
imp 2217 3413
imp 259 3414
imp 2003 3415
imp 2202 3416
all 3417
all 3418
all 3419
all 3420
all 3421
s 2353
+ 3423 1
= 3424 2345
imp 3425 86
all 3426
imp 3427 86
imp 211 3428
imp 325 3429
imp 1929 3430
imp 296 3431
imp 295 3432
imp 2340 3433
imp 2306 3434
imp 259 3435
imp 2293 3436
imp 2291 3437
all 3438
all 3439
all 3440
all 3441
all 3442
all 3443
s 2417
+ 3445 1
= 3446 2411
imp 3447 86
all 3448
imp 3449 86
imp 211 3450
imp 325 3451
imp 2041 3452
imp 296 3453
imp 295 3454
imp 2408 3455
imp 2385 3456
imp 259 3457
imp 256 3458
imp 2376 3459
all 3460
all 3461
all 3462
all 3463
all 3464
all 3465
all 3466
s 2489
+ 3468 1
= 3469 2483
imp 3470 86
all 3471
imp 3472 86
imp 211 3473
imp 325 3474
imp 2480 3475
imp 296 3476
imp 295 3477
imp 2473 3478
imp 2450 3479
imp 259 3480
imp 256 3481
imp 2441 3482
all 3483
all 3484
all 3485
all 3486
all 3487
all 3488
all 3489
all 3490
spec 404 305 2513
spec 3491 300 3492
spec 3467 326 3493
spec 3444 366 3494
spec 3422 249 3495
spec 3401 250 3496
spec 3381 253 3497
spec 3362 254 3498
spec 3344 257 3499
spec 3327 114 3500
mp 1651 3501 536
mp 1649 3502 536
mp 252 3503 536
mp 1648 3504 536
mp 1626 3505 536
mp 256 3506 536
mp 259 3507 536
mp 1581 3508 536
mp 287 3509 536
mp 293 3510 536
mp 3266 3311 3511
mp 242 3260 3512
intro 3513
= 203 249
imp 3515 86
all 3516
imp 3517 86
imp 3518 3252
spec 213 253 536
spec 3519 254 3520
mp 287 3521 536
mp 467 3514 3522
intro 3523
intro 3524
intro 3525
intro 3526
intro 3527
intro 3528
intro 3529
intro 3530
intro 3531
intro 3532
intro 3533
intro 3534
intro 3535
intro 3536
gen 3537
gen 3538
gen 3539
gen 3540
gen 3541
gen 3542
gen 3543
gen 3544
gen 3545
gen 3546
gen 3547
gen 3548
gen 3549
gen 3550
intro 3551
intro 3552
mp 433 536 536
intro 3554
intro 3555
mp 435 536 3556
intro 3557
dne 3558
intro 3559
mp 461 3553 3560
intro 3561
+ 237 5
+ 3563 1
= 3564 18
imp 3565 86
all 3566
imp 3567 86
+ 218 5
+ 3569 1
= 3570 122
imp 3571 86
all 3572
imp 3573 86
imp 3574 223
+ 288 5
+ 3576 1
= 3577 18
imp 3578 86
all 3579
imp 3580 86
= 289 17
imp 3582 86
all 3583
imp 3584 86
imp 3581 3585
all 3586
spec 140 142 536
spec 3587 5 3588
spec 3575 1 3589
= 3564 447
imp 3591 86
all 3592
imp 3593 86
+ 218 17
+ 3595 1
= 3596 224
imp 3597 86
all 3598
imp 3599 86
= 225 5
imp 3601 86
all 3602
imp 3603 86
= 3596 5
imp 3605 86
all 3606
imp 3607 86
imp 3604 3608
imp 3600 3609
+ 288 99
+ 3611 1
= 3612 17
imp 3613 86
all 3614
imp 3615 86
= 3612 5
imp 3617 86
all 3618
imp 3619 86
imp 95 3620
imp 3616 3621
all 3622
s 25
spec 112 143 536
spec 3623 3624 3625
spec 3610 8 3626
= 143 3624
= 3563 1
imp 3629 3608
spec 97 143 536
spec 3630 3624 3631
s 100
= 238 3633
spec 11 17 536
spec 3634 1 3635
mp 3628 3632 3636
mp 3594 3627 3637
mp 452 3638 536
mp 3568 3590 3639
intro 3640
gen 3641
gen 3642
gen 3643
mp 460 3562 3644
intro 3645
imp 438 86
= 61 0
spec 441 1 536
spec 440 5 3649
* 5 17
= 3651 1
= 1 66
* 1 17
= 67 3654
spec 63 5 536
spec 3655 1 3656
refl 56
law 3658
subst 3653 56 61 3657 3659
subst 3652 56 0 536 3660
mp 3648 3650 3661
= 0 5
= 817 17
imp 3664 86
all 3665
imp 3666 86
= 817 5
imp 3668 86
all 3669
imp 3670 86
= 0 1
imp 3672 86
imp 3671 3673
spec 163 0 536
spec 3674 5 3675
= 817 6
imp 3677 86
all 3678
imp 3679 86
= 817 142
imp 3681 86
all 3682
imp 3683 86
imp 160 3671
imp 3684 3685
imp 95 3671
imp 3667 3687
all 3688
spec 112 51 536
spec 3689 167 3690
spec 3686 5 3691
imp 89 3680
spec 149 0 536
spec 3693 1 3694
spec 89 1 536
mp 89 3695 3696
mp 3680 3692 3697
mp 211 3698 536
mp 3667 3676 3699
= 1 17
refl 5
law 3702
subst 3701 5 0 536 3703
mp 3663 3700 3704
intro 3705
mp 3647 3662 3706
intro 3707
intro 3708
gen 3709
gen 3710
mp 446 3646 3711
intro 3712
spec 172 1 536
mp 166 3714 536
* 0 167
= 190 3716
* 99 167
= 3718 3716
= 99 0
imp 3719 3720
* 114 167
= 3722 191
= 114 5
imp 3723 3724
all 3725
spec 199 17 536
spec 3726 0 3727
spec 3721 1 3728
mp 3717 3729 536
intro 3730
* 99 6
= 3732 1
= 294 1
* 0 6
= 1 3735
spec 49 167 536
refl 3716
law 3738
subst 3736 3716 0 3737 3739
subst 3734 0 3716 3740 536
* 99 1
= 3732 3742
subst 3701 5 167 536 3703
refl 190
law 3745
subst 3743 167 5 3744 3746
subst 3733 66 3716 3741 3747
mp 3717 3731 3748
mp 469 536 3749
intro 3750
gen 3751
mp 170 3715 3752
intro 3753
dne 3754
intro 3755
intro 3756
gen 3757
gen 3758
mp 442 3713 3759
intro 3760
mp 405 536 536
intro 3762
intro 3763
mp 435 536 3764
intro 3765
dne 3766
intro 3767
mp 437 3761 3768
intro 3769
imp 108 86
= 7 99
imp 3772 86
all 3773
imp 3774 86
imp 3771 3775
spec 216 5 536
spec 3776 1 3777
+ 535 1
= 3779 534
imp 3780 86
all 3781
imp 3782 86
spec 155 18 536
+ 114 5
+ 3785 1
= 3786 534
imp 3787 86
all 3788
imp 3789 86
= 3779 3785
imp 3791 86
all 3792
imp 3793 86
+ 257 17
= 497 3795
imp 3796 86
all 3797
imp 3798 86
+ 3795 1
= 3800 5
imp 3801 86
all 3802
imp 3803 86
= 497 5
imp 3805 86
all 3806
imp 3807 86
imp 3804 3808
imp 3799 3809
= 504 17
imp 3811 86
all 3812
imp 3813 86
imp 95 516
imp 3814 3815
all 3816
s 18
spec 112 3818 536
spec 3817 100 3819
spec 3810 18 3820
= 219 257
imp 3822 86
all 3823
imp 3824 86
= 497 644
imp 3826 86
all 3827
imp 3828 86
imp 108 3829
imp 3825 3830
s 3795
+ 3832 1
= 3833 653
imp 3834 86
all 3835
imp 3836 86
imp 95 3837
imp 293 3838
all 3839
= 609 99
imp 3841 86
all 3842
imp 3843 86
+ 254 17
s 3845
+ 3846 1
= 3847 122
imp 3848 86
all 3849
imp 3850 86
imp 95 3851
imp 3844 3852
all 3853
all 3854
spec 234 17 536
spec 3855 99 3856
spec 3840 5 3857
spec 3831 1 3858
mp 242 3859 536
mp 95 3860 536
mp 3794 3821 3861
= 3785 1
imp 3863 3804
spec 97 100 536
spec 3864 18 3865
mp 236 3866 536
mp 3790 3862 3867
mp 3783 3784 3868
intro 3869
mp 174 3778 3870
intro 3871
intro 3872
gen 3873
gen 3874
gen 3875
gen 3876
mp 248 3770 3877
intro 3878
= 3596 122
imp 3880 86
all 3881
imp 3882 86
= 225 3595
imp 3884 86
all 3885
imp 3886 86
+ 257 99
s 3888
+ 3889 1
= 3890 3611
imp 3891 86
all 3892
imp 3893 86
= 3890 5
imp 3895 86
all 3896
imp 3897 86
imp 3620 3898
imp 3894 3899
+ 254 114
s 3901
+ 3902 1
= 3903 17
imp 3904 86
all 3905
imp 3906 86
= 3903 5
imp 3908 86
all 3909
imp 3910 86
imp 95 3911
imp 3907 3912
all 3913
spec 112 447 536
spec 3914 3563 3915
spec 3900 25 3916
= 447 3563
= 224 1
imp 3919 3898
spec 97 447 536
spec 3920 3563 3921
= 1 3595
= 219 545
spec 11 99 536
spec 3924 5 3925
refl 3563
law 3927
subst 3923 3563 447 3926 3928
mp 3918 3922 3929
mp 3887 3917 3930
= 289 114
imp 3932 86
all 3933
imp 3934 86
= 3612 3785
imp 3936 86
all 3937
imp 3938 86
imp 108 3939
imp 3935 3940
= 609 257
imp 3942 86
all 3943
imp 3944 86
+ 608 17
+ 3946 1
= 3947 644
imp 3948 86
all 3949
imp 3950 86
imp 95 3951
imp 3945 3952
all 3953
= 463 99
imp 3955 86
all 3956
imp 3957 86
+ 462 17
+ 3959 1
= 3960 122
imp 3961 86
all 3962
imp 3963 86
imp 95 3964
imp 3958 3965
all 3966
all 3967
spec 131 237 536
spec 3968 17 3969
spec 3954 5 3970
spec 3941 1 3971
mp 223 3972 536
mp 95 3973 536
mp 3883 3931 3974
intro 3975
intro 3976
gen 3977
gen 3978
gen 3979
gen 3980
mp 235 3879 3981
intro 3982
= 1 5
imp 3984 86
spec 184 1 536
spec 183 5 3986
= 8 99
imp 3988 86
all 3989
imp 3990 86
imp 3771 3991
spec 180 5 536
spec 3992 1 3993
mp 174 3994 536
mp 178 3987 3995
= 17 1
imp 3997 108
spec 97 5 536
spec 3998 1 3999
refl 1
law 4001
subst 3984 1 5 536 4002
mp 91 4000 4003
mp 95 536 4004
intro 4005
mp 3985 3996 4006
intro 4007
gen 4008
gen 4009
mp 217 3983 4010
intro 4011
= 7 202
imp 4013 86
all 4014
imp 4015 86
+ 51 17
s 4017
= 143 4018
imp 4019 86
all 4020
imp 4021 86
+ 4018 1
= 4023 5
imp 4024 86
all 4025
imp 4026 86
imp 4027 160
imp 4022 4028
= 238 5
imp 4030 86
all 4031
imp 4032 86
imp 95 4033
imp 456 4034
all 4035
s 817
spec 112 167 536
spec 4036 4037 4038
spec 4029 5 4039
= 8 201
imp 4041 86
all 4042
imp 4043 86
spec 149 1 536
spec 148 817 4045
+ 1 51
= 4047 817
spec 4042 51 536
spec 15 1 536
spec 14 51 4050
mp 4048 4049 4051
intro 4052
mp 4044 4046 4053
mp 4016 4040 4054
mp 207 4055 536
intro 4056
gen 4057
gen 4058
mp 214 4012 4059
intro 4060
imp 104 86
= 191 190
= 25 99
imp 4064 86
all 4065
imp 4066 86
= 100 114
imp 4068 86
all 4069
imp 4070 86
= 190 3718
= 17 99
imp 4072 4073
imp 4071 4074
= 115 17
imp 4076 86
all 4077
imp 4078 86
= 3718 191
= 99 5
imp 4080 4081
imp 4079 4082
all 4083
spec 196 5 536
spec 4084 17 4085
spec 4075 1 4086
= 115 5
imp 4088 86
all 4089
imp 4090 86
imp 4091 86
= 8 114
imp 4093 86
all 4094
imp 4095 86
imp 4092 4096
spec 180 17 536
spec 4097 5 4098
mp 4062 4099 536
mp 4067 4087 4100
= 1 3732
subst 4102 190 191 536 3746
mp 4063 4101 4103
subst 3701 5 17 4104 3703
mp 37 536 4105
intro 4106
= 3718 190
= 99 17
imp 4108 4109
imp 119 4110
= 822 17
imp 4112 86
all 4113
imp 4114 86
imp 4115 3725
all 4116
spec 196 17 536
spec 4117 5 4118
spec 4111 1 4119
mp 104 4120 536
mp 192 4121 536
mp 37 536 4122
intro 4123
mp 4062 4107 4124
intro 4125
dne 4126
intro 4127
gen 4128
gen 4129
gen 4130
mp 200 4061 4131
intro 4132
* 1 6
= 4134 0
= 114 1
= 114 115
subst 3984 1 0 536 4002
= 1 551
refl 564
law 4140
subst 4139 564 99 568 4141
subst 4137 0 1 4138 4142
subst 4136 100 17 536 4143
intro 4144
+ 61 1
= 4146 0
+ 3651 1
= 4148 0
imp 4149 165
spec 188 61 536
spec 4150 1 4151
+ 3651 5
= 4153 1
* 5 142
= 1 4155
mulS 1 5
law 4157
refl 4134
law 4159
subst 4156 4134 4146 4158 4160
subst 4154 4134 0 536 4161
mp 4147 4152 4162
mp 165 4145 4163
intro 4164
+ 3732 4134
+ 3732 0
= 4166 4167
+ 1 4155
= 4169 1020
= 4155 0
imp 4170 4171
* 17 237
+ 1 4173
= 4174 13
= 4173 5
imp 4175 4176
all 4177
spec 46 4134 536
spec 4178 0 4179
spec 4172 3732 4180
* 114 142
+ 4182 4155
= 4183 1
* 100 6
* 3785 142
= 4186 1
* 17 6
* 99 142
= 4189 1
+ 4182 0
= 1 4191
add0 3732
law 4193
refl 4167
law 4195
subst 4192 4167 3732 4194 4196
= 1 4182
refl 3732
law 4199
subst 4198 3732 4188 536 4200
subst 4190 3732 4167 4197 4201
* 1 142
= 4186 4203
refl 4185
law 4205
subst 4204 100 17 536 4206
subst 4187 4188 4167 4202 4207
* 5 99
+ 4209 99
+ 61 4210
+ 1 4211
= 1 4186
+ 1 99
* 4214 201
+ 5 114
* 4216 4017
= 4217 1
+ 1 61
+ 4219 4210
+ 5 3651
+ 4221 1
+ 5 4148
= 4222 4223
spec 23 1 536
spec 22 61 4225
spec 4224 4210 4226
* 1 201
* 99 201
+ 4228 4229
* 5 4017
* 114 4017
+ 4231 4232
= 4233 1
+ 4219 4229
+ 4221 4232
= 4236 4222
= 4232 1
+ 99 4209
spec 558 4209 559
* 99 51
* 99 5
+ 4241 4242
* 114 51
* 114 17
+ 4244 4245
= 4246 1
+ 99 4242
+ 114 4245
= 4249 115
* 1 114
= 3233 4251
spec 63 99 536
spec 4252 5 4253
refl 4248
law 4255
subst 4250 4242 4209 4254 4256
+ 1 4245
= 4246 4258
spec 53 99 536
refl 4243
law 4261
subst 4259 4241 99 4260 4262
subst 4247 4248 4239 4257 4263
* 114 817
+ 4244 3233
= 4265 4266
* 257 8
* 257 5
+ 4269 1281
= 4268 4270
all 4271
spec 71 99 536
spec 4272 51 4273
spec 4267 5 4274
subst 4238 4243 4239 4264 4275
subst 4238 4239 4210 4240 4276
refl 4235
law 4278
subst 4237 4229 4210 4277 4279
+ 1 4232
= 4233 4281
= 4231 1
+ 52 61
* 5 51
+ 4285 3651
+ 1 3651
= 4286 4287
spec 53 1 536
refl 4284
law 4290
subst 4288 52 1 4289 4291
* 5 817
+ 4285 56
= 4293 4294
spec 71 1 536
spec 70 51 4296
spec 4295 5 4297
subst 4283 4284 4219 4292 4298
refl 4230
law 4300
subst 4282 4228 4219 4299 4301
subst 4234 4235 4220 4280 4302
* 4216 1
+ 56 3233
= 4304 4305
spec 77 1 536
spec 76 99 4307
spec 4306 201 4308
subst 4218 4230 4220 4303 4309
subst 4218 4220 4212 4227 4310
* 4214 6
* 4216 142
= 4313 4304
= 142 1
+ 5 51
= 25 42
spec 15 5 536
spec 4317 51 4318
+ 17 51
= 1 4320
= 4320 1
+ 5 0
s 4323
+ 17 0
s 4325
= 4326 167
add0 5
law 4328
refl 4324
law 4330
subst 4327 4323 5 4329 4331
addS 5 0
law 4333
subst 4322 4324 6 4332 4334
refl 4316
law 4336
subst 4321 4316 6 4335 4337
subst 4315 4316 201 4319 4338
refl 4312
law 4340
subst 4314 6 201 4339 4341
spec 558 1 559
subst 4204 100 4214 4343 4206
subst 4187 4312 4215 4342 4344
subst 4187 4215 4212 4311 4345
subst 4213 4185 4212 4346 4206
+ 4210 4219
* 17 114
+ 4349 114
+ 4350 4221
= 4351 1
+ 61 99
+ 1 4353
+ 4209 4354
+ 3651 114
+ 5 4356
+ 4349 4357
= 4358 1
+ 4209 4353
+ 1 4360
+ 4349 4356
+ 5 4362
= 4363 8
+ 4349 4148
+ 4349 1
+ 3651 4366
= 4365 4367
* 99 257
+ 4369 8
+ 4369 1
+ 5 4371
= 4370 4372
all 4373
spec 34 4209 536
spec 4374 61 4375
spec 4368 99 4376
refl 4361
law 4378
subst 4364 4360 4211 4377 4379
+ 4349 8
+ 5 4366
= 4381 4382
spec 4374 1 4375
spec 4383 4353 4384
subst 4359 4361 4212 4380 4385
+ 99 4219
+ 4209 4387
+ 114 4221
+ 4349 4389
= 4390 4366
= 4389 1
+ 99 61
+ 1 4393
+ 114 3651
+ 5 4395
= 4396 8
spec 558 61 559
refl 4394
law 4399
subst 4397 4393 4353 4398 4400
+ 114 8
+ 5 115
= 4402 4403
spec 825 1 826
spec 4404 61 4405
subst 4392 4394 4354 4401 4406
refl 4388
law 4408
subst 4391 4387 4354 4407 4409
+ 4350 1
+ 4349 115
= 4411 4412
+ 4369 5
+ 4414 1
= 4415 4370
all 4416
spec 23 4209 536
spec 4417 99 4418
spec 4413 4219 4419
subst 4352 4388 4355 4410 4420
subst 4352 4355 4212 4386 4421
+ 4210 4134
+ 4350 4155
= 4424 4411
= 4155 1
= 4155 56
subst 4427 6 201 4339 4160
subst 4426 4228 4219 4299 4428
refl 4423
law 4430
subst 4425 4134 4219 4429 4431
= 4183 4169
= 4182 1
= 4182 3233
subst 4435 6 201 4339 4200
subst 4434 4229 4210 4277 4436
refl 4166
law 4438
subst 4433 3732 4210 4437 4439
subst 4184 4423 4348 4432 4440
subst 4184 4348 4212 4422 4441
subst 4184 4212 4185 4347 4442
subst 4184 4185 4167 4208 4443
mp 4168 4181 4444
mp 4135 4165 4445
mp 4109 536 4446
intro 4447
gen 4448
mp 103 536 4449
intro 4450
dne 4451
intro 4452
intro 4453
gen 4454
gen 4455
gen 4456
mp 197 4133 4457
intro 4458
+ 5 167
= 4460 0
= 167 0
imp 4461 4462
imp 187 4463
all 4464
= 1020 0
= 0 0
imp 4466 4467
ind 187
refl 0
law 4470
intro 4471
mp 4468 4469 4472
= 9 0
nz 8
law 4475
= 3818 1
+ 17 6
= 1 4478
addS 5 1
law 4480
refl 4460
law 4482
subst 4479 4460 9 4481 4483
subst 4477 4460 0 536 4484
mp 4474 4476 4485
intro 4486
dne 4487
intro 4488
intro 4489
gen 4490
mp 4465 4473 4491
gen 4492
mp 189 4459 4493
intro 4494
spec 221 1 536
= 3569 1
= 1 120
refl 122
law 4499
subst 4498 122 17 536 4500
subst 547 17 122 4501 549
= 3569 115
+ 51 4214
+ 99 167
+ 114 6
= 1 4506
= 4506 1
+ 99 817
+ 114 201
= 4510 1
+ 51 100
+ 51 3785
= 4513 817
refl 4512
law 4515
subst 4514 100 4214 4343 4516
spec 820 1 827
subst 4511 4512 4504 4517 4518
= 4506 115
= 6 1
= 1 4316
= 4316 1
s 1020
= 4324 167
add0 1
law 4526
refl 4524
law 4528
subst 4525 1020 1 4527 4529
addS 1 0
law 4531
subst 4523 4524 167 4530 4532
refl 4047
law 4534
subst 4522 4047 167 4533 4535
subst 4521 4047 817 4051 4536
refl 4505
law 4538
subst 4520 167 817 4537 4539
subst 4508 4509 4504 4519 4540
subst 4507 4505 4504 4541 4539
+ 319 1
+ 51 114
+ 4544 5
= 4545 1
+ 4544 1
= 4547 819
+ 201 1
+ 51 8
= 4549 4550
all 4551
spec 23 51 536
spec 4552 99 4553
spec 4548 1 4554
subst 4546 4512 4504 4517 4555
= 3569 13
refl 238
law 4558
subst 4557 237 319 578 4559
subst 4497 4543 4504 4556 4560
subst 4497 4504 4505 4542 4561
subst 4503 167 5 3744 4562
subst 4497 122 17 4502 4563
mp 453 4496 4564
intro 4565
mp 223 536 4566
intro 4567
gen 4568
mp 170 3715 4569
intro 4570
dne 4571
mp 456 536 4572
intro 4573
= 99 1
= 99 100
= 1 564
add0 17
law 4578
refl 4325
law 4580
subst 4577 4325 17 4579 4581
subst 4576 0 1 4138 4582
subst 4575 25 5 536 4583
mp 37 536 4584
intro 4585
dne 4586
mp 456 536 4587
intro 4588
mp 166 4574 4589
intro 4590
dne 4591
mp 456 536 4592
intro 4593
gen 4594
mp 94 536 4595
intro 4596
dne 4597
intro 4598
intro 4599
gen 4600
gen 4601
mp 185 4495 4602
intro 4603
imp 160 86
= 8 142
imp 4606 86
all 4607
imp 4608 86
imp 4605 4609
all 4610
imp 180 4611
all 4612
imp 89 86
imp 186 86
all 4615
imp 4616 86
imp 4614 4617
all 4618
ind 180
mp 89 536 3696
intro 4621
dne 4622
intro 4623
gen 4624
mp 4619 4620 4625
= 25 237
imp 4627 86
all 4628
imp 4629 86
= 8 218
imp 4631 86
all 4632
imp 4633 86
spec 148 17 4045
spec 4097 1 536
= 219 5
imp 4637 86
all 4638
imp 4639 86
= 219 6
imp 4641 86
all 4642
imp 4643 86
imp 4091 4644
spec 149 17 536
spec 4645 1 4646
mp 108 4647 536
subst 4640 167 5 3744 4648
mp 456 536 4649
intro 4650
mp 3771 4636 4651
mp 3991 4635 4652
subst 4634 167 5 3744 4653
mp 4630 536 4654
intro 4655
gen 4656
mp 170 3715 4657
intro 4658
dne 4659
mp 4609 536 4660
intro 4661
= 8 237
imp 4663 86
all 4664
imp 4665 86
spec 89 6 536
subst 4666 0 1 4138 4667
mp 4609 536 4668
intro 4669
mp 166 4662 4670
intro 4671
dne 4672
intro 4673
gen 4674
intro 4675
gen 4676
mp 4613 4626 4677
mp 181 4604 4678
intro 4679
imp 4462 86
= 6 167
imp 4682 86
all 4683
imp 4684 86
imp 4681 4685
imp 172 4686
all 4687
imp 4467 86
= 0 167
imp 4690 86
all 4691
imp 4692 86
imp 4689 4693
ind 172
mp 4467 536 4471
intro 4696
dne 4697
intro 4698
mp 4694 4695 4699
= 167 167
spec 4683 1 536
refl 167
law 4703
mp 4701 4702 4704
intro 4705
intro 4706
intro 4707
gen 4708
mp 4688 4700 4709
mp 173 4680 4710
intro 4711
= 143 17
imp 4713 86
all 4714
imp 4715 86
spec 155 5 536
= 219 17
imp 4718 86
all 4719
imp 4720 86
imp 95 4640
imp 4721 4722
all 4723
spec 112 6 536
spec 4724 1 4725
spec 4035 5 4726
mp 160 4727 536
spec 97 1 536
spec 96 5 4729
subst 3701 5 1 536 3703
mp 3984 4730 4731
mp 178 4728 4732
mp 4716 4717 4733
intro 4734
intro 4735
gen 4736
gen 4737
mp 164 4712 4738
intro 4739
nz 1
law 4741
= 4460 4323
+ 1 6
= 4744 1020
= 6 0
imp 4745 4746
+ 1 142
= 4748 13
= 142 5
imp 4749 4750
all 4751
spec 46 167 536
spec 4752 0 4753
spec 4747 5 4754
= 4478 1
+ 142 5
= 4757 1
= 1 4325
refl 4323
law 4760
subst 4759 4323 5 4329 4761
subst 4758 5 4323 4762 536
+ 51 13
= 1 4757
+ 4017 5
= 4766 1
+ 51 18
= 4768 817
spec 4317 1 4318
refl 4550
law 4771
subst 4769 8 13 4770 4772
+ 4017 1
+ 51 25
= 4774 4775
spec 4552 5 4553
spec 4776 1 4777
subst 4767 4550 4764 4773 4778
= 4757 13
refl 7
law 4781
subst 4780 6 201 4339 4782
subst 4758 4549 4764 4779 4783
subst 4765 7 4764 4784 4782
+ 5 817
+ 17 201
= 4787 1
+ 17 817
= 4789 4775
+ 99 8
+ 5 100
= 4791 4792
all 4793
spec 34 5 536
spec 4794 51 4795
spec 4790 1 4796
subst 4788 4550 4764 4773 4797
= 4478 25
subst 4799 167 817 4537 4483
subst 4756 4786 4764 4798 4800
subst 4756 4764 7 4785 4801
subst 4756 7 4323 4763 4802
mp 4743 4755 4803
mp 4462 4742 4804
mp 86 536 4805
intro 4806
gen 4807
mp 153 536 4808
intro 4809
dne 4810
intro 4811
gen 4812
mp 156 4740 4813
intro 4814
= 238 142
imp 4816 86
all 4817
imp 4818 86
spec 4817 1 536
= 3563 167
= 1 122
refl 25
law 4823
subst 4822 25 5 536 4824
subst 3701 5 25 4825 3703
+ 51 42
= 1 447
= 447 1
+ 42 51
+ 5 99
+ 4831 51
= 4832 1
+ 1 4017
= 4786 4550
spec 34 1 536
spec 33 51 4836
spec 4835 17 4837
+ 1 4320
+ 5 556
= 4840 8
= 100 4214
spec 15 17 536
spec 4842 51 4843
refl 4839
law 4845
subst 4841 4320 4017 4844 4846
+ 4831 1
= 4848 4792
spec 22 17 4225
spec 4849 51 4850
subst 4833 4839 4834 4847 4851
subst 4833 4834 4827 4838 4852
s 42
= 1 4832
+ 42 0
s 4856
+ 4831 0
s 4858
= 4859 167
add0 42
law 4861
refl 4857
law 4863
subst 4860 4856 42 4862 4864
addS 42 0
law 4866
subst 4833 4857 4854 4865 4867
refl 4830
law 4869
subst 4855 4830 4854 4868 4870
= 447 167
spec 4842 1 4843
refl 3624
law 4874
subst 4872 25 42 4873 4875
subst 4829 4854 4830 4871 4876
subst 4829 4830 4827 4853 4877
subst 4828 3624 4827 4878 4875
+ 319 5
= 4880 1
+ 51 122
= 4882 817
refl 4775
law 4884
subst 4883 25 42 4873 4885
= 4543 4512
spec 4552 17 4553
spec 4887 1 4888
subst 4881 4775 4827 4886 4889
= 3563 13
= 237 1
= 1 556
= 556 1
= 565 167
refl 4326
law 4896
subst 4895 4325 17 4579 4897
addS 17 0
law 4899
subst 4894 4326 142 4898 4900
refl 4320
law 4902
subst 4893 4320 142 4901 4903
subst 4892 4320 4017 4844 4904
refl 143
law 4906
subst 4891 142 4017 4905 4907
subst 3629 4774 4827 4890 4908
subst 3629 4827 3624 4879 4909
subst 4821 25 5 4826 4910
mp 144 4820 4911
intro 4912
mp 4819 536 4913
intro 4914
gen 4915
mp 94 536 4916
intro 4917
dne 4918
intro 4919
gen 4920
gen 4921
mp 150 4815 4922
intro 4923
spec 117 1 536
+ 100 5
= 4926 18
= 3786 100
= 3785 99
imp 4928 4929
= 3800 8
= 3795 5
imp 4931 4932
all 4933
spec 40 100 536
spec 4934 17 4935
spec 4930 5 4936
+ 3785 17
= 4938 1
+ 1 4831
+ 120 5
= 1 4941
= 4941 1
+ 17 114
+ 4944 5
= 4945 1
+ 5 4214
spec 4794 1 4795
spec 32 99 4948
+ 17 3785
= 4950 25
refl 4792
law 4952
subst 4951 100 4214 4343 4953
+ 4944 1
+ 17 115
= 4955 4956
= 133 4791
all 4958
spec 23 5 536
spec 4959 99 4960
spec 4957 1 4961
subst 4946 4792 4947 4954 4962
subst 4946 4947 4940 4949 4963
= 4941 13
spec 558 5 559
refl 133
law 4967
subst 4965 122 4831 4966 4968
subst 4943 4848 4940 4964 4969
subst 4942 133 4940 4970 4968
+ 4214 5
+ 4216 17
= 4973 1
+ 1 122
+ 5 120
= 4976 8
refl 4975
law 4978
subst 4977 122 4831 4966 4979
+ 4216 1
= 4981 4403
spec 22 99 4225
spec 4982 5 4983
subst 4974 4975 4940 4980 4984
= 4938 42
refl 4926
law 4987
subst 4986 100 4214 4343 4988
subst 4939 4972 4940 4985 4989
subst 4939 4940 133 4971 4990
subst 4939 133 18 536 4991
mp 4927 4937 4992
mp 101 4925 4993
intro 4994
mp 119 536 4995
intro 4996
gen 4997
mp 136 536 4998
intro 4999
dne 5000
intro 5001
gen 5002
gen 5003
gen 5004
mp 141 4924 5005
intro 5006
+ 3888 1
= 5008 120
imp 5009 86
all 5010
imp 5011 86
+ 3901 1
= 5013 3888
imp 5014 86
all 5015
imp 5016 86
+ 3888 8
= 5018 120
spec 5015 8 536
+ 3901 18
= 5021 4214
= 1 257
= 1 3845
refl 644
law 5025
subst 5024 644 114 536 5026
refl 114
law 5028
subst 5023 114 644 5027 5029
+ 3845 1
= 5021 5031
= 1 3785
refl 100
law 5034
subst 5033 100 17 536 5035
subst 547 17 100 5036 549
= 5021 1
+ 99 257
+ 5 5039
+ 1 5040
+ 644 100
+ 3845 3785
= 1 5043
= 5043 1
+ 5 257
+ 5046 4214
+ 17 254
+ 5048 4216
= 5049 1
+ 1 5039
+ 5 5051
spec 32 5039 4948
+ 257 4214
+ 5 5054
+ 254 4216
+ 17 5056
= 5057 25
= 5056 1
+ 1 3888
+ 5 3901
= 5061 8
+ 254 1
+ 1 254
= 5063 5064
spec 15 257 536
spec 5065 99 5066
refl 5060
law 5068
subst 5062 3888 5039 5067 5069
+ 254 8
+ 5 5063
= 5071 5072
+ 253 8
+ 253 1
+ 5 5075
= 5074 5076
all 5077
spec 34 257 536
spec 5078 1 5079
spec 5073 99 5080
subst 5059 5060 5051 5070 5081
refl 5055
law 5083
subst 5058 5054 5051 5082 5084
+ 5048 1
+ 17 5063
= 5086 5087
spec 4959 257 4960
spec 5088 4214 5089
subst 5050 5055 5052 5085 5090
subst 5050 5052 5041 5053 5091
+ 5046 100
+ 5048 3785
= 5094 5086
refl 5093
law 5096
subst 5095 100 4214 4343 5097
+ 1 3785
= 5043 5099
spec 5065 5 5066
refl 5042
law 5102
subst 5100 644 5046 5101 5103
subst 5045 5093 5047 5098 5104
subst 5045 5047 5041 5092 5105
subst 5044 5042 5041 5106 5103
+ 5039 13
+ 114 254
+ 5 17
+ 5109 5110
= 5111 1
+ 1 5046
+ 99 5113
+ 5 5048
+ 114 5115
= 5116 1
+ 99 5046
+ 1 5118
+ 114 5048
+ 5 5120
= 5121 8
+ 114 25
= 5123 4956
spec 825 5 826
spec 5124 257 5125
refl 5119
law 5127
subst 5122 5118 5040 5126 5128
spec 4404 5046 4405
subst 5117 5119 5041 5129 5130
+ 257 13
+ 99 5132
+ 254 5110
+ 114 5134
= 5135 115
= 5134 1
+ 1 644
+ 5 3845
= 5139 8
refl 5138
law 5141
subst 5140 644 5046 5101 5142
spec 5073 5 5080
subst 5137 5138 5113 5143 5144
refl 5133
law 5146
subst 5136 5132 5113 5145 5147
+ 5109 1
+ 114 5063
= 5149 5150
spec 994 257 995
spec 5151 13 5152
subst 5112 5133 5114 5148 5153
subst 5112 5114 5041 5131 5154
+ 5039 8
+ 5109 18
= 5157 5149
refl 5156
law 5159
subst 5158 8 13 4770 5160
+ 1 18
= 5021 5162
refl 5018
law 5164
subst 5163 3888 5039 5067 5165
subst 5038 5156 5108 5161 5166
subst 5038 5108 5041 5155 5167
subst 5038 5041 5042 5107 5168
subst 5032 100 17 5037 5169
subst 5022 644 114 5030 5170
mp 5019 5020 5171
intro 5172
mp 5017 536 5173
intro 5174
gen 5175
mp 103 536 5176
intro 5177
dne 5178
mp 5012 536 5179
intro 5180
gen 5181
mp 118 536 5182
intro 5183
dne 5184
intro 5185
intro 5186
gen 5187
gen 5188
gen 5189
gen 5190
mp 132 5007 5191
intro 5192
= 822 99
imp 5194 86
all 5195
imp 5196 86
= 4402 17
spec 5195 8 536
+ 257 18
= 5200 1
= 5200 13
= 1 114
= 1 3795
refl 3785
law 5205
subst 5204 3785 99 536 5206
refl 99
law 5208
subst 5203 99 3785 5207 5209
+ 1 4216
+ 3795 5
= 1 5212
= 5212 1
+ 17 257
+ 5215 5
= 5216 1
+ 5 557
spec 32 114 4948
+ 17 644
= 5220 25
+ 1 257
= 822 5222
spec 15 114 536
spec 5223 1 5224
refl 4403
law 5226
subst 5221 115 557 5225 5227
+ 5215 1
+ 17 822
= 5229 5230
spec 4959 114 4960
spec 5231 1 5232
subst 5217 4403 5218 5228 5233
subst 5217 5218 5211 5219 5234
= 5212 13
spec 5223 5 5224
refl 3786
law 5238
subst 5236 3785 4216 5237 5239
subst 5214 4981 5211 5235 5240
subst 5213 3786 5211 5241 5239
+ 114 13
+ 257 5110
= 5244 1
+ 5 3795
= 5246 8
refl 5099
law 5248
subst 5247 3785 4216 5237 5249
all 5073
spec 34 114 536
spec 5251 1 5252
spec 824 5 5253
subst 5245 5099 5211 5250 5254
= 5200 822
refl 4402
law 5257
subst 5256 8 13 4770 5258
subst 5201 5243 5211 5255 5259
subst 5201 5211 3786 5242 5260
subst 5202 3785 99 5210 5261
subst 5201 100 17 5037 5262
mp 5198 5199 5263
intro 5264
mp 5197 536 5265
intro 5266
gen 5267
mp 103 536 5268
intro 5269
dne 5270
mp 4079 536 5271
intro 5272
gen 5273
mp 103 536 5274
intro 5275
dne 5276
intro 5277
intro 5278
gen 5279
gen 5280
gen 5281
mp 113 5193 5282
intro 5283
= 4323 1
spec 93 0 536
= 4325 1
subst 5287 5 1 536 4329
mp 5285 5286 5288
intro 5289
intro 5290
gen 5291
gen 5292
mp 98 5284 5293
intro 5294
spec 87 1 536
spec 3 1 536
mp 3 5296 5297
intro 5298
gen 5299
mp 90 5295 5300
intro 5301
* 66 167
* 17 191
= 5303 5304
imp 81 5305
all 5306
* 56 0
* 1 0
* 5 5309
= 5308 5310
ind 81
* 66 0
= 5313 1
* 5 0
* 17 0
= 5316 67
= 1 5315
mul0 1
law 5319
refl 5309
law 5321
subst 5318 5309 0 5320 5322
refl 5315
law 5324
subst 5317 0 5309 5323 5325
= 1 5316
mul0 5
law 5328
subst 5327 5315 0 5329 5325
subst 3672 5315 5310 5326 5330
mul0 56
law 5332
subst 5314 0 5310 5331 5333
mp 5311 5312 5334
* 294 6
= 5336 1
+ 79 66
* 294 5
+ 5339 294
= 5340 1
+ 80 66
* 99 66
+ 5343 294
= 5344 1
+ 56 5
* 17 5346
+ 66 17
* 99 5348
= 5349 3742
= 1 4188
mulS 5 1
law 5352
refl 191
law 5354
subst 5351 191 5346 5353 5355
refl 5347
law 5357
subst 5350 5346 191 5356 5358
= 1 5349
+ 66 1
* 99 5361
+ 5343 3742
= 5362 5363
* 114 8
* 114 5
+ 5366 3233
= 5365 5367
all 5368
spec 71 17 536
spec 5369 56 5370
spec 5364 5 5371
subst 5360 5347 5342 5372 5358
subst 5345 5347 5304 5359 5373
+ 1 294
= 5340 5375
refl 5338
law 5377
subst 5376 79 80 536 5378
subst 5341 5342 5304 5374 5379
mulS 66 1
law 5381
subst 5337 5338 5304 5380 5382
intro 5383
gen 5384
mp 5307 5335 5385
gen 5386
gen 5387
mp 84 5302 5388
intro 5389
* 534 5
= 5391 1
* 1 18
* 5 534
= 5394 1
+ 3654 61
+ 4209 3651
= 5397 1
+ 67 61
+ 4242 3651
+ 4242 1
= 5400 5401
spec 63 1 536
spec 62 5 5403
refl 5399
law 5405
subst 5402 61 56 5404 5406
= 5397 4287
spec 62 17 5403
refl 5396
law 5410
subst 5408 3654 67 5409 5411
subst 5398 5399 74 5407 5412
* 5 100
+ 4209 56
= 5414 5415
spec 70 17 4296
spec 5416 5 5417
subst 5395 5396 74 5413 5418
* 534 1
* 1 534
= 5420 5421
spec 63 18 536
spec 5422 1 5423
subst 5392 5393 74 5419 5424
gen 5425
gen 5426
gen 5427
mp 78 5390 5428
intro 5429
* 17 4460
+ 66 190
= 5431 5432
imp 69 5433
all 5434
* 5 1020
+ 56 5315
= 5436 5437
ind 69
* 17 4323
= 5440 1
= 66 1
+ 56 0
+ 66 0
= 5444 5361
refl 5443
law 5446
subst 5445 0 5315 5330 5447
= 1 5444
add0 56
law 5450
subst 5449 5443 56 5451 5447
subst 5442 5443 5437 5448 5452
= 5440 67
refl 5436
law 5455
subst 5454 1020 1 4527 5456
subst 5441 56 5437 5453 5457
mp 5438 5439 5458
* 99 4478
= 5460 1
* 17 9
* 99 3818
= 5463 1
+ 65 17
* 99 18
+ 5466 99
= 5467 1
+ 68 17
+ 294 4242
+ 5470 99
= 5471 1
+ 67 17
+ 66 5473
+ 4242 99
+ 294 5475
+ 294 1
= 5476 5477
mulS 17 1
law 5479
subst 4102 190 5473 5480 3746
refl 5474
law 5482
subst 5478 5473 190 5481 5483
+ 5470 1
+ 294 5401
= 5485 5486
* 114 99
+ 5488 5
+ 5489 1
+ 5488 8
= 5490 5491
all 5492
spec 23 66 536
spec 5493 67 5494
spec 5487 17 5495
subst 5472 5474 5432 5484 5496
= 5467 4214
refl 5465
law 5499
subst 5498 65 68 536 5500
subst 5468 5469 5432 5497 5501
mulS 17 8
law 5503
subst 5464 5465 5432 5502 5504
= 5460 3742
refl 5431
law 5507
subst 5506 4460 9 4481 5508
subst 5461 5462 5432 5505 5509
intro 5510
gen 5511
mp 5435 5459 5512
gen 5513
gen 5514
mp 72 5430 5515
intro 5516
* 167 5
= 191 5518
imp 62 5519
all 5520
= 5309 48
ind 62
= 5315 1
* 0 5
= 1 5525
spec 49 1 536
refl 48
law 5528
subst 5526 48 0 5527 5529
subst 5524 0 48 5530 5320
mp 5522 5523 5531
= 4188 1
= 5348 1
+ 61 5
* 6 17
= 1 5536
spec 59 1 536
spec 58 5 5538
refl 5518
law 5540
subst 5537 5518 5535 5539 5541
= 5348 42
refl 5346
law 5544
subst 5543 56 61 536 5545
subst 5534 5535 5518 5542 5546
subst 5533 5346 5518 5547 5353
intro 5548
gen 5549
mp 5521 5532 5550
gen 5551
mp 64 5517 5552
intro 5553
* 6 167
+ 191 167
= 5555 5556
imp 58 5557
all 5558
* 167 0
+ 5309 0
= 5560 5561
ind 58
* 6 0
= 5564 1
+ 5315 0
= 1 5566
add0 5309
law 5568
refl 5561
law 5570
subst 5567 5561 5309 5569 5571
subst 3672 5309 5561 5572 5323
mul0 167
law 5574
subst 5565 0 5561 5573 5575
mp 5562 5563 5576
* 142 6
= 5578 1
+ 55 6
* 142 5
+ 5581 142
= 5582 1
+ 57 6
+ 66 5
+ 5585 142
= 5586 1
+ 57 5
s 5588
+ 5585 17
s 5590
= 5591 1
+ 5346 1
s 5593
+ 5348 5
s 5595
= 5596 1
+ 5346 167
+ 5348 6
= 5599 4744
refl 5598
law 5601
subst 5600 5346 191 5356 5602
= 1 5599
addS 5346 1
law 5605
subst 5604 5598 5594 5606 5602
subst 5597 5598 5556 5603 5607
= 5591 167
+ 5585 1
+ 5361 5
= 5610 5611
+ 294 5
+ 5613 1
+ 5477 5
= 5614 5615
all 5616
spec 29 56 536
spec 5617 1 5618
spec 5612 5 5619
refl 5589
law 5621
subst 5609 5588 5593 5620 5622
subst 5592 5594 5556 5608 5623
addS 57 5
law 5625
subst 5587 5589 5556 5624 5626
= 5582 4748
refl 5580
law 5629
subst 5628 55 57 536 5630
subst 5583 5584 5556 5627 5631
mulS 6 1
law 5633
subst 5579 5580 5556 5632 5634
intro 5635
gen 5636
mp 5559 5577 5637
gen 5638
mp 60 5554 5639
intro 5640
= 4285 1
+ 5309 1
+ 5315 5
= 5644 1
= 5644 13
refl 5643
law 5647
subst 5646 5309 0 5320 5648
subst 5645 2 1 5297 5649
mulS 1 0
law 5651
subst 5642 5643 1 5650 5652
gen 5653
mp 54 5641 5654
intro 5655
= 3716 0
imp 49 5657
all 5658
* 0 0
= 5660 0
ind 49
mul0 0
law 5663
mp 5661 5662 5664
= 3735 1
+ 48 0
+ 5525 0
= 5668 1
add0 48
law 5670
subst 5669 48 0 536 5671
mulS 0 1
law 5673
subst 5666 5667 0 5672 5674
intro 5675
gen 5676
mp 5659 5665 5677
mp 50 5656 5678
intro 5679
= 100 25
imp 5681 4109
= 115 8
imp 5683 3724
all 5684
spec 40 17 536
spec 5685 5 5686
spec 5682 1 5687
= 122 1
= 4831 1
spec 14 5 4050
subst 5690 13 8 5691 536
subst 5689 42 8 5692 4873
mp 36 5688 5693
intro 5694
gen 5695
gen 5696
gen 5697
mp 47 5680 5698
intro 5699
+ 17 167
= 5701 4460
imp 5702 37
imp 38 5703
all 5704
= 4323 1020
imp 5706 91
ind 38
subst 5287 1020 1 4527 536
subst 3997 4323 1 5709 4762
intro 5710
mp 5707 5708 5711
= 3624 9
inj 25 8
law 5714
+ 99 6
= 5716 1
subst 5717 4460 9 4481 536
= 1 5716
addS 17 1
law 5720
refl 5701
law 5722
subst 5719 5701 3624 5721 5723
subst 4829 5701 9 5718 5724
mp 5713 5715 5725
mp 36 536 5726
intro 5727
intro 5728
gen 5729
mp 5705 5712 5730
gen 5731
gen 5732
mp 41 5700 5733
intro 5734
+ 99 18
= 5736 1
+ 534 5
= 5738 1
+ 5110 1
+ 17 99
+ 5741 1
+ 17 100
= 5742 5743
spec 4959 17 4960
spec 5744 1 5745
= 5738 13
spec 4842 5 4843
refl 19
law 5749
subst 5747 18 5110 5748 5750
subst 5739 5740 31 5746 5751
= 1 5738
+ 534 1
+ 99 25
= 5754 5755
= 3786 4402
all 5757
spec 23 17 536
spec 5758 5 5759
spec 5756 1 5760
subst 5753 19 20 5761 5750
subst 5737 19 31 5752 5762
gen 5763
gen 5764
gen 5765
mp 35 5735 5766
intro 5767
+ 17 13
+ 122 17
= 1 5770
spec 5758 1 5759
spec 4958 5 5772
refl 26
law 5774
subst 5771 26 5769 5773 5775
= 5736 100
refl 20
law 5778
subst 5777 8 13 4770 5779
subst 5737 5769 26 5776 5780
subst 5739 20 26 5781 5761
gen 5782
gen 5783
gen 5784
mp 30 5768 5785
intro 5786
+ 18 167
+ 17 4460
= 5788 5789
imp 21 5790
all 5791
+ 8 0
+ 5 1020
= 5793 5794
ind 21
+ 18 0
= 5797 1
= 18 25
= 1 4323
refl 1020
law 5801
subst 5800 1020 1 4527 5802
refl 8
law 5804
subst 5799 1 1020 5803 5805
add0 8
law 5807
subst 5798 8 5794 5806 5808
mp 5795 5796 5809
+ 534 6
= 5811 1
s 19
s 5738
= 5814 1
s 20
s 5736
= 5817 1
+ 17 9
+ 99 3818
= 5820 100
refl 5819
law 5822
subst 5821 9 4460 4484 5823
= 1 5820
addS 17 8
law 5826
subst 5825 5819 5816 5827 5823
subst 5818 5819 5789 5824 5828
= 5814 167
refl 5813
law 5831
subst 5830 19 20 536 5832
subst 5815 5816 5789 5829 5833
addS 18 1
law 5835
subst 5812 5813 5789 5834 5836
intro 5837
gen 5838
mp 5792 5810 5839
gen 5840
gen 5841
mp 24 5787 5842
intro 5843
+ 167 5
= 4460 5845
imp 14 5846
all 5847
= 1020 2
ind 14
+ 0 5
= 1 5851
refl 2
law 5853
subst 5852 2 1 5297 5854
subst 5285 1 2 5855 4527
mp 5849 5850 5856
s 13
+ 6 17
= 1 5859
spec 11 1 536
spec 10 5 5861
refl 5845
law 5863
subst 5860 5845 5858 5862 5864
= 3818 167
refl 9
law 5867
subst 5866 8 13 536 5868
subst 4477 5858 5845 5865 5869
subst 4756 9 5845 5870 4481
intro 5871
gen 5872
mp 5848 5857 5873
gen 5874
mp 16 5844 5875
intro 5876
+ 6 167
s 4460
= 5878 5879
imp 10 5880
all 5881
+ 167 0
= 5883 4524
ind 10
+ 6 0
= 5886 1
subst 4682 1 1020 5803 4704
add0 167
law 5889
subst 5887 167 4524 5888 5890
mp 5884 5885 5891
+ 142 6
= 5893 1
s 7
s 4757
= 5896 1
s 9
s 3818
= 5899 167
refl 5898
law 5901
subst 5900 9 4460 4484 5902
= 5896 167
refl 5895
law 5905
subst 5904 7 9 536 5906
subst 5897 5898 5879 5903 5907
addS 6 1
law 5909
subst 5894 5895 5879 5908 5910
intro 5911
gen 5912
mp 5882 5892 5913
gen 5914
mp 12 5877 5915
intro 5916
+ 0 167
= 5918 167
imp 3 5919
all 5920
+ 0 0
= 5922 0
ind 3
add0 0
law 5925
mp 5923 5924 5926
+ 0 6
= 5928 1
s 2
s 5851
= 5931 167
refl 5930
law 5933
subst 5932 2 1 536 5934
addS 0 1
law 5936
subst 5929 5930 167 5935 5937
intro 5938
gen 5939
mp 5921 5927 5940
mp 4 5917 5941"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → (((∀ n14 : Nat, ((((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10) → False)) → False) → ((∀ n14 : Nat, ((((n2 + n3) + n14) = (n10 + n11)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n8) → False)) → False) → ((∀ n10 : Nat, ((((Nat.succ (((n7 * n2) + (n6 * n3)) + ((n1 * ((n8 * n5) + (n9 * n4))) + (n0 * ((n9 * n5) + (n8 * n4)))))) + n10) = (((n6 * n2) + (n7 * n3)) + ((n0 * ((n8 * n5) + (n9 * n4))) + (n1 * ((n9 * n5) + (n8 * n4)))))) → False)) → False))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → (((∀ n14 : Nat, ((((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10) → False)) → False) → ((∀ n14 : Nat, ((((n2 + n3) + n14) = (n10 + n11)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n8) → False)) → False) → ((∀ n10 : Nat, ((((Nat.succ ((((n6 * n2) + (n7 * n3)) + ((n0 * ((n8 * n5) + (n9 * n4))) + (n1 * ((n9 * n5) + (n8 * n4))))) + n7)) + n10) = ((((n7 * n2) + (n6 * n3)) + ((n1 * ((n8 * n5) + (n9 * n4))) + (n0 * ((n9 * n5) + (n8 * n4))))) + n6)) → False)) → False))))))))))))))))))))) → False)) → False) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n14) = n2) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n5) + n14) = n4) → False)) → False) → ((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((n14 * n15) = 0) → (((n16 * n17) = 0) → ((((((n14 * n14) + (n15 * n15)) + ((n1 * ((n16 * n16) + (n17 * n17))) + (n0 * ((n17 * n16) + (n16 * n17))))) + 0) = ((((n15 * n14) + (n14 * n15)) + ((n0 * ((n16 * n16) + (n17 * n17))) + (n1 * ((n17 * n16) + (n16 * n17))))) + (Nat.succ 0))) → (((∀ n18 : Nat, ((((Nat.succ ((Nat.succ 0) + n15)) + n18) = n14) → False)) → False) → ((∀ n18 : Nat, ((((n2 + n3) + n18) = (n14 + n15)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (((∀ n14 : Nat, ((((Nat.succ ((Nat.succ 0) + n7)) + n14) = n6) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n9) + n14) = n8) → False)) → False) → (((n10 * n11) = 0) → ((((((n6 * n2) + (n7 * n3)) + ((n0 * ((n8 * n5) + (n9 * n4))) + (n1 * ((n9 * n5) + (n8 * n4))))) + n11) = ((((n7 * n2) + (n6 * n3)) + ((n1 * ((n8 * n5) + (n9 * n4))) + (n0 * ((n9 * n5) + (n8 * n4))))) + n10)) → (((n12 * n13) = 0) → ((((((n6 * n5) + (n7 * n4)) + ((n8 * n2) + (n9 * n3))) + n13) = ((((n7 * n5) + (n6 * n4)) + ((n9 * n2) + (n8 * n3))) + n12)) → ((∀ n14 : Nat, ((((Nat.succ (n10 + n11)) + n14) = (n6 + n7)) → False)) → False)))))))))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2)) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = n4)) ∧ (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10)) → (∃ n14 : Nat, (((n2 + n3) + n14) = (n10 + n11))))))))))))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6)) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n8)) → (∃ n10 : Nat, (((Nat.succ (((n7 * n2) + (n6 * n3)) + ((n1 * ((n8 * n5) + (n9 * n4))) + (n0 * ((n9 * n5) + (n8 * n4)))))) + n10) = (((n6 * n2) + (n7 * n3)) + ((n0 * ((n8 * n5) + (n9 * n4))) + (n1 * ((n9 * n5) + (n8 * n4))))))))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2)) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = n4)) ∧ (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10)) → (∃ n14 : Nat, (((n2 + n3) + n14) = (n10 + n11))))))))))))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6)) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n8)) → (∃ n10 : Nat, (((Nat.succ ((((n6 * n2) + (n7 * n3)) + ((n0 * ((n8 * n5) + (n9 * n4))) + (n1 * ((n9 * n5) + (n8 * n4))))) + n7)) + n10) = ((((n7 * n2) + (n6 * n3)) + ((n1 * ((n8 * n5) + (n9 * n4))) + (n0 * ((n9 * n5) + (n8 * n4))))) + n6)))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n14 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n14) = n2)) ∧ ((∃ n14 : Nat, (((Nat.succ n5) + n14) = n4)) ∧ (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((n14 * n15) = 0) → (((n16 * n17) = 0) → ((((((n14 * n14) + (n15 * n15)) + ((n1 * ((n16 * n16) + (n17 * n17))) + (n0 * ((n17 * n16) + (n16 * n17))))) + 0) = ((((n15 * n14) + (n14 * n15)) + ((n0 * ((n16 * n16) + (n17 * n17))) + (n1 * ((n17 * n16) + (n16 * n17))))) + (Nat.succ 0))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ 0) + n15)) + n18) = n14)) → (∃ n18 : Nat, (((n2 + n3) + n18) = (n14 + n15))))))))))))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ 0) + n7)) + n14) = n6)) → ((∃ n14 : Nat, (((Nat.succ n9) + n14) = n8)) → (((n10 * n11) = 0) → ((((((n6 * n2) + (n7 * n3)) + ((n0 * ((n8 * n5) + (n9 * n4))) + (n1 * ((n9 * n5) + (n8 * n4))))) + n11) = ((((n7 * n2) + (n6 * n3)) + ((n1 * ((n8 * n5) + (n9 * n4))) + (n0 * ((n9 * n5) + (n8 * n4))))) + n10)) → (((n12 * n13) = 0) → ((((((n6 * n5) + (n7 * n4)) + ((n8 * n2) + (n9 * n3))) + n13) = ((((n7 * n5) + (n6 * n4)) + ((n9 * n2) + (n8 * n3))) + n12)) → (∃ n14 : Nat, (((Nat.succ (n10 + n11)) + n14) = (n6 + n7)))))))))))))))))))))))))))))))) :=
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
