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
+ 6 9
* 90 126
+ 127 37
+ 51 54
+ 1 5
* 129 130
= 128 131
imp 132 40
all 133
imp 134 40
imp 125 135
imp 86 136
imp 119 137
imp 56 138
imp 53 139
imp 108 140
imp 34 141
imp 12 142
imp 8 143
imp 4 144
all 145
all 146
all 147
all 148
all 149
all 150
all 151
all 152
all 153
all 154
* 50 9
* 10 6
+ 156 157
* 54 1
* 51 5
+ 159 160
+ 158 161
+ 162 37
* 50 6
+ 20 164
* 51 1
* 54 5
+ 166 167
+ 165 168
= 163 169
imp 170 40
all 171
imp 172 40
imp 125 173
imp 86 174
imp 119 175
imp 56 176
imp 53 177
imp 108 178
imp 34 179
imp 12 180
imp 8 181
imp 4 182
all 183
all 184
all 185
all 186
all 187
all 188
all 189
all 190
all 191
all 192
imp 193 40
imp 155 194
imp 195 40
* 50 1
* 10 5
+ 197 198
* 51 9
* 54 6
+ 200 201
* 0 202
v n10
* 54 9
* 51 6
+ 205 206
* 204 207
+ 203 208
+ 199 209
s 210
+ 211 37
* 10 1
* 50 5
+ 213 214
* 204 202
* 0 207
+ 216 217
+ 215 218
= 212 219
imp 220 40
all 221
imp 222 40
imp 125 223
imp 86 224
imp 119 225
imp 56 226
imp 53 227
imp 108 228
imp 34 229
imp 12 230
imp 8 231
imp 4 232
all 233
all 234
all 235
all 236
all 237
all 238
all 239
all 240
all 241
all 242
+ 219 50
s 244
+ 245 37
+ 210 10
= 246 247
imp 248 40
all 249
imp 250 40
imp 125 251
imp 86 252
imp 119 253
imp 56 254
imp 53 255
imp 108 256
imp 34 257
imp 12 258
imp 8 259
imp 4 260
all 261
all 262
all 263
all 264
all 265
all 266
all 267
all 268
all 269
all 270
imp 271 40
imp 243 272
imp 273 40
* 65 60
= 275 3
* 87 204
= 277 3
* 87 87
* 204 204
+ 279 280
* 0 0
* 1 1
+ 282 283
* 60 284
* 1 0
+ 286 2
* 65 287
+ 285 288
+ 281 289
+ 290 3
* 204 87
+ 292 277
* 65 284
* 60 287
+ 294 295
+ 293 296
+ 297 32
= 291 298
+ 32 87
s 300
+ 301 37
= 302 60
imp 303 40
all 304
imp 305 40
s 0
+ 307 37
= 308 204
imp 309 40
all 310
imp 311 40
v n16
* 313 63
v n17
* 315 67
+ 314 316
+ 59 317
+ 318 3
* 315 63
* 313 67
+ 320 321
+ 73 322
+ 323 32
= 319 324
v n15
+ 313 326
+ 327 37
= 328 90
imp 329 40
all 330
imp 331 40
imp 86 332
imp 325 333
imp 56 334
imp 53 335
all 336
all 337
all 338
all 339
imp 340 40
imp 312 341
imp 342 40
imp 343 40
imp 306 344
imp 345 40
* 60 18
* 65 21
+ 347 348
+ 15 349
+ 350 3
* 65 18
* 60 21
+ 352 353
+ 27 354
+ 355 32
= 351 356
* 5 87
* 6 204
+ 358 359
* 9 1
* 10 0
+ 361 362
* 65 363
* 9 0
+ 213 365
* 60 366
+ 364 367
+ 360 368
+ 369 51
* 6 87
* 5 204
+ 371 372
* 60 363
* 65 366
+ 374 375
+ 373 376
+ 377 50
= 370 378
* 5 1
* 6 0
+ 380 381
* 9 87
* 10 204
+ 383 384
+ 382 385
+ 386 37
* 6 1
* 5 0
+ 388 389
* 10 87
* 9 204
+ 391 392
+ 390 393
+ 394 54
= 387 395
imp 396 79
imp 56 397
imp 379 398
imp 53 399
imp 49 400
imp 43 401
imp 357 402
imp 12 403
imp 8 404
imp 346 405
imp 299 406
imp 4 407
imp 278 408
imp 276 409
all 410
all 411
all 412
all 413
all 414
all 415
all 416
all 417
all 418
all 419
all 420
all 421
all 422
all 423
s 90
+ 425 37
= 426 130
imp 427 40
all 428
imp 429 40
imp 396 430
imp 56 431
imp 379 432
imp 53 433
imp 49 434
imp 43 435
imp 357 436
imp 12 437
imp 8 438
imp 346 439
imp 299 440
imp 4 441
imp 278 442
imp 276 443
all 444
all 445
all 446
all 447
all 448
all 449
all 450
all 451
all 452
all 453
all 454
all 455
all 456
all 457
* 50 87
* 51 204
+ 459 460
* 54 0
* 37 1
+ 462 463
* 65 464
* 37 0
+ 466 159
* 60 467
+ 465 468
+ 461 469
+ 470 6
* 51 87
* 50 204
+ 472 473
* 60 464
* 65 467
+ 475 476
+ 474 477
+ 478 5
= 471 479
* 50 0
+ 481 166
* 54 87
* 37 204
+ 483 484
+ 482 485
+ 486 10
* 51 0
+ 488 197
* 37 87
* 54 204
+ 490 491
+ 489 492
+ 493 9
= 487 494
imp 495 40
imp 12 496
imp 497 40
imp 498 40
imp 480 499
imp 500 40
imp 501 40
imp 8 502
imp 503 40
imp 396 504
imp 56 505
imp 379 506
imp 53 507
imp 49 508
imp 43 509
imp 357 510
imp 12 511
imp 8 512
imp 346 513
imp 299 514
imp 4 515
imp 278 516
imp 276 517
all 518
all 519
all 520
all 521
all 522
all 523
all 524
all 525
all 526
all 527
all 528
all 529
all 530
all 531
s 50
+ 533 37
= 534 10
imp 535 40
all 536
imp 537 40
+ 54 37
= 539 51
imp 540 40
all 541
imp 542 40
imp 504 40
imp 430 544
imp 545 40
imp 546 40
imp 543 547
imp 548 40
imp 549 40
imp 538 550
imp 551 40
imp 552 40
imp 79 553
imp 554 40
imp 555 40
imp 56 556
imp 557 40
imp 558 40
imp 53 559
imp 560 40
imp 561 40
all 562
imp 563 40
imp 564 40
all 565
imp 566 40
imp 567 40
all 568
imp 569 40
imp 570 40
all 571
imp 572 40
imp 125 573
imp 86 574
imp 119 575
imp 56 576
imp 53 577
imp 108 578
imp 34 579
imp 12 580
imp 8 581
imp 4 582
all 583
all 584
all 585
all 586
all 587
all 588
all 589
all 590
all 591
all 592
imp 532 593
imp 458 594
imp 424 595
imp 274 596
imp 196 597"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n0
z
+ 0 1
= 2 0
all 3
+ 1 0
= 5 0
all 6
v n1
s 8
+ 9 0
+ 8 0
s 11
= 10 12
all 13
all 14
+ 0 8
= 11 16
all 17
all 18
v n2
+ 20 8
+ 21 0
+ 20 11
= 22 23
all 24
all 25
all 26
+ 20 0
+ 8 28
= 23 29
all 30
all 31
all 32
= 28 11
= 20 8
imp 34 35
all 36
all 37
all 38
+ 0 20
= 40 16
imp 41 35
all 42
all 43
all 44
* 0 1
= 46 1
all 47
* 1 0
= 49 1
all 50
= 11 8
bot
imp 52 53
all 54
imp 55 53
all 56
= 5 8
imp 58 53
all 59
imp 60 53
all 61
= 8 0
= 28 8
imp 64 53
all 65
imp 66 53
imp 63 67
all 68
all 69
v n3
+ 71 0
= 72 20
imp 73 53
all 74
imp 75 53
= 72 8
imp 77 53
all 78
imp 79 53
imp 67 80
imp 76 81
all 82
all 83
all 84
v n4
+ 86 0
= 87 71
imp 88 53
all 89
imp 90 53
+ 86 20
+ 92 0
+ 71 8
= 93 94
imp 95 53
all 96
imp 97 53
imp 67 98
imp 91 99
all 100
all 101
all 102
all 103
+ 94 0
= 105 21
imp 106 53
all 107
imp 108 53
imp 109 76
all 110
all 111
all 112
s 20
+ 114 0
= 115 9
imp 116 53
all 117
imp 118 53
imp 67 119
all 120
all 121
= 10 8
imp 123 53
all 124
imp 125 53
imp 126 53
all 127
= 0 1
imp 129 53
s 0
= 8 131
imp 132 53
all 133
imp 134 53
imp 130 135
all 136
imp 67 53
= 11 20
imp 139 53
all 140
imp 141 53
imp 138 142
all 143
all 144
imp 63 53
= 115 8
imp 147 53
all 148
imp 149 53
imp 146 150
imp 67 151
all 152
all 153
* 8 0
= 155 1
= 72 21
imp 157 53
imp 156 158
imp 159 53
imp 160 53
all 161
imp 162 53
imp 163 53
all 164
imp 165 53
all 166
all 167
v n13
v n12
* 169 170
= 171 1
v n11
v n10
* 173 174
= 175 1
v n9
v n8
* 177 178
= 179 1
* 173 173
* 174 174
+ 181 182
* 177 177
* 178 178
+ 184 185
* 170 186
* 178 177
+ 188 179
* 169 189
+ 187 190
+ 183 191
+ 192 1
* 174 173
+ 194 175
* 169 186
* 170 189
+ 196 197
+ 195 198
s 1
+ 199 200
= 193 201
+ 200 173
s 203
+ 204 0
= 205 170
imp 206 53
all 207
imp 208 53
s 177
+ 210 0
= 211 174
imp 212 53
all 213
imp 214 53
* 71 20
= 216 1
* 71 71
* 20 20
+ 218 219
v n16
* 8 8
* 0 0
+ 222 223
* 221 224
v n17
* 0 8
+ 227 155
* 226 228
+ 225 229
+ 220 230
+ 231 1
* 20 71
+ 233 216
* 226 224
* 221 228
+ 235 236
+ 234 237
+ 238 200
= 232 239
+ 200 71
s 241
+ 242 0
= 243 86
imp 244 53
all 245
imp 246 53
v n15
+ 221 248
+ 249 0
+ 86 71
= 250 251
imp 252 53
all 253
imp 254 53
imp 247 255
imp 240 256
imp 156 257
imp 217 258
all 259
all 260
all 261
all 262
imp 263 53
imp 215 264
imp 265 53
imp 266 53
imp 209 267
imp 268 53
v n7
v n6
* 270 271
= 272 1
v n5
* 274 86
= 275 1
* 270 270
* 271 271
+ 277 278
* 274 274
* 86 86
+ 280 281
* 170 282
* 86 274
+ 284 275
* 169 285
+ 283 286
+ 279 287
+ 288 1
* 271 270
+ 290 272
* 169 282
* 170 285
+ 292 293
+ 291 294
+ 295 200
= 289 296
+ 200 270
s 298
+ 299 0
= 300 178
imp 301 53
all 302
imp 303 53
s 274
+ 305 0
= 306 271
imp 307 53
all 308
imp 309 53
* 270 173
* 271 174
+ 311 312
* 274 178
* 86 177
+ 314 315
* 169 316
* 86 178
* 274 177
+ 318 319
* 170 320
+ 317 321
+ 313 322
+ 323 20
* 271 173
* 270 174
+ 325 326
* 170 316
* 169 320
+ 328 329
+ 327 330
+ 331 71
= 324 332
* 270 178
* 271 177
+ 334 335
* 274 173
* 86 174
+ 337 338
+ 336 339
+ 340 0
* 271 178
* 270 177
+ 342 343
* 86 173
* 274 174
+ 345 346
+ 344 347
+ 348 8
= 341 349
* 170 224
* 169 228
+ 351 352
+ 220 353
+ 354 1
* 169 224
* 170 228
+ 356 357
+ 234 358
+ 359 200
= 355 360
imp 350 361
imp 156 362
imp 333 363
imp 217 364
imp 310 365
imp 304 366
imp 297 367
imp 276 368
imp 273 369
imp 269 370
imp 202 371
imp 180 372
imp 176 373
imp 172 374
all 375
all 376
all 377
all 378
all 379
all 380
all 381
all 382
all 383
all 384
all 385
all 386
all 387
all 388
imp 389 389
= 10 20
imp 391 53
all 392
imp 393 53
imp 138 394
all 395
all 396
s 86
+ 398 0
= 399 71
imp 400 53
all 401
imp 402 53
s 92
+ 404 0
= 405 94
imp 406 53
all 407
imp 408 53
imp 67 409
imp 403 410
all 411
all 412
all 413
all 414
s 71
+ 416 0
= 417 86
imp 418 53
all 419
imp 420 53
imp 421 394
imp 157 422
all 423
all 424
all 425
all 426
* 178 282
* 177 285
+ 428 429
+ 279 430
+ 431 1
* 177 282
* 178 285
+ 433 434
+ 291 435
+ 436 200
= 432 437
+ 170 173
+ 439 0
= 440 251
imp 441 53
all 442
imp 443 53
imp 247 444
imp 361 445
imp 156 446
imp 217 447
all 448
all 449
all 450
all 451
imp 452 53
imp 310 453
imp 454 53
imp 455 53
imp 304 456
imp 457 53
* 178 224
* 177 228
+ 459 460
+ 220 461
+ 462 1
* 177 224
* 178 228
+ 464 465
+ 234 466
+ 467 200
= 463 468
* 71 178
* 86 270
+ 470 471
* 20 274
* 8 271
+ 473 474
* 177 475
* 8 274
* 20 271
+ 477 478
* 174 479
+ 476 480
+ 472 481
s 482
+ 483 0
* 71 270
+ 318 485
* 174 475
* 177 479
+ 487 488
+ 486 489
= 484 490
imp 491 53
all 492
imp 493 53
imp 394 494
imp 247 495
imp 469 496
imp 156 497
imp 217 498
imp 458 499
imp 438 500
imp 276 501
imp 273 502
imp 180 503
all 504
all 505
all 506
all 507
all 508
all 509
all 510
all 511
all 512
all 513
+ 490 71
s 515
+ 516 0
+ 482 86
= 517 518
imp 519 53
all 520
imp 521 53
imp 394 522
imp 247 523
imp 469 524
imp 156 525
imp 217 526
imp 458 527
imp 438 528
imp 276 529
imp 273 530
imp 180 531
all 532
all 533
all 534
all 535
all 536
all 537
all 538
all 539
all 540
all 541
imp 542 53
imp 514 543
imp 544 53
imp 545 514
= 72 86
imp 547 53
all 548
imp 549 53
imp 550 142
imp 157 551
all 552
all 553
all 554
all 555
+ 271 274
* 251 557
+ 558 0
+ 178 270
* 21 560
= 559 561
imp 562 53
all 563
imp 564 53
imp 394 565
imp 247 566
imp 469 567
imp 156 568
imp 217 569
imp 458 570
imp 438 571
imp 276 572
imp 273 573
imp 180 574
all 575
all 576
all 577
all 578
all 579
all 580
all 581
all 582
all 583
all 584
* 71 274
* 86 271
+ 586 587
* 8 178
* 20 270
+ 589 590
+ 588 591
+ 592 0
* 71 271
+ 284 594
* 20 178
* 8 270
+ 596 597
+ 595 598
= 593 599
imp 600 53
all 601
imp 602 53
imp 394 603
imp 247 604
imp 469 605
imp 156 606
imp 217 607
imp 458 608
imp 438 609
imp 276 610
imp 273 611
imp 180 612
all 613
all 614
all 615
all 616
all 617
all 618
all 619
all 620
all 621
all 622
imp 623 53
imp 585 624
imp 625 53
imp 626 623
s 251
+ 628 0
= 629 560
imp 630 53
all 631
imp 632 53
imp 350 633
imp 156 634
imp 333 635
imp 217 636
imp 310 637
imp 304 638
imp 297 639
imp 276 640
imp 273 641
imp 269 642
imp 202 643
imp 180 644
imp 176 645
imp 172 646
all 647
all 648
all 649
all 650
all 651
all 652
all 653
all 654
all 655
all 656
all 657
all 658
all 659
all 660
imp 661 661
* 71 173
* 20 174
+ 663 664
* 8 177
* 0 178
+ 666 667
* 169 668
* 0 177
+ 670 589
* 170 671
+ 669 672
+ 665 673
+ 674 271
* 20 173
* 71 174
+ 676 677
* 170 668
* 169 671
+ 679 680
+ 678 681
+ 682 270
= 675 683
* 71 177
+ 685 596
* 8 173
* 0 174
+ 687 688
+ 686 689
+ 690 86
* 20 177
+ 692 470
* 0 173
* 8 174
+ 694 695
+ 693 696
+ 697 274
= 691 698
imp 699 53
imp 276 700
imp 701 53
imp 702 53
imp 684 703
imp 704 53
imp 705 53
imp 273 706
imp 707 53
imp 350 708
imp 156 709
imp 333 710
imp 217 711
imp 310 712
imp 304 713
imp 297 714
imp 276 715
imp 273 716
imp 269 717
imp 202 718
imp 180 719
imp 176 720
imp 172 721
all 722
all 723
all 724
all 725
all 726
all 727
all 728
all 729
all 730
all 731
all 732
all 733
all 734
all 735
imp 736 736
+ 319 318
+ 594 590
* 173 739
+ 478 485
* 174 741
+ 740 742
+ 738 743
+ 744 0
+ 315 314
* 174 739
* 173 741
+ 747 748
+ 746 749
+ 750 8
= 745 751
imp 752 53
imp 156 753
imp 754 53
imp 755 53
all 756
imp 757 53
imp 758 53
all 759
+ 312 319
+ 471 470
* 170 762
+ 485 318
* 173 764
+ 763 765
+ 761 766
+ 767 0
= 768 21
imp 769 53
imp 156 770
imp 771 53
imp 772 53
all 773
imp 774 53
imp 775 53
all 776
imp 777 53
+ 590 594
* 8 86
* 0 274
+ 780 781
* 178 782
* 0 86
+ 784 477
* 177 785
+ 783 786
+ 779 787
+ 485 478
* 177 782
* 178 785
+ 790 791
+ 789 792
hyp
spec 167 793 794
spec 778 788 795
v n14
* 797 228
+ 356 798
+ 220 799
+ 800 1
* 797 224
+ 802 352
+ 234 803
+ 804 200
= 801 805
+ 177 178
= 629 807
imp 808 53
all 809
imp 810 53
* 178 270
= 812 1
* 71 170
+ 814 676
+ 695 670
* 797 816
+ 688 666
* 169 818
+ 817 819
+ 815 820
+ 821 270
* 20 170
+ 823 663
* 169 816
* 797 818
+ 825 826
+ 824 827
+ 828 178
= 822 829
* 271 274
= 831 1
+ 677 692
* 8 170
+ 834 694
+ 833 835
+ 836 274
+ 664 685
* 0 170
+ 839 687
+ 838 840
+ 841 271
= 837 842
imp 843 53
imp 832 844
imp 845 53
imp 846 53
imp 830 847
imp 848 53
imp 849 53
imp 813 850
imp 851 53
imp 852 53
imp 811 853
imp 854 53
imp 855 53
imp 142 856
imp 857 53
imp 858 53
imp 421 859
imp 860 53
imp 861 53
imp 806 862
imp 863 53
imp 864 53
imp 156 865
imp 866 53
imp 867 53
imp 217 868
imp 869 53
imp 870 53
all 871
imp 872 53
imp 873 53
all 874
imp 875 53
imp 876 53
all 877
imp 878 53
imp 879 53
all 880
imp 881 53
* 248 228
+ 802 883
+ 220 884
+ 885 1
* 248 224
+ 887 798
+ 234 888
+ 889 200
= 886 890
+ 174 177
= 629 892
imp 893 53
all 894
imp 895 53
* 71 169
+ 897 823
* 248 689
* 797 696
+ 899 900
+ 898 901
+ 902 178
* 20 169
+ 904 814
* 797 689
* 248 696
+ 906 907
+ 905 908
+ 909 177
= 903 910
* 8 169
+ 912 839
+ 665 913
+ 914 271
* 0 169
+ 916 834
+ 678 917
+ 918 270
= 915 919
imp 920 53
imp 273 921
imp 922 53
imp 923 53
imp 911 924
imp 925 53
imp 926 53
imp 180 927
imp 928 53
imp 929 53
imp 896 930
imp 931 53
imp 932 53
imp 142 933
imp 934 53
imp 935 53
imp 421 936
imp 937 53
imp 938 53
imp 891 939
imp 940 53
imp 941 53
imp 156 942
imp 943 53
imp 944 53
imp 217 945
imp 946 53
imp 947 53
all 948
imp 949 53
imp 950 53
all 951
imp 952 53
imp 953 53
all 954
imp 955 53
imp 956 53
all 957
imp 958 53
imp 350 53
imp 156 960
imp 961 53
imp 962 53
all 963
imp 964 53
imp 965 53
all 966
+ 188 326
* 271 170
+ 969 337
+ 968 970
+ 971 0
= 972 21
imp 973 53
imp 156 974
imp 975 53
imp 976 53
all 977
imp 978 53
imp 979 53
all 980
imp 981 53
* 274 270
+ 587 983
+ 984 693
* 274 271
+ 986 471
+ 987 686
spec 167 988 794
spec 982 985 989
+ 887 236
+ 220 991
+ 992 1
+ 225 883
+ 234 994
+ 995 200
= 993 996
+ 173 174
= 629 998
imp 999 53
all 1000
imp 1001 53
* 174 177
= 1003 1
* 71 797
+ 1005 904
* 221 835
* 248 840
+ 1007 1008
+ 1006 1009
+ 1010 177
* 20 797
+ 1012 897
* 248 835
* 221 840
+ 1014 1015
+ 1013 1016
+ 1017 174
= 1011 1018
* 8 797
+ 1020 916
+ 815 1021
+ 1022 270
* 0 797
+ 1024 912
+ 824 1025
+ 1026 178
= 1023 1027
imp 1028 53
imp 813 1029
imp 1030 53
imp 1031 53
imp 1019 1032
imp 1033 53
imp 1034 53
imp 1004 1035
imp 1036 53
imp 1037 53
imp 1002 1038
imp 1039 53
imp 1040 53
imp 142 1041
imp 1042 53
imp 1043 53
imp 421 1044
imp 1045 53
imp 1046 53
imp 997 1047
imp 1048 53
imp 1049 53
imp 156 1050
imp 1051 53
imp 1052 53
imp 217 1053
imp 1054 53
imp 1055 53
all 1056
imp 1057 53
imp 1058 53
all 1059
imp 1060 53
imp 1061 53
all 1062
imp 1063 53
imp 1064 53
all 1065
imp 1066 53
= 629 439
imp 1068 53
all 1069
imp 1070 53
* 71 248
+ 1072 1012
* 226 913
* 221 917
+ 1074 1075
+ 1073 1076
+ 1077 174
* 20 248
+ 1079 1005
* 221 913
* 226 917
+ 1081 1082
+ 1080 1083
+ 1084 173
= 1078 1085
* 8 248
+ 1087 1024
+ 898 1088
+ 1089 178
* 0 248
+ 1091 1020
+ 905 1092
+ 1093 177
= 1090 1094
imp 1095 53
imp 180 1096
imp 1097 53
imp 1098 53
imp 1086 1099
imp 1100 53
imp 1101 53
imp 176 1102
imp 1103 53
imp 1104 53
imp 1071 1105
imp 1106 53
imp 1107 53
imp 142 1108
imp 1109 53
imp 1110 53
imp 421 1111
imp 1112 53
imp 1113 53
imp 240 1114
imp 1115 53
imp 1116 53
imp 156 1117
imp 1118 53
imp 1119 53
imp 217 1120
imp 1121 53
imp 1122 53
all 1123
imp 1124 53
imp 1125 53
all 1126
imp 1127 53
imp 1128 53
all 1129
imp 1130 53
imp 1131 53
all 1132
imp 1133 53
imp 333 53
imp 217 1135
imp 1136 53
* 271 20
= 1138 1
+ 278 219
+ 1140 991
+ 1141 1
+ 478 1138
+ 1143 994
+ 1144 200
= 1142 1145
= 417 270
imp 1147 53
all 1148
imp 1149 53
+ 270 71
s 1151
+ 1152 0
= 1153 998
imp 1154 53
all 1155
imp 1156 53
* 271 797
+ 1158 904
+ 1159 1009
+ 1160 177
* 271 169
+ 1012 1162
+ 1163 1016
+ 1164 174
= 1161 1165
+ 969 676
+ 1167 1021
+ 1168 270
+ 823 325
+ 1170 1025
+ 1171 178
= 1169 1172
imp 1173 53
imp 813 1174
imp 1175 53
imp 1176 53
imp 1166 1177
imp 1178 53
imp 1179 53
imp 1004 1180
imp 1181 53
imp 1182 53
imp 1157 1183
imp 1184 53
imp 1185 53
imp 142 1186
imp 1187 53
imp 1188 53
imp 1150 1189
imp 1190 53
imp 1191 53
imp 1146 1192
imp 1193 53
imp 1194 53
imp 156 1195
imp 1196 53
imp 1197 53
imp 1139 1198
imp 1199 53
imp 1200 53
all 1201
imp 1202 53
imp 1203 53
all 1204
imp 1205 53
imp 1206 53
all 1207
imp 1208 53
spec 1132 71 794
+ 282 884
+ 1211 1
+ 285 888
+ 1213 200
= 1212 1214
s 557
+ 1216 0
= 1217 892
imp 1218 53
all 1219
imp 1220 53
* 274 169
* 86 170
+ 1222 1223
+ 1224 901
+ 1225 178
* 86 169
* 274 170
+ 1227 1228
+ 1229 908
+ 1230 177
= 1226 1231
+ 339 913
+ 1233 271
+ 347 917
+ 1235 270
= 1234 1236
imp 1237 53
imp 273 1238
imp 1239 53
imp 1240 53
imp 1232 1241
imp 1242 53
imp 1243 53
imp 180 1244
imp 1245 53
imp 1246 53
imp 1221 1247
imp 1248 53
imp 1249 53
imp 142 1250
imp 1251 53
imp 1252 53
imp 310 1253
imp 1254 53
imp 1255 53
imp 1215 1256
imp 1257 53
imp 1258 53
imp 156 1259
imp 1260 53
imp 1261 53
imp 276 1262
imp 1263 53
imp 1264 53
all 1265
imp 1266 53
imp 1267 53
all 1268
imp 1269 53
spec 1207 20 794
* 86 71
= 1272 1
* 20 0
= 1274 1
+ 281 218
+ 219 223
* 169 1277
* 0 20
+ 1279 1274
* 797 1280
+ 1278 1281
+ 1276 1282
+ 1283 1
* 71 86
+ 1285 1272
* 797 1277
* 169 1280
+ 1287 1288
+ 1286 1289
+ 1290 200
= 1284 1291
= 399 274
imp 1293 53
all 1294
imp 1295 53
= 11 71
imp 1297 53
all 1298
imp 1299 53
+ 274 86
s 1301
+ 1302 0
= 1303 807
imp 1304 53
all 1305
imp 1306 53
+ 1223 663
+ 664 670
* 797 1309
+ 688 692
* 169 1311
+ 1310 1312
+ 1308 1313
+ 1314 270
+ 814 345
* 169 1309
* 797 1311
+ 1317 1318
+ 1316 1319
+ 1320 178
= 1315 1321
+ 338 685
+ 823 694
+ 1323 1324
+ 1325 274
+ 677 315
+ 839 676
+ 1327 1328
+ 1329 271
= 1326 1330
imp 1331 53
imp 832 1332
imp 1333 53
imp 1334 53
imp 1322 1335
imp 1336 53
imp 1337 53
imp 813 1338
imp 1339 53
imp 1340 53
imp 1307 1341
imp 1342 53
imp 1343 53
imp 1300 1344
imp 1345 53
imp 1346 53
imp 1296 1347
imp 1348 53
imp 1349 53
imp 1292 1350
imp 1351 53
imp 1352 53
imp 1275 1353
imp 1354 53
imp 1355 53
imp 1273 1356
imp 1357 53
imp 1358 53
all 1359
imp 1360 53
spec 1268 8 794
imp 708 53
imp 633 1363
imp 1364 53
imp 1365 53
imp 142 1366
imp 1367 53
imp 1368 53
imp 421 1369
imp 1370 53
imp 1371 53
imp 361 1372
imp 1373 53
imp 1374 53
imp 156 1375
imp 1376 53
imp 1377 53
imp 217 1378
imp 1379 53
spec 1359 0 794
mp 217 794 794
mp 156 794 794
* 797 169
= 1384 1
* 170 173
= 1386 1
* 170 170
+ 1388 181
+ 182 184
* 169 1390
* 177 174
+ 1392 1003
* 797 1393
+ 1391 1394
+ 1389 1395
+ 1396 1
* 173 170
+ 1398 1386
* 797 1390
* 169 1393
+ 1400 1401
+ 1399 1402
+ 1403 200
= 1397 1404
+ 200 170
s 1406
+ 1407 0
= 1408 169
imp 1409 53
all 1410
imp 1411 53
s 174
+ 1413 0
= 1414 173
imp 1415 53
all 1416
imp 1417 53
v n18
* 1419 228
+ 235 1420
+ 220 1421
+ 1422 1
* 1419 224
+ 1424 229
+ 234 1425
+ 1426 200
= 1423 1427
+ 226 221
+ 1429 0
= 1430 251
imp 1431 53
all 1432
imp 1433 53
imp 247 1434
imp 1428 1435
imp 156 1436
imp 217 1437
all 1438
all 1439
all 1440
all 1441
imp 1442 53
imp 1418 1443
imp 1444 53
imp 1445 53
imp 1412 1446
imp 1447 53
+ 185 277
+ 278 280
* 169 1450
+ 986 831
* 797 1452
+ 1451 1453
+ 1449 1454
+ 1455 1
+ 334 812
* 797 1450
* 169 1452
+ 1458 1459
+ 1457 1460
+ 1461 200
= 1456 1462
+ 200 178
s 1464
+ 1465 0
= 1466 177
imp 1467 53
all 1468
imp 1469 53
s 271
+ 1471 0
= 1472 270
imp 1473 53
all 1474
imp 1475 53
* 178 170
+ 1477 311
+ 335 346
* 797 1479
+ 319 312
* 169 1481
+ 1480 1482
+ 1478 1483
+ 1484 71
* 270 170
* 178 173
+ 1486 1487
* 169 1479
* 797 1481
+ 1489 1490
+ 1488 1491
+ 1492 86
= 1485 1493
* 178 174
+ 343 1495
+ 1228 325
+ 1496 1497
+ 1498 20
= 972 1499
imp 1500 1292
imp 1275 1501
imp 1494 1502
imp 1273 1503
imp 1476 1504
imp 1470 1505
imp 1463 1506
imp 832 1507
imp 813 1508
imp 1448 1509
imp 1405 1510
imp 1004 1511
imp 1387 1512
imp 1385 1513
* 248 797
= 1515 1
* 169 169
+ 1517 1388
* 797 183
* 248 195
+ 1519 1520
+ 1518 1521
+ 1522 1
* 170 169
+ 1524 171
* 248 183
* 797 195
+ 1526 1527
+ 1525 1528
+ 1529 200
= 1523 1530
+ 200 169
s 1532
+ 1533 0
= 1534 797
imp 1535 53
all 1536
imp 1537 53
s 173
+ 1539 0
= 1540 170
imp 1541 53
all 1542
imp 1543 53
v n19
* 1545 228
+ 1424 1546
+ 220 1547
+ 1548 1
* 1545 224
+ 1550 1420
+ 234 1551
+ 1552 200
= 1549 1553
+ 1419 226
+ 1555 0
= 1556 251
imp 1557 53
all 1558
imp 1559 53
imp 247 1560
imp 1554 1561
imp 156 1562
imp 217 1563
all 1564
all 1565
all 1566
all 1567
imp 1568 53
imp 1544 1569
imp 1570 53
imp 1571 53
imp 1538 1572
imp 1573 53
* 797 279
* 248 291
+ 1575 1576
+ 186 1577
+ 1578 1
* 248 279
* 797 291
+ 1580 1581
+ 189 1582
+ 1583 200
= 1579 1584
+ 200 177
s 1586
+ 1587 0
= 1588 174
imp 1589 53
all 1590
imp 1591 53
s 270
+ 1593 0
= 1594 178
imp 1595 53
all 1596
imp 1597 53
* 177 169
+ 1599 1477
+ 326 325
* 248 1601
+ 312 311
* 797 1603
+ 1602 1604
+ 1600 1605
+ 1606 86
* 178 169
* 177 170
+ 1608 1609
* 797 1601
* 248 1603
+ 1611 1612
+ 1610 1613
+ 1614 274
= 1607 1615
+ 1392 1487
* 270 169
+ 1618 969
+ 1617 1619
+ 1620 0
* 177 173
+ 1495 1622
+ 1162 1486
+ 1623 1624
+ 1625 8
= 1621 1626
imp 1627 1215
imp 156 1628
imp 1616 1629
imp 276 1630
imp 1598 1631
imp 1592 1632
imp 1585 1633
imp 273 1634
imp 180 1635
imp 1574 1636
imp 1531 1637
imp 176 1638
imp 172 1639
imp 1516 1640
all 1641
* 221 248
= 1643 1
* 797 797
+ 1645 1517
* 248 1389
* 221 1399
+ 1647 1648
+ 1646 1649
+ 1650 1
* 169 797
+ 1652 1384
* 221 1389
* 248 1399
+ 1654 1655
+ 1653 1656
+ 1657 200
= 1651 1658
+ 200 797
s 1660
+ 1661 0
= 1662 248
imp 1663 53
all 1664
imp 1665 53
s 170
+ 1667 0
= 1668 169
imp 1669 53
all 1670
imp 1671 53
v n20
* 1673 228
+ 1550 1674
+ 220 1675
+ 1676 1
* 1673 224
+ 1678 1546
+ 234 1679
+ 1680 200
= 1677 1681
+ 1545 1419
+ 1683 0
= 1684 251
imp 1685 53
all 1686
imp 1687 53
imp 247 1688
imp 1682 1689
imp 156 1690
imp 217 1691
all 1692
all 1693
all 1694
all 1695
imp 1696 53
imp 1672 1697
imp 1698 53
imp 1699 53
imp 1666 1700
imp 1701 53
* 248 1449
* 221 1457
+ 1703 1704
+ 1390 1705
+ 1706 1
* 221 1449
* 248 1457
+ 1708 1709
+ 1393 1710
+ 1711 200
= 1707 1712
+ 200 174
s 1714
+ 1715 0
= 1716 173
imp 1717 53
all 1718
imp 1719 53
s 178
+ 1721 0
= 1722 177
imp 1723 53
all 1724
imp 1725 53
* 174 797
+ 1727 1599
+ 1487 1486
* 221 1729
+ 311 1477
* 248 1731
+ 1730 1732
+ 1728 1733
+ 1734 20
* 177 797
* 174 169
+ 1736 1737
* 248 1729
* 221 1731
+ 1739 1740
+ 1738 1741
+ 1742 271
= 1735 1743
+ 194 1609
* 178 797
+ 1746 1618
+ 1745 1747
+ 1748 0
* 174 170
+ 1622 1750
* 270 797
+ 1752 1608
+ 1751 1753
+ 1754 8
= 1749 1755
imp 1756 1146
imp 156 1757
imp 1744 1758
imp 1139 1759
imp 1726 1760
imp 1720 1761
imp 1713 1762
imp 813 1763
imp 1004 1764
imp 1702 1765
imp 1659 1766
imp 1387 1767
imp 1385 1768
imp 1644 1769
all 1770
all 1771
* 226 221
= 1773 1
* 248 248
+ 1775 1645
* 221 1518
* 226 1525
+ 1777 1778
+ 1776 1779
+ 1780 1
* 797 248
+ 1782 1515
* 226 1518
* 221 1525
+ 1784 1785
+ 1783 1786
+ 1787 200
= 1781 1788
+ 200 248
s 1790
+ 1791 0
= 1792 221
imp 1793 53
all 1794
imp 1795 53
s 169
+ 1797 0
= 1798 797
imp 1799 53
all 1800
imp 1801 53
v n21
* 1803 228
+ 1678 1804
+ 220 1805
+ 1806 1
* 1803 224
+ 1808 1674
+ 234 1809
+ 1810 200
= 1807 1811
+ 1673 1545
+ 1813 0
= 1814 251
imp 1815 53
all 1816
imp 1817 53
imp 247 1818
imp 1812 1819
imp 156 1820
imp 217 1821
all 1822
all 1823
all 1824
all 1825
imp 1826 53
imp 1802 1827
imp 1828 53
imp 1829 53
imp 1796 1830
imp 1831 53
* 221 186
* 226 189
+ 1833 1834
+ 183 1835
+ 1836 1
* 226 186
* 221 189
+ 1838 1839
+ 195 1840
+ 1841 200
= 1837 1842
* 173 248
+ 1844 1727
+ 1609 1608
* 226 1846
+ 1477 1599
* 221 1848
+ 1847 1849
+ 1845 1850
+ 1851 20
* 174 248
* 173 797
+ 1853 1854
* 221 1846
* 226 1848
+ 1856 1857
+ 1855 1858
+ 1859 71
= 1852 1860
+ 1398 1737
* 177 248
+ 1863 1746
+ 1862 1864
+ 1865 0
* 173 169
+ 1750 1867
* 178 248
+ 1869 1736
+ 1868 1870
+ 1871 8
= 1866 1872
imp 1873 240
imp 156 1874
imp 1861 1875
imp 217 1876
imp 215 1877
imp 209 1878
imp 1843 1879
imp 180 1880
imp 176 1881
imp 1832 1882
imp 1789 1883
imp 172 1884
imp 1516 1885
imp 1774 1886
all 1887
all 1888
all 1889
* 1419 226
= 1891 1
* 221 221
+ 1893 1775
* 226 1646
* 1419 1653
+ 1895 1896
+ 1894 1897
+ 1898 1
* 248 221
+ 1900 1643
* 1419 1646
* 226 1653
+ 1902 1903
+ 1901 1904
+ 1905 200
= 1899 1906
+ 200 221
s 1908
+ 1909 0
= 1910 226
imp 1911 53
all 1912
imp 1913 53
s 797
+ 1915 0
= 1916 248
imp 1917 53
all 1918
imp 1919 53
v n22
* 1921 228
+ 1808 1922
+ 220 1923
+ 1924 1
* 1921 224
+ 1926 1804
+ 234 1927
+ 1928 200
= 1925 1929
+ 1803 1673
+ 1931 0
= 1932 251
imp 1933 53
all 1934
imp 1935 53
imp 247 1936
imp 1930 1937
imp 156 1938
imp 217 1939
all 1940
all 1941
all 1942
all 1943
imp 1944 53
imp 1920 1945
imp 1946 53
imp 1947 53
imp 1914 1948
imp 1949 53
* 174 86
= 1951 1
+ 182 281
* 226 1953
+ 338 1951
* 1419 1955
+ 1954 1956
+ 1389 1957
+ 1958 1
* 1419 1953
* 226 1955
+ 1960 1961
+ 1399 1962
+ 1963 200
= 1959 1964
= 306 173
imp 1966 53
all 1967
imp 1968 53
* 170 221
+ 1970 1844
* 86 797
+ 1737 1972
* 1419 1973
+ 1227 1727
* 226 1975
+ 1974 1976
+ 1971 1977
+ 1978 20
* 173 221
* 170 248
+ 1980 1981
* 226 1973
* 1419 1975
+ 1983 1984
+ 1982 1985
+ 1986 71
= 1979 1987
+ 1524 1854
* 174 221
* 86 248
+ 1990 1991
+ 1989 1992
+ 1993 0
* 170 797
+ 1867 1995
* 86 221
+ 1997 1853
+ 1996 1998
+ 1999 8
= 1994 2000
imp 2001 1428
imp 156 2002
imp 1988 2003
imp 217 2004
imp 1969 2005
imp 1412 2006
imp 1965 2007
imp 1952 2008
imp 1387 2009
imp 1950 2010
imp 1907 2011
imp 1385 2012
imp 1644 2013
imp 1892 2014
all 2015
all 2016
all 2017
all 2018
* 1545 1419
= 2020 1
* 226 226
+ 2022 1893
* 1419 1776
* 1545 1783
+ 2024 2025
+ 2023 2026
+ 2027 1
* 221 226
+ 2029 1773
* 1545 1776
* 1419 1783
+ 2031 2032
+ 2030 2033
+ 2034 200
= 2028 2035
+ 200 226
s 2037
+ 2038 0
= 2039 1419
imp 2040 53
all 2041
imp 2042 53
s 248
+ 2044 0
= 2045 221
imp 2046 53
all 2047
imp 2048 53
v n23
* 2050 228
+ 1926 2051
+ 220 2052
+ 2053 1
* 2050 224
+ 2055 1922
+ 234 2056
+ 2057 200
= 2054 2058
+ 1921 1803
+ 2060 0
= 2061 251
imp 2062 53
all 2063
imp 2064 53
imp 247 2065
imp 2059 2066
imp 156 2067
imp 217 2068
all 2069
all 2070
all 2071
all 2072
imp 2073 53
imp 2049 2074
imp 2075 53
imp 2076 53
imp 2043 2077
imp 2078 53
* 1419 282
* 1545 285
+ 2080 2081
+ 1518 2082
+ 2083 1
* 1545 282
* 1419 285
+ 2085 2086
+ 1525 2087
+ 2088 200
= 2084 2089
* 169 226
+ 2091 1970
* 274 797
+ 2093 1991
* 1545 2094
* 274 248
+ 1972 2096
* 1419 2097
+ 2095 2098
+ 2092 2099
+ 2100 20
* 170 226
* 169 221
+ 2102 2103
* 1419 2094
* 1545 2097
+ 2105 2106
+ 2104 2107
+ 2108 71
= 2101 2109
+ 1652 1981
* 274 226
+ 2112 1997
+ 2111 2113
+ 2114 0
* 169 248
+ 1995 2116
* 86 226
* 274 221
+ 2118 2119
+ 2117 2120
+ 2121 8
= 2115 2122
imp 2123 1554
imp 156 2124
imp 2110 2125
imp 217 2126
imp 310 2127
imp 1538 2128
imp 2090 2129
imp 276 2130
imp 172 2131
imp 2079 2132
imp 2036 2133
imp 1516 2134
imp 1774 2135
imp 2021 2136
all 2137
all 2138
all 2139
all 2140
all 2141
* 1673 1545
= 2143 1
* 1419 1419
+ 2145 2022
* 1545 1894
* 1673 1901
+ 2147 2148
+ 2146 2149
+ 2150 1
* 226 1419
+ 2152 1891
* 1673 1894
* 1545 1901
+ 2154 2155
+ 2153 2156
+ 2157 200
= 2151 2158
+ 200 1419
s 2160
+ 2161 0
= 2162 1545
imp 2163 53
all 2164
imp 2165 53
s 221
+ 2167 0
= 2168 226
imp 2169 53
all 2170
imp 2171 53
v n24
* 2173 228
+ 2055 2174
+ 220 2175
+ 2176 1
* 2173 224
+ 2178 2051
+ 234 2179
+ 2180 200
= 2177 2181
+ 2050 1921
+ 2183 0
= 2184 251
imp 2185 53
all 2186
imp 2187 53
imp 247 2188
imp 2182 2189
imp 156 2190
imp 217 2191
all 2192
all 2193
all 2194
all 2195
imp 2196 53
imp 2172 2197
imp 2198 53
imp 2199 53
imp 2166 2200
imp 2201 53
* 797 271
= 2203 1
+ 1645 278
* 1673 285
+ 2085 2206
+ 2205 2207
+ 2208 1
+ 1158 2203
* 1673 282
+ 2211 2081
+ 2210 2212
+ 2213 200
= 2209 2214
= 300 248
imp 2216 53
all 2217
imp 2218 53
* 797 1419
* 271 226
+ 2220 2221
+ 2096 1997
* 1673 2223
+ 1991 2119
* 1545 2225
+ 2224 2226
+ 2222 2227
+ 2228 20
* 271 1419
* 797 226
+ 2230 2231
* 1545 2223
* 1673 2225
+ 2233 2234
+ 2232 2235
+ 2236 71
= 2229 2237
* 271 221
+ 1782 2239
* 274 1419
+ 2241 2118
+ 2240 2242
+ 2243 0
* 271 248
* 797 221
+ 2245 2246
* 86 1419
+ 2248 2112
+ 2247 2249
+ 2250 8
= 2244 2251
imp 2252 1682
imp 156 2253
imp 2238 2254
imp 217 2255
imp 310 2256
imp 2219 2257
imp 2215 2258
imp 276 2259
imp 2204 2260
imp 2202 2261
imp 2159 2262
imp 1644 2263
imp 1892 2264
imp 2144 2265
all 2266
all 2267
all 2268
all 2269
all 2270
all 2271
* 1803 1673
= 2273 1
* 1545 1545
+ 2275 2145
* 1673 2023
* 1803 2030
+ 2277 2278
+ 2276 2279
+ 2280 1
* 1419 1545
+ 2282 2020
* 1803 2023
* 1673 2030
+ 2284 2285
+ 2283 2286
+ 2287 200
= 2281 2288
+ 200 1545
s 2290
+ 2291 0
= 2292 1673
imp 2293 53
all 2294
imp 2295 53
s 226
+ 2297 0
= 2298 1419
imp 2299 53
all 2300
imp 2301 53
v n25
* 2303 228
+ 2178 2304
+ 220 2305
+ 2306 1
* 2303 224
+ 2308 2174
+ 234 2309
+ 2310 200
= 2307 2311
+ 2173 2050
+ 2313 0
= 2314 251
imp 2315 53
all 2316
imp 2317 53
imp 247 2318
imp 2312 2319
imp 156 2320
imp 217 2321
all 2322
all 2323
all 2324
all 2325
imp 2326 53
imp 2302 2327
imp 2328 53
imp 2329 53
imp 2296 2330
imp 2331 53
* 1803 285
+ 2211 2333
+ 279 2334
+ 2335 1
* 1803 282
+ 2337 2206
+ 291 2338
+ 2339 200
= 2336 2340
* 270 1545
+ 2342 2230
+ 2119 2118
* 1803 2344
+ 1997 2112
* 1673 2346
+ 2345 2347
+ 2343 2348
+ 2349 20
* 271 1545
* 270 1419
+ 2351 2352
* 1673 2344
* 1803 2346
+ 2354 2355
+ 2353 2356
+ 2357 71
= 2350 2358
* 270 221
+ 2360 2221
* 274 1545
+ 2362 2248
+ 2361 2363
+ 2364 0
* 270 226
+ 2239 2366
* 86 1545
+ 2368 2241
+ 2367 2369
+ 2370 8
= 2365 2371
imp 2372 1812
imp 156 2373
imp 2359 2374
imp 217 2375
imp 310 2376
imp 304 2377
imp 2341 2378
imp 276 2379
imp 273 2380
imp 2332 2381
imp 2289 2382
imp 1774 2383
imp 2021 2384
imp 2274 2385
all 2386
all 2387
all 2388
all 2389
all 2390
all 2391
all 2392
* 1921 1803
= 2394 1
* 1419 178
= 2396 1
* 1673 1673
+ 2398 2275
+ 2145 185
* 1803 2400
* 178 1419
+ 2402 2396
* 1921 2403
+ 2401 2404
+ 2399 2405
+ 2406 1
* 1545 1673
+ 2408 2143
* 1921 2400
* 1803 2403
+ 2410 2411
+ 2409 2412
+ 2413 200
= 2407 2414
+ 200 1673
s 2416
+ 2417 0
= 2418 1803
imp 2419 53
all 2420
imp 2421 53
= 211 1545
imp 2423 53
all 2424
imp 2425 53
v n26
* 2427 228
+ 2308 2428
+ 220 2429
+ 2430 1
* 2427 224
+ 2432 2304
+ 234 2433
+ 2434 200
= 2431 2435
+ 2303 2173
+ 2437 0
= 2438 251
imp 2439 53
all 2440
imp 2441 53
imp 247 2442
imp 2436 2443
imp 156 2444
imp 217 2445
all 2446
all 2447
all 2448
all 2449
imp 2450 53
imp 2426 2451
imp 2452 53
imp 2453 53
imp 2422 2454
imp 2455 53
* 1921 285
+ 2337 2457
+ 279 2458
+ 2459 1
* 1921 282
+ 2461 2333
+ 291 2462
+ 2463 200
= 2460 2464
* 270 1673
+ 2466 2351
+ 314 2248
* 1921 2468
+ 318 2241
* 1803 2470
+ 2469 2471
+ 2467 2472
+ 2473 20
* 271 1673
+ 2475 2342
* 1803 2468
* 1921 2470
+ 2477 2478
+ 2476 2479
+ 2480 71
= 2474 2481
+ 334 2230
* 274 1673
+ 2484 2368
+ 2483 2485
+ 2486 0
+ 342 2352
* 86 1673
+ 2489 2362
+ 2488 2490
+ 2491 8
= 2487 2492
imp 2493 1930
imp 156 2494
imp 2482 2495
imp 217 2496
imp 310 2497
imp 304 2498
imp 2465 2499
imp 276 2500
imp 273 2501
imp 2456 2502
imp 2415 2503
imp 2397 2504
imp 2144 2505
imp 2395 2506
all 2507
all 2508
all 2509
all 2510
all 2511
all 2512
all 2513
all 2514
* 2050 1921
= 2516 1
* 1803 1803
+ 2518 2398
* 1921 186
* 2050 189
+ 2520 2521
+ 2519 2522
+ 2523 1
* 1673 1803
+ 2525 2273
* 2050 186
* 1921 189
+ 2527 2528
+ 2526 2529
+ 2530 200
= 2524 2531
+ 200 1803
s 2533
+ 2534 0
= 2535 1921
imp 2536 53
all 2537
imp 2538 53
v n27
* 2540 228
+ 2432 2541
+ 220 2542
+ 2543 1
* 2540 224
+ 2545 2428
+ 234 2546
+ 2547 200
= 2544 2548
+ 2427 2303
+ 2550 0
= 2551 251
imp 2552 53
all 2553
imp 2554 53
imp 247 2555
imp 2549 2556
imp 156 2557
imp 217 2558
all 2559
all 2560
all 2561
all 2562
imp 2563 53
imp 215 2564
imp 2565 53
imp 2566 53
imp 2539 2567
imp 2568 53
* 2050 285
+ 2461 2570
+ 279 2571
+ 2572 1
* 2050 282
+ 2574 2457
+ 291 2575
+ 2576 200
= 2573 2577
* 270 1803
+ 2579 2475
* 2050 316
* 1921 320
+ 2581 2582
+ 2580 2583
+ 2584 20
* 271 1803
+ 2586 2466
* 1921 316
* 2050 320
+ 2588 2589
+ 2587 2590
+ 2591 71
= 2585 2592
* 274 1803
+ 2594 2489
+ 336 2595
+ 2596 0
* 86 1803
+ 2598 2484
+ 344 2599
+ 2600 8
= 2597 2601
imp 2602 2059
imp 156 2603
imp 2593 2604
imp 217 2605
imp 310 2606
imp 304 2607
imp 2578 2608
imp 276 2609
imp 273 2610
imp 2569 2611
imp 2532 2612
imp 180 2613
imp 2274 2614
imp 2517 2615
all 2616
all 2617
all 2618
all 2619
all 2620
all 2621
all 2622
all 2623
all 2624
* 2173 2050
= 2626 1
* 1921 174
= 2628 1
* 1921 1921
+ 2630 182
* 2173 189
+ 2527 2632
+ 2631 2633
+ 2634 1
* 174 1921
+ 2636 2628
* 2173 186
+ 2638 2521
+ 2637 2639
+ 2640 200
= 2635 2641
= 205 2050
imp 2643 53
all 2644
imp 2645 53
v n28
* 2647 228
+ 2545 2648
+ 220 2649
+ 2650 1
* 2647 224
+ 2652 2541
+ 234 2653
+ 2654 200
= 2651 2655
+ 2540 248
+ 2657 0
= 2658 251
imp 2659 53
all 2660
imp 2661 53
imp 247 2662
imp 2656 2663
imp 156 2664
imp 217 2665
all 2666
all 2667
all 2668
all 2669
imp 2670 53
imp 215 2671
imp 2672 53
imp 2673 53
imp 2646 2674
imp 2675 53
* 2173 285
+ 2574 2677
+ 279 2678
+ 2679 1
* 2173 282
+ 2681 2570
+ 291 2682
+ 2683 200
= 2680 2684
* 270 1921
+ 2686 312
* 2173 316
+ 2688 2589
+ 2687 2689
+ 2690 20
* 271 1921
+ 2692 326
* 2173 320
+ 2581 2694
+ 2693 2695
+ 2696 71
= 2691 2697
* 274 1921
+ 2699 338
+ 336 2700
+ 2701 0
* 86 1921
+ 2703 346
+ 344 2704
+ 2705 8
= 2702 2706
imp 2707 2182
imp 156 2708
imp 2698 2709
imp 217 2710
imp 310 2711
imp 304 2712
imp 2685 2713
imp 276 2714
imp 273 2715
imp 2676 2716
imp 2642 2717
imp 180 2718
imp 2629 2719
imp 2627 2720
all 2721
all 2722
all 2723
all 2724
all 2725
all 2726
all 2727
all 2728
all 2729
all 2730
* 2303 2173
= 2732 1
* 2303 189
+ 2638 2734
+ 183 2735
+ 2736 1
* 2303 186
+ 2738 2632
+ 195 2739
+ 2740 200
= 2737 2741
v n29
* 2743 228
+ 2652 2744
+ 220 2745
+ 2746 1
* 2743 224
+ 2748 2648
+ 234 2749
+ 2750 200
= 2747 2751
imp 2752 256
imp 156 2753
imp 217 2754
all 2755
all 2756
all 2757
all 2758
imp 2759 53
imp 215 2760
imp 2761 53
imp 2762 53
imp 209 2763
imp 2764 53
* 2303 285
+ 2681 2766
+ 279 2767
+ 2768 1
* 2303 282
+ 2770 2677
+ 291 2771
+ 2772 200
= 2769 2773
* 2303 316
+ 2775 2694
+ 313 2776
+ 2777 20
* 2303 320
+ 2688 2779
+ 327 2780
+ 2781 71
= 2778 2782
imp 350 2312
imp 156 2784
imp 2783 2785
imp 217 2786
imp 310 2787
imp 304 2788
imp 2774 2789
imp 276 2790
imp 273 2791
imp 2765 2792
imp 2742 2793
imp 180 2794
imp 176 2795
imp 2733 2796
all 2797
all 2798
all 2799
all 2800
all 2801
all 2802
all 2803
all 2804
all 2805
all 2806
all 2807
* 2427 170
= 2809 1
* 2427 189
+ 187 2811
+ 183 2812
+ 2813 1
* 2427 186
+ 2815 197
+ 195 2816
+ 2817 200
= 2814 2818
v n30
* 2820 228
+ 225 2821
+ 220 2822
+ 2823 1
* 2820 224
+ 2825 236
+ 234 2826
+ 2827 200
= 2824 2828
imp 2829 256
imp 156 2830
imp 217 2831
all 2832
all 2833
all 2834
all 2835
imp 2836 53
imp 215 2837
imp 2838 53
imp 2839 53
imp 209 2840
imp 2841 53
* 2427 285
+ 283 2843
+ 279 2844
+ 2845 1
* 2427 282
+ 2847 293
+ 291 2848
+ 2849 200
= 2846 2850
* 2427 316
+ 2852 321
+ 313 2853
+ 2854 20
* 2427 320
+ 328 2856
+ 327 2857
+ 2858 71
= 2855 2859
+ 351 2428
+ 220 2861
+ 2862 1
+ 2432 357
+ 234 2864
+ 2865 200
= 2863 2866
imp 350 2867
imp 156 2868
imp 2860 2869
imp 217 2870
imp 310 2871
imp 304 2872
imp 2851 2873
imp 276 2874
imp 273 2875
imp 2842 2876
imp 2819 2877
imp 180 2878
imp 176 2879
imp 2810 2880
all 2881
all 2882
all 2883
all 2884
all 2885
all 2886
all 2887
all 2888
all 2889
all 2890
all 2891
all 2892
mp 389 794 794
spec 388 169 2894
spec 2893 170 2895
spec 2808 173 2896
spec 2731 174 2897
spec 2625 177 2898
spec 2515 178 2899
spec 2393 270 2900
spec 2272 271 2901
spec 2142 274 2902
spec 2019 86 2903
spec 1890 71 2904
spec 1772 20 2905
spec 1642 8 2906
spec 1514 0 2907
mp 172 2908 794
mp 176 2909 794
mp 180 2910 794
mp 202 2911 794
mp 269 2912 794
mp 273 2913 794
mp 276 2914 794
mp 297 2915 794
mp 304 2916 794
mp 310 2917 794
mp 217 2918 794
mp 333 2919 794
mp 156 2920 794
mp 350 2921 794
mp 361 794 2922
s 1492
+ 2924 0
= 2925 1484
imp 2926 53
all 2927
imp 2928 53
+ 1484 0
= 2930 1493
s 1614
+ 2932 0
= 2933 1606
imp 2934 53
all 2935
imp 2936 53
= 10 274
imp 2938 53
all 2939
imp 2940 53
imp 2937 2941
imp 2931 2942
+ 1606 0
+ 1614 8
= 2944 2945
s 1742
+ 2947 0
= 2948 1734
imp 2949 53
all 2950
imp 2951 53
imp 2952 394
imp 2946 2953
all 2954
+ 1734 0
= 2956 21
= 417 1851
imp 2958 53
all 2959
imp 2960 53
imp 2961 394
imp 2957 2962
all 2963
all 2964
spec 426 323 794
spec 2965 331 2966
spec 2955 71 2967
spec 2943 20 2968
mp 333 2969 794
* 271 0
= 2971 1
+ 278 223
* 169 2973
* 0 271
+ 2975 2971
* 797 2976
+ 2974 2977
+ 1449 2978
+ 2979 1
* 797 2973
* 169 2976
+ 2981 2982
+ 1457 2983
+ 2984 200
= 2980 2985
= 10 270
imp 2987 53
all 2988
imp 2989 53
+ 326 687
* 797 2991
+ 695 311
* 248 2993
+ 2992 2994
+ 1610 2995
s 2996
+ 2997 0
* 248 2991
* 797 2993
+ 2999 3000
+ 1600 3001
= 2998 3002
imp 3003 53
all 3004
imp 3005 53
imp 2990 3006
imp 1470 3007
imp 2986 3008
imp 2972 3009
imp 813 3010
imp 1448 3011
imp 1405 3012
imp 1004 3013
imp 1387 3014
imp 1385 3015
+ 186 884
+ 3017 1
+ 189 888
+ 3019 200
= 3018 3020
+ 676 834
* 248 3022
+ 687 823
* 221 3024
+ 3023 3025
+ 1738 3026
s 3027
+ 3028 0
* 221 3022
* 248 3024
+ 3030 3031
+ 1728 3032
= 3029 3033
imp 3034 53
all 3035
imp 3036 53
imp 394 3037
imp 1592 3038
imp 3021 3039
imp 156 3040
imp 180 3041
imp 1574 3042
imp 1531 3043
imp 176 3044
imp 172 3045
imp 1516 3046
all 3047
* 174 20
= 3049 1
+ 182 219
+ 3051 991
+ 3052 1
+ 664 3049
+ 3054 994
+ 3055 200
= 3053 3056
= 243 173
imp 3058 53
all 3059
imp 3060 53
+ 1072 1854
+ 823 912
* 221 3063
+ 834 904
* 226 3065
+ 3064 3066
+ 3062 3067
s 3068
+ 3069 0
+ 1844 1005
* 226 3063
* 221 3065
+ 3072 3073
+ 3071 3074
= 3070 3075
imp 3076 53
all 3077
imp 3078 53
imp 394 3079
imp 3061 3080
imp 3057 3081
imp 156 3082
imp 3050 3083
imp 1702 3084
imp 1659 3085
imp 1387 3086
imp 1385 3087
imp 1644 3088
all 3089
all 3090
* 71 221
+ 3092 1991
+ 904 1020
* 226 3094
+ 912 1012
* 1419 3096
+ 3095 3097
+ 3093 3098
s 3099
+ 3100 0
+ 1997 1072
* 1419 3094
* 226 3096
+ 3103 3104
+ 3102 3105
= 3101 3106
imp 3107 53
all 3108
imp 3109 53
imp 394 3110
imp 247 3111
imp 240 3112
imp 156 3113
imp 217 3114
imp 1832 3115
imp 1789 3116
imp 172 3117
imp 1516 3118
imp 1774 3119
all 3120
all 3121
all 3122
* 797 86
= 3124 1
+ 1645 281
* 226 3126
+ 1972 3124
* 1419 3128
+ 3127 3129
+ 1894 3130
+ 3131 1
* 1419 3126
* 226 3128
+ 3133 3134
+ 1901 3135
+ 3136 200
= 3132 3137
= 306 248
imp 3139 53
all 3140
imp 3141 53
imp 3142 1945
imp 3143 53
imp 3144 53
imp 1914 3145
imp 3146 53
* 71 226
+ 3148 1997
+ 473 1087
* 1419 3150
+ 477 1079
* 1545 3152
+ 3151 3153
+ 3149 3154
s 3155
+ 3156 0
+ 2118 3092
* 1545 3150
* 1419 3152
+ 3159 3160
+ 3158 3161
= 3157 3162
imp 3163 53
all 3164
imp 3165 53
imp 394 3166
imp 247 3167
imp 1428 3168
imp 156 3169
imp 217 3170
imp 3147 3171
imp 3138 3172
imp 3125 3173
imp 1644 3174
imp 1892 3175
all 3176
all 3177
all 3178
all 3179
+ 2023 2082
+ 3181 1
+ 2030 2087
+ 3183 200
= 3182 3184
imp 310 2074
imp 3186 53
imp 3187 53
imp 2043 3188
imp 3189 53
* 71 1419
+ 3191 2118
* 1545 475
* 1673 479
+ 3193 3194
+ 3192 3195
s 3196
+ 3197 0
+ 2248 3148
* 1673 475
* 1545 479
+ 3200 3201
+ 3199 3202
= 3198 3203
imp 3204 53
all 3205
imp 3206 53
imp 394 3207
imp 247 3208
imp 1554 3209
imp 156 3210
imp 217 3211
imp 3190 3212
imp 3185 3213
imp 276 3214
imp 1774 3215
imp 2021 3216
all 3217
all 3218
all 3219
all 3220
all 3221
* 1419 271
= 3223 1
+ 2145 278
+ 3225 2207
+ 3226 1
+ 2230 3223
+ 3228 2212
+ 3229 200
= 3227 3230
= 300 1545
imp 3232 53
all 3233
imp 3234 53
+ 2050 173
+ 3236 0
= 3237 251
imp 3238 53
all 3239
imp 3240 53
imp 247 3241
imp 2182 3242
imp 156 3243
imp 217 3244
all 3245
all 3246
all 3247
all 3248
imp 3249 53
imp 310 3250
imp 3251 53
imp 3252 53
imp 3235 3253
imp 3254 53
* 71 1545
+ 3256 471
* 1803 479
+ 3200 3258
+ 3257 3259
s 3260
+ 3261 0
+ 2368 485
* 1803 475
+ 3264 3194
+ 3263 3265
= 3262 3266
imp 3267 53
all 3268
imp 3269 53
imp 394 3270
imp 247 3271
imp 1682 3272
imp 156 3273
imp 217 3274
imp 3255 3275
imp 3231 3276
imp 276 3277
imp 3224 3278
imp 2144 3279
all 3280
all 3281
all 3282
all 3283
all 3284
all 3285
imp 2312 445
imp 156 3287
imp 217 3288
all 3289
all 3290
all 3291
all 3292
imp 3293 53
imp 310 3294
imp 3295 53
imp 3296 53
imp 304 3297
imp 3298 53
* 1921 479
+ 3264 3300
+ 472 3301
s 3302
+ 3303 0
* 1921 475
+ 3305 3258
+ 486 3306
= 3304 3307
imp 3308 53
all 3309
imp 3310 53
imp 394 3311
imp 247 3312
imp 1812 3313
imp 156 3314
imp 217 3315
imp 3299 3316
imp 2341 3317
imp 276 3318
imp 273 3319
imp 2274 3320
all 3321
all 3322
all 3323
all 3324
all 3325
all 3326
all 3327
* 1921 178
= 3329 1
+ 428 2457
+ 279 3331
+ 3332 1
+ 2461 434
+ 291 3334
+ 3335 200
= 3333 3336
imp 2867 445
imp 156 3338
imp 217 3339
all 3340
all 3341
all 3342
all 3343
imp 3344 53
imp 310 3345
imp 3346 53
imp 3347 53
imp 304 3348
imp 3349 53
+ 459 1922
+ 220 3351
+ 3352 1
+ 1926 465
+ 234 3354
+ 3355 200
= 3353 3356
* 2050 479
+ 476 3358
+ 472 3359
s 3360
+ 3361 0
* 2050 475
+ 3363 488
+ 486 3364
= 3362 3365
imp 3366 53
all 3367
imp 3368 53
imp 394 3369
imp 247 3370
imp 3357 3371
imp 156 3372
imp 217 3373
imp 3350 3374
imp 3337 3375
imp 276 3376
imp 273 3377
imp 3330 3378
all 3379
all 3380
all 3381
all 3382
all 3383
all 3384
all 3385
all 3386
mp 545 794 794
spec 513 169 3388
spec 3387 170 3389
spec 3328 173 3390
spec 3286 174 3391
spec 3222 177 3392
spec 3180 178 3393
spec 3123 270 3394
spec 3091 271 3395
spec 3048 274 3396
spec 3016 86 3397
mp 172 3398 794
mp 176 3399 794
mp 180 3400 794
mp 202 3401 794
mp 269 3402 794
mp 273 3403 794
mp 276 3404 794
mp 297 3405 794
mp 304 3406 794
mp 310 3407 794
mp 2929 2970 3408
mp 421 794 3409
+ 1498 0
= 3411 971
imp 3412 53
all 3413
imp 3414 53
+ 1625 0
= 3416 1620
imp 3417 53
all 3418
imp 3419 53
imp 3420 1300
imp 1500 3421
+ 1754 0
= 3423 1748
imp 3424 53
all 3425
imp 3426 53
imp 3427 142
imp 1627 3428
all 3429
= 1749 21
= 72 1865
imp 3432 53
all 3433
imp 3434 53
imp 3435 142
imp 3431 3436
all 3437
all 3438
spec 555 340 794
spec 3439 348 3440
spec 3430 8 3441
spec 3422 0 3442
mp 350 3443 794
+ 912 1486
+ 1623 3445
+ 3446 0
+ 1618 834
+ 1617 3448
= 3447 3449
imp 3450 53
all 3451
imp 3452 53
imp 2990 3453
imp 1470 3454
imp 2986 3455
imp 2972 3456
imp 813 3457
imp 1448 3458
imp 1405 3459
imp 1004 3460
imp 1387 3461
imp 1385 3462
+ 1020 904
+ 1751 3464
+ 3465 0
+ 1012 912
+ 1745 3467
= 3466 3468
imp 3469 53
all 3470
imp 3471 53
imp 394 3472
imp 1592 3473
imp 3021 3474
imp 156 3475
imp 180 3476
imp 1574 3477
imp 1531 3478
imp 176 3479
imp 172 3480
imp 1516 3481
all 3482
+ 814 1867
+ 1087 1012
+ 3484 3485
+ 3486 0
+ 1398 897
+ 1079 1020
+ 3488 3489
= 3487 3490
imp 3491 53
all 3492
imp 3493 53
imp 394 3494
imp 3061 3495
imp 3057 3496
imp 156 3497
imp 3050 3498
imp 1702 3499
imp 1659 3500
imp 1387 3501
imp 1385 3502
imp 1644 3503
all 3504
all 3505
+ 897 1972
* 8 221
+ 3508 1079
+ 3507 3509
+ 3510 0
+ 1227 1005
* 20 221
+ 3513 1087
+ 3512 3514
= 3511 3515
imp 3516 53
all 3517
imp 3518 53
imp 394 3519
imp 247 3520
imp 240 3521
imp 156 3522
imp 217 3523
imp 1832 3524
imp 1789 3525
imp 172 3526
imp 1516 3527
imp 1774 3528
all 3529
all 3530
all 3531
+ 586 1991
* 8 226
+ 3534 3513
+ 3533 3535
+ 3536 0
+ 284 1072
* 20 226
+ 3539 3508
+ 3538 3540
= 3537 3541
imp 3542 53
all 3543
imp 3544 53
imp 394 3545
imp 247 3546
imp 1428 3547
imp 156 3548
imp 217 3549
imp 3147 3550
imp 3138 3551
imp 3125 3552
imp 1644 3553
imp 1892 3554
all 3555
all 3556
all 3557
all 3558
* 8 1419
+ 3560 3539
+ 588 3561
+ 3562 0
* 20 1419
+ 3564 3534
+ 595 3565
= 3563 3566
imp 3567 53
all 3568
imp 3569 53
imp 394 3570
imp 247 3571
imp 1554 3572
imp 156 3573
imp 217 3574
imp 3190 3575
imp 3185 3576
imp 276 3577
imp 1774 3578
imp 2021 3579
all 3580
all 3581
all 3582
all 3583
all 3584
* 8 1545
+ 3586 590
+ 588 3587
+ 3588 0
* 20 1545
+ 3590 597
+ 595 3591
= 3589 3592
imp 3593 53
all 3594
imp 3595 53
imp 394 3596
imp 247 3597
imp 1682 3598
imp 156 3599
imp 217 3600
imp 3255 3601
imp 3231 3602
imp 276 3603
imp 3224 3604
imp 2144 3605
all 3606
all 3607
all 3608
all 3609
all 3610
all 3611
imp 1812 605
imp 156 3613
imp 217 3614
imp 3299 3615
imp 2341 3616
imp 276 3617
imp 273 3618
imp 2274 3619
all 3620
all 3621
all 3622
all 3623
all 3624
all 3625
all 3626
imp 3357 605
imp 156 3628
imp 217 3629
imp 3350 3630
imp 3337 3631
imp 276 3632
imp 273 3633
imp 3330 3634
all 3635
all 3636
all 3637
all 3638
all 3639
all 3640
all 3641
all 3642
mp 626 794 794
spec 622 169 3644
spec 3643 170 3645
spec 3627 173 3646
spec 3612 174 3647
spec 3585 177 3648
spec 3559 178 3649
spec 3532 270 3650
spec 3506 271 3651
spec 3483 274 3652
spec 3463 86 3653
mp 172 3654 794
mp 176 3655 794
mp 180 3656 794
mp 202 3657 794
mp 269 3658 794
mp 273 3659 794
mp 276 3660 794
mp 297 3661 794
mp 304 3662 794
mp 310 3663 794
mp 3415 3444 3664
mp 142 794 3665
imp 1500 1307
imp 1275 3667
imp 1494 3668
imp 1273 3669
imp 1476 3670
imp 1470 3671
imp 1463 3672
imp 832 3673
imp 813 3674
imp 1448 3675
imp 1405 3676
imp 1004 3677
imp 1387 3678
imp 1385 3679
imp 1627 1221
imp 156 3681
imp 1616 3682
imp 276 3683
imp 1598 3684
imp 1592 3685
imp 1585 3686
imp 273 3687
imp 180 3688
imp 1574 3689
imp 1531 3690
imp 176 3691
imp 172 3692
imp 1516 3693
all 3694
imp 1756 1157
imp 156 3696
imp 1744 3697
imp 1139 3698
imp 1726 3699
imp 1720 3700
imp 1713 3701
imp 813 3702
imp 1004 3703
imp 1702 3704
imp 1659 3705
imp 1387 3706
imp 1385 3707
imp 1644 3708
all 3709
all 3710
imp 1873 1071
imp 156 3712
imp 1861 3713
imp 217 3714
imp 215 3715
imp 209 3716
imp 1843 3717
imp 180 3718
imp 176 3719
imp 1832 3720
imp 1789 3721
imp 172 3722
imp 1516 3723
imp 1774 3724
all 3725
all 3726
all 3727
+ 169 170
= 629 3729
imp 3730 53
all 3731
imp 3732 53
imp 2001 3733
imp 156 3734
imp 1988 3735
imp 217 3736
imp 1969 3737
imp 1412 3738
imp 1965 3739
imp 1952 3740
imp 1387 3741
imp 1950 3742
imp 1907 3743
imp 1385 3744
imp 1644 3745
imp 1892 3746
all 3747
all 3748
all 3749
all 3750
+ 797 169
= 629 3752
imp 3753 53
all 3754
imp 3755 53
imp 2123 3756
imp 156 3757
imp 2110 3758
imp 217 3759
imp 310 3760
imp 1538 3761
imp 2090 3762
imp 276 3763
imp 172 3764
imp 2079 3765
imp 2036 3766
imp 1516 3767
imp 1774 3768
imp 2021 3769
all 3770
all 3771
all 3772
all 3773
all 3774
+ 248 270
= 629 3776
imp 3777 53
all 3778
imp 3779 53
imp 2252 3780
imp 156 3781
imp 2238 3782
imp 217 3783
imp 310 3784
imp 2219 3785
imp 2215 3786
imp 276 3787
imp 2204 3788
imp 2202 3789
imp 2159 3790
imp 1644 3791
imp 1892 3792
imp 2144 3793
all 3794
all 3795
all 3796
all 3797
all 3798
all 3799
imp 2372 633
imp 156 3801
imp 2359 3802
imp 217 3803
imp 310 3804
imp 304 3805
imp 2341 3806
imp 276 3807
imp 273 3808
imp 2332 3809
imp 2289 3810
imp 1774 3811
imp 2021 3812
imp 2274 3813
all 3814
all 3815
all 3816
all 3817
all 3818
all 3819
all 3820
imp 2493 633
imp 156 3822
imp 2482 3823
imp 217 3824
imp 310 3825
imp 304 3826
imp 2465 3827
imp 276 3828
imp 273 3829
imp 2456 3830
imp 2415 3831
imp 2397 3832
imp 2144 3833
imp 2395 3834
all 3835
all 3836
all 3837
all 3838
all 3839
all 3840
all 3841
all 3842
imp 2602 633
imp 156 3844
imp 2593 3845
imp 217 3846
imp 310 3847
imp 304 3848
imp 2578 3849
imp 276 3850
imp 273 3851
imp 2569 3852
imp 2532 3853
imp 180 3854
imp 2274 3855
imp 2517 3856
all 3857
all 3858
all 3859
all 3860
all 3861
all 3862
all 3863
all 3864
all 3865
imp 2707 633
imp 156 3867
imp 2698 3868
imp 217 3869
imp 310 3870
imp 304 3871
imp 2685 3872
imp 276 3873
imp 273 3874
imp 2676 3875
imp 2642 3876
imp 180 3877
imp 2629 3878
imp 2627 3879
all 3880
all 3881
all 3882
all 3883
all 3884
all 3885
all 3886
all 3887
all 3888
all 3889
imp 2783 635
imp 217 3891
imp 310 3892
imp 304 3893
imp 2774 3894
imp 276 3895
imp 273 3896
imp 2765 3897
imp 2742 3898
imp 180 3899
imp 176 3900
imp 2733 3901
all 3902
all 3903
all 3904
all 3905
all 3906
all 3907
all 3908
all 3909
all 3910
all 3911
all 3912
imp 2860 635
imp 217 3914
imp 310 3915
imp 304 3916
imp 2851 3917
imp 276 3918
imp 273 3919
imp 2842 3920
imp 2819 3921
imp 180 3922
imp 176 3923
imp 2810 3924
all 3925
all 3926
all 3927
all 3928
all 3929
all 3930
all 3931
all 3932
all 3933
all 3934
all 3935
all 3936
mp 661 794 794
spec 660 169 3938
spec 3937 170 3939
spec 3913 173 3940
spec 3890 174 3941
spec 3866 177 3942
spec 3843 178 3943
spec 3821 270 3944
spec 3800 271 3945
spec 3775 274 3946
spec 3751 86 3947
spec 3728 71 3948
spec 3711 20 3949
spec 3695 8 3950
spec 3680 0 3951
mp 172 3952 794
mp 176 3953 794
mp 180 3954 794
mp 202 3955 794
mp 269 3956 794
mp 273 3957 794
mp 276 3958 794
mp 297 3959 794
mp 304 3960 794
mp 310 3961 794
mp 217 3962 794
mp 333 3963 794
mp 156 3964 794
mp 350 3965 794
mp 633 794 3966
imp 1500 1340
imp 1275 3968
imp 1494 3969
imp 1273 3970
imp 1476 3971
imp 1470 3972
imp 1463 3973
imp 832 3974
imp 813 3975
imp 1448 3976
imp 1405 3977
imp 1004 3978
imp 1387 3979
imp 1385 3980
imp 1627 1246
imp 156 3982
imp 1616 3983
imp 276 3984
imp 1598 3985
imp 1592 3986
imp 1585 3987
imp 273 3988
imp 180 3989
imp 1574 3990
imp 1531 3991
imp 176 3992
imp 172 3993
imp 1516 3994
all 3995
imp 1756 1182
imp 156 3997
imp 1744 3998
imp 1139 3999
imp 1726 4000
imp 1720 4001
imp 1713 4002
imp 813 4003
imp 1004 4004
imp 1702 4005
imp 1659 4006
imp 1387 4007
imp 1385 4008
imp 1644 4009
all 4010
all 4011
imp 1873 1104
imp 156 4013
imp 1861 4014
imp 217 4015
imp 215 4016
imp 209 4017
imp 1843 4018
imp 180 4019
imp 176 4020
imp 1832 4021
imp 1789 4022
imp 172 4023
imp 1516 4024
imp 1774 4025
all 4026
all 4027
all 4028
+ 3092 1079
* 1419 1021
* 226 1025
+ 4031 4032
+ 4030 4033
+ 4034 173
+ 3513 1072
* 226 1021
* 1419 1025
+ 4037 4038
+ 4036 4039
+ 4040 170
= 4035 4041
+ 3508 1091
+ 1006 4043
+ 4044 86
* 0 221
+ 4046 1087
+ 1013 4047
+ 4048 174
= 4045 4049
imp 4050 53
imp 1952 4051
imp 4052 53
imp 4053 53
imp 4042 4054
imp 4055 53
imp 4056 53
imp 1387 4057
imp 4058 53
imp 2001 4059
imp 156 4060
imp 1988 4061
imp 217 4062
imp 1969 4063
imp 1412 4064
imp 1965 4065
imp 1952 4066
imp 1387 4067
imp 1950 4068
imp 1907 4069
imp 1385 4070
imp 1644 4071
imp 1892 4072
all 4073
all 4074
all 4075
all 4076
+ 3148 3513
* 1545 1088
* 1419 1092
+ 4079 4080
+ 4078 4081
+ 4082 170
+ 3539 3092
* 1419 1088
* 1545 1092
+ 4085 4086
+ 4084 4087
+ 4088 169
= 4083 4089
+ 3534 4046
+ 1073 4091
+ 4092 86
* 0 226
+ 4094 3508
+ 1080 4095
+ 4096 274
= 4093 4097
imp 4098 53
imp 276 4099
imp 4100 53
imp 4101 53
imp 4090 4102
imp 4103 53
imp 4104 53
imp 172 4105
imp 4106 53
imp 2123 4107
imp 156 4108
imp 2110 4109
imp 217 4110
imp 310 4111
imp 1538 4112
imp 2090 4113
imp 276 4114
imp 172 4115
imp 2079 4116
imp 2036 4117
imp 1516 4118
imp 1774 4119
imp 2021 4120
all 4121
all 4122
all 4123
all 4124
all 4125
+ 3191 3539
* 1673 4043
* 1545 4047
+ 4128 4129
+ 4127 4130
+ 4131 271
+ 3564 3148
* 1545 4043
* 1673 4047
+ 4134 4135
+ 4133 4136
+ 4137 797
= 4132 4138
+ 3560 4094
+ 4030 4140
+ 4141 86
* 0 1419
+ 4143 3534
+ 4036 4144
+ 4145 274
= 4142 4146
imp 4147 53
imp 276 4148
imp 4149 53
imp 4150 53
imp 4139 4151
imp 4152 53
imp 4153 53
imp 2204 4154
imp 4155 53
imp 2252 4156
imp 156 4157
imp 2238 4158
imp 217 4159
imp 310 4160
imp 2219 4161
imp 2215 4162
imp 276 4163
imp 2204 4164
imp 2202 4165
imp 2159 4166
imp 1644 4167
imp 1892 4168
imp 2144 4169
all 4170
all 4171
all 4172
all 4173
all 4174
all 4175
+ 3256 3564
* 1803 4091
* 1673 4095
+ 4178 4179
+ 4177 4180
+ 4181 271
+ 3590 3191
* 1673 4091
* 1803 4095
+ 4184 4185
+ 4183 4186
+ 4187 270
= 4182 4188
+ 3586 4143
+ 4078 4190
+ 4191 86
* 0 1545
+ 4193 3560
+ 4084 4194
+ 4195 274
= 4192 4196
imp 4197 53
imp 276 4198
imp 4199 53
imp 4200 53
imp 4189 4201
imp 4202 53
imp 4203 53
imp 273 4204
imp 4205 53
imp 2372 4206
imp 156 4207
imp 2359 4208
imp 217 4209
imp 310 4210
imp 304 4211
imp 2341 4212
imp 276 4213
imp 273 4214
imp 2332 4215
imp 2289 4216
imp 1774 4217
imp 2021 4218
imp 2274 4219
all 4220
all 4221
all 4222
all 4223
all 4224
all 4225
all 4226
* 71 1673
+ 4228 3590
+ 3560 667
* 1921 4230
+ 4143 589
* 1803 4232
+ 4231 4233
+ 4229 4234
+ 4235 271
* 20 1673
+ 4237 3256
* 1803 4230
* 1921 4232
+ 4239 4240
+ 4238 4241
+ 4242 270
= 4236 4243
+ 3191 596
* 8 1673
+ 4246 4193
+ 4245 4247
+ 4248 86
+ 3564 470
* 0 1673
+ 4251 3586
+ 4250 4252
+ 4253 274
= 4249 4254
imp 4255 53
imp 276 4256
imp 4257 53
imp 4258 53
imp 4244 4259
imp 4260 53
imp 4261 53
imp 273 4262
imp 4263 53
imp 2493 4264
imp 156 4265
imp 2482 4266
imp 217 4267
imp 310 4268
imp 304 4269
imp 2465 4270
imp 276 4271
imp 273 4272
imp 2456 4273
imp 2415 4274
imp 2397 4275
imp 2144 4276
imp 2395 4277
all 4278
all 4279
all 4280
all 4281
all 4282
all 4283
all 4284
all 4285
* 71 1803
+ 4287 4237
* 2050 668
* 1921 671
+ 4289 4290
+ 4288 4291
+ 4292 271
* 20 1803
+ 4294 4228
* 1921 668
* 2050 671
+ 4296 4297
+ 4295 4298
+ 4299 270
= 4293 4300
* 8 1803
+ 4302 4251
+ 686 4303
+ 4304 86
* 0 1803
+ 4306 4246
+ 693 4307
+ 4308 274
= 4305 4309
imp 4310 53
imp 276 4311
imp 4312 53
imp 4313 53
imp 4301 4314
imp 4315 53
imp 4316 53
imp 273 4317
imp 4318 53
imp 2602 4319
imp 156 4320
imp 2593 4321
imp 217 4322
imp 310 4323
imp 304 4324
imp 2578 4325
imp 276 4326
imp 273 4327
imp 2569 4328
imp 2532 4329
imp 180 4330
imp 2274 4331
imp 2517 4332
all 4333
all 4334
all 4335
all 4336
all 4337
all 4338
all 4339
all 4340
all 4341
* 71 1921
+ 4343 664
* 2173 668
+ 4345 4297
+ 4344 4346
+ 4347 271
* 20 1921
+ 4349 677
* 2173 671
+ 4289 4351
+ 4350 4352
+ 4353 270
= 4348 4354
* 8 1921
+ 4356 688
+ 686 4357
+ 4358 86
* 0 1921
+ 4360 695
+ 693 4361
+ 4362 274
= 4359 4363
imp 4364 53
imp 276 4365
imp 4366 53
imp 4367 53
imp 4355 4368
imp 4369 53
imp 4370 53
imp 273 4371
imp 4372 53
imp 2707 4373
imp 156 4374
imp 2698 4375
imp 217 4376
imp 310 4377
imp 304 4378
imp 2685 4379
imp 276 4380
imp 273 4381
imp 2676 4382
imp 2642 4383
imp 180 4384
imp 2629 4385
imp 2627 4386
all 4387
all 4388
all 4389
all 4390
all 4391
all 4392
all 4393
all 4394
all 4395
all 4396
* 2303 668
+ 4398 4351
+ 665 4399
+ 4400 271
* 2303 671
+ 4345 4402
+ 678 4403
+ 4404 270
= 4401 4405
imp 4406 703
imp 4407 53
imp 4408 53
imp 273 4409
imp 4410 53
imp 350 4411
imp 156 4412
imp 2783 4413
imp 217 4414
imp 310 4415
imp 304 4416
imp 2774 4417
imp 276 4418
imp 273 4419
imp 2765 4420
imp 2742 4421
imp 180 4422
imp 176 4423
imp 2733 4424
all 4425
all 4426
all 4427
all 4428
all 4429
all 4430
all 4431
all 4432
all 4433
all 4434
all 4435
* 2427 668
+ 4437 672
+ 665 4438
+ 4439 271
* 2427 671
+ 679 4441
+ 678 4442
+ 4443 270
= 4440 4444
imp 4445 703
imp 4446 53
imp 4447 53
imp 273 4448
imp 4449 53
imp 350 4450
imp 156 4451
imp 2860 4452
imp 217 4453
imp 310 4454
imp 304 4455
imp 2851 4456
imp 276 4457
imp 273 4458
imp 2842 4459
imp 2819 4460
imp 180 4461
imp 176 4462
imp 2810 4463
all 4464
all 4465
all 4466
all 4467
all 4468
all 4469
all 4470
all 4471
all 4472
all 4473
all 4474
all 4475
mp 736 794 794
spec 735 169 4477
spec 4476 170 4478
spec 4436 173 4479
spec 4397 174 4480
spec 4342 177 4481
spec 4286 178 4482
spec 4227 270 4483
spec 4176 271 4484
spec 4126 274 4485
spec 4077 86 4486
spec 4029 71 4487
spec 4012 20 4488
spec 3996 8 4489
spec 3981 0 4490
mp 172 4491 794
mp 176 4492 794
mp 180 4493 794
mp 202 4494 794
mp 269 4495 794
mp 273 4496 794
mp 276 4497 794
mp 297 4498 794
mp 304 4499 794
mp 310 4500 794
mp 217 4501 794
mp 333 4502 794
mp 156 4503 794
mp 350 4504 794
mp 708 3967 4505
intro 4506
mp 1365 3666 4507
intro 4508
mp 1368 3410 4509
intro 4510
mp 1371 2923 4511
intro 4512
mp 1374 1383 4513
intro 4514
mp 1377 1382 4515
intro 4516
mp 1380 1381 4517
intro 4518
mp 1361 1362 4519
intro 4520
mp 1270 1271 4521
intro 4522
mp 1209 1210 4523
intro 4524
intro 4525
mp 350 794 794
intro 4527
intro 4528
mp 961 794 4529
intro 4530
dne 4531
mp 350 4526 4532
intro 4533
intro 1383
intro 4535
mp 961 794 4536
intro 4537
dne 4538
mp 156 4534 4539
intro 4540
mp 962 4541 794
intro 4542
mp 333 794 794
intro 4544
intro 4545
mp 1136 794 4546
intro 4547
dne 4548
mp 333 4543 4549
intro 4550
intro 1382
intro 4552
mp 1136 794 4553
intro 4554
dne 4555
mp 217 4551 4556
intro 4557
mp 1137 4558 794
mp 1134 794 4559
intro 4560
gen 4561
mp 964 794 4562
intro 4563
dne 4564
mp 1067 794 4565
intro 4566
gen 4567
mp 967 990 4568
intro 4569
dne 4570
mp 959 794 4571
intro 4572
gen 4573
mp 757 794 4574
intro 4575
dne 4576
mp 882 794 4577
intro 4578
gen 4579
mp 760 796 4580
intro 4581
dne 4582
intro 4583
intro 4584
intro 4585
intro 4586
intro 4587
intro 4588
intro 4589
intro 4590
intro 4591
intro 4592
gen 4593
gen 4594
gen 4595
gen 4596
gen 4597
gen 4598
gen 4599
gen 4600
gen 4601
gen 4602
intro 4603
intro 4604
intro 4605
intro 4606
intro 4607
intro 4608
intro 794
mp 737 4609 4610
intro 4611
mp 662 4612 4610
intro 4613
mp 623 794 794
intro 4615
intro 4616
mp 625 794 4617
intro 4618
dne 4619
intro 4620
mp 627 4614 4621
intro 4622
+ 8 71
+ 4624 0
+ 20 71
= 4625 4626
imp 4627 53
all 4628
imp 4629 53
= 22 94
imp 4631 53
all 4632
imp 4633 53
= 28 71
imp 4635 53
all 4636
imp 4637 53
imp 4634 4638
spec 112 0 794
spec 111 8 4640
spec 4639 20 4641
= 105 4626
imp 4643 53
all 4644
imp 4645 53
= 4625 94
imp 4647 53
all 4648
imp 4649 53
+ 20 86
+ 4651 0
= 4652 92
imp 4653 53
all 4654
imp 4655 53
= 93 8
imp 4657 53
all 4658
imp 4659 53
= 4652 8
imp 4661 53
all 4662
imp 4663 53
imp 4660 4664
imp 4656 4665
+ 8 20
+ 71 274
+ 4668 0
= 4669 20
imp 4670 53
all 4671
imp 4672 53
= 4669 8
imp 4674 53
all 4675
imp 4676 53
imp 67 4677
imp 4673 4678
all 4679
spec 84 40 794
spec 4680 28 4681
spec 4666 4667 4682
= 40 28
= 4624 0
imp 4685 4664
spec 69 40 794
spec 4686 28 4687
= 0 94
+ 0 71
= 72 4690
spec 18 20 794
spec 4691 0 4692
refl 28
law 4694
subst 4689 28 40 4693 4695
mp 4684 4688 4696
mp 4650 4683 4697
+ 86 8
+ 4699 0
= 4700 4626
imp 4701 53
all 4702
imp 4703 53
= 105 4699
imp 4705 53
all 4706
imp 4707 53
+ 274 20
= 93 4709
imp 4710 53
all 4711
imp 4712 53
+ 4709 0
= 4714 8
imp 4715 53
all 4716
imp 4717 53
imp 4718 4660
imp 4713 4719
+ 274 71
+ 4721 0
= 4722 20
imp 4723 53
all 4724
imp 4725 53
= 4722 8
imp 4727 53
all 4728
imp 4729 53
imp 67 4730
imp 4726 4731
all 4732
spec 84 28 794
spec 4733 72 4734
spec 4720 4667 4735
= 87 274
imp 4737 53
all 4738
imp 4739 53
+ 274 8
= 93 4741
imp 4742 53
all 4743
imp 4744 53
imp 67 4745
imp 4740 4746
+ 274 0
= 4748 271
imp 4749 53
all 4750
imp 4751 53
+ 271 8
= 4714 4753
imp 4754 53
all 4755
imp 4756 53
imp 67 4757
imp 4752 4758
all 4759
+ 271 0
= 4761 71
imp 4762 53
all 4763
imp 4764 53
+ 271 20
+ 4766 0
= 4767 94
imp 4768 53
all 4769
imp 4770 53
imp 67 4771
imp 4765 4772
all 4773
all 4774
spec 103 20 794
spec 4775 71 4776
spec 4760 0 4777
spec 4747 0 4778
mp 550 4779 794
spec 56 0 794
mp 56 4780 4781
mp 4708 4736 4782
= 72 4667
= 4699 0
imp 4785 4718
spec 69 72 794
spec 4786 4667 4787
spec 4691 8 4692
subst 4785 21 4667 4789 794
mp 4784 4788 4790
mp 4704 4783 4791
mp 4646 4698 4792
mp 4630 4642 4793
intro 4794
intro 4795
gen 4796
gen 4797
gen 4798
gen 4799
mp 556 4623 4800
intro 4801
mp 514 794 794
intro 4803
intro 4804
mp 544 794 4805
intro 4806
dne 4807
intro 4808
mp 546 4802 4809
intro 4810
imp 80 53
= 10 71
imp 4813 53
all 4814
imp 4815 53
imp 4812 4816
spec 396 8 794
spec 4817 0 4818
+ 71 20
s 4820
+ 4821 0
= 4822 4820
imp 4823 53
all 4824
imp 4825 53
spec 127 21 794
= 4700 4820
imp 4828 53
all 4829
imp 4830 53
= 4822 4699
imp 4832 53
all 4833
imp 4834 53
= 629 4709
imp 4836 53
all 4837
imp 4838 53
= 629 8
imp 4840 53
all 4841
imp 4842 53
imp 4718 4843
imp 4839 4844
= 1303 20
imp 4846 53
all 4847
imp 4848 53
= 1303 8
imp 4850 53
all 4851
imp 4852 53
imp 67 4853
imp 4849 4854
all 4855
s 21
spec 84 4857 794
spec 4856 72 4858
spec 4845 21 4859
= 629 4741
imp 4861 53
all 4862
imp 4863 53
imp 80 4864
imp 1296 4865
s 4709
+ 4867 0
= 4868 4753
imp 4869 53
all 4870
imp 4871 53
imp 67 4872
imp 310 4873
all 4874
= 1472 71
imp 4876 53
all 4877
imp 4878 53
s 4766
+ 4880 0
= 4881 94
imp 4882 53
all 4883
imp 4884 53
imp 67 4885
imp 4879 4886
all 4887
all 4888
spec 414 20 794
spec 4889 71 4890
spec 4875 8 4891
spec 4866 0 4892
mp 421 4893 794
mp 67 4894 794
mp 4835 4860 4895
spec 4786 21 4787
mp 157 4897 794
mp 4831 4896 4898
mp 4826 4827 4899
intro 4900
mp 138 4819 4901
intro 4902
intro 4903
gen 4904
gen 4905
gen 4906
gen 4907
mp 427 4811 4908
intro 4909
+ 398 20
+ 4911 0
= 4912 94
imp 4913 53
all 4914
imp 4915 53
= 405 4911
imp 4917 53
all 4918
imp 4919 53
s 4721
+ 4921 0
+ 305 71
= 4922 4923
imp 4924 53
all 4925
imp 4926 53
+ 4923 0
= 4928 8
imp 4929 53
all 4930
imp 4931 53
= 4922 8
imp 4933 53
all 4934
imp 4935 53
imp 4932 4936
imp 4927 4937
+ 271 86
s 4939
+ 4940 0
= 4941 20
imp 4942 53
all 4943
imp 4944 53
= 4941 8
imp 4946 53
all 4947
imp 4948 53
imp 67 4949
imp 4945 4950
all 4951
+ 416 8
s 94
spec 84 4954 794
spec 4952 4953 4955
spec 4938 28 4956
= 4954 4953
= 404 0
imp 4959 4936
spec 69 4954 794
spec 4960 4953 4961
= 0 4911
s 87
= 399 4964
spec 14 71 794
spec 4965 8 4966
refl 4953
law 4968
subst 4963 4953 4954 4967 4969
mp 4958 4962 4970
mp 4920 4957 4971
= 306 86
imp 4973 53
all 4974
imp 4975 53
= 4928 4699
imp 4977 53
all 4978
imp 4979 53
imp 80 4980
imp 4976 4981
= 1472 274
imp 4983 53
all 4984
imp 4985 53
+ 1471 20
+ 4987 0
= 4988 4741
imp 4989 53
all 4990
imp 4991 53
imp 67 4992
imp 4986 4993
all 4994
= 1594 71
imp 4996 53
all 4997
imp 4998 53
+ 1593 20
+ 5000 0
= 5001 94
imp 5002 53
all 5003
imp 5004 53
imp 67 5005
imp 4999 5006
all 5007
all 5008
spec 103 416 794
spec 5009 20 5010
spec 4995 8 5011
spec 4982 0 5012
mp 403 5013 794
mp 67 5014 794
mp 4916 4972 5015
intro 5016
intro 5017
gen 5018
gen 5019
gen 5020
gen 5021
mp 415 4910 5022
intro 5023
= 0 8
imp 5025 53
spec 153 0 794
spec 152 8 5027
imp 4812 1300
spec 144 8 794
spec 5029 0 5030
mp 138 5031 794
mp 142 5028 5032
= 20 0
imp 5034 80
spec 69 8 794
spec 5035 0 5036
refl 0
law 5038
subst 5025 0 8 794 5039
mp 63 5037 5040
mp 67 794 5041
intro 5042
mp 5026 5033 5043
intro 5044
gen 5045
gen 5046
mp 397 5024 5047
intro 5048
mp 390 5049 4610
intro 5050
imp 142 53
= 87 94
imp 5053 53
imp 156 5054
imp 5055 53
imp 5056 53
all 5057
imp 5058 53
imp 5059 53
all 5060
imp 5061 53
+ 20 1
= 72 5063
imp 5064 53
imp 50 5065
imp 5066 53
imp 5067 53
all 5068
imp 5069 53
spec 5060 1 794
+ 8 1
= 28 5072
imp 5073 53
imp 50 5074
imp 5075 53
spec 5068 0 794
spec 50 0 794
mp 50 794 5078
= 94 0
= 0 5063
spec 3 8 794
refl 5072
law 5083
subst 5081 5072 8 5082 5084
subst 5080 8 5072 5085 794
mp 5073 5079 5086
intro 5087
mp 5076 5077 5088
intro 5089
mp 5070 5071 5090
intro 5091
mp 5062 794 5092
mp 53 794 5093
intro 5094
gen 5095
mp 66 794 5096
intro 5097
dne 5098
intro 5099
spec 144 0 794
spec 143 8 5101
mp 5052 5102 794
mp 67 5100 5103
intro 5104
spec 5060 0 794
= 5063 11
imp 5107 53
imp 47 5108
imp 5109 53
spec 161 1 794
spec 47 0 794
mp 47 794 5112
+ 71 1
= 5114 0
= 0 21
refl 11
law 5117
subst 5116 11 20 794 5118
spec 3 20 794
subst 5115 20 11 5119 5120
mp 5107 5113 5121
intro 5122
mp 5110 5111 5123
intro 5124
mp 163 5106 5125
intro 5126
mp 5062 794 5127
mp 53 794 5128
intro 5129
gen 5130
mp 141 794 5131
intro 5132
dne 5133
intro 5134
mp 5052 5105 5135
intro 5136
dne 5137
gen 5138
gen 5139
mp 168 5051 5140
intro 5141
= 417 20
imp 5143 53
all 5144
imp 5145 53
spec 136 0 794
mp 130 5147 794
spec 401 0 794
+ 398 8
= 5150 0
= 0 71
= 0 92
refl 94
law 5154
subst 5153 94 20 794 5155
refl 20
law 5157
subst 5152 20 94 5156 5158
= 5150 87
= 0 20
refl 8
law 5162
subst 5161 8 131 794 5163
+ 200 4690
+ 71 131
+ 86 9
= 0 5167
= 5167 0
+ 200 0
+ 71 5170
+ 200 8
+ 86 5172
= 5173 0
+ 200 72
+ 200 4699
= 5176 5170
+ 0 86
= 87 5178
spec 18 71 794
spec 5179 0 5180
refl 5175
law 5182
subst 5177 72 4690 5181 5183
+ 86 5170
+ 200 87
= 5185 5186
+ 274 11
+ 8 4748
= 5188 5189
all 5190
spec 32 71 794
spec 5191 200 5192
spec 5187 0 5193
subst 5174 5175 5165 5184 5194
= 5167 87
= 9 0
+ 0 200
spec 18 0 794
spec 17 200 5199
+ 8 200
= 0 5201
= 5201 0
s 2
s 5072
= 5205 131
add0 0
law 5207
refl 5204
law 5209
subst 5206 2 0 5208 5210
addS 0 1
law 5212
subst 5203 5204 131 5211 5213
refl 5198
law 5215
subst 5202 5198 131 5214 5216
subst 5197 5198 5170 5200 5217
refl 5166
law 5219
subst 5196 131 5170 5218 5220
subst 5169 5171 5165 5195 5221
subst 5168 5166 5165 5222 5220
+ 241 0
+ 200 86
+ 5225 8
= 5226 0
+ 5225 0
= 5228 5186
+ 5172 0
+ 200 11
= 5230 5231
all 5232
spec 26 200 794
spec 5233 71 5234
spec 5229 0 5235
subst 5227 5175 5165 5184 5236
= 5150 16
= 398 0
+ 71 200
spec 5179 200 5180
+ 86 200
= 0 5242
= 5242 0
s 5114
+ 86 1
s 5246
= 5247 131
add0 71
law 5249
refl 5245
law 5251
subst 5248 5114 71 5250 5252
addS 71 1
law 5254
subst 5244 5245 416 5253 5255
refl 5240
law 5257
subst 5243 5240 416 5256 5258
subst 5239 5240 241 5241 5259
refl 417
law 5261
subst 5238 416 241 5260 5262
subst 5151 5224 5165 5237 5263
subst 5151 5165 5166 5223 5264
subst 5160 131 8 5164 5265
subst 5151 94 20 5159 5266
mp 5143 5149 5267
intro 5268
mp 403 794 5269
intro 5270
gen 5271
mp 134 5148 5272
intro 5273
dne 5274
mp 5146 794 5275
intro 5276
= 71 0
= 71 72
subst 5025 0 1 794 5039
= 0 5114
add0 20
law 5282
refl 5063
law 5284
subst 5281 5063 20 5283 5285
subst 5279 1 0 5280 5286
subst 5278 28 8 794 5287
mp 35 794 5288
intro 5289
dne 5290
mp 5146 794 5291
intro 5292
mp 130 5277 5293
intro 5294
dne 5295
mp 5146 794 5296
intro 5297
gen 5298
mp 66 794 5299
intro 5300
dne 5301
intro 5302
intro 5303
gen 5304
gen 5305
mp 154 5142 5306
intro 5307
imp 150 53
= 11 114
imp 5310 53
all 5311
imp 5312 53
imp 5309 5313
all 5314
imp 144 5315
all 5316
imp 61 53
= 11 1
imp 5319 53
all 5320
imp 5321 53
imp 5318 5322
all 5323
ind 144
spec 61 0 794
mp 61 794 5326
intro 5327
dne 5328
intro 5329
gen 5330
mp 5324 5325 5331
= 28 416
imp 5333 53
all 5334
imp 5335 53
= 11 398
imp 5337 53
all 5338
imp 5339 53
spec 121 0 794
spec 120 20 5341
= 87 8
imp 5343 53
all 5344
imp 5345 53
imp 5346 53
= 11 86
imp 5348 53
all 5349
imp 5350 53
imp 5347 5351
spec 5352 0 794
= 399 8
imp 5354 53
all 5355
imp 5356 53
= 399 9
imp 5358 53
all 5359
imp 5360 53
imp 5346 5361
spec 121 20 794
spec 5362 0 5363
mp 80 5364 794
subst 5357 131 8 5164 5365
mp 5146 794 5366
intro 5367
mp 4812 5353 5368
mp 1300 5342 5369
subst 5340 131 8 5164 5370
mp 5336 794 5371
intro 5372
gen 5373
mp 134 5148 5374
intro 5375
dne 5376
mp 5313 794 5377
intro 5378
= 11 416
imp 5380 53
all 5381
imp 5382 53
spec 61 9 794
subst 5383 1 0 5280 5384
mp 5313 794 5385
intro 5386
mp 130 5379 5387
intro 5388
dne 5389
intro 5390
gen 5391
intro 5392
gen 5393
mp 5317 5332 5394
mp 145 5308 5395
intro 5396
= 131 1
imp 5398 53
= 9 131
imp 5400 53
all 5401
imp 5402 53
imp 5399 5403
imp 136 5404
all 5405
= 1 1
imp 5407 53
= 1 131
imp 5409 53
all 5410
imp 5411 53
imp 5408 5412
ind 136
refl 1
law 5415
mp 5407 794 5416
intro 5417
dne 5418
intro 5419
mp 5413 5414 5420
= 131 131
spec 5401 0 794
refl 131
law 5424
mp 5422 5423 5425
intro 5426
intro 5427
intro 5428
gen 5429
mp 5406 5421 5430
mp 137 5397 5431
intro 5432
nz 0
law 5434
+ 8 131
= 5436 5072
+ 0 9
= 5438 2
= 9 1
imp 5439 5440
+ 0 114
= 5442 16
= 114 8
imp 5443 5444
all 5445
spec 44 131 794
spec 5446 1 5447
spec 5441 8 5448
+ 20 9
= 5450 0
+ 114 8
= 5452 0
add0 8
law 5454
subst 5081 5072 8 5455 5084
subst 5453 8 5072 5456 794
+ 200 16
= 0 5452
+ 200 20
+ 5460 8
= 5461 0
+ 200 21
= 5463 5170
= 28 40
spec 18 8 794
spec 5465 0 5466
refl 5231
law 5468
subst 5464 11 16 5467 5469
+ 5460 0
+ 200 28
= 5471 5472
spec 5233 8 5234
spec 5473 0 5474
subst 5462 5231 5458 5470 5475
= 5452 16
= 114 0
spec 5465 200 5466
+ 20 200
= 0 5480
= 5480 0
s 5063
= 5483 131
refl 5205
law 5485
subst 5484 5072 8 5455 5486
addS 8 1
law 5488
subst 5482 5205 9 5487 5489
refl 5201
law 5491
subst 5481 5201 9 5490 5492
subst 5478 5201 5172 5479 5493
refl 10
law 5495
subst 5477 9 5172 5494 5496
subst 5453 5230 5458 5476 5497
subst 5459 10 5458 5498 5496
+ 8 5170
+ 20 5172
= 5501 0
+ 20 5170
= 5503 5472
+ 71 11
+ 8 72
= 5505 5506
all 5507
spec 32 8 794
spec 5508 200 5509
spec 5504 0 5510
subst 5502 5231 5458 5470 5511
= 5450 28
refl 5436
law 5514
subst 5513 131 5170 5218 5515
subst 5451 5500 5458 5512 5516
subst 5451 5458 10 5499 5517
subst 5451 10 5072 5457 5518
mp 5437 5449 5519
mp 5398 5435 5520
mp 53 794 5521
intro 5522
gen 5523
mp 125 794 5524
intro 5525
dne 5526
intro 5527
gen 5528
mp 128 5433 5529
intro 5530
= 417 114
imp 5532 53
all 5533
imp 5534 53
spec 5533 0 794
= 4953 131
subst 4689 28 8 794 4695
subst 5161 8 28 5538 5163
= 4953 0
+ 200 40
s 28
= 0 4954
= 4954 0
+ 40 200
+ 4624 200
= 5546 0
+ 0 5460
= 5500 5231
spec 32 0 794
spec 31 200 5550
spec 5549 20 5551
+ 0 5480
+ 8 5240
= 5554 11
spec 4691 200 4692
refl 5553
law 5557
subst 5555 5480 5460 5556 5558
= 4625 5506
spec 26 0 794
spec 25 20 5561
spec 5560 200 5562
subst 5547 5553 5548 5559 5563
subst 5547 5548 5541 5552 5564
s 40
= 0 5546
+ 40 1
s 5568
+ 4624 1
s 5570
= 5571 131
add0 40
law 5573
refl 5569
law 5575
subst 5572 5568 40 5574 5576
addS 40 1
law 5578
subst 5547 5569 5566 5577 5579
refl 5545
law 5581
subst 5567 5545 5566 5580 5582
= 4954 131
refl 5542
law 5585
subst 5584 28 40 4693 5586
subst 5544 5566 5545 5583 5587
subst 5544 5545 5541 5565 5588
subst 5543 5542 5541 5589 5586
+ 241 8
= 5591 0
+ 200 94
= 5593 5170
refl 5472
law 5595
subst 5594 28 40 4693 5596
= 5224 5175
spec 5233 20 5234
spec 5598 0 5599
subst 5592 5472 5541 5597 5600
= 4953 16
= 416 0
= 0 5240
= 5240 0
= 5245 131
refl 5483
law 5607
subst 5606 5063 20 5283 5608
addS 20 1
law 5610
subst 5605 5483 114 5609 5611
refl 5480
law 5613
subst 5604 5480 114 5612 5614
subst 5603 5480 5460 5556 5615
refl 115
law 5617
subst 5602 114 5460 5616 5618
subst 5540 5471 5541 5601 5619
subst 5540 5541 5542 5590 5620
subst 5537 28 8 5539 5621
mp 116 5536 5622
intro 5623
mp 5535 794 5624
intro 5625
gen 5626
mp 66 794 5627
intro 5628
dne 5629
intro 5630
gen 5631
gen 5632
mp 122 5531 5633
intro 5634
spec 89 0 794
+ 72 8
= 5637 21
= 4700 72
= 4699 71
imp 5639 5640
= 4714 11
= 4709 8
imp 5642 5643
all 5644
spec 38 72 794
spec 5645 20 5646
spec 5641 8 5647
+ 4699 20
= 5649 0
+ 0 4624
+ 92 8
= 0 5652
= 5652 0
+ 4651 8
= 5655 0
+ 8 4690
spec 5508 0 5509
spec 30 71 5658
+ 20 4699
= 5660 28
refl 5506
law 5662
subst 5661 72 4690 5181 5663
+ 20 87
= 4652 5665
= 105 5505
all 5667
spec 26 8 794
spec 5668 71 5669
spec 5666 0 5670
subst 5656 5506 5657 5664 5671
subst 5656 5657 5651 5659 5672
= 5652 16
spec 5179 8 5180
refl 105
law 5676
subst 5674 94 4624 5675 5677
subst 5654 4625 5651 5673 5678
subst 5653 105 5651 5679 5677
+ 4690 8
+ 8 86
+ 5682 20
= 5683 0
+ 0 94
+ 8 92
= 5686 11
refl 5685
law 5688
subst 5687 94 4624 5675 5689
+ 5682 0
+ 8 87
= 5691 5692
spec 25 71 5561
spec 5693 8 5694
subst 5684 5685 5651 5690 5695
= 5649 40
refl 5637
law 5698
subst 5697 72 4690 5181 5699
subst 5650 5681 5651 5696 5700
subst 5650 5651 105 5680 5701
subst 5650 105 21 794 5702
mp 5638 5648 5703
mp 73 5636 5704
intro 5705
mp 91 794 5706
intro 5707
gen 5708
mp 108 794 5709
intro 5710
dne 5711
intro 5712
gen 5713
gen 5714
gen 5715
mp 113 5635 5716
intro 5717
= 4722 92
imp 5719 53
all 5720
imp 5721 53
+ 4939 0
= 5723 4721
imp 5724 53
all 5725
imp 5726 53
+ 4721 11
= 5728 92
spec 5725 11 794
+ 4939 21
= 5731 4690
= 0 274
= 0 4766
refl 4741
law 5735
subst 5734 4741 86 794 5736
refl 86
law 5738
subst 5733 86 4741 5737 5739
= 5731 4767
= 0 4699
refl 72
law 5743
subst 5742 72 20 794 5744
subst 5152 20 72 5745 5158
= 5731 0
+ 8 4668
+ 0 5748
+ 4741 72
+ 4766 4699
= 0 5751
= 5751 0
+ 8 274
+ 5754 4690
+ 20 271
+ 5756 5682
= 5757 0
+ 0 4668
+ 8 5759
spec 30 4668 5658
+ 274 4690
+ 8 5762
+ 271 5682
+ 20 5764
= 5765 28
= 5764 0
+ 0 4721
+ 8 4939
= 5769 11
+ 0 271
= 4761 5771
spec 18 274 794
spec 5772 71 5773
refl 5768
law 5775
subst 5770 4721 4668 5774 5776
+ 271 11
+ 8 4761
= 5778 5779
+ 270 11
+ 270 0
+ 8 5782
= 5781 5783
all 5784
spec 32 274 794
spec 5785 0 5786
spec 5780 71 5787
subst 5767 5768 5759 5777 5788
refl 5763
law 5790
subst 5766 5762 5759 5789 5791
+ 5756 0
+ 20 4761
= 5793 5794
spec 5668 274 5669
spec 5795 4690 5796
subst 5758 5763 5760 5792 5797
subst 5758 5760 5749 5761 5798
+ 5754 72
+ 5756 4699
= 5801 5793
refl 5800
law 5803
subst 5802 72 4690 5181 5804
+ 0 4699
= 5751 5806
spec 5772 8 5773
refl 5750
law 5809
subst 5807 4741 5754 5808 5810
subst 5753 5800 5755 5805 5811
subst 5753 5755 5749 5799 5812
subst 5752 5750 5749 5813 5810
+ 4668 16
+ 86 271
+ 5816 4667
= 5817 0
+ 0 5754
+ 71 5819
+ 8 5756
+ 86 5821
= 5822 0
+ 71 5754
+ 0 5824
+ 86 5756
+ 8 5826
= 5827 11
+ 86 28
= 5829 5665
spec 5191 8 5192
spec 5830 274 5831
refl 5825
law 5833
subst 5828 5824 5748 5832 5834
+ 86 11
= 5836 5692
spec 5191 0 5192
spec 5837 5754 5838
subst 5823 5825 5749 5835 5839
+ 274 16
+ 71 5841
+ 271 4667
+ 86 5843
= 5844 87
= 5843 0
+ 0 4741
+ 8 4766
= 5848 11
refl 5847
law 5850
subst 5849 4741 5754 5808 5851
spec 5780 8 5787
subst 5846 5847 5819 5852 5853
refl 5842
law 5855
subst 5845 5841 5819 5854 5856
+ 5816 0
+ 86 4761
= 5858 5859
+ 4741 0
= 5861 5188
all 5862
spec 26 71 794
spec 5863 274 5864
spec 5860 16 5865
subst 5818 5842 5820 5857 5866
subst 5818 5820 5749 5840 5867
+ 4668 11
+ 5816 21
= 5870 5858
refl 5869
law 5872
subst 5871 11 16 5467 5873
+ 0 21
= 5731 5875
refl 5728
law 5877
subst 5876 4721 4668 5774 5878
subst 5747 5869 5815 5874 5879
subst 5747 5815 5749 5868 5880
subst 5747 5749 5750 5814 5881
subst 5741 72 20 5746 5882
subst 5732 4741 86 5740 5883
mp 5729 5730 5884
intro 5885
mp 5727 794 5886
intro 5887
gen 5888
mp 75 794 5889
intro 5890
dne 5891
mp 5722 794 5892
intro 5893
gen 5894
mp 90 794 5895
intro 5896
dne 5897
intro 5898
intro 5899
gen 5900
gen 5901
gen 5902
gen 5903
mp 104 5718 5904
intro 5905
= 87 20
imp 5907 53
all 5908
imp 5909 53
= 4748 71
imp 5911 53
all 5912
imp 5913 53
= 5836 20
spec 5912 11 794
+ 274 21
= 5917 0
= 5917 16
= 0 86
= 0 4709
refl 4699
law 5922
subst 5921 4699 71 794 5923
refl 71
law 5925
subst 5920 71 4699 5924 5926
+ 0 5682
+ 4709 8
= 0 5929
= 5929 0
+ 20 274
+ 5932 8
= 5933 0
+ 8 5178
spec 30 86 5658
+ 20 4741
= 5937 28
+ 0 274
= 4748 5939
spec 18 86 794
spec 5940 0 5941
refl 5692
law 5943
subst 5938 87 5178 5942 5944
+ 5932 0
+ 20 4748
= 5946 5947
spec 5668 86 5669
spec 5948 0 5949
subst 5934 5692 5935 5945 5950
subst 5934 5935 5928 5936 5951
= 5929 16
spec 5940 8 5941
refl 4700
law 5955
subst 5953 4699 5682 5954 5956
subst 5931 5691 5928 5952 5957
subst 5930 4700 5928 5958 5956
+ 86 16
+ 274 4667
= 5961 0
+ 8 4709
= 5963 11
refl 5806
law 5965
subst 5964 4699 5682 5954 5966
all 5780
spec 32 86 794
spec 5968 0 5969
spec 5190 8 5970
subst 5962 5806 5928 5967 5971
= 5917 4748
refl 5836
law 5974
subst 5973 11 16 5467 5975
subst 5918 5960 5928 5972 5976
subst 5918 5928 4700 5959 5977
subst 5919 4699 71 5927 5978
subst 5918 72 20 5746 5979
mp 5915 5916 5980
intro 5981
mp 5914 794 5982
intro 5983
gen 5984
mp 75 794 5985
intro 5986
dne 5987
mp 5910 794 5988
intro 5989
gen 5990
mp 75 794 5991
intro 5992
dne 5993
intro 5994
intro 5995
gen 5996
gen 5997
gen 5998
mp 85 5906 5999
intro 6000
= 5072 0
spec 65 1 794
= 5063 0
subst 6004 8 0 794 5455
mp 6002 6003 6005
intro 6006
intro 6007
gen 6008
gen 6009
mp 70 6001 6010
intro 6011
spec 59 0 794
spec 6 0 794
mp 6 6013 6014
intro 6015
gen 6016
mp 62 6012 6017
intro 6018
spec 54 1 794
mp 3 6020 5208
intro 6021
gen 6022
mp 57 6019 6023
intro 6024
* 1 131
= 6026 1
imp 50 6027
all 6028
* 1 1
= 6030 1
ind 50
mul0 1
law 6033
mp 6031 6032 6034
* 1 9
= 6036 0
+ 49 1
* 1 8
+ 6039 1
= 6040 0
add0 49
law 6042
subst 6041 49 1 794 6043
mulS 1 0
law 6045
subst 6037 6038 1 6044 6046
intro 6047
gen 6048
mp 6029 6035 6049
mp 51 6025 6050
intro 6051
mul0 0
law 6053
gen 6054
mp 48 6052 6055
intro 6056
= 72 28
= 71 20
imp 6058 6059
= 87 11
= 86 8
imp 6061 6062
all 6063
spec 38 20 794
spec 6064 8 6065
spec 6060 0 6066
spec 17 8 5199
subst 4685 16 11 6068 794
subst 5080 40 11 6069 4693
mp 34 6067 6070
intro 6071
gen 6072
gen 6073
gen 6074
mp 45 6057 6075
intro 6076
+ 20 131
= 6078 5436
imp 6079 35
imp 36 6080
all 6081
= 5072 2
imp 6083 63
ind 36
subst 6004 2 0 5208 794
subst 5034 5072 0 6086 5456
intro 6087
mp 6084 6085 6088
= 5542 12
inj 28 11
law 6091
+ 71 9
= 6093 0
addS 8 0
law 6095
subst 6094 5436 12 6096 794
= 0 6093
addS 20 0
law 6099
refl 6078
law 6101
subst 6098 6078 5542 6100 6102
subst 5544 6078 12 6097 6103
mp 6090 6092 6104
mp 34 794 6105
intro 6106
intro 6107
gen 6108
mp 6082 6089 6109
gen 6110
gen 6111
mp 39 6077 6112
intro 6113
+ 71 21
= 6115 0
+ 4820 8
= 6117 0
+ 4667 0
+ 4626 0
+ 20 72
= 6120 6121
spec 5668 20 5669
spec 6122 0 6123
= 6117 16
refl 22
law 6126
subst 6125 21 4667 4789 6127
subst 6118 6119 29 6124 6128
= 0 6117
+ 4820 0
+ 71 28
= 6131 6132
= 4700 5836
all 6134
spec 26 20 794
spec 6135 8 6136
spec 6133 0 6137
subst 6130 22 23 6138 6127
subst 6116 22 29 6129 6139
gen 6140
gen 6141
gen 6142
mp 33 6114 6143
intro 6144
+ 21 131
+ 20 5436
= 6146 6147
imp 24 6148
all 6149
+ 11 1
+ 8 2
= 6151 6152
ind 24
+ 21 1
= 6155 0
= 21 28
= 0 5072
refl 2
law 6159
subst 6158 2 0 5208 6160
subst 6157 0 2 6161 5118
add0 11
law 6163
subst 6156 11 6152 6162 6164
mp 6153 6154 6165
+ 4820 9
= 6167 0
s 22
s 6117
= 6170 0
s 23
s 6115
= 6173 0
+ 20 12
+ 71 4857
= 6176 72
= 0 5450
subst 6178 5436 12 6096 5515
refl 6175
law 6180
subst 6177 12 5436 6179 6181
= 0 6176
addS 20 11
law 6184
subst 6183 6175 6172 6185 6181
subst 6174 6175 6147 6182 6186
= 6170 131
refl 6169
law 6189
subst 6188 22 23 794 6190
subst 6171 6172 6147 6187 6191
addS 21 0
law 6193
subst 6168 6169 6147 6192 6194
intro 6195
gen 6196
mp 6150 6166 6197
gen 6198
gen 6199
mp 27 6145 6200
intro 6201
+ 131 8
= 5436 6203
imp 17 6204
all 6205
= 2 5
ind 17
+ 1 8
= 0 6209
refl 5
law 6211
subst 6210 5 0 6014 6212
subst 6002 0 5 6213 5208
mp 6207 6208 6214
= 4857 0
s 16
+ 9 20
= 0 6218
spec 14 0 794
spec 13 8 6220
refl 6203
law 6222
subst 6219 6203 6217 6221 6223
= 4857 131
refl 12
law 6226
subst 6225 11 16 794 6227
subst 6216 6217 6203 6224 6228
subst 5451 12 6203 6229 6096
intro 6230
gen 6231
mp 6206 6215 6232
gen 6233
mp 19 6202 6234
intro 6235
+ 9 131
s 5436
= 6237 6238
imp 13 6239
all 6240
+ 131 1
= 6242 5204
ind 13
+ 9 1
= 6245 0
subst 5400 0 2 6161 5425
add0 131
law 6248
subst 6246 131 5204 6247 6249
mp 6243 6244 6250
+ 114 9
= 6252 0
s 10
s 5452
= 6255 0
s 12
s 4857
= 6258 131
refl 6257
law 6260
subst 6259 12 5436 6179 6261
= 6255 131
refl 6254
law 6264
subst 6263 10 12 794 6265
subst 6256 6257 6238 6262 6266
addS 9 0
law 6268
subst 6253 6254 6238 6267 6269
intro 6270
gen 6271
mp 6241 6251 6272
gen 6273
mp 15 6236 6274
intro 6275
+ 1 131
= 6277 131
imp 6 6278
all 6279
+ 1 1
= 6281 1
ind 6
add0 1
law 6284
mp 6282 6283 6285
+ 1 9
= 6287 0
s 5
s 6209
= 6290 131
refl 6289
law 6292
subst 6291 5 0 794 6293
addS 1 0
law 6295
subst 6288 6289 131 6294 6296
intro 6297
gen 6298
mp 6280 6286 6299
mp 7 6276 6300
intro 6301
gen 5208
mp 4 6302 6303"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → (((∀ n14 : Nat, ((((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10) → False)) → False) → ((∀ n14 : Nat, ((((n2 + n3) + n14) = (n10 + n11)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n8) → False)) → False) → ((∀ n10 : Nat, (((((n6 + n7) * (n4 + n5)) + n10) = ((n8 + n9) * (n2 + n3))) → False)) → False))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → (((∀ n14 : Nat, ((((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10) → False)) → False) → ((∀ n14 : Nat, ((((n2 + n3) + n14) = (n10 + n11)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n8) → False)) → False) → ((∀ n10 : Nat, ((((((n7 * n5) + (n6 * n4)) + ((n9 * n2) + (n8 * n3))) + n10) = (((n6 * n5) + (n7 * n4)) + ((n8 * n2) + (n9 * n3)))) → False)) → False))))))))))))))))))))) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → (((∀ n14 : Nat, ((((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10) → False)) → False) → ((∀ n14 : Nat, ((((n2 + n3) + n14) = (n10 + n11)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n8) → False)) → False) → ((∀ n10 : Nat, ((((Nat.succ (((n7 * n2) + (n6 * n3)) + ((n1 * ((n8 * n5) + (n9 * n4))) + (n0 * ((n9 * n5) + (n8 * n4)))))) + n10) = (((n6 * n2) + (n7 * n3)) + ((n0 * ((n8 * n5) + (n9 * n4))) + (n1 * ((n9 * n5) + (n8 * n4)))))) → False)) → False))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → (((∀ n14 : Nat, ((((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10) → False)) → False) → ((∀ n14 : Nat, ((((n2 + n3) + n14) = (n10 + n11)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n8) → False)) → False) → ((∀ n10 : Nat, ((((Nat.succ ((((n6 * n2) + (n7 * n3)) + ((n0 * ((n8 * n5) + (n9 * n4))) + (n1 * ((n9 * n5) + (n8 * n4))))) + n7)) + n10) = ((((n7 * n2) + (n6 * n3)) + ((n1 * ((n8 * n5) + (n9 * n4))) + (n0 * ((n9 * n5) + (n8 * n4))))) + n6)) → False)) → False))))))))))))))))))))) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n14) = n2) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n5) + n14) = n4) → False)) → False) → ((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((n14 * n15) = 0) → (((n16 * n17) = 0) → ((((((n14 * n14) + (n15 * n15)) + ((n1 * ((n16 * n16) + (n17 * n17))) + (n0 * ((n17 * n16) + (n16 * n17))))) + 0) = ((((n15 * n14) + (n14 * n15)) + ((n0 * ((n16 * n16) + (n17 * n17))) + (n1 * ((n17 * n16) + (n16 * n17))))) + (Nat.succ 0))) → (((∀ n18 : Nat, ((((Nat.succ ((Nat.succ 0) + n15)) + n18) = n14) → False)) → False) → ((∀ n18 : Nat, ((((n2 + n3) + n18) = (n14 + n15)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (((∀ n14 : Nat, ((((Nat.succ ((Nat.succ 0) + n7)) + n14) = n6) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n9) + n14) = n8) → False)) → False) → (((n10 * n11) = 0) → ((((((n6 * n2) + (n7 * n3)) + ((n0 * ((n8 * n5) + (n9 * n4))) + (n1 * ((n9 * n5) + (n8 * n4))))) + n11) = ((((n7 * n2) + (n6 * n3)) + ((n1 * ((n8 * n5) + (n9 * n4))) + (n0 * ((n9 * n5) + (n8 * n4))))) + n10)) → (((n12 * n13) = 0) → ((((((n6 * n5) + (n7 * n4)) + ((n8 * n2) + (n9 * n3))) + n13) = ((((n7 * n5) + (n6 * n4)) + ((n9 * n2) + (n8 * n3))) + n12)) → (((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))))))))))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n14) = n2) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n5) + n14) = n4) → False)) → False) → ((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((n14 * n15) = 0) → (((n16 * n17) = 0) → ((((((n14 * n14) + (n15 * n15)) + ((n1 * ((n16 * n16) + (n17 * n17))) + (n0 * ((n17 * n16) + (n16 * n17))))) + 0) = ((((n15 * n14) + (n14 * n15)) + ((n0 * ((n16 * n16) + (n17 * n17))) + (n1 * ((n17 * n16) + (n16 * n17))))) + (Nat.succ 0))) → (((∀ n18 : Nat, ((((Nat.succ ((Nat.succ 0) + n15)) + n18) = n14) → False)) → False) → ((∀ n18 : Nat, ((((n2 + n3) + n18) = (n14 + n15)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (((∀ n14 : Nat, ((((Nat.succ ((Nat.succ 0) + n7)) + n14) = n6) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n9) + n14) = n8) → False)) → False) → (((n10 * n11) = 0) → ((((((n6 * n2) + (n7 * n3)) + ((n0 * ((n8 * n5) + (n9 * n4))) + (n1 * ((n9 * n5) + (n8 * n4))))) + n11) = ((((n7 * n2) + (n6 * n3)) + ((n1 * ((n8 * n5) + (n9 * n4))) + (n0 * ((n9 * n5) + (n8 * n4))))) + n10)) → (((n12 * n13) = 0) → ((((((n6 * n5) + (n7 * n4)) + ((n8 * n2) + (n9 * n3))) + n13) = ((((n7 * n5) + (n6 * n4)) + ((n9 * n2) + (n8 * n3))) + n12)) → ((∀ n14 : Nat, ((((Nat.succ (n10 + n11)) + n14) = (n6 + n7)) → False)) → False))))))))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n14) = n2) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n5) + n14) = n4) → False)) → False) → ((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((n14 * n15) = 0) → (((n16 * n17) = 0) → ((((((n14 * n14) + (n15 * n15)) + ((n1 * ((n16 * n16) + (n17 * n17))) + (n0 * ((n17 * n16) + (n16 * n17))))) + 0) = ((((n15 * n14) + (n14 * n15)) + ((n0 * ((n16 * n16) + (n17 * n17))) + (n1 * ((n17 * n16) + (n16 * n17))))) + (Nat.succ 0))) → (((∀ n18 : Nat, ((((Nat.succ ((Nat.succ 0) + n15)) + n18) = n14) → False)) → False) → ((∀ n18 : Nat, ((((n2 + n3) + n18) = (n14 + n15)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (((∀ n14 : Nat, ((((Nat.succ ((Nat.succ 0) + n7)) + n14) = n6) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n9) + n14) = n8) → False)) → False) → (((n10 * n11) = 0) → ((((((n6 * n2) + (n7 * n3)) + ((n0 * ((n8 * n5) + (n9 * n4))) + (n1 * ((n9 * n5) + (n8 * n4))))) + n11) = ((((n7 * n2) + (n6 * n3)) + ((n1 * ((n8 * n5) + (n9 * n4))) + (n0 * ((n9 * n5) + (n8 * n4))))) + n10)) → (((n12 * n13) = 0) → ((((((n6 * n5) + (n7 * n4)) + ((n8 * n2) + (n9 * n3))) + n13) = ((((n7 * n5) + (n6 * n4)) + ((n9 * n2) + (n8 * n3))) + n12)) → ((((n6 * n7) = 0) → ((((((((n10 * n2) + (n11 * n3)) + ((n0 * ((n12 * n4) + (n13 * n5))) + (n1 * ((n13 * n4) + (n12 * n5))))) + n7) = ((((n11 * n2) + (n10 * n3)) + ((n1 * ((n12 * n4) + (n13 * n5))) + (n0 * ((n13 * n4) + (n12 * n5))))) + n6)) → (((((n8 * n9) = 0) → ((((((n10 * n4) + (n11 * n5)) + ((n12 * n2) + (n13 * n3))) + n9) = ((((n11 * n4) + (n10 * n5)) + ((n13 * n2) + (n12 * n3))) + n8)) → False)) → False) → False)) → False) → False)) → False))))))))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → (((∀ n14 : Nat, ((((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10) → False)) → False) → ((∀ n14 : Nat, ((((n2 + n3) + n14) = (n10 + n11)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n8) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((n10 * n11) = 0) → (((((n12 * n13) = 0) → ((((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = n10) → False)) → False) → (((((∀ n14 : Nat, (((n13 + n14) = n12) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ (n10 + n11)) + n14) = (n6 + n7)) → False)) → False) → (((((n6 * n7) = 0) → ((((((((n10 * n2) + (n11 * n3)) + ((n0 * ((n12 * n4) + (n13 * n5))) + (n1 * ((n13 * n4) + (n12 * n5))))) + n7) = ((((n11 * n2) + (n10 * n3)) + ((n1 * ((n12 * n4) + (n13 * n5))) + (n0 * ((n13 * n4) + (n12 * n5))))) + n6)) → (((((n8 * n9) = 0) → ((((((n10 * n4) + (n11 * n5)) + ((n12 * n2) + (n13 * n3))) + n9) = ((((n11 * n4) + (n10 * n5)) + ((n13 * n2) + (n12 * n3))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2)) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = n4)) ∧ (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10)) → (∃ n14 : Nat, (((n2 + n3) + n14) = (n10 + n11))))))))))))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6)) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n8)) → (∃ n10 : Nat, ((((n6 + n7) * (n4 + n5)) + n10) = ((n8 + n9) * (n2 + n3)))))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2)) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = n4)) ∧ (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10)) → (∃ n14 : Nat, (((n2 + n3) + n14) = (n10 + n11))))))))))))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6)) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n8)) → (∃ n10 : Nat, (((((n7 * n5) + (n6 * n4)) + ((n9 * n2) + (n8 * n3))) + n10) = (((n6 * n5) + (n7 * n4)) + ((n8 * n2) + (n9 * n3)))))))))))))))))))))))))) → (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2)) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = n4)) ∧ (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10)) → (∃ n14 : Nat, (((n2 + n3) + n14) = (n10 + n11))))))))))))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6)) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n8)) → (∃ n10 : Nat, (((Nat.succ (((n7 * n2) + (n6 * n3)) + ((n1 * ((n8 * n5) + (n9 * n4))) + (n0 * ((n9 * n5) + (n8 * n4)))))) + n10) = (((n6 * n2) + (n7 * n3)) + ((n0 * ((n8 * n5) + (n9 * n4))) + (n1 * ((n9 * n5) + (n8 * n4))))))))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2)) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = n4)) ∧ (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10)) → (∃ n14 : Nat, (((n2 + n3) + n14) = (n10 + n11))))))))))))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6)) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n8)) → (∃ n10 : Nat, (((Nat.succ ((((n6 * n2) + (n7 * n3)) + ((n0 * ((n8 * n5) + (n9 * n4))) + (n1 * ((n9 * n5) + (n8 * n4))))) + n7)) + n10) = ((((n7 * n2) + (n6 * n3)) + ((n1 * ((n8 * n5) + (n9 * n4))) + (n0 * ((n9 * n5) + (n8 * n4))))) + n6)))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n14 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n14) = n2)) ∧ ((∃ n14 : Nat, (((Nat.succ n5) + n14) = n4)) ∧ (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((n14 * n15) = 0) → (((n16 * n17) = 0) → ((((((n14 * n14) + (n15 * n15)) + ((n1 * ((n16 * n16) + (n17 * n17))) + (n0 * ((n17 * n16) + (n16 * n17))))) + 0) = ((((n15 * n14) + (n14 * n15)) + ((n0 * ((n16 * n16) + (n17 * n17))) + (n1 * ((n17 * n16) + (n16 * n17))))) + (Nat.succ 0))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ 0) + n15)) + n18) = n14)) → (∃ n18 : Nat, (((n2 + n3) + n18) = (n14 + n15))))))))))))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ 0) + n7)) + n14) = n6)) → ((∃ n14 : Nat, (((Nat.succ n9) + n14) = n8)) → (((n10 * n11) = 0) → ((((((n6 * n2) + (n7 * n3)) + ((n0 * ((n8 * n5) + (n9 * n4))) + (n1 * ((n9 * n5) + (n8 * n4))))) + n11) = ((((n7 * n2) + (n6 * n3)) + ((n1 * ((n8 * n5) + (n9 * n4))) + (n0 * ((n9 * n5) + (n8 * n4))))) + n10)) → (((n12 * n13) = 0) → ((((((n6 * n5) + (n7 * n4)) + ((n8 * n2) + (n9 * n3))) + n13) = ((((n7 * n5) + (n6 * n4)) + ((n9 * n2) + (n8 * n3))) + n12)) → (((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))))))))))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n14 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n14) = n2)) ∧ ((∃ n14 : Nat, (((Nat.succ n5) + n14) = n4)) ∧ (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((n14 * n15) = 0) → (((n16 * n17) = 0) → ((((((n14 * n14) + (n15 * n15)) + ((n1 * ((n16 * n16) + (n17 * n17))) + (n0 * ((n17 * n16) + (n16 * n17))))) + 0) = ((((n15 * n14) + (n14 * n15)) + ((n0 * ((n16 * n16) + (n17 * n17))) + (n1 * ((n17 * n16) + (n16 * n17))))) + (Nat.succ 0))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ 0) + n15)) + n18) = n14)) → (∃ n18 : Nat, (((n2 + n3) + n18) = (n14 + n15))))))))))))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ 0) + n7)) + n14) = n6)) → ((∃ n14 : Nat, (((Nat.succ n9) + n14) = n8)) → (((n10 * n11) = 0) → ((((((n6 * n2) + (n7 * n3)) + ((n0 * ((n8 * n5) + (n9 * n4))) + (n1 * ((n9 * n5) + (n8 * n4))))) + n11) = ((((n7 * n2) + (n6 * n3)) + ((n1 * ((n8 * n5) + (n9 * n4))) + (n0 * ((n9 * n5) + (n8 * n4))))) + n10)) → (((n12 * n13) = 0) → ((((((n6 * n5) + (n7 * n4)) + ((n8 * n2) + (n9 * n3))) + n13) = ((((n7 * n5) + (n6 * n4)) + ((n9 * n2) + (n8 * n3))) + n12)) → (∃ n14 : Nat, (((Nat.succ (n10 + n11)) + n14) = (n6 + n7))))))))))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n14 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n14) = n2)) ∧ ((∃ n14 : Nat, (((Nat.succ n5) + n14) = n4)) ∧ (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((n14 * n15) = 0) → (((n16 * n17) = 0) → ((((((n14 * n14) + (n15 * n15)) + ((n1 * ((n16 * n16) + (n17 * n17))) + (n0 * ((n17 * n16) + (n16 * n17))))) + 0) = ((((n15 * n14) + (n14 * n15)) + ((n0 * ((n16 * n16) + (n17 * n17))) + (n1 * ((n17 * n16) + (n16 * n17))))) + (Nat.succ 0))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ 0) + n15)) + n18) = n14)) → (∃ n18 : Nat, (((n2 + n3) + n18) = (n14 + n15))))))))))))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ 0) + n7)) + n14) = n6)) → ((∃ n14 : Nat, (((Nat.succ n9) + n14) = n8)) → (((n10 * n11) = 0) → ((((((n6 * n2) + (n7 * n3)) + ((n0 * ((n8 * n5) + (n9 * n4))) + (n1 * ((n9 * n5) + (n8 * n4))))) + n11) = ((((n7 * n2) + (n6 * n3)) + ((n1 * ((n8 * n5) + (n9 * n4))) + (n0 * ((n9 * n5) + (n8 * n4))))) + n10)) → (((n12 * n13) = 0) → ((((((n6 * n5) + (n7 * n4)) + ((n8 * n2) + (n9 * n3))) + n13) = ((((n7 * n5) + (n6 * n4)) + ((n9 * n2) + (n8 * n3))) + n12)) → (((n6 * n7) = 0) ∧ ((((((n10 * n2) + (n11 * n3)) + ((n0 * ((n12 * n4) + (n13 * n5))) + (n1 * ((n13 * n4) + (n12 * n5))))) + n7) = ((((n11 * n2) + (n10 * n3)) + ((n1 * ((n12 * n4) + (n13 * n5))) + (n0 * ((n13 * n4) + (n12 * n5))))) + n6)) ∧ (((n8 * n9) = 0) ∧ (((((n10 * n4) + (n11 * n5)) + ((n12 * n2) + (n13 * n3))) + n9) = ((((n11 * n4) + (n10 * n5)) + ((n13 * n2) + (n12 * n3))) + n8))))))))))))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2)) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = n4)) ∧ (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10)) → (∃ n14 : Nat, (((n2 + n3) + n14) = (n10 + n11))))))))))))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6)) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n8)) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n10 * n11) = 0) ∧ (((n12 * n13) = 0) ∧ ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = n10)) ∧ ((∃ n14 : Nat, ((n13 + n14) = n12)) ∧ ((∃ n14 : Nat, (((Nat.succ (n10 + n11)) + n14) = (n6 + n7))) ∧ (((n6 * n7) = 0) ∧ ((((((n10 * n2) + (n11 * n3)) + ((n0 * ((n12 * n4) + (n13 * n5))) + (n1 * ((n13 * n4) + (n12 * n5))))) + n7) = ((((n11 * n2) + (n10 * n3)) + ((n1 * ((n12 * n4) + (n13 * n5))) + (n0 * ((n13 * n4) + (n12 * n5))))) + n6)) ∧ (((n8 * n9) = 0) ∧ (((((n10 * n4) + (n11 * n5)) + ((n12 * n2) + (n13 * n3))) + n9) = ((((n11 * n4) + (n10 * n5)) + ((n13 * n2) + (n12 * n3))) + n8)))))))))))))))))))))))))))))))))))))))) :=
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
