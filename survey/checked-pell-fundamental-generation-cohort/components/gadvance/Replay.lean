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
s 50
+ 126 37
= 127 10
imp 128 40
all 129
imp 130 40
+ 54 37
= 132 51
imp 133 40
all 134
imp 135 40
s 90
+ 137 37
+ 1 5
= 138 139
imp 140 40
all 141
imp 142 40
* 50 87
v n10
* 51 145
+ 144 146
* 54 0
* 37 1
+ 148 149
* 65 150
* 37 0
* 54 1
+ 152 153
* 60 154
+ 151 155
+ 147 156
+ 157 6
* 51 87
* 50 145
+ 159 160
* 60 150
* 65 154
+ 162 163
+ 161 164
+ 165 5
= 158 166
* 50 0
* 51 1
+ 168 169
* 54 87
* 37 145
+ 171 172
+ 170 173
+ 174 10
* 51 0
* 50 1
+ 176 177
* 37 87
* 54 145
+ 179 180
+ 178 181
+ 182 9
= 175 183
imp 184 40
imp 12 185
imp 186 40
imp 187 40
imp 167 188
imp 189 40
imp 190 40
imp 8 191
imp 192 40
imp 193 40
imp 143 194
imp 195 40
imp 196 40
imp 136 197
imp 198 40
imp 199 40
imp 131 200
imp 201 40
imp 202 40
imp 79 203
imp 204 40
imp 205 40
imp 56 206
imp 207 40
imp 208 40
imp 53 209
imp 210 40
imp 211 40
all 212
imp 213 40
imp 214 40
all 215
imp 216 40
imp 217 40
all 218
imp 219 40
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
+ 32 3
* 244 244
+ 245 32
+ 3 3
* 247 247
+ 248 3
+ 246 249
* 250 250
+ 251 246
s 252
+ 253 37
* 32 54
s 255
= 254 256
imp 257 40
all 258
imp 259 40
* 37 256
+ 261 252
= 51 262
imp 263 40
all 264
imp 265 40
imp 266 40
imp 260 267
imp 268 40
+ 6 9
* 270 270
+ 271 6
* 90 90
+ 273 10
+ 272 274
* 275 275
+ 276 272
s 277
+ 278 37
= 279 256
imp 280 40
all 281
imp 282 40
+ 261 277
= 51 284
imp 285 40
all 286
imp 287 40
imp 288 40
imp 283 289
imp 290 40
= 127 3
imp 292 40
all 293
imp 294 40
s 51
+ 296 37
* 126 10
s 298
= 297 299
imp 300 40
all 301
imp 302 40
* 37 299
+ 304 51
= 9 305
imp 306 40
all 307
imp 308 40
imp 309 40
imp 303 310
imp 311 40
s 126
* 313 10
s 314
= 121 315
imp 316 40
all 317
imp 318 40
* 37 315
+ 320 54
= 9 321
imp 322 40
all 323
imp 324 40
imp 325 40
imp 319 326
imp 327 40
+ 5 6
* 329 329
+ 330 5
+ 9 10
* 332 332
+ 333 9
+ 331 334
* 335 335
+ 336 331
= 0 337
+ 50 51
* 339 339
+ 340 50
* 132 132
+ 342 54
+ 341 343
* 344 344
+ 345 341
= 1 346
v n20
* 5 348
v n19
* 6 350
+ 349 351
v n22
v n18
* 9 354
v n17
* 10 356
+ 355 357
* 353 358
v n21
* 10 354
* 9 356
+ 361 362
* 360 363
+ 359 364
+ 352 365
+ 366 51
* 6 348
* 5 350
+ 368 369
* 360 358
* 353 363
+ 371 372
+ 370 373
+ 374 50
= 367 375
* 5 354
* 6 356
+ 377 378
* 9 348
* 10 350
+ 380 381
+ 379 382
+ 383 37
* 6 354
* 5 356
+ 385 386
* 10 348
* 9 350
+ 388 389
+ 387 390
+ 391 54
= 384 392
imp 393 40
imp 56 394
imp 395 40
imp 396 40
imp 376 397
imp 398 40
imp 399 40
imp 53 400
imp 401 40
imp 402 40
imp 347 403
imp 404 40
imp 405 40
imp 338 406
imp 407 40
imp 408 40
all 409
imp 410 40
imp 411 40
all 412
imp 413 40
imp 414 40
all 415
imp 416 40
imp 417 40
all 418
imp 419 40
imp 420 40
all 421
imp 422 40
imp 423 40
all 424
imp 425 40
imp 426 40
all 427
imp 428 40
imp 429 40
all 430
imp 431 40
imp 328 432
imp 312 433
imp 295 434
all 435
all 436
all 437
imp 438 40
imp 291 439
imp 440 40
imp 441 40
imp 269 442
imp 443 40
imp 444 40
all 445
imp 446 40
imp 447 40
all 448
imp 449 40
= 32 50
= 3 51
= 3 54
= 3 37
imp 454 40
imp 453 455
imp 456 40
imp 457 40
imp 452 458
imp 459 40
imp 460 40
imp 451 461
imp 462 40
imp 450 463
all 464
all 465
all 466
all 467
all 468
all 469
all 470
all 471
all 472
all 473
s 5
s 475
* 476 54
s 477
= 279 478
imp 479 40
all 480
imp 481 40
* 37 478
+ 483 277
= 51 484
imp 485 40
all 486
imp 487 40
imp 488 40
imp 482 489
imp 490 40
s 145
= 127 492
imp 493 40
all 494
imp 495 40
* 5 360
+ 497 368
v n23
+ 389 361
* 499 500
+ 381 355
* 353 502
+ 501 503
+ 498 504
+ 505 51
* 6 360
+ 507 349
* 353 500
* 499 502
+ 509 510
+ 508 511
+ 512 50
= 506 513
+ 369 385
* 9 360
+ 516 388
+ 515 517
+ 518 37
+ 351 377
* 10 360
+ 521 380
+ 520 522
+ 523 54
= 519 524
imp 525 40
imp 56 526
imp 527 40
imp 528 40
imp 514 529
imp 530 40
imp 531 40
imp 53 532
imp 533 40
imp 534 40
imp 347 535
imp 536 40
imp 537 40
imp 338 538
imp 539 40
imp 540 40
all 541
imp 542 40
imp 543 40
all 544
imp 545 40
imp 546 40
all 547
imp 548 40
imp 549 40
all 550
imp 551 40
imp 552 40
all 553
imp 554 40
imp 555 40
all 556
imp 557 40
imp 558 40
all 559
imp 560 40
imp 561 40
all 562
imp 563 40
imp 328 564
imp 312 565
imp 496 566
all 567
all 568
all 569
imp 570 40
imp 491 571
imp 572 40
imp 573 40
imp 269 574
imp 575 40
imp 576 40
all 577
imp 578 40
imp 579 40
all 580
imp 581 40
s 87
* 583 54
s 584
= 279 585
imp 586 40
all 587
imp 588 40
* 37 585
+ 590 277
= 51 591
imp 592 40
all 593
imp 594 40
imp 595 40
imp 589 596
imp 597 40
v n14
= 127 599
imp 600 40
all 601
imp 602 40
v n25
* 5 604
v n24
* 6 606
+ 605 607
v n27
* 9 499
* 10 353
+ 610 611
* 609 612
v n26
* 10 499
* 9 353
+ 615 616
* 614 617
+ 613 618
+ 608 619
+ 620 51
* 6 604
* 5 606
+ 622 623
* 614 612
* 609 617
+ 625 626
+ 624 627
+ 628 50
= 621 629
* 5 499
* 6 353
+ 631 632
* 9 604
* 10 606
+ 634 635
+ 633 636
+ 637 37
* 6 499
* 5 353
+ 639 640
* 10 604
* 9 606
+ 642 643
+ 641 644
+ 645 54
= 638 646
imp 647 40
imp 56 648
imp 649 40
imp 650 40
imp 630 651
imp 652 40
imp 653 40
imp 53 654
imp 655 40
imp 656 40
imp 347 657
imp 658 40
imp 659 40
imp 338 660
imp 661 40
imp 662 40
all 663
imp 664 40
imp 665 40
all 666
imp 667 40
imp 668 40
all 669
imp 670 40
imp 671 40
all 672
imp 673 40
imp 674 40
all 675
imp 676 40
imp 677 40
all 678
imp 679 40
imp 680 40
all 681
imp 682 40
imp 683 40
all 684
imp 685 40
imp 328 686
imp 312 687
imp 603 688
all 689
all 690
all 691
imp 692 40
imp 598 693
imp 694 40
imp 695 40
imp 269 696
imp 697 40
imp 698 40
all 699
imp 700 40
imp 701 40
all 702
imp 703 40
* 50 60
+ 705 159
+ 180 152
* 599 707
+ 172 148
* 65 709
+ 708 710
+ 706 711
+ 712 6
* 51 60
+ 714 144
* 65 707
* 599 709
+ 716 717
+ 715 718
+ 719 5
= 713 720
+ 160 176
* 54 60
+ 723 179
+ 722 724
+ 725 10
+ 146 168
* 37 60
+ 728 171
+ 727 729
+ 730 9
= 726 731
imp 732 40
imp 12 733
imp 734 40
imp 735 40
imp 721 736
imp 737 40
imp 738 40
imp 8 739
imp 740 40
imp 741 40
imp 704 742
imp 743 40
imp 744 40
all 745
imp 746 40
imp 747 40
all 748
imp 749 40
imp 750 40
all 751
imp 752 40
imp 753 40
all 754
imp 755 40
imp 582 756
all 757
all 758
all 759
all 760
all 761
all 762
all 763
all 764
all 765
all 766
all 767
+ 145 0
* 769 769
+ 770 145
* 139 139
+ 772 1
+ 771 773
* 774 774
+ 775 771
s 776
+ 777 37
= 778 585
imp 779 40
all 780
imp 781 40
+ 590 776
= 51 783
imp 784 40
all 785
imp 786 40
imp 787 40
imp 782 788
imp 789 40
imp 790 693
imp 791 40
imp 792 40
imp 269 793
imp 794 40
imp 795 40
all 796
imp 797 40
imp 798 40
all 799
imp 800 40
* 5 60
* 6 87
+ 802 803
* 9 145
* 10 0
+ 805 806
* 599 807
* 10 145
* 9 0
+ 809 810
* 65 811
+ 808 812
+ 804 813
+ 814 51
* 6 60
* 5 87
+ 816 817
* 65 807
* 599 811
+ 819 820
+ 818 821
+ 822 50
= 815 823
* 5 145
* 6 0
+ 825 826
* 9 60
* 10 87
+ 828 829
+ 827 830
+ 831 37
* 6 145
* 5 0
+ 833 834
* 10 60
* 9 87
+ 836 837
+ 835 838
+ 839 54
= 832 840
imp 841 40
imp 56 842
imp 843 40
imp 844 40
imp 824 845
imp 846 40
imp 847 40
imp 53 848
imp 849 40
s 583
* 851 54
s 852
= 279 853
imp 854 40
all 855
imp 856 40
* 37 853
+ 858 277
= 51 859
imp 860 40
all 861
imp 862 40
imp 863 40
imp 857 864
imp 865 40
s 599
= 127 867
imp 868 40
all 869
imp 870 40
imp 871 688
all 872
all 873
all 874
imp 875 40
imp 866 876
imp 877 40
imp 878 40
imp 269 879
imp 880 40
imp 881 40
all 882
imp 883 40
imp 884 40
all 885
imp 886 40
imp 850 887
imp 801 888
all 889
all 890
all 891
all 892
all 893
all 894
all 895
all 896
all 897
all 898
all 899
all 900
all 901
all 902
all 903
* 475 54
s 905
= 279 906
imp 907 40
all 908
imp 909 40
* 37 906
+ 911 277
= 51 912
imp 913 40
all 914
imp 915 40
imp 916 40
imp 910 917
imp 918 40
= 127 145
imp 920 40
all 921
imp 922 40
imp 923 566
all 924
all 925
all 926
imp 927 40
imp 919 928
imp 929 40
imp 930 40
imp 269 931
imp 932 40
imp 933 40
all 934
imp 935 40
imp 936 40
all 937
imp 938 40
imp 939 40
all 940
imp 941 40
imp 942 40
all 943
imp 944 40
imp 945 40
all 946
imp 947 40
imp 948 40
all 949
imp 950 40
all 951
all 952
all 953
all 954
all 955
all 956
all 957
= 5 50
= 6 51
= 9 54
= 10 37
imp 962 40
imp 961 963
imp 964 40
imp 965 40
imp 960 966
imp 967 40
imp 968 40
imp 959 969
imp 970 40
imp 704 971
imp 801 972
all 973
all 974
all 975
all 976
all 977
all 978
all 979
all 980
all 981
all 982
all 983
all 984
all 985
all 986
all 987
imp 887 850
imp 801 989
all 990
all 991
all 992
all 993
all 994
all 995
all 996
all 997
all 998
all 999
all 1000
all 1001
all 1002
all 1003
all 1004
imp 1005 40
imp 988 1006
imp 1007 40
imp 1008 40
imp 958 1009
imp 1010 40
imp 1011 40
imp 904 1012
imp 1013 40
imp 1014 40
imp 768 1015
imp 1016 40
imp 1017 40
imp 474 1018
imp 1019 40
* 145 0
= 1021 3
* 1 5
= 1023 3
* 6 9
= 1025 3
* 1 1
+ 1027 13
+ 14 16
* 0 1029
* 9 6
+ 1031 1025
* 145 1032
+ 1030 1033
+ 1028 1034
+ 1035 3
* 5 1
+ 1037 1023
* 145 1029
* 0 1032
+ 1039 1040
+ 1038 1041
+ 1042 32
= 1036 1043
+ 32 1
s 1045
+ 1046 37
= 1047 0
imp 1048 40
all 1049
imp 1050 40
s 6
+ 1052 37
= 1053 5
imp 1054 40
all 1055
imp 1056 40
* 599 67
+ 74 1058
+ 59 1059
+ 1060 3
* 599 63
+ 1062 68
+ 73 1063
+ 1064 32
= 1061 1065
+ 65 60
+ 1067 37
= 1068 90
imp 1069 40
all 1070
imp 1071 40
imp 86 1072
imp 1066 1073
imp 56 1074
imp 53 1075
all 1076
all 1077
all 1078
all 1079
imp 1080 40
imp 1057 1081
imp 1082 40
imp 1083 40
imp 1051 1084
imp 1085 40
* 10 50
= 1087 3
* 51 54
= 1089 3
+ 17 57
+ 58 61
* 0 1092
* 54 51
+ 1094 1089
* 145 1095
+ 1093 1096
+ 1091 1097
+ 1098 3
* 50 10
+ 1100 1087
* 145 1092
* 0 1095
+ 1102 1103
+ 1101 1104
+ 1105 32
= 1099 1106
s 10
+ 1108 37
= 1109 9
imp 1110 40
all 1111
imp 1112 40
+ 51 37
= 1114 50
imp 1115 40
all 1116
imp 1117 40
= 90 37
+ 51 54
= 1120 3
imp 1121 40
v n15
* 1123 67
+ 1062 1124
+ 59 1125
+ 1126 3
* 1123 63
+ 1128 1058
+ 73 1129
+ 1130 32
= 1127 1131
= 339 10
= 132 332
imp 1134 40
all 1135
imp 1136 40
s 337
+ 1138 37
* 126 54
s 1140
= 1139 1141
imp 1142 40
all 1143
imp 1144 40
* 37 1141
+ 1146 337
= 51 1147
imp 1148 40
all 1149
imp 1150 40
imp 1151 40
imp 1145 1152
imp 1153 40
= 127 6
imp 1155 40
all 1156
imp 1157 40
* 5 609
* 6 614
+ 1159 1160
v n29
* 1162 636
v n28
* 1164 644
+ 1163 1165
+ 1161 1166
+ 1167 51
* 6 609
* 5 614
+ 1169 1170
* 1164 636
* 1162 644
+ 1172 1173
+ 1171 1174
+ 1175 50
= 1168 1176
* 9 609
* 10 614
+ 1178 1179
+ 608 1180
+ 1181 37
* 10 609
* 9 614
+ 1183 1184
+ 624 1185
+ 1186 54
= 1182 1187
imp 1188 40
imp 56 1189
imp 1190 40
imp 1191 40
imp 1177 1192
imp 1193 40
imp 1194 40
imp 53 1195
imp 1196 40
imp 1197 40
imp 347 1198
imp 1199 40
imp 1200 40
imp 338 1201
imp 1202 40
imp 1203 40
all 1204
imp 1205 40
imp 1206 40
all 1207
imp 1208 40
imp 1209 40
all 1210
imp 1211 40
imp 1212 40
all 1213
imp 1214 40
imp 1215 40
all 1216
imp 1217 40
imp 1218 40
all 1219
imp 1220 40
imp 1221 40
all 1222
imp 1223 40
imp 1224 40
all 1225
imp 1226 40
imp 328 1227
imp 312 1228
imp 1158 1229
all 1230
all 1231
all 1232
imp 1233 40
imp 1154 1234
imp 1235 40
imp 1236 40
imp 269 1237
imp 1238 40
imp 1239 40
all 1240
imp 1241 40
imp 1242 40
all 1243
imp 1244 40
imp 1245 40
imp 1137 1246
imp 1247 40
imp 1248 40
all 1249
imp 1250 40
imp 1133 1251
imp 136 1252
imp 131 1253
imp 1132 1254
imp 56 1255
imp 53 1256
all 1257
all 1258
all 1259
all 1260
imp 125 1261
all 1262
= 132 270
imp 1264 40
all 1265
imp 1266 40
+ 773 272
* 1268 1268
+ 1269 773
s 1270
+ 1271 37
= 1272 1141
imp 1273 40
all 1274
imp 1275 40
+ 1146 1270
= 51 1277
imp 1278 40
all 1279
imp 1280 40
imp 1281 40
imp 1276 1282
imp 1283 40
+ 640 507
* 606 382
* 499 390
+ 1286 1287
+ 1285 1288
+ 1289 51
+ 632 497
* 499 382
* 606 390
+ 1292 1293
+ 1291 1294
+ 1295 50
= 1290 1296
+ 616 521
+ 352 1298
+ 1299 37
+ 611 516
+ 370 1301
+ 1302 54
= 1300 1303
imp 1304 40
imp 56 1305
imp 1306 40
imp 1307 40
imp 1297 1308
imp 1309 40
imp 1310 40
imp 53 1311
imp 1312 40
imp 1313 40
imp 347 1314
imp 1315 40
imp 1316 40
imp 338 1317
imp 1318 40
imp 1319 40
all 1320
imp 1321 40
imp 1322 40
all 1323
imp 1324 40
imp 1325 40
all 1326
imp 1327 40
imp 1328 40
all 1329
imp 1330 40
imp 1331 40
all 1332
imp 1333 40
imp 1334 40
all 1335
imp 1336 40
imp 1337 40
all 1338
imp 1339 40
imp 1340 40
all 1341
imp 1342 40
imp 328 1343
imp 312 1344
imp 1158 1345
all 1346
all 1347
all 1348
imp 1349 40
imp 1284 1350
imp 1351 40
imp 1352 40
imp 269 1353
imp 1354 40
imp 1355 40
all 1356
imp 1357 40
imp 1358 40
all 1359
imp 1360 40
imp 1361 40
imp 1267 1362
imp 1363 40
imp 1364 40
all 1365
imp 1366 40
imp 1263 1367
imp 1122 1368
imp 1119 1369
imp 1118 1370
imp 1113 1371
imp 1107 1372
imp 1090 1373
imp 1088 1374
imp 1086 1375
imp 1044 1376
imp 1026 1377
imp 1024 1378
imp 1022 1379
all 1380
all 1381
all 1382
all 1383
all 1384
all 1385
all 1386
all 1387
all 1388
all 1389
all 1390
imp 1020 1391
imp 243 1392"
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
s 17
+ 159 1
= 160 6
imp 161 89
all 162
imp 163 89
imp 108 164
all 165
all 166
= 7 5
imp 168 89
all 169
imp 170 89
imp 171 89
all 172
= 160 5
imp 174 89
all 175
imp 176 89
imp 104 89
imp 177 178
all 179
all 180
= 1 0
imp 182 89
s 1
= 5 184
imp 185 89
all 186
imp 187 89
imp 183 188
all 189
imp 108 89
= 8 17
imp 192 89
all 193
imp 194 89
imp 191 195
all 196
all 197
imp 178 177
imp 108 199
all 200
all 201
imp 195 104
imp 108 203
all 204
all 205
= 8 0
imp 207 182
all 208
all 209
* 17 184
* 5 184
= 211 212
imp 213 37
imp 117 214
all 215
all 216
all 217
all 214
all 219
all 220
v n5
+ 222 17
+ 127 112
= 223 224
= 113 18
+ 222 1
+ 127 5
= 227 228
imp 226 229
imp 225 230
all 231
all 232
all 233
all 234
all 235
all 236
v n7
+ 238 127
v n6
+ 240 222
= 239 241
+ 238 112
+ 243 128
+ 240 17
+ 222 5
+ 245 246
= 244 247
imp 226 248
imp 242 249
all 250
all 251
all 252
all 253
all 254
all 255
all 256
all 257
+ 5 17
+ 1 112
= 259 260
imp 226 261
all 262
all 263
all 264
all 265
= 59 0
* 5 5
* 1 1
+ 268 269
+ 270 0
+ 64 59
* 8 8
+ 272 273
= 271 274
imp 267 275
all 276
all 277
= 18 113
imp 226 279
all 280
all 281
all 282
all 283
* 222 5
* 127 1
+ 285 286
* 112 1
+ 69 288
+ 287 289
* 127 5
* 222 1
+ 291 292
+ 148 70
+ 293 294
= 290 295
imp 225 296
all 297
all 298
all 299
all 300
all 301
all 302
* 238 112
* 240 17
+ 304 305
+ 306 293
* 240 112
* 238 17
+ 308 309
+ 310 287
= 307 311
imp 226 312
imp 242 313
all 314
all 315
all 316
all 317
all 318
all 319
all 320
all 321
* 112 17
= 323 0
* 112 112
* 17 17
+ 325 326
* 127 270
* 222 272
+ 328 329
+ 327 330
+ 331 0
* 17 112
+ 333 323
* 222 270
* 127 272
+ 335 336
+ 334 337
+ 338 51
= 332 339
+ 112 17
* 341 341
* 127 273
+ 342 343
* 222 273
+ 51 345
= 344 346
imp 340 347
imp 267 348
imp 324 349
all 350
all 351
all 352
all 353
all 354
all 355
+ 51 5
s 357
+ 358 1
= 359 17
imp 360 89
all 361
imp 362 89
= 7 17
imp 364 89
all 365
imp 366 89
imp 363 367
all 368
all 369
= 5 0
imp 183 371
imp 267 372
all 373
all 374
imp 367 182
imp 267 376
all 377
all 378
s 51
+ 380 1
= 381 18
imp 382 89
all 383
imp 384 89
imp 363 385
imp 267 386
all 387
all 388
s 127
+ 390 1
= 391 112
imp 392 89
all 393
imp 394 89
+ 51 1
= 396 17
imp 397 89
all 398
imp 399 89
s 146
+ 401 1
= 402 148
imp 403 89
all 404
imp 405 89
imp 108 406
imp 400 407
imp 395 408
all 409
all 410
all 411
all 412
= 396 6
imp 414 89
all 415
imp 416 89
all 417
= 381 5
imp 419 89
all 420
imp 421 89
= 381 268
imp 423 89
all 424
imp 425 89
imp 422 426
all 427
* 222 127
= 429 0
+ 51 112
s 431
+ 432 1
= 433 127
imp 434 89
all 435
imp 436 89
s 222
+ 438 1
= 439 240
imp 440 89
all 441
imp 442 89
imp 437 443
imp 347 444
imp 267 445
imp 324 446
imp 430 447
all 448
all 449
all 450
all 451
all 452
all 453
v n8
* 455 270
v n9
* 457 272
+ 456 458
+ 327 459
+ 460 0
* 457 270
* 455 272
+ 462 463
+ 334 464
+ 465 51
= 461 466
+ 455 238
+ 468 1
= 469 224
imp 470 89
all 471
imp 472 89
imp 437 473
imp 467 474
imp 267 475
imp 324 476
all 477
all 478
all 479
all 480
imp 481 89
imp 367 482
imp 483 89
imp 484 89
imp 437 485
imp 486 89
imp 487 443
imp 340 488
imp 267 489
imp 324 490
imp 430 491
all 492
all 493
all 494
all 495
all 496
all 497
= 396 18
imp 499 89
all 500
imp 501 89
imp 367 502
all 503
all 504
imp 195 182
imp 267 506
all 507
all 508
= 396 5
imp 510 89
all 511
imp 512 89
= 396 69
imp 514 89
all 515
imp 516 89
imp 513 517
imp 400 518
all 519
all 520
= 396 268
imp 522 89
all 523
imp 524 89
imp 183 525
all 526
+ 222 127
= 528 0
imp 529 89
= 341 51
imp 531 207
imp 530 532
imp 347 533
imp 267 534
imp 324 535
imp 430 536
all 537
all 538
all 539
all 540
all 541
all 542
* 457 455
= 544 0
* 238 240
= 546 0
* 238 238
* 240 240
+ 548 549
* 222 222
* 127 127
+ 551 552
* 455 553
* 127 222
+ 555 429
* 457 556
+ 554 557
+ 550 558
+ 559 0
* 240 238
+ 561 546
* 457 553
* 455 556
+ 563 564
+ 562 565
+ 566 51
= 560 567
+ 51 238
s 569
+ 570 1
= 571 455
imp 572 89
all 573
imp 574 89
v n12
* 576 270
v n13
* 578 272
+ 577 579
+ 327 580
+ 581 0
* 578 270
* 576 272
+ 583 584
+ 334 585
+ 586 51
= 582 587
v n11
+ 576 589
+ 590 1
= 591 224
imp 592 89
all 593
imp 594 89
imp 437 595
imp 588 596
imp 267 597
imp 324 598
all 599
all 600
all 601
all 602
imp 603 89
imp 443 604
imp 605 89
imp 606 89
imp 575 607
imp 608 89
s 112
+ 610 1
= 611 127
imp 612 89
all 613
imp 614 89
s 224
+ 616 1
= 617 468
imp 618 89
all 619
imp 620 89
* 112 589
v n10
* 17 623
+ 622 624
* 5 457
* 1 455
+ 626 627
* 578 628
* 1 457
* 5 455
+ 630 631
* 576 632
+ 629 633
+ 625 634
+ 635 240
* 17 589
* 112 623
+ 637 638
* 576 628
* 578 632
+ 640 641
+ 639 642
+ 643 238
= 636 644
* 112 457
* 17 455
+ 646 647
* 5 589
* 1 623
+ 649 650
+ 648 651
+ 652 127
* 17 457
* 112 455
+ 654 655
* 1 589
* 5 623
+ 657 658
+ 656 659
+ 660 222
= 653 661
imp 662 89
imp 430 663
imp 664 89
imp 665 89
imp 645 666
imp 667 89
imp 668 89
imp 547 669
imp 670 89
imp 671 89
imp 621 672
imp 673 89
imp 674 89
imp 195 675
imp 676 89
imp 677 89
imp 615 678
imp 679 89
imp 680 89
imp 588 681
imp 682 89
imp 683 89
imp 267 684
imp 685 89
imp 686 89
imp 324 687
imp 688 89
imp 689 89
all 690
imp 691 89
imp 692 89
all 693
imp 694 89
imp 695 89
all 696
imp 697 89
imp 698 89
all 699
imp 700 89
imp 367 701
imp 437 702
imp 467 703
imp 267 704
imp 324 705
imp 609 706
imp 568 707
imp 430 708
imp 547 709
imp 545 710
all 711
all 712
all 713
all 714
all 715
all 716
all 717
all 718
all 719
all 720
imp 721 721
+ 51 0
* 723 723
+ 724 51
+ 0 0
* 726 726
+ 727 0
+ 725 728
* 729 729
+ 730 725
s 731
+ 732 1
* 51 5
s 734
= 733 735
imp 736 89
all 737
imp 738 89
* 1 735
+ 740 731
= 17 741
imp 742 89
all 743
imp 744 89
imp 745 89
imp 739 746
imp 747 89
* 241 241
+ 749 240
* 224 224
+ 751 127
+ 750 752
* 753 753
+ 754 750
s 755
+ 756 1
= 757 735
imp 758 89
all 759
imp 760 89
+ 740 755
= 17 762
imp 763 89
all 764
imp 765 89
imp 766 89
imp 761 767
imp 768 89
= 611 0
imp 770 89
all 771
imp 772 89
* 610 127
s 774
= 160 775
imp 776 89
all 777
imp 778 89
* 1 775
+ 780 17
= 222 781
imp 782 89
all 783
imp 784 89
imp 785 89
imp 779 786
imp 787 89
s 610
* 789 127
s 790
= 7 791
imp 792 89
all 793
imp 794 89
* 1 791
+ 796 5
= 222 797
imp 798 89
all 799
imp 800 89
imp 801 89
imp 795 802
imp 803 89
+ 238 240
* 805 805
+ 806 238
* 528 528
+ 808 222
+ 807 809
* 810 810
+ 811 807
= 457 812
+ 342 112
+ 273 5
+ 814 815
* 816 816
+ 817 814
= 455 818
v n20
* 238 820
v n19
* 240 822
+ 821 823
v n22
v n18
* 222 826
v n17
* 127 828
+ 827 829
* 825 830
v n21
* 127 826
* 222 828
+ 833 834
* 832 835
+ 831 836
+ 824 837
+ 838 17
* 240 820
* 238 822
+ 840 841
* 832 830
* 825 835
+ 843 844
+ 842 845
+ 846 112
= 839 847
* 238 826
* 240 828
+ 849 850
* 222 820
* 127 822
+ 852 853
+ 851 854
+ 855 1
* 240 826
* 238 828
+ 857 858
* 127 820
* 222 822
+ 860 861
+ 859 862
+ 863 5
= 856 864
imp 865 89
imp 267 866
imp 867 89
imp 868 89
imp 848 869
imp 870 89
imp 871 89
imp 324 872
imp 873 89
imp 874 89
imp 819 875
imp 876 89
imp 877 89
imp 813 878
imp 879 89
imp 880 89
all 881
imp 882 89
imp 883 89
all 884
imp 885 89
imp 886 89
all 887
imp 888 89
imp 889 89
all 890
imp 891 89
imp 892 89
all 893
imp 894 89
imp 895 89
all 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 901 89
all 902
imp 903 89
imp 804 904
imp 788 905
imp 773 906
all 907
all 908
all 909
imp 910 89
imp 769 911
imp 912 89
imp 913 89
imp 748 914
imp 915 89
imp 916 89
all 917
imp 918 89
imp 919 89
all 920
imp 921 89
= 51 112
= 0 17
= 0 5
= 0 1
imp 926 89
imp 925 927
imp 928 89
imp 929 89
imp 924 930
imp 931 89
imp 932 89
imp 923 933
imp 934 89
imp 922 935
all 936
all 937
all 938
all 939
all 940
all 941
all 942
all 943
all 944
all 945
s 238
s 947
* 948 5
s 949
= 757 950
imp 951 89
all 952
imp 953 89
* 1 950
+ 955 755
= 17 956
imp 957 89
all 958
imp 959 89
imp 960 89
imp 954 961
imp 962 89
s 623
= 611 964
imp 965 89
all 966
imp 967 89
* 238 832
+ 969 840
v n23
+ 861 833
* 971 972
+ 853 827
* 825 974
+ 973 975
+ 970 976
+ 977 17
* 240 832
+ 979 821
* 825 972
* 971 974
+ 981 982
+ 980 983
+ 984 112
= 978 985
+ 841 857
* 222 832
+ 988 860
+ 987 989
+ 990 1
+ 823 849
* 127 832
+ 993 852
+ 992 994
+ 995 5
= 991 996
imp 997 89
imp 267 998
imp 999 89
imp 1000 89
imp 986 1001
imp 1002 89
imp 1003 89
imp 324 1004
imp 1005 89
imp 1006 89
imp 819 1007
imp 1008 89
imp 1009 89
imp 813 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
all 1016
imp 1017 89
imp 1018 89
all 1019
imp 1020 89
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
all 1031
imp 1032 89
imp 1033 89
all 1034
imp 1035 89
imp 804 1036
imp 788 1037
imp 968 1038
all 1039
all 1040
all 1041
imp 1042 89
imp 963 1043
imp 1044 89
imp 1045 89
imp 748 1046
imp 1047 89
imp 1048 89
all 1049
imp 1050 89
imp 1051 89
all 1052
imp 1053 89
s 589
* 1055 5
s 1056
= 757 1057
imp 1058 89
all 1059
imp 1060 89
* 1 1057
+ 1062 755
= 17 1063
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
imp 1061 1068
imp 1069 89
v n14
= 611 1071
imp 1072 89
all 1073
imp 1074 89
v n25
* 238 1076
v n24
* 240 1078
+ 1077 1079
v n27
* 222 971
* 127 825
+ 1082 1083
* 1081 1084
v n26
* 127 971
* 222 825
+ 1087 1088
* 1086 1089
+ 1085 1090
+ 1080 1091
+ 1092 17
* 240 1076
* 238 1078
+ 1094 1095
* 1086 1084
* 1081 1089
+ 1097 1098
+ 1096 1099
+ 1100 112
= 1093 1101
* 238 971
* 240 825
+ 1103 1104
* 222 1076
* 127 1078
+ 1106 1107
+ 1105 1108
+ 1109 1
* 240 971
* 238 825
+ 1111 1112
* 127 1076
* 222 1078
+ 1114 1115
+ 1113 1116
+ 1117 5
= 1110 1118
imp 1119 89
imp 267 1120
imp 1121 89
imp 1122 89
imp 1102 1123
imp 1124 89
imp 1125 89
imp 324 1126
imp 1127 89
imp 1128 89
imp 819 1129
imp 1130 89
imp 1131 89
imp 813 1132
imp 1133 89
imp 1134 89
all 1135
imp 1136 89
imp 1137 89
all 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
imp 1146 89
all 1147
imp 1148 89
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
all 1156
imp 1157 89
imp 804 1158
imp 788 1159
imp 1075 1160
all 1161
all 1162
all 1163
imp 1164 89
imp 1070 1165
imp 1166 89
imp 1167 89
imp 748 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
imp 1173 89
all 1174
imp 1175 89
* 112 576
+ 1177 637
+ 658 630
* 1071 1179
+ 650 626
* 578 1181
+ 1180 1182
+ 1178 1183
+ 1184 240
* 17 576
+ 1186 622
* 578 1179
* 1071 1181
+ 1188 1189
+ 1187 1190
+ 1191 238
= 1185 1192
+ 638 654
* 5 576
+ 1195 657
+ 1194 1196
+ 1197 127
+ 624 646
* 1 576
+ 1200 649
+ 1199 1201
+ 1202 222
= 1198 1203
imp 1204 89
imp 430 1205
imp 1206 89
imp 1207 89
imp 1193 1208
imp 1209 89
imp 1210 89
imp 547 1211
imp 1212 89
imp 1213 89
imp 1176 1214
imp 1215 89
imp 1216 89
all 1217
imp 1218 89
imp 1219 89
all 1220
imp 1221 89
imp 1222 89
all 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
imp 1054 1228
all 1229
all 1230
all 1231
all 1232
all 1233
all 1234
all 1235
all 1236
all 1237
all 1238
all 1239
+ 623 457
* 1241 1241
+ 1242 623
* 468 468
+ 1244 455
+ 1243 1245
* 1246 1246
+ 1247 1243
s 1248
+ 1249 1
= 1250 1057
imp 1251 89
all 1252
imp 1253 89
+ 1062 1248
= 17 1255
imp 1256 89
all 1257
imp 1258 89
imp 1259 89
imp 1254 1260
imp 1261 89
imp 1262 1165
imp 1263 89
imp 1264 89
imp 748 1265
imp 1266 89
imp 1267 89
all 1268
imp 1269 89
imp 1270 89
all 1271
imp 1272 89
* 238 576
* 240 589
+ 1274 1275
* 222 623
* 127 457
+ 1277 1278
* 1071 1279
* 127 623
* 222 457
+ 1281 1282
* 578 1283
+ 1280 1284
+ 1276 1285
+ 1286 17
* 240 576
* 238 589
+ 1288 1289
* 578 1279
* 1071 1283
+ 1291 1292
+ 1290 1293
+ 1294 112
= 1287 1295
* 238 623
* 240 457
+ 1297 1298
* 222 576
* 127 589
+ 1300 1301
+ 1299 1302
+ 1303 1
* 240 623
* 238 457
+ 1305 1306
* 127 576
* 222 589
+ 1308 1309
+ 1307 1310
+ 1311 5
= 1304 1312
imp 1313 89
imp 267 1314
imp 1315 89
imp 1316 89
imp 1296 1317
imp 1318 89
imp 1319 89
imp 324 1320
imp 1321 89
s 1055
* 1323 5
s 1324
= 757 1325
imp 1326 89
all 1327
imp 1328 89
* 1 1325
+ 1330 755
= 17 1331
imp 1332 89
all 1333
imp 1334 89
imp 1335 89
imp 1329 1336
imp 1337 89
s 1071
= 611 1339
imp 1340 89
all 1341
imp 1342 89
imp 1343 1160
all 1344
all 1345
all 1346
imp 1347 89
imp 1338 1348
imp 1349 89
imp 1350 89
imp 748 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
imp 1356 89
all 1357
imp 1358 89
imp 1322 1359
imp 1273 1360
all 1361
all 1362
all 1363
all 1364
all 1365
all 1366
all 1367
all 1368
all 1369
all 1370
all 1371
all 1372
all 1373
all 1374
all 1375
* 947 5
s 1377
= 757 1378
imp 1379 89
all 1380
imp 1381 89
* 1 1378
+ 1383 755
= 17 1384
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
imp 1382 1389
imp 1390 89
= 611 623
imp 1392 89
all 1393
imp 1394 89
imp 1395 1038
all 1396
all 1397
all 1398
imp 1399 89
imp 1391 1400
imp 1401 89
imp 1402 89
imp 748 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
imp 1408 89
all 1409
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
all 1423
all 1424
all 1425
all 1426
all 1427
all 1428
all 1429
= 238 112
= 240 17
= 222 5
= 127 1
imp 1434 89
imp 1433 1435
imp 1436 89
imp 1437 89
imp 1432 1438
imp 1439 89
imp 1440 89
imp 1431 1441
imp 1442 89
imp 1176 1443
imp 1273 1444
all 1445
all 1446
all 1447
all 1448
all 1449
all 1450
all 1451
all 1452
all 1453
all 1454
all 1455
all 1456
all 1457
all 1458
all 1459
imp 1359 1322
imp 1273 1461
all 1462
all 1463
all 1464
all 1465
all 1466
all 1467
all 1468
all 1469
all 1470
all 1471
all 1472
all 1473
all 1474
all 1475
all 1476
imp 1477 89
imp 1460 1478
imp 1479 89
imp 1480 89
imp 1430 1481
imp 1482 89
imp 1483 89
imp 1376 1484
imp 1485 89
imp 1486 89
imp 1240 1487
imp 1488 89
imp 1489 89
imp 946 1490
imp 1491 89
imp 1492 1376
* 18 18
* 457 1494
+ 751 1495
* 623 1494
+ 51 1497
= 1496 1498
+ 964 1
= 1500 589
imp 1501 89
all 1502
imp 1503 89
= 1241 0
imp 1505 89
= 112 0
= 160 112
imp 1508 89
all 1509
imp 1510 89
+ 51 127
s 1512
+ 1513 1
= 1514 222
imp 1515 89
all 1516
imp 1517 89
* 1071 272
+ 583 1519
+ 327 1520
+ 1521 0
* 1071 270
+ 1523 579
+ 334 1524
+ 1525 51
= 1522 1526
+ 457 455
= 617 1528
imp 1529 89
all 1530
imp 1531 89
* 455 238
= 1533 0
+ 1184 238
+ 1191 455
= 1535 1536
* 240 222
= 1538 0
+ 1197 222
+ 1202 240
= 1540 1541
imp 1542 89
imp 1539 1543
imp 1544 89
imp 1545 89
imp 1537 1546
imp 1547 89
imp 1548 89
imp 1534 1549
imp 1550 89
imp 1551 89
imp 1532 1552
imp 1553 89
imp 1554 89
imp 195 1555
imp 1556 89
imp 1557 89
imp 615 1558
imp 1559 89
imp 1560 89
imp 1527 1561
imp 1562 89
imp 1563 89
imp 267 1564
imp 1565 89
imp 1566 89
imp 324 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
imp 1578 89
all 1579
+ 552 325
+ 326 268
* 457 1582
* 5 17
+ 1584 69
* 623 1585
+ 1583 1586
+ 1581 1587
+ 1588 0
* 112 127
* 127 112
+ 1590 1591
* 623 1582
* 457 1585
+ 1593 1594
+ 1592 1595
+ 1596 51
= 1589 1597
= 69 0
= 1591 0
+ 51 455
s 1601
+ 1602 1
= 1603 457
imp 1604 89
all 1605
imp 1606 89
s 240
+ 1608 1
= 1609 238
imp 1610 89
all 1611
imp 1612 89
+ 578 576
+ 1614 1
= 1615 224
imp 1616 89
all 1617
imp 1618 89
imp 437 1619
imp 1527 1620
imp 267 1621
imp 324 1622
all 1623
all 1624
all 1625
all 1626
imp 1627 89
imp 1613 1628
imp 1629 89
imp 1630 89
imp 1607 1631
imp 1632 89
* 455 455
+ 1634 548
+ 549 551
* 457 1636
* 222 240
+ 1638 1538
* 623 1639
+ 1637 1640
+ 1635 1641
+ 1642 0
* 238 455
+ 1644 1533
* 623 1636
* 457 1639
+ 1646 1647
+ 1645 1648
+ 1649 51
= 1643 1650
* 623 457
= 1652 0
* 589 623
= 1654 0
* 457 457
+ 1656 1634
* 623 550
* 589 562
+ 1658 1659
+ 1657 1660
+ 1661 0
* 455 457
+ 1663 544
* 589 550
* 623 562
+ 1665 1666
+ 1664 1667
+ 1668 51
= 1662 1669
+ 51 457
s 1671
+ 1672 1
= 1673 623
imp 1674 89
all 1675
imp 1676 89
+ 947 1
= 1678 455
imp 1679 89
all 1680
imp 1681 89
v n15
* 1683 272
+ 1523 1684
+ 327 1685
+ 1686 0
* 1683 270
+ 1688 1519
+ 334 1689
+ 1690 51
= 1687 1691
+ 1071 578
+ 1693 1
= 1694 224
imp 1695 89
all 1696
imp 1697 89
imp 437 1698
imp 1692 1699
imp 267 1700
imp 324 1701
all 1702
all 1703
all 1704
all 1705
imp 1706 89
imp 1682 1707
imp 1708 89
imp 1709 89
imp 1677 1710
imp 1711 89
= 288 0
+ 325 269
* 623 1714
* 1 112
+ 1716 288
* 589 1717
+ 1715 1718
+ 553 1719
+ 1720 0
* 589 1714
* 623 1717
+ 1722 1723
+ 556 1724
+ 1725 51
= 1721 1726
+ 51 222
s 1728
+ 1729 1
= 1730 240
imp 1731 89
all 1732
imp 1733 89
= 7 127
imp 1735 89
all 1736
imp 1737 89
= 617 1241
imp 1739 89
all 1740
imp 1741 89
* 112 578
+ 1743 1186
* 1683 651
* 1071 659
+ 1745 1746
+ 1744 1747
+ 1748 455
* 17 578
+ 1750 1177
* 1071 651
* 1683 659
+ 1752 1753
+ 1751 1754
+ 1755 457
= 1749 1756
* 238 127
= 1758 0
* 5 578
+ 1760 1200
+ 625 1761
+ 1762 127
* 1 578
+ 1764 1195
+ 639 1765
+ 1766 238
= 1763 1767
imp 1768 89
imp 1759 1769
imp 1770 89
imp 1771 89
imp 1757 1772
imp 1773 89
imp 1774 89
imp 545 1775
imp 1776 89
imp 1777 89
imp 1742 1778
imp 1779 89
imp 1780 89
imp 195 1781
imp 1782 89
imp 1783 89
imp 615 1784
imp 1785 89
imp 1786 89
imp 1692 1787
imp 1788 89
imp 1789 89
imp 267 1790
imp 1791 89
imp 1792 89
imp 324 1793
imp 1794 89
imp 1795 89
all 1796
imp 1797 89
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
all 1802
imp 1803 89
imp 1804 89
all 1805
imp 1806 89
imp 1738 1807
imp 1734 1808
imp 1727 1809
imp 1713 1810
imp 430 1811
imp 1712 1812
imp 1670 1813
imp 547 1814
imp 545 1815
imp 1655 1816
* 576 589
= 1818 0
* 623 623
+ 1820 1656
* 589 1635
* 576 1645
+ 1822 1823
+ 1821 1824
+ 1825 0
* 457 623
+ 1827 1652
* 576 1635
* 589 1645
+ 1829 1830
+ 1828 1831
+ 1832 51
= 1826 1833
+ 51 623
s 1835
+ 1836 1
= 1837 589
imp 1838 89
all 1839
imp 1840 89
s 455
+ 1842 1
= 1843 457
imp 1844 89
all 1845
imp 1846 89
v n16
* 1848 272
+ 1688 1849
+ 327 1850
+ 1851 0
* 1848 270
+ 1853 1684
+ 334 1854
+ 1855 51
= 1852 1856
+ 1683 1071
+ 1858 1
= 1859 224
imp 1860 89
all 1861
imp 1862 89
imp 437 1863
imp 1857 1864
imp 267 1865
imp 324 1866
all 1867
all 1868
all 1869
all 1870
imp 1871 89
imp 1847 1872
imp 1873 89
imp 1874 89
imp 1841 1875
imp 1876 89
* 589 270
+ 1878 584
+ 1636 1879
+ 1880 0
* 589 272
+ 577 1882
+ 1639 1883
+ 1884 51
= 1881 1885
+ 51 240
s 1887
+ 1888 1
= 1889 238
imp 1890 89
all 1891
imp 1892 89
+ 589 623
= 617 1894
imp 1895 89
all 1896
imp 1897 89
* 112 1071
+ 1899 1750
* 1848 1196
* 1683 1201
+ 1901 1902
+ 1900 1903
+ 1904 457
* 17 1071
+ 1906 1743
* 1683 1196
* 1848 1201
+ 1908 1909
+ 1907 1910
+ 1911 623
= 1905 1912
* 5 1071
+ 1914 1764
+ 1178 1915
+ 1916 127
* 1 1071
+ 1918 1760
+ 1187 1919
+ 1920 222
= 1917 1921
imp 1922 89
imp 430 1923
imp 1924 89
imp 1925 89
imp 1913 1926
imp 1927 89
imp 1928 89
imp 1653 1929
imp 1930 89
imp 1931 89
imp 1898 1932
imp 1933 89
imp 1934 89
imp 195 1935
imp 1936 89
imp 1937 89
imp 615 1938
imp 1939 89
imp 1940 89
imp 1857 1941
imp 1942 89
imp 1943 89
imp 267 1944
imp 1945 89
imp 1946 89
imp 324 1947
imp 1948 89
imp 1949 89
all 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
imp 367 1961
imp 1893 1962
imp 1886 1963
imp 267 1964
imp 1539 1965
imp 1877 1966
imp 1834 1967
imp 1534 1968
imp 1653 1969
imp 1819 1970
all 1971
* 578 576
= 1973 0
* 589 589
+ 1975 1820
* 576 1657
* 578 1664
+ 1977 1978
+ 1976 1979
+ 1980 0
* 623 589
+ 1982 1654
* 578 1657
* 576 1664
+ 1984 1985
+ 1983 1986
+ 1987 51
= 1981 1988
+ 51 589
s 1990
+ 1991 1
= 1992 576
imp 1993 89
all 1994
imp 1995 89
s 457
+ 1997 1
= 1998 623
imp 1999 89
all 2000
imp 2001 89
* 828 272
+ 1853 2003
+ 327 2004
+ 2005 0
* 828 270
+ 2007 1849
+ 334 2008
+ 2009 51
= 2006 2010
+ 1848 1683
+ 2012 1
= 2013 224
imp 2014 89
all 2015
imp 2016 89
imp 437 2017
imp 2011 2018
imp 267 2019
imp 324 2020
all 2021
all 2022
all 2023
all 2024
imp 2025 89
imp 2002 2026
imp 2027 89
imp 2028 89
imp 1996 2029
imp 2030 89
= 309 0
+ 548 326
+ 2033 580
+ 2034 0
* 17 238
+ 2036 309
+ 2037 585
+ 2038 51
= 2035 2039
= 433 455
imp 2041 89
all 2042
imp 2043 89
+ 576 238
= 617 2045
imp 2046 89
all 2047
imp 2048 89
* 589 240
= 2050 0
* 112 1683
+ 2052 1906
* 828 1761
* 1848 1765
+ 2054 2055
+ 2053 2056
+ 2057 240
* 17 1683
+ 2059 1899
* 1848 1761
* 828 1765
+ 2061 2062
+ 2060 2063
+ 2064 589
= 2058 2065
* 5 1683
+ 2067 1918
+ 1744 2068
+ 2069 127
* 1 1683
+ 2071 1914
+ 1751 2072
+ 2073 222
= 2070 2074
imp 2075 89
imp 430 2076
imp 2077 89
imp 2078 89
imp 2066 2079
imp 2080 89
imp 2081 89
imp 2051 2082
imp 2083 89
imp 2084 89
imp 2049 2085
imp 2086 89
imp 2087 89
imp 195 2088
imp 2089 89
imp 2090 89
imp 615 2091
imp 2092 89
imp 2093 89
imp 2011 2094
imp 2095 89
imp 2096 89
imp 267 2097
imp 2098 89
imp 2099 89
imp 324 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
all 2106
imp 2107 89
imp 2108 89
all 2109
imp 2110 89
imp 2111 89
all 2112
imp 2113 89
imp 367 2114
imp 2044 2115
imp 2040 2116
imp 267 2117
imp 2032 2118
imp 2031 2119
imp 1989 2120
imp 545 2121
imp 1655 2122
imp 1974 2123
all 2124
all 2125
* 1071 578
= 2127 0
* 576 576
+ 2129 1975
* 578 1821
* 1071 1828
+ 2131 2132
+ 2130 2133
+ 2134 0
* 589 576
+ 2136 1818
* 1071 1821
* 578 1828
+ 2138 2139
+ 2137 2140
+ 2141 51
= 2135 2142
+ 51 576
s 2144
+ 2145 1
= 2146 578
imp 2147 89
all 2148
imp 2149 89
* 826 272
+ 2007 2151
+ 327 2152
+ 2153 0
* 826 270
+ 2155 2003
+ 334 2156
+ 2157 51
= 2154 2158
+ 828 1848
+ 2160 1
= 2161 224
imp 2162 89
all 2163
imp 2164 89
imp 437 2165
imp 2159 2166
imp 267 2167
imp 324 2168
all 2169
all 2170
all 2171
all 2172
imp 2173 89
imp 1504 2174
imp 2175 89
imp 2176 89
imp 2150 2177
imp 2178 89
* 112 1848
+ 2180 2059
* 826 1915
* 828 1919
+ 2182 2183
+ 2181 2184
+ 2185 240
* 17 1848
+ 2187 2052
* 828 1915
* 826 1919
+ 2189 2190
+ 2188 2191
+ 2192 238
= 2186 2193
* 5 1848
+ 2195 2071
+ 1900 2196
+ 2197 127
* 1 1848
+ 2199 2067
+ 1907 2200
+ 2201 222
= 2198 2202
imp 2203 89
imp 430 2204
imp 2205 89
imp 2206 89
imp 2194 2207
imp 2208 89
imp 2209 89
imp 547 2210
imp 2211 89
imp 2212 89
imp 621 2213
imp 2214 89
imp 2215 89
imp 195 2216
imp 2217 89
imp 2218 89
imp 615 2219
imp 2220 89
imp 2221 89
imp 2159 2222
imp 2223 89
imp 2224 89
imp 267 2225
imp 2226 89
imp 2227 89
imp 324 2228
imp 2229 89
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
all 2234
imp 2235 89
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
imp 367 2242
imp 437 2243
imp 1527 2244
imp 267 2245
imp 324 2246
imp 2179 2247
imp 2143 2248
imp 1653 2249
imp 1819 2250
imp 2128 2251
all 2252
all 2253
all 2254
* 1683 1071
= 2256 0
* 589 127
= 2258 0
* 578 578
+ 2260 2129
+ 1975 552
* 1071 2262
+ 1301 2258
* 1683 2264
+ 2263 2265
+ 2261 2266
+ 2267 0
* 576 578
+ 2269 1973
* 1683 2262
* 1071 2264
+ 2271 2272
+ 2270 2273
+ 2274 51
= 2268 2275
+ 51 578
s 2277
+ 2278 1
= 2279 1071
imp 2280 89
all 2281
imp 2282 89
= 439 576
imp 2284 89
all 2285
imp 2286 89
* 822 272
+ 2155 2288
+ 327 2289
+ 2290 0
* 822 270
+ 2292 2151
+ 334 2293
+ 2294 51
= 2291 2295
+ 826 828
+ 2297 1
= 2298 224
imp 2299 89
all 2300
imp 2301 89
imp 437 2302
imp 2296 2303
imp 267 2304
imp 324 2305
all 2306
all 2307
all 2308
all 2309
imp 2310 89
imp 2287 2311
imp 2312 89
imp 2313 89
imp 2283 2314
imp 2315 89
* 112 828
+ 2317 2187
+ 2067 627
* 822 2319
+ 2071 631
* 826 2321
+ 2320 2322
+ 2318 2323
+ 2324 240
* 17 828
+ 2326 2180
* 826 2319
* 822 2321
+ 2328 2329
+ 2327 2330
+ 2331 238
= 2325 2332
+ 2052 647
* 5 828
+ 2335 2199
+ 2334 2336
+ 2337 127
+ 2059 655
* 1 828
+ 2340 2195
+ 2339 2341
+ 2342 222
= 2338 2343
imp 2344 89
imp 430 2345
imp 2346 89
imp 2347 89
imp 2333 2348
imp 2349 89
imp 2350 89
imp 547 2351
imp 2352 89
imp 2353 89
imp 621 2354
imp 2355 89
imp 2356 89
imp 195 2357
imp 2358 89
imp 2359 89
imp 615 2360
imp 2361 89
imp 2362 89
imp 2296 2363
imp 2364 89
imp 2365 89
imp 267 2366
imp 2367 89
imp 2368 89
imp 324 2369
imp 2370 89
imp 2371 89
all 2372
imp 2373 89
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 367 2383
imp 437 2384
imp 1692 2385
imp 267 2386
imp 324 2387
imp 2316 2388
imp 2276 2389
imp 2259 2390
imp 1974 2391
imp 2257 2392
all 2393
all 2394
all 2395
all 2396
* 1848 1683
= 2398 0
* 1071 1071
+ 2400 2260
* 1683 553
* 1848 556
+ 2402 2403
+ 2401 2404
+ 2405 0
* 578 1071
+ 2407 2127
* 1848 553
* 1683 556
+ 2409 2410
+ 2408 2411
+ 2412 51
= 2406 2413
+ 51 1071
s 2415
+ 2416 1
= 2417 1683
imp 2418 89
all 2419
imp 2420 89
* 820 272
+ 2292 2422
+ 327 2423
+ 2424 0
* 820 270
+ 2426 2288
+ 334 2427
+ 2428 51
= 2425 2429
+ 822 826
+ 2431 1
= 2432 224
imp 2433 89
all 2434
imp 2435 89
imp 437 2436
imp 2430 2437
imp 267 2438
imp 324 2439
all 2440
all 2441
all 2442
all 2443
imp 2444 89
imp 443 2445
imp 2446 89
imp 2447 89
imp 2421 2448
imp 2449 89
* 112 826
+ 2451 2326
* 820 628
* 822 632
+ 2453 2454
+ 2452 2455
+ 2456 240
* 17 826
+ 2458 2317
* 822 628
* 820 632
+ 2460 2461
+ 2459 2462
+ 2463 238
= 2457 2464
* 5 826
+ 2466 2340
+ 648 2467
+ 2468 127
* 1 826
+ 2470 2335
+ 656 2471
+ 2472 222
= 2469 2473
imp 2474 89
imp 430 2475
imp 2476 89
imp 2477 89
imp 2465 2478
imp 2479 89
imp 2480 89
imp 547 2481
imp 2482 89
imp 2483 89
imp 621 2484
imp 2485 89
imp 2486 89
imp 195 2487
imp 2488 89
imp 2489 89
imp 615 2490
imp 2491 89
imp 2492 89
imp 2430 2493
imp 2494 89
imp 2495 89
imp 267 2496
imp 2497 89
imp 2498 89
imp 324 2499
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 367 2513
imp 437 2514
imp 1857 2515
imp 267 2516
imp 324 2517
imp 2450 2518
imp 2414 2519
imp 430 2520
imp 2128 2521
imp 2399 2522
all 2523
all 2524
all 2525
all 2526
all 2527
* 828 1848
= 2529 0
* 1683 240
= 2531 0
* 1683 1683
+ 2533 549
* 828 556
+ 2409 2535
+ 2534 2536
+ 2537 0
* 240 1683
+ 2539 2531
* 828 553
+ 2541 2403
+ 2540 2542
+ 2543 51
= 2538 2544
= 571 1848
imp 2546 89
all 2547
imp 2548 89
* 832 272
+ 2426 2550
+ 327 2551
+ 2552 0
* 832 270
+ 2554 2422
+ 334 2555
+ 2556 51
= 2553 2557
+ 820 589
+ 2559 1
= 2560 224
imp 2561 89
all 2562
imp 2563 89
imp 437 2564
imp 2558 2565
imp 267 2566
imp 324 2567
all 2568
all 2569
all 2570
all 2571
imp 2572 89
imp 443 2573
imp 2574 89
imp 2575 89
imp 2549 2576
imp 2577 89
* 112 822
+ 2579 624
* 832 628
+ 2581 2461
+ 2580 2582
+ 2583 240
* 17 822
+ 2585 638
* 832 632
+ 2453 2587
+ 2586 2588
+ 2589 238
= 2584 2590
* 5 822
+ 2592 650
+ 648 2593
+ 2594 127
* 1 822
+ 2596 658
+ 656 2597
+ 2598 222
= 2595 2599
imp 2600 89
imp 430 2601
imp 2602 89
imp 2603 89
imp 2591 2604
imp 2605 89
imp 2606 89
imp 547 2607
imp 2608 89
imp 2609 89
imp 621 2610
imp 2611 89
imp 2612 89
imp 195 2613
imp 2614 89
imp 2615 89
imp 615 2616
imp 2617 89
imp 2618 89
imp 2558 2619
imp 2620 89
imp 2621 89
imp 267 2622
imp 2623 89
imp 2624 89
imp 324 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
imp 367 2639
imp 437 2640
imp 2011 2641
imp 267 2642
imp 324 2643
imp 2578 2644
imp 2545 2645
imp 430 2646
imp 2532 2647
imp 2530 2648
all 2649
all 2650
all 2651
all 2652
all 2653
all 2654
* 826 828
= 2656 0
* 826 556
+ 2541 2658
+ 550 2659
+ 2660 0
* 826 553
+ 2662 2535
+ 562 2663
+ 2664 51
= 2661 2665
* 825 272
+ 2554 2667
+ 327 2668
+ 2669 0
* 825 270
+ 2671 2550
+ 334 2672
+ 2673 51
= 2670 2674
imp 2675 596
imp 267 2676
imp 324 2677
all 2678
all 2679
all 2680
all 2681
imp 2682 89
imp 443 2683
imp 2684 89
imp 2685 89
imp 575 2686
imp 2687 89
* 825 628
+ 2689 2587
+ 625 2690
+ 2691 240
* 825 632
+ 2581 2693
+ 639 2694
+ 2695 238
= 2692 2696
imp 2697 666
imp 2698 89
imp 2699 89
imp 547 2700
imp 2701 89
imp 2702 89
imp 621 2703
imp 2704 89
imp 2705 89
imp 195 2706
imp 2707 89
imp 2708 89
imp 615 2709
imp 2710 89
imp 2711 89
imp 2675 2712
imp 2713 89
imp 2714 89
imp 267 2715
imp 2716 89
imp 2717 89
imp 324 2718
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
all 2730
imp 2731 89
imp 367 2732
imp 437 2733
imp 2159 2734
imp 267 2735
imp 324 2736
imp 2688 2737
imp 2666 2738
imp 430 2739
imp 547 2740
imp 2657 2741
all 2742
all 2743
all 2744
all 2745
all 2746
all 2747
all 2748
* 822 455
= 2750 0
* 822 556
+ 554 2752
+ 550 2753
+ 2754 0
* 822 553
+ 2756 564
+ 562 2757
+ 2758 51
= 2755 2759
* 971 272
+ 577 2761
+ 327 2762
+ 2763 0
* 971 270
+ 2765 584
+ 334 2766
+ 2767 51
= 2764 2768
imp 2769 596
imp 267 2770
imp 324 2771
all 2772
all 2773
all 2774
all 2775
imp 2776 89
imp 443 2777
imp 2778 89
imp 2779 89
imp 575 2780
imp 2781 89
+ 456 2288
+ 327 2783
+ 2784 0
+ 2292 463
+ 334 2786
+ 2787 51
= 2785 2788
* 971 628
+ 2790 633
+ 625 2791
+ 2792 240
* 971 632
+ 640 2794
+ 639 2795
+ 2796 238
= 2793 2797
imp 2798 666
imp 2799 89
imp 2800 89
imp 547 2801
imp 2802 89
imp 2803 89
imp 621 2804
imp 2805 89
imp 2806 89
imp 195 2807
imp 2808 89
imp 2809 89
imp 615 2810
imp 2811 89
imp 2812 89
imp 2769 2813
imp 2814 89
imp 2815 89
imp 267 2816
imp 2817 89
imp 2818 89
imp 324 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
imp 367 2833
imp 437 2834
imp 2789 2835
imp 267 2836
imp 324 2837
imp 2782 2838
imp 2760 2839
imp 430 2840
imp 547 2841
imp 2751 2842
all 2843
all 2844
all 2845
all 2846
all 2847
all 2848
all 2849
all 2850
hyp
mp 721 2852 2852
spec 720 623 2853
spec 2851 457 2854
spec 2749 455 2855
spec 2655 238 2856
spec 2528 240 2857
spec 2397 222 2858
spec 2255 127 2859
spec 2126 112 2860
spec 1972 17 2861
spec 1817 5 2862
mp 1653 2863 2852
mp 1534 2864 2852
mp 1539 2865 2852
mp 1651 2866 2852
mp 1633 2867 2852
mp 1600 2868 2852
mp 1599 2869 2852
mp 1598 2870 2852
mp 1518 2871 2852
mp 1511 2872 2852
= 8 805
imp 2874 89
all 2875
imp 2876 89
* 1528 1528
+ 2878 457
+ 2879 807
* 2880 2880
+ 2881 2879
s 2882
+ 2883 1
* 610 5
s 2885
= 2884 2886
imp 2887 89
all 2888
imp 2889 89
* 1 2886
+ 2891 2882
= 17 2892
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
imp 2890 2897
imp 2898 89
= 611 240
imp 2900 89
all 2901
imp 2902 89
* 1076 989
* 1078 994
+ 2904 2905
+ 1105 2906
+ 2907 17
* 1078 989
* 1076 994
+ 2909 2910
+ 1113 2911
+ 2912 112
= 2908 2913
+ 970 1084
+ 2915 1
+ 980 1089
+ 2917 5
= 2916 2918
imp 2919 89
imp 267 2920
imp 2921 89
imp 2922 89
imp 2914 2923
imp 2924 89
imp 2925 89
imp 324 2926
imp 2927 89
imp 2928 89
imp 819 2929
imp 2930 89
imp 2931 89
imp 813 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
imp 2955 89
all 2956
imp 2957 89
imp 804 2958
imp 788 2959
imp 2903 2960
all 2961
all 2962
all 2963
imp 2964 89
imp 2899 2965
imp 2966 89
imp 2967 89
imp 748 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
imp 2877 2977
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
= 8 468
imp 2983 89
all 2984
imp 2985 89
= 1250 2886
imp 2987 89
all 2988
imp 2989 89
+ 2891 1248
= 17 2991
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
imp 2990 2996
imp 2997 89
+ 1095 1111
+ 1088 993
* 1086 3000
+ 1083 988
* 1076 3002
+ 3001 3003
+ 2999 3004
+ 3005 17
+ 1079 1103
* 1076 3000
* 1086 3002
+ 3008 3009
+ 3007 3010
+ 3011 112
= 3006 3012
+ 1112 979
+ 1115 1087
+ 3014 3015
+ 3016 1
+ 1104 969
+ 1107 1082
+ 3018 3019
+ 3020 5
= 3017 3021
imp 3022 89
imp 267 3023
imp 3024 89
imp 3025 89
imp 3013 3026
imp 3027 89
imp 3028 89
imp 324 3029
imp 3030 89
imp 3031 89
imp 819 3032
imp 3033 89
imp 3034 89
imp 813 3035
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
imp 3046 89
all 3047
imp 3048 89
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
imp 804 3061
imp 788 3062
imp 2903 3063
all 3064
all 3065
all 3066
imp 3067 89
imp 2998 3068
imp 3069 89
imp 3070 89
imp 748 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
imp 2986 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
= 8 1528
imp 3086 89
all 3087
imp 3088 89
* 1894 1894
+ 3090 589
+ 3091 2879
* 3092 3092
+ 3093 3091
s 3094
+ 3095 1
= 3096 2886
imp 3097 89
all 3098
imp 3099 89
+ 2891 3094
= 17 3101
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
imp 3100 3106
imp 3107 89
imp 2903 1160
all 3109
all 3110
all 3111
imp 3112 89
imp 3108 3113
imp 3114 89
imp 3115 89
imp 748 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
imp 3089 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
= 8 1241
imp 3131 89
all 3132
imp 3133 89
* 590 590
+ 3135 576
+ 3136 1243
* 3137 3137
+ 3138 3136
s 3139
+ 3140 1
= 3141 2886
imp 3142 89
all 3143
imp 3144 89
+ 2891 3139
= 17 3146
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
imp 3145 3151
imp 3152 89
* 238 1086
+ 3154 1094
v n28
* 3156 3015
* 1081 3019
+ 3157 3158
+ 3155 3159
+ 3160 17
* 240 1086
+ 3162 1077
* 1081 3015
* 3156 3019
+ 3164 3165
+ 3163 3166
+ 3167 112
= 3161 3168
* 222 1086
+ 3170 1114
+ 2999 3171
+ 3172 1
* 127 1086
+ 3174 1106
+ 3007 3175
+ 3176 5
= 3173 3177
imp 3178 89
imp 267 3179
imp 3180 89
imp 3181 89
imp 3169 3182
imp 3183 89
imp 3184 89
imp 324 3185
imp 3186 89
imp 3187 89
imp 819 3188
imp 3189 89
imp 3190 89
imp 813 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
imp 804 3217
imp 788 3218
imp 2903 3219
all 3220
all 3221
all 3222
imp 3223 89
imp 3153 3224
imp 3225 89
imp 3226 89
imp 748 3227
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
imp 3134 3236
imp 3237 89
imp 3238 89
all 3239
imp 3240 89
= 8 528
imp 3242 89
all 3243
imp 3244 89
s 812
+ 3246 1
= 3247 2886
imp 3248 89
all 3249
imp 3250 89
+ 2891 812
= 17 3252
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
imp 3251 3257
imp 3258 89
imp 3259 3224
imp 3260 89
imp 3261 89
imp 748 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
imp 3245 3271
imp 3272 89
imp 3273 89
all 3274
= 341 341
= 70 0
+ 326 269
* 1071 3278
* 1 17
+ 3280 70
* 1683 3281
+ 3279 3282
+ 1581 3283
+ 3284 0
* 1683 3278
* 1071 3281
+ 3286 3287
+ 1592 3288
+ 3289 51
= 3285 3290
= 391 222
imp 3292 89
all 3293
imp 3294 89
= 8 112
imp 3296 89
all 3297
imp 3298 89
= 224 224
= 8 241
imp 3301 89
all 3302
imp 3303 89
+ 240 127
* 3305 3305
+ 3306 240
+ 1245 3307
* 3308 3308
+ 3309 1245
s 3310
+ 3311 1
= 3312 2886
imp 3313 89
all 3314
imp 3315 89
+ 2891 3310
= 17 3317
imp 3318 89
all 3319
imp 3320 89
imp 3321 89
imp 3316 3322
imp 3323 89
* 238 1081
+ 3325 3162
v n29
* 3327 1108
* 3156 1116
+ 3328 3329
+ 3326 3330
+ 3331 17
* 240 1081
+ 3333 3154
* 3156 1108
* 3327 1116
+ 3335 3336
+ 3334 3337
+ 3338 112
= 3332 3339
* 222 1081
+ 3341 3174
+ 1080 3342
+ 3343 1
* 127 1081
+ 3345 3170
+ 1096 3346
+ 3347 5
= 3344 3348
imp 3349 89
imp 267 3350
imp 3351 89
imp 3352 89
imp 3340 3353
imp 3354 89
imp 3355 89
imp 324 3356
imp 3357 89
imp 3358 89
imp 819 3359
imp 3360 89
imp 3361 89
imp 813 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
all 3371
imp 3372 89
imp 3373 89
all 3374
imp 3375 89
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
imp 3385 89
all 3386
imp 3387 89
imp 804 3388
imp 788 3389
imp 2903 3390
all 3391
all 3392
all 3393
imp 3394 89
imp 3324 3395
imp 3396 89
imp 3397 89
imp 748 3398
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
imp 3406 89
imp 3304 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
imp 3300 3412
imp 3299 3413
imp 3295 3414
imp 3291 3415
imp 3277 3416
imp 1600 3417
+ 553 1850
+ 3419 0
+ 556 1854
+ 3421 51
= 3420 3422
= 528 528
+ 2879 809
* 3425 3425
+ 3426 2879
s 3427
+ 3428 1
= 3429 2886
imp 3430 89
all 3431
imp 3432 89
+ 2891 3427
= 17 3434
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
imp 3433 3439
imp 3440 89
* 238 3156
+ 3442 3333
v n30
* 3444 3171
* 3327 3175
+ 3445 3446
+ 3443 3447
+ 3448 17
* 240 3156
+ 3450 3325
* 3327 3171
* 3444 3175
+ 3452 3453
+ 3451 3454
+ 3455 112
= 3449 3456
* 222 3156
+ 3458 3345
+ 3155 3459
+ 3460 1
* 127 3156
+ 3462 3341
+ 3163 3463
+ 3464 5
= 3461 3465
imp 3466 89
imp 267 3467
imp 3468 89
imp 3469 89
imp 3457 3470
imp 3471 89
imp 3472 89
imp 324 3473
imp 3474 89
imp 3475 89
imp 819 3476
imp 3477 89
imp 3478 89
imp 813 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
all 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
imp 3493 89
all 3494
imp 3495 89
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
imp 3502 89
all 3503
imp 3504 89
imp 804 3505
imp 788 3506
imp 2903 3507
all 3508
all 3509
all 3510
imp 3511 89
imp 3441 3512
imp 3513 89
imp 3514 89
imp 748 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
imp 2877 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 3424 3529
imp 195 3530
imp 443 3531
imp 3423 3532
imp 267 3533
imp 430 3534
all 3535
= 305 0
+ 549 326
+ 3538 2004
+ 3539 0
* 17 240
+ 3541 305
+ 3542 2008
+ 3543 51
= 3540 3544
= 611 238
imp 3546 89
all 3547
imp 3548 89
= 245 241
+ 455 127
= 8 3551
imp 3552 89
all 3553
imp 3554 89
+ 623 240
* 3556 3556
+ 3557 623
+ 3558 809
* 3559 3559
+ 3560 3558
s 3561
+ 3562 1
= 3563 2886
imp 3564 89
all 3565
imp 3566 89
+ 2891 3561
= 17 3568
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
imp 3567 3573
imp 3574 89
* 238 3327
+ 3576 3450
v n31
* 3578 3342
* 3444 3346
+ 3579 3580
+ 3577 3581
+ 3582 17
* 240 3327
+ 3584 3442
* 3444 3342
* 3578 3346
+ 3586 3587
+ 3585 3588
+ 3589 112
= 3583 3590
* 222 3327
+ 3592 3462
+ 3326 3593
+ 3594 1
* 127 3327
+ 3596 3458
+ 3334 3597
+ 3598 5
= 3595 3599
imp 3600 89
imp 267 3601
imp 3602 89
imp 3603 89
imp 3591 3604
imp 3605 89
imp 3606 89
imp 324 3607
imp 3608 89
imp 3609 89
imp 819 3610
imp 3611 89
imp 3612 89
imp 813 3613
imp 3614 89
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
imp 804 3639
imp 788 3640
imp 2903 3641
all 3642
all 3643
all 3644
imp 3645 89
imp 3575 3646
imp 3647 89
imp 3648 89
imp 748 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
imp 3657 89
imp 3555 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
imp 3550 3663
imp 195 3664
imp 3549 3665
imp 3545 3666
imp 267 3667
imp 3537 3668
all 3669
all 3670
= 341 805
* 238 3444
+ 3673 3584
v n32
* 3675 3459
* 3578 3463
+ 3676 3677
+ 3674 3678
+ 3679 17
* 240 3444
+ 3681 3576
* 3578 3459
* 3675 3463
+ 3683 3684
+ 3682 3685
+ 3686 112
= 3680 3687
* 222 3444
+ 3689 3596
+ 3443 3690
+ 3691 1
* 127 3444
+ 3693 3592
+ 3451 3694
+ 3695 5
= 3692 3696
imp 3697 89
imp 267 3698
imp 3699 89
imp 3700 89
imp 3688 3701
imp 3702 89
imp 3703 89
imp 324 3704
imp 3705 89
imp 3706 89
imp 819 3707
imp 3708 89
imp 3709 89
imp 813 3710
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
all 3719
imp 3720 89
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
all 3725
imp 3726 89
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
imp 804 3736
imp 788 3737
imp 2903 3738
all 3739
all 3740
all 3741
imp 3742 89
imp 3259 3743
imp 3744 89
imp 3745 89
imp 748 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
imp 3245 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
imp 3672 3760
imp 195 3761
imp 615 3762
imp 2159 3763
imp 267 3764
imp 324 3765
all 3766
all 3767
all 3768
= 617 222
imp 3770 89
all 3771
imp 3772 89
= 7 240
imp 3774 89
all 3775
imp 3776 89
= 341 127
* 238 3578
+ 3779 3681
v n33
* 3781 3593
* 3675 3597
+ 3782 3783
+ 3780 3784
+ 3785 17
* 240 3578
+ 3787 3673
* 3675 3593
* 3781 3597
+ 3789 3790
+ 3788 3791
+ 3792 112
= 3786 3793
* 222 3578
+ 3795 3693
+ 3577 3796
+ 3797 1
* 127 3578
+ 3799 3689
+ 3585 3800
+ 3801 5
= 3798 3802
imp 3803 89
imp 267 3804
imp 3805 89
imp 3806 89
imp 3794 3807
imp 3808 89
imp 3809 89
imp 324 3810
imp 3811 89
imp 3812 89
imp 819 3813
imp 3814 89
imp 3815 89
imp 813 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
all 3840
imp 3841 89
imp 804 3842
imp 788 3843
imp 2903 3844
all 3845
all 3846
all 3847
imp 3848 89
imp 3259 3849
imp 3850 89
imp 3851 89
imp 748 3852
imp 3853 89
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
imp 3860 89
imp 3245 3861
imp 3862 89
imp 3863 89
all 3864
imp 3865 89
imp 3778 3866
imp 195 3867
imp 615 3868
imp 2296 3869
imp 267 3870
imp 324 3871
all 3872
all 3873
all 3874
all 3875
imp 3777 3876
spec 3877 341 2852
s 528
+ 3879 1
= 3880 5
imp 3881 89
all 3882
imp 3883 89
subst 3884 468 127 2852 2852
mp 3773 3878 3885
spec 3769 112 3886
spec 3671 17 3887
spec 3536 5 3888
spec 3418 1 3889
mp 324 3890 2852
mp 267 3891 2852
mp 1527 3892 2852
mp 615 3893 2852
mp 195 3894 2852
refl 341
law 3896
mp 3276 3895 3897
= 8 1894
imp 3899 89
all 3900
imp 3901 89
* 1614 1614
+ 3903 578
+ 3904 3091
* 3905 3905
+ 3906 3904
s 3907
+ 3908 1
= 3909 2886
imp 3910 89
all 3911
imp 3912 89
+ 2891 3907
= 17 3914
imp 3915 89
all 3916
imp 3917 89
imp 3918 89
imp 3913 3919
imp 3920 89
imp 3921 3395
imp 3922 89
imp 3923 89
imp 748 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
imp 3932 89
imp 3902 3933
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
= 7 1241
imp 3939 89
all 3940
imp 3941 89
* 789 5
s 3943
= 3141 3944
imp 3945 89
all 3946
imp 3947 89
* 1 3944
+ 3949 3139
= 17 3950
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
imp 3948 3955
imp 3956 89
= 611 1608
imp 3958 89
all 3959
imp 3960 89
imp 3961 3219
all 3962
all 3963
all 3964
imp 3965 89
imp 3957 3966
imp 3967 89
imp 3968 89
imp 748 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
imp 3942 3978
imp 3979 89
spec 3936 184 2852
= 3880 1241
imp 3982 89
all 3983
imp 3984 89
= 7 3879
imp 3986 89
all 3987
imp 3988 89
s 241
= 160 3990
imp 3991 89
all 3992
imp 3993 89
+ 3990 1
= 3995 5
imp 3996 89
all 3997
imp 3998 89
imp 3999 177
imp 3994 4000
= 611 17
imp 4002 89
all 4003
imp 4004 89
= 611 5
imp 4006 89
all 4007
imp 4008 89
imp 108 4009
imp 4005 4010
all 4011
spec 125 184 2852
spec 4012 616 4013
spec 4001 1528 4014
spec 166 1 2852
spec 165 224 4016
mp 3245 4017 2852
mp 3989 4015 4018
mp 3985 4019 2852
mp 3942 2852 4020
* 127 578
+ 4022 1177
+ 637 658
* 1683 4024
+ 649 624
* 1071 4026
+ 4025 4027
+ 4023 4028
+ 4029 455
+ 1743 1308
* 1071 4024
* 1683 4026
+ 4032 4033
+ 4031 4034
+ 4035 457
= 4030 4036
+ 1301 638
+ 1750 1195
+ 4038 4039
+ 4040 240
+ 622 1281
+ 1760 1186
+ 4042 4043
+ 4044 238
= 4041 4045
imp 4046 89
imp 547 4047
imp 4048 89
imp 4049 89
imp 4037 4050
imp 4051 89
imp 4052 89
imp 545 4053
imp 4054 89
+ 1245 750
* 4056 4056
+ 4057 1245
s 4058
+ 4059 1
* 390 5
s 4061
= 4060 4062
imp 4063 89
all 4064
imp 4065 89
* 1 4062
+ 4067 4058
= 17 4068
imp 4069 89
all 4070
imp 4071 89
imp 4072 89
imp 4066 4073
imp 4074 89
imp 3549 3390
all 4076
all 4077
all 4078
imp 4079 89
imp 4075 4080
imp 4081 89
imp 4082 89
imp 748 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
all 4089
imp 4090 89
* 222 1071
+ 4092 4022
* 1848 1178
* 1683 1187
+ 4094 4095
+ 4093 4096
+ 4097 457
* 127 1071
* 222 578
+ 4099 4100
* 1683 1178
* 1848 1187
+ 4102 4103
+ 4101 4104
+ 4105 623
= 4098 4106
* 455 1
= 4108 0
+ 1302 1900
+ 4110 1
+ 1310 1907
+ 4112 455
= 4111 4113
imp 4114 89
imp 4109 4115
imp 4116 89
imp 4117 89
imp 4107 4118
imp 4119 89
imp 4120 89
imp 1653 4121
imp 4122 89
+ 589 112
* 4124 4124
+ 4125 589
+ 3904 4126
* 4127 4127
+ 4128 3904
s 4129
+ 4130 1
s 390
* 4132 5
s 4133
= 4131 4134
imp 4135 89
all 4136
imp 4137 89
* 1 4134
+ 4139 4129
= 17 4140
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
imp 4138 4145
imp 4146 89
= 611 947
imp 4148 89
all 4149
imp 4150 89
imp 4151 3390
all 4152
all 4153
all 4154
imp 4155 89
imp 4147 4156
imp 4157 89
imp 4158 89
imp 748 4159
imp 4160 89
imp 4161 89
all 4162
imp 4163 89
imp 4164 89
all 4165
imp 4166 89
imp 4123 4167
imp 4091 4168
* 438 5
s 4170
= 2884 4171
imp 4172 89
all 4173
imp 4174 89
* 1 4171
+ 4176 2882
= 17 4177
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
imp 4175 4182
imp 4183 89
= 611 455
imp 4185 89
all 4186
imp 4187 89
imp 4188 3507
all 4189
all 4190
all 4191
imp 4192 89
imp 4184 4193
imp 4194 89
imp 4195 89
imp 748 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
+ 2539 4092
* 828 4023
* 1848 4031
+ 4206 4207
+ 4205 4208
+ 4209 623
* 222 1683
* 240 1071
+ 4211 4212
* 1848 4023
* 828 4031
+ 4214 4215
+ 4213 4216
+ 4217 589
= 4210 4218
* 240 578
+ 4220 1300
* 127 1683
+ 4222 1899
+ 4221 4223
+ 4224 1
+ 4100 1288
+ 2052 4099
+ 4226 4227
+ 4228 5
= 4225 4229
imp 4230 89
imp 267 4231
imp 4232 89
imp 4233 89
imp 4219 4234
imp 4235 89
imp 4236 89
imp 1655 4237
imp 4238 89
* 1693 1693
+ 4240 1071
+ 4241 752
* 4242 4242
+ 4243 4241
s 4244
+ 4245 1
s 438
* 4247 5
s 4248
= 4246 4249
imp 4250 89
all 4251
imp 4252 89
* 1 4249
+ 4254 4244
= 17 4255
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
imp 4253 4260
imp 4261 89
= 611 1842
imp 4263 89
all 4264
imp 4265 89
imp 4266 3507
all 4267
all 4268
all 4269
imp 4270 89
imp 4262 4271
imp 4272 89
imp 4273 89
imp 748 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
imp 4239 4282
imp 4204 4283
all 4284
* 1608 5
s 4286
= 1250 4287
imp 4288 89
all 4289
imp 4290 89
* 1 4287
+ 4292 1248
= 17 4293
imp 4294 89
all 4295
imp 4296 89
imp 4297 89
imp 4291 4298
imp 4299 89
= 611 457
imp 4301 89
all 4302
imp 4303 89
imp 4304 3641
all 4305
all 4306
all 4307
imp 4308 89
imp 4300 4309
imp 4310 89
imp 4311 89
imp 748 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
imp 4317 89
all 4318
imp 4319 89
* 576 17
= 4321 0
* 238 1848
+ 4323 2539
* 826 4093
* 828 4101
+ 4325 4326
+ 4324 4327
+ 4328 17
* 240 1848
* 238 1683
+ 4330 4331
* 828 4093
* 826 4101
+ 4333 4334
+ 4332 4335
+ 4336 576
= 4329 4337
* 238 1071
+ 4339 4220
* 222 1848
+ 4341 4222
+ 4340 4342
+ 4343 1
* 238 578
+ 4212 4345
* 127 1848
+ 4347 4211
+ 4346 4348
+ 4349 5
= 4344 4350
imp 4351 89
imp 267 4352
imp 4353 89
imp 4354 89
imp 4338 4355
imp 4356 89
imp 4357 89
imp 4322 4358
imp 4359 89
+ 1683 222
* 4361 4361
+ 4362 1683
+ 4363 752
* 4364 4364
+ 4365 4363
s 4366
+ 4367 1
s 1608
* 4369 5
s 4370
= 4368 4371
imp 4372 89
all 4373
imp 4374 89
* 1 4371
+ 4376 4366
= 17 4377
imp 4378 89
all 4379
imp 4380 89
imp 4381 89
imp 4375 4382
imp 4383 89
= 611 1997
imp 4385 89
all 4386
imp 4387 89
imp 4388 3641
all 4389
all 4390
all 4391
imp 4392 89
imp 4384 4393
imp 4394 89
imp 4395 89
imp 748 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
imp 4360 4404
imp 4320 4405
all 4406
all 4407
= 3096 1378
imp 4409 89
all 4410
imp 4411 89
+ 1383 3094
= 17 4413
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
imp 4412 4418
imp 4419 89
imp 1395 3738
all 4421
all 4422
all 4423
imp 4424 89
imp 4420 4425
imp 4426 89
imp 4427 89
imp 748 4428
imp 4429 89
imp 4430 89
all 4431
imp 4432 89
imp 4433 89
all 4434
imp 4435 89
* 455 828
+ 4437 4323
* 822 4205
* 826 4213
+ 4439 4440
+ 4438 4441
+ 4442 17
* 455 1848
+ 858 4444
* 826 4205
* 822 4213
+ 4446 4447
+ 4445 4448
+ 4449 112
= 4443 4450
* 455 1683
+ 4452 4339
+ 850 4341
+ 4453 4454
+ 4455 1
* 455 1071
+ 4331 4457
+ 834 4330
+ 4458 4459
+ 4460 5
= 4456 4461
imp 4462 89
imp 267 4463
imp 4464 89
imp 4465 89
imp 4451 4466
imp 4467 89
imp 4468 89
imp 324 4469
imp 4470 89
imp 968 3738
all 4472
all 4473
all 4474
imp 4475 89
imp 963 4476
imp 4477 89
imp 4478 89
imp 748 4479
imp 4480 89
imp 4481 89
all 4482
imp 4483 89
imp 4484 89
all 4485
imp 4486 89
imp 4471 4487
imp 4436 4488
all 4489
all 4490
all 4491
+ 623 238
* 4493 4493
+ 4494 623
+ 3136 4495
* 4496 4496
+ 4497 3136
s 4498
+ 4499 1
* 1842 5
s 4501
= 4500 4502
imp 4503 89
all 4504
imp 4505 89
* 1 4502
+ 4507 4498
= 17 4508
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
imp 4506 4513
imp 4514 89
= 611 589
imp 4516 89
all 4517
imp 4518 89
imp 4519 3844
all 4520
all 4521
all 4522
imp 4523 89
imp 4515 4524
imp 4525 89
imp 4526 89
imp 748 4527
imp 4528 89
imp 4529 89
all 4530
imp 4531 89
imp 4532 89
all 4533
imp 4534 89
* 457 826
+ 4536 4437
+ 4323 4222
* 820 4538
+ 4347 4331
* 822 4540
+ 4539 4541
+ 4537 4542
+ 4543 17
* 455 826
* 457 828
+ 4545 4546
* 822 4538
* 820 4540
+ 4548 4549
+ 4547 4550
+ 4551 112
= 4544 4552
* 457 1848
+ 4554 4452
+ 849 829
+ 4555 4556
+ 4557 1
* 457 1683
+ 4444 4559
+ 833 858
+ 4560 4561
+ 4562 5
= 4558 4563
imp 4564 89
imp 267 4565
imp 4566 89
imp 4567 89
imp 4553 4568
imp 4569 89
imp 4570 89
imp 324 4571
imp 4572 89
s 1842
* 4574 5
s 4575
= 757 4576
imp 4577 89
all 4578
imp 4579 89
* 1 4576
+ 4581 755
= 17 4582
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
imp 4580 4587
imp 4588 89
= 611 1055
imp 4590 89
all 4591
imp 4592 89
imp 4593 3844
all 4594
all 4595
all 4596
imp 4597 89
imp 4589 4598
imp 4599 89
imp 4600 89
imp 748 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 4573 4609
imp 4535 4610
all 4611
all 4612
all 4613
all 4614
+ 3904 1245
* 4616 4616
+ 4617 3904
s 4618
+ 4619 1
* 1997 5
s 4621
= 4620 4622
imp 4623 89
all 4624
imp 4625 89
* 1 4622
+ 4627 4618
= 17 4628
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
imp 4626 4633
imp 4634 89
= 611 576
imp 4636 89
all 4637
imp 4638 89
* 238 3675
+ 4640 3787
v n34
* 4642 3690
* 3781 3694
+ 4643 4644
+ 4641 4645
+ 4646 17
* 240 3675
+ 4648 3779
* 3781 3690
* 4642 3694
+ 4650 4651
+ 4649 4652
+ 4653 112
= 4647 4654
* 222 3675
+ 4656 3799
+ 3674 4657
+ 4658 1
* 127 3675
+ 4660 3795
+ 3682 4661
+ 4662 5
= 4659 4663
imp 4664 89
imp 267 4665
imp 4666 89
imp 4667 89
imp 4655 4668
imp 4669 89
imp 4670 89
imp 324 4671
imp 4672 89
imp 4673 89
imp 819 4674
imp 4675 89
imp 4676 89
imp 813 4677
imp 4678 89
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
all 4698
imp 4699 89
imp 4700 89
all 4701
imp 4702 89
imp 804 4703
imp 788 4704
imp 4639 4705
all 4706
all 4707
all 4708
imp 4709 89
imp 4635 4710
imp 4711 89
imp 4712 89
imp 748 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
all 4719
imp 4720 89
* 623 822
+ 4722 4536
+ 834 4347
* 832 4724
+ 829 4341
* 820 4726
+ 4725 4727
+ 4723 4728
+ 4729 17
* 457 822
* 623 826
+ 4731 4732
* 820 4724
* 832 4726
+ 4734 4735
+ 4733 4736
+ 4737 112
= 4730 4738
* 623 828
+ 4740 4554
+ 4741 972
+ 4742 1
* 623 1848
+ 4546 4744
+ 4745 974
+ 4746 5
= 4743 4747
imp 4748 89
imp 267 4749
imp 4750 89
imp 4751 89
imp 4739 4752
imp 4753 89
imp 4754 89
imp 324 4755
imp 4756 89
s 1997
* 4758 5
s 4759
= 757 4760
imp 4761 89
all 4762
imp 4763 89
* 1 4760
+ 4765 755
= 17 4766
imp 4767 89
all 4768
imp 4769 89
imp 4770 89
imp 4764 4771
imp 4772 89
s 576
= 611 4774
imp 4775 89
all 4776
imp 4777 89
imp 4778 4705
all 4779
all 4780
all 4781
imp 4782 89
imp 4773 4783
imp 4784 89
imp 4785 89
imp 748 4786
imp 4787 89
imp 4788 89
all 4789
imp 4790 89
imp 4791 89
all 4792
imp 4793 89
imp 4757 4794
imp 4721 4795
all 4796
all 4797
all 4798
all 4799
all 4800
+ 1071 457
* 4802 4802
+ 4803 1071
+ 4804 1245
* 4805 4805
+ 4806 4804
s 4807
+ 4808 1
* 964 5
s 4810
= 4809 4811
imp 4812 89
all 4813
imp 4814 89
* 1 4811
+ 4816 4807
= 17 4817
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
imp 4815 4822
imp 4823 89
= 611 578
imp 4825 89
all 4826
imp 4827 89
* 238 3781
+ 4829 4648
v n35
* 4831 3796
* 4642 3800
+ 4832 4833
+ 4830 4834
+ 4835 17
* 240 3781
+ 4837 4640
* 4642 3796
* 4831 3800
+ 4839 4840
+ 4838 4841
+ 4842 112
= 4836 4843
* 222 3781
+ 4845 4660
+ 3780 4846
+ 4847 1
* 127 3781
+ 4849 4656
+ 3788 4850
+ 4851 5
= 4848 4852
imp 4853 89
imp 267 4854
imp 4855 89
imp 4856 89
imp 4844 4857
imp 4858 89
imp 4859 89
imp 324 4860
imp 4861 89
imp 4862 89
imp 819 4863
imp 4864 89
imp 4865 89
imp 813 4866
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
all 4878
imp 4879 89
imp 4880 89
all 4881
imp 4882 89
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
all 4890
imp 4891 89
imp 804 4892
imp 788 4893
imp 4828 4894
all 4895
all 4896
all 4897
imp 4898 89
imp 4824 4899
imp 4900 89
imp 4901 89
imp 748 4902
imp 4903 89
imp 4904 89
all 4905
imp 4906 89
imp 4907 89
all 4908
imp 4909 89
* 589 820
+ 4911 823
+ 4912 837
+ 4913 17
* 589 822
+ 840 4915
+ 4916 845
+ 4917 112
= 4914 4918
* 589 826
+ 4920 850
+ 4921 854
+ 4922 1
* 589 828
+ 857 4924
+ 4925 862
+ 4926 5
= 4923 4927
imp 4928 89
imp 267 4929
imp 4930 89
imp 4931 89
imp 4919 4932
imp 4933 89
imp 4934 89
imp 324 4935
imp 4936 89
s 964
* 4938 5
s 4939
= 757 4940
imp 4941 89
all 4942
imp 4943 89
* 1 4940
+ 4945 755
= 17 4946
imp 4947 89
all 4948
imp 4949 89
imp 4950 89
imp 4944 4951
imp 4952 89
s 578
= 611 4954
imp 4955 89
all 4956
imp 4957 89
imp 4958 4894
all 4959
all 4960
all 4961
imp 4962 89
imp 4953 4963
imp 4964 89
imp 4965 89
imp 748 4966
imp 4967 89
imp 4968 89
all 4969
imp 4970 89
imp 4971 89
all 4972
imp 4973 89
imp 4937 4974
imp 4910 4975
all 4976
all 4977
all 4978
all 4979
all 4980
all 4981
* 238 4642
+ 4983 4837
v n36
* 4985 4657
* 4831 4661
+ 4986 4987
+ 4984 4988
+ 4989 17
* 240 4642
+ 4991 4829
* 4831 4657
* 4985 4661
+ 4993 4994
+ 4992 4995
+ 4996 112
= 4990 4997
* 222 4642
+ 4999 4849
+ 4641 5000
+ 5001 1
* 127 4642
+ 5003 4845
+ 4649 5004
+ 5005 5
= 5002 5006
imp 5007 89
imp 267 5008
imp 5009 89
imp 5010 89
imp 4998 5011
imp 5012 89
imp 5013 89
imp 324 5014
imp 5015 89
imp 5016 89
imp 819 5017
imp 5018 89
imp 5019 89
imp 813 5020
imp 5021 89
imp 5022 89
all 5023
imp 5024 89
imp 5025 89
all 5026
imp 5027 89
imp 5028 89
all 5029
imp 5030 89
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
imp 5037 89
all 5038
imp 5039 89
imp 5040 89
all 5041
imp 5042 89
imp 5043 89
all 5044
imp 5045 89
imp 804 5046
imp 788 5047
imp 1075 5048
all 5049
all 5050
all 5051
imp 5052 89
imp 1262 5053
imp 5054 89
imp 5055 89
imp 748 5056
imp 5057 89
imp 5058 89
all 5059
imp 5060 89
imp 5061 89
all 5062
imp 5063 89
imp 1343 5048
all 5065
all 5066
all 5067
imp 5068 89
imp 1338 5069
imp 5070 89
imp 5071 89
imp 748 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
imp 1006 5080
imp 5064 5081
all 5082
all 5083
all 5084
all 5085
all 5086
all 5087
all 5088
* 238 4831
+ 5090 4991
v n37
* 5092 4846
* 4985 4850
+ 5093 5094
+ 5091 5095
+ 5096 17
* 240 4831
+ 5098 4983
* 4985 4846
* 5092 4850
+ 5100 5101
+ 5099 5102
+ 5103 112
= 5097 5104
* 222 4831
+ 5106 5003
+ 4830 5107
+ 5108 1
* 127 4831
+ 5110 4999
+ 4838 5111
+ 5112 5
= 5109 5113
imp 5114 89
imp 267 5115
imp 5116 89
imp 5117 89
imp 5105 5118
imp 5119 89
imp 5120 89
imp 324 5121
imp 5122 89
imp 5123 89
imp 819 5124
imp 5125 89
imp 5126 89
imp 813 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
imp 5132 89
all 5133
imp 5134 89
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
all 5139
imp 5140 89
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
all 5151
imp 5152 89
imp 804 5153
imp 788 5154
imp 1075 5155
all 5156
all 5157
all 5158
imp 5159 89
imp 1262 5160
imp 5161 89
imp 5162 89
imp 748 5163
imp 5164 89
imp 5165 89
all 5166
imp 5167 89
imp 5168 89
all 5169
imp 5170 89
* 1078 854
* 971 862
+ 5172 5173
+ 3014 5174
+ 5175 17
* 971 854
* 1078 862
+ 5177 5178
+ 3018 5179
+ 5180 112
= 5176 5181
+ 824 3000
+ 5183 1
+ 842 3002
+ 5185 5
= 5184 5186
imp 5187 89
imp 267 5188
imp 5189 89
imp 5190 89
imp 5182 5191
imp 5192 89
imp 5193 89
imp 324 5194
imp 5195 89
imp 1343 5155
all 5197
all 5198
all 5199
imp 5200 89
imp 1338 5201
imp 5202 89
imp 5203 89
imp 748 5204
imp 5205 89
imp 5206 89
all 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
imp 5196 5212
imp 5171 5213
all 5214
all 5215
all 5216
all 5217
all 5218
all 5219
all 5220
all 5221
* 238 4985
+ 5223 5098
v n38
+ 4999 1083
* 5225 5226
+ 5003 1088
* 5092 5228
+ 5227 5229
+ 5224 5230
+ 5231 17
* 240 4985
+ 5233 5090
* 5092 5226
* 5225 5228
+ 5235 5236
+ 5234 5237
+ 5238 112
= 5232 5239
+ 4983 1104
* 222 4985
+ 5242 5110
+ 5241 5243
+ 5244 1
+ 4991 1112
* 127 4985
+ 5247 5106
+ 5246 5248
+ 5249 5
= 5245 5250
imp 5251 89
imp 267 5252
imp 5253 89
imp 5254 89
imp 5240 5255
imp 5256 89
imp 5257 89
imp 324 5258
imp 5259 89
imp 5260 89
imp 819 5261
imp 5262 89
imp 5263 89
imp 813 5264
imp 5265 89
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
all 5270
imp 5271 89
imp 5272 89
all 5273
imp 5274 89
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
all 5285
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
imp 804 5290
imp 788 5291
imp 1075 5292
all 5293
all 5294
all 5295
imp 5296 89
imp 1262 5297
imp 5298 89
imp 5299 89
imp 748 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
+ 988 1278
* 1076 5309
+ 993 1282
* 1078 5311
+ 5310 5312
+ 1105 5313
+ 5314 17
* 1078 5309
* 1076 5311
+ 5316 5317
+ 1113 5318
+ 5319 112
= 5315 5320
+ 969 1298
+ 5322 1084
+ 5323 1
+ 979 1306
+ 5325 1089
+ 5326 5
= 5324 5327
imp 5328 89
imp 267 5329
imp 5330 89
imp 5331 89
imp 5321 5332
imp 5333 89
imp 5334 89
imp 324 5335
imp 5336 89
imp 1343 5292
all 5338
all 5339
all 5340
imp 5341 89
imp 1338 5342
imp 5343 89
imp 5344 89
imp 748 5345
imp 5346 89
imp 5347 89
all 5348
imp 5349 89
imp 5350 89
all 5351
imp 5352 89
imp 5337 5353
imp 5308 5354
all 5355
all 5356
all 5357
all 5358
all 5359
all 5360
all 5361
all 5362
all 5363
* 238 5092
+ 5365 5233
v n39
* 5367 1084
* 5225 1089
+ 5368 5369
+ 5366 5370
+ 5371 17
* 240 5092
+ 5373 5223
* 5225 1084
* 5367 1089
+ 5375 5376
+ 5374 5377
+ 5378 112
= 5372 5379
* 222 5092
+ 5381 5247
+ 1105 5382
+ 5383 1
* 127 5092
+ 5385 5242
+ 1113 5386
+ 5387 5
= 5384 5388
imp 5389 89
imp 267 5390
imp 5391 89
imp 5392 89
imp 5380 5393
imp 5394 89
imp 5395 89
imp 324 5396
imp 5397 89
imp 5398 89
imp 819 5399
imp 5400 89
imp 5401 89
imp 813 5402
imp 5403 89
imp 5404 89
all 5405
imp 5406 89
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
all 5411
imp 5412 89
imp 5413 89
all 5414
imp 5415 89
imp 5416 89
all 5417
imp 5418 89
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
all 5423
imp 5424 89
imp 5425 89
all 5426
imp 5427 89
imp 804 5428
imp 788 5429
imp 1075 5430
all 5431
all 5432
all 5433
imp 5434 89
imp 1262 5435
imp 5436 89
imp 5437 89
imp 748 5438
imp 5439 89
imp 5440 89
all 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
* 1086 1279
* 1076 1283
+ 5447 5448
+ 2999 5449
+ 5450 17
* 1076 1279
* 1086 1283
+ 5452 5453
+ 3007 5454
+ 5455 112
= 5451 5456
+ 1299 3015
+ 5458 1
+ 1307 3019
+ 5460 5
= 5459 5461
imp 5462 89
imp 267 5463
imp 5464 89
imp 5465 89
imp 5457 5466
imp 5467 89
imp 5468 89
imp 324 5469
imp 5470 89
imp 1343 5430
all 5472
all 5473
all 5474
imp 5475 89
imp 1338 5476
imp 5477 89
imp 5478 89
imp 748 5479
imp 5480 89
imp 5481 89
all 5482
imp 5483 89
imp 5484 89
all 5485
imp 5486 89
imp 5471 5487
imp 5446 5488
all 5489
all 5490
all 5491
all 5492
all 5493
all 5494
all 5495
all 5496
all 5497
all 5498
* 238 5225
+ 5500 1079
v n40
* 5502 1084
+ 5503 5376
+ 5501 5504
+ 5505 17
* 240 5225
+ 5507 1095
* 5502 1089
+ 5368 5509
+ 5508 5510
+ 5511 112
= 5506 5512
* 222 5225
+ 5514 1107
+ 1105 5515
+ 5516 1
* 127 5225
+ 5518 1115
+ 1113 5519
+ 5520 5
= 5517 5521
imp 5522 89
imp 267 5523
imp 5524 89
imp 5525 89
imp 5513 5526
imp 5527 89
imp 5528 89
imp 324 5529
imp 5530 89
imp 5531 89
imp 819 5532
imp 5533 89
imp 5534 89
imp 813 5535
imp 5536 89
imp 5537 89
all 5538
imp 5539 89
imp 5540 89
all 5541
imp 5542 89
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
all 5547
imp 5548 89
imp 5549 89
all 5550
imp 5551 89
imp 5552 89
all 5553
imp 5554 89
imp 5555 89
all 5556
imp 5557 89
imp 5558 89
all 5559
imp 5560 89
imp 804 5561
imp 788 5562
imp 1075 5563
all 5564
all 5565
all 5566
imp 5567 89
imp 1262 5568
imp 5569 89
imp 5570 89
imp 748 5571
imp 5572 89
imp 5573 89
all 5574
imp 5575 89
imp 5576 89
all 5577
imp 5578 89
+ 1077 1275
* 1081 1279
+ 5581 5453
+ 5580 5582
+ 5583 17
+ 1094 1289
* 1081 1283
+ 5447 5586
+ 5585 5587
+ 5588 112
= 5584 5589
+ 1106 1301
+ 1299 5591
+ 5592 1
+ 1114 1309
+ 1307 5594
+ 5595 5
= 5593 5596
imp 5597 89
imp 267 5598
imp 5599 89
imp 5600 89
imp 5590 5601
imp 5602 89
imp 5603 89
imp 324 5604
imp 5605 89
imp 1343 5563
all 5607
all 5608
all 5609
imp 5610 89
imp 1338 5611
imp 5612 89
imp 5613 89
imp 748 5614
imp 5615 89
imp 5616 89
all 5617
imp 5618 89
imp 5619 89
all 5620
imp 5621 89
imp 5606 5622
imp 5579 5623
all 5624
all 5625
all 5626
all 5627
all 5628
all 5629
all 5630
all 5631
all 5632
all 5633
all 5634
v n41
* 5636 1084
+ 5637 5509
+ 1080 5638
+ 5639 17
* 5636 1089
+ 5503 5641
+ 1096 5642
+ 5643 112
= 5640 5644
imp 5645 1123
imp 5646 89
imp 5647 89
imp 324 5648
imp 5649 89
imp 5650 89
imp 819 5651
imp 5652 89
imp 5653 89
imp 813 5654
imp 5655 89
imp 5656 89
all 5657
imp 5658 89
imp 5659 89
all 5660
imp 5661 89
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
all 5672
imp 5673 89
imp 5674 89
all 5675
imp 5676 89
imp 5677 89
all 5678
imp 5679 89
imp 804 5680
imp 788 5681
imp 1075 5682
all 5683
all 5684
all 5685
imp 5686 89
imp 1262 5687
imp 5688 89
imp 5689 89
imp 748 5690
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
* 3156 1279
+ 5699 5586
+ 1276 5700
+ 5701 17
* 3156 1283
+ 5581 5703
+ 1290 5704
+ 5705 112
= 5702 5706
imp 5707 1317
imp 5708 89
imp 5709 89
imp 324 5710
imp 5711 89
imp 1343 5682
all 5713
all 5714
all 5715
imp 5716 89
imp 1338 5717
imp 5718 89
imp 5719 89
imp 748 5720
imp 5721 89
imp 5722 89
all 5723
imp 5724 89
imp 5725 89
all 5726
imp 5727 89
imp 5712 5728
imp 5698 5729
all 5730
all 5731
all 5732
all 5733
all 5734
all 5735
all 5736
all 5737
all 5738
all 5739
all 5740
all 5741
v n42
* 5743 1084
+ 5744 1090
+ 1080 5745
+ 5746 17
* 5743 1089
+ 1097 5748
+ 1096 5749
+ 5750 112
= 5747 5751
imp 5752 1123
imp 5753 89
imp 5754 89
imp 324 5755
imp 5756 89
imp 5757 89
imp 819 5758
imp 5759 89
imp 5760 89
imp 813 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
all 5773
imp 5774 89
imp 5775 89
all 5776
imp 5777 89
imp 5778 89
all 5779
imp 5780 89
imp 5781 89
all 5782
imp 5783 89
imp 5784 89
all 5785
imp 5786 89
imp 804 5787
imp 788 5788
imp 1075 5789
all 5790
all 5791
all 5792
imp 5793 89
imp 1262 5794
imp 5795 89
imp 5796 89
imp 748 5797
imp 5798 89
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
all 5803
imp 5804 89
* 3327 1279
+ 5806 1284
+ 1276 5807
+ 5808 17
* 3327 1283
+ 1291 5810
+ 1290 5811
+ 5812 112
= 5809 5813
imp 5814 1317
imp 5815 89
imp 5816 89
imp 324 5817
imp 5818 89
imp 1343 5789
all 5820
all 5821
all 5822
imp 5823 89
imp 1338 5824
imp 5825 89
imp 5826 89
imp 748 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
all 5833
imp 5834 89
imp 5819 5835
imp 5805 5836
all 5837
all 5838
all 5839
all 5840
all 5841
all 5842
all 5843
all 5844
all 5845
all 5846
all 5847
all 5848
all 5849
mp 1492 2852 2852
spec 1375 1683 5851
spec 5850 1071 5852
spec 5742 578 5853
spec 5635 576 5854
spec 5499 589 5855
spec 5364 623 5856
spec 5222 1 5857
spec 5089 127 5858
spec 4982 112 5859
spec 4801 17 5860
spec 4615 5 5861
spec 4492 457 5862
spec 4408 455 5863
spec 4285 238 5864
spec 4169 240 5865
mp 3270 5866 2852
mp 4055 5867 2852
mp 3977 4021 5868
intro 5869
mp 3980 3981 5870
intro 5871
intro 5872
mp 3270 2852 2852
intro 5874
intro 5875
mp 3272 2852 5876
intro 5877
dne 5878
mp 3270 5873 5879
intro 5880
mp 3245 2852 2852
intro 5882
intro 5883
mp 3272 2852 5884
intro 5885
dne 5886
mp 3245 5881 5887
intro 5888
mp 3273 5889 2852
mp 3938 2852 5890
intro 5891
gen 5892
mp 3275 3898 5893
intro 5894
dne 5895
intro 5896
mp 1551 2852 2852
intro 5898
intro 5899
mp 1553 2852 5900
intro 5901
dne 5902
mp 1551 5897 5903
intro 5904
mp 1532 2852 2852
intro 5906
intro 5907
mp 1553 2852 5908
intro 5909
dne 5910
mp 1532 5905 5911
intro 5912
mp 1554 2852 2852
intro 5914
intro 5915
mp 1556 2852 5916
intro 5917
dne 5918
mp 1554 5913 5919
intro 5920
mp 195 2852 2852
intro 5922
intro 5923
mp 1556 2852 5924
intro 5925
dne 5926
mp 195 5921 5927
intro 5928
mp 1557 2852 2852
intro 5930
intro 5931
mp 1559 2852 5932
intro 5933
dne 5934
mp 1557 5929 5935
intro 5936
mp 615 2852 2852
intro 5938
intro 5939
mp 1559 2852 5940
intro 5941
dne 5942
mp 615 5937 5943
intro 5944
mp 1560 2852 2852
intro 5946
intro 5947
mp 1562 2852 5948
intro 5949
dne 5950
mp 1560 5945 5951
intro 5952
mp 1527 2852 2852
intro 5954
intro 5955
mp 1562 2852 5956
intro 5957
dne 5958
mp 1527 5953 5959
intro 5960
mp 1563 2852 2852
intro 5962
intro 5963
mp 1565 2852 5964
intro 5965
dne 5966
mp 1563 5961 5967
intro 5968
mp 267 2852 2852
intro 5970
intro 5971
mp 1565 2852 5972
intro 5973
dne 5974
mp 267 5969 5975
intro 5976
mp 1566 2852 2852
intro 5978
intro 5979
mp 1568 2852 5980
intro 5981
dne 5982
mp 1566 5977 5983
intro 5984
mp 324 2852 2852
intro 5986
intro 5987
mp 1568 2852 5988
intro 5989
dne 5990
mp 324 5985 5991
intro 5992
mp 1569 5993 2852
mp 3241 2852 5994
intro 5995
gen 5996
mp 1571 2852 5997
intro 5998
dne 5999
mp 3130 2852 6000
intro 6001
gen 6002
mp 1574 2852 6003
intro 6004
dne 6005
mp 3085 2852 6006
intro 6007
gen 6008
mp 1577 2852 6009
intro 6010
dne 6011
mp 2982 2852 6012
intro 6013
gen 6014
mp 1580 2873 6015
intro 6016
dne 6017
intro 6018
= 381 222
imp 6020 89
all 6021
imp 6022 89
= 1514 380
imp 6024 89
all 6025
imp 6026 89
= 1730 380
imp 6028 89
all 6029
imp 6030 89
= 1730 5
imp 6032 89
all 6033
imp 6034 89
imp 422 6035
imp 6031 6036
= 1889 17
imp 6038 89
all 6039
imp 6040 89
= 1889 5
imp 6042 89
all 6043
imp 6044 89
imp 108 6045
imp 6041 6046
all 6047
spec 125 432 2852
spec 6048 380 6049
spec 6037 127 6050
= 432 380
= 1513 1
imp 6053 6035
spec 110 432 2852
spec 6054 380 6055
s 396
= 6057 380
= 1 127
refl 112
law 6060
subst 6059 112 0 2852 6061
s 723
= 6063 1
+ 51 51
= 1 380
= 1 6065
= 6065 1
= 6063 184
add0 51
law 6070
refl 6063
law 6072
subst 6069 723 51 6071 6073
addS 51 0
law 6075
subst 6068 6063 380 6074 6076
refl 6065
law 6078
subst 6067 6065 380 6077 6079
refl 380
law 6081
subst 6066 380 6065 6080 6082
subst 6064 380 6065 6080 6074
subst 6064 6065 380 6083 6084
subst 6058 0 112 6062 6085
mp 6052 6056 6086
mp 6027 6051 6087
= 227 222
imp 6089 89
all 6090
imp 6091 89
= 381 240
imp 6093 89
all 6094
imp 6095 89
+ 240 1
= 6097 5
imp 6098 89
all 6099
imp 6100 89
imp 6101 422
imp 6096 6102
= 381 17
imp 6104 89
all 6105
imp 6106 89
imp 108 422
imp 6107 6108
all 6109
spec 125 380 2852
spec 6110 127 6111
spec 6103 127 6112
= 51 127
imp 6114 89
= 396 222
imp 6116 89
all 6117
imp 6118 89
= 51 1
imp 6120 89
imp 6121 422
imp 513 6122
spec 201 51 2852
spec 6123 127 6124
= 396 390
imp 6126 89
all 6127
imp 6128 89
= 396 438
imp 6130 89
all 6131
imp 6132 89
= 439 5
imp 6134 89
all 6135
imp 6136 89
imp 6137 513
imp 6133 6138
imp 108 513
imp 400 6140
all 6141
spec 125 51 2852
spec 6142 610 6143
spec 6139 127 6144
= 51 610
imp 6120 513
spec 110 51 2852
spec 6147 610 6148
= 51 184
refl 51
law 6151
subst 6150 0 112 6062 6152
mp 6146 6149 6153
mp 6129 6145 6154
imp 6101 6137
imp 443 6156
= 1609 17
imp 6158 89
all 6159
imp 6160 89
= 1609 5
imp 6162 89
all 6163
imp 6164 89
imp 108 6165
imp 6161 6166
all 6167
spec 125 610 2852
spec 6168 127 6169
spec 6157 127 6170
mp 3295 6171 2852
= 127 127
= 222 1
imp 6174 6101
spec 110 127 2852
spec 6175 127 6176
refl 127
law 6178
mp 6173 6177 6179
mp 6092 6172 6180
mp 3295 6155 6181
mp 6119 6125 6182
= 224 51
= 18 0
* 113 113
* 623 6186
+ 808 6187
* 589 6186
+ 51 6189
= 6188 6190
= 1894 0
imp 6192 89
= 528 51
= 113 0
imp 6194 6195
imp 6193 6196
imp 6191 6197
imp 1713 6198
imp 430 6199
imp 1655 6200
* 589 273
+ 749 6202
* 576 273
+ 51 6204
= 6203 6205
= 590 0
imp 6207 89
= 241 51
imp 6209 207
imp 6208 6210
imp 6206 6211
imp 267 6212
imp 1539 6213
imp 1819 6214
all 6215
+ 238 17
* 6217 6217
+ 6218 6204
* 578 273
+ 51 6220
= 6219 6221
= 1614 0
imp 6223 89
= 6217 51
imp 6225 207
imp 6224 6226
imp 6222 6227
imp 267 6228
imp 2032 6229
imp 1974 6230
all 6231
all 6232
+ 342 6220
* 1071 273
+ 51 6235
= 6234 6236
= 1693 0
imp 6238 89
imp 6239 532
imp 6237 6240
imp 267 6241
imp 324 6242
imp 2128 6243
all 6244
all 6245
all 6246
* 1683 127
= 6248 0
* 1683 273
+ 51 6250
= 344 6251
+ 1683 127
= 6253 0
imp 6254 89
imp 6255 532
imp 6252 6256
imp 267 6257
imp 324 6258
imp 6249 6259
all 6260
all 6261
all 6262
all 6263
spec 542 623 2852
spec 6264 457 6265
spec 6247 127 6266
spec 6233 112 6267
spec 6216 17 6268
spec 6201 5 6269
mp 1653 6270 2852
mp 1600 6271 2852
mp 1599 6272 2852
mp 1499 6273 2852
mp 1506 6274 2852
mp 6184 6275 2852
mp 6185 2852 6276
intro 6277
dne 6278
intro 6279
= 528 1
= 1 51
subst 6282 51 127 2852 6152
add0 127
law 6284
subst 6089 0 112 6062 6285
subst 6281 127 51 6283 6286
mp 6184 6280 6287
intro 6288
mp 6115 6183 6289
mp 6023 6113 6290
mp 6092 6291 6180
mp 6023 6088 6292
mp 1518 6019 6293
intro 6294
= 396 112
imp 6296 89
all 6297
imp 6298 89
= 160 51
imp 6300 89
all 6301
imp 6302 89
= 611 51
imp 6304 89
all 6305
imp 6306 89
imp 513 4009
imp 6307 6308
= 391 17
imp 6310 89
all 6311
imp 6312 89
= 391 5
imp 6314 89
all 6315
imp 6316 89
imp 108 6317
imp 6313 6318
all 6319
spec 125 6 2852
spec 6320 51 6321
spec 6309 17 6322
= 6 51
= 159 1
imp 6325 4009
spec 110 6 2852
spec 6326 51 6327
= 184 51
= 1 17
refl 5
law 6331
subst 6330 5 0 2852 6332
subst 6329 0 5 6333 6152
mp 6324 6328 6334
mp 6303 6323 6335
= 113 112
imp 6337 89
all 6338
imp 6339 89
= 396 127
imp 6341 89
all 6342
imp 6343 89
= 128 5
imp 6345 89
all 6346
imp 6347 89
imp 6348 513
imp 6344 6349
spec 6142 17 6143
spec 6350 17 6351
imp 924 89
= 2 112
imp 6354 89
all 6355
imp 6356 89
imp 927 513
imp 97 6358
spec 201 0 2852
spec 6359 17 6360
spec 97 17 2852
mp 6357 6361 6362
= 17 0
= 341 1
add0 17
law 6366
subst 6337 0 5 6333 6367
subst 6365 17 0 2852 6368
mp 6185 2852 6369
intro 6370
refl 0
law 6372
subst 182 0 17 2852 6373
mp 6364 6371 6374
intro 6375
mp 6353 6363 6376
mp 6299 6352 6377
= 17 17
= 112 1
imp 6380 6348
spec 110 17 2852
spec 6381 17 6382
refl 17
law 6384
mp 6379 6383 6385
mp 6340 6378 6386
mp 6299 6336 6387
mp 1511 6295 6388
intro 6389
= 25 112
imp 6391 89
all 6392
imp 6393 89
= 8 127
imp 6395 89
all 6396
imp 6397 89
imp 6398 182
imp 1713 6399
spec 508 17 2852
spec 6400 5 6401
mp 1599 6402 2852
mp 6394 6403 2852
mp 371 6390 6404
intro 6405
= 292 0
imp 3777 182
imp 6407 6408
spec 378 127 2852
spec 6409 112 6410
mp 1600 6411 2852
mp 3295 6412 2852
mp 1507 6406 6413
intro 6414
= 0 1241
= 396 1894
imp 6417 89
all 6418
imp 6419 89
imp 513 927
spec 180 0 2852
spec 6421 1241 6422
= 7 576
imp 6424 89
all 6425
imp 6426 89
+ 576 5
= 396 6428
imp 6429 89
all 6430
imp 6431 89
imp 6427 6432
spec 504 623 2852
spec 6433 457 6434
mp 1504 6435 2852
mp 6420 6423 6436
= 1 1894
refl 1241
law 6439
subst 6438 1241 0 2852 6440
mp 6416 6437 6441
intro 6442
mp 1506 6415 6443
intro 6444
* 238 1
= 6446 0
+ 548 269
* 623 6448
* 1 238
+ 6450 6446
* 589 6451
+ 6449 6452
+ 1657 6453
+ 6454 0
* 589 6448
* 623 6451
+ 6456 6457
+ 1664 6458
+ 6459 51
= 6455 6460
= 7 455
imp 6462 89
all 6463
imp 6464 89
imp 6465 1707
imp 6466 89
imp 6467 89
imp 1677 6468
imp 6469 89
+ 1055 1
= 6471 576
imp 6472 89
all 6473
imp 6474 89
imp 6470 6475
imp 6461 6476
imp 6447 6477
imp 545 6478
imp 1655 6479
+ 1821 1879
+ 6481 0
+ 1828 1883
+ 6483 51
= 6482 6484
imp 367 1872
imp 6486 89
imp 6487 89
imp 1841 6488
imp 6489 89
+ 4774 1
= 6491 578
imp 6492 89
all 6493
imp 6494 89
imp 6490 6495
imp 6485 6496
imp 267 6497
imp 1653 6498
imp 1819 6499
all 6500
* 589 17
= 6502 0
+ 1975 326
+ 6504 580
+ 6505 0
+ 637 6502
+ 6507 585
+ 6508 51
= 6506 6509
= 433 576
imp 6511 89
all 6512
imp 6513 89
+ 1848 238
+ 6515 1
= 6516 224
imp 6517 89
all 6518
imp 6519 89
imp 437 6520
imp 2011 6521
imp 267 6522
imp 324 6523
all 6524
all 6525
all 6526
all 6527
imp 6528 89
imp 367 6529
imp 6530 89
imp 6531 89
imp 6514 6532
imp 6533 89
+ 4954 1
= 6535 1071
imp 6536 89
all 6537
imp 6538 89
imp 6534 6539
imp 6510 6540
imp 267 6541
imp 6503 6542
imp 1974 6543
all 6544
all 6545
imp 2159 474
imp 267 6547
imp 324 6548
all 6549
all 6550
all 6551
all 6552
imp 6553 89
imp 367 6554
imp 6555 89
imp 6556 89
imp 437 6557
imp 6558 89
+ 1339 1
= 6560 1683
imp 6561 89
all 6562
imp 6563 89
imp 6559 6564
imp 1527 6565
imp 267 6566
imp 324 6567
imp 2128 6568
all 6569
all 6570
all 6571
+ 328 1684
+ 327 6573
+ 6574 0
+ 1688 336
+ 334 6576
+ 6577 51
= 6575 6578
imp 2789 474
imp 267 6580
imp 324 6581
all 6582
all 6583
all 6584
all 6585
imp 6586 89
imp 367 6587
imp 6588 89
imp 6589 89
imp 437 6590
imp 6591 89
= 439 1848
imp 6593 89
all 6594
imp 6595 89
imp 6592 6596
imp 6579 6597
imp 267 6598
imp 324 6599
imp 6249 6600
all 6601
all 6602
all 6603
all 6604
spec 497 623 2852
spec 6605 457 6606
spec 6572 455 6607
spec 6546 238 6608
spec 6501 240 6609
spec 6480 222 6610
mp 1653 6611 2852
mp 1534 6612 2852
mp 1539 6613 2852
mp 1651 6614 2852
mp 1633 6615 2852
mp 1504 6445 6616
intro 6617
imp 1727 6191
imp 1713 6619
imp 430 6620
imp 1886 6206
imp 267 6622
imp 1539 6623
all 6624
imp 2040 6222
imp 267 6626
imp 2032 6627
all 6628
all 6629
imp 1527 6237
imp 267 6631
imp 324 6632
all 6633
all 6634
all 6635
imp 6579 6252
imp 267 6637
imp 324 6638
all 6639
all 6640
all 6641
all 6642
spec 355 623 2852
spec 6643 457 6644
spec 6636 127 6645
spec 6630 112 6646
spec 6625 17 6647
spec 6621 5 6648
mp 1600 6649 2852
mp 1599 6650 2852
mp 1598 6651 2852
mp 1499 6618 6652
intro 6653
intro 6654
intro 6655
intro 6656
intro 6657
intro 6658
intro 6659
intro 6660
intro 6661
intro 6662
intro 6663
intro 6664
intro 6665
gen 6666
gen 6667
gen 6668
gen 6669
gen 6670
gen 6671
gen 6672
gen 6673
gen 6674
gen 6675
gen 6676
intro 6677
intro 6678
intro 6679
mp 1489 2852 2852
intro 6681
intro 6682
mp 1491 2852 6683
intro 6684
dne 6685
mp 1486 2852 2852
intro 6687
intro 6688
mp 1488 6686 6689
intro 6690
dne 6691
mp 1376 2852 2852
intro 6693
intro 6694
mp 1485 6692 6695
intro 6696
dne 6697
intro 6698
mp 1493 6680 6699
intro 6700
intro 2852
mp 722 6701 6702
intro 6703
= 127 222
= 222 0
imp 6706 89
= 240 1
= 555 0
imp 183 6706
imp 6407 6710
spec 374 127 2852
spec 6711 222 6712
= 1638 1
= 1 1538
* 240 1
* 1 240
= 6716 6717
spec 66 222 2852
spec 6718 127 6719
refl 429
law 6721
subst 6715 429 555 6720 6722
subst 6714 429 0 2852 6723
mp 6709 6713 6724
mp 6707 6725 2852
= 1 222
= 1494 184
imp 6728 89
all 6729
= 273 0
imp 6731 89
spec 189 273 2852
= 0 273
= 396 1494
imp 6735 89
all 6736
imp 6737 89
spec 6421 273 6422
imp 207 89
spec 526 8 2852
mp 6740 6741 2852
mp 6738 6739 6742
= 1 1494
refl 273
law 6745
subst 6744 273 0 2852 6746
mp 6734 6743 6747
intro 6748
mp 6732 6733 6749
= 222 240
* 222 184
* 240 184
= 6752 6753
* 238 184
= 6753 6755
= 240 238
imp 6756 6757
= 6755 212
= 238 5
imp 6759 6760
all 6761
spec 220 222 2852
spec 6762 240 6763
spec 6758 1 6764
= 6716 6446
* 222 1494
+ 51 6767
* 240 1494
+ 51 6769
= 6768 6770
* 240 342
+ 1 6772
* 238 342
+ 1 6774
= 6773 6775
= 6772 6774
imp 6776 6777
* 238 751
+ 1 6779
= 6780 13
= 6779 5
imp 6781 6782
all 6783
spec 46 6767 2852
spec 6784 6769 6785
spec 6778 51 6786
+ 51 6772
= 6788 1
+ 751 6767
+ 808 6772
= 6791 1
refl 6770
law 6793
subst 6792 6770 6770 6794 2852
+ 269 6772
= 6788 6796
= 1 528
refl 224
law 6799
subst 6798 224 51 2852 6800
* 5 222
* 5 6802
* 17 222
* 5 6804
* 17 6804
+ 6805 6806
+ 6805 6807
+ 6803 6808
+ 51 6809
* 51 51
+ 6811 6767
+ 6811 6772
= 1 6813
= 6813 1
= 6788 396
= 6772 1
+ 1584 326
+ 1584 6818
+ 268 6819
* 222 6820
+ 333 325
+ 333 6822
+ 326 6823
* 240 6824
= 6825 1
* 222 268
* 222 6819
+ 6827 6828
* 240 326
* 240 6823
+ 6830 6831
= 6832 1
+ 6803 6828
* 17 3541
+ 6835 6831
+ 6835 1
= 6836 6837
= 6831 1
* 222 1584
* 222 6818
+ 6840 6841
* 240 333
* 240 6822
+ 6843 6844
= 6845 1
+ 6805 6841
* 112 240
* 17 6848
+ 6849 6844
+ 6849 1
= 6850 6851
= 6844 1
* 222 326
+ 6840 6854
* 240 325
+ 6843 6856
= 6857 1
+ 6805 6854
+ 6849 6856
= 6860 6851
= 6856 1
* 222 17
* 17 6863
* 112 308
= 6865 288
spec 6718 17 6719
refl 6864
law 6868
subst 6866 6863 6804 6867 6869
* 6804 17
* 6848 1
* 112 6716
= 6872 6873
* 291 1
* 127 59
= 6875 6876
all 6877
spec 86 17 2852
spec 6878 222 6879
spec 6874 17 6880
* 6863 17
* 308 112
= 6883 1716
refl 6882
law 6885
subst 6884 6863 6804 6867 6886
= 1 6883
* 308 1
* 240 288
= 6889 6890
* 238 5
* 6892 1
* 238 59
= 6893 6894
all 6895
spec 86 222 2852
spec 6896 17 6897
spec 6891 17 6898
subst 6888 6882 6854 6899 6886
subst 6862 6882 6871 6887 6900
subst 6862 6871 6864 6881 6901
subst 6862 6864 6806 6870 6902
refl 6859
law 6904
subst 6861 6854 6806 6903 6905
+ 1 6856
= 6857 6907
= 6843 1
* 5 6863
* 17 308
= 6911 70
refl 6910
law 6913
subst 6912 6863 6804 6867 6914
* 6802 17
* 3541 1
* 17 6716
= 6917 6918
* 148 1
* 112 59
= 6920 6921
all 6922
spec 86 5 2852
spec 6923 222 6924
spec 6919 17 6925
* 285 17
* 305 112
= 6928 1716
spec 6718 5 6719
refl 6927
law 6931
subst 6929 285 6802 6930 6932
= 1 6928
* 305 1
* 240 70
= 6935 6936
spec 6896 5 6897
spec 6937 17 6938
subst 6934 6927 6840 6939 6932
subst 6909 6927 6916 6933 6940
subst 6909 6916 6910 6926 6941
subst 6909 6910 6805 6915 6942
refl 6855
law 6944
subst 6908 6840 6805 6943 6945
subst 6858 6859 6807 6906 6946
+ 333 1
* 240 6948
+ 6843 6716
= 6949 6950
* 238 8
+ 6892 6446
= 6952 6953
all 6954
spec 74 222 2852
spec 6955 1584 6956
spec 6951 326 6957
subst 6853 6855 6807 6947 6958
refl 6847
law 6960
subst 6852 6841 6807 6959 6961
+ 1 6844
= 6845 6963
refl 6842
law 6965
subst 6964 6840 6805 6943 6966
subst 6846 6847 6808 6962 6967
spec 6951 6818 6957
subst 6839 6842 6808 6968 6969
refl 6834
law 6971
subst 6838 6828 6808 6970 6972
+ 1 6831
= 6832 6974
= 6830 1
* 5 285
* 17 305
= 6978 70
refl 6977
law 6980
subst 6979 285 6802 6930 6981
* 6802 5
spec 6919 5 6925
* 285 5
* 305 17
= 6986 3280
refl 6985
law 6988
subst 6987 285 6802 6930 6989
= 1 6986
spec 6937 5 6938
subst 6991 6985 6827 6992 6989
subst 6976 6985 6983 6990 6993
subst 6976 6983 6977 6984 6994
subst 6976 6977 6803 6982 6995
refl 6829
law 6997
subst 6975 6827 6803 6996 6998
subst 6833 6834 6809 6973 6999
+ 326 1
* 240 7001
+ 6830 6716
= 7002 7003
spec 6955 268 6956
spec 7004 6819 7005
subst 6826 6829 6809 7000 7006
= 6772 6716
= 342 1
* 259 259
+ 17 112
* 7011 7011
= 7012 1
+ 268 1584
+ 7014 6818
+ 326 333
+ 7016 1
+ 326 6948
= 7017 7018
+ 325 5
+ 7020 1
+ 325 8
= 7021 7022
all 7023
spec 23 268 2852
spec 7024 1584 7025
spec 7019 6818 7026
* 5 259
* 17 259
+ 7028 7029
* 17 7011
* 112 7011
+ 7031 7032
= 7033 1
+ 7014 7029
+ 7016 7032
= 7036 7017
= 7032 1
+ 69 326
+ 323 325
+ 1 325
= 7040 7041
= 288 1716
spec 66 17 2852
spec 7043 5 7044
refl 7039
law 7046
subst 7042 69 1584 7045 7047
* 112 25
+ 323 288
= 7049 7050
* 127 8
+ 291 286
= 7052 7053
all 7054
spec 74 17 2852
spec 7055 5 7056
spec 7051 17 7057
subst 7038 7039 6818 7048 7058
refl 7035
law 7060
subst 7037 7029 6818 7059 7061
+ 1 7032
= 7033 7063
* 17 25
+ 326 70
= 7065 7066
* 112 8
+ 148 288
= 7068 7069
all 7070
spec 74 5 2852
spec 7071 5 7072
spec 7067 17 7073
refl 7030
law 7075
subst 7064 7028 7014 7074 7076
subst 7034 7035 7015 7062 7077
* 7011 1
+ 70 288
= 7079 7080
* 135 1
+ 288 59
= 7082 7083
all 7084
spec 80 5 2852
spec 7085 17 7086
spec 7081 259 7087
subst 7013 7030 7015 7078 7088
subst 7013 7015 6820 7027 7089
* 259 18
* 7011 341
= 7092 7079
= 113 260
spec 15 17 2852
spec 7094 5 7095
refl 7091
law 7097
subst 7093 18 259 7096 7098
* 1 341
= 342 7100
refl 1494
law 7102
subst 7101 18 259 7096 7103
subst 7009 7091 7010 7099 7104
subst 7009 7010 6820 7090 7105
refl 6767
law 7107
subst 7008 1494 6820 7106 7108
subst 6817 6821 6809 7007 7109
refl 6768
law 7111
subst 6816 6767 6809 7110 7112
= 6813 6773
spec 56 51 2852
refl 6812
law 7116
subst 7114 6811 51 7115 7117
subst 6815 6768 6810 7113 7118
subst 6814 6812 6810 7119 7117
subst 6789 6810 6812 7120 7113
subst 6797 51 224 6801 7121
subst 6789 6790 6770 6795 7122
mp 6771 6787 7123
subst 6766 1494 184 2852 7124
mp 6754 6765 7125
mp 6751 2852 7126
intro 7127
gen 7128
mp 6730 6750 7129
intro 7130
dne 7131
subst 6727 127 222 7132 6179
subst 6708 127 0 6726 7133
mp 6706 2852 7134
intro 7135
dne 7136
mp 529 2852 7137
intro 7138
+ 1 222
= 7140 0
= 1 240
refl 222
law 7143
subst 7142 222 0 2852 7144
= 2 0
subst 6174 222 0 2852 2852
subst 6727 127 0 7147 6179
add0 0
law 7149
subst 7146 0 127 7148 7150
subst 7141 0 222 7145 7151
mp 529 2852 7152
intro 7153
mp 6707 7139 7154
intro 7155
dne 7156
intro 7157
mp 6705 7158 7132
mp 529 2852 7159
intro 7160
dne 7161
intro 7162
intro 7163
intro 7164
intro 7165
intro 7166
intro 7167
gen 7168
gen 7169
gen 7170
gen 7171
gen 7172
gen 7173
mp 543 6704 7174
intro 7175
spec 520 1 2852
spec 519 1 7177
spec 6359 1 6360
spec 97 1 2852
mp 97 7179 7180
subst 182 0 1 2852 6373
mp 182 2852 7182
intro 7183
mp 927 7181 7184
mp 513 7178 7185
mp 513 7186 7185
intro 7187
gen 7188
mp 527 7176 7189
intro 7190
+ 6811 1
= 7192 69
imp 7193 89
all 7194
imp 7195 89
= 396 6811
imp 7197 89
all 7198
imp 7199 89
= 7192 5
imp 7201 89
all 7202
imp 7203 89
imp 7204 513
imp 7200 7205
spec 6142 6811 6143
spec 7206 59 7207
= 51 6811
spec 6147 6811 6148
= 1 6811
refl 6811
law 7212
subst 7211 6811 51 7115 7213
mp 7209 7210 7214
mp 7200 7208 7215
= 7192 148
imp 7217 89
all 7218
imp 7219 89
imp 513 7220
imp 6299 7221
* 51 17
+ 7223 1
= 7224 291
imp 7225 89
all 7226
imp 7227 89
imp 108 7228
imp 6344 7229
all 7230
= 7224 148
imp 7232 89
all 7233
imp 7234 89
imp 108 7235
imp 6299 7236
all 7237
all 7238
spec 157 51 2852
spec 7239 5 7240
spec 7231 51 7241
spec 7222 1 7242
mp 400 7243 2852
mp 513 7244 2852
mp 7196 7216 7245
intro 7246
intro 7247
gen 7248
gen 7249
mp 521 7191 7250
intro 7251
= 396 0
imp 7253 89
all 7254
imp 7255 89
spec 172 0 2852
all 6740
imp 7258 89
spec 6142 1 6143
spec 6141 0 7260
mp 513 7261 7185
spec 110 1 2852
spec 109 0 7263
spec 205 1 2852
spec 204 0 7265
subst 108 5 0 2852 2852
mp 7259 7266 7267
mp 97 7268 7180
mp 182 7264 7269
mp 7259 7262 7270
mp 7256 7257 7271
intro 7272
dne 7273
intro 7274
imp 183 6364
imp 3277 7276
spec 374 5 2852
spec 7277 1 7278
mp 267 7279 2852
mp 183 7280 2852
mp 371 7275 7281
mp 182 2852 7282
intro 7283
mp 182 2852 2852
intro 7285
mp 183 7284 7286
intro 7287
dne 7288
intro 7289
intro 7290
gen 7291
gen 7292
mp 509 7252 7293
intro 7294
= 25 18
imp 7296 89
all 7297
imp 7298 89
imp 121 513
imp 6299 7300
spec 6142 5 6143
spec 7301 8 7302
= 396 159
imp 7304 89
all 7305
imp 7306 89
imp 177 513
imp 7307 7308
spec 6142 184 6143
spec 7309 5 7310
imp 97 417
spec 166 0 2852
spec 7312 1 7313
mp 97 7314 7180
mp 417 7311 7315
mp 367 7316 2852
mp 400 7303 7317
= 8 8
spec 7297 1 2852
refl 8
law 7321
mp 7319 7320 7322
intro 7323
mp 7299 7318 7324
intro 7325
gen 7326
gen 7327
mp 505 7295 7328
intro 7329
* 25 25
* 222 7331
+ 751 7332
* 240 7331
+ 51 7334
= 7333 7335
imp 1518 1613
imp 7336 7337
imp 3277 7338
imp 1600 7339
imp 1539 7340
* 240 273
+ 808 7342
* 238 273
+ 51 7344
= 7343 7345
imp 1734 1682
imp 7346 7347
imp 267 7348
imp 430 7349
imp 547 7350
all 7351
* 245 245
+ 7353 7344
* 455 273
+ 51 7355
= 7354 7356
= 433 238
imp 7358 89
all 7359
imp 7360 89
imp 7361 1847
imp 7357 7362
imp 267 7363
imp 3537 7364
imp 1534 7365
all 7366
all 7367
+ 342 7355
* 457 273
+ 51 7370
= 7369 7371
imp 437 2002
imp 7372 7373
imp 267 7374
imp 324 7375
imp 545 7376
all 7377
all 7378
all 7379
* 623 127
= 7381 0
* 623 273
+ 51 7383
= 344 7384
= 439 589
imp 7386 89
all 7387
imp 7388 89
imp 437 7389
imp 7385 7390
imp 267 7391
imp 324 7392
imp 7382 7393
all 7394
all 7395
all 7396
all 7397
spec 453 222 2852
spec 7398 127 7399
spec 7380 112 7400
spec 7368 17 7401
spec 7352 5 7402
spec 7341 1 7403
mp 430 7404 2852
mp 324 7405 2852
mp 267 7406 2852
mp 347 7407 2852
mp 437 7408 2852
intro 7409
* 222 3278
* 240 3281
+ 7411 7412
+ 1581 7413
+ 7414 0
* 240 3278
* 222 3281
+ 7416 7417
+ 1592 7418
+ 7419 51
= 7415 7420
imp 7421 7336
imp 3277 7422
imp 1600 7423
* 240 270
* 238 272
+ 7425 7426
+ 553 7427
+ 7428 0
* 238 270
* 240 272
+ 7430 7431
+ 556 7432
+ 7433 51
= 7429 7434
imp 7435 7346
imp 267 7436
imp 430 7437
all 7438
+ 7430 463
+ 3538 7440
+ 7441 0
+ 456 7426
+ 3542 7443
+ 7444 51
= 7442 7445
imp 7446 7357
imp 267 7447
imp 3537 7448
all 7449
all 7450
imp 467 7372
imp 267 7452
imp 324 7453
all 7454
all 7455
all 7456
* 623 272
+ 328 7458
+ 327 7459
+ 7460 0
* 623 270
+ 7462 336
+ 334 7463
+ 7464 51
= 7461 7465
imp 7466 7385
imp 267 7467
imp 324 7468
all 7469
all 7470
all 7471
all 7472
spec 355 222 2852
spec 7473 127 7474
spec 7457 112 7475
spec 7451 17 7476
spec 7439 5 7477
spec 7424 1 7478
mp 324 7479 2852
mp 267 7480 2852
mp 340 7481 2852
mp 347 7410 7482
intro 7483
mp 481 2852 2852
intro 7485
intro 7486
mp 483 2852 7487
intro 7488
dne 7489
mp 481 7484 7490
intro 7491
mp 367 2852 2852
intro 7493
intro 7494
mp 483 2852 7495
intro 7496
dne 7497
mp 367 7492 7498
intro 7499
mp 484 2852 2852
intro 7501
intro 7502
mp 486 2852 7503
intro 7504
dne 7505
mp 484 7500 7506
intro 7507
mp 437 2852 2852
intro 7509
intro 7510
mp 486 2852 7511
intro 7512
dne 7513
mp 437 7508 7514
intro 7515
mp 487 7516 2852
intro 7517
intro 7518
intro 7519
intro 7520
intro 7521
gen 7522
gen 7523
gen 7524
gen 7525
gen 7526
gen 7527
mp 498 7330 7528
intro 7529
= 381 224
imp 7531 89
all 7532
imp 7533 89
= 127 0
= 7 238
imp 7536 89
all 7537
imp 7538 89
subst 6727 127 0 2852 6179
= 0 222
imp 7541 89
= 2 240
imp 7543 89
all 7544
imp 7545 89
spec 6359 222 6360
spec 97 222 2852
mp 7546 7547 7548
subst 182 0 222 2852 6373
mp 6706 2852 7550
intro 7551
mp 7542 7549 7552
subst 7539 0 127 7540 7553
intro 7554
mp 7535 7555 6726
intro 7556
= 344 51
= 381 51
imp 7559 89
all 7560
imp 7561 89
spec 172 51 2852
+ 751 1
= 7564 51
imp 7565 89
all 7566
imp 7567 89
= 381 751
imp 7569 89
all 7570
imp 7571 89
= 381 808
imp 7573 89
all 7574
imp 7575 89
+ 808 1
= 7577 5
imp 7578 89
all 7579
imp 7580 89
imp 7581 422
imp 7576 7582
spec 6110 342 6111
spec 7583 51 7584
spec 427 341 2852
mp 7534 7586 2852
mp 7572 7585 7587
= 7564 751
imp 7589 89
all 7590
imp 7591 89
= 7577 808
imp 7593 89
all 7594
imp 7595 89
imp 7581 7581
imp 7596 7597
+ 749 1
= 7599 17
imp 7600 89
all 7601
imp 7602 89
= 7599 5
imp 7604 89
all 7605
imp 7606 89
imp 108 7607
imp 7603 7608
all 7609
spec 125 342 2852
spec 7610 342 7611
spec 7598 51 7612
= 342 342
= 751 1
imp 7615 7581
spec 110 342 2852
spec 7616 342 7617
refl 342
law 7619
mp 7614 7618 7620
mp 7592 7613 7621
+ 6790 1
= 7623 51
imp 7624 89
all 7625
imp 7626 89
= 7564 6790
imp 7628 89
all 7629
imp 7630 89
= 7577 6791
imp 7632 89
all 7633
imp 7634 89
+ 6791 1
= 7636 5
imp 7637 89
all 7638
imp 7639 89
imp 7640 7581
imp 7635 7641
spec 7610 344 7611
spec 7642 51 7643
= 344 344
spec 7629 343 2852
refl 344
law 7647
mp 7645 7646 7648
intro 7649
mp 7631 7644 7650
= 6790 1
imp 7652 7640
spec 110 344 2852
spec 7653 51 7654
mp 7558 7655 2852
mp 7627 7651 7656
mp 7568 7622 7657
mp 7568 7588 7658
mp 7562 7563 7659
intro 7660
dne 7661
intro 7662
* 1 1494
+ 51 7664
= 7665 51
* 0 1494
+ 51 7667
= 7668 1
= 7668 396
* 0 273
= 7667 1
+ 64 268
+ 64 7673
+ 269 7674
* 0 7675
spec 49 7675 2852
= 7667 48
= 1494 1
* 13 13
= 7010 1
+ 269 64
+ 7682 7673
+ 7014 1
+ 1584 1
+ 268 7685
= 7684 7686
+ 326 5
+ 7688 1
+ 326 8
= 7689 7690
all 7691
spec 23 269 2852
spec 7692 64 7693
spec 7687 7673 7694
* 1 13
* 5 13
+ 7696 7697
= 7030 1
+ 7682 7697
= 7035 7684
= 7029 1
+ 59 268
+ 1 326
= 7039 7704
= 70 3280
spec 66 5 2852
spec 7706 1 7707
refl 7703
law 7709
subst 7705 59 64 7708 7710
spec 7071 1 7072
spec 72 5 7712
subst 7702 7703 7673 7711 7713
refl 7700
law 7715
subst 7701 7697 7673 7714 7716
+ 1 7029
= 7030 7718
* 5 8
+ 268 59
= 7720 7721
spec 74 1 2852
spec 73 1 7723
spec 7722 5 7724
refl 7698
law 7726
subst 7719 7696 7682 7725 7727
subst 7699 7700 7683 7717 7728
* 259 1
+ 59 70
= 7730 7731
spec 80 1 2852
spec 79 5 7733
spec 7732 13 7734
subst 7681 7698 7683 7729 7735
subst 7681 7683 7675 7695 7736
* 13 8
= 7091 7730
= 25 42
spec 15 5 2852
spec 7740 1 7741
refl 7738
law 7743
subst 7739 8 13 7742 7744
* 1 18
= 1494 7746
subst 7747 8 13 7742 6746
subst 7679 7738 7680 7745 7748
subst 7679 7680 7675 7737 7749
refl 7671
law 7751
subst 7678 273 7675 7750 7752
subst 7672 7676 0 7677 7753
+ 51 7671
refl 7755
law 7756
subst 7670 7671 0 7754 7757
subst 7669 723 51 6071 7758
subst 7666 0 222 7145 7759
subst 7652 346 51 7760 2852
mp 7558 7663 7761
intro 7762
mp 6707 7557 7763
intro 7764
= 286 0
= 359 222
imp 7767 89
all 7768
imp 7769 89
= 381 246
imp 7771 89
all 7772
imp 7773 89
imp 7770 7774
imp 7766 7775
spec 388 112 2852
spec 7776 17 7777
mp 324 7778 2852
mp 437 7779 2852
mp 7534 7765 7780
intro 7781
intro 7782
intro 7783
intro 7784
intro 7785
gen 7786
gen 7787
gen 7788
gen 7789
gen 7790
gen 7791
mp 454 7530 7792
intro 7793
s 6811
+ 7795 1
= 7796 268
imp 7797 89
all 7798
imp 7799 89
= 381 7795
imp 7801 89
all 7802
imp 7803 89
= 7796 5
imp 7805 89
all 7806
imp 7807 89
imp 7808 422
imp 7804 7809
spec 6110 7795 6111
spec 7810 269 7811
= 380 7795
= 380 1
imp 7814 422
spec 110 380 2852
spec 7815 7795 7816
= 1 7795
= 7795 1
= 7795 184
refl 7795
law 7821
subst 7820 6811 51 7115 7822
subst 7819 380 6065 6080 7823
subst 7818 7795 6065 7824 7822
subst 7814 6065 7795 7825 6080
mp 7813 7817 7826
mp 7804 7812 7827
+ 268 1
= 7829 268
imp 7830 89
all 7831
imp 7832 89
= 7796 326
imp 7834 89
all 7835
imp 7836 89
= 7001 5
imp 7838 89
all 7839
imp 7840 89
imp 7841 7808
imp 7837 7842
= 7796 17
imp 7844 89
all 7845
imp 7846 89
imp 108 7808
imp 7847 7848
all 7849
spec 125 7795 2852
spec 7850 269 7851
spec 7843 269 7852
= 396 51
imp 7854 89
all 7855
imp 7856 89
= 7796 69
imp 7858 89
all 7859
imp 7860 89
imp 513 7861
imp 7857 7862
imp 6107 7863
= 381 112
imp 7865 89
all 7866
imp 7867 89
s 7223
+ 7869 1
= 7870 148
imp 7871 89
all 7872
imp 7873 89
imp 108 7874
imp 400 7875
imp 7868 7876
all 7877
all 7878
spec 412 51 2852
spec 7879 1 7880
spec 7878 51 7881
spec 7864 1 7882
mp 422 7883 2852
spec 417 0 2852
mp 7857 7884 7885
= 396 380
imp 7887 89
all 7888
imp 7889 89
imp 422 513
imp 7890 7891
spec 6142 380 6143
spec 7892 1 7893
spec 102 51 2852
mp 7890 7894 7895
mp 422 7896 2852
mp 513 7886 7897
mp 7800 7853 7898
= 269 269
= 268 1
imp 7901 7841
spec 110 269 2852
spec 7902 269 7903
refl 269
law 7905
mp 7900 7904 7906
mp 7833 7899 7907
mp 7800 7828 7908
intro 7909
gen 7910
mp 428 7794 7911
intro 7912
gen 7315
mp 418 7913 7914
intro 7915
* 390 17
+ 7917 1
= 7918 148
imp 7919 89
all 7920
imp 7921 89
= 402 7917
imp 7923 89
all 7924
imp 7925 89
* 222 112
s 7927
+ 7928 1
* 438 112
= 7929 7930
imp 7931 89
all 7932
imp 7933 89
+ 7930 1
= 7935 5
imp 7936 89
all 7937
imp 7938 89
= 7929 5
imp 7940 89
all 7941
imp 7942 89
imp 7939 7943
imp 7934 7944
* 240 127
s 7946
+ 7947 1
= 7948 17
imp 7949 89
all 7950
imp 7951 89
= 7948 5
imp 7953 89
all 7954
imp 7955 89
imp 108 7956
imp 7952 7957
all 7958
s 148
spec 125 7960 2852
spec 7959 2885 7961
spec 7945 70 7962
+ 146 51
+ 7964 1
= 7965 7917
imp 7966 89
all 7967
imp 7968 89
= 402 7964
imp 7970 89
all 7971
imp 7972 89
+ 7927 51
= 7929 7974
imp 7975 89
all 7976
imp 7977 89
+ 7974 1
= 7979 5
imp 7980 89
all 7981
imp 7982 89
imp 7983 7943
imp 7978 7984
+ 148 51
spec 7959 7986 7961
spec 7985 2885 7987
= 7960 7986
= 401 1
imp 7990 7943
spec 110 7960 2852
spec 7991 7986 7992
* 5 112
+ 51 7994
= 1 7964
= 7964 1
+ 7994 51
* 17 127
+ 7999 1
+ 1 7999
= 8000 8001
spec 15 7994 2852
spec 8002 51 8003
+ 1 51
= 7964 8005
* 1 127
= 286 8007
spec 66 112 2852
spec 8008 5 8009
refl 7986
law 8011
subst 8006 148 7994 8010 8012
subst 7997 7998 7995 8004 8013
subst 7996 7986 7995 8014 8012
s 7994
+ 7999 51
= 1 8017
= 8017 1
+ 7994 0
s 8020
+ 7999 0
s 8022
= 8023 184
add0 7994
law 8025
refl 8021
law 8027
subst 8024 8020 7994 8026 8028
addS 7994 0
law 8030
subst 8019 8021 8016 8029 8031
refl 7998
law 8033
subst 8018 7998 8016 8032 8034
= 401 184
refl 7960
law 8037
subst 8036 148 7994 8010 8038
subst 7990 8016 7998 8035 8039
subst 7990 7998 7995 8004 8040
subst 7990 7995 7986 8015 8041
mp 7989 7993 8042
mp 7973 7988 8043
+ 146 17
+ 8045 1
= 8046 7917
imp 8047 89
all 8048
imp 8049 89
= 7965 8045
imp 8051 89
all 8052
imp 8053 89
+ 7927 112
= 7979 8055
imp 8056 89
all 8057
imp 8058 89
+ 8055 1
= 8060 5
imp 8061 89
all 8062
imp 8063 89
imp 8064 7983
imp 8059 8065
+ 7946 51
+ 8067 1
= 8068 17
imp 8069 89
all 8070
imp 8071 89
= 8068 5
imp 8073 89
all 8074
imp 8075 89
imp 108 8076
imp 8072 8077
all 8078
+ 148 5
spec 125 7986 2852
spec 8079 8080 8081
spec 8066 2885 8082
= 147 146
imp 8084 89
all 8085
imp 8086 89
+ 7927 1
= 8088 7927
imp 8089 89
all 8090
imp 8091 89
+ 7927 5
= 7979 8093
imp 8094 89
all 8095
imp 8096 89
imp 513 8097
imp 8092 8098
+ 7946 1
= 8100 7946
imp 8101 89
all 8102
imp 8103 89
+ 7946 17
+ 8105 1
+ 7946 5
= 8106 8107
imp 8108 89
all 8109
imp 8110 89
imp 108 8111
imp 8104 8112
all 8113
* 238 222
+ 8115 1
= 8116 112
imp 8117 89
all 8118
imp 8119 89
+ 8115 17
+ 8121 1
= 8122 135
imp 8123 89
all 8124
imp 8125 89
imp 108 8126
imp 8120 8127
all 8128
all 8129
spec 144 148 2852
spec 8130 148 8131
spec 8114 51 8132
spec 8099 5 8133
spec 92 148 2852
mp 8087 8134 8135
mp 400 8136 2852
mp 8054 8083 8137
= 8080 2885
= 8045 1
imp 8140 8064
spec 110 8080 2852
spec 8141 2885 8142
+ 5 7994
= 1 7917
= 7917 1
* 431 5
* 1512 17
= 8148 1
+ 734 148
+ 7223 146
= 8151 1
+ 5 148
+ 17 146
= 8154 25
refl 8153
law 8156
subst 8155 148 7994 8010 8157
+ 1 146
= 8151 8159
spec 56 5 2852
refl 8150
law 8162
subst 8160 734 5 8161 8163
subst 8152 8153 8144 8158 8164
* 1512 1
+ 55 286
= 8166 8167
* 357 1
+ 55 59
= 8169 8170
all 8171
spec 80 51 2852
spec 8172 112 8173
spec 8168 5 8174
subst 8149 8150 8144 8165 8175
= 7917 3280
= 390 1
+ 112 51
+ 1 127
= 128 8180
spec 15 112 2852
spec 8181 51 8182
+ 127 51
= 1 8184
= 8184 1
+ 112 0
s 8187
+ 127 0
s 8189
= 8190 184
add0 112
law 8192
refl 8188
law 8194
subst 8191 8187 112 8193 8195
addS 112 0
law 8197
subst 8186 8188 610 8196 8198
refl 8179
law 8200
subst 8185 8179 610 8199 8201
subst 8178 8179 431 8183 8202
refl 2885
law 8204
subst 8177 610 431 8203 8205
subst 8146 8147 8144 8176 8206
subst 8145 2885 8144 8207 8205
+ 7994 5
spec 8002 5 8003
= 8045 42
refl 8080
law 8212
subst 8211 148 7994 8010 8213
subst 8140 8209 8144 8210 8214
subst 8140 8144 2885 8208 8215
mp 8139 8143 8216
mp 8050 8138 8217
mp 7969 8044 8218
mp 7926 7963 8219
= 439 127
imp 8221 89
all 8222
imp 8223 89
= 7935 291
imp 8225 89
all 8226
imp 8227 89
imp 121 8228
imp 8224 8229
= 1609 222
imp 8231 89
all 8232
imp 8233 89
* 1608 17
+ 8235 1
= 8236 285
imp 8237 89
all 8238
imp 8239 89
imp 108 8240
imp 8234 8241
all 8242
= 1678 112
imp 8244 89
all 8245
imp 8246 89
* 947 17
+ 8248 1
= 8249 148
imp 8250 89
all 8251
imp 8252 89
imp 108 8253
imp 8247 8254
all 8255
all 8256
spec 157 610 2852
spec 8257 17 8258
spec 8243 5 8259
spec 8230 1 8260
mp 395 8261 2852
mp 108 8262 2852
mp 7922 8220 8263
intro 8264
intro 8265
intro 8266
gen 8267
gen 8268
gen 8269
gen 8270
mp 413 7916 8271
intro 8272
= 359 18
imp 8274 89
all 8275
imp 8276 89
= 381 358
imp 8278 89
all 8279
imp 8280 89
+ 51 17
s 8282
= 381 8283
imp 8284 89
all 8285
imp 8286 89
+ 8283 1
= 8288 5
imp 8289 89
all 8290
imp 8291 89
imp 8292 422
imp 8287 8293
spec 6110 6057 6111
spec 8294 8 8295
= 380 6057
spec 7815 6057 7816
= 1 5
refl 1
law 8300
subst 8299 1 0 2852 8301
= 1 6063
subst 8303 6063 6065 6084 6073
subst 7814 6065 6063 8304 6080
subst 8297 0 1 8302 8305
mp 8297 8298 8306
mp 8281 8296 8307
= 8288 112
imp 8309 89
all 8310
imp 8311 89
imp 121 8292
imp 8312 8313
= 433 17
imp 8315 89
all 8316
imp 8317 89
= 433 5
imp 8319 89
all 8320
imp 8321 89
imp 108 8322
imp 8318 8323
all 8324
spec 125 6057 2852
spec 8325 5 8326
spec 8314 8 8327
mp 363 8328 2852
= 5 8
= 17 1
imp 8331 121
spec 110 5 2852
spec 8332 8 8333
= 17 25
+ 17 0
= 1 8336
+ 5 0
add0 5
law 8339
refl 8338
law 8341
subst 8337 8338 5 8340 8342
subst 8335 0 1 8302 8343
mp 8330 8334 8344
mp 7299 8329 8345
mp 8277 8308 8346
intro 8347
= 7 112
imp 8349 89
all 8350
imp 8351 89
imp 8352 182
imp 3277 8353
spec 378 5 2852
spec 8354 1 8355
mp 267 8356 2852
mp 367 8357 2852
mp 182 8348 8358
intro 8359
= 359 112
imp 8361 89
all 8362
imp 8363 89
imp 8364 8352
spec 369 5 2852
spec 8365 1 8366
mp 363 8367 2852
mp 367 8360 8368
intro 8369
intro 8370
gen 8371
gen 8372
mp 389 8273 8373
intro 8374
imp 371 89
= 64 0
spec 374 1 2852
spec 373 5 8378
= 1584 1
= 1 69
refl 59
law 8382
subst 8381 59 64 7708 8383
subst 8380 59 0 2852 8384
mp 8377 8379 8385
spec 6421 5 6422
mp 400 8387 7317
mp 925 8388 6333
intro 8389
mp 8376 8386 8390
intro 8391
intro 8392
gen 8393
gen 8394
mp 379 8375 8395
intro 8396
spec 189 1 2852
mp 183 8398 2852
* 0 184
= 211 8400
* 112 184
= 8402 8400
imp 8403 1507
* 127 184
= 8405 212
= 127 5
imp 8406 8407
all 8408
spec 220 17 2852
spec 8409 0 8410
spec 8404 1 8411
mp 8401 8412 2852
intro 8413
* 112 6
= 8415 1
= 323 1
* 0 6
= 1 8418
spec 49 184 2852
refl 8400
law 8421
subst 8419 8400 0 8420 8422
subst 8417 0 8400 8423 2852
= 8415 288
subst 6330 5 184 2852 6332
refl 211
law 8427
subst 8425 184 5 8426 8428
subst 8416 69 8400 8424 8429
mp 8401 8414 8430
mp 6364 2852 8431
intro 8432
gen 8433
mp 187 8399 8434
intro 8435
dne 8436
intro 8437
intro 8438
gen 8439
gen 8440
mp 375 8397 8441
intro 8442
= 7 358
imp 8444 89
all 8445
imp 8446 89
= 160 8283
imp 8448 89
all 8449
imp 8450 89
imp 8292 177
imp 8451 8452
spec 4012 6057 4013
spec 8453 5 8454
= 8 357
imp 8456 89
all 8457
imp 8458 89
spec 165 396 4016
= 8005 396
spec 8457 51 2852
spec 15 1 2852
spec 14 51 8463
mp 8461 8462 8464
intro 8465
mp 8459 8460 8466
mp 8447 8455 8467
mp 363 8468 2852
intro 8469
gen 8470
gen 8471
mp 370 8443 8472
intro 8473
* 222 0
+ 343 8475
+ 342 8476
+ 8477 0
* 240 0
+ 6767 8479
+ 751 8480
+ 8481 0
= 8482 1
* 127 0
+ 345 8484
+ 0 8485
+ 8486 51
+ 6769 8475
+ 0 8488
+ 8489 51
= 8490 1
* 1 222
* 1 8492
* 1 6802
+ 8494 6803
+ 8494 8495
+ 8493 8496
+ 51 8497
= 1 6770
= 6770 396
= 6769 1
* 222 7675
* 240 6820
= 8503 1
* 222 269
* 222 7674
+ 8505 8506
* 240 268
* 240 6819
+ 8508 8509
= 8510 1
+ 8493 8506
* 5 240
* 5 8513
+ 8514 8509
+ 8514 1
= 8515 8516
= 8509 1
* 222 64
* 222 7673
+ 8519 8520
* 240 1584
* 240 6818
+ 8522 8523
= 8524 1
+ 8494 8520
* 5 3541
+ 8527 8523
+ 8527 1
= 8528 8529
= 8523 1
+ 8519 6827
+ 8522 6830
= 8533 1
+ 8494 6827
+ 8527 6830
= 8536 8529
refl 8535
law 8538
subst 8537 6827 6803 6996 8539
+ 1 6830
= 8533 8541
= 8522 1
* 1 285
* 5 305
= 8545 59
refl 8544
law 8547
subst 8546 285 6802 6930 8548
* 8492 5
* 8513 1
* 5 6716
= 8551 8552
spec 86 1 2852
spec 85 222 8554
spec 8553 5 8555
* 292 5
* 240 5
* 8558 17
= 8559 3280
spec 6718 1 6719
refl 8557
law 8562
subst 8560 292 8492 8561 8563
= 1 8559
* 8558 1
* 240 59
= 8566 8567
spec 6896 1 6897
spec 8568 5 8569
subst 8565 8557 8519 8570 8563
subst 8543 8557 8550 8564 8571
subst 8543 8550 8544 8556 8572
subst 8543 8544 8494 8549 8573
refl 8532
law 8575
subst 8542 8519 8494 8574 8576
subst 8534 8535 8495 8540 8577
* 240 7685
+ 8522 6716
= 8579 8580
spec 6955 64 6956
spec 8581 268 8582
subst 8531 8532 8495 8578 8583
refl 8526
law 8585
subst 8530 8520 8495 8584 8586
+ 1 8523
= 8524 8588
refl 8521
law 8590
subst 8589 8519 8494 8574 8591
subst 8525 8526 8496 8587 8592
spec 8581 7673 8582
subst 8518 8521 8496 8593 8594
refl 8512
law 8596
subst 8517 8506 8496 8595 8597
+ 1 8509
= 8510 8599
= 8508 1
* 1 292
* 5 8558
= 8603 59
refl 8602
law 8605
subst 8604 292 8492 8561 8606
* 8492 1
spec 8553 1 8555
* 292 1
* 8558 5
= 8611 64
refl 8610
law 8613
subst 8612 292 8492 8561 8614
= 1 8611
spec 8568 1 8569
subst 8616 8610 8505 8617 8614
subst 8601 8610 8608 8615 8618
subst 8601 8608 8602 8609 8619
subst 8601 8602 8493 8607 8620
refl 8507
law 8622
subst 8600 8505 8493 8621 8623
subst 8511 8512 8497 8598 8624
* 240 7829
+ 8508 6716
= 8626 8627
spec 6955 269 6956
spec 8628 7674 8629
subst 8504 8507 8497 8625 8630
= 6769 6716
refl 345
law 8633
subst 8632 273 7675 7750 8634
subst 8501 8502 8497 8631 8635
refl 346
law 8637
subst 8500 345 8497 8636 8638
subst 8499 346 8498 8639 8638
+ 8497 51
+ 8527 6835
+ 8527 8642
+ 8514 8643
+ 8644 51
= 8645 1
+ 51 8496
+ 8493 8647
+ 8514 396
+ 51 8516
= 8649 8650
* 17 2036
+ 8652 8
+ 8652 1
+ 5 8654
= 8653 8655
all 8656
spec 34 8493 2852
spec 8657 51 8658
spec 8651 8496 8659
+ 8496 51
+ 8493 8661
+ 8643 51
+ 8514 8663
= 8664 8516
= 8663 1
+ 51 8495
+ 8494 8667
+ 8527 396
+ 51 8529
= 8669 8670
* 112 238
* 17 8672
+ 8673 8
+ 8673 1
+ 5 8675
= 8674 8676
all 8677
spec 34 8494 2852
spec 8678 51 8679
spec 8671 8495 8680
+ 8495 51
+ 8494 8682
+ 8642 51
+ 8527 8684
= 8685 8529
= 8684 1
+ 51 6803
+ 8494 8688
spec 8671 6803 8680
+ 6803 51
+ 8494 8691
+ 6835 51
+ 8527 8693
= 8694 8529
+ 1 6835
= 6837 8696
spec 15 6803 2852
spec 8697 51 8698
refl 8692
law 8700
subst 8695 8691 8688 8699 8701
+ 8642 1
+ 8527 6837
= 8703 8704
+ 8673 5
+ 8706 1
= 8707 8674
all 8708
spec 23 8494 2852
spec 8709 6803 8710
spec 8705 51 8711
subst 8687 8692 8689 8702 8712
subst 8687 8689 8667 8690 8713
refl 8683
law 8715
subst 8686 8682 8667 8714 8716
+ 8643 1
+ 8527 8703
= 8718 8719
spec 8709 8495 8710
spec 8720 51 8721
subst 8666 8683 8668 8717 8722
subst 8666 8668 8647 8681 8723
refl 8662
law 8725
subst 8665 8661 8647 8724 8726
+ 8644 1
+ 8514 8718
= 8728 8729
+ 8652 5
+ 8731 1
= 8732 8653
all 8733
spec 23 8493 2852
spec 8734 8496 8735
spec 8730 51 8736
subst 8646 8662 8648 8727 8737
subst 8646 8648 8498 8660 8738
= 8490 8005
= 8489 1
+ 0 8497
spec 3 8497 2852
= 8489 2
= 8488 1
+ 8497 0
add0 8497
law 8747
+ 8497 8484
+ 8644 8475
= 8750 8728
mul0 127
law 8752
refl 8749
law 8754
subst 8751 8484 0 8753 8755
+ 1 8475
= 8488 8757
refl 8485
law 8759
subst 8758 345 8497 8636 8760
subst 8745 8749 8746 8756 8761
subst 8745 8746 8497 8748 8762
refl 8486
law 8764
subst 8744 8485 8497 8763 8765
subst 8741 8742 8497 8743 8766
refl 8487
law 8768
subst 8740 8486 8497 8767 8769
subst 8491 8641 8498 8739 8770
subst 8491 8498 346 8640 8771
+ 8477 338
+ 8486 331
= 8773 8774
* 240 1582
* 222 1585
+ 8776 8777
+ 1592 8778
+ 8481 8779
* 222 1582
* 240 1585
+ 8781 8782
+ 1581 8783
+ 8489 8784
= 8780 8785
+ 8784 1
+ 8779 51
= 8787 8788
+ 8481 1
= 8790 8490
imp 8789 8791
imp 8786 8792
* 238 0
+ 6772 8794
+ 808 8795
* 238 327
* 240 334
+ 8797 8798
+ 556 8799
+ 8796 8800
+ 6774 8479
+ 0 8802
* 240 327
* 238 334
+ 8804 8805
+ 553 8806
+ 8803 8807
= 8801 8808
+ 8807 1
+ 8800 5
= 8810 8811
+ 8796 1
+ 8803 5
= 8813 8814
imp 8812 8815
imp 8809 8816
all 8817
* 455 0
+ 6779 8819
+ 749 8820
+ 8821 17
* 455 751
+ 8823 8794
+ 0 8824
* 238 1581
* 455 1592
+ 8826 8827
+ 1636 8828
+ 8825 8829
= 8822 8830
+ 8829 1
= 8832 18
+ 8821 1
+ 8825 5
= 8834 8835
imp 8833 8836
imp 8831 8837
all 8838
all 8839
* 455 808
* 457 0
+ 8841 8842
+ 806 8843
+ 8844 17
* 457 808
+ 8846 8819
+ 0 8847
+ 8848 112
= 8845 8849
+ 8844 1
+ 8848 5
= 8851 8852
imp 226 8853
imp 8850 8854
all 8855
all 8856
all 8857
* 457 749
* 623 0
+ 8859 8860
+ 1244 8861
+ 8862 17
= 8863 224
+ 8862 1
= 8865 228
imp 226 8866
imp 8864 8867
all 8868
all 8869
all 8870
all 8871
spec 236 8477 2852
spec 8872 8486 8873
spec 8858 331 8874
spec 8840 338 8875
spec 8818 51 8876
spec 8793 0 8877
+ 8476 337
+ 8485 330
= 8879 8880
+ 342 334
+ 0 327
= 8882 8883
+ 751 1592
+ 0 1581
= 8885 8886
+ 8480 1
+ 8488 8783
= 8888 8889
+ 1592 1
+ 8481 8891
= 8892 8785
imp 8890 8893
imp 8887 8894
+ 808 556
+ 0 553
= 8896 8897
+ 8795 1
+ 8802 5
= 8899 8900
+ 556 1
+ 8796 8902
+ 553 5
+ 8803 8904
= 8903 8905
imp 8901 8906
imp 8898 8907
all 8908
+ 749 1639
+ 0 1636
= 8910 8911
+ 8820 1
= 8913 18
+ 1639 1
+ 8821 8915
+ 0 17
+ 1636 5
+ 8917 8918
= 8916 8919
imp 8914 8920
imp 8912 8921
all 8922
all 8923
+ 806 562
+ 0 550
= 8925 8926
+ 806 112
+ 562 1
+ 8928 8929
+ 550 5
+ 8917 8931
= 8930 8932
imp 226 8933
imp 8927 8934
all 8935
all 8936
all 8937
+ 1244 127
+ 0 1635
= 8939 8940
+ 1244 112
+ 8942 128
+ 1635 5
+ 8917 8944
= 8943 8945
imp 226 8946
imp 8941 8947
all 8948
all 8949
all 8950
all 8951
+ 2878 127
+ 0 222
= 8953 8954
+ 2878 112
+ 8956 128
+ 8917 246
= 8957 8958
imp 226 8959
imp 8955 8960
all 8961
all 8962
all 8963
all 8964
all 8965
+ 1242 127
= 8967 241
+ 1242 112
+ 8969 128
= 8970 247
imp 226 8971
imp 8968 8972
all 8973
all 8974
all 8975
all 8976
all 8977
all 8978
spec 257 342 2852
spec 8979 0 8980
spec 8966 327 8981
spec 8952 334 8982
spec 8938 8476 8983
spec 8924 8485 8984
spec 8909 330 8985
spec 8895 337 8986
+ 327 0
+ 334 342
= 8988 8989
+ 1581 1
+ 1592 751
= 8991 8992
+ 1 1581
= 8885 8994
imp 8993 8995
+ 553 1
+ 556 5
= 8997 8998
+ 5 556
+ 1 553
= 9000 9001
imp 8999 9002
all 9003
+ 1636 1
= 9005 18
+ 1 1636
= 259 9007
imp 9006 9008
all 9009
all 9010
spec 265 327 2852
spec 9011 334 9012
spec 9004 342 9013
spec 8996 0 9014
+ 552 269
+ 9016 0
+ 8007 286
* 128 128
+ 9018 9019
= 9017 9020
imp 7766 9021
spec 277 112 2852
spec 9022 17 9023
mp 324 9024 2852
mp 8990 9015 9025
mp 8884 8987 9026
= 8880 8879
+ 8488 1
+ 8480 8778
= 9029 9030
= 9030 9029
imp 9031 9032
+ 8802 1
+ 8795 5
= 9034 9035
= 9035 9034
imp 9036 9037
all 9038
+ 8824 1
= 9040 18
= 18 9040
imp 9041 9042
all 9043
all 9044
spec 283 8485 2852
spec 9045 8476 9046
spec 9039 337 9047
spec 9033 330 9048
+ 273 272
+ 0 270
= 9050 9051
+ 127 222
= 528 9053
+ 222 240
= 241 9055
+ 1494 1
+ 0 1582
= 9057 9058
+ 8781 6716
+ 8488 9060
+ 8776 292
+ 8480 9062
= 9061 9063
imp 9059 9064
imp 9056 9065
+ 240 238
= 805 9067
+ 342 1
+ 0 5
= 9069 9070
+ 8558 6446
+ 8802 9072
+ 6892 6716
+ 8795 9074
= 9073 9075
imp 9071 9076
imp 9068 9077
all 9078
+ 238 455
= 468 9080
= 7564 18
+ 8823 309
+ 6892 4108
+ 9083 9084
* 455 17
+ 6779 9086
* 455 5
+ 9088 6446
+ 9087 9089
= 9085 9090
imp 9082 9091
imp 9081 9092
all 9093
all 9094
+ 455 457
= 1528 9096
* 457 112
+ 9098 9086
* 457 1
+ 9088 9100
+ 9099 9101
* 455 112
* 457 17
+ 9103 9104
* 457 5
+ 9106 4108
+ 9105 9107
= 9102 9108
imp 226 9109
imp 9097 9110
all 9111
all 9112
all 9113
+ 623 127
+ 457 623
= 9115 9116
* 623 112
+ 9118 9104
* 623 1
+ 291 9120
+ 9119 9121
* 623 17
+ 9098 9123
* 623 5
+ 9125 286
+ 9124 9126
= 9122 9127
imp 226 9128
imp 9117 9129
all 9130
all 9131
all 9132
all 9133
+ 589 127
+ 623 222
= 9135 9136
* 589 112
+ 9138 9123
+ 9139 293
+ 9118 6502
+ 9141 287
= 9140 9142
imp 226 9143
imp 9137 9144
all 9145
all 9146
all 9147
all 9148
all 9149
+ 576 127
= 9151 241
* 576 112
+ 9153 305
+ 9154 293
+ 308 4321
+ 9156 287
= 9155 9157
imp 226 9158
imp 9152 9159
all 9160
all 9161
all 9162
all 9163
all 9164
all 9165
spec 321 222 2852
spec 9166 127 9167
spec 9150 222 9168
spec 9134 127 9169
spec 9114 273 9170
spec 9095 0 9171
spec 9079 270 9172
spec 9066 272 9173
+ 1 240
= 6097 9175
spec 15 222 2852
spec 9176 127 9177
mp 9054 9174 9178
+ 1582 1
+ 1585 1494
= 9180 9181
+ 1494 1585
+ 1 1582
= 9183 9184
imp 9182 9185
+ 327 1
+ 334 5
= 9187 9188
+ 5 334
+ 1 327
= 9190 9191
imp 9189 9192
all 9193
= 8991 18
= 259 8994
imp 9195 9196
all 9197
all 9198
spec 265 270 2852
spec 9199 272 9200
spec 9194 273 9201
spec 9186 0 9202
+ 3278 0
+ 3281 7331
= 9204 9205
imp 3277 9206
spec 277 5 2852
spec 9207 1 9208
mp 267 9209 2852
mp 275 9203 9210
mp 9052 9179 9211
mp 9028 9049 9212
mp 8881 9027 9213
mp 8775 8878 9214
mp 340 9215 2852
subst 8483 8487 346 8772 9216
* 1 8007
* 5 127
* 1 9219
* 5 9219
+ 9221 6824
+ 9220 9222
+ 9220 9223
+ 9218 9224
= 1 8482
+ 9225 0
add0 9225
law 9228
+ 1 0
= 8482 9230
= 8481 1
+ 9220 9221
+ 9220 9233
+ 9218 9234
+ 6824 9235
+ 1590 552
+ 1590 9237
+ 325 9238
+ 9239 6809
= 9240 1
+ 9221 6823
+ 9220 9242
+ 9220 9243
+ 9218 9244
+ 326 9245
+ 6806 9238
+ 6805 9247
+ 6805 9248
+ 6803 9249
+ 325 9250
= 9251 1
+ 326 9244
+ 9218 9253
+ 325 9249
+ 6803 9255
+ 6803 1
= 9256 9257
= 9255 1
+ 326 9243
+ 9220 9260
+ 325 9248
+ 6805 9262
+ 6805 1
= 9263 9264
= 9262 1
+ 326 9242
+ 9220 9267
+ 325 9247
+ 6805 9269
= 9270 9264
+ 6806 1
+ 325 9272
+ 325 1
+ 6806 9274
= 9273 9275
+ 552 8
+ 552 1
+ 5 9278
= 9277 9279
all 9280
spec 34 326 2852
spec 9281 9221 9282
spec 9276 6823 9283
refl 9268
law 9285
subst 9271 9267 9222 9284 9286
+ 325 9264
+ 6805 9274
= 9288 9289
spec 9281 9220 9282
spec 9290 9242 9291
subst 9266 9268 9223 9287 9292
refl 9261
law 9294
subst 9265 9260 9223 9293 9295
spec 9290 9243 9291
subst 9259 9261 9224 9296 9297
refl 9254
law 9299
subst 9258 9253 9224 9298 9300
+ 325 9257
+ 6803 9274
= 9302 9303
spec 9281 9218 9282
spec 9304 9244 9305
subst 9252 9254 9225 9301 9306
+ 6823 9235
+ 326 9308
+ 9238 6809
+ 325 9310
= 9311 9274
= 9310 1
+ 9221 6822
+ 9220 9314
+ 9220 9315
+ 9218 9316
+ 333 9317
+ 6806 9237
+ 6805 9319
+ 6805 9320
+ 6803 9321
+ 1590 9322
= 9323 1
+ 333 9316
+ 9218 9325
+ 1590 9321
+ 6803 9327
= 9328 9257
= 9327 1
+ 333 9315
+ 9220 9331
+ 1590 9320
+ 6805 9333
= 9334 9264
= 9333 1
+ 333 9314
+ 9220 9337
+ 1590 9319
+ 6805 9339
= 9340 9264
+ 1590 9272
+ 1590 1
+ 6806 9343
= 9342 9344
+ 555 8
+ 555 1
+ 5 9347
= 9346 9348
all 9349
spec 34 333 2852
spec 9350 9221 9351
spec 9345 6822 9352
refl 9338
law 9354
subst 9341 9337 9242 9353 9355
+ 1590 9264
+ 6805 9343
= 9357 9358
spec 9350 9220 9351
spec 9359 9314 9360
subst 9336 9338 9243 9356 9361
refl 9332
law 9363
subst 9335 9331 9243 9362 9364
spec 9359 9315 9360
subst 9330 9332 9244 9365 9366
refl 9326
law 9368
subst 9329 9325 9244 9367 9369
+ 1590 9257
+ 6803 9343
= 9371 9372
spec 9350 9218 9351
spec 9373 9316 9374
subst 9324 9326 9245 9370 9375
+ 6822 9235
+ 333 9377
+ 9237 6809
+ 1590 9379
= 9380 9343
= 9379 1
+ 9221 325
+ 9220 9383
+ 9220 9384
+ 9218 9385
+ 333 9386
+ 6806 552
+ 6805 9388
+ 6805 9389
+ 6803 9390
+ 1590 9391
= 9392 1
+ 333 9385
+ 9218 9394
+ 1590 9390
+ 6803 9396
= 9397 9257
= 9396 1
+ 333 9384
+ 9220 9400
+ 1590 9389
+ 6805 9402
= 9403 9264
= 9402 1
+ 333 9383
+ 9220 9406
+ 1590 9388
+ 6805 9408
= 9409 9264
spec 9345 325 9352
refl 9407
law 9412
subst 9410 9406 9314 9411 9413
spec 9359 9383 9360
subst 9405 9407 9315 9414 9415
refl 9401
law 9417
subst 9404 9400 9315 9416 9418
spec 9359 9384 9360
subst 9399 9401 9316 9419 9420
refl 9395
law 9422
subst 9398 9394 9316 9421 9423
spec 9373 9385 9374
subst 9393 9395 9317 9424 9425
+ 325 9235
+ 333 9427
+ 552 6809
+ 1590 9429
= 9430 9343
= 9429 1
+ 325 9234
+ 9218 9433
+ 552 6808
+ 6803 9435
= 9436 9257
= 9435 1
+ 325 9233
+ 9220 9439
+ 552 6807
+ 6805 9441
= 9442 9264
= 9441 1
+ 325 9221
+ 9220 9445
+ 552 6806
+ 6805 9447
= 9448 9264
+ 1 552
= 9278 9450
spec 15 325 2852
spec 9451 9221 9452
refl 9446
law 9454
subst 9449 9445 9383 9453 9455
+ 552 9264
+ 6805 9278
= 9457 9458
+ 551 8
+ 551 1
+ 5 9461
= 9460 9462
all 9463
spec 34 325 2852
spec 9464 9220 9465
spec 9459 9221 9466
subst 9444 9446 9384 9456 9467
refl 9440
law 9469
subst 9443 9439 9384 9468 9470
spec 9459 9233 9466
subst 9438 9440 9385 9471 9472
refl 9434
law 9474
subst 9437 9433 9385 9473 9475
+ 552 9257
+ 6803 9278
= 9477 9478
spec 9464 9218 9465
spec 9479 9234 9480
subst 9432 9434 9386 9476 9481
refl 9428
law 9483
subst 9431 9427 9386 9482 9484
+ 9237 1
+ 1590 9278
= 9486 9487
+ 555 5
+ 9489 1
= 9490 9346
all 9491
spec 23 333 2852
spec 9492 325 9493
spec 9488 9235 9494
subst 9382 9428 9387 9485 9495
subst 9382 9387 9317 9426 9496
refl 9378
law 9498
subst 9381 9377 9317 9497 9499
+ 9238 1
+ 1590 9486
= 9501 9502
spec 9492 6822 9493
spec 9503 9235 9504
subst 9313 9378 9318 9500 9505
subst 9313 9318 9245 9376 9506
refl 9309
law 9508
subst 9312 9308 9245 9507 9509
+ 9239 1
+ 325 9501
= 9511 9512
+ 552 5
+ 9514 1
= 9515 9277
all 9516
spec 23 326 2852
spec 9517 6823 9518
spec 9513 9235 9519
subst 9241 9309 9246 9510 9520
subst 9241 9246 9225 9307 9521
+ 6824 8476
+ 9239 8480
= 9524 9511
= 8480 1
+ 9235 0
add0 9235
law 9528
+ 9235 8475
+ 6809 8479
+ 6809 1
= 9531 9532
mul0 222
law 9534
refl 9530
law 9536
subst 9533 8475 0 9535 9537
+ 1 8479
= 8480 9539
= 6767 1
* 127 7675
= 6821 1
* 127 269
* 127 7674
+ 9544 9545
= 6829 1
+ 9218 9545
= 6834 9257
= 6828 1
* 127 64
* 127 7673
+ 9551 9552
= 6842 1
+ 9220 9552
= 6847 9264
= 6841 1
* 127 268
+ 9551 9558
= 6855 1
+ 9220 9558
= 6859 9264
= 6854 1
* 5 291
= 6864 70
= 292 8492
spec 66 127 2852
spec 9566 5 9567
refl 9564
law 9569
subst 9565 291 9219 9568 9570
* 9219 5
* 6804 1
* 17 292
= 9573 9574
spec 6923 127 6924
spec 9575 5 9576
* 291 5
= 6882 3280
refl 9578
law 9580
subst 9579 291 9219 9568 9581
= 1 6882
* 6863 1
* 222 70
= 9584 9585
all 8568
spec 86 127 2852
spec 9587 5 9588
spec 9586 5 9589
subst 9583 9578 9558 9590 9581
subst 9563 9578 9572 9582 9591
subst 9563 9572 9564 9577 9592
subst 9563 9564 9221 9571 9593
refl 9561
law 9595
subst 9562 9558 9221 9594 9596
+ 1 6854
= 6855 9598
= 6840 1
* 1 291
= 6910 59
refl 9601
law 9603
subst 9602 291 9219 9568 9604
* 8007 5
* 6802 1
* 5 292
= 9607 9608
spec 85 127 8554
spec 9609 5 9610
* 286 5
= 6927 3280
spec 9566 1 9567
refl 9612
law 9615
subst 9613 286 8007 9614 9616
= 1 6927
* 285 1
* 222 59
= 9619 9620
spec 9587 1 9588
spec 9621 5 9622
subst 9618 9612 9551 9623 9616
subst 9600 9612 9606 9617 9624
subst 9600 9606 9601 9611 9625
subst 9600 9601 9220 9605 9626
refl 9559
law 9628
subst 9599 9551 9220 9627 9629
subst 9560 9561 9233 9597 9630
* 222 7685
+ 6840 292
= 9632 9633
* 240 8
+ 8558 6716
= 9635 9636
all 9637
spec 74 127 2852
spec 9638 64 9639
spec 9634 268 9640
subst 9557 9559 9233 9631 9641
refl 9555
law 9643
subst 9556 9552 9233 9642 9644
+ 1 6841
= 6842 9646
refl 9553
law 9648
subst 9647 9551 9220 9627 9649
subst 9554 9555 9234 9645 9650
spec 9634 7673 9640
subst 9550 9553 9234 9651 9652
refl 9548
law 9654
subst 9549 9545 9234 9653 9655
+ 1 6828
= 6829 9657
= 6827 1
* 1 286
= 6977 59
refl 9660
law 9662
subst 9661 286 8007 9614 9663
* 8007 1
spec 9609 1 9610
* 286 1
= 6985 64
refl 9667
law 9669
subst 9668 286 8007 9614 9670
= 1 6985
spec 9621 1 9622
subst 9672 9667 9544 9673 9670
subst 9659 9667 9665 9671 9674
subst 9659 9665 9660 9666 9675
subst 9659 9660 9218 9664 9676
refl 9546
law 9678
subst 9658 9544 9218 9677 9679
subst 9547 9548 9235 9656 9680
* 222 7829
+ 6827 292
= 9682 9683
spec 9638 269 9639
spec 9684 7674 9685
subst 9543 9546 9235 9681 9686
= 6767 292
refl 343
law 9689
subst 9688 273 7675 7750 9690
subst 9541 9542 9235 9687 9691
refl 8476
law 9693
subst 9540 343 9235 9692 9694
subst 9526 9530 9527 9538 9695
subst 9526 9527 9235 9529 9696
refl 9523
law 9698
subst 9525 8476 9235 9697 9699
+ 1 8480
= 8481 9701
+ 112 127
* 9703 9703
= 9704 1
+ 7016 6822
+ 325 1590
+ 9707 1
+ 325 9343
= 9708 9709
spec 9517 333 9518
spec 9710 6822 9711
* 112 9703
* 127 9703
+ 9713 9714
= 9715 1
+ 9707 9714
= 9717 9708
= 9714 1
+ 1591 552
= 9720 9450
spec 8008 17 8009
refl 7040
law 9723
subst 9721 323 333 9722 9724
* 127 113
+ 1591 286
= 9726 9727
* 222 8
+ 285 292
= 9729 9730
all 9731
spec 74 112 2852
spec 9732 17 9733
spec 9728 112 9734
subst 9719 7040 6822 9725 9735
refl 7036
law 9737
subst 9718 7032 6822 9736 9738
+ 1 9714
= 9715 9740
* 112 113
+ 325 288
= 9742 9743
spec 7055 17 7056
spec 9744 112 9745
refl 7033
law 9747
subst 9741 7031 7016 9746 9748
subst 9716 7036 9706 9739 9749
* 9703 1
+ 288 286
= 9751 9752
* 228 1
+ 286 59
= 9754 9755
all 9756
spec 80 17 2852
spec 9757 112 9758
spec 9753 7011 9759
subst 9705 7033 9706 9750 9760
subst 9705 9706 6824 9712 9761
* 9703 224
= 9763 9751
spec 8181 17 8182
refl 7092
law 9766
subst 9764 341 7011 9765 9767
* 1 224
= 751 9769
subst 9770 341 7011 9765 7620
subst 7615 7092 7012 9768 9771
subst 7615 7012 6824 9762 9772
refl 8477
law 9774
subst 9702 342 6824 9773 9775
subst 9232 9523 9236 9700 9776
subst 9232 9236 9225 9522 9777
refl 8478
law 9779
subst 9231 8477 9225 9778 9780
subst 8483 9227 9225 9229 9781
subst 9226 8478 9225 9782 9780
+ 6824 343
+ 9239 6767
= 9785 9511
refl 9784
law 9787
subst 9786 343 9235 9692 9788
+ 1 6767
= 6790 9790
subst 9791 342 6824 9773 7648
subst 7652 9784 9236 9789 9792
subst 7652 9236 9225 9522 9793
subst 7652 9225 8478 9783 9794
subst 7652 8478 346 9217 9795
intro 9796
intro 9797
intro 9798
gen 9799
gen 9800
gen 9801
gen 9802
gen 9803
gen 9804
mp 356 8474 9805
intro 9806
+ 7927 146
+ 9808 293
+ 1591 6863
+ 9810 287
= 9809 9811
+ 306 9810
+ 310 9808
= 9813 9814
* 455 127
+ 9816 304
+ 429 308
+ 9817 9818
+ 1758 9103
+ 7946 7927
+ 9820 9821
= 9819 9822
+ 9821 1
+ 305 285
+ 9818 9825
= 9824 9826
+ 9817 1
+ 9820 9825
= 9828 9829
imp 9827 9830
imp 9823 9831
* 457 222
+ 9833 9816
+ 1538 1758
+ 9834 9835
* 455 222
* 457 127
+ 9837 9838
+ 8115 7946
+ 9839 9840
= 9836 9841
+ 9840 1
+ 9835 5
= 9843 9844
+ 9834 1
+ 9839 5
= 9846 9847
imp 9845 9848
imp 9842 9849
all 9850
* 623 240
+ 9852 9833
+ 9853 17
* 457 240
* 623 222
+ 9855 9856
* 455 240
+ 9858 8115
+ 9857 9859
= 9854 9860
+ 9859 1
= 9862 18
+ 9853 1
+ 9857 5
= 9864 9865
imp 9863 9866
imp 9861 9867
all 9868
all 9869
* 589 238
+ 9871 9852
+ 9872 17
* 623 238
+ 9874 2050
+ 9875 112
= 9873 9876
+ 9872 1
+ 9875 5
= 9878 9879
imp 226 9880
imp 9877 9881
all 9882
all 9883
all 9884
* 576 455
+ 9886 9871
+ 9887 17
= 9888 224
+ 9887 1
= 9890 228
imp 226 9891
imp 9889 9892
all 9893
all 9894
all 9895
all 9896
spec 236 306 2852
spec 9897 310 9898
spec 9885 9808 9899
spec 9870 9810 9900
spec 9851 287 9901
spec 9832 293 9902
+ 455 222
= 9904 805
+ 9816 6446
+ 429 6716
+ 9906 9907
+ 1758 4108
+ 7946 292
+ 9909 9910
= 9908 9911
imp 9905 9912
+ 457 240
= 9914 468
+ 9107 9072
+ 9101 9074
= 9916 9917
imp 9915 9918
all 9919
+ 623 17
= 9921 1528
+ 9125 9100
+ 69 4108
+ 9923 9924
+ 9106 9120
+ 9088 70
+ 9926 9927
= 9925 9928
imp 9922 9929
all 9930
all 9931
+ 589 17
+ 623 112
= 9933 9934
* 589 5
+ 9936 9120
+ 9937 289
* 589 1
+ 9125 9939
+ 9940 294
= 9938 9941
imp 9935 9942
all 9943
all 9944
all 9945
+ 576 17
= 9947 224
* 576 5
+ 9949 286
+ 9950 289
* 576 1
+ 291 9952
+ 9953 294
= 9951 9954
imp 9948 9955
all 9956
all 9957
all 9958
all 9959
spec 302 238 2852
spec 9960 240 9961
spec 9946 222 9962
spec 9932 127 9963
spec 9920 112 9964
spec 9913 17 9965
mp 242 9966 2852
mp 9815 9903 9967
* 112 222
+ 9969 7999
+ 9970 293
+ 6804 1590
+ 9972 287
= 9971 9973
+ 9808 9972
+ 9810 9970
= 9975 9976
+ 6848 555
+ 9821 9978
* 127 240
+ 9980 9969
+ 9818 9981
= 9979 9982
+ 9981 1
+ 9978 9825
= 9984 9985
imp 9986 9827
imp 9983 9987
* 127 238
+ 9989 1638
+ 9840 9990
* 222 238
+ 9992 9980
+ 9835 9993
= 9991 9994
+ 9993 1
+ 9990 5
= 9996 9997
imp 9998 9845
imp 9995 9999
all 10000
+ 9859 17
+ 546 9837
* 240 455
+ 10004 9992
+ 10003 10005
= 10002 10006
+ 10005 1
= 10008 18
+ 10003 5
= 9862 10010
imp 10009 10011
imp 10007 10012
all 10013
all 10014
* 457 238
+ 10016 9858
+ 10017 17
+ 1533 9855
+ 10019 112
= 10018 10020
+ 10017 1
+ 10019 5
= 10022 10023
imp 226 10024
imp 10021 10025
all 10026
all 10027
all 10028
* 623 455
+ 10030 10016
+ 10031 17
= 10032 224
+ 10031 1
= 10034 228
imp 226 10035
imp 10033 10036
all 10037
all 10038
all 10039
all 10040
spec 236 9808 2852
spec 10041 9810 10042
spec 10029 9970 10043
spec 10015 9972 10044
spec 10001 287 10045
spec 9988 293 10046
= 9979 1
+ 1590 9969
+ 6804 10049
+ 7999 10050
= 1 9982
= 9982 1
+ 7999 9969
+ 9972 10054
+ 9969 9980
+ 9978 10056
= 10057 1
+ 7999 10049
+ 6804 10059
+ 9969 1
+ 6848 10061
+ 6848 1
+ 9969 10063
= 10062 10064
+ 9989 8
+ 9989 1
+ 5 10067
= 10066 10068
all 10069
spec 34 6804 2852
spec 10070 7999 10071
spec 10065 10049 10072
+ 1590 10054
+ 6804 10074
+ 555 10056
+ 6848 10076
= 10077 10063
+ 555 10061
+ 9969 9347
= 10079 10080
+ 1638 8
+ 1638 1
+ 5 10083
= 10082 10084
all 10085
spec 34 1590 2852
spec 10086 7999 10087
spec 10081 9969 10088
refl 10075
law 10090
subst 10078 10074 10059 10089 10091
+ 9978 1
+ 6848 9347
= 10093 10094
+ 9989 5
+ 10096 1
= 10097 10066
all 10098
spec 23 6804 2852
spec 10099 1590 10100
spec 10095 10054 10101
subst 10058 10075 10060 10092 10102
subst 10058 10060 10051 10073 10103
+ 9972 9970
+ 9978 9981
= 10106 10093
+ 9980 1
+ 1 9980
= 10108 10109
spec 15 9969 2852
spec 10110 7999 10111
refl 10105
law 10113
subst 10107 9970 10054 10112 10114
+ 1 9981
= 9982 10116
= 9818 1
+ 1590 6804
+ 1 555
= 9347 10120
spec 15 1590 2852
spec 10121 6804 10122
+ 1590 6863
+ 555 308
= 10125 9347
refl 10124
law 10127
subst 10126 6863 6804 6867 10128
+ 1 308
= 9818 10130
spec 9566 112 9567
refl 9810
law 10133
subst 10131 1591 1590 10132 10134
subst 10118 10124 10119 10129 10135
subst 10118 10119 9972 10123 10136
refl 9976
law 10138
subst 10117 9810 9972 10137 10139
subst 10053 10105 10055 10115 10140
subst 10053 10055 10051 10104 10141
subst 10052 9976 10051 10142 10139
+ 10054 9972
+ 10056 9978
= 10145 1
+ 9969 9972
+ 7999 10147
+ 9980 9978
+ 9969 10149
= 10150 10061
= 10149 1
+ 9969 1590
+ 6804 10153
+ 9980 555
+ 6848 10155
= 10156 10063
spec 10110 1590 10111
refl 10154
law 10159
subst 10157 10153 10049 10158 10160
+ 9980 10063
+ 6848 10108
= 10162 10163
+ 9992 8
+ 9992 1
+ 5 10166
= 10165 10167
all 10168
spec 34 9969 2852
spec 10169 6804 10170
spec 10164 1590 10171
subst 10152 10154 10050 10161 10172
refl 10148
law 10174
subst 10151 10147 10050 10173 10175
+ 10056 1
+ 9969 10108
= 10177 10178
+ 9980 5
+ 10180 1
+ 9980 8
= 10181 10182
all 10183
spec 23 7999 2852
spec 10184 9969 10185
spec 10179 9972 10186
subst 10146 10148 10051 10176 10187
+ 1 9978
= 9979 10189
= 9821 1
+ 9969 146
+ 9980 7927
= 10193 10108
spec 9566 17 9567
refl 10192
law 10196
subst 10194 146 7999 10195 10197
+ 1 7927
= 9821 10199
spec 6718 112 6719
refl 9808
law 10202
subst 10200 7927 9969 10201 10203
subst 10191 10192 9970 10198 10204
subst 10191 9970 10054 10112 10205
refl 9975
law 10207
subst 10190 9808 10054 10206 10208
subst 10048 10144 10051 10188 10209
subst 10048 10051 9976 10143 10210
mp 9977 10047 10211
+ 6802 8007
+ 10213 293
+ 8492 9219
+ 10215 287
= 10214 10216
+ 9970 10215
+ 9972 10213
= 10218 10219
+ 8513 6804
+ 9981 10221
+ 3541 6802
+ 9978 10223
= 10222 10224
+ 10223 1
+ 10221 9825
= 10226 10227
imp 10228 9986
imp 10225 10229
+ 2036 6848
+ 9993 10231
+ 8672 3541
+ 9990 10233
= 10232 10234
+ 10233 1
+ 10231 5
= 10236 10237
imp 10238 9998
imp 10235 10239
all 10240
+ 10005 17
* 222 455
+ 10243 561
* 127 455
+ 10245 8672
+ 10244 10246
= 10242 10247
+ 10246 1
= 10249 18
+ 10244 5
= 10008 10251
imp 10250 10252
imp 10248 10253
all 10254
all 10255
+ 1306 10004
+ 10257 17
+ 1298 1644
+ 10259 112
= 10258 10260
+ 10257 1
+ 10259 5
= 10262 10263
imp 226 10264
imp 10261 10265
all 10266
all 10267
all 10268
* 455 623
+ 10270 1306
+ 10271 17
= 10272 224
+ 10271 1
= 10274 228
imp 226 10275
imp 10273 10276
all 10277
all 10278
all 10279
all 10280
spec 236 9970 2852
spec 10281 9972 10282
spec 10269 10213 10283
spec 10256 10215 10284
spec 10241 287 10285
spec 10230 293 10286
= 228 341
+ 9980 288
+ 8513 70
+ 10289 10290
+ 6848 286
+ 3541 59
+ 10292 10293
= 10291 10294
imp 10288 10295
= 245 528
+ 8558 292
+ 69 286
+ 10298 10299
+ 285 6716
+ 291 70
+ 10301 10302
= 10300 10303
imp 10297 10304
all 10305
all 10306
+ 240 112
= 6217 10308
+ 9074 289
+ 9072 294
= 10310 10311
imp 10309 10312
all 10313
all 10314
all 10315
+ 455 17
= 10317 224
+ 9088 286
+ 10319 289
+ 291 4108
+ 10321 294
= 10320 10322
imp 10318 10323
all 10324
all 10325
all 10326
all 10327
spec 302 112 2852
spec 10328 17 10329
spec 10316 5 10330
spec 10307 1 10331
spec 298 222 10332
spec 10296 127 10333
mp 226 10334 2852
mp 10220 10287 10335
+ 6863 8558
+ 10223 10337
= 10338 1
+ 9219 6802
+ 8492 10340
+ 8007 10341
= 1 10227
= 10227 1
+ 8007 6802
+ 10215 10345
+ 6802 3541
+ 10221 10347
= 10348 1
+ 8007 10340
+ 8492 10350
+ 6802 1
+ 8513 10352
+ 8513 1
+ 6802 10354
= 10353 10355
+ 2036 8
+ 2036 1
+ 5 10358
= 10357 10359
all 10360
spec 34 8492 2852
spec 10361 8007 10362
spec 10356 10340 10363
+ 9219 10345
+ 8492 10365
+ 6804 10347
+ 8513 10367
= 10368 10354
+ 6804 10352
+ 6804 1
+ 6802 10371
= 10370 10372
+ 6848 8
+ 5 10063
= 10374 10375
all 10376
spec 34 9219 2852
spec 10377 8007 10378
spec 10373 6802 10379
refl 10366
law 10381
subst 10369 10365 10350 10380 10382
+ 10221 1
+ 8513 10371
= 10384 10385
+ 2036 5
+ 10387 1
= 10388 10357
all 10389
spec 23 8492 2852
spec 10390 9219 10391
spec 10386 10345 10392
subst 10349 10366 10351 10383 10393
subst 10349 10351 10342 10364 10394
= 10227 10384
= 9825 1
+ 3541 1
+ 1 3541
= 10398 10399
spec 15 6802 2852
spec 10400 8007 10401
+ 6802 286
+ 3541 285
= 10404 10398
refl 10403
law 10406
subst 10405 286 8007 9614 10407
+ 1 285
= 9825 10409
refl 287
law 10411
subst 10410 285 6802 6930 10412
subst 10397 10403 10213 10408 10413
subst 10397 10213 10345 10402 10414
refl 10216
law 10416
subst 10396 287 10345 10415 10417
subst 10344 10346 10342 10395 10418
subst 10343 10216 10342 10419 10417
+ 10345 10215
+ 10347 10221
= 10422 1
+ 6802 10215
+ 8007 10424
+ 3541 10221
+ 6802 10426
= 10427 10352
= 10426 1
+ 6802 9219
+ 8492 10430
+ 3541 6804
+ 8513 10432
= 10433 10354
spec 10400 9219 10401
refl 10431
law 10436
subst 10434 10430 10340 10435 10437
+ 3541 10354
+ 8513 10398
= 10439 10440
+ 8672 8
+ 8672 1
+ 5 10443
= 10442 10444
all 10445
spec 34 6802 2852
spec 10446 8492 10447
spec 10441 9219 10448
subst 10429 10431 10341 10438 10449
refl 10425
law 10451
subst 10428 10424 10341 10450 10452
+ 10347 1
+ 6802 10398
= 10454 10455
+ 3541 5
+ 10457 1
+ 3541 8
= 10458 10459
all 10460
spec 23 8007 2852
spec 10461 6802 10462
spec 10456 10215 10463
subst 10423 10425 10342 10453 10464
+ 10345 293
+ 10347 10337
= 10467 10454
= 10337 1
+ 9219 8492
+ 1 6804
= 10371 10471
spec 15 9219 2852
spec 10472 8492 10473
+ 9219 292
+ 6804 8558
= 10476 10371
refl 10475
law 10478
subst 10477 292 8492 8561 10479
+ 1 8558
= 10337 10481
refl 293
law 10483
subst 10482 291 9219 9568 10484
subst 10469 10475 10470 10480 10485
subst 10469 10470 10215 10474 10486
refl 10466
law 10488
subst 10468 293 10215 10487 10489
+ 1 10337
= 10338 10491
refl 10214
law 10493
subst 10492 10213 10345 10402 10494
subst 10339 10466 10421 10490 10495
subst 10339 10421 10342 10465 10496
subst 10339 10342 10216 10420 10497
mp 10217 10336 10498
mp 9974 10212 10499
mp 9812 9968 10500
intro 10501
intro 10502
gen 10503
gen 10504
gen 10505
gen 10506
gen 10507
gen 10508
gen 10509
gen 10510
mp 322 9807 10511
intro 10512
+ 323 291
+ 9825 10514
= 10515 1
* 223 5
* 224 1
+ 10517 10518
* 10308 17
* 528 5
+ 10520 10521
= 10522 1
* 224 5
+ 10524 10518
* 528 17
+ 10526 10521
= 10527 1
* 223 1
+ 10524 10529
* 10308 5
+ 10526 10531
= 10532 1
+ 7994 9219
+ 8492 10534
+ 3280 10535
+ 146 148
+ 10337 10537
= 1 10538
= 10538 1
+ 3280 7994
+ 10215 10541
+ 7994 7999
+ 10221 10543
= 10544 1
+ 3280 10534
+ 8492 10546
+ 7994 1
+ 8513 10548
+ 7994 10354
= 10549 10550
spec 10361 3280 10362
spec 10551 10534 10552
+ 9219 10541
+ 8492 10554
+ 6804 10543
+ 8513 10556
= 10557 10354
= 10556 1
+ 9219 7994
+ 3280 10560
+ 6804 7999
+ 7994 10562
= 10563 10548
spec 10472 7994 10473
refl 10561
law 10566
subst 10564 10560 10534 10565 10567
+ 6804 10548
+ 7994 10371
= 10569 10570
spec 10377 3280 10378
spec 10571 7994 10572
subst 10559 10561 10546 10568 10573
refl 10555
law 10575
subst 10558 10554 10546 10574 10576
spec 10386 10541 10392
subst 10545 10555 10547 10577 10578
subst 10545 10547 10536 10553 10579
+ 10215 294
+ 10221 10537
= 10582 10384
= 10537 1
+ 7994 3280
spec 8002 3280 8003
+ 7994 70
+ 7999 148
= 10588 8000
spec 7043 1 7044
refl 10587
law 10591
subst 10589 70 3280 10590 10592
+ 1 148
= 10537 10594
refl 294
law 10596
subst 10595 148 7994 8010 10597
subst 10584 10587 10585 10593 10598
subst 10584 10585 10541 10586 10599
refl 10581
law 10601
subst 10583 294 10541 10600 10602
+ 1 10537
= 10538 10604
refl 295
law 10606
subst 10605 293 10215 10487 10607
subst 10540 10581 10542 10603 10608
subst 10540 10542 10536 10580 10609
subst 10539 295 10536 10610 10607
+ 3280 8492
+ 10534 10612
+ 7999 6804
+ 7994 8513
+ 10614 10615
= 10616 1
+ 3280 10215
+ 7994 10618
+ 7994 10221
+ 7999 10620
= 10621 1
+ 7994 10215
+ 3280 10623
+ 7999 10221
+ 7994 10625
= 10626 10548
+ 7999 10354
+ 8513 8000
= 10628 10629
+ 9969 8
+ 5 10061
= 10631 10632
all 10633
spec 34 7994 2852
spec 10634 8492 10635
spec 10630 9219 10636
refl 10624
law 10638
subst 10627 10623 10535 10637 10639
+ 7999 10548
+ 7994 8000
= 10641 10642
spec 10634 3280 10635
spec 10643 10215 10644
subst 10622 10624 10536 10640 10645
+ 9219 10612
+ 7994 10647
+ 6804 10615
+ 7999 10649
= 10650 8000
= 10649 1
+ 3280 10470
+ 6804 8513
+ 7994 10654
= 10655 10548
refl 10653
law 10657
subst 10656 10470 10215 10474 10658
spec 10571 8492 10572
subst 10652 10653 10618 10659 10660
refl 10648
law 10662
subst 10651 10647 10618 10661 10663
+ 10614 1
+ 7999 10371
= 10665 10666
+ 9969 5
+ 10668 1
= 10669 10631
all 10670
spec 23 7994 2852
spec 10671 9219 10672
spec 10667 10612 10673
subst 10617 10648 10619 10664 10674
subst 10617 10619 10536 10646 10675
+ 10534 10529
+ 10614 10531
= 10678 10665
= 10531 1
+ 17 222
* 10681 1
+ 112 240
* 10683 5
= 10684 1
+ 70 292
+ 148 8558
= 10687 1
+ 3280 292
+ 7994 8558
= 10690 10548
refl 10689
law 10692
subst 10691 292 8492 8561 10693
= 10687 10481
refl 10686
law 10696
subst 10695 70 3280 10590 10697
subst 10688 10689 10612 10694 10698
* 10683 1
+ 288 6716
= 10700 10701
spec 9757 222 9758
spec 10702 1 10703
subst 10685 10686 10612 10699 10704
= 10531 64
spec 9176 17 9177
refl 10529
law 10708
subst 10706 223 10681 10707 10709
subst 10680 10682 10612 10705 10710
refl 10677
law 10712
subst 10679 10529 10612 10711 10713
+ 1 10531
= 10532 10715
= 10526 1
* 9703 5
* 9053 17
= 10719 1
+ 148 291
+ 146 6863
= 10722 1
+ 7994 291
+ 7999 6863
= 10725 8000
refl 10724
law 10727
subst 10726 291 9219 9568 10728
+ 1 6863
= 10722 10730
refl 10721
law 10732
subst 10731 148 7994 8010 10733
subst 10723 10724 10534 10729 10734
* 9053 1
+ 286 292
= 10736 10737
* 246 1
+ 292 59
= 10739 10740
all 10741
spec 80 112 2852
spec 10742 127 10743
spec 10738 5 10744
subst 10720 10721 10534 10735 10745
= 10526 3280
= 227 7140
spec 15 127 2852
spec 10748 112 10749
refl 10524
law 10751
subst 10747 224 9703 10750 10752
subst 10717 10718 10534 10746 10753
refl 10530
law 10755
subst 10716 10524 10534 10754 10756
subst 10533 10677 10613 10714 10757
subst 10533 10613 10536 10676 10758
subst 10533 10536 295 10611 10759
+ 10526 64
= 10527 10761
= 1 10308
refl 223
law 10764
subst 10763 223 224 2852 10765
refl 10525
law 10767
subst 10762 224 223 10766 10768
subst 10528 10530 295 10760 10769
+ 3280 10521
= 10522 10771
refl 10519
law 10773
subst 10772 223 224 2852 10774
subst 10523 10525 295 10770 10775
+ 1584 6802
+ 8007 10777
+ 1716 10778
= 1 10522
+ 1716 8007
+ 10777 10781
+ 333 3541
+ 10783 10340
= 10784 1
+ 1716 10345
+ 1584 10786
+ 9219 10347
+ 333 10788
= 10789 1
+ 1584 10345
+ 1716 10791
+ 333 10347
+ 9219 10793
+ 9219 1
= 10794 10795
+ 333 10352
+ 6802 6948
= 10797 10798
+ 1590 8
+ 5 9343
= 10800 10801
all 10802
spec 34 1584 2852
spec 10803 8007 10804
spec 10799 6802 10805
refl 10792
law 10807
subst 10796 10791 10778 10806 10808
+ 333 10795
+ 9219 6948
= 10810 10811
spec 10803 1716 10804
spec 10812 10345 10813
subst 10790 10792 10779 10809 10814
+ 6802 10781
+ 1584 10816
+ 3541 10340
+ 333 10818
= 10819 6948
= 10818 1
+ 1716 10213
+ 9219 10223
= 10823 10795
refl 10822
law 10825
subst 10824 10213 10345 10402 10826
+ 3541 10795
+ 9219 10398
= 10828 10829
spec 10446 1716 10447
spec 10830 8007 10831
subst 10821 10822 10786 10827 10832
refl 10817
law 10834
subst 10820 10816 10786 10833 10835
+ 10783 1
+ 333 10398
= 10837 10838
+ 1590 5
+ 10840 1
= 10841 10800
all 10842
spec 23 1584 2852
spec 10843 6802 10844
spec 10839 10781 10845
subst 10785 10817 10787 10836 10846
subst 10785 10787 10779 10815 10847
+ 10777 10518
+ 10783 10521
= 10850 10837
= 10521 1
* 9053 5
= 10853 1
+ 291 285
= 10855 1
+ 1716 286
+ 9219 285
= 10858 10795
refl 10857
law 10860
subst 10859 286 8007 9614 10861
= 10855 10409
spec 8008 1 8009
refl 9752
law 10865
subst 10863 288 1716 10864 10866
subst 10856 10857 10781 10862 10867
spec 10738 1 10744
subst 10854 9752 10781 10868 10869
= 10521 64
refl 10518
law 10872
subst 10871 224 9703 10750 10873
subst 10852 9751 10781 10870 10874
refl 10849
law 10876
subst 10851 10518 10781 10875 10877
+ 1 10521
= 10522 10879
= 10520 1
* 10681 5
* 10683 17
= 10883 1
+ 69 285
+ 323 305
= 10886 1
+ 1584 285
+ 333 305
= 10889 6948
refl 10888
law 10891
subst 10890 285 6802 6930 10892
+ 1 305
= 10886 10894
refl 10885
law 10896
subst 10895 69 1584 7045 10897
subst 10887 10888 10777 10893 10898
spec 10702 5 10703
subst 10884 10885 10777 10899 10900
= 10520 3280
refl 10517
law 10903
subst 10902 223 10681 10707 10904
subst 10881 10882 10777 10901 10905
subst 10880 10517 10777 10906 10774
subst 10523 10849 10782 10878 10907
subst 10523 10782 10779 10848 10908
subst 10780 10519 10779 10909 10774
+ 1716 1584
+ 10345 10911
+ 9219 333
+ 10347 10913
= 10914 1
+ 1716 10777
+ 8007 10916
+ 6802 10795
+ 9219 10352
= 10918 10919
+ 5 10398
= 10459 10921
all 10922
spec 34 8007 2852
spec 10923 1716 10924
spec 10920 10777 10925
+ 6802 10911
+ 8007 10927
+ 3541 10913
+ 6802 10929
= 10930 10352
= 10929 1
+ 6802 1584
+ 1716 10933
+ 3541 333
+ 9219 10935
= 10936 10795
spec 10400 1584 10401
refl 10934
law 10939
subst 10937 10933 10777 10938 10940
spec 10830 1584 10831
subst 10932 10934 10916 10941 10942
refl 10928
law 10944
subst 10931 10927 10916 10943 10945
spec 10456 10911 10463
subst 10915 10928 10917 10946 10947
subst 10915 10917 10779 10926 10948
+ 10345 289
+ 10347 10514
= 10951 10454
= 10514 1
+ 1584 1716
+ 1 333
= 6948 10955
spec 15 1584 2852
spec 10956 1716 10957
+ 1584 288
+ 333 291
= 10960 6948
refl 10959
law 10962
subst 10961 288 1716 10864 10963
+ 1 291
= 10514 10965
refl 289
law 10967
subst 10966 69 1584 7045 10968
subst 10953 10959 10954 10964 10969
subst 10953 10954 10911 10958 10970
refl 10950
law 10972
subst 10952 289 10911 10971 10973
+ 1 10514
= 10515 10975
refl 290
law 10977
subst 10976 287 10345 10415 10978
subst 10516 10950 10912 10974 10979
subst 10516 10912 10779 10949 10980
subst 10516 10779 10519 10910 10981
subst 10516 10519 295 10776 10982
intro 10983
gen 10984
gen 10985
gen 10986
gen 10987
gen 10988
gen 10989
mp 303 10513 10990
intro 10991
refl 113
law 10993
= 1 228
subst 10995 113 18 2852 10994
subst 6365 113 113 10994 10996
refl 18
law 10998
subst 6365 18 113 10997 10999
intro 11000
gen 11001
gen 11002
gen 11003
gen 11004
mp 284 10992 11005
intro 11006
+ 1582 0
= 11008 1
= 1582 1
s 380
s 11011
* 11012 59
+ 270 11013
* 11012 69
+ 1582 11015
= 11016 1
+ 64 7674
+ 64 11018
+ 269 11019
= 1 9181
= 9181 1
+ 64 64
+ 11023 7675
+ 1584 1584
+ 11025 6820
= 11026 1
+ 269 11018
+ 64 11028
+ 1584 7829
= 11030 7686
+ 333 8
+ 5 6948
= 11032 11033
all 11034
spec 34 64 2852
spec 11035 269 11036
spec 11031 11018 11037
+ 64 7675
+ 64 11039
+ 1584 6820
+ 1584 11041
= 11042 7685
spec 11031 7674 11037
refl 11040
law 11045
subst 11043 11039 11028 11044 11046
+ 11025 1
+ 1584 7685
= 11048 11049
+ 333 5
+ 11051 1
= 11052 11032
all 11053
spec 23 64 2852
spec 11054 64 11055
spec 11050 7675 11056
subst 11027 11040 11029 11047 11057
subst 11027 11029 11020 11038 11058
+ 11023 273
+ 11025 1494
= 11061 11048
refl 11060
law 11063
subst 11062 273 7675 7750 11064
+ 1 1494
= 9181 11066
= 1585 7685
refl 272
law 11069
subst 11068 59 64 7708 11070
refl 274
law 11072
subst 11067 272 11023 11071 11073
subst 11022 11060 11024 11065 11074
subst 11022 11024 11020 11059 11075
subst 11021 274 11020 11076 11073
+ 269 268
+ 64 11023
+ 64 11079
+ 11078 11080
+ 268 326
+ 1584 11025
+ 1584 11083
+ 11082 11084
= 11085 1
+ 268 11080
+ 269 11087
+ 326 11084
+ 268 11089
= 11090 7829
= 11089 1
+ 268 11079
+ 64 11093
+ 326 11083
+ 1584 11095
= 11096 7685
= 11095 1
+ 268 11023
+ 64 11099
+ 326 11025
+ 1584 11101
= 11102 7685
= 11101 1
+ 268 64
+ 64 11105
+ 326 1584
+ 1584 11107
= 11108 7685
= 7001 7704
spec 15 268 2852
spec 11110 64 11111
refl 11106
law 11113
subst 11109 11105 7673 11112 11114
+ 326 7685
+ 1584 7001
= 11116 11117
+ 5 9274
= 7022 11119
all 11120
spec 34 268 2852
spec 11121 64 11122
spec 11118 64 11123
subst 11104 11106 7674 11115 11124
refl 11100
law 11126
subst 11103 11099 7674 11125 11127
spec 11118 11023 11123
subst 11098 11100 11018 11128 11129
refl 11094
law 11131
subst 11097 11093 11018 11130 11132
spec 11118 11079 11123
subst 11092 11094 11019 11133 11134
refl 11088
law 11136
subst 11091 11087 11019 11135 11137
+ 11082 1
+ 268 7001
= 11139 11140
spec 7692 268 7693
spec 11141 11080 11142
subst 11086 11088 11020 11138 11143
+ 11078 11013
+ 11082 11015
= 11146 11139
= 11015 1
+ 51 6065
+ 51 11149
* 11150 64
* 11150 1584
= 11152 1
* 51 64
* 11149 64
+ 11154 11155
* 51 1584
* 11149 1584
+ 11157 11158
= 11159 1
+ 64 11155
+ 1584 11158
= 11162 7685
= 11158 1
* 6065 64
+ 11154 11165
* 6065 1584
+ 11157 11167
= 11168 1
+ 64 11165
+ 1584 11167
= 11171 7685
= 11167 1
+ 11154 11154
+ 11157 11157
= 11175 1
+ 64 11154
+ 1584 11157
= 11178 7685
spec 56 64 2852
refl 11177
law 11181
subst 11179 11154 64 11180 11182
+ 1 11157
= 11175 11184
refl 11174
law 11186
subst 11185 11154 64 11180 11187
subst 11176 11177 11023 11183 11188
* 6065 1
+ 55 55
= 11190 11191
spec 8172 51 8173
spec 11192 64 11193
subst 11173 11174 11023 11189 11194
refl 11170
law 11196
subst 11172 11165 11023 11195 11197
+ 1 11167
= 11168 11199
refl 11166
law 11201
subst 11200 11154 64 11180 11202
subst 11169 11170 11079 11198 11203
* 11149 1
+ 55 11190
= 11205 11206
spec 8172 6065 8173
spec 11207 64 11208
subst 11164 11166 11079 11204 11209
refl 11161
law 11211
subst 11163 11155 11079 11210 11212
+ 1 11158
= 11159 11214
refl 11156
law 11216
subst 11215 11154 64 11180 11217
subst 11160 11161 11080 11213 11218
* 11150 1
+ 55 11205
= 11220 11221
spec 8172 11149 8173
spec 11222 64 11223
subst 11153 11156 11080 11219 11224
* 11150 59
* 11150 69
= 11227 11220
refl 11226
law 11229
subst 11228 59 64 7708 11230
* 1 69
= 11015 11232
= 11012 1
+ 11149 51
= 11235 1
+ 6065 51
+ 51 11237
= 11238 396
+ 6065 1
+ 51 396
= 11240 11241
+ 357 1
+ 51 8
= 11243 11244
all 11245
spec 23 51 2852
spec 11246 51 11247
spec 11242 51 11248
refl 11238
law 11250
subst 11239 11237 11149 11249 11251
+ 11149 1
+ 51 11240
= 11253 11254
spec 11246 6065 11247
spec 11255 51 11256
subst 11236 11238 11150 11252 11257
s 11149
= 1 11235
+ 11149 0
s 11261
= 11262 184
add0 11149
law 11264
refl 11262
law 11266
subst 11263 11261 11149 11265 11267
addS 11149 0
law 11269
subst 11236 11262 11259 11268 11270
refl 11235
law 11272
subst 11260 11235 11259 11271 11273
= 11012 184
= 11011 1
s 6065
= 1 11237
= 11237 1
+ 6065 0
s 11280
= 11281 184
add0 6065
law 11283
refl 11281
law 11285
subst 11282 11280 6065 11284 11286
addS 6065 0
law 11288
subst 11279 11281 11277 11287 11289
refl 11237
law 11291
subst 11278 11237 11277 11290 11292
= 11011 184
refl 11011
law 11295
subst 11294 380 6065 6080 11296
subst 11276 11277 11237 11293 11297
subst 11276 11237 11149 11249 11298
refl 11012
law 11300
subst 11275 11011 11149 11299 11301
subst 11234 11259 11235 11274 11302
subst 11234 11235 11150 11258 11303
refl 11013
law 11305
subst 11233 11012 11150 11304 11306
subst 11148 11226 11151 11231 11307
subst 11148 11151 11080 11225 11308
refl 11145
law 11310
subst 11147 11013 11080 11309 11311
+ 1 11015
= 11016 11313
spec 11110 269 11111
refl 11014
law 11316
subst 11314 270 11078 11315 11317
subst 11017 11145 11081 11312 11318
subst 11017 11081 11020 11144 11319
subst 11017 11020 274 11077 11320
* 11012 1
+ 1582 11322
= 1582 11323
subst 8381 59 0 2852 8383
* 11012 0
+ 270 11326
+ 1582 11326
= 1 11328
= 11328 1
+ 11078 0
add0 11078
law 11332
+ 11078 11326
+ 11082 11326
= 11335 11139
= 11326 1
* 11150 0
mul0 11150
law 11339
* 1 0
= 11326 11341
refl 11326
law 11343
subst 11342 11012 11150 11304 11344
subst 11337 11338 0 11340 11345
refl 11334
law 11347
subst 11336 11326 0 11346 11348
+ 1 11326
= 11328 11350
refl 11327
law 11352
subst 11351 270 11078 11315 11353
subst 11330 11334 11331 11349 11354
subst 11330 11331 11078 11333 11355
subst 11329 11327 11078 11356 11353
subst 11010 11078 11327 11357 11315
subst 11324 0 59 11325 11358
subst 11010 11014 274 11321 11359
= 1 1582
refl 270
law 11362
subst 11361 270 11078 11315 11363
= 11008 9230
refl 271
law 11366
subst 11365 270 11078 11315 11367
subst 11009 11331 11078 11333 11368
subst 11009 11078 270 11364 11369
subst 11009 270 274 11360 11370
intro 11371
gen 11372
gen 11373
mp 278 11007 11374
intro 11375
= 7011 1
spec 8181 1 8182
subst 6365 113 260 11378 10996
= 1 341
subst 11380 18 259 7096 10999
subst 11377 18 260 11379 11381
intro 11382
gen 11383
gen 11384
gen 11385
gen 11386
mp 266 11376 11387
intro 11388
+ 3551 246
= 11390 1
+ 239 113
+ 9904 228
= 11393 1
+ 241 113
+ 805 228
= 11396 1
+ 241 18
+ 805 341
= 11399 1
+ 17 9055
+ 5 11401
+ 243 245
= 1 11403
= 11403 1
+ 17 240
+ 5 222
+ 11406 11407
+ 112 238
+ 11409 11406
= 11410 1
+ 5 9055
+ 17 11412
+ 112 25
+ 17 113
= 11414 11415
+ 127 8
+ 5 128
= 11417 11418
all 11419
spec 34 17 2852
spec 11420 5 11421
spec 11416 9055 11422
+ 240 11407
+ 17 11424
+ 238 11406
+ 112 11426
= 11427 113
= 11426 1
+ 5 241
+ 17 805
= 11431 25
+ 238 1
+ 1 238
= 11433 11434
spec 15 240 2852
spec 11435 222 11436
refl 11430
law 11438
subst 11432 241 9055 11437 11439
+ 238 25
+ 17 11433
= 11441 11442
+ 455 8
+ 455 1
+ 5 11445
= 11444 11446
all 11447
spec 34 240 2852
spec 11448 5 11449
spec 11443 222 11450
subst 11429 11430 11412 11440 11451
refl 11425
law 11453
subst 11428 11424 11412 11452 11454
+ 11409 1
+ 112 11433
= 11456 11457
+ 228 1
= 11459 11417
all 11460
spec 23 17 2852
spec 11461 240 11462
spec 11458 11407 11463
subst 11411 11425 11413 11455 11464
subst 11411 11413 11402 11423 11465
+ 11406 246
+ 11409 245
= 11468 11456
spec 9176 5 9177
refl 11467
law 11471
subst 11469 246 11407 11470 11472
+ 1 245
= 11403 11474
spec 11435 17 11436
refl 247
law 11477
subst 11475 245 11406 11476 11478
subst 11405 11467 11408 11473 11479
subst 11405 11408 11402 11466 11480
subst 11404 247 11402 11481 11478
+ 9055 259
+ 9067 7011
= 11484 1
+ 5 11406
+ 222 11486
+ 17 11409
+ 240 11488
= 11489 1
+ 222 11406
+ 5 11491
+ 240 11409
+ 17 11493
= 11494 25
+ 240 113
+ 112 6097
= 11496 11497
+ 238 8
+ 5 11433
= 11499 11500
all 11501
spec 34 222 2852
spec 11502 17 11503
spec 11498 240 11504
refl 11492
law 11506
subst 11495 11491 11401 11505 11507
+ 240 25
+ 17 6097
= 11509 11510
spec 11502 5 11503
spec 11511 11406 11512
subst 11490 11492 11402 11508 11513
+ 240 259
+ 222 11515
+ 238 7011
+ 240 11517
= 11518 6097
= 11517 1
+ 5 245
+ 17 243
= 11522 25
refl 11521
law 11524
subst 11523 245 11406 11476 11525
spec 11443 17 11450
subst 11520 11521 11486 11526 11527
refl 11516
law 11529
subst 11519 11515 11486 11528 11530
+ 9067 1
+ 240 11433
= 11532 11533
+ 238 5
+ 11535 1
= 11536 11499
all 11537
spec 23 222 2852
spec 11538 240 11539
spec 11534 259 11540
subst 11485 11516 11487 11531 11541
subst 11485 11487 11402 11514 11542
+ 9055 18
+ 9067 341
= 11545 11532
refl 11544
law 11547
subst 11546 18 259 7096 11548
+ 1 341
= 11399 11550
refl 11398
law 11552
subst 11551 241 9055 11437 11553
subst 11400 11544 11483 11549 11554
subst 11400 11483 11402 11543 11555
subst 11400 11402 247 11482 11556
+ 805 1
= 11558 11399
subst 11559 18 113 10996 11553
subst 11397 11398 247 11557 11560
+ 1 228
= 11562 11396
= 1 9904
refl 239
law 11565
subst 11564 239 241 2852 11566
refl 11395
law 11568
subst 11563 241 239 11567 11569
subst 11394 11395 247 11561 11570
+ 127 238
+ 112 11572
+ 1 11573
= 1 11393
+ 11572 260
+ 222 455
+ 5 127
+ 11577 11578
= 11579 1
+ 1 11409
+ 127 11581
+ 127 455
+ 5 11583
+ 222 11584
= 11585 1
+ 127 11409
+ 1 11587
+ 222 11583
+ 5 11589
= 11590 8
+ 222 128
+ 127 227
= 11592 11593
+ 240 8
+ 5 6097
= 11595 11596
all 11597
spec 34 127 2852
spec 11598 112 11599
spec 11594 238 11600
refl 11588
law 11602
subst 11591 11587 11573 11601 11603
+ 222 8
+ 5 227
= 11605 11606
spec 11598 1 11599
spec 11607 11409 11608
subst 11586 11588 11574 11604 11609
+ 238 260
+ 127 11611
+ 455 11578
+ 222 11613
= 11614 227
= 11613 1
+ 1 243
+ 5 3551
= 11618 8
+ 1 455
= 11445 11620
spec 15 238 2852
spec 11621 112 11622
refl 11617
law 11624
subst 11619 243 11409 11623 11625
+ 457 8
+ 457 1
+ 5 11628
= 11627 11629
all 11630
spec 34 238 2852
spec 11631 1 11632
spec 11447 112 11633
subst 11616 11617 11581 11626 11634
refl 11612
law 11636
subst 11615 11611 11581 11635 11637
+ 11577 1
+ 222 11445
= 11639 11640
+ 240 5
+ 11642 1
= 11643 11595
all 11644
spec 23 127 2852
spec 11645 238 11646
spec 11641 260 11647
subst 11580 11612 11582 11638 11648
subst 11580 11582 11574 11610 11649
+ 11572 113
+ 11577 228
= 11652 11639
refl 11651
law 11654
subst 11653 113 260 11378 11655
= 11393 11562
spec 11621 127 11622
refl 11392
law 11659
subst 11657 239 11572 11658 11660
subst 11394 11651 11576 11656 11661
subst 11394 11576 11574 11650 11662
subst 11575 11392 11574 11663 11660
+ 11409 8180
+ 11583 11407
= 11666 1
+ 1 11572
+ 112 11668
all 11607
spec 34 112 2852
spec 11670 1 11671
spec 11419 11572 11672
+ 238 8180
+ 112 11674
+ 455 11407
+ 127 11676
= 11677 128
= 11676 1
+ 1 239
+ 5 9904
= 11681 8
refl 11680
law 11683
subst 11682 239 11572 11658 11684
spec 11447 127 11633
subst 11679 11680 11668 11685 11686
refl 11675
law 11688
subst 11678 11674 11668 11687 11689
+ 11583 1
+ 127 11445
= 11691 11692
+ 246 1
= 11694 11605
all 11695
spec 23 112 2852
spec 11696 238 11697
spec 11693 8180 11698
subst 11667 11675 11669 11690 11699
subst 11667 11669 11574 11673 11700
+ 11409 128
+ 11583 246
= 11703 11691
spec 10748 1 10749
refl 11702
law 11706
subst 11704 128 8180 11705 11707
+ 1 246
= 11390 11709
refl 244
law 11711
subst 11710 243 11409 11623 11712
subst 11391 11702 11665 11708 11713
subst 11391 11665 11574 11701 11714
subst 11391 11574 11392 11664 11715
subst 11391 11392 247 11571 11716
intro 11717
intro 11718
gen 11719
gen 11720
gen 11721
gen 11722
gen 11723
gen 11724
gen 11725
gen 11726
mp 258 11389 11727
intro 11728
+ 227 341
+ 228 341
= 11730 11731
+ 223 1
= 11643 11733
= 11642 223
imp 11734 11735
+ 6217 1
= 11737 8
= 6217 5
imp 11738 11739
all 11740
spec 40 227 2852
spec 11741 228 11742
spec 11736 341 11743
mp 11732 11744 2852
intro 11745
+ 11642 224
= 11747 1
+ 223 113
+ 10308 228
= 11750 1
+ 224 18
+ 528 341
= 11753 1
+ 17 9703
+ 5 11755
+ 223 224
= 1 11757
= 11757 1
+ 11578 7011
+ 10681 9703
= 11761 1
+ 127 7011
+ 5 11763
+ 222 9703
+ 17 11765
= 11766 25
= 11765 1
+ 17 224
+ 112 528
= 11770 113
refl 11769
law 11772
subst 11771 224 9703 10750 11773
+ 222 113
+ 112 227
= 11775 11776
spec 11598 17 11599
spec 11777 112 11778
subst 11768 11769 11755 11774 11779
refl 11764
law 11781
subst 11767 11763 11755 11780 11782
+ 10681 1
+ 17 227
= 11784 11785
+ 135 1
+ 112 8
= 11787 11788
all 11789
spec 23 5 2852
spec 11790 127 11791
spec 11786 7011 11792
subst 11762 11764 11756 11783 11793
+ 11578 341
+ 10681 224
= 11796 11784
refl 11795
law 11798
subst 11797 341 7011 9765 11799
+ 1 224
= 11757 11801
spec 10748 5 10749
refl 11731
law 11804
subst 11802 228 11578 11803 11805
subst 11759 11795 11760 11800 11806
subst 11759 11760 11756 11794 11807
subst 11758 11731 11756 11808 11805
+ 9703 259
+ 9053 7011
= 11811 1
+ 17 127
+ 5 11813
+ 112 11814
+ 112 222
+ 17 11816
+ 127 11817
= 11818 1
+ 112 11813
+ 5 11820
+ 127 11816
+ 17 11822
= 11823 25
+ 127 113
+ 112 128
= 11825 11826
spec 11670 17 11671
spec 11827 127 11828
refl 11821
law 11830
subst 11824 11820 11755 11829 11831
+ 127 25
+ 17 128
= 11833 11834
spec 11670 5 11671
spec 11835 11813 11836
subst 11819 11821 11756 11832 11837
+ 127 259
+ 112 11839
+ 222 7011
+ 127 11841
= 11842 128
= 11841 1
+ 5 133
+ 222 112
+ 17 11846
= 11847 25
spec 10748 17 10749
refl 11845
law 11850
subst 11848 133 11813 11849 11851
+ 222 25
= 11853 11785
spec 11598 5 11599
spec 11854 17 11855
subst 11844 11845 11814 11852 11856
refl 11840
law 11858
subst 11843 11839 11814 11857 11859
+ 9053 1
= 11861 11593
spec 11696 127 11697
spec 11862 259 11863
subst 11812 11840 11815 11860 11864
subst 11812 11815 11756 11838 11865
+ 9703 18
+ 9053 341
= 11868 11861
refl 11867
law 11870
subst 11869 18 259 7096 11871
= 11753 11550
refl 11752
law 11874
subst 11873 224 9703 10750 11875
subst 11754 11867 11810 11872 11876
subst 11754 11810 11756 11866 11877
subst 11754 11756 11731 11809 11878
= 11562 11753
+ 528 1
= 11881 11753
subst 11882 18 113 10996 11875
subst 11880 224 223 10766 11883
subst 11751 11752 11731 11879 11884
+ 1 11817
= 1 11750
+ 10681 260
+ 10683 11578
= 11889 1
+ 1 11816
+ 17 11891
+ 5 113
= 11788 11893
spec 11420 1 11421
spec 11894 11816 11895
+ 222 260
+ 17 11897
+ 240 11578
+ 112 11899
= 11900 113
= 11899 1
+ 1 11846
+ 5 3305
= 11904 8
spec 9176 112 9177
refl 11903
law 11907
subst 11905 11846 11816 11906 11908
spec 11502 1 11503
spec 11597 112 11910
subst 11902 11903 11891 11909 11911
refl 11898
law 11913
subst 11901 11897 11891 11912 11914
+ 10683 1
= 11916 11497
spec 11461 222 11462
spec 11917 260 11918
subst 11890 11898 11892 11915 11919
subst 11890 11892 11886 11896 11920
+ 10681 113
+ 10683 228
= 11923 11916
refl 11922
law 11925
subst 11924 113 260 11378 11926
= 11750 11562
refl 11749
law 11929
subst 11928 223 10681 10707 11930
subst 11751 11922 11888 11927 11931
subst 11751 11888 11886 11921 11932
subst 11887 11749 11886 11933 11930
+ 7140 7011
+ 5 240
+ 11936 9703
= 11937 1
+ 1 11841
+ 240 9703
+ 5 11940
= 11941 8
= 11940 1
+ 112 3305
= 11944 113
refl 11847
law 11946
subst 11945 11846 11816 11906 11947
spec 11498 112 11504
subst 11943 11847 11817 11948 11949
refl 11939
law 11951
subst 11942 11841 11817 11950 11952
+ 11936 1
= 11954 11596
spec 23 1 2852
spec 22 222 11956
spec 11955 7011 11957
subst 11938 11939 11886 11953 11958
+ 7140 341
+ 11936 224
= 11961 11954
refl 11960
law 11963
subst 11962 341 7011 9765 11964
= 11747 11801
spec 9176 1 9177
refl 11730
law 11968
subst 11966 227 7140 11967 11969
subst 11748 11960 11935 11965 11970
subst 11748 11935 11886 11959 11971
subst 11748 11886 11749 11934 11972
subst 11748 11749 11731 11885 11973
mp 11732 11746 11974
intro 11975
intro 11976
gen 11977
gen 11978
gen 11979
gen 11980
gen 11981
gen 11982
mp 237 11729 11983
intro 11984
imp 117 89
= 212 211
= 113 127
imp 11988 89
all 11989
imp 11990 89
= 211 8402
= 17 112
imp 11992 11993
imp 11991 11994
= 128 17
imp 11996 89
all 11997
imp 11998 89
= 8402 212
= 112 5
imp 12000 12001
imp 11999 12002
all 12003
spec 217 5 2852
spec 12004 17 12005
spec 11995 1 12006
imp 6348 89
imp 12008 6398
spec 197 17 2852
spec 12009 5 12010
mp 11986 12011 2852
mp 6394 12007 12012
= 1 8415
subst 12014 211 212 2852 8428
mp 11987 12013 12015
subst 6330 5 17 12016 6332
mp 37 2852 12017
intro 12018
= 8402 211
= 112 17
imp 12020 12021
imp 132 12022
= 227 17
imp 12024 89
all 12025
imp 12026 89
imp 12027 8408
all 12028
spec 217 17 2852
spec 12029 5 12030
spec 12023 1 12031
mp 117 12032 2852
mp 213 12033 2852
mp 37 2852 12034
intro 12035
mp 11986 12019 12036
intro 12037
dne 12038
intro 12039
gen 12040
gen 12041
gen 12042
mp 221 11985 12043
intro 12044
* 1 6
= 12046 0
= 127 128
= 1 8189
refl 8187
law 12050
subst 12049 8187 112 8193 12051
subst 12048 0 1 8302 12052
subst 1434 113 17 2852 12053
intro 12054
+ 64 1
= 12056 0
= 7685 0
imp 12058 182
spec 209 64 2852
spec 12059 1 12060
+ 1584 5
= 12062 1
* 5 159
= 1 12064
mulS 1 5
law 12066
refl 12046
law 12068
subst 12065 12046 12056 12067 12069
subst 12063 12046 0 2852 12070
mp 12057 12061 12071
mp 182 12055 12072
intro 12073
+ 8415 12046
+ 8415 0
= 12075 12076
+ 1 12064
= 12078 9230
= 12064 0
imp 12079 12080
* 17 610
+ 1 12082
= 12083 13
= 12082 5
imp 12084 12085
all 12086
spec 46 12046 2852
spec 12087 0 12088
spec 12081 8415 12089
* 127 159
+ 12091 12064
= 12092 1
* 113 6
* 228 159
= 12095 1
* 17 6
* 112 159
= 12098 1
+ 12091 0
= 1 12100
add0 8415
law 12102
refl 12076
law 12104
subst 12101 12076 8415 12103 12105
= 1 12091
refl 8415
law 12108
subst 12107 8415 12097 2852 12109
subst 12099 8415 12076 12106 12110
* 1 159
= 12095 12112
refl 12094
law 12114
subst 12113 113 17 2852 12115
subst 12096 12097 12076 12111 12116
+ 7994 112
+ 64 12118
+ 1 12119
= 1 12095
* 260 357
* 11578 8282
= 12123 1
+ 1 64
+ 12125 12118
+ 5 1584
+ 12127 1
+ 5 7685
= 12128 12129
spec 22 64 11956
spec 12130 12118 12131
* 1 357
* 112 357
+ 12133 12134
* 5 8282
* 127 8282
+ 12136 12137
= 12138 1
+ 12125 12134
+ 12127 12137
= 12141 12128
= 12137 1
+ 112 7994
spec 8181 7994 8182
* 112 51
+ 12146 148
* 127 51
+ 12148 146
= 12149 1
+ 112 148
+ 127 146
= 12152 128
refl 12151
law 12154
subst 12153 148 7994 8010 12155
= 12149 8159
spec 53 112 2852
refl 12147
law 12159
subst 12157 12146 112 12158 12160
subst 12150 12151 12144 12156 12161
* 127 396
+ 12148 286
= 12163 12164
spec 9732 51 9733
spec 12165 5 12166
subst 12143 12147 12144 12162 12167
subst 12143 12144 12118 12145 12168
refl 12140
law 12170
subst 12142 12134 12118 12169 12171
+ 1 12137
= 12138 12173
= 12136 1
+ 52 64
* 5 51
+ 12177 1584
+ 1 1584
= 12178 12179
spec 53 1 2852
refl 12176
law 12182
subst 12180 52 1 12181 12183
* 5 396
+ 12177 59
= 12185 12186
spec 73 51 7723
spec 12187 5 12188
subst 12175 12176 12125 12184 12189
refl 12135
law 12191
subst 12174 12133 12125 12190 12192
subst 12139 12140 12126 12172 12193
* 11578 1
+ 59 286
= 12195 12196
spec 79 112 7733
spec 12197 357 12198
subst 12124 12135 12126 12194 12199
subst 12124 12126 12120 12132 12200
* 260 6
* 11578 159
= 12203 12195
+ 5 51
spec 7740 51 7741
+ 17 51
= 1 12207
= 12207 1
s 8338
s 8336
= 12211 184
refl 12210
law 12213
subst 12212 8338 5 8340 12214
addS 5 0
law 12216
subst 12209 12210 6 12215 12217
refl 12205
law 12219
subst 12208 12205 6 12218 12220
subst 6325 12205 357 12206 12221
refl 12202
law 12223
subst 12204 6 357 12222 12224
subst 12113 113 260 11378 12115
subst 12096 12202 12122 12225 12226
subst 12096 12122 12120 12201 12227
subst 12121 12094 12120 12228 12115
+ 12118 12125
+ 7999 127
+ 12231 12127
= 12232 1
+ 64 112
+ 1 12234
+ 7994 12235
+ 1584 127
+ 5 12237
+ 7999 12238
= 12239 1
+ 7994 12234
+ 1 12241
+ 7999 12237
+ 5 12243
= 12244 8
+ 7999 7685
+ 1584 8000
= 12246 12247
spec 10634 64 10635
spec 12248 112 12249
refl 12242
law 12251
subst 12245 12241 12119 12250 12252
+ 7999 8
+ 5 8000
= 12254 12255
spec 10634 1 10635
spec 12256 12234 12257
subst 12240 12242 12120 12253 12258
+ 112 12125
+ 7994 12260
+ 127 12127
+ 7999 12262
= 12263 8000
= 12262 1
+ 112 64
+ 1 12266
+ 127 1584
+ 5 12268
= 12269 8
spec 8181 64 8182
refl 12267
law 12272
subst 12270 12266 12234 12271 12273
spec 11419 64 11672
subst 12265 12267 12235 12274 12275
refl 12261
law 12277
subst 12264 12260 12235 12276 12278
+ 12231 1
+ 7999 128
= 12280 12281
spec 10671 112 10672
spec 12282 12125 12283
subst 12233 12261 12236 12279 12284
subst 12233 12236 12120 12259 12285
+ 12118 12046
+ 12231 12064
= 12288 12280
= 12064 1
= 12064 59
subst 12291 6 357 12222 12069
subst 12290 12133 12125 12190 12292
refl 12287
law 12294
subst 12289 12046 12125 12293 12295
= 12092 12078
= 12091 1
= 12091 286
subst 12299 6 357 12222 12109
subst 12298 12134 12118 12169 12300
refl 12075
law 12302
subst 12297 8415 12118 12301 12303
subst 12093 12287 12230 12296 12304
subst 12093 12230 12120 12286 12305
subst 12093 12120 12094 12229 12306
subst 12093 12094 12076 12117 12307
mp 12077 12090 12308
mp 12047 12074 12309
mp 12021 2852 12310
intro 12311
gen 12312
mp 116 2852 12313
intro 12314
dne 12315
intro 12316
intro 12317
gen 12318
gen 12319
gen 12320
mp 218 12045 12321
intro 12322
+ 5 184
= 12324 0
= 184 0
imp 12325 12326
imp 208 12327
all 12328
= 9230 0
= 0 0
imp 12330 12331
ind 208
intro 6373
mp 12332 12333 12334
= 9 0
nz 8
law 12337
s 18
= 12339 1
+ 17 6
= 1 12341
addS 5 1
law 12343
refl 12324
law 12345
subst 12342 12324 9 12344 12346
subst 12340 12324 0 2852 12347
mp 12336 12338 12348
intro 12349
dne 12350
intro 12351
intro 12352
gen 12353
mp 12329 12335 12354
gen 12355
mp 210 12323 12356
intro 12357
= 160 17
imp 12359 89
all 12360
imp 12361 89
spec 172 5 2852
spec 6320 1 6321
spec 4011 5 12364
imp 8331 89
imp 12366 4009
imp 121 12367
spec 201 5 2852
spec 12368 1 12369
mp 108 12370 2852
mp 178 12371 2852
mp 177 12365 12372
mp 195 12373 2852
mp 12362 12363 12374
intro 12375
dne 12376
intro 12377
intro 12378
gen 12379
gen 12380
mp 206 12358 12381
intro 12382
spec 393 1 2852
+ 390 5
= 12385 1
= 1 112
= 1 133
refl 135
law 12389
subst 12388 135 17 2852 12390
subst 12387 17 135 12391 6385
= 12385 128
+ 51 260
+ 112 184
+ 127 6
= 1 12396
= 12396 1
+ 112 396
+ 127 357
= 12400 1
+ 51 113
+ 51 228
= 12403 396
refl 12402
law 12405
subst 12404 113 260 11378 12406
+ 127 396
+ 51 128
= 12408 12409
spec 11670 51 11671
spec 12410 1 12411
subst 12401 12402 12394 12407 12412
= 12396 128
= 6 1
= 1 12205
= 12205 1
s 9230
= 12210 184
add0 1
law 12420
refl 12418
law 12422
subst 12419 9230 1 12421 12423
addS 1 0
law 12425
subst 12417 12418 184 12424 12426
refl 8005
law 12428
subst 12416 8005 184 12427 12429
subst 12415 8005 396 8464 12430
refl 12395
law 12432
subst 12414 184 396 12431 12433
subst 12398 12399 12394 12413 12434
subst 12397 12395 12394 12435 12433
+ 431 1
+ 1512 5
= 12438 1
+ 1512 1
= 12440 12409
spec 11246 112 11247
spec 12441 1 12442
subst 12439 12402 12394 12407 12443
= 12385 13
refl 611
law 12446
subst 12445 610 431 8203 12447
subst 12386 12437 12394 12444 12448
subst 12386 12394 12395 12436 12449
subst 12393 184 5 8426 12450
subst 12386 135 17 12392 12451
mp 4002 12384 12452
intro 12453
mp 395 2852 12454
intro 12455
gen 12456
mp 187 8399 12457
intro 12458
dne 12459
mp 4005 2852 12460
intro 12461
= 112 113
= 1 8187
refl 8336
law 12465
subst 12464 8336 17 6367 12466
subst 12463 0 1 8302 12467
subst 6380 25 5 2852 12468
mp 37 2852 12469
intro 12470
dne 12471
mp 4005 2852 12472
intro 12473
mp 183 12462 12474
intro 12475
dne 12476
mp 4005 2852 12477
intro 12478
gen 12479
mp 107 2852 12480
intro 12481
dne 12482
intro 12483
intro 12484
gen 12485
gen 12486
mp 202 12383 12487
intro 12488
imp 177 89
= 8 159
imp 12491 89
all 12492
imp 12493 89
imp 12490 12494
all 12495
imp 197 12496
all 12497
imp 97 89
imp 12499 7259
all 12500
ind 197
mp 97 2852 7180
intro 12503
dne 12504
intro 12505
gen 12506
mp 12501 12502 12507
= 25 610
imp 12509 89
all 12510
imp 12511 89
= 8 390
imp 12513 89
all 12514
imp 12515 89
spec 165 17 4016
imp 121 89
spec 12009 1 2852
= 391 6
imp 12520 89
all 12521
imp 12522 89
imp 6348 12523
spec 166 17 2852
spec 12524 1 12525
mp 121 12526 2852
subst 6317 184 5 8426 12527
mp 4005 2852 12528
intro 12529
mp 12518 12519 12530
mp 3299 12517 12531
subst 12516 184 5 8426 12532
mp 12512 2852 12533
intro 12534
gen 12535
mp 187 8399 12536
intro 12537
dne 12538
mp 12494 2852 12539
intro 12540
= 8 610
imp 12542 89
all 12543
imp 12544 89
spec 97 6 2852
subst 12545 0 1 8302 12546
mp 12494 2852 12547
intro 12548
mp 183 12541 12549
intro 12550
dne 12551
intro 12552
gen 12553
intro 12554
gen 12555
mp 12498 12508 12556
mp 198 12489 12557
intro 12558
imp 12326 89
= 6 184
imp 12561 89
all 12562
imp 12563 89
imp 12560 12564
imp 189 12565
all 12566
imp 12331 89
= 0 184
imp 12569 89
all 12570
imp 12571 89
imp 12568 12572
ind 189
mp 12331 2852 6373
intro 12575
dne 12576
intro 12577
mp 12573 12574 12578
= 184 184
spec 12562 1 2852
refl 184
law 12582
mp 12580 12581 12583
intro 12584
intro 12585
intro 12586
gen 12587
mp 12567 12579 12588
mp 190 12559 12589
intro 12590
mp 177 12365 2852
spec 109 5 7263
subst 6330 5 1 2852 6332
mp 8299 12593 12594
mp 195 12592 12595
mp 12362 12363 12596
intro 12597
intro 12598
gen 12599
gen 12600
mp 181 12591 12601
intro 12602
nz 1
law 12604
= 12324 8338
+ 1 6
= 12607 9230
= 6 0
imp 12608 12609
+ 1 159
= 12611 13
= 159 5
imp 12612 12613
all 12614
spec 46 184 2852
spec 12615 0 12616
spec 12610 5 12617
= 12341 1
+ 159 5
= 12620 1
subst 12621 5 8338 8343 2852
+ 51 13
= 1 12620
+ 8282 5
= 12625 1
+ 51 18
= 12627 396
refl 11244
law 12629
subst 12628 8 13 7742 12630
+ 8282 1
+ 51 25
= 12632 12633
spec 11246 5 11247
spec 12634 1 12635
subst 12626 11244 12623 12631 12636
= 12620 13
refl 7
law 12639
subst 12638 6 357 12222 12640
subst 12621 11243 12623 12637 12641
subst 12624 7 12623 12642 12640
+ 5 396
+ 17 357
= 12645 1
+ 17 396
= 12647 12633
all 11894
spec 34 5 2852
spec 12649 51 12650
spec 12648 1 12651
subst 12646 11244 12623 12631 12652
= 12341 25
subst 12654 184 396 12431 12346
subst 12619 12644 12623 12653 12655
subst 12619 12623 7 12643 12656
subst 12619 7 8338 12622 12657
mp 12606 12618 12658
mp 12326 12605 12659
mp 89 2852 12660
intro 12661
gen 12662
mp 170 2852 12663
intro 12664
dne 12665
intro 12666
gen 12667
mp 173 12603 12668
intro 12669
= 611 159
imp 12671 89
all 12672
imp 12673 89
spec 12672 1 2852
+ 610 5
= 12676 184
= 1 135
refl 25
law 12679
subst 12678 25 5 2852 12680
subst 6330 5 25 12681 6332
= 12676 1
+ 51 42
s 25
s 135
= 1 12686
= 12686 1
+ 42 51
+ 5 112
+ 12690 51
= 12691 1
+ 1 8282
= 12644 11244
spec 34 1 2852
spec 33 51 12695
spec 12694 17 12696
+ 1 12207
+ 5 8179
= 12699 8
spec 7094 51 7095
refl 12698
law 12702
subst 12700 12207 8282 12701 12703
+ 12690 1
= 12705 11893
spec 22 17 11956
spec 12706 51 12707
subst 12692 12698 12693 12704 12708
subst 12692 12693 12684 12697 12709
s 42
= 1 12691
+ 42 0
s 12713
+ 12690 0
s 12715
= 12716 184
add0 42
law 12718
refl 12714
law 12720
subst 12717 12713 42 12719 12721
addS 42 0
law 12723
subst 12692 12714 12711 12722 12724
refl 12689
law 12726
subst 12712 12689 12711 12725 12727
= 12686 184
spec 7094 1 7095
refl 12685
law 12731
subst 12729 25 42 12730 12732
subst 12688 12711 12689 12728 12733
subst 12688 12689 12684 12710 12734
subst 12687 12685 12684 12735 12732
+ 431 5
= 12737 1
+ 51 135
= 12739 396
refl 12633
law 12741
subst 12740 25 42 12730 12742
= 12437 12402
spec 11246 17 11247
spec 12744 1 12745
subst 12738 12633 12684 12743 12746
= 12676 13
= 610 1
= 1 8179
= 8179 1
= 8188 184
refl 12211
law 12753
subst 12752 8336 17 6367 12754
addS 17 0
law 12756
subst 12751 12211 159 12755 12757
refl 12207
law 12759
subst 12750 12207 159 12758 12760
subst 12749 12207 8282 12701 12761
refl 160
law 12763
subst 12748 159 8282 12762 12764
subst 12683 12632 12684 12747 12765
subst 12683 12684 12685 12736 12766
subst 12677 25 5 12682 12767
mp 161 12675 12768
intro 12769
mp 12674 2852 12770
intro 12771
gen 12772
mp 107 2852 12773
intro 12774
dne 12775
intro 12776
gen 12777
gen 12778
mp 167 12670 12779
intro 12780
= 8088 146
imp 12782 89
all 12783
imp 12784 89
= 8100 7927
imp 12786 89
all 12787
imp 12788 89
+ 7994 286
+ 7927 12790
= 12791 146
spec 12787 12790 2852
+ 7999 64
+ 7946 12794
= 12795 1716
= 1 245
refl 246
law 12798
subst 12797 246 127 2852 12799
subst 6727 127 246 12800 6179
* 245 5
+ 7999 12802
+ 7946 12803
* 245 1
= 12804 12805
subst 10995 113 17 2852 10994
subst 12387 17 113 12807 6385
= 12804 1
+ 7994 9969
+ 8492 12810
+ 64 12811
* 246 113
* 245 228
= 1 12814
= 12814 1
* 11407 260
* 11406 11578
= 12818 1
+ 64 7994
+ 8492 9969
+ 12820 12821
+ 1584 7999
+ 8513 9980
+ 12823 12824
= 12825 1
+ 7994 12821
+ 64 12827
+ 7999 12824
+ 1584 12829
= 12830 7685
spec 10630 9969 10636
refl 12828
law 12833
subst 12831 12827 12811 12832 12834
+ 12823 1
= 12836 12247
spec 11054 7994 11055
spec 12837 12821 12838
subst 12826 12828 12812 12835 12839
* 5 260
* 222 260
+ 12841 12842
* 17 11578
* 240 11578
+ 12844 12845
= 12846 1
+ 12820 12842
+ 12823 12845
= 12849 12836
= 12845 1
+ 292 7927
+ 8558 7946
= 12853 1
+ 8492 7927
+ 8513 7946
= 12856 10354
refl 12855
law 12858
subst 12857 7927 9969 10201 12859
+ 1 7946
= 12853 12861
refl 12852
law 12863
subst 12862 292 8492 8561 12864
subst 12854 12855 12821 12860 12865
spec 6955 1 6956
spec 9637 112 12867
subst 12851 12852 12821 12866 12868
refl 12848
law 12870
subst 12850 12842 12821 12869 12871
+ 1 12845
= 12846 12873
= 12844 1
+ 59 7994
+ 69 7999
= 12877 8001
refl 12876
law 12879
subst 12878 59 64 7708 12880
spec 72 112 7712
subst 12875 12876 12820 12881 12882
refl 12843
law 12884
subst 12874 12841 12820 12883 12885
subst 12847 12848 12822 12872 12886
* 11406 1
+ 70 6716
= 12888 12889
spec 7085 222 7086
spec 12890 260 12891
subst 12819 12843 12822 12887 12892
subst 12819 12822 12812 12840 12893
* 11407 113
* 11406 228
= 12896 12888
refl 12895
law 12898
subst 12897 113 260 11378 12899
* 1 228
= 12814 12901
refl 12813
law 12903
subst 12902 246 11407 11470 12904
subst 12816 12895 12817 12900 12905
subst 12816 12817 12812 12894 12906
subst 12815 12813 12812 12907 12904
+ 8492 7994
+ 64 12909
+ 9969 12910
+ 8513 7999
+ 1584 12912
+ 9980 12913
= 12914 1
+ 9969 12909
+ 64 12916
+ 9980 12912
+ 1584 12918
= 12919 7685
= 12918 1
+ 9969 7994
+ 8492 12922
+ 9980 7999
+ 8513 12924
= 12925 10354
spec 10110 7994 10111
refl 12923
law 12928
subst 12926 12922 12810 12927 12929
+ 9980 10354
+ 8513 10108
= 12931 12932
spec 10169 8492 10170
spec 12933 7994 12934
subst 12921 12923 12811 12930 12935
refl 12917
law 12937
subst 12920 12916 12811 12936 12938
+ 9980 7685
+ 1584 10108
= 12940 12941
spec 10169 64 10170
spec 12942 12909 12943
subst 12915 12917 12812 12939 12944
+ 7994 10739
+ 9969 12946
+ 9980 12803
= 12948 10108
= 12803 1
+ 64 8492
+ 7994 12951
+ 1584 8513
+ 7999 12953
= 12954 1
+ 7994 8492
+ 64 12956
+ 7999 8513
+ 1584 12958
= 12959 7685
spec 8002 8492 8003
refl 12957
law 12962
subst 12960 12956 12909 12961 12963
spec 12248 8492 12249
subst 12955 12957 12910 12964 12965
= 12803 8000
= 12802 1
* 11407 1
* 11406 5
= 12970 1
+ 59 292
+ 69 8558
= 12973 1
+ 64 292
+ 1584 8558
= 12976 7685
refl 12975
law 12978
subst 12977 292 8492 8561 12979
= 12973 10481
refl 12972
law 12982
subst 12981 59 64 7708 12983
subst 12974 12975 12951 12980 12984
spec 12890 1 12891
subst 12971 12972 12951 12985 12986
= 12802 64
refl 10739
law 12989
subst 12988 246 11407 11470 12990
subst 12968 12969 12951 12987 12991
refl 12946
law 12993
subst 12967 10739 12951 12992 12994
subst 12950 12952 12910 12966 12995
refl 12947
law 12997
subst 12949 12946 12910 12996 12998
+ 1 12803
= 12804 13000
+ 7927 12946
refl 13002
law 13003
subst 13001 7927 9969 10201 13004
subst 12809 12947 12911 12999 13005
subst 12809 12911 12812 12945 13006
subst 12809 12812 12813 12908 13007
subst 12806 113 17 12808 13008
subst 12796 246 127 12801 13009
mp 12792 12793 13010
intro 13011
mp 12789 2852 13012
intro 13013
gen 13014
mp 116 2852 13015
intro 13016
dne 13017
mp 12785 2852 13018
intro 13019
gen 13020
mp 131 2852 13021
intro 13022
dne 13023
intro 13024
intro 13025
gen 13026
gen 13027
gen 13028
gen 13029
mp 158 12781 13030
intro 13031
+ 11846 1
= 13033 133
imp 13034 89
all 13035
imp 13036 89
+ 3305 1
= 13038 11846
imp 13039 89
all 13040
imp 13041 89
+ 11846 8
= 13043 133
spec 13040 8 2852
+ 3305 18
= 13046 260
+ 245 1
= 13046 13048
= 13046 1
+ 5 11816
+ 1 13051
+ 246 113
+ 245 228
= 1 13054
= 13054 1
+ 11407 260
+ 11406 11578
= 13058 1
+ 5 11891
spec 12649 1 12650
spec 32 11816 13061
+ 5 11897
+ 17 11899
= 13064 25
refl 13063
law 13066
subst 13065 11897 11891 11912 13067
+ 11406 1
= 13069 11510
spec 11790 222 11791
spec 13070 260 13071
subst 13059 13063 13060 13068 13072
subst 13059 13060 13052 13062 13073
+ 11407 113
+ 11406 228
= 13076 13069
refl 13075
law 13078
subst 13077 113 260 11378 13079
= 13054 11562
refl 13053
law 13082
subst 13081 246 11407 11470 13083
subst 13056 13075 13057 13080 13084
subst 13056 13057 13052 13074 13085
subst 13055 13053 13052 13086 13083
+ 11816 13
+ 127 240
+ 13089 259
= 13090 1
+ 1 11407
+ 112 13092
+ 127 11486
= 13094 1
+ 112 11407
+ 1 13096
+ 127 11406
+ 5 13098
= 13099 8
spec 11835 222 11836
refl 13097
law 13102
subst 13100 13096 13051 13101 13103
spec 11419 11407 11672
subst 13095 13097 13052 13104 13105
+ 222 13
+ 112 13107
+ 127 11515
= 13109 128
= 11515 1
= 11521 8
refl 11709
law 13113
subst 13112 246 11407 11470 13114
spec 11597 5 11910
subst 13111 11709 13092 13115 13116
refl 13108
law 13118
subst 13110 13107 13092 13117 13119
+ 13089 1
+ 127 6097
= 13121 13122
spec 11696 222 11697
spec 13123 13 13124
subst 13091 13108 13093 13120 13125
subst 13091 13093 13052 13106 13126
+ 11816 8
+ 13089 18
= 13129 13121
refl 13128
law 13131
subst 13130 8 13 7742 13132
+ 1 18
= 13046 13134
refl 13043
law 13136
subst 13135 11846 11816 11906 13137
subst 13050 13128 13088 13133 13138
subst 13050 13088 13052 13127 13139
subst 13050 13052 13053 13087 13140
subst 13049 113 17 12808 13141
subst 13047 246 127 12801 13142
mp 13044 13045 13143
intro 13144
mp 13042 2852 13145
intro 13146
gen 13147
mp 116 2852 13148
intro 13149
dne 13150
mp 13037 2852 13151
intro 13152
gen 13153
mp 131 2852 13154
intro 13155
dne 13156
intro 13157
intro 13158
gen 13159
gen 13160
gen 13161
gen 13162
mp 145 13032 13163
intro 13164
= 227 112
imp 13166 89
all 13167
imp 13168 89
= 11417 17
spec 13167 8 2852
+ 222 18
= 13172 1
= 13172 13
= 1 223
refl 228
law 13176
subst 13175 228 112 2852 13177
subst 6059 112 228 13178 6061
+ 1 11578
+ 223 5
= 1 13181
= 13181 1
+ 11578 1
+ 10681 5
= 13185 1
+ 5 8180
spec 32 127 13061
+ 17 246
= 13189 25
refl 11418
law 13191
subst 13190 128 8180 11705 13192
spec 11786 1 11792
subst 13186 11418 13187 13193 13194
subst 13186 13187 13180 13188 13195
= 13181 13
refl 11459
law 13198
subst 13197 228 11578 11803 13199
subst 13183 13184 13180 13196 13200
subst 13182 11459 13180 13201 13199
+ 127 13
+ 222 259
= 13204 1
+ 5 223
= 13206 8
refl 11562
law 13208
subst 13207 228 11578 11803 13209
spec 11607 5 11608
subst 13205 11562 13180 13210 13211
= 13172 227
refl 11417
law 13214
subst 13213 8 13 7742 13215
subst 13173 13203 13180 13212 13216
subst 13173 13180 11459 13202 13217
subst 13174 228 112 13179 13218
subst 13173 113 17 12808 13219
mp 13170 13171 13220
intro 13221
mp 13169 2852 13222
intro 13223
gen 13224
mp 116 2852 13225
intro 13226
dne 13227
mp 11999 2852 13228
intro 13229
gen 13230
mp 116 2852 13231
intro 13232
dne 13233
intro 13234
intro 13235
gen 13236
gen 13237
gen 13238
mp 126 13165 13239
intro 13240
= 8338 1
spec 106 0 2852
= 8336 1
subst 13244 5 1 2852 8340
mp 13242 13243 13245
intro 13246
intro 13247
gen 13248
gen 13249
mp 111 13241 13250
intro 13251
= 8005 184
spec 100 51 2852
= 1 6
subst 13255 184 396 12431 12583
subst 12417 396 184 13256 8464
mp 13253 13254 13257
intro 13258
gen 13259
mp 103 13252 13260
intro 13261
spec 95 1 2852
spec 3 1 2852
mp 3 13263 13264
intro 13265
gen 13266
mp 98 13262 13267
intro 13268
= 9230 1
spec 90 0 2852
mp 13270 13271 12421
intro 13272
gen 13273
mp 93 13269 13274
intro 13275
* 69 184
* 17 212
= 13277 13278
imp 84 13279
all 13280
* 59 0
* 5 11341
= 13282 13283
ind 84
* 69 0
= 13286 1
* 5 0
* 17 0
= 13289 70
= 1 13288
mul0 1
law 13292
refl 11341
law 13294
subst 13291 11341 0 13293 13295
refl 13288
law 13297
subst 13290 0 11341 13296 13298
= 1 13289
mul0 5
law 13301
subst 13300 13288 0 13302 13298
subst 926 13288 13283 13299 13303
mul0 59
law 13305
subst 13287 0 13283 13304 13306
mp 13284 13285 13307
* 323 6
= 13309 1
+ 82 69
* 323 5
+ 13312 323
= 13313 1
+ 83 69
* 112 69
+ 13316 323
= 13317 1
+ 59 5
* 17 13319
+ 69 17
* 112 13321
= 13322 288
= 1 12097
mulS 5 1
law 13325
refl 212
law 13327
subst 13324 212 13319 13326 13328
refl 13320
law 13330
subst 13323 13319 212 13329 13331
= 1 13322
+ 69 1
* 112 13334
+ 13316 288
= 13335 13336
spec 7055 59 7056
spec 13337 5 13338
subst 13333 13320 13315 13339 13331
subst 13318 13320 13278 13332 13340
+ 1 323
= 13313 13342
refl 13311
law 13344
subst 13343 82 83 2852 13345
subst 13314 13315 13278 13341 13346
mulS 69 1
law 13348
subst 13310 13311 13278 13347 13349
intro 13350
gen 13351
mp 13281 13308 13352
gen 13353
gen 13354
mp 87 13276 13355
intro 13356
* 341 5
= 13358 1
* 5 341
= 13360 1
+ 3280 64
+ 7994 1584
= 13363 1
+ 70 64
+ 148 1584
+ 148 1
= 13366 13367
spec 66 1 2852
spec 65 5 13369
refl 13365
law 13371
subst 13368 64 59 13370 13372
= 13363 12179
spec 65 17 13369
refl 13362
law 13376
subst 13374 3280 70 13375 13377
subst 13364 13365 77 13373 13378
* 5 113
+ 7994 59
= 13380 13381
spec 73 17 7723
spec 13382 5 13383
subst 13361 13362 77 13379 13384
* 341 1
= 13386 7100
spec 66 18 2852
spec 13387 1 13388
subst 13359 7746 77 13385 13389
gen 13390
gen 13391
gen 13392
mp 81 13357 13393
intro 13394
* 17 12324
+ 69 211
= 13396 13397
imp 72 13398
all 13399
* 5 9230
+ 59 13288
= 13401 13402
ind 72
* 17 8338
= 13405 1
= 69 1
+ 59 0
+ 69 0
= 13409 13334
refl 13408
law 13411
subst 13410 0 13288 13303 13412
= 1 13409
add0 59
law 13415
subst 13414 13408 59 13416 13412
subst 13407 13408 13402 13413 13417
= 13405 70
refl 13401
law 13420
subst 13419 9230 1 12421 13421
subst 13406 59 13402 13418 13422
mp 13403 13404 13423
* 112 12341
= 13425 1
* 17 9
* 112 12339
= 13428 1
+ 68 17
* 112 18
+ 13431 112
= 13432 1
+ 71 17
+ 323 148
+ 13435 112
= 13436 1
+ 70 17
+ 69 13438
+ 148 112
+ 323 13440
+ 323 1
= 13441 13442
mulS 17 1
law 13444
subst 12014 211 13438 13445 8428
refl 13439
law 13447
subst 13443 13438 211 13446 13448
+ 13435 1
+ 323 13367
= 13450 13451
+ 1591 5
+ 13453 1
+ 1591 8
= 13454 13455
all 13456
spec 23 69 2852
spec 13457 70 13458
spec 13452 17 13459
subst 13437 13439 13397 13449 13460
= 13432 260
refl 13430
law 13463
subst 13462 68 71 2852 13464
subst 13433 13434 13397 13461 13465
mulS 17 8
law 13467
subst 13429 13430 13397 13466 13468
= 13425 288
refl 13396
law 13471
subst 13470 12324 9 12344 13472
subst 13426 13427 13397 13469 13473
intro 13474
gen 13475
mp 13400 13424 13476
gen 13477
gen 13478
mp 75 13395 13479
intro 13480
* 184 5
= 212 13482
imp 65 13483
all 13484
= 11341 48
ind 65
= 13288 1
* 0 5
= 1 13489
spec 49 1 2852
refl 48
law 13492
subst 13490 48 0 13491 13493
subst 13488 0 48 13494 13293
mp 13486 13487 13495
= 12097 1
= 13321 1
+ 64 5
* 6 17
= 1 13500
spec 62 1 2852
spec 61 5 13502
refl 13482
law 13504
subst 13501 13482 13499 13503 13505
= 13321 42
refl 13319
law 13508
subst 13507 59 64 2852 13509
subst 13498 13499 13482 13506 13510
subst 13497 13319 13482 13511 13326
intro 13512
gen 13513
mp 13485 13496 13514
gen 13515
mp 67 13481 13516
intro 13517
* 6 184
+ 212 184
= 13519 13520
imp 61 13521
all 13522
* 184 0
+ 11341 0
= 13524 13525
ind 61
* 6 0
= 13528 1
+ 13288 0
= 1 13530
add0 11341
law 13532
refl 13525
law 13534
subst 13531 13525 11341 13533 13535
subst 926 11341 13525 13536 13296
mul0 184
law 13538
subst 13529 0 13525 13537 13539
mp 13526 13527 13540
* 159 6
= 13542 1
+ 58 6
* 159 5
+ 13545 159
= 13546 1
+ 60 6
+ 69 5
+ 13549 159
= 13550 1
+ 60 5
s 13552
+ 13549 17
s 13554
= 13555 1
+ 13319 1
s 13557
+ 13321 5
s 13559
= 13560 1
+ 13319 184
+ 13321 6
= 13563 12607
refl 13562
law 13565
subst 13564 13319 212 13329 13566
= 1 13563
addS 13319 1
law 13569
subst 13568 13562 13558 13570 13566
subst 13561 13562 13520 13567 13571
= 13555 184
+ 13549 1
+ 13334 5
= 13574 13575
+ 323 5
+ 13577 1
+ 13442 5
= 13578 13579
all 13580
spec 29 59 2852
spec 13581 1 13582
spec 13576 5 13583
refl 13553
law 13585
subst 13573 13552 13557 13584 13586
subst 13556 13558 13520 13572 13587
addS 60 5
law 13589
subst 13551 13553 13520 13588 13590
= 13546 12611
refl 13544
law 13593
subst 13592 58 60 2852 13594
subst 13547 13548 13520 13591 13595
mulS 6 1
law 13597
subst 13543 13544 13520 13596 13598
intro 13599
gen 13600
mp 13523 13541 13601
gen 13602
mp 63 13518 13603
intro 13604
* 51 184
= 13606 184
imp 56 13607
all 13608
* 51 0
= 13610 0
ind 56
mul0 51
law 13613
mp 13611 13612 13614
* 51 6
= 13616 1
+ 55 51
+ 734 51
= 13619 1
+ 55 0
s 13621
+ 734 0
s 13623
= 13624 1
s 55
= 735 184
refl 13626
law 13628
subst 13627 55 1 2852 13629
= 13624 184
add0 55
law 13632
refl 13622
law 13634
subst 13631 13621 55 13633 13635
subst 13625 13626 184 13630 13636
addS 55 0
law 13638
subst 13620 13622 184 13637 13639
mulS 51 1
law 13641
subst 13617 13618 184 13640 13642
intro 13643
gen 13644
mp 13609 13615 13645
mp 57 13605 13646
intro 13647
= 12177 1
+ 11341 1
+ 13288 5
= 13651 1
= 13651 13
refl 13650
law 13654
subst 13653 11341 0 13293 13655
subst 13652 2 1 13264 13656
mulS 1 0
law 13658
subst 13649 13650 1 13657 13659
gen 13660
mp 54 13648 13661
intro 13662
= 8400 0
imp 49 13664
all 13665
* 0 0
= 13667 0
ind 49
mul0 0
law 13670
mp 13668 13669 13671
= 8418 1
+ 48 0
+ 13489 0
= 13675 1
add0 48
law 13677
subst 13676 48 0 2852 13678
mulS 0 1
law 13680
subst 13673 13674 0 13679 13681
intro 13682
gen 13683
mp 13666 13672 13684
mp 50 13663 13685
intro 13686
= 113 25
imp 13688 12021
= 128 8
imp 13690 8407
all 13691
spec 40 17 2852
spec 13692 5 13693
spec 13689 1 13694
= 135 1
= 12690 1
spec 14 5 8463
subst 13697 13 8 13698 2852
subst 13696 42 8 13699 12730
mp 36 13695 13700
intro 13701
gen 13702
gen 13703
gen 13704
mp 47 13687 13705
intro 13706
+ 17 184
= 13708 12324
imp 13709 37
imp 38 13710
all 13711
= 8338 9230
imp 13713 104
ind 38
subst 13244 9230 1 12421 2852
subst 8331 8338 1 13716 8343
intro 13717
mp 13714 13715 13718
= 12685 9
inj 25 8
law 13721
+ 112 6
= 13723 1
subst 13724 12324 9 12344 2852
= 1 13723
addS 17 1
law 13727
refl 13708
law 13729
subst 13726 13708 12685 13728 13730
subst 12688 13708 9 13725 13731
mp 13720 13722 13732
mp 36 2852 13733
intro 13734
intro 13735
gen 13736
mp 13712 13719 13737
gen 13738
gen 13739
mp 41 13707 13740
intro 13741
+ 112 18
= 13743 1
+ 341 5
= 13745 1
+ 259 1
+ 7011 1
= 13748 11415
spec 11790 17 11791
spec 13749 1 13750
= 13745 13
refl 19
law 13753
subst 13752 18 259 7096 13754
subst 13746 13747 31 13751 13755
= 1 13745
+ 341 1
= 13758 11414
spec 11461 5 11462
spec 13759 1 13760
subst 13757 19 20 13761 13754
subst 13744 19 31 13756 13762
gen 13763
gen 13764
gen 13765
mp 35 13742 13766
intro 13767
+ 17 13
+ 135 17
= 1 13770
spec 11461 1 11462
spec 11789 5 13772
refl 26
law 13774
subst 13771 26 13769 13773 13775
= 13743 113
refl 20
law 13778
subst 13777 8 13 7742 13779
subst 13744 13769 26 13776 13780
subst 13746 20 26 13781 13761
gen 13782
gen 13783
gen 13784
mp 30 13768 13785
intro 13786
+ 18 184
+ 17 12324
= 13788 13789
imp 21 13790
all 13791
+ 8 0
+ 5 9230
= 13793 13794
ind 21
+ 18 0
= 13797 1
= 18 25
= 1 8338
refl 9230
law 13801
subst 13800 9230 1 12421 13802
subst 13799 1 9230 13803 7322
add0 8
law 13805
subst 13798 8 13794 13804 13806
mp 13795 13796 13807
+ 341 6
= 13809 1
s 19
s 13745
= 13812 1
s 20
s 13743
= 13815 1
+ 17 9
+ 112 12339
= 13818 113
refl 13817
law 13820
subst 13819 9 12324 12347 13821
= 1 13818
addS 17 8
law 13824
subst 13823 13817 13814 13825 13821
subst 13816 13817 13789 13822 13826
= 13812 184
refl 13811
law 13829
subst 13828 19 20 2852 13830
subst 13813 13814 13789 13827 13831
addS 18 1
law 13833
subst 13810 13811 13789 13832 13834
intro 13835
gen 13836
mp 13792 13808 13837
gen 13838
gen 13839
mp 24 13787 13840
intro 13841
+ 184 5
= 12324 13843
imp 14 13844
all 13845
= 9230 2
ind 14
= 1 9070
refl 2
law 13850
subst 13849 2 1 13264 13851
subst 13242 1 2 13852 12421
mp 13847 13848 13853
s 13
+ 6 17
= 1 13856
spec 11 1 2852
spec 10 5 13858
refl 13843
law 13860
subst 13857 13843 13855 13859 13861
= 12339 184
refl 9
law 13864
subst 13863 8 13 2852 13865
subst 12340 13855 13843 13862 13866
subst 12619 9 13843 13867 12344
intro 13868
gen 13869
mp 13846 13854 13870
gen 13871
mp 16 13842 13872
intro 13873
+ 6 184
s 12324
= 13875 13876
imp 10 13877
all 13878
+ 184 0
= 13880 12418
ind 10
+ 6 0
= 13883 1
subst 12561 1 9230 13803 12583
add0 184
law 13886
subst 13884 184 12418 13885 13887
mp 13881 13882 13888
+ 159 6
= 13890 1
s 7
s 12620
= 13893 1
s 9
s 12339
= 13896 184
refl 13895
law 13898
subst 13897 9 12324 12347 13899
= 13893 184
refl 13892
law 13902
subst 13901 7 9 2852 13903
subst 13894 13895 13876 13900 13904
addS 6 1
law 13906
subst 13891 13892 13876 13905 13907
intro 13908
gen 13909
mp 13879 13889 13910
gen 13911
mp 12 13874 13912
intro 13913
+ 0 184
= 13915 184
imp 3 13916
all 13917
= 726 0
ind 3
mp 13919 13920 7150
+ 0 6
= 13922 1
s 2
s 9070
= 13925 184
refl 13924
law 13927
subst 13926 2 1 2852 13928
addS 0 1
law 13930
subst 13923 13924 184 13929 13931
intro 13932
gen 13933
mp 13918 13921 13934
mp 4 13914 13935"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → (((∀ n14 : Nat, ((((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10) → False)) → False) → ((∀ n14 : Nat, ((((n2 + n3) + n14) = (n10 + n11)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n8) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((n10 * n11) = 0) → (((((n12 * n13) = 0) → ((((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = n10) → False)) → False) → (((((∀ n14 : Nat, (((n13 + n14) = n12) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ (n10 + n11)) + n14) = (n6 + n7)) → False)) → False) → (((((n6 * n7) = 0) → ((((((((n10 * n2) + (n11 * n3)) + ((n0 * ((n12 * n4) + (n13 * n5))) + (n1 * ((n13 * n4) + (n12 * n5))))) + n7) = ((((n11 * n2) + (n10 * n3)) + ((n1 * ((n12 * n4) + (n13 * n5))) + (n0 * ((n13 * n4) + (n12 * n5))))) + n6)) → (((((n8 * n9) = 0) → ((((((n10 * n4) + (n11 * n5)) + ((n12 * n2) + (n13 * n3))) + n9) = ((((n11 * n4) + (n10 * n5)) + ((n13 * n2) + (n12 * n3))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6))) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6)))) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n12) + n15) = 0) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n14)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, ((((n13 = ((((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17)) * ((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17))) + (((n15 + n16) * (n15 + n16)) + n15))) → ((((n14 = ((((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21)) * ((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21))) + (((n19 + n20) * (n19 + n20)) + n19))) → (((((n19 * n20) = 0) → ((((((((n15 * n2) + (n16 * n3)) + ((n0 * ((n17 * n4) + (n18 * n5))) + (n1 * ((n18 * n4) + (n17 * n5))))) + n20) = ((((n16 * n2) + (n15 * n3)) + ((n1 * ((n17 * n4) + (n18 * n5))) + (n0 * ((n18 * n4) + (n17 * n5))))) + n19)) → (((((n21 * n22) = 0) → ((((((n15 * n4) + (n16 * n5)) + ((n17 * n2) + (n18 * n3))) + n22) = ((((n16 * n4) + (n15 * n5)) + ((n18 * n2) + (n17 * n3))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((Nat.succ 0) = n6) → ((((0 = n7) → ((((0 = n8) → ((0 = n9) → False)) → False) → False)) → False) → False)) → False)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ n6)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n7 * n8) = 0) → ((((((((n11 * n2) + (n12 * n3)) + ((n0 * ((n13 * n4) + (n14 * n5))) + (n1 * ((n14 * n4) + (n13 * n5))))) + n8) = ((((n12 * n2) + (n11 * n3)) + ((n1 * ((n13 * n4) + (n14 * n5))) + (n0 * ((n14 * n4) + (n13 * n5))))) + n7)) → (((((n9 * n10) = 0) → ((((((n11 * n4) + (n12 * n5)) + ((n13 * n2) + (n14 * n3))) + n10) = ((((n12 * n4) + (n11 * n5)) + ((n14 * n2) + (n13 * n3))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n11 * n12) = 0) → ((((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) → (((((n13 * n14) = 0) → ((((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13)) → False)) → False) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ n6)) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n6) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 = n11) → ((((n8 = n12) → ((((n9 = n13) → ((n10 = n14) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ n6)) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) = 0) → ((((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) → (((((n13 * n14) = 0) → ((((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13)) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n5) + n11) = n4) → False)) → False) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((n11 * n12) = 0) → (((n13 * n14) = 0) → ((((((n11 * n11) + (n12 * n12)) + ((n1 * ((n13 * n13) + (n14 * n14))) + (n0 * ((n14 * n13) + (n13 * n14))))) + 0) = ((((n12 * n11) + (n11 * n12)) + ((n0 * ((n13 * n13) + (n14 * n14))) + (n1 * ((n14 * n13) + (n13 * n14))))) + (Nat.succ 0))) → (((∀ n15 : Nat, ((((Nat.succ ((Nat.succ 0) + n12)) + n15) = n11) → False)) → False) → ((∀ n15 : Nat, ((((n2 + n3) + n15) = (n11 + n12)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (((∀ n11 : Nat, ((((Nat.succ n7) + n11) = n6) → False)) → False) → (((∀ n11 : Nat, (((n9 + n11) = n8) → False)) → False) → (((n6 + n7) = n10) → ((((n8 + n9) = 0) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n10) → False)) → False) → (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((n12 * n13) = 0) → (((n14 * n15) = 0) → ((((((n12 * n12) + (n13 * n13)) + ((n1 * ((n14 * n14) + (n15 * n15))) + (n0 * ((n15 * n14) + (n14 * n15))))) + 0) = ((((n13 * n12) + (n12 * n13)) + ((n0 * ((n14 * n14) + (n15 * n15))) + (n1 * ((n15 * n14) + (n14 * n15))))) + (Nat.succ 0))) → (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n12) → False)) → False) → (((∀ n16 : Nat, (((n15 + n16) = n14) → False)) → False) → (((n12 + n13) = n11) → ((∀ n16 : Nat, (((((∀ n17 : Nat, (((n16 + n17) = (n12 + n13)) → False)) → False) → (((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n19 : Nat, ((((Nat.succ ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12))) + n19) = (Nat.succ ((Nat.succ n16) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n16) * n18))) + ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12)))) → False)) → False) → False)) → False) → ((∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n19) + n22) = n16) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n20) + n22) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n22 : Nat, ((n17 = ((n22 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n22 : Nat, ((n17 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + n21)) → False)) → False) → False)) → False) → ((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, ((((n20 = ((((((n22 + n23) * (n22 + n23)) + n22) + (((n24 + n25) * (n24 + n25)) + n24)) * ((((n22 + n23) * (n22 + n23)) + n22) + (((n24 + n25) * (n24 + n25)) + n24))) + (((n22 + n23) * (n22 + n23)) + n22))) → ((((n21 = ((((((n26 + n27) * (n26 + n27)) + n26) + (((n28 + n29) * (n28 + n29)) + n28)) * ((((n26 + n27) * (n26 + n27)) + n26) + (((n28 + n29) * (n28 + n29)) + n28))) + (((n26 + n27) * (n26 + n27)) + n26))) → (((((n26 * n27) = 0) → ((((((((n22 * n2) + (n23 * n3)) + ((n0 * ((n24 * n4) + (n25 * n5))) + (n1 * ((n25 * n4) + (n24 * n5))))) + n27) = ((((n23 * n2) + (n22 * n3)) + ((n1 * ((n24 * n4) + (n25 * n5))) + (n0 * ((n25 * n4) + (n24 * n5))))) + n26)) → (((((n28 * n29) = 0) → ((((((n22 * n4) + (n23 * n5)) + ((n24 * n2) + (n25 * n3))) + n29) = ((((n23 * n4) + (n22 * n5)) + ((n25 * n2) + (n24 * n3))) + n28)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))) → ((∀ n11 : Nat, (((((∀ n12 : Nat, (((n11 + n12) = (n6 + n7)) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6))) + n14) = (Nat.succ ((Nat.succ n11) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n11) * n13))) + ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6)))) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n14) + n17) = n11) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + n16)) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, ((((n15 = ((((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19)) * ((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19))) + (((n17 + n18) * (n17 + n18)) + n17))) → ((((n16 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) → (((((n21 * n22) = 0) → ((((((((n17 * n2) + (n18 * n3)) + ((n0 * ((n19 * n4) + (n20 * n5))) + (n1 * ((n20 * n4) + (n19 * n5))))) + n22) = ((((n18 * n2) + (n17 * n3)) + ((n1 * ((n19 * n4) + (n20 * n5))) + (n0 * ((n20 * n4) + (n19 * n5))))) + n21)) → (((((n23 * n24) = 0) → ((((((n17 * n4) + (n18 * n5)) + ((n19 * n2) + (n20 * n3))) + n24) = ((((n18 * n4) + (n17 * n5)) + ((n20 * n2) + (n19 * n3))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2)) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = n4)) ∧ (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10)) → (∃ n14 : Nat, (((n2 + n3) + n14) = (n10 + n11))))))))))))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6)) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n8)) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n10 * n11) = 0) ∧ (((n12 * n13) = 0) ∧ ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = n10)) ∧ ((∃ n14 : Nat, ((n13 + n14) = n12)) ∧ ((∃ n14 : Nat, (((Nat.succ (n10 + n11)) + n14) = (n6 + n7))) ∧ (((n6 * n7) = 0) ∧ ((((((n10 * n2) + (n11 * n3)) + ((n0 * ((n12 * n4) + (n13 * n5))) + (n1 * ((n13 * n4) + (n12 * n5))))) + n7) = ((((n11 * n2) + (n10 * n3)) + ((n1 * ((n12 * n4) + (n13 * n5))) + (n0 * ((n13 * n4) + (n12 * n5))))) + n6)) ∧ (((n8 * n9) = 0) ∧ (((((n10 * n4) + (n11 * n5)) + ((n12 * n2) + (n13 * n3))) + n9) = ((((n11 * n4) + (n10 * n5)) + ((n13 * n2) + (n12 * n3))) + n8))))))))))))))))))))))))))))))))))) → (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n12 : Nat, (((Nat.succ ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6))) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6)))))) ∧ (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n12) + n15) = 0)) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n14)))) → (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, ((n13 = ((((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17)) * ((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17))) + (((n15 + n16) * (n15 + n16)) + n15))) ∧ ((n14 = ((((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21)) * ((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21))) + (((n19 + n20) * (n19 + n20)) + n19))) ∧ (((n19 * n20) = 0) ∧ ((((((n15 * n2) + (n16 * n3)) + ((n0 * ((n17 * n4) + (n18 * n5))) + (n1 * ((n18 * n4) + (n17 * n5))))) + n20) = ((((n16 * n2) + (n15 * n3)) + ((n1 * ((n17 * n4) + (n18 * n5))) + (n0 * ((n18 * n4) + (n17 * n5))))) + n19)) ∧ (((n21 * n22) = 0) ∧ (((((n15 * n4) + (n16 * n5)) + ((n17 * n2) + (n18 * n3))) + n22) = ((((n16 * n4) + (n15 * n5)) + ((n18 * n2) + (n17 * n3))) + n21))))))))))))))))))))))))) → (((Nat.succ 0) = n6) ∧ ((0 = n7) ∧ ((0 = n8) ∧ (0 = n9))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ n6))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22))))))))))))))))))))))))) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) ∧ (((n7 * n8) = 0) ∧ ((((((n11 * n2) + (n12 * n3)) + ((n0 * ((n13 * n4) + (n14 * n5))) + (n1 * ((n14 * n4) + (n13 * n5))))) + n8) = ((((n12 * n2) + (n11 * n3)) + ((n1 * ((n13 * n4) + (n14 * n5))) + (n0 * ((n14 * n4) + (n13 * n5))))) + n7)) ∧ (((n9 * n10) = 0) ∧ (((((n11 * n4) + (n12 * n5)) + ((n13 * n2) + (n14 * n3))) + n10) = ((((n12 * n4) + (n11 * n5)) + ((n14 * n2) + (n13 * n3))) + n9)))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((((n11 * n12) = 0) ∧ ((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) ∧ (((n13 * n14) = 0) ∧ (((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13))))) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ n6))) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)))))))))))))))))))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n6)) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)))))))))))))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((n7 = n11) ∧ ((n8 = n12) ∧ ((n9 = n13) ∧ (n10 = n14))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ n6))) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → (((n11 * n12) = 0) ∧ ((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) ∧ (((n13 * n14) = 0) ∧ (((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13))))))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n11 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n11) = n2)) ∧ ((∃ n11 : Nat, (((Nat.succ n5) + n11) = n4)) ∧ (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((n11 * n12) = 0) → (((n13 * n14) = 0) → ((((((n11 * n11) + (n12 * n12)) + ((n1 * ((n13 * n13) + (n14 * n14))) + (n0 * ((n14 * n13) + (n13 * n14))))) + 0) = ((((n12 * n11) + (n11 * n12)) + ((n0 * ((n13 * n13) + (n14 * n14))) + (n1 * ((n14 * n13) + (n13 * n14))))) + (Nat.succ 0))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ 0) + n12)) + n15) = n11)) → (∃ n15 : Nat, (((n2 + n3) + n15) = (n11 + n12))))))))))))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → ((∃ n11 : Nat, (((Nat.succ n7) + n11) = n6)) → ((∃ n11 : Nat, ((n9 + n11) = n8)) → (((n6 + n7) = n10) → ((((n8 + n9) = 0) → False) → ((∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n10)) → (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((n12 * n13) = 0) → (((n14 * n15) = 0) → ((((((n12 * n12) + (n13 * n13)) + ((n1 * ((n14 * n14) + (n15 * n15))) + (n0 * ((n15 * n14) + (n14 * n15))))) + 0) = ((((n13 * n12) + (n12 * n13)) + ((n0 * ((n14 * n14) + (n15 * n15))) + (n1 * ((n15 * n14) + (n14 * n15))))) + (Nat.succ 0))) → ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n12)) → ((∃ n16 : Nat, ((n15 + n16) = n14)) → (((n12 + n13) = n11) → (∃ n16 : Nat, ((∃ n17 : Nat, ((n16 + n17) = (n12 + n13))) ∧ (∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n19 : Nat, (((Nat.succ ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12))) + n19) = (Nat.succ ((Nat.succ n16) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n16) * n18))) + ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12)))))) ∧ (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n19) + n22) = n16)) → (((∃ n22 : Nat, (((Nat.succ n20) + n22) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n22 : Nat, (n17 = ((n22 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n22 : Nat, (n17 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + n21)))) → (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, ((n20 = ((((((n22 + n23) * (n22 + n23)) + n22) + (((n24 + n25) * (n24 + n25)) + n24)) * ((((n22 + n23) * (n22 + n23)) + n22) + (((n24 + n25) * (n24 + n25)) + n24))) + (((n22 + n23) * (n22 + n23)) + n22))) ∧ ((n21 = ((((((n26 + n27) * (n26 + n27)) + n26) + (((n28 + n29) * (n28 + n29)) + n28)) * ((((n26 + n27) * (n26 + n27)) + n26) + (((n28 + n29) * (n28 + n29)) + n28))) + (((n26 + n27) * (n26 + n27)) + n26))) ∧ (((n26 * n27) = 0) ∧ ((((((n22 * n2) + (n23 * n3)) + ((n0 * ((n24 * n4) + (n25 * n5))) + (n1 * ((n25 * n4) + (n24 * n5))))) + n27) = ((((n23 * n2) + (n22 * n3)) + ((n1 * ((n24 * n4) + (n25 * n5))) + (n0 * ((n25 * n4) + (n24 * n5))))) + n26)) ∧ (((n28 * n29) = 0) ∧ (((((n22 * n4) + (n23 * n5)) + ((n24 * n2) + (n25 * n3))) + n29) = ((((n23 * n4) + (n22 * n5)) + ((n25 * n2) + (n24 * n3))) + n28))))))))))))))))))))))))))))))))))))))) → (∃ n11 : Nat, ((∃ n12 : Nat, ((n11 + n12) = (n6 + n7))) ∧ (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n14 : Nat, (((Nat.succ ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6))) + n14) = (Nat.succ ((Nat.succ n11) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n11) * n13))) + ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6)))))) ∧ (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n14) + n17) = n11)) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + n16)))) → (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, ((n15 = ((((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19)) * ((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19))) + (((n17 + n18) * (n17 + n18)) + n17))) ∧ ((n16 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) ∧ (((n21 * n22) = 0) ∧ ((((((n17 * n2) + (n18 * n3)) + ((n0 * ((n19 * n4) + (n20 * n5))) + (n1 * ((n20 * n4) + (n19 * n5))))) + n22) = ((((n18 * n2) + (n17 * n3)) + ((n1 * ((n19 * n4) + (n20 * n5))) + (n0 * ((n20 * n4) + (n19 * n5))))) + n21)) ∧ (((n23 * n24) = 0) ∧ (((((n17 * n4) + (n18 * n5)) + ((n19 * n2) + (n20 * n3))) + n24) = ((((n18 * n4) + (n17 * n5)) + ((n20 * n2) + (n19 * n3))) + n23))))))))))))))))))))))))))))))))))))))))))))))))))))) :=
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
