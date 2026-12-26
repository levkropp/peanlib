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
s 50
+ 120 37
= 121 10
imp 122 40
all 123
imp 124 40
+ 54 37
= 126 51
imp 127 40
all 128
imp 129 40
= 126 3
+ 9 10
= 126 132
imp 133 40
all 134
imp 135 40
+ 32 3
* 137 137
+ 138 32
+ 3 3
* 140 140
+ 141 3
+ 139 142
* 143 143
+ 144 139
s 145
+ 146 37
* 32 54
s 148
= 147 149
imp 150 40
all 151
imp 152 40
* 37 149
+ 154 145
= 51 155
imp 156 40
all 157
imp 158 40
imp 159 40
imp 153 160
imp 161 40
+ 5 6
* 163 163
+ 164 5
* 132 132
+ 166 9
+ 165 167
* 168 168
+ 169 165
s 170
+ 171 37
* 120 54
s 173
= 172 174
imp 175 40
all 176
imp 177 40
* 37 174
+ 179 170
= 51 180
imp 181 40
all 182
imp 183 40
imp 184 40
imp 178 185
imp 186 40
= 121 6
imp 188 40
all 189
imp 190 40
s 51
+ 192 37
* 120 10
s 194
= 193 195
imp 196 40
all 197
imp 198 40
* 37 195
+ 200 51
= 9 201
imp 202 40
all 203
imp 204 40
imp 205 40
imp 199 206
imp 207 40
s 54
+ 209 37
s 120
* 211 10
s 212
= 210 213
imp 214 40
all 215
imp 216 40
* 37 213
+ 218 54
= 9 219
imp 220 40
all 221
imp 222 40
imp 223 40
imp 217 224
imp 225 40
= 0 170
+ 50 51
* 228 228
+ 229 50
* 126 126
+ 231 54
+ 230 232
* 233 233
+ 234 230
= 1 235
v n21
* 5 237
v n20
* 6 239
+ 238 240
v n23
v n19
* 9 243
v n18
* 10 245
+ 244 246
* 242 247
v n22
* 10 243
* 9 245
+ 250 251
* 249 252
+ 248 253
+ 241 254
+ 255 51
* 6 237
* 5 239
+ 257 258
* 249 247
* 242 252
+ 260 261
+ 259 262
+ 263 50
= 256 264
* 5 243
* 6 245
+ 266 267
* 9 237
* 10 239
+ 269 270
+ 268 271
+ 272 37
* 6 243
* 5 245
+ 274 275
* 10 237
* 9 239
+ 277 278
+ 276 279
+ 280 54
= 273 281
imp 282 40
imp 56 283
imp 284 40
imp 285 40
imp 265 286
imp 287 40
imp 288 40
imp 53 289
imp 290 40
imp 291 40
imp 236 292
imp 293 40
imp 294 40
imp 227 295
imp 296 40
imp 297 40
all 298
imp 299 40
imp 300 40
all 301
imp 302 40
imp 303 40
all 304
imp 305 40
imp 306 40
all 307
imp 308 40
imp 309 40
all 310
imp 311 40
imp 312 40
all 313
imp 314 40
imp 315 40
all 316
imp 317 40
imp 318 40
all 319
imp 320 40
imp 226 321
imp 208 322
imp 191 323
all 324
all 325
all 326
imp 327 40
imp 187 328
imp 329 40
imp 330 40
imp 162 331
imp 332 40
imp 333 40
all 334
imp 335 40
imp 336 40
all 337
imp 338 40
imp 339 40
imp 136 340
imp 341 40
imp 342 40
all 343
imp 344 40
imp 131 345
imp 130 346
imp 125 347
imp 119 348
imp 56 349
imp 53 350
imp 108 351
imp 34 352
imp 12 353
imp 8 354
imp 4 355
all 356
all 357
all 358
all 359
all 360
all 361
all 362
all 363
all 364
all 365
v n10
* 367 0
= 368 3
* 1 5
= 370 3
* 6 9
= 372 3
* 1 1
+ 374 13
+ 14 16
* 0 376
* 9 6
+ 378 372
* 367 379
+ 377 380
+ 375 381
+ 382 3
* 5 1
+ 384 370
* 367 376
* 0 379
+ 386 387
+ 385 388
+ 389 32
= 383 390
+ 32 1
s 392
+ 393 37
= 394 0
imp 395 40
all 396
imp 397 40
s 6
+ 399 37
= 400 5
imp 401 40
all 402
imp 403 40
v n14
* 405 67
+ 74 406
+ 59 407
+ 408 3
* 405 63
+ 410 68
+ 73 411
+ 412 32
= 409 413
+ 65 60
+ 415 37
= 416 90
imp 417 40
all 418
imp 419 40
imp 86 420
imp 414 421
imp 56 422
imp 53 423
all 424
all 425
all 426
all 427
imp 428 40
imp 404 429
imp 430 40
imp 431 40
imp 398 432
imp 433 40
* 10 50
= 435 3
* 51 54
= 437 3
+ 17 57
+ 58 61
* 0 440
* 54 51
+ 442 437
* 367 443
+ 441 444
+ 439 445
+ 446 3
* 50 10
+ 448 435
* 367 440
* 0 443
+ 450 451
+ 449 452
+ 453 32
= 447 454
s 10
+ 456 37
= 457 9
imp 458 40
all 459
imp 460 40
+ 51 37
= 462 50
imp 463 40
all 464
imp 465 40
= 90 37
+ 51 54
= 468 3
imp 469 40
= 210 51
imp 471 40
all 472
imp 473 40
v n15
* 475 67
+ 410 476
+ 59 477
+ 478 3
* 475 63
+ 480 406
+ 73 481
+ 482 32
= 479 483
= 228 10
v n27
* 5 486
v n26
* 6 488
+ 487 489
v n29
v n25
* 9 492
v n24
* 10 494
+ 493 495
* 491 496
v n28
* 10 492
* 9 494
+ 499 500
* 498 501
+ 497 502
+ 490 503
+ 504 51
* 6 486
* 5 488
+ 506 507
* 498 496
* 491 501
+ 509 510
+ 508 511
+ 512 50
= 505 513
* 5 492
* 6 494
+ 515 516
* 9 486
* 10 488
+ 518 519
+ 517 520
+ 521 37
* 6 492
* 5 494
+ 523 524
* 10 486
* 9 488
+ 526 527
+ 525 528
+ 529 54
= 522 530
imp 531 40
imp 56 532
imp 533 40
imp 534 40
imp 514 535
imp 536 40
imp 537 40
imp 53 538
imp 539 40
imp 540 40
imp 236 541
imp 542 40
imp 543 40
imp 227 544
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
imp 564 40
all 565
imp 566 40
imp 567 40
all 568
imp 569 40
imp 226 570
imp 208 571
imp 191 572
all 573
all 574
all 575
imp 576 40
imp 187 577
imp 578 40
imp 579 40
imp 162 580
imp 581 40
imp 582 40
all 583
imp 584 40
imp 585 40
all 586
imp 587 40
imp 588 40
imp 136 589
imp 590 40
imp 591 40
all 592
imp 593 40
imp 485 594
imp 130 595
imp 125 596
imp 484 597
imp 56 598
imp 53 599
all 600
all 601
all 602
all 603
imp 474 604
all 605
+ 6 9
= 126 607
imp 608 40
all 609
imp 610 40
+ 1 5
* 612 612
+ 613 1
* 607 607
+ 615 6
+ 614 616
* 617 617
+ 618 614
s 619
+ 620 37
= 621 174
imp 622 40
all 623
imp 624 40
+ 179 619
= 51 626
imp 627 40
all 628
imp 629 40
imp 630 40
imp 625 631
imp 632 40
* 5 249
+ 634 257
+ 278 250
* 494 636
+ 270 244
* 242 638
+ 637 639
+ 635 640
+ 641 51
* 6 249
+ 643 238
* 242 636
* 494 638
+ 645 646
+ 644 647
+ 648 50
= 642 649
+ 258 274
* 9 249
+ 652 277
+ 651 653
+ 654 37
+ 240 266
* 10 249
+ 657 269
+ 656 658
+ 659 54
= 655 660
imp 661 40
imp 56 662
imp 663 40
imp 664 40
imp 650 665
imp 666 40
imp 667 40
imp 53 668
imp 669 40
imp 670 40
imp 236 671
imp 672 40
imp 673 40
imp 227 674
imp 675 40
imp 676 40
all 677
imp 678 40
imp 679 40
all 680
imp 681 40
imp 682 40
all 683
imp 684 40
imp 685 40
all 686
imp 687 40
imp 688 40
all 689
imp 690 40
imp 691 40
all 692
imp 693 40
imp 694 40
all 695
imp 696 40
imp 697 40
all 698
imp 699 40
imp 226 700
imp 208 701
imp 191 702
all 703
all 704
all 705
imp 706 40
imp 633 707
imp 708 40
imp 709 40
imp 162 710
imp 711 40
imp 712 40
all 713
imp 714 40
imp 715 40
all 716
imp 717 40
imp 718 40
imp 611 719
imp 720 40
imp 721 40
all 722
imp 723 40
imp 606 724
imp 470 725
imp 467 726
imp 466 727
imp 461 728
imp 455 729
imp 438 730
imp 436 731
imp 434 732
imp 391 733
imp 373 734
imp 371 735
imp 369 736
all 737
all 738
all 739
all 740
all 741
all 742
all 743
all 744
all 745
all 746
all 747
* 9 440
* 6 443
+ 749 750
+ 439 751
+ 752 3
* 6 440
* 9 443
+ 754 755
+ 449 756
+ 757 32
= 753 758
+ 32 10
s 760
+ 761 37
= 762 9
imp 763 40
all 764
imp 765 40
= 193 50
imp 767 40
all 768
imp 769 40
* 367 67
+ 114 771
+ 59 772
+ 773 3
* 367 63
+ 775 110
+ 73 776
+ 777 32
= 774 778
+ 0 1
+ 780 37
= 781 90
imp 782 40
all 783
imp 784 40
imp 86 785
imp 779 786
imp 56 787
imp 53 788
all 789
all 790
all 791
all 792
imp 793 40
imp 770 794
imp 795 40
imp 796 40
imp 766 797
imp 798 40
* 87 67
+ 775 800
+ 59 801
+ 802 3
* 87 63
+ 804 771
+ 73 805
+ 806 32
= 803 807
* 5 242
+ 809 643
* 492 271
* 494 279
+ 811 812
+ 810 813
+ 814 51
* 6 242
+ 816 634
* 494 271
* 492 279
+ 818 819
+ 817 820
+ 821 50
= 815 822
* 9 242
+ 824 657
+ 241 825
+ 826 37
* 10 242
+ 828 652
+ 259 829
+ 830 54
= 827 831
imp 832 40
imp 56 833
imp 834 40
imp 835 40
imp 823 836
imp 837 40
imp 838 40
imp 53 839
imp 840 40
imp 841 40
imp 236 842
imp 843 40
imp 844 40
imp 227 845
imp 846 40
imp 847 40
all 848
imp 849 40
imp 850 40
all 851
imp 852 40
imp 853 40
all 854
imp 855 40
imp 856 40
all 857
imp 858 40
imp 859 40
all 860
imp 861 40
imp 862 40
all 863
imp 864 40
imp 865 40
all 866
imp 867 40
imp 868 40
all 869
imp 870 40
imp 226 871
imp 208 872
imp 191 873
all 874
all 875
all 876
imp 877 40
imp 187 878
imp 879 40
imp 880 40
imp 162 881
imp 882 40
imp 883 40
all 884
imp 885 40
imp 886 40
all 887
imp 888 40
imp 889 40
imp 136 890
imp 891 40
imp 892 40
all 893
imp 894 40
imp 485 895
imp 130 896
imp 125 897
imp 808 898
imp 56 899
imp 53 900
all 901
all 902
all 903
all 904
imp 474 905
all 906
imp 187 707
imp 908 40
imp 909 40
imp 162 910
imp 911 40
imp 912 40
all 913
imp 914 40
imp 915 40
all 916
imp 917 40
imp 918 40
imp 136 919
imp 920 40
imp 921 40
all 922
imp 923 40
imp 485 924
imp 130 925
imp 125 926
imp 779 927
imp 56 928
imp 53 929
all 930
all 931
all 932
all 933
imp 907 934
imp 799 935
imp 759 936
imp 438 937
imp 436 938
imp 373 939
all 940
all 941
all 942
all 943
all 944
all 945
all 946
imp 748 947
imp 366 948"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n10
v n9
* 0 1
z
= 2 3
v n8
v n7
* 5 6
= 7 3
v n6
v n5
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
v n13
* 54 54
* 37 37
+ 61 62
* 60 63
v n14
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
v n4
= 82 83
imp 84 40
all 85
imp 86 40
v n12
+ 60 88
+ 89 37
+ 83 50
= 90 91
imp 92 40
all 93
imp 94 40
imp 87 95
imp 79 96
imp 56 97
imp 53 98
all 99
all 100
all 101
all 102
imp 103 40
imp 49 104
imp 105 40
imp 106 40
imp 43 107
imp 108 40
* 83 50
= 110 3
* 51 54
= 112 3
* 83 83
+ 114 57
+ 58 61
* 1 116
* 54 51
+ 118 112
* 0 119
+ 117 120
+ 115 121
+ 122 3
* 50 83
+ 124 110
* 0 116
* 1 119
+ 126 127
+ 125 128
+ 129 32
= 123 130
s 83
+ 132 37
= 133 10
imp 134 40
all 135
imp 136 40
+ 51 37
= 138 50
imp 139 40
all 140
imp 141 40
= 91 37
+ 51 54
= 144 3
imp 145 40
s 54
+ 147 37
= 148 51
imp 149 40
all 150
imp 151 40
v n15
* 153 67
+ 74 154
+ 59 155
+ 156 3
* 153 63
+ 158 68
+ 73 159
+ 160 32
= 157 161
s 50
+ 163 37
= 164 83
imp 165 40
all 166
imp 167 40
+ 54 37
= 169 51
imp 170 40
all 171
imp 172 40
+ 50 51
= 174 83
+ 10 83
= 169 176
imp 177 40
all 178
imp 179 40
+ 32 3
* 181 181
+ 182 32
+ 3 3
* 184 184
+ 185 3
+ 183 186
* 187 187
+ 188 183
s 189
+ 190 37
* 32 54
s 192
= 191 193
imp 194 40
all 195
imp 196 40
* 37 193
+ 198 189
= 51 199
imp 200 40
all 201
imp 202 40
imp 203 40
imp 197 204
imp 205 40
+ 6 9
* 207 207
+ 208 6
* 176 176
+ 210 10
+ 209 211
* 212 212
+ 213 209
s 214
+ 215 37
* 163 54
s 217
= 216 218
imp 219 40
all 220
imp 221 40
* 37 218
+ 223 214
= 51 224
imp 225 40
all 226
imp 227 40
imp 228 40
imp 222 229
imp 230 40
= 164 9
imp 232 40
all 233
imp 234 40
s 51
+ 236 37
* 163 83
s 238
= 237 239
imp 240 40
all 241
imp 242 40
* 37 239
+ 244 51
= 10 245
imp 246 40
all 247
imp 248 40
imp 249 40
imp 243 250
imp 251 40
s 163
* 253 83
s 254
= 148 255
imp 256 40
all 257
imp 258 40
* 37 255
+ 260 54
= 10 261
imp 262 40
all 263
imp 264 40
imp 265 40
imp 259 266
imp 267 40
= 1 214
* 174 174
+ 270 50
* 169 169
+ 272 54
+ 271 273
* 274 274
+ 275 271
= 5 276
v n27
* 6 278
v n26
* 9 280
+ 279 281
v n29
v n25
* 10 284
v n24
* 83 286
+ 285 287
* 283 288
v n28
* 83 284
* 10 286
+ 291 292
* 290 293
+ 289 294
+ 282 295
+ 296 51
* 9 278
* 6 280
+ 298 299
* 290 288
* 283 293
+ 301 302
+ 300 303
+ 304 50
= 297 305
* 6 284
* 9 286
+ 307 308
* 10 278
* 83 280
+ 310 311
+ 309 312
+ 313 37
* 9 284
* 6 286
+ 315 316
* 83 278
* 10 280
+ 318 319
+ 317 320
+ 321 54
= 314 322
imp 323 40
imp 56 324
imp 325 40
imp 326 40
imp 306 327
imp 328 40
imp 329 40
imp 53 330
imp 331 40
imp 332 40
imp 277 333
imp 334 40
imp 335 40
imp 269 336
imp 337 40
imp 338 40
all 339
imp 340 40
imp 341 40
all 342
imp 343 40
imp 344 40
all 345
imp 346 40
imp 347 40
all 348
imp 349 40
imp 350 40
all 351
imp 352 40
imp 353 40
all 354
imp 355 40
imp 356 40
all 357
imp 358 40
imp 359 40
all 360
imp 361 40
imp 268 362
imp 252 363
imp 235 364
all 365
all 366
all 367
imp 368 40
imp 231 369
imp 370 40
imp 371 40
imp 206 372
imp 373 40
imp 374 40
all 375
imp 376 40
imp 377 40
all 378
imp 379 40
imp 380 40
imp 180 381
imp 382 40
imp 383 40
all 384
imp 385 40
imp 175 386
imp 173 387
imp 168 388
imp 162 389
imp 56 390
imp 53 391
all 392
all 393
all 394
all 395
imp 152 396
all 397
+ 9 10
= 169 399
imp 400 40
all 401
imp 402 40
+ 5 6
* 404 404
+ 405 5
* 399 399
+ 407 9
+ 406 408
* 409 409
+ 410 406
s 411
+ 412 37
= 413 218
imp 414 40
all 415
imp 416 40
+ 223 411
= 51 418
imp 419 40
all 420
imp 421 40
imp 422 40
imp 417 423
imp 424 40
v n22
* 6 426
v n21
* 9 428
+ 427 429
v n20
* 10 431
v n19
* 83 433
+ 432 434
* 286 435
v n23
* 83 431
* 10 433
+ 438 439
* 437 440
+ 436 441
+ 430 442
+ 443 51
* 9 426
* 6 428
+ 445 446
* 437 435
* 286 440
+ 448 449
+ 447 450
+ 451 50
= 444 452
* 6 431
* 9 433
+ 454 455
* 10 426
* 83 428
+ 457 458
+ 456 459
+ 460 37
* 9 431
* 6 433
+ 462 463
* 83 426
* 10 428
+ 465 466
+ 464 467
+ 468 54
= 461 469
imp 470 40
imp 56 471
imp 472 40
imp 473 40
imp 453 474
imp 475 40
imp 476 40
imp 53 477
imp 478 40
imp 479 40
imp 277 480
imp 481 40
imp 482 40
imp 269 483
imp 484 40
imp 485 40
all 486
imp 487 40
imp 488 40
all 489
imp 490 40
imp 491 40
all 492
imp 493 40
imp 494 40
all 495
imp 496 40
imp 497 40
all 498
imp 499 40
imp 500 40
all 501
imp 502 40
imp 503 40
all 504
imp 505 40
imp 506 40
all 507
imp 508 40
imp 268 509
imp 252 510
imp 235 511
all 512
all 513
all 514
imp 515 40
imp 425 516
imp 517 40
imp 518 40
imp 206 519
imp 520 40
imp 521 40
all 522
imp 523 40
imp 524 40
all 525
imp 526 40
imp 527 40
imp 403 528
imp 529 40
imp 530 40
all 531
imp 532 40
imp 398 533
imp 146 534
imp 143 535
imp 142 536
imp 137 537
imp 131 538
imp 113 539
imp 111 540
imp 109 541
imp 34 542
imp 12 543
imp 8 544
imp 4 545
all 546
all 547
all 548
all 549
all 550
all 551
all 552
all 553
all 554
all 555
all 556
imp 557 557
* 1 5
= 559 3
* 6 9
= 561 3
* 10 83
= 563 3
+ 14 16
+ 17 114
* 5 566
* 83 10
+ 568 563
* 1 569
+ 567 570
+ 565 571
+ 572 3
* 9 6
+ 574 561
* 1 566
* 5 569
+ 576 577
+ 575 578
+ 579 32
= 573 580
+ 32 6
s 582
+ 583 37
= 584 5
imp 585 40
all 586
imp 587 40
s 10
+ 589 37
= 590 9
imp 591 40
all 592
imp 593 40
* 88 63
+ 595 75
+ 59 596
+ 597 3
* 88 67
+ 64 599
+ 73 600
+ 601 32
= 598 602
v n11
+ 88 604
+ 605 37
= 606 91
imp 607 40
all 608
imp 609 40
imp 87 610
imp 603 611
imp 56 612
imp 53 613
all 614
all 615
all 616
all 617
imp 618 40
imp 594 619
imp 620 40
imp 621 40
imp 588 622
imp 623 40
* 5 63
* 1 67
+ 625 626
+ 59 627
+ 628 3
* 1 63
* 5 67
+ 630 631
+ 73 632
+ 633 32
= 629 634
= 169 3
+ 446 462
v n18
* 83 638
+ 439 639
* 437 640
* 10 638
+ 434 642
* 426 643
+ 641 644
+ 637 645
+ 646 51
+ 429 454
* 426 640
* 437 643
+ 649 650
+ 648 651
+ 652 50
= 647 653
* 9 638
+ 463 655
+ 466 438
+ 656 657
+ 658 37
* 6 638
+ 455 660
+ 458 432
+ 661 662
+ 663 54
= 659 664
imp 665 40
imp 56 666
imp 667 40
imp 668 40
imp 654 669
imp 670 40
imp 671 40
imp 53 672
imp 673 40
imp 674 40
imp 277 675
imp 676 40
imp 677 40
imp 269 678
imp 679 40
imp 680 40
all 681
imp 682 40
imp 683 40
all 684
imp 685 40
imp 686 40
all 687
imp 688 40
imp 689 40
all 690
imp 691 40
imp 692 40
all 693
imp 694 40
imp 695 40
all 696
imp 697 40
imp 698 40
all 699
imp 700 40
imp 701 40
all 702
imp 703 40
imp 268 704
imp 252 705
imp 235 706
all 707
all 708
all 709
imp 710 40
imp 231 711
imp 712 40
imp 713 40
imp 206 714
imp 715 40
imp 716 40
all 717
imp 718 40
imp 719 40
all 720
imp 721 40
imp 722 40
imp 180 723
imp 724 40
imp 725 40
all 726
imp 727 40
imp 636 728
imp 173 729
imp 168 730
imp 635 731
imp 56 732
imp 53 733
imp 624 734
imp 581 735
imp 564 736
imp 562 737
imp 560 738
all 739
all 740
all 741
all 742
all 743
all 744
all 745
all 746
all 747
all 748
imp 749 749
imp 636 40
imp 231 516
imp 752 40
imp 753 40
imp 206 754
imp 755 40
imp 756 40
all 757
imp 758 40
imp 759 40
all 760
imp 761 40
imp 762 40
imp 180 763
imp 764 40
imp 765 40
all 766
imp 767 40
hyp
= 148 9
imp 770 40
all 771
imp 772 40
imp 773 396
all 774
* 0 67
+ 630 776
+ 59 777
+ 778 3
* 0 63
+ 780 626
+ 73 781
+ 782 32
= 779 783
* 604 0
= 785 3
* 1 1
+ 787 13
* 0 565
* 604 575
+ 789 790
+ 788 791
+ 792 3
* 5 1
+ 794 559
* 604 565
* 0 575
+ 796 797
+ 795 798
+ 799 32
= 793 800
+ 32 1
s 802
+ 803 37
= 804 0
imp 805 40
all 806
imp 807 40
s 6
+ 809 37
= 810 5
imp 811 40
all 812
imp 813 40
+ 65 60
+ 815 37
= 816 91
imp 817 40
all 818
imp 819 40
imp 87 820
imp 162 821
imp 56 822
imp 53 823
all 824
all 825
all 826
all 827
imp 828 40
imp 814 829
imp 830 40
imp 831 40
imp 808 832
imp 833 40
* 604 119
+ 126 835
+ 115 836
+ 837 3
* 604 116
+ 839 120
+ 125 840
+ 841 32
= 838 842
v n16
* 844 67
+ 158 845
+ 59 846
+ 847 3
* 844 63
+ 849 154
+ 73 850
+ 851 32
= 848 852
* 6 290
+ 854 298
v n30
+ 319 291
* 856 857
+ 311 285
* 283 859
+ 858 860
+ 855 861
+ 862 51
* 9 290
+ 864 279
* 283 857
* 856 859
+ 866 867
+ 865 868
+ 869 50
= 863 870
+ 299 315
* 10 290
+ 873 318
+ 872 874
+ 875 37
+ 281 307
* 83 290
+ 878 310
+ 877 879
+ 880 54
= 876 881
imp 882 40
imp 56 883
imp 884 40
imp 885 40
imp 871 886
imp 887 40
imp 888 40
imp 53 889
imp 890 40
imp 891 40
imp 277 892
imp 893 40
imp 894 40
imp 269 895
imp 896 40
imp 897 40
all 898
imp 899 40
imp 900 40
all 901
imp 902 40
imp 903 40
all 904
imp 905 40
imp 906 40
all 907
imp 908 40
imp 909 40
all 910
imp 911 40
imp 912 40
all 913
imp 914 40
imp 915 40
all 916
imp 917 40
imp 918 40
all 919
imp 920 40
imp 268 921
imp 252 922
imp 235 923
all 924
all 925
all 926
imp 927 40
imp 231 928
imp 929 40
imp 930 40
imp 206 931
imp 932 40
imp 933 40
all 934
imp 935 40
imp 936 40
all 937
imp 938 40
imp 939 40
imp 180 940
imp 941 40
imp 942 40
all 943
imp 944 40
imp 175 945
imp 173 946
imp 168 947
imp 853 948
imp 56 949
imp 53 950
all 951
all 952
all 953
all 954
imp 152 955
all 956
* 6 437
+ 958 445
* 284 657
* 286 662
+ 960 961
+ 959 962
+ 963 51
* 9 437
+ 965 427
* 286 657
* 284 662
+ 967 968
+ 966 969
+ 970 50
= 964 971
* 10 437
+ 973 465
+ 637 974
+ 975 37
* 83 437
+ 977 457
+ 648 978
+ 979 54
= 976 980
imp 981 40
imp 56 982
imp 983 40
imp 984 40
imp 972 985
imp 986 40
imp 987 40
imp 53 988
imp 989 40
imp 990 40
imp 277 991
imp 992 40
imp 993 40
imp 269 994
imp 995 40
imp 996 40
all 997
imp 998 40
imp 999 40
all 1000
imp 1001 40
imp 1002 40
all 1003
imp 1004 40
imp 1005 40
all 1006
imp 1007 40
imp 1008 40
all 1009
imp 1010 40
imp 1011 40
all 1012
imp 1013 40
imp 1014 40
all 1015
imp 1016 40
imp 1017 40
all 1018
imp 1019 40
imp 268 1020
imp 252 1021
imp 235 1022
all 1023
all 1024
all 1025
imp 1026 40
imp 425 1027
imp 1028 40
imp 1029 40
imp 206 1030
imp 1031 40
imp 1032 40
all 1033
imp 1034 40
imp 1035 40
all 1036
imp 1037 40
imp 1038 40
imp 403 1039
imp 1040 40
imp 1041 40
all 1042
imp 1043 40
imp 957 1044
imp 146 1045
imp 143 1046
imp 142 1047
imp 137 1048
imp 843 1049
imp 113 1050
imp 111 1051
imp 834 1052
imp 801 1053
imp 562 1054
imp 560 1055
imp 786 1056
* 88 604
= 1058 3
* 0 0
+ 1060 787
* 604 15
* 88 27
+ 1062 1063
+ 1061 1064
+ 1065 3
* 1 0
+ 1067 2
* 88 15
* 604 27
+ 1069 1070
+ 1068 1071
+ 1072 32
= 1066 1073
+ 32 0
s 1075
+ 1076 37
= 1077 604
imp 1078 40
all 1079
imp 1080 40
s 5
+ 1082 37
= 1083 1
imp 1084 40
all 1085
imp 1086 40
+ 153 65
+ 1088 37
= 1089 91
imp 1090 40
all 1091
imp 1092 40
imp 87 1093
imp 853 1094
imp 56 1095
imp 53 1096
all 1097
all 1098
all 1099
all 1100
imp 1101 40
imp 1087 1102
imp 1103 40
imp 1104 40
imp 1081 1105
imp 1106 40
* 50 54
= 1108 3
+ 57 61
* 604 1110
* 54 50
+ 1112 1108
* 88 1113
+ 1111 1114
+ 566 1115
+ 1116 3
* 88 1110
* 604 1113
+ 1118 1119
+ 569 1120
+ 1121 32
= 1117 1122
= 138 83
imp 1124 40
all 1125
imp 1126 40
= 176 37
+ 50 54
= 1129 3
imp 1130 40
v n17
* 1132 67
+ 849 1133
+ 59 1134
+ 1135 3
* 1132 63
+ 1137 845
+ 73 1138
+ 1139 32
= 1136 1140
* 6 283
+ 1142 864
v n31
* 1144 312
* 856 320
+ 1145 1146
+ 1143 1147
+ 1148 51
* 9 283
+ 1150 854
* 856 312
* 1144 320
+ 1152 1153
+ 1151 1154
+ 1155 50
= 1149 1156
* 10 283
+ 1158 878
+ 282 1159
+ 1160 37
* 83 283
+ 1162 873
+ 300 1163
+ 1164 54
= 1161 1165
imp 1166 40
imp 56 1167
imp 1168 40
imp 1169 40
imp 1157 1170
imp 1171 40
imp 1172 40
imp 53 1173
imp 1174 40
imp 1175 40
imp 277 1176
imp 1177 40
imp 1178 40
imp 269 1179
imp 1180 40
imp 1181 40
all 1182
imp 1183 40
imp 1184 40
all 1185
imp 1186 40
imp 1187 40
all 1188
imp 1189 40
imp 1190 40
all 1191
imp 1192 40
imp 1193 40
all 1194
imp 1195 40
imp 1196 40
all 1197
imp 1198 40
imp 1199 40
all 1200
imp 1201 40
imp 1202 40
all 1203
imp 1204 40
imp 268 1205
imp 252 1206
imp 235 1207
all 1208
all 1209
all 1210
imp 1211 40
imp 231 1212
imp 1213 40
imp 1214 40
imp 206 1215
imp 1216 40
imp 1217 40
all 1218
imp 1219 40
imp 1220 40
all 1221
imp 1222 40
imp 1223 40
imp 180 1224
imp 1225 40
imp 1226 40
all 1227
imp 1228 40
imp 175 1229
imp 173 1230
imp 168 1231
imp 1141 1232
imp 56 1233
imp 53 1234
all 1235
all 1236
all 1237
all 1238
imp 152 1239
all 1240
= 169 207
imp 1242 40
all 1243
imp 1244 40
+ 1 5
* 1246 1246
+ 1247 1
+ 6 10
* 1249 1249
+ 1250 6
+ 1248 1251
* 1252 1252
+ 1253 1248
s 1254
+ 1255 37
= 1256 218
imp 1257 40
all 1258
imp 1259 40
+ 223 1254
= 51 1261
imp 1262 40
all 1263
imp 1264 40
imp 1265 40
imp 1260 1266
imp 1267 40
+ 316 965
* 280 459
* 284 467
+ 1270 1271
+ 1269 1272
+ 1273 51
+ 308 958
* 284 459
* 280 467
+ 1276 1277
+ 1275 1278
+ 1279 50
= 1274 1280
+ 292 977
+ 430 1282
+ 1283 37
+ 287 973
+ 447 1285
+ 1286 54
= 1284 1287
imp 1288 40
imp 56 1289
imp 1290 40
imp 1291 40
imp 1281 1292
imp 1293 40
imp 1294 40
imp 53 1295
imp 1296 40
imp 1297 40
imp 277 1298
imp 1299 40
imp 1300 40
imp 269 1301
imp 1302 40
imp 1303 40
all 1304
imp 1305 40
imp 1306 40
all 1307
imp 1308 40
imp 1309 40
all 1310
imp 1311 40
imp 1312 40
all 1313
imp 1314 40
imp 1315 40
all 1316
imp 1317 40
imp 1318 40
all 1319
imp 1320 40
imp 1321 40
all 1322
imp 1323 40
imp 1324 40
all 1325
imp 1326 40
imp 268 1327
imp 252 1328
imp 235 1329
all 1330
all 1331
all 1332
imp 1333 40
imp 1268 1334
imp 1335 40
imp 1336 40
imp 206 1337
imp 1338 40
imp 1339 40
all 1340
imp 1341 40
imp 1342 40
all 1343
imp 1344 40
imp 1345 40
imp 1245 1346
imp 1347 40
imp 1348 40
all 1349
imp 1350 40
imp 1241 1351
imp 1131 1352
imp 1128 1353
imp 1127 1354
imp 594 1355
imp 1123 1356
imp 1109 1357
imp 564 1358
imp 1107 1359
imp 1074 1360
imp 8 1361
imp 4 1362
imp 1059 1363
all 1364
* 60 88
= 1366 3
* 604 604
+ 1368 1060
* 88 788
* 60 795
+ 1370 1371
+ 1369 1372
+ 1373 3
* 0 604
+ 1375 785
* 60 788
* 88 795
+ 1377 1378
+ 1376 1379
+ 1380 32
= 1374 1381
+ 32 604
s 1383
+ 1384 37
= 1385 88
imp 1386 40
all 1387
imp 1388 40
s 1
+ 1390 37
= 1391 0
imp 1392 40
all 1393
imp 1394 40
+ 844 153
+ 1396 37
= 1397 91
imp 1398 40
all 1399
imp 1400 40
imp 87 1401
imp 1141 1402
imp 56 1403
imp 53 1404
all 1405
all 1406
all 1407
all 1408
imp 1409 40
imp 1395 1410
imp 1411 40
imp 1412 40
imp 1389 1413
imp 1414 40
* 88 116
* 60 119
+ 1416 1417
+ 18 1418
+ 1419 3
* 60 116
* 88 119
+ 1421 1422
+ 21 1423
+ 1424 32
= 1420 1425
= 399 37
* 638 67
+ 1137 1428
+ 59 1429
+ 1430 3
* 638 63
+ 1432 1133
+ 73 1433
+ 1434 32
= 1431 1435
* 6 856
+ 1437 1150
v n32
* 1439 874
* 1144 879
+ 1440 1441
+ 1438 1442
+ 1443 51
* 9 856
+ 1445 1142
* 1144 874
* 1439 879
+ 1447 1448
+ 1446 1449
+ 1450 50
= 1444 1451
* 10 856
+ 1453 1162
+ 855 1454
+ 1455 37
* 83 856
+ 1457 1158
+ 865 1458
+ 1459 54
= 1456 1460
imp 1461 40
imp 56 1462
imp 1463 40
imp 1464 40
imp 1452 1465
imp 1466 40
imp 1467 40
imp 53 1468
imp 1469 40
imp 1470 40
imp 277 1471
imp 1472 40
imp 1473 40
imp 269 1474
imp 1475 40
imp 1476 40
all 1477
imp 1478 40
imp 1479 40
all 1480
imp 1481 40
imp 1482 40
all 1483
imp 1484 40
imp 1485 40
all 1486
imp 1487 40
imp 1488 40
all 1489
imp 1490 40
imp 1491 40
all 1492
imp 1493 40
imp 1494 40
all 1495
imp 1496 40
imp 1497 40
all 1498
imp 1499 40
imp 268 1500
imp 252 1501
imp 235 1502
all 1503
all 1504
all 1505
imp 1506 40
imp 231 1507
imp 1508 40
imp 1509 40
imp 206 1510
imp 1511 40
imp 1512 40
all 1513
imp 1514 40
imp 1515 40
all 1516
imp 1517 40
imp 1518 40
imp 180 1519
imp 1520 40
imp 1521 40
all 1522
imp 1523 40
imp 175 1524
imp 173 1525
imp 168 1526
imp 1436 1527
imp 56 1528
imp 53 1529
all 1530
all 1531
all 1532
all 1533
imp 152 1534
all 1535
= 169 404
imp 1537 40
all 1538
imp 1539 40
+ 0 1
* 1541 1541
+ 1542 0
+ 1543 408
* 1544 1544
+ 1545 1543
s 1546
+ 1547 37
= 1548 218
imp 1549 40
all 1550
imp 1551 40
+ 223 1546
= 51 1553
imp 1554 40
all 1555
imp 1556 40
imp 1557 40
imp 1552 1558
imp 1559 40
* 278 974
* 280 978
+ 1561 1562
+ 309 1563
+ 1564 51
* 280 974
* 278 978
+ 1566 1567
+ 317 1568
+ 1569 50
= 1565 1570
+ 959 288
+ 1572 37
+ 966 293
+ 1574 54
= 1573 1575
imp 1576 40
imp 56 1577
imp 1578 40
imp 1579 40
imp 1571 1580
imp 1581 40
imp 1582 40
imp 53 1583
imp 1584 40
imp 1585 40
imp 277 1586
imp 1587 40
imp 1588 40
imp 269 1589
imp 1590 40
imp 1591 40
all 1592
imp 1593 40
imp 1594 40
all 1595
imp 1596 40
imp 1597 40
all 1598
imp 1599 40
imp 1600 40
all 1601
imp 1602 40
imp 1603 40
all 1604
imp 1605 40
imp 1606 40
all 1607
imp 1608 40
imp 1609 40
all 1610
imp 1611 40
imp 1612 40
all 1613
imp 1614 40
imp 268 1615
imp 252 1616
imp 235 1617
all 1618
all 1619
all 1620
imp 1621 40
imp 1560 1622
imp 1623 40
imp 1624 40
imp 206 1625
imp 1626 40
imp 1627 40
all 1628
imp 1629 40
imp 1630 40
all 1631
imp 1632 40
imp 1633 40
imp 1540 1634
imp 1635 40
imp 1636 40
all 1637
imp 1638 40
imp 1536 1639
imp 146 1640
imp 1427 1641
imp 142 1642
imp 49 1643
imp 1426 1644
imp 113 1645
imp 12 1646
imp 1415 1647
imp 1382 1648
imp 560 1649
imp 786 1650
imp 1367 1651
all 1652
all 1653
* 65 60
= 1655 3
* 88 88
+ 1657 1368
* 60 1061
* 65 1068
+ 1659 1660
+ 1658 1661
+ 1662 3
* 604 88
+ 1664 1058
* 65 1061
* 60 1068
+ 1666 1667
+ 1665 1668
+ 1669 32
= 1663 1670
+ 32 88
s 1672
+ 1673 37
= 1674 60
imp 1675 40
all 1676
imp 1677 40
s 0
+ 1679 37
= 1680 604
imp 1681 40
all 1682
imp 1683 40
+ 1132 844
+ 1685 37
= 1686 91
imp 1687 40
all 1688
imp 1689 40
imp 87 1690
imp 1436 1691
imp 56 1692
imp 53 1693
all 1694
all 1695
all 1696
all 1697
imp 1698 40
imp 1684 1699
imp 1700 40
imp 1701 40
imp 1678 1702
imp 1703 40
* 6 50
= 1705 3
+ 14 57
* 65 119
+ 1421 1708
+ 1707 1709
+ 1710 3
* 50 6
+ 1712 1705
* 65 116
+ 1714 1417
+ 1713 1715
+ 1716 32
= 1711 1717
= 133 5
imp 1719 40
all 1720
imp 1721 40
+ 6 50
= 1723 37
* 433 67
+ 1432 1725
+ 59 1726
+ 1727 3
* 433 63
+ 1729 1428
+ 73 1730
+ 1731 32
= 1728 1732
* 6 1144
+ 1734 1445
v n33
* 1736 1159
* 1439 1163
+ 1737 1738
+ 1735 1739
+ 1740 51
* 9 1144
+ 1742 1437
* 1439 1159
* 1736 1163
+ 1744 1745
+ 1743 1746
+ 1747 50
= 1741 1748
* 10 1144
+ 1750 1457
+ 1143 1751
+ 1752 37
* 83 1144
+ 1754 1453
+ 1151 1755
+ 1756 54
= 1753 1757
imp 1758 40
imp 56 1759
imp 1760 40
imp 1761 40
imp 1749 1762
imp 1763 40
imp 1764 40
imp 53 1765
imp 1766 40
imp 1767 40
imp 277 1768
imp 1769 40
imp 1770 40
imp 269 1771
imp 1772 40
imp 1773 40
all 1774
imp 1775 40
imp 1776 40
all 1777
imp 1778 40
imp 1779 40
all 1780
imp 1781 40
imp 1782 40
all 1783
imp 1784 40
imp 1785 40
all 1786
imp 1787 40
imp 1788 40
all 1789
imp 1790 40
imp 1791 40
all 1792
imp 1793 40
imp 1794 40
all 1795
imp 1796 40
imp 268 1797
imp 252 1798
imp 235 1799
all 1800
all 1801
all 1802
imp 1803 40
imp 231 1804
imp 1805 40
imp 1806 40
imp 206 1807
imp 1808 40
imp 1809 40
all 1810
imp 1811 40
imp 1812 40
all 1813
imp 1814 40
imp 1815 40
imp 180 1816
imp 1817 40
imp 1818 40
all 1819
imp 1820 40
imp 175 1821
imp 173 1822
imp 168 1823
imp 1733 1824
imp 56 1825
imp 53 1826
all 1827
all 1828
all 1829
all 1830
imp 152 1831
all 1832
+ 1 10
= 169 1834
imp 1835 40
all 1836
imp 1837 40
+ 604 6
* 1839 1839
+ 1840 604
+ 1841 408
* 1842 1842
+ 1843 1841
s 1844
+ 1845 37
= 1846 218
imp 1847 40
all 1848
imp 1849 40
+ 223 1844
= 51 1851
imp 1852 40
all 1853
imp 1854 40
imp 1855 40
imp 1850 1856
imp 1857 40
* 290 1282
* 278 1285
+ 1859 1860
+ 872 1861
+ 1862 51
* 278 1282
* 290 1285
+ 1864 1865
+ 877 1866
+ 1867 50
= 1863 1868
+ 1269 857
+ 1870 37
+ 1275 859
+ 1872 54
= 1871 1873
imp 1874 40
imp 56 1875
imp 1876 40
imp 1877 40
imp 1869 1878
imp 1879 40
imp 1880 40
imp 53 1881
imp 1882 40
imp 1883 40
imp 277 1884
imp 1885 40
imp 1886 40
imp 269 1887
imp 1888 40
imp 1889 40
all 1890
imp 1891 40
imp 1892 40
all 1893
imp 1894 40
imp 1895 40
all 1896
imp 1897 40
imp 1898 40
all 1899
imp 1900 40
imp 1901 40
all 1902
imp 1903 40
imp 1904 40
all 1905
imp 1906 40
imp 1907 40
all 1908
imp 1909 40
imp 1910 40
all 1911
imp 1912 40
imp 268 1913
imp 252 1914
imp 235 1915
all 1916
all 1917
all 1918
imp 1919 40
imp 1858 1920
imp 1921 40
imp 1922 40
imp 206 1923
imp 1924 40
imp 1925 40
all 1926
imp 1927 40
imp 1928 40
all 1929
imp 1930 40
imp 1931 40
imp 1838 1932
imp 1933 40
imp 1934 40
all 1935
imp 1936 40
imp 1833 1937
imp 146 1938
imp 1724 1939
imp 142 1940
imp 1722 1941
imp 1718 1942
imp 113 1943
imp 1706 1944
imp 1704 1945
imp 1671 1946
imp 4 1947
imp 1059 1948
imp 1656 1949
all 1950
all 1951
all 1952
* 153 65
= 1954 3
* 60 60
+ 1956 1657
* 65 1369
* 153 1376
+ 1958 1959
+ 1957 1960
+ 1961 3
* 88 60
+ 1963 1366
* 153 1369
* 65 1376
+ 1965 1966
+ 1964 1967
+ 1968 32
= 1962 1969
+ 32 60
s 1971
+ 1972 37
= 1973 65
imp 1974 40
all 1975
imp 1976 40
s 604
+ 1978 37
= 1979 88
imp 1980 40
all 1981
imp 1982 40
+ 638 1132
+ 1984 37
= 1985 91
imp 1986 40
all 1987
imp 1988 40
imp 87 1989
imp 1733 1990
imp 56 1991
imp 53 1992
all 1993
all 1994
all 1995
all 1996
imp 1997 40
imp 1983 1998
imp 1999 40
imp 2000 40
imp 1977 2001
imp 2002 40
* 153 119
+ 1714 2004
+ 115 2005
+ 2006 3
* 153 116
+ 2008 1708
+ 125 2009
+ 2010 32
= 2007 2011
* 431 67
+ 1729 2013
+ 59 2014
+ 2015 3
* 431 63
+ 2017 1725
+ 73 2018
+ 2019 32
= 2016 2020
* 6 1439
+ 2022 1742
v n34
* 2024 1454
* 1736 1458
+ 2025 2026
+ 2023 2027
+ 2028 51
* 9 1439
+ 2030 1734
* 1736 1454
* 2024 1458
+ 2032 2033
+ 2031 2034
+ 2035 50
= 2029 2036
* 10 1439
+ 2038 1754
+ 1438 2039
+ 2040 37
* 83 1439
+ 2042 1750
+ 1446 2043
+ 2044 54
= 2041 2045
imp 2046 40
imp 56 2047
imp 2048 40
imp 2049 40
imp 2037 2050
imp 2051 40
imp 2052 40
imp 53 2053
imp 2054 40
imp 2055 40
imp 277 2056
imp 2057 40
imp 2058 40
imp 269 2059
imp 2060 40
imp 2061 40
all 2062
imp 2063 40
imp 2064 40
all 2065
imp 2066 40
imp 2067 40
all 2068
imp 2069 40
imp 2070 40
all 2071
imp 2072 40
imp 2073 40
all 2074
imp 2075 40
imp 2076 40
all 2077
imp 2078 40
imp 2079 40
all 2080
imp 2081 40
imp 2082 40
all 2083
imp 2084 40
imp 268 2085
imp 252 2086
imp 235 2087
all 2088
all 2089
all 2090
imp 2091 40
imp 231 2092
imp 2093 40
imp 2094 40
imp 206 2095
imp 2096 40
imp 2097 40
all 2098
imp 2099 40
imp 2100 40
all 2101
imp 2102 40
imp 2103 40
imp 180 2104
imp 2105 40
imp 2106 40
all 2107
imp 2108 40
imp 175 2109
imp 173 2110
imp 168 2111
imp 2021 2112
imp 56 2113
imp 53 2114
all 2115
all 2116
all 2117
all 2118
imp 152 2119
all 2120
imp 425 369
imp 2122 40
imp 2123 40
imp 206 2124
imp 2125 40
imp 2126 40
all 2127
imp 2128 40
imp 2129 40
all 2130
imp 2131 40
imp 2132 40
imp 403 2133
imp 2134 40
imp 2135 40
all 2136
imp 2137 40
imp 2121 2138
imp 146 2139
imp 143 2140
imp 142 2141
imp 137 2142
imp 2012 2143
imp 113 2144
imp 111 2145
imp 2003 2146
imp 1970 2147
imp 786 2148
imp 1367 2149
imp 1955 2150
all 2151
all 2152
all 2153
all 2154
* 844 153
= 2156 3
* 88 10
= 2158 3
* 65 65
+ 2160 1956
+ 1657 17
* 153 2162
* 10 88
+ 2164 2158
* 844 2165
+ 2163 2166
+ 2161 2167
+ 2168 3
* 60 65
+ 2170 1655
* 844 2162
* 153 2165
+ 2172 2173
+ 2171 2174
+ 2175 32
= 2169 2176
+ 32 65
s 2178
+ 2179 37
= 2180 153
imp 2181 40
all 2182
imp 2183 40
= 45 60
imp 2185 40
all 2186
imp 2187 40
+ 433 638
+ 2189 37
= 2190 91
imp 2191 40
all 2192
imp 2193 40
imp 87 2194
imp 2021 2195
imp 56 2196
imp 53 2197
all 2198
all 2199
all 2200
all 2201
imp 2202 40
imp 2188 2203
imp 2204 40
imp 2205 40
imp 2184 2206
imp 2207 40
* 844 119
+ 2008 2209
+ 115 2210
+ 2211 3
* 844 116
+ 2213 2004
+ 125 2214
+ 2215 32
= 2212 2216
* 428 67
+ 2017 2218
+ 59 2219
+ 2220 3
* 428 63
+ 2222 2013
+ 73 2223
+ 2224 32
= 2221 2225
* 6 1736
+ 2227 2030
v n35
+ 1750 287
* 2229 2230
+ 1754 292
* 2024 2232
+ 2231 2233
+ 2228 2234
+ 2235 51
* 9 1736
+ 2237 2022
* 2024 2230
* 2229 2232
+ 2239 2240
+ 2238 2241
+ 2242 50
= 2236 2243
+ 1734 308
* 10 1736
+ 2246 2042
+ 2245 2247
+ 2248 37
+ 1742 316
* 83 1736
+ 2251 2038
+ 2250 2252
+ 2253 54
= 2249 2254
imp 2255 40
imp 56 2256
imp 2257 40
imp 2258 40
imp 2244 2259
imp 2260 40
imp 2261 40
imp 53 2262
imp 2263 40
imp 2264 40
imp 277 2265
imp 2266 40
imp 2267 40
imp 269 2268
imp 2269 40
imp 2270 40
all 2271
imp 2272 40
imp 2273 40
all 2274
imp 2275 40
imp 2276 40
all 2277
imp 2278 40
imp 2279 40
all 2280
imp 2281 40
imp 2282 40
all 2283
imp 2284 40
imp 2285 40
all 2286
imp 2287 40
imp 2288 40
all 2289
imp 2290 40
imp 2291 40
all 2292
imp 2293 40
imp 268 2294
imp 252 2295
imp 235 2296
all 2297
all 2298
all 2299
imp 2300 40
imp 231 2301
imp 2302 40
imp 2303 40
imp 206 2304
imp 2305 40
imp 2306 40
all 2307
imp 2308 40
imp 2309 40
all 2310
imp 2311 40
imp 2312 40
imp 180 2313
imp 2314 40
imp 2315 40
all 2316
imp 2317 40
imp 175 2318
imp 173 2319
imp 168 2320
imp 2226 2321
imp 56 2322
imp 53 2323
all 2324
all 2325
all 2326
all 2327
imp 152 2328
all 2329
+ 319 434
* 856 2331
+ 311 439
* 283 2333
+ 2332 2334
+ 855 2335
+ 2336 51
* 283 2331
* 856 2333
+ 2338 2339
+ 865 2340
+ 2341 50
= 2337 2342
+ 299 455
+ 2344 874
+ 2345 37
+ 281 463
+ 2347 879
+ 2348 54
= 2346 2349
imp 2350 40
imp 56 2351
imp 2352 40
imp 2353 40
imp 2343 2354
imp 2355 40
imp 2356 40
imp 53 2357
imp 2358 40
imp 2359 40
imp 277 2360
imp 2361 40
imp 2362 40
imp 269 2363
imp 2364 40
imp 2365 40
all 2366
imp 2367 40
imp 2368 40
all 2369
imp 2370 40
imp 2371 40
all 2372
imp 2373 40
imp 2374 40
all 2375
imp 2376 40
imp 2377 40
all 2378
imp 2379 40
imp 2380 40
all 2381
imp 2382 40
imp 2383 40
all 2384
imp 2385 40
imp 2386 40
all 2387
imp 2388 40
imp 268 2389
imp 252 2390
imp 235 2391
all 2392
all 2393
all 2394
imp 2395 40
imp 425 2396
imp 2397 40
imp 2398 40
imp 206 2399
imp 2400 40
imp 2401 40
all 2402
imp 2403 40
imp 2404 40
all 2405
imp 2406 40
imp 2407 40
imp 403 2408
imp 2409 40
imp 2410 40
all 2411
imp 2412 40
imp 2330 2413
imp 146 2414
imp 143 2415
imp 142 2416
imp 137 2417
imp 2217 2418
imp 113 2419
imp 111 2420
imp 2208 2421
imp 2177 2422
imp 2159 2423
imp 1656 2424
imp 2157 2425
all 2426
all 2427
all 2428
all 2429
all 2430
* 1132 844
= 2432 3
* 153 153
+ 2434 2160
* 844 18
* 1132 21
+ 2436 2437
+ 2435 2438
+ 2439 3
* 65 153
+ 2441 1954
* 1132 18
* 844 21
+ 2443 2444
+ 2442 2445
+ 2446 32
= 2440 2447
+ 32 153
s 2449
+ 2450 37
= 2451 844
imp 2452 40
all 2453
imp 2454 40
+ 431 433
+ 2456 37
= 2457 91
imp 2458 40
all 2459
imp 2460 40
imp 87 2461
imp 2226 2462
imp 56 2463
imp 53 2464
all 2465
all 2466
all 2467
all 2468
imp 2469 40
imp 49 2470
imp 2471 40
imp 2472 40
imp 2455 2473
imp 2474 40
* 1132 119
+ 2213 2476
+ 115 2477
+ 2478 3
* 1132 116
+ 2480 2209
+ 125 2481
+ 2482 32
= 2479 2483
* 426 67
+ 2222 2485
+ 59 2486
+ 2487 3
* 426 63
+ 2489 2218
+ 73 2490
+ 2491 32
= 2488 2492
* 6 2024
+ 2494 2237
v n36
* 2496 288
* 2229 293
+ 2497 2498
+ 2495 2499
+ 2500 51
* 9 2024
+ 2502 2227
* 2229 288
* 2496 293
+ 2504 2505
+ 2503 2506
+ 2507 50
= 2501 2508
* 10 2024
+ 2510 2251
+ 309 2511
+ 2512 37
* 83 2024
+ 2514 2246
+ 317 2515
+ 2516 54
= 2513 2517
imp 2518 40
imp 56 2519
imp 2520 40
imp 2521 40
imp 2509 2522
imp 2523 40
imp 2524 40
imp 53 2525
imp 2526 40
imp 2527 40
imp 277 2528
imp 2529 40
imp 2530 40
imp 269 2531
imp 2532 40
imp 2533 40
all 2534
imp 2535 40
imp 2536 40
all 2537
imp 2538 40
imp 2539 40
all 2540
imp 2541 40
imp 2542 40
all 2543
imp 2544 40
imp 2545 40
all 2546
imp 2547 40
imp 2548 40
all 2549
imp 2550 40
imp 2551 40
all 2552
imp 2553 40
imp 2554 40
all 2555
imp 2556 40
imp 268 2557
imp 252 2558
imp 235 2559
all 2560
all 2561
all 2562
imp 2563 40
imp 231 2564
imp 2565 40
imp 2566 40
imp 206 2567
imp 2568 40
imp 2569 40
all 2570
imp 2571 40
imp 2572 40
all 2573
imp 2574 40
imp 2575 40
imp 180 2576
imp 2577 40
imp 2578 40
all 2579
imp 2580 40
imp 175 2581
imp 173 2582
imp 168 2583
imp 2493 2584
imp 56 2585
imp 53 2586
all 2587
all 2588
all 2589
all 2590
imp 152 2591
all 2592
* 1144 435
* 856 440
+ 2594 2595
+ 1143 2596
+ 2597 51
* 856 435
* 1144 440
+ 2599 2600
+ 1151 2601
+ 2602 50
= 2598 2603
+ 456 1159
+ 2605 37
+ 464 1163
+ 2607 54
= 2606 2608
imp 2609 40
imp 56 2610
imp 2611 40
imp 2612 40
imp 2604 2613
imp 2614 40
imp 2615 40
imp 53 2616
imp 2617 40
imp 2618 40
imp 277 2619
imp 2620 40
imp 2621 40
imp 269 2622
imp 2623 40
imp 2624 40
all 2625
imp 2626 40
imp 2627 40
all 2628
imp 2629 40
imp 2630 40
all 2631
imp 2632 40
imp 2633 40
all 2634
imp 2635 40
imp 2636 40
all 2637
imp 2638 40
imp 2639 40
all 2640
imp 2641 40
imp 2642 40
all 2643
imp 2644 40
imp 2645 40
all 2646
imp 2647 40
imp 268 2648
imp 252 2649
imp 235 2650
all 2651
all 2652
all 2653
imp 2654 40
imp 425 2655
imp 2656 40
imp 2657 40
imp 206 2658
imp 2659 40
imp 2660 40
all 2661
imp 2662 40
imp 2663 40
all 2664
imp 2665 40
imp 2666 40
imp 403 2667
imp 2668 40
imp 2669 40
all 2670
imp 2671 40
imp 2593 2672
imp 146 2673
imp 143 2674
imp 142 2675
imp 137 2676
imp 2484 2677
imp 113 2678
imp 111 2679
imp 2475 2680
imp 2448 2681
imp 12 2682
imp 1955 2683
imp 2433 2684
all 2685
all 2686
all 2687
all 2688
all 2689
all 2690
* 638 1132
= 2692 3
* 844 6
= 2694 3
* 844 844
+ 2696 14
* 638 21
+ 2443 2698
+ 2697 2699
+ 2700 3
* 6 844
+ 2702 2694
* 638 18
+ 2704 2437
+ 2703 2705
+ 2706 32
= 2701 2707
= 38 1132
imp 2709 40
all 2710
imp 2711 40
+ 428 88
+ 2713 37
= 2714 91
imp 2715 40
all 2716
imp 2717 40
imp 87 2718
imp 2493 2719
imp 56 2720
imp 53 2721
all 2722
all 2723
all 2724
all 2725
imp 2726 40
imp 49 2727
imp 2728 40
imp 2729 40
imp 2712 2730
imp 2731 40
* 638 119
+ 2480 2733
+ 115 2734
+ 2735 3
* 638 116
+ 2737 2476
+ 125 2738
+ 2739 32
= 2736 2740
* 437 67
+ 2489 2742
+ 59 2743
+ 2744 3
* 437 63
+ 2746 2485
+ 73 2747
+ 2748 32
= 2745 2749
* 6 2229
+ 2751 281
v n37
* 2753 288
+ 2754 2505
+ 2752 2755
+ 2756 51
* 9 2229
+ 2758 299
* 2753 293
+ 2497 2760
+ 2759 2761
+ 2762 50
= 2757 2763
* 10 2229
+ 2765 311
+ 309 2766
+ 2767 37
* 83 2229
+ 2769 319
+ 317 2770
+ 2771 54
= 2768 2772
imp 2773 40
imp 56 2774
imp 2775 40
imp 2776 40
imp 2764 2777
imp 2778 40
imp 2779 40
imp 53 2780
imp 2781 40
imp 2782 40
imp 277 2783
imp 2784 40
imp 2785 40
imp 269 2786
imp 2787 40
imp 2788 40
all 2789
imp 2790 40
imp 2791 40
all 2792
imp 2793 40
imp 2794 40
all 2795
imp 2796 40
imp 2797 40
all 2798
imp 2799 40
imp 2800 40
all 2801
imp 2802 40
imp 2803 40
all 2804
imp 2805 40
imp 2806 40
all 2807
imp 2808 40
imp 2809 40
all 2810
imp 2811 40
imp 268 2812
imp 252 2813
imp 235 2814
all 2815
all 2816
all 2817
imp 2818 40
imp 231 2819
imp 2820 40
imp 2821 40
imp 206 2822
imp 2823 40
imp 2824 40
all 2825
imp 2826 40
imp 2827 40
all 2828
imp 2829 40
imp 2830 40
imp 180 2831
imp 2832 40
imp 2833 40
all 2834
imp 2835 40
imp 175 2836
imp 173 2837
imp 168 2838
imp 2750 2839
imp 56 2840
imp 53 2841
all 2842
all 2843
all 2844
all 2845
imp 152 2846
all 2847
+ 1437 429
* 1439 435
+ 2850 2600
+ 2849 2851
+ 2852 51
+ 1445 446
* 1439 440
+ 2594 2855
+ 2854 2856
+ 2857 50
= 2853 2858
+ 1453 458
+ 456 2860
+ 2861 37
+ 1457 466
+ 464 2863
+ 2864 54
= 2862 2865
imp 2866 40
imp 56 2867
imp 2868 40
imp 2869 40
imp 2859 2870
imp 2871 40
imp 2872 40
imp 53 2873
imp 2874 40
imp 2875 40
imp 277 2876
imp 2877 40
imp 2878 40
imp 269 2879
imp 2880 40
imp 2881 40
all 2882
imp 2883 40
imp 2884 40
all 2885
imp 2886 40
imp 2887 40
all 2888
imp 2889 40
imp 2890 40
all 2891
imp 2892 40
imp 2893 40
all 2894
imp 2895 40
imp 2896 40
all 2897
imp 2898 40
imp 2899 40
all 2900
imp 2901 40
imp 2902 40
all 2903
imp 2904 40
imp 268 2905
imp 252 2906
imp 235 2907
all 2908
all 2909
all 2910
imp 2911 40
imp 425 2912
imp 2913 40
imp 2914 40
imp 206 2915
imp 2916 40
imp 2917 40
all 2918
imp 2919 40
imp 2920 40
all 2921
imp 2922 40
imp 2923 40
imp 403 2924
imp 2925 40
imp 2926 40
all 2927
imp 2928 40
imp 2848 2929
imp 146 2930
imp 143 2931
imp 142 2932
imp 137 2933
imp 2741 2934
imp 113 2935
imp 111 2936
imp 2732 2937
imp 2708 2938
imp 12 2939
imp 2695 2940
imp 2693 2941
all 2942
all 2943
all 2944
all 2945
all 2946
all 2947
all 2948
* 433 638
= 2950 3
* 433 21
+ 2704 2952
+ 15 2953
+ 2954 3
* 433 18
+ 2956 2698
+ 27 2957
+ 2958 32
= 2955 2959
imp 2750 96
imp 56 2961
imp 53 2962
all 2963
all 2964
all 2965
all 2966
imp 2967 40
imp 49 2968
imp 2969 40
imp 2970 40
imp 43 2971
imp 2972 40
* 433 119
+ 2737 2974
+ 115 2975
+ 2976 3
* 433 116
+ 2978 2733
+ 125 2979
+ 2980 32
= 2977 2981
* 286 67
+ 2746 2983
+ 59 2984
+ 2985 3
* 286 63
+ 2987 2742
+ 73 2988
+ 2989 32
= 2986 2990
v n38
* 2992 288
+ 2993 2760
+ 282 2994
+ 2995 51
* 2992 293
+ 2754 2997
+ 300 2998
+ 2999 50
= 2996 3000
imp 3001 327
imp 3002 40
imp 3003 40
imp 53 3004
imp 3005 40
imp 3006 40
imp 277 3007
imp 3008 40
imp 3009 40
imp 269 3010
imp 3011 40
imp 3012 40
all 3013
imp 3014 40
imp 3015 40
all 3016
imp 3017 40
imp 3018 40
all 3019
imp 3020 40
imp 3021 40
all 3022
imp 3023 40
imp 3024 40
all 3025
imp 3026 40
imp 3027 40
all 3028
imp 3029 40
imp 3030 40
all 3031
imp 3032 40
imp 3033 40
all 3034
imp 3035 40
imp 268 3036
imp 252 3037
imp 235 3038
all 3039
all 3040
all 3041
imp 3042 40
imp 231 3043
imp 3044 40
imp 3045 40
imp 206 3046
imp 3047 40
imp 3048 40
all 3049
imp 3050 40
imp 3051 40
all 3052
imp 3053 40
imp 3054 40
imp 180 3055
imp 3056 40
imp 3057 40
all 3058
imp 3059 40
imp 175 3060
imp 173 3061
imp 168 3062
imp 2991 3063
imp 56 3064
imp 53 3065
all 3066
all 3067
all 3068
all 3069
imp 152 3070
all 3071
* 1736 435
+ 3073 2855
+ 430 3074
+ 3075 51
* 1736 440
+ 2850 3077
+ 447 3078
+ 3079 50
= 3076 3080
imp 3081 474
imp 3082 40
imp 3083 40
imp 53 3084
imp 3085 40
imp 3086 40
imp 277 3087
imp 3088 40
imp 3089 40
imp 269 3090
imp 3091 40
imp 3092 40
all 3093
imp 3094 40
imp 3095 40
all 3096
imp 3097 40
imp 3098 40
all 3099
imp 3100 40
imp 3101 40
all 3102
imp 3103 40
imp 3104 40
all 3105
imp 3106 40
imp 3107 40
all 3108
imp 3109 40
imp 3110 40
all 3111
imp 3112 40
imp 3113 40
all 3114
imp 3115 40
imp 268 3116
imp 252 3117
imp 235 3118
all 3119
all 3120
all 3121
imp 3122 40
imp 425 3123
imp 3124 40
imp 3125 40
imp 206 3126
imp 3127 40
imp 3128 40
all 3129
imp 3130 40
imp 3131 40
all 3132
imp 3133 40
imp 3134 40
imp 403 3135
imp 3136 40
imp 3137 40
all 3138
imp 3139 40
imp 3072 3140
imp 146 3141
imp 143 3142
imp 142 3143
imp 137 3144
imp 2982 3145
imp 113 3146
imp 111 3147
imp 2973 3148
imp 2960 3149
imp 12 3150
imp 8 3151
imp 2951 3152
all 3153
all 3154
all 3155
all 3156
all 3157
all 3158
all 3159
all 3160
* 431 1
= 3162 3
* 431 21
+ 19 3164
+ 15 3165
+ 3166 3
* 431 18
+ 3168 29
+ 27 3169
+ 3170 32
= 3167 3171
+ 64 2983
+ 59 3173
+ 3174 3
+ 2987 75
+ 73 3176
+ 3177 32
= 3175 3178
imp 3179 96
imp 56 3180
imp 53 3181
all 3182
all 3183
all 3184
all 3185
imp 3186 40
imp 49 3187
imp 3188 40
imp 3189 40
imp 43 3190
imp 3191 40
* 431 119
+ 117 3193
+ 115 3194
+ 3195 3
* 431 116
+ 3197 127
+ 125 3198
+ 3199 32
= 3196 3200
* 284 67
+ 74 3202
+ 59 3203
+ 3204 3
* 284 63
+ 3206 68
+ 73 3207
+ 3208 32
= 3205 3209
v n39
* 3211 288
+ 3212 294
+ 282 3213
+ 3214 51
* 3211 293
+ 301 3216
+ 300 3217
+ 3218 50
= 3215 3219
imp 3220 327
imp 3221 40
imp 3222 40
imp 53 3223
imp 3224 40
imp 3225 40
imp 277 3226
imp 3227 40
imp 3228 40
imp 269 3229
imp 3230 40
imp 3231 40
all 3232
imp 3233 40
imp 3234 40
all 3235
imp 3236 40
imp 3237 40
all 3238
imp 3239 40
imp 3240 40
all 3241
imp 3242 40
imp 3243 40
all 3244
imp 3245 40
imp 3246 40
all 3247
imp 3248 40
imp 3249 40
all 3250
imp 3251 40
imp 3252 40
all 3253
imp 3254 40
imp 268 3255
imp 252 3256
imp 235 3257
all 3258
all 3259
all 3260
imp 3261 40
imp 231 3262
imp 3263 40
imp 3264 40
imp 206 3265
imp 3266 40
imp 3267 40
all 3268
imp 3269 40
imp 3270 40
all 3271
imp 3272 40
imp 3273 40
imp 180 3274
imp 3275 40
imp 3276 40
all 3277
imp 3278 40
imp 175 3279
imp 173 3280
imp 168 3281
imp 3210 3282
imp 56 3283
imp 53 3284
all 3285
all 3286
all 3287
all 3288
imp 152 3289
all 3290
* 2024 435
+ 3292 441
+ 430 3293
+ 3294 51
* 2024 440
+ 448 3296
+ 447 3297
+ 3298 50
= 3295 3299
imp 3300 474
imp 3301 40
imp 3302 40
imp 53 3303
imp 3304 40
imp 3305 40
imp 277 3306
imp 3307 40
imp 3308 40
imp 269 3309
imp 3310 40
imp 3311 40
all 3312
imp 3313 40
imp 3314 40
all 3315
imp 3316 40
imp 3317 40
all 3318
imp 3319 40
imp 3320 40
all 3321
imp 3322 40
imp 3323 40
all 3324
imp 3325 40
imp 3326 40
all 3327
imp 3328 40
imp 3329 40
all 3330
imp 3331 40
imp 3332 40
all 3333
imp 3334 40
imp 268 3335
imp 252 3336
imp 235 3337
all 3338
all 3339
all 3340
imp 3341 40
imp 425 3342
imp 3343 40
imp 3344 40
imp 206 3345
imp 3346 40
imp 3347 40
all 3348
imp 3349 40
imp 3350 40
all 3351
imp 3352 40
imp 3353 40
imp 403 3354
imp 3355 40
imp 3356 40
all 3357
imp 3358 40
imp 3291 3359
imp 146 3360
imp 143 3361
imp 142 3362
imp 137 3363
imp 3201 3364
imp 113 3365
imp 111 3366
imp 3192 3367
imp 3172 3368
imp 12 3369
imp 8 3370
imp 3163 3371
all 3372
all 3373
all 3374
all 3375
all 3376
all 3377
all 3378
all 3379
all 3380
mp 557 769 769
spec 556 0 3382
spec 3381 1 3383
spec 3161 5 3384
spec 2949 6 3385
spec 2691 9 3386
spec 2431 10 3387
spec 2155 50 3388
spec 1953 51 3389
spec 1654 54 3390
spec 1365 37 3391
spec 1057 83 3392
mp 4 3393 769
mp 8 3394 769
mp 12 3395 769
mp 34 3396 769
mp 109 3397 769
mp 53 3398 769
mp 56 3399 769
mp 784 3400 769
mp 168 3401 769
mp 173 3402 769
mp 175 3403 769
mp 751 3404 769
mp 775 3405 769
mp 768 769 3406
intro 3407
* 51 37
= 3409 3
+ 58 62
* 0 3411
* 37 51
+ 3413 3409
* 604 3414
+ 3412 3415
+ 115 3416
+ 3417 3
* 604 3411
* 0 3414
+ 3419 3420
+ 125 3421
+ 3422 32
= 3418 3423
= 169 50
imp 3425 40
all 3426
imp 3427 40
= 138 3
+ 9 83
* 3430 3430
+ 3431 9
+ 406 3432
* 3433 3433
+ 3434 406
s 3435
+ 3436 37
= 3437 218
imp 3438 40
all 3439
imp 3440 40
+ 223 3435
= 51 3442
imp 3443 40
all 3444
imp 3445 40
imp 3446 40
imp 3441 3447
imp 3448 40
imp 3449 1027
imp 3450 40
imp 3451 40
imp 206 3452
imp 3453 40
imp 3454 40
all 3455
imp 3456 40
imp 3457 40
all 3458
imp 3459 40
imp 3460 40
imp 403 3461
imp 3462 40
imp 3463 40
all 3464
imp 3465 40
imp 3429 3466
imp 3428 3467
imp 137 3468
imp 3424 3469
imp 3410 3470
imp 111 3471
imp 834 3472
imp 801 3473
imp 562 3474
imp 560 3475
imp 786 3476
* 604 63
+ 3478 599
+ 566 3479
+ 3480 3
* 604 67
+ 595 3482
+ 569 3483
+ 3484 32
= 3481 3485
+ 1248 211
* 3487 3487
+ 3488 1248
s 3489
+ 3490 37
= 3491 218
imp 3492 40
all 3493
imp 3494 40
+ 223 3489
= 51 3496
imp 3497 40
all 3498
imp 3499 40
imp 3500 40
imp 3495 3501
imp 3502 40
imp 3503 1334
imp 3504 40
imp 3505 40
imp 206 3506
imp 3507 40
imp 3508 40
all 3509
imp 3510 40
imp 3511 40
all 3512
imp 3513 40
imp 3514 40
imp 1245 3515
imp 3516 40
imp 3517 40
all 3518
imp 3519 40
imp 636 3520
imp 173 3521
imp 594 3522
imp 3486 3523
imp 56 3524
imp 564 3525
imp 1107 3526
imp 1074 3527
imp 8 3528
imp 4 3529
imp 1059 3530
all 3531
* 9 51
= 3533 3
+ 16 58
+ 3535 596
+ 3536 3
* 51 9
+ 3538 3533
+ 3539 600
+ 3540 32
= 3537 3541
= 164 6
imp 3543 40
all 3544
imp 3545 40
+ 5 83
= 169 3547
imp 3548 40
all 3549
imp 3550 40
+ 0 9
* 3552 3552
+ 3553 0
+ 3554 211
* 3555 3555
+ 3556 3554
s 3557
+ 3558 37
= 3559 218
imp 3560 40
all 3561
imp 3562 40
+ 223 3557
= 51 3564
imp 3565 40
all 3566
imp 3567 40
imp 3568 40
imp 3563 3569
imp 3570 40
imp 3571 1622
imp 3572 40
imp 3573 40
imp 206 3574
imp 3575 40
imp 3576 40
all 3577
imp 3578 40
imp 3579 40
all 3580
imp 3581 40
imp 3582 40
imp 3551 3583
imp 3584 40
imp 3585 40
all 3586
imp 3587 40
imp 636 3588
imp 173 3589
imp 3546 3590
imp 3542 3591
imp 56 3592
imp 3534 3593
imp 1415 3594
imp 1382 3595
imp 560 3596
imp 786 3597
imp 1367 3598
all 3599
all 3600
imp 231 1920
imp 3602 40
imp 3603 40
imp 206 3604
imp 3605 40
imp 3606 40
all 3607
imp 3608 40
imp 3609 40
all 3610
imp 3611 40
imp 3612 40
imp 180 3613
imp 3614 40
imp 3615 40
all 3616
imp 3617 40
imp 636 3618
imp 173 3619
imp 168 3620
imp 79 3621
imp 56 3622
imp 53 3623
imp 1704 3624
imp 1671 3625
imp 4 3626
imp 1059 3627
imp 1656 3628
all 3629
all 3630
all 3631
* 604 83
= 3633 3
+ 1368 114
* 65 3635
* 83 604
+ 3637 3633
* 153 3638
+ 3636 3639
+ 1957 3640
+ 3641 3
* 153 3635
* 65 3638
+ 3643 3644
+ 1964 3645
+ 3646 32
= 3642 3647
= 590 88
imp 3649 40
all 3650
imp 3651 40
imp 3652 1998
imp 3653 40
imp 3654 40
imp 1977 3655
imp 3656 40
+ 285 639
* 283 3658
+ 291 642
* 290 3660
+ 3659 3661
+ 282 3662
+ 3663 51
* 290 3658
* 283 3660
+ 3665 3666
+ 300 3667
+ 3668 50
= 3664 3669
+ 307 655
+ 3671 312
+ 3672 37
+ 315 660
+ 3674 320
+ 3675 54
= 3673 3676
imp 3677 40
imp 56 3678
imp 3679 40
imp 3680 40
imp 3670 3681
imp 3682 40
imp 3683 40
imp 53 3684
imp 3685 40
imp 3686 40
imp 277 3687
imp 3688 40
imp 3689 40
imp 269 3690
imp 3691 40
imp 3692 40
all 3693
imp 3694 40
imp 3695 40
all 3696
imp 3697 40
imp 3698 40
all 3699
imp 3700 40
imp 3701 40
all 3702
imp 3703 40
imp 3704 40
all 3705
imp 3706 40
imp 3707 40
all 3708
imp 3709 40
imp 3710 40
all 3711
imp 3712 40
imp 3713 40
all 3714
imp 3715 40
imp 268 3716
imp 252 3717
imp 235 3718
all 3719
all 3720
all 3721
imp 3722 40
imp 231 3723
imp 3724 40
imp 3725 40
imp 206 3726
imp 3727 40
imp 3728 40
all 3729
imp 3730 40
imp 3731 40
all 3732
imp 3733 40
imp 3734 40
imp 180 3735
imp 3736 40
imp 3737 40
all 3738
imp 3739 40
imp 636 3740
imp 173 3741
imp 168 3742
imp 162 3743
imp 56 3744
imp 53 3745
imp 3657 3746
imp 3648 3747
imp 3634 3748
imp 1367 3749
imp 1955 3750
all 3751
all 3752
all 3753
all 3754
* 153 566
* 844 569
+ 3756 3757
+ 2161 3758
+ 3759 3
* 844 566
* 153 569
+ 3761 3762
+ 2171 3763
+ 3764 32
= 3760 3765
imp 594 2203
imp 3767 40
imp 3768 40
imp 2184 3769
imp 3770 40
* 856 640
* 283 643
+ 3772 3773
+ 855 3774
+ 3775 51
* 283 640
* 856 643
+ 3777 3778
+ 865 3779
+ 3780 50
= 3776 3781
+ 656 874
+ 3783 37
+ 661 879
+ 3785 54
= 3784 3786
imp 3787 40
imp 56 3788
imp 3789 40
imp 3790 40
imp 3782 3791
imp 3792 40
imp 3793 40
imp 53 3794
imp 3795 40
imp 3796 40
imp 277 3797
imp 3798 40
imp 3799 40
imp 269 3800
imp 3801 40
imp 3802 40
all 3803
imp 3804 40
imp 3805 40
all 3806
imp 3807 40
imp 3808 40
all 3809
imp 3810 40
imp 3811 40
all 3812
imp 3813 40
imp 3814 40
all 3815
imp 3816 40
imp 3817 40
all 3818
imp 3819 40
imp 3820 40
all 3821
imp 3822 40
imp 3823 40
all 3824
imp 3825 40
imp 268 3826
imp 252 3827
imp 235 3828
all 3829
all 3830
all 3831
imp 3832 40
imp 231 3833
imp 3834 40
imp 3835 40
imp 206 3836
imp 3837 40
imp 3838 40
all 3839
imp 3840 40
imp 3841 40
all 3842
imp 3843 40
imp 3844 40
imp 180 3845
imp 3846 40
imp 3847 40
all 3848
imp 3849 40
imp 636 3850
imp 173 3851
imp 168 3852
imp 853 3853
imp 56 3854
imp 53 3855
imp 3771 3856
imp 3766 3857
imp 564 3858
imp 1656 3859
imp 2157 3860
all 3861
all 3862
all 3863
all 3864
all 3865
* 153 9
= 3867 3
+ 2434 16
* 1132 569
+ 3761 3870
+ 3869 3871
+ 3872 3
* 9 153
+ 3874 3867
* 1132 566
+ 3876 3757
+ 3875 3877
+ 3878 32
= 3873 3879
= 584 844
imp 3881 40
all 3882
imp 3883 40
+ 431 604
+ 3885 37
= 3886 91
imp 3887 40
all 3888
imp 3889 40
imp 87 3890
imp 2226 3891
imp 56 3892
imp 53 3893
all 3894
all 3895
all 3896
all 3897
imp 3898 40
imp 594 3899
imp 3900 40
imp 3901 40
imp 3884 3902
imp 3903 40
+ 1142 462
* 1144 640
+ 3906 3778
+ 3905 3907
+ 3908 51
+ 1150 454
* 1144 643
+ 3772 3911
+ 3910 3912
+ 3913 50
= 3909 3914
+ 1158 438
+ 656 3916
+ 3917 37
+ 1162 432
+ 661 3919
+ 3920 54
= 3918 3921
imp 3922 40
imp 56 3923
imp 3924 40
imp 3925 40
imp 3915 3926
imp 3927 40
imp 3928 40
imp 53 3929
imp 3930 40
imp 3931 40
imp 277 3932
imp 3933 40
imp 3934 40
imp 269 3935
imp 3936 40
imp 3937 40
all 3938
imp 3939 40
imp 3940 40
all 3941
imp 3942 40
imp 3943 40
all 3944
imp 3945 40
imp 3946 40
all 3947
imp 3948 40
imp 3949 40
all 3950
imp 3951 40
imp 3952 40
all 3953
imp 3954 40
imp 3955 40
all 3956
imp 3957 40
imp 3958 40
all 3959
imp 3960 40
imp 268 3961
imp 252 3962
imp 235 3963
all 3964
all 3965
all 3966
imp 3967 40
imp 231 3968
imp 3969 40
imp 3970 40
imp 206 3971
imp 3972 40
imp 3973 40
all 3974
imp 3975 40
imp 3976 40
all 3977
imp 3978 40
imp 3979 40
imp 180 3980
imp 3981 40
imp 3982 40
all 3983
imp 3984 40
imp 636 3985
imp 173 3986
imp 168 3987
imp 1141 3988
imp 56 3989
imp 53 3990
imp 3904 3991
imp 3880 3992
imp 564 3993
imp 3868 3994
imp 2433 3995
all 3996
all 3997
all 3998
all 3999
all 4000
all 4001
* 638 569
+ 3876 4003
+ 565 4004
+ 4005 3
* 638 566
+ 4007 3870
+ 575 4008
+ 4009 32
= 4006 4010
imp 2493 611
imp 56 4012
imp 53 4013
all 4014
all 4015
all 4016
all 4017
imp 4018 40
imp 594 4019
imp 4020 40
imp 4021 40
imp 588 4022
imp 4023 40
* 1439 640
+ 4025 3911
+ 637 4026
+ 4027 51
* 1439 643
+ 3906 4029
+ 648 4030
+ 4031 50
= 4028 4032
imp 4033 669
imp 4034 40
imp 4035 40
imp 53 4036
imp 4037 40
imp 4038 40
imp 277 4039
imp 4040 40
imp 4041 40
imp 269 4042
imp 4043 40
imp 4044 40
all 4045
imp 4046 40
imp 4047 40
all 4048
imp 4049 40
imp 4050 40
all 4051
imp 4052 40
imp 4053 40
all 4054
imp 4055 40
imp 4056 40
all 4057
imp 4058 40
imp 4059 40
all 4060
imp 4061 40
imp 4062 40
all 4063
imp 4064 40
imp 4065 40
all 4066
imp 4067 40
imp 268 4068
imp 252 4069
imp 235 4070
all 4071
all 4072
all 4073
imp 4074 40
imp 231 4075
imp 4076 40
imp 4077 40
imp 206 4078
imp 4079 40
imp 4080 40
all 4081
imp 4082 40
imp 4083 40
all 4084
imp 4085 40
imp 4086 40
imp 180 4087
imp 4088 40
imp 4089 40
all 4090
imp 4091 40
imp 636 4092
imp 173 4093
imp 168 4094
imp 1436 4095
imp 56 4096
imp 53 4097
imp 4024 4098
imp 4011 4099
imp 564 4100
imp 562 4101
imp 2693 4102
all 4103
all 4104
all 4105
all 4106
all 4107
all 4108
all 4109
* 433 5
= 4111 3
* 433 569
+ 567 4113
+ 565 4114
+ 4115 3
* 433 566
+ 4117 577
+ 575 4118
+ 4119 32
= 4116 4120
+ 595 2742
+ 59 4122
+ 4123 3
+ 2746 599
+ 73 4125
+ 4126 32
= 4124 4127
imp 4128 611
imp 56 4129
imp 53 4130
all 4131
all 4132
all 4133
all 4134
imp 4135 40
imp 594 4136
imp 4137 40
imp 4138 40
imp 588 4139
imp 4140 40
+ 625 1725
+ 59 4142
+ 4143 3
+ 1729 631
+ 73 4145
+ 4146 32
= 4144 4147
* 1736 640
+ 4149 644
+ 637 4150
+ 4151 51
* 1736 643
+ 649 4153
+ 648 4154
+ 4155 50
= 4152 4156
imp 4157 669
imp 4158 40
imp 4159 40
imp 53 4160
imp 4161 40
imp 4162 40
imp 277 4163
imp 4164 40
imp 4165 40
imp 269 4166
imp 4167 40
imp 4168 40
all 4169
imp 4170 40
imp 4171 40
all 4172
imp 4173 40
imp 4174 40
all 4175
imp 4176 40
imp 4177 40
all 4178
imp 4179 40
imp 4180 40
all 4181
imp 4182 40
imp 4183 40
all 4184
imp 4185 40
imp 4186 40
all 4187
imp 4188 40
imp 4189 40
all 4190
imp 4191 40
imp 268 4192
imp 252 4193
imp 235 4194
all 4195
all 4196
all 4197
imp 4198 40
imp 231 4199
imp 4200 40
imp 4201 40
imp 206 4202
imp 4203 40
imp 4204 40
all 4205
imp 4206 40
imp 4207 40
all 4208
imp 4209 40
imp 4210 40
imp 180 4211
imp 4212 40
imp 4213 40
all 4214
imp 4215 40
imp 636 4216
imp 173 4217
imp 168 4218
imp 4148 4219
imp 56 4220
imp 53 4221
imp 4141 4222
imp 4121 4223
imp 564 4224
imp 562 4225
imp 4112 4226
all 4227
all 4228
all 4229
all 4230
all 4231
all 4232
all 4233
all 4234
mp 749 769 769
spec 748 0 4236
spec 4235 1 4237
spec 4110 5 4238
spec 4002 6 4239
spec 3866 9 4240
spec 3755 10 4241
spec 3632 50 4242
spec 3601 51 4243
spec 3532 54 4244
spec 3477 37 4245
mp 4 4246 769
mp 8 4247 769
mp 12 4248 769
mp 34 4249 769
mp 109 4250 769
mp 53 4251 769
mp 56 4252 769
mp 784 4253 769
mp 168 4254 769
mp 173 4255 769
mp 636 4256 769
mp 768 769 4257
intro 4258
mp 751 3408 4259
intro 4260
dne 4261
intro 4262
intro 4263
intro 4264
intro 4265
intro 4266
intro 4267
gen 4268
gen 4269
gen 4270
gen 4271
intro 4272
intro 4273
intro 4274
intro 4275
intro 4276
intro 4277
gen 4278
gen 4279
gen 4280
gen 4281
gen 4282
gen 4283
gen 4284
intro 4285
intro 4286
intro 4287
intro 769
mp 750 4288 4289
intro 4290
mp 558 4291 4289"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → (((∀ n14 : Nat, ((((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10) → False)) → False) → ((∀ n14 : Nat, ((((n2 + n3) + n14) = (n10 + n11)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n6) → False)) → False) → (((∀ n10 : Nat, (((n9 + n10) = n8) → False)) → False) → (((n8 + n9) = 0) → ((∀ n10 : Nat, (((((∀ n11 : Nat, (((n10 + n11) = (n6 + n7)) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6))) + n13) = (Nat.succ ((Nat.succ n10) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n10) * n12))) + ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n10) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n5) + n11) = n4) → False)) → False) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((n11 * n12) = 0) → (((n13 * n14) = 0) → ((((((n11 * n11) + (n12 * n12)) + ((n1 * ((n13 * n13) + (n14 * n14))) + (n0 * ((n14 * n13) + (n13 * n14))))) + 0) = ((((n12 * n11) + (n11 * n12)) + ((n0 * ((n13 * n13) + (n14 * n14))) + (n1 * ((n14 * n13) + (n13 * n14))))) + (Nat.succ 0))) → (((∀ n15 : Nat, ((((Nat.succ ((Nat.succ 0) + n12)) + n15) = n11) → False)) → False) → ((∀ n15 : Nat, ((((n2 + n3) + n15) = (n11 + n12)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (((∀ n11 : Nat, ((((Nat.succ n7) + n11) = n6) → False)) → False) → (((∀ n11 : Nat, (((n9 + n11) = n8) → False)) → False) → (((n6 + n7) = n10) → ((((n8 + n9) = 0) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n10) → False)) → False) → (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((n12 * n13) = 0) → (((n14 * n15) = 0) → ((((((n12 * n12) + (n13 * n13)) + ((n1 * ((n14 * n14) + (n15 * n15))) + (n0 * ((n15 * n14) + (n14 * n15))))) + 0) = ((((n13 * n12) + (n12 * n13)) + ((n0 * ((n14 * n14) + (n15 * n15))) + (n1 * ((n15 * n14) + (n14 * n15))))) + (Nat.succ 0))) → (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n12) → False)) → False) → (((∀ n16 : Nat, (((n15 + n16) = n14) → False)) → False) → (((n12 + n13) = n11) → ((∀ n16 : Nat, (((((∀ n17 : Nat, (((n16 + n17) = (n12 + n13)) → False)) → False) → (((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n19 : Nat, ((((Nat.succ ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12))) + n19) = (Nat.succ ((Nat.succ n16) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n16) * n18))) + ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12)))) → False)) → False) → False)) → False) → ((∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n19) + n22) = n16) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n20) + n22) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n22 : Nat, ((n17 = ((n22 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n22 : Nat, ((n17 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + n21)) → False)) → False) → False)) → False) → ((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, ((((n20 = ((((((n22 + n23) * (n22 + n23)) + n22) + (((n24 + n25) * (n24 + n25)) + n24)) * ((((n22 + n23) * (n22 + n23)) + n22) + (((n24 + n25) * (n24 + n25)) + n24))) + (((n22 + n23) * (n22 + n23)) + n22))) → ((((n21 = ((((((n26 + n27) * (n26 + n27)) + n26) + (((n28 + n29) * (n28 + n29)) + n28)) * ((((n26 + n27) * (n26 + n27)) + n26) + (((n28 + n29) * (n28 + n29)) + n28))) + (((n26 + n27) * (n26 + n27)) + n26))) → (((((n26 * n27) = 0) → ((((((((n22 * n2) + (n23 * n3)) + ((n0 * ((n24 * n4) + (n25 * n5))) + (n1 * ((n25 * n4) + (n24 * n5))))) + n27) = ((((n23 * n2) + (n22 * n3)) + ((n1 * ((n24 * n4) + (n25 * n5))) + (n0 * ((n25 * n4) + (n24 * n5))))) + n26)) → (((((n28 * n29) = 0) → ((((((n22 * n4) + (n23 * n5)) + ((n24 * n2) + (n25 * n3))) + n29) = ((((n23 * n4) + (n22 * n5)) + ((n25 * n2) + (n24 * n3))) + n28)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))) → ((∀ n11 : Nat, (((((∀ n12 : Nat, (((n11 + n12) = (n6 + n7)) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6))) + n14) = (Nat.succ ((Nat.succ n11) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n11) * n13))) + ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6)))) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n14) + n17) = n11) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + n16)) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, ((((n15 = ((((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19)) * ((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19))) + (((n17 + n18) * (n17 + n18)) + n17))) → ((((n16 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) → (((((n21 * n22) = 0) → ((((((((n17 * n2) + (n18 * n3)) + ((n0 * ((n19 * n4) + (n20 * n5))) + (n1 * ((n20 * n4) + (n19 * n5))))) + n22) = ((((n18 * n2) + (n17 * n3)) + ((n1 * ((n19 * n4) + (n20 * n5))) + (n0 * ((n20 * n4) + (n19 * n5))))) + n21)) → (((((n23 * n24) = 0) → ((((((n17 * n4) + (n18 * n5)) + ((n19 * n2) + (n20 * n3))) + n24) = ((((n18 * n4) + (n17 * n5)) + ((n20 * n2) + (n19 * n3))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n7 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n4) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((n7 * n8) = 0) → (((n9 * n10) = 0) → ((((((n7 * n7) + (n8 * n8)) + ((n1 * ((n9 * n9) + (n10 * n10))) + (n0 * ((n10 * n9) + (n9 * n10))))) + 0) = ((((n8 * n7) + (n7 * n8)) + ((n0 * ((n9 * n9) + (n10 * n10))) + (n1 * ((n10 * n9) + (n9 * n10))))) + (Nat.succ 0))) → (((∀ n11 : Nat, ((((Nat.succ ((Nat.succ 0) + n8)) + n11) = n7) → False)) → False) → ((∀ n11 : Nat, ((((n2 + n3) + n11) = (n7 + n8)) → False)) → False))))))))) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n6) → False)) → False) → (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n8 * n9) = 0) → (((n10 * n11) = 0) → ((((((n8 * n8) + (n9 * n9)) + ((n1 * ((n10 * n10) + (n11 * n11))) + (n0 * ((n11 * n10) + (n10 * n11))))) + 0) = ((((n9 * n8) + (n8 * n9)) + ((n0 * ((n10 * n10) + (n11 * n11))) + (n1 * ((n11 * n10) + (n10 * n11))))) + (Nat.succ 0))) → (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n8) → False)) → False) → (((∀ n12 : Nat, (((n11 + n12) = n10) → False)) → False) → (((n8 + n9) = n7) → ((∀ n12 : Nat, (((((∀ n13 : Nat, (((n12 + n13) = (n8 + n9)) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8))) + n15) = (Nat.succ ((Nat.succ n12) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n12) * n14))) + ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8)))) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n15) + n18) = n12) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + n17)) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, ((((n16 = ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) → ((((n17 = ((((((n22 + n23) * (n22 + n23)) + n22) + (((n24 + n25) * (n24 + n25)) + n24)) * ((((n22 + n23) * (n22 + n23)) + n22) + (((n24 + n25) * (n24 + n25)) + n24))) + (((n22 + n23) * (n22 + n23)) + n22))) → (((((n22 * n23) = 0) → ((((((((n18 * n2) + (n19 * n3)) + ((n0 * ((n20 * n4) + (n21 * n5))) + (n1 * ((n21 * n4) + (n20 * n5))))) + n23) = ((((n19 * n2) + (n18 * n3)) + ((n1 * ((n20 * n4) + (n21 * n5))) + (n0 * ((n21 * n4) + (n20 * n5))))) + n22)) → (((((n24 * n25) = 0) → ((((((n18 * n4) + (n19 * n5)) + ((n20 * n2) + (n21 * n3))) + n25) = ((((n19 * n4) + (n18 * n5)) + ((n21 * n2) + (n20 * n3))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))) → (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((n7 * n8) = 0) → (((n9 * n10) = 0) → ((((((n7 * n7) + (n8 * n8)) + ((n1 * ((n9 * n9) + (n10 * n10))) + (n0 * ((n10 * n9) + (n9 * n10))))) + 0) = ((((n8 * n7) + (n7 * n8)) + ((n0 * ((n9 * n9) + (n10 * n10))) + (n1 * ((n10 * n9) + (n9 * n10))))) + (Nat.succ 0))) → (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n7) → False)) → False) → (((∀ n11 : Nat, (((n10 + n11) = n9) → False)) → False) → (((n7 + n8) = n6) → ((∀ n11 : Nat, (((((∀ n12 : Nat, (((n11 + n12) = (n7 + n8)) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n14) = (Nat.succ ((Nat.succ n11) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n11) * n13))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n14) + n17) = n11) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + n16)) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, ((((n15 = ((((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19)) * ((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19))) + (((n17 + n18) * (n17 + n18)) + n17))) → ((((n16 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) → (((((n21 * n22) = 0) → ((((((((n17 * n2) + (n18 * n3)) + ((n0 * ((n19 * n4) + (n20 * n5))) + (n1 * ((n20 * n4) + (n19 * n5))))) + n22) = ((((n18 * n2) + (n17 * n3)) + ((n1 * ((n19 * n4) + (n20 * n5))) + (n0 * ((n20 * n4) + (n19 * n5))))) + n21)) → (((((n23 * n24) = 0) → ((((((n17 * n4) + (n18 * n5)) + ((n19 * n2) + (n20 * n3))) + n24) = ((((n18 * n4) + (n17 * n5)) + ((n20 * n2) + (n19 * n3))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2)) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = n4)) ∧ (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10)) → (∃ n14 : Nat, (((n2 + n3) + n14) = (n10 + n11))))))))))))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n6)) → ((∃ n10 : Nat, ((n9 + n10) = n8)) → (((n8 + n9) = 0) → (∃ n10 : Nat, ((∃ n11 : Nat, ((n10 + n11) = (n6 + n7))) ∧ (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6))) + n13) = (Nat.succ ((Nat.succ n10) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n10) * n12))) + ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n10)) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)))))))))))))))))))))))))))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n11 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n11) = n2)) ∧ ((∃ n11 : Nat, (((Nat.succ n5) + n11) = n4)) ∧ (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((n11 * n12) = 0) → (((n13 * n14) = 0) → ((((((n11 * n11) + (n12 * n12)) + ((n1 * ((n13 * n13) + (n14 * n14))) + (n0 * ((n14 * n13) + (n13 * n14))))) + 0) = ((((n12 * n11) + (n11 * n12)) + ((n0 * ((n13 * n13) + (n14 * n14))) + (n1 * ((n14 * n13) + (n13 * n14))))) + (Nat.succ 0))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ 0) + n12)) + n15) = n11)) → (∃ n15 : Nat, (((n2 + n3) + n15) = (n11 + n12))))))))))))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → ((∃ n11 : Nat, (((Nat.succ n7) + n11) = n6)) → ((∃ n11 : Nat, ((n9 + n11) = n8)) → (((n6 + n7) = n10) → ((((n8 + n9) = 0) → False) → ((∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n10)) → (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((n12 * n13) = 0) → (((n14 * n15) = 0) → ((((((n12 * n12) + (n13 * n13)) + ((n1 * ((n14 * n14) + (n15 * n15))) + (n0 * ((n15 * n14) + (n14 * n15))))) + 0) = ((((n13 * n12) + (n12 * n13)) + ((n0 * ((n14 * n14) + (n15 * n15))) + (n1 * ((n15 * n14) + (n14 * n15))))) + (Nat.succ 0))) → ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n12)) → ((∃ n16 : Nat, ((n15 + n16) = n14)) → (((n12 + n13) = n11) → (∃ n16 : Nat, ((∃ n17 : Nat, ((n16 + n17) = (n12 + n13))) ∧ (∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n19 : Nat, (((Nat.succ ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12))) + n19) = (Nat.succ ((Nat.succ n16) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n16) * n18))) + ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12)))))) ∧ (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n19) + n22) = n16)) → (((∃ n22 : Nat, (((Nat.succ n20) + n22) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n22 : Nat, (n17 = ((n22 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n22 : Nat, (n17 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + n21)))) → (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, ((n20 = ((((((n22 + n23) * (n22 + n23)) + n22) + (((n24 + n25) * (n24 + n25)) + n24)) * ((((n22 + n23) * (n22 + n23)) + n22) + (((n24 + n25) * (n24 + n25)) + n24))) + (((n22 + n23) * (n22 + n23)) + n22))) ∧ ((n21 = ((((((n26 + n27) * (n26 + n27)) + n26) + (((n28 + n29) * (n28 + n29)) + n28)) * ((((n26 + n27) * (n26 + n27)) + n26) + (((n28 + n29) * (n28 + n29)) + n28))) + (((n26 + n27) * (n26 + n27)) + n26))) ∧ (((n26 * n27) = 0) ∧ ((((((n22 * n2) + (n23 * n3)) + ((n0 * ((n24 * n4) + (n25 * n5))) + (n1 * ((n25 * n4) + (n24 * n5))))) + n27) = ((((n23 * n2) + (n22 * n3)) + ((n1 * ((n24 * n4) + (n25 * n5))) + (n0 * ((n25 * n4) + (n24 * n5))))) + n26)) ∧ (((n28 * n29) = 0) ∧ (((((n22 * n4) + (n23 * n5)) + ((n24 * n2) + (n25 * n3))) + n29) = ((((n23 * n4) + (n22 * n5)) + ((n25 * n2) + (n24 * n3))) + n28))))))))))))))))))))))))))))))))))))))) → (∃ n11 : Nat, ((∃ n12 : Nat, ((n11 + n12) = (n6 + n7))) ∧ (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n14 : Nat, (((Nat.succ ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6))) + n14) = (Nat.succ ((Nat.succ n11) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n11) * n13))) + ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6)))))) ∧ (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n14) + n17) = n11)) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + n16)))) → (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, ((n15 = ((((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19)) * ((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19))) + (((n17 + n18) * (n17 + n18)) + n17))) ∧ ((n16 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) ∧ (((n21 * n22) = 0) ∧ ((((((n17 * n2) + (n18 * n3)) + ((n0 * ((n19 * n4) + (n20 * n5))) + (n1 * ((n20 * n4) + (n19 * n5))))) + n22) = ((((n18 * n2) + (n17 * n3)) + ((n1 * ((n19 * n4) + (n20 * n5))) + (n0 * ((n20 * n4) + (n19 * n5))))) + n21)) ∧ (((n23 * n24) = 0) ∧ (((((n17 * n4) + (n18 * n5)) + ((n19 * n2) + (n20 * n3))) + n24) = ((((n18 * n4) + (n17 * n5)) + ((n20 * n2) + (n19 * n3))) + n23))))))))))))))))))))))))))))))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n7 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n7) = n2)) ∧ ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n4)) ∧ (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((n7 * n8) = 0) → (((n9 * n10) = 0) → ((((((n7 * n7) + (n8 * n8)) + ((n1 * ((n9 * n9) + (n10 * n10))) + (n0 * ((n10 * n9) + (n9 * n10))))) + 0) = ((((n8 * n7) + (n7 * n8)) + ((n0 * ((n9 * n9) + (n10 * n10))) + (n1 * ((n10 * n9) + (n9 * n10))))) + (Nat.succ 0))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ 0) + n8)) + n11) = n7)) → (∃ n11 : Nat, (((n2 + n3) + n11) = (n7 + n8))))))))))))) → ((∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n6)) → (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n8 * n9) = 0) → (((n10 * n11) = 0) → ((((((n8 * n8) + (n9 * n9)) + ((n1 * ((n10 * n10) + (n11 * n11))) + (n0 * ((n11 * n10) + (n10 * n11))))) + 0) = ((((n9 * n8) + (n8 * n9)) + ((n0 * ((n10 * n10) + (n11 * n11))) + (n1 * ((n11 * n10) + (n10 * n11))))) + (Nat.succ 0))) → ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n8)) → ((∃ n12 : Nat, ((n11 + n12) = n10)) → (((n8 + n9) = n7) → (∃ n12 : Nat, ((∃ n13 : Nat, ((n12 + n13) = (n8 + n9))) ∧ (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n15 : Nat, (((Nat.succ ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8))) + n15) = (Nat.succ ((Nat.succ n12) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n12) * n14))) + ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8)))))) ∧ (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n15) + n18) = n12)) → (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + n17)))) → (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, ((n16 = ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) ∧ ((n17 = ((((((n22 + n23) * (n22 + n23)) + n22) + (((n24 + n25) * (n24 + n25)) + n24)) * ((((n22 + n23) * (n22 + n23)) + n22) + (((n24 + n25) * (n24 + n25)) + n24))) + (((n22 + n23) * (n22 + n23)) + n22))) ∧ (((n22 * n23) = 0) ∧ ((((((n18 * n2) + (n19 * n3)) + ((n0 * ((n20 * n4) + (n21 * n5))) + (n1 * ((n21 * n4) + (n20 * n5))))) + n23) = ((((n19 * n2) + (n18 * n3)) + ((n1 * ((n20 * n4) + (n21 * n5))) + (n0 * ((n21 * n4) + (n20 * n5))))) + n22)) ∧ (((n24 * n25) = 0) ∧ (((((n18 * n4) + (n19 * n5)) + ((n20 * n2) + (n21 * n3))) + n25) = ((((n19 * n4) + (n18 * n5)) + ((n21 * n2) + (n20 * n3))) + n24))))))))))))))))))))))))))))))))))))))) → (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((n7 * n8) = 0) → (((n9 * n10) = 0) → ((((((n7 * n7) + (n8 * n8)) + ((n1 * ((n9 * n9) + (n10 * n10))) + (n0 * ((n10 * n9) + (n9 * n10))))) + 0) = ((((n8 * n7) + (n7 * n8)) + ((n0 * ((n9 * n9) + (n10 * n10))) + (n1 * ((n10 * n9) + (n9 * n10))))) + (Nat.succ 0))) → ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n7)) → ((∃ n11 : Nat, ((n10 + n11) = n9)) → (((n7 + n8) = n6) → (∃ n11 : Nat, ((∃ n12 : Nat, ((n11 + n12) = (n7 + n8))) ∧ (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n14 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n14) = (Nat.succ ((Nat.succ n11) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n11) * n13))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n14) + n17) = n11)) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + n16)))) → (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, ((n15 = ((((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19)) * ((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19))) + (((n17 + n18) * (n17 + n18)) + n17))) ∧ ((n16 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) ∧ (((n21 * n22) = 0) ∧ ((((((n17 * n2) + (n18 * n3)) + ((n0 * ((n19 * n4) + (n20 * n5))) + (n1 * ((n20 * n4) + (n19 * n5))))) + n22) = ((((n18 * n2) + (n17 * n3)) + ((n1 * ((n19 * n4) + (n20 * n5))) + (n0 * ((n20 * n4) + (n19 * n5))))) + n21)) ∧ (((n23 * n24) = 0) ∧ (((((n17 * n4) + (n18 * n5)) + ((n19 * n2) + (n20 * n3))) + n24) = ((((n18 * n4) + (n17 * n5)) + ((n20 * n2) + (n19 * n3))) + n23)))))))))))))))))))))))))))))))))))))))))))))))))))) :=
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
