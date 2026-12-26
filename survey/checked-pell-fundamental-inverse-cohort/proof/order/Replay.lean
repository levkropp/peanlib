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
imp 202 40"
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
= 8 0
imp 203 182
all 204
all 205
* 17 184
* 5 184
= 207 208
imp 209 37
imp 117 210
all 211
all 212
all 213
all 210
all 215
all 216
v n5
+ 218 17
+ 127 112
= 219 220
= 113 18
+ 218 1
+ 127 5
= 223 224
imp 222 225
imp 221 226
all 227
all 228
all 229
all 230
all 231
all 232
v n7
+ 234 127
v n6
+ 236 218
= 235 237
+ 234 112
+ 239 128
+ 236 17
+ 218 5
+ 241 242
= 240 243
imp 222 244
imp 238 245
all 246
all 247
all 248
all 249
all 250
all 251
all 252
all 253
+ 5 17
+ 1 112
= 255 256
imp 222 257
all 258
all 259
all 260
all 261
= 59 0
* 5 5
* 1 1
+ 264 265
+ 266 0
+ 64 59
* 8 8
+ 268 269
= 267 270
imp 263 271
all 272
all 273
= 18 113
imp 222 275
all 276
all 277
all 278
all 279
* 218 5
* 127 1
+ 281 282
* 112 1
+ 69 284
+ 283 285
* 127 5
* 218 1
+ 287 288
+ 148 70
+ 289 290
= 286 291
imp 221 292
all 293
all 294
all 295
all 296
all 297
all 298
* 234 112
* 236 17
+ 300 301
+ 302 289
* 236 112
* 234 17
+ 304 305
+ 306 283
= 303 307
imp 222 308
imp 238 309
all 310
all 311
all 312
all 313
all 314
all 315
all 316
all 317
* 112 17
= 319 0
* 112 112
* 17 17
+ 321 322
* 127 266
* 218 268
+ 324 325
+ 323 326
+ 327 0
* 17 112
+ 329 319
* 218 266
* 127 268
+ 331 332
+ 330 333
+ 334 51
= 328 335
+ 112 17
* 337 337
* 127 269
+ 338 339
* 218 269
+ 51 341
= 340 342
imp 336 343
imp 263 344
imp 320 345
all 346
all 347
all 348
all 349
all 350
all 351
+ 51 5
s 353
+ 354 1
= 355 17
imp 356 89
all 357
imp 358 89
= 7 17
imp 360 89
all 361
imp 362 89
imp 359 363
all 364
all 365
= 5 0
imp 183 367
imp 263 368
all 369
all 370
imp 363 182
imp 263 372
all 373
all 374
s 51
+ 376 1
= 377 18
imp 378 89
all 379
imp 380 89
imp 359 381
imp 263 382
all 383
all 384
s 127
+ 386 1
= 387 112
imp 388 89
all 389
imp 390 89
+ 51 1
= 392 17
imp 393 89
all 394
imp 395 89
s 146
+ 397 1
= 398 148
imp 399 89
all 400
imp 401 89
imp 108 402
imp 396 403
imp 391 404
all 405
all 406
all 407
all 408
= 392 6
imp 410 89
all 411
imp 412 89
all 413
= 377 5
imp 415 89
all 416
imp 417 89
= 377 264
imp 419 89
all 420
imp 421 89
imp 418 422
all 423
* 218 127
= 425 0
+ 51 112
s 427
+ 428 1
= 429 127
imp 430 89
all 431
imp 432 89
s 218
+ 434 1
= 435 236
imp 436 89
all 437
imp 438 89
imp 433 439
imp 343 440
imp 263 441
imp 320 442
imp 426 443
all 444
all 445
all 446
all 447
all 448
all 449
v n8
* 451 266
v n9
* 453 268
+ 452 454
+ 323 455
+ 456 0
* 453 266
* 451 268
+ 458 459
+ 330 460
+ 461 51
= 457 462
+ 451 234
+ 464 1
= 465 220
imp 466 89
all 467
imp 468 89
imp 433 469
imp 463 470
imp 263 471
imp 320 472
all 473
all 474
all 475
all 476
imp 477 89
imp 363 478
imp 479 89
imp 480 89
imp 433 481
imp 482 89
imp 483 439
imp 336 484
imp 263 485
imp 320 486
imp 426 487
all 488
all 489
all 490
all 491
all 492
all 493
s 112
+ 495 1
= 496 127
imp 497 89
all 498
imp 499 89
imp 483 500
imp 336 501
imp 263 502
imp 320 503
imp 426 504
all 505
all 506
all 507
all 508
all 509
all 510
imp 177 367
imp 263 512
all 513
all 514
= 392 5
imp 516 89
all 517
imp 518 89
= 392 69
imp 520 89
all 521
imp 522 89
imp 519 523
imp 396 524
all 525
all 526
= 392 264
imp 528 89
all 529
imp 530 89
imp 183 531
all 532
s 236
+ 534 1
= 535 218
imp 536 89
all 537
imp 538 89
= 337 0
imp 540 89
imp 541 203
imp 539 542
imp 343 543
imp 263 544
imp 320 545
imp 426 546
all 547
all 548
all 549
all 550
all 551
all 552
= 392 18
imp 554 89
all 555
imp 556 89
imp 363 557
all 558
all 559
imp 191 363
all 561
all 562
s 322
+ 564 1
= 565 264
imp 566 89
all 567
imp 568 89
imp 569 177
all 570
all 571
* 453 451
= 573 0
* 234 236
= 575 0
+ 234 236
* 577 577
+ 218 127
* 579 579
* 451 580
+ 578 581
* 453 580
+ 51 583
= 582 584
* 451 269
+ 338 586
* 453 269
+ 51 588
= 587 589
s 234
+ 591 1
= 592 451
imp 593 89
all 594
imp 595 89
v n10
+ 597 453
* 237 18
* 598 599
s 600
+ 601 1
* 464 220
= 602 603
imp 604 89
all 605
imp 606 89
imp 500 607
imp 596 608
imp 590 609
imp 585 610
imp 263 611
imp 320 612
imp 426 613
imp 576 614
imp 574 615
all 616
all 617
all 618
all 619
all 620
all 621
all 622
all 623
all 624
all 625
* 234 234
* 236 236
+ 627 628
* 218 218
* 127 127
+ 630 631
* 451 632
* 127 218
+ 634 425
* 453 635
+ 633 636
+ 629 637
+ 638 0
* 236 234
+ 640 575
* 453 632
* 451 635
+ 642 643
+ 641 644
+ 645 51
= 639 646
+ 51 234
s 648
+ 649 1
= 650 451
imp 651 89
all 652
imp 653 89
v n12
* 655 266
v n13
* 657 268
+ 656 658
+ 323 659
+ 660 0
* 657 266
* 655 268
+ 662 663
+ 330 664
+ 665 51
= 661 666
v n11
+ 655 668
+ 669 1
= 670 220
imp 671 89
all 672
imp 673 89
imp 433 674
imp 667 675
imp 263 676
imp 320 677
all 678
all 679
all 680
all 681
imp 682 89
imp 439 683
imp 684 89
imp 685 89
imp 654 686
imp 687 89
* 112 451
* 127 234
+ 689 690
* 17 218
* 5 236
+ 692 693
* 453 694
* 5 218
* 17 236
+ 696 697
* 597 698
+ 695 699
+ 691 700
s 701
+ 702 1
* 127 451
* 112 234
+ 704 705
* 597 694
* 453 698
+ 707 708
+ 706 709
= 703 710
imp 711 89
all 712
imp 713 89
imp 363 714
imp 433 715
imp 463 716
imp 263 717
imp 320 718
imp 688 719
imp 647 720
imp 426 721
imp 576 722
imp 574 723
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
s 148
+ 735 1
= 736 69
imp 737 89
all 738
imp 739 89
= 496 17
imp 741 89
all 742
imp 743 89
imp 740 744
all 745
all 746
all 747
s 133
+ 749 1
= 750 135
imp 751 89
all 752
imp 753 89
imp 108 754
imp 391 755
all 756
all 757
all 758
all 759
= 392 218
imp 761 89
all 762
imp 763 89
= 392 112
imp 765 89
all 766
imp 767 89
* 127 322
+ 51 769
= 321 770
* 127 265
+ 51 772
= 264 773
+ 329 1
* 5 127
= 775 776
imp 777 89
all 778
imp 779 89
* 17 127
s 781
+ 782 1
* 5 112
* 218 784
+ 785 17
= 783 786
imp 787 89
all 788
imp 789 89
imp 780 790
imp 774 791
imp 771 792
imp 768 793
imp 764 794
all 795
all 796
all 797
all 798
all 799
imp 177 89
imp 801 195
all 802
all 803
s 264
+ 805 1
* 6 6
= 806 807
imp 808 89
all 809
imp 810 89
all 811
imp 121 780
imp 774 813
imp 771 814
all 815
all 816
all 817
all 818
all 819
= 128 17
imp 821 89
all 822
imp 823 89
imp 824 121
imp 774 825
imp 771 826
imp 764 827
all 828
all 829
all 830
all 831
all 832
imp 688 473
imp 647 834
imp 426 835
imp 576 836
imp 574 837
all 838
all 839
all 840
all 841
all 842
all 843
all 844
all 845
all 846
all 847
+ 237 1
= 849 18
imp 850 89
all 851
imp 852 89
imp 363 853
imp 433 854
imp 463 855
imp 263 856
imp 320 857
imp 688 858
imp 647 859
imp 426 860
imp 576 861
imp 574 862
all 863
all 864
all 865
all 866
all 867
all 868
all 869
all 870
all 871
all 872
* 220 237
+ 874 1
* 18 464
= 875 876
imp 877 89
all 878
imp 879 89
imp 363 880
imp 433 881
imp 463 882
imp 263 883
imp 320 884
imp 688 885
imp 647 886
imp 426 887
imp 576 888
imp 574 889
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
+ 710 112
s 901
+ 902 1
+ 701 127
= 903 904
imp 905 89
all 906
imp 907 89
imp 363 908
imp 433 909
imp 463 910
imp 263 911
imp 320 912
imp 688 913
imp 647 914
imp 426 915
imp 576 916
imp 574 917
all 918
all 919
all 920
all 921
all 922
all 923
all 924
all 925
all 926
all 927
hyp
mp 734 929 929
mp 928 930 929
intro 931
intro 932
s 453
+ 934 1
= 935 597
imp 936 89
all 937
imp 938 89
= 451 0
= 578 584
= 338 589
= 236 0
= 127 0
= 17 0
* 220 464
s 946
+ 947 1
= 948 904
imp 949 89
all 950
imp 951 89
= 903 947
imp 953 89
all 954
imp 955 89
* 218 453
+ 957 704
* 112 236
* 17 234
+ 959 960
* 668 961
+ 697 705
* 597 963
+ 962 964
+ 958 965
+ 966 127
s 967
+ 968 1
+ 453 451
* 579 970
s 971
= 969 972
imp 973 89
all 974
imp 975 89
+ 972 1
= 977 5
imp 978 89
all 979
imp 980 89
= 969 5
imp 982 89
all 983
imp 984 89
imp 981 985
imp 976 986
+ 960 959
* 1 218
+ 776 989
* 451 990
* 1 127
+ 992 696
* 453 993
+ 991 994
+ 988 995
+ 996 112
* 236 597
+ 998 957
+ 690 689
* 655 1000
+ 705 704
* 668 1002
+ 1001 1003
+ 999 1004
+ 1005 218
s 1006
+ 1007 1
= 1008 17
imp 1009 89
all 1010
imp 1011 89
= 1008 5
imp 1013 89
all 1014
imp 1015 89
imp 108 1016
imp 1012 1017
all 1018
* 337 577
s 1020
+ 705 697
* 453 990
* 451 993
+ 1023 1024
+ 1022 1025
+ 1026 17
s 1027
spec 125 1028 929
spec 1019 1021 1029
spec 987 997 1030
= 1028 1021
= 902 1
imp 1033 985
spec 110 1028 929
spec 1034 1021 1035
* 1 698
+ 707 1037
+ 706 1038
+ 1039 112
s 1040
= 1041 947
= 1 453
refl 451
law 1044
subst 1043 451 0 929 1045
+ 704 284
* 0 698
+ 707 1048
+ 1047 1049
+ 1050 112
s 1051
+ 451 1
* 220 1053
s 1054
= 1052 1055
= 1 234
refl 236
law 1058
subst 1057 236 0 929 1059
* 112 0
+ 704 1061
+ 70 693
* 597 1063
+ 59 697
* 0 1065
+ 1064 1066
+ 1062 1067
+ 1068 112
s 1069
+ 451 0
* 220 1071
s 1072
= 1070 1073
= 1 218
refl 127
law 1076
subst 1075 127 0 929 1077
* 1 0
+ 704 1079
* 17 0
+ 1081 693
* 597 1082
* 5 0
+ 1084 697
* 0 1085
+ 1083 1086
+ 1080 1087
+ 1088 1
s 1089
* 128 1071
s 1091
= 1090 1092
= 1 112
refl 17
law 1095
subst 1094 17 0 929 1096
* 0 0
+ 704 1098
* 1 236
+ 1081 1100
* 597 1101
+ 1079 697
* 0 1103
+ 1102 1104
+ 1099 1105
+ 1106 0
s 1107
+ 127 0
* 1109 1071
s 1110
= 1108 1111
= 1 5
refl 1
law 1114
subst 1113 1 0 929 1115
* 0 236
+ 1081 1117
* 597 1118
+ 1098 697
* 0 1120
+ 1119 1121
+ 1099 1122
+ 1123 0
s 1124
= 1125 1
+ 51 705
+ 112 0
+ 234 0
* 1128 1129
s 1130
= 1 1111
= 1111 1
+ 705 51
+ 704 1
+ 1 704
= 1135 1136
spec 15 705 929
spec 1137 51 1138
s 705
+ 704 51
= 1 1141
= 1141 1
+ 705 0
s 1144
+ 704 0
s 1146
= 1147 184
add0 705
law 1149
refl 1145
law 1151
subst 1148 1144 705 1150 1152
addS 705 0
law 1154
subst 1143 1145 1140 1153 1155
refl 1134
law 1157
subst 1142 1134 1140 1156 1158
= 1111 184
= 1110 1
* 112 1129
* 127 1071
= 1163 282
add0 234
law 1165
refl 1162
law 1167
subst 1164 1129 234 1166 1168
* 1 1071
= 1110 1170
add0 112
law 1172
refl 1130
law 1174
subst 1171 1128 112 1173 1175
subst 1161 1162 705 1169 1176
refl 1131
law 1178
subst 1160 1130 705 1177 1179
subst 1133 1140 1134 1159 1180
subst 1133 1134 1127 1139 1181
subst 1132 1131 1127 1182 1179
= 1125 184
+ 705 1098
* 0 218
+ 1084 1186
* 453 1187
+ 1098 696
* 0 1189
+ 1188 1190
+ 1185 1191
+ 1192 0
= 1124 1
+ 1 0
= 1124 1195
= 1123 1
+ 705 1191
+ 704 1122
= 1199 1135
= 1122 1
+ 0 0
add0 0
law 1203
+ 0 1190
+ 0 1121
= 1206 2
= 1121 1
* 0 696
spec 49 696 929
= 1121 48
= 1120 1
+ 0 696
spec 3 696 929
+ 1 697
= 1120 1215
mul0 0
law 1217
refl 1189
law 1219
subst 1216 1098 0 1218 1220
subst 1212 1213 696 1214 1221
refl 1190
law 1223
subst 1211 1189 696 1222 1224
subst 1208 1209 0 1210 1225
refl 1205
law 1227
subst 1207 1190 0 1226 1228
+ 1 1121
= 1122 1230
= 1119 1
* 453 0
mul0 453
law 1234
* 597 1
= 1119 1236
= 1118 1
+ 0 1186
+ 0 1117
= 1240 2
spec 49 218 929
refl 1239
law 1243
subst 1241 1186 0 1242 1244
+ 1 1117
= 1118 1246
mul0 5
law 1248
refl 1187
law 1250
subst 1247 1084 0 1249 1251
subst 1238 1239 1202 1245 1252
subst 1238 1202 0 1204 1253
refl 1188
law 1255
subst 1237 1187 0 1254 1256
subst 1232 1233 0 1235 1257
refl 1191
law 1259
subst 1231 1188 0 1258 1260
subst 1201 1205 1202 1229 1261
subst 1201 1202 0 1204 1262
refl 1198
law 1264
subst 1200 1191 0 1263 1265
+ 1 1122
= 1123 1267
= 1099 1
= 1099 1135
refl 1185
law 1271
subst 1270 1098 0 1218 1272
subst 1269 1144 705 1150 1273
refl 1192
law 1275
subst 1268 1185 705 1274 1276
subst 1197 1198 1144 1266 1277
subst 1197 1144 705 1150 1278
refl 1193
law 1280
subst 1196 1192 705 1279 1281
subst 1194 1144 705 1150 1282
s 1193
refl 1284
law 1285
subst 1184 1193 705 1283 1286
subst 1126 1140 1134 1159 1287
subst 1126 1134 1127 1139 1288
subst 1126 1127 1131 1183 1289
subst 1112 0 1 1116 1290
subst 1093 0 17 1097 1291
subst 1074 0 127 1078 1292
subst 1056 0 236 1060 1293
subst 1042 0 451 1046 1294
mp 1032 1036 1295
mp 956 1031 1296
* 18 237
* 597 1298
+ 1299 220
+ 1300 1
= 1301 904
imp 1302 89
all 1303
imp 1304 89
= 948 1300
imp 1306 89
all 1307
imp 1308 89
* 668 1020
+ 1310 579
= 977 1311
imp 1312 89
all 1313
imp 1314 89
+ 1311 1
= 1316 5
imp 1317 89
all 1318
imp 1319 89
imp 1320 981
imp 1315 1321
* 237 598
s 1323
+ 1324 1
= 1325 17
imp 1326 89
all 1327
imp 1328 89
= 1325 5
imp 1330 89
all 1331
imp 1332 89
imp 108 1333
imp 1329 1334
all 1335
* 8 579
* 453 1337
+ 1338 337
spec 125 1021 929
spec 1336 1339 1340
spec 1322 997 1341
= 392 237
imp 1343 89
all 1344
imp 1345 89
= 392 597
imp 1347 89
all 1348
imp 1349 89
= 392 668
imp 1351 89
all 1352
imp 1353 89
= 392 577
imp 1355 89
all 1356
imp 1357 89
* 464 464
* 237 237
* 597 1360
+ 51 1361
= 1359 1362
* 220 220
* 597 265
+ 51 1365
= 1364 1366
* 579 577
+ 1368 1
* 5 970
= 1369 1370
imp 1371 89
all 1372
imp 1373 89
* 5 577
* 668 1375
+ 1376 579
= 977 1377
imp 1378 89
all 1379
imp 1380 89
imp 1374 1381
imp 1367 1382
imp 1363 1383
imp 1358 1384
imp 1354 1385
= 392 655
imp 1387 89
all 1388
imp 1389 89
= 392 464
imp 1391 89
all 1392
imp 1393 89
* 970 970
* 668 578
+ 51 1396
= 1395 1397
* 668 265
+ 51 1399
= 264 1400
* 17 464
+ 1402 1
* 5 598
= 1403 1404
imp 1405 89
all 1406
imp 1407 89
* 17 598
s 1409
+ 1410 1
* 5 464
* 655 1412
+ 1413 17
= 1411 1414
imp 1415 89
all 1416
imp 1417 89
imp 1408 1418
imp 1401 1419
imp 1398 1420
imp 1394 1421
imp 1390 1422
all 1423
= 392 657
imp 1425 89
all 1426
imp 1427 89
* 598 598
* 655 322
+ 51 1430
= 1429 1431
* 655 265
+ 51 1433
= 264 1434
+ 668 597
* 5 1436
= 775 1437
imp 1438 89
all 1439
imp 1440 89
* 17 1436
s 1442
+ 1443 1
* 657 784
+ 1445 17
= 1444 1446
imp 1447 89
all 1448
imp 1449 89
imp 1441 1450
imp 1435 1451
imp 1432 1452
imp 768 1453
imp 1428 1454
all 1455
all 1456
v n14
= 392 1458
imp 1459 89
all 1460
imp 1461 89
* 657 322
+ 51 1463
= 321 1464
* 657 265
+ 51 1466
= 264 1467
* 1458 784
+ 1469 17
= 783 1470
imp 1471 89
all 1472
imp 1473 89
imp 780 1474
imp 1468 1475
imp 1465 1476
imp 768 1477
imp 1462 1478
all 1479
all 1480
all 1481
spec 799 453 929
spec 1482 577 1483
spec 1457 579 1484
spec 1424 337 1485
spec 1386 8 1486
= 392 934
imp 1488 89
all 1489
imp 1490 89
s 597
= 392 1492
imp 1493 89
all 1494
imp 1495 89
+ 1492 1
= 1497 5
imp 1498 89
all 1499
imp 1500 89
imp 1501 519
imp 1496 1502
imp 108 519
imp 396 1504
all 1505
s 451
spec 125 51 929
spec 1506 1507 1508
spec 1503 453 1509
= 2 453
imp 1511 89
all 1512
imp 1513 89
imp 97 413
spec 166 0 929
spec 1515 451 1516
spec 97 451 929
mp 1514 1517 1518
mp 1491 1510 1519
mp 939 1520 929
mp 1350 1487 1521
+ 236 1
= 1523 237
imp 1524 89
all 1525
imp 1526 89
= 392 236
imp 1528 89
all 1529
imp 1530 89
= 392 234
imp 1532 89
all 1533
imp 1534 89
+ 234 1
= 1536 5
imp 1537 89
all 1538
imp 1539 89
imp 1540 519
imp 1535 1541
spec 1506 218 1508
spec 1542 579 1543
= 392 434
imp 1545 89
all 1546
imp 1547 89
= 392 534
imp 1549 89
all 1550
imp 1551 89
= 535 5
imp 1553 89
all 1554
imp 1555 89
imp 1556 519
imp 1552 1557
spec 1506 386 1508
spec 1558 218 1559
= 2 218
imp 1561 89
all 1562
imp 1563 89
spec 1515 127 1516
spec 97 127 929
mp 1564 1565 1566
mp 1548 1560 1567
mp 439 1568 929
mp 1531 1544 1569
= 579 579
spec 1525 127 929
refl 579
law 1573
mp 1571 1572 1574
intro 1575
mp 1527 1570 1576
mp 1346 1522 1577
mp 941 1578 929
mp 942 1579 929
* 597 453
= 1581 0
* 451 234
= 1583 0
* 236 218
= 1585 0
* 451 451
+ 1587 627
+ 628 630
* 453 1589
* 218 236
+ 1591 1585
* 597 1592
+ 1590 1593
+ 1588 1594
+ 1595 0
* 234 451
+ 1597 1583
* 597 1589
* 453 1592
+ 1599 1600
+ 1598 1601
+ 1602 51
= 1596 1603
+ 51 451
s 1605
+ 1606 1
= 1607 453
imp 1608 89
all 1609
imp 1610 89
= 535 234
imp 1612 89
all 1613
imp 1614 89
* 1458 268
+ 662 1616
+ 323 1617
+ 1618 0
* 1458 266
+ 1620 658
+ 330 1621
+ 1622 51
= 1619 1623
+ 657 655
+ 1625 1
= 1626 220
imp 1627 89
all 1628
imp 1629 89
imp 433 1630
imp 1624 1631
imp 263 1632
imp 320 1633
all 1634
all 1635
all 1636
all 1637
imp 1638 89
imp 1615 1639
imp 1640 89
imp 1641 89
imp 1611 1642
imp 1643 89
* 127 112
= 1645 0
= 70 0
+ 631 321
+ 322 265
* 453 1649
* 1 17
+ 1651 70
* 597 1652
+ 1650 1653
+ 1648 1654
+ 1655 0
* 112 127
+ 1657 1645
* 597 1649
* 453 1652
+ 1659 1660
+ 1658 1661
+ 1662 51
= 1656 1663
+ 51 127
s 1665
+ 1666 1
= 1667 218
imp 1668 89
all 1669
imp 1670 89
= 7 112
imp 1672 89
all 1673
imp 1674 89
* 135 970
= 1369 1676
imp 1677 89
all 1678
imp 1679 89
imp 1675 1680
imp 1671 1681
imp 1664 1682
imp 1647 1683
imp 1646 1684
imp 1644 1685
imp 1604 1686
imp 1586 1687
imp 1584 1688
imp 1582 1689
* 668 597
= 1691 0
* 453 453
+ 1693 1587
* 597 629
* 668 641
+ 1695 1696
+ 1694 1697
+ 1698 0
* 451 453
+ 1700 573
* 668 629
* 597 641
+ 1702 1703
+ 1701 1704
+ 1705 51
= 1699 1706
+ 51 453
s 1708
+ 1709 1
= 1710 597
imp 1711 89
all 1712
imp 1713 89
v n15
* 1715 268
+ 1620 1716
+ 323 1717
+ 1718 0
* 1715 266
+ 1720 1616
+ 330 1721
+ 1722 51
= 1719 1723
+ 1458 657
+ 1725 1
= 1726 220
imp 1727 89
all 1728
imp 1729 89
imp 433 1730
imp 1724 1731
imp 263 1732
imp 320 1733
all 1734
all 1735
all 1736
all 1737
imp 1738 89
imp 596 1739
imp 1740 89
imp 1741 89
imp 1714 1742
imp 1743 89
* 597 266
* 668 268
+ 1745 1746
+ 632 1747
+ 1748 0
* 668 266
* 597 268
+ 1750 1751
+ 635 1752
+ 1753 51
= 1749 1754
+ 51 218
s 1756
+ 1757 1
= 1758 236
imp 1759 89
all 1760
imp 1761 89
* 237 464
+ 1763 1
* 18 598
= 1764 1765
imp 1766 89
all 1767
imp 1768 89
imp 363 1769
imp 1762 1770
imp 1755 1771
imp 263 1772
imp 426 1773
imp 1744 1774
imp 1707 1775
imp 576 1776
imp 574 1777
imp 1692 1778
all 1779
* 655 668
= 1781 0
* 597 597
+ 1783 1693
* 668 1588
* 655 1598
+ 1785 1786
+ 1784 1787
+ 1788 0
* 453 597
+ 1790 1581
* 655 1588
* 668 1598
+ 1792 1793
+ 1791 1794
+ 1795 51
= 1789 1796
+ 51 597
s 1798
+ 1799 1
= 1800 668
imp 1801 89
all 1802
imp 1803 89
+ 1507 1
= 1805 453
imp 1806 89
all 1807
imp 1808 89
v n16
* 1810 268
+ 1720 1811
+ 323 1812
+ 1813 0
* 1810 266
+ 1815 1716
+ 330 1816
+ 1817 51
= 1814 1818
+ 1715 1458
+ 1820 1
= 1821 220
imp 1822 89
all 1823
imp 1824 89
imp 433 1825
imp 1819 1826
imp 263 1827
imp 320 1828
all 1829
all 1830
all 1831
all 1832
imp 1833 89
imp 1809 1834
imp 1835 89
imp 1836 89
imp 1804 1837
imp 1838 89
= 301 0
+ 628 322
+ 1750 663
+ 1841 1842
+ 1843 0
+ 697 301
+ 656 1746
+ 1845 1846
+ 1847 51
= 1844 1848
= 429 234
imp 1850 89
all 1851
imp 1852 89
* 239 970
+ 1854 1
* 18 1436
= 1855 1856
imp 1857 89
all 1858
imp 1859 89
imp 363 1860
imp 1853 1861
imp 1849 1862
imp 263 1863
imp 1840 1864
imp 1839 1865
imp 1797 1866
imp 1584 1867
imp 1582 1868
imp 1782 1869
all 1870
all 1871
* 657 655
= 1873 0
* 668 668
+ 1875 1783
* 655 1694
* 657 1701
+ 1877 1878
+ 1876 1879
+ 1880 0
* 597 668
+ 1882 1691
* 657 1694
* 655 1701
+ 1884 1885
+ 1883 1886
+ 1887 51
= 1881 1888
+ 51 668
s 1890
+ 1891 1
= 1892 655
imp 1893 89
all 1894
imp 1895 89
v n17
* 1897 268
+ 1815 1898
+ 323 1899
+ 1900 0
* 1897 266
+ 1902 1811
+ 330 1903
+ 1904 51
= 1901 1905
+ 1810 1715
+ 1907 1
= 1908 220
imp 1909 89
all 1910
imp 1911 89
imp 433 1912
imp 1906 1913
imp 263 1914
imp 320 1915
all 1916
all 1917
all 1918
all 1919
imp 1920 89
imp 939 1921
imp 1922 89
imp 1923 89
imp 1896 1924
imp 1925 89
* 220 598
+ 1927 1
* 18 669
= 1928 1929
imp 1930 89
all 1931
imp 1932 89
imp 363 1933
imp 433 1934
imp 667 1935
imp 263 1936
imp 320 1937
imp 1926 1938
imp 1889 1939
imp 574 1940
imp 1692 1941
imp 1874 1942
all 1943
all 1944
all 1945
* 1458 657
= 1947 0
* 597 127
= 1949 0
* 655 655
+ 1951 1875
+ 1783 631
* 657 1953
* 127 597
+ 1955 1949
* 1458 1956
+ 1954 1957
+ 1952 1958
+ 1959 0
* 668 655
+ 1961 1781
* 1458 1953
* 657 1956
+ 1963 1964
+ 1962 1965
+ 1966 51
= 1960 1967
+ 51 655
s 1969
+ 1970 1
= 1971 657
imp 1972 89
all 1973
imp 1974 89
= 435 668
imp 1976 89
all 1977
imp 1978 89
v n18
* 1980 268
+ 1902 1981
+ 323 1982
+ 1983 0
* 1980 266
+ 1985 1898
+ 330 1986
+ 1987 51
= 1984 1988
+ 1897 1810
+ 1990 1
= 1991 220
imp 1992 89
all 1993
imp 1994 89
imp 433 1995
imp 1989 1996
imp 263 1997
imp 320 1998
all 1999
all 2000
all 2001
all 2002
imp 2003 89
imp 1979 2004
imp 2005 89
imp 2006 89
imp 1975 2007
imp 2008 89
+ 668 218
* 220 2010
+ 2011 1
* 18 1625
= 2012 2013
imp 2014 89
all 2015
imp 2016 89
imp 363 2017
imp 433 2018
imp 1624 2019
imp 263 2020
imp 320 2021
imp 2009 2022
imp 1968 2023
imp 1950 2024
imp 1782 2025
imp 1948 2026
all 2027
all 2028
all 2029
all 2030
* 1715 1458
= 2032 0
* 657 657
+ 2034 1951
* 1458 632
* 1715 635
+ 2036 2037
+ 2035 2038
+ 2039 0
* 655 657
+ 2041 1873
* 1715 632
* 1458 635
+ 2043 2044
+ 2042 2045
+ 2046 51
= 2040 2047
+ 51 657
s 2049
+ 2050 1
= 2051 1458
imp 2052 89
all 2053
imp 2054 89
v n19
* 2056 268
+ 1985 2057
+ 323 2058
+ 2059 0
* 2056 266
+ 2061 1981
+ 330 2062
+ 2063 51
= 2060 2064
+ 1980 1897
+ 2066 1
= 2067 220
imp 2068 89
all 2069
imp 2070 89
imp 433 2071
imp 2065 2072
imp 263 2073
imp 320 2074
all 2075
all 2076
all 2077
all 2078
imp 2079 89
imp 439 2080
imp 2081 89
imp 2082 89
imp 2055 2083
imp 2084 89
* 18 1725
= 875 2086
imp 2087 89
all 2088
imp 2089 89
imp 363 2090
imp 433 2091
imp 1724 2092
imp 263 2093
imp 320 2094
imp 2085 2095
imp 2048 2096
imp 426 2097
imp 1874 2098
imp 2033 2099
all 2100
all 2101
all 2102
all 2103
all 2104
* 1810 1715
= 2106 0
* 1458 236
= 2108 0
* 1458 1458
+ 2110 628
* 1810 635
+ 2043 2112
+ 2111 2113
+ 2114 0
* 236 1458
+ 2116 2108
* 1810 632
+ 2118 2037
+ 2117 2119
+ 2120 51
= 2115 2121
= 650 1715
imp 2123 89
all 2124
imp 2125 89
v n20
* 2127 268
+ 2061 2128
+ 323 2129
+ 2130 0
* 2127 266
+ 2132 2057
+ 330 2133
+ 2134 51
= 2131 2135
+ 2056 668
+ 2137 1
= 2138 220
imp 2139 89
all 2140
imp 2141 89
imp 433 2142
imp 2136 2143
imp 263 2144
imp 320 2145
all 2146
all 2147
all 2148
all 2149
imp 2150 89
imp 439 2151
imp 2152 89
imp 2153 89
imp 2126 2154
imp 2155 89
+ 1715 234
* 18 2157
= 875 2158
imp 2159 89
all 2160
imp 2161 89
imp 363 2162
imp 433 2163
imp 1819 2164
imp 263 2165
imp 320 2166
imp 2156 2167
imp 2122 2168
imp 426 2169
imp 2109 2170
imp 2107 2171
all 2172
all 2173
all 2174
all 2175
all 2176
all 2177
* 1897 1810
= 2179 0
* 1897 635
+ 2118 2181
+ 629 2182
+ 2183 0
* 1897 632
+ 2185 2112
+ 641 2186
+ 2187 51
= 2184 2188
v n21
* 2190 268
+ 2132 2191
+ 323 2192
+ 2193 0
* 2190 266
+ 2195 2128
+ 330 2196
+ 2197 51
= 2194 2198
imp 2199 675
imp 263 2200
imp 320 2201
all 2202
all 2203
all 2204
all 2205
imp 2206 89
imp 439 2207
imp 2208 89
imp 2209 89
imp 654 2210
imp 2211 89
imp 1906 882
imp 263 2213
imp 320 2214
imp 2212 2215
imp 2189 2216
imp 426 2217
imp 576 2218
imp 2180 2219
all 2220
all 2221
all 2222
all 2223
all 2224
all 2225
all 2226
* 1980 451
= 2228 0
* 1980 635
+ 633 2230
+ 629 2231
+ 2232 0
* 1980 632
+ 2234 643
+ 641 2235
+ 2236 51
= 2233 2237
v n22
* 2239 268
+ 656 2240
+ 323 2241
+ 2242 0
* 2239 266
+ 2244 663
+ 330 2245
+ 2246 51
= 2243 2247
imp 2248 675
imp 263 2249
imp 320 2250
all 2251
all 2252
all 2253
all 2254
imp 2255 89
imp 439 2256
imp 2257 89
imp 2258 89
imp 654 2259
imp 2260 89
+ 452 1981
+ 323 2262
+ 2263 0
+ 1985 459
+ 330 2265
+ 2266 51
= 2264 2267
imp 2268 882
imp 263 2269
imp 320 2270
imp 2261 2271
imp 2238 2272
imp 426 2273
imp 576 2274
imp 2229 2275
all 2276
all 2277
all 2278
all 2279
all 2280
all 2281
all 2282
all 2283
spec 899 453 929
spec 2284 451 2285
spec 2227 234 2286
spec 2178 236 2287
spec 2105 218 2288
spec 2031 127 2289
spec 1946 112 2290
spec 1872 17 2291
spec 1780 5 2292
spec 1690 1 2293
mp 574 2294 929
mp 576 2295 929
mp 426 2296 929
mp 647 2297 929
mp 688 2298 929
mp 320 2299 929
mp 263 2300 929
mp 463 2301 929
mp 433 2302 929
mp 363 2303 929
mp 880 1580 2304
mp 1309 1342 2305
= 1339 997
= 1300 1
imp 2308 1320
spec 110 1339 929
spec 2309 997 2310
* 1 694
+ 2312 699
+ 691 2313
+ 2314 127
= 1300 2315
+ 689 282
* 0 694
+ 2318 699
+ 2317 2319
+ 2320 127
= 1300 2321
* 18 1523
* 597 2323
+ 2324 220
* 127 0
+ 689 2326
* 0 1063
* 597 1065
+ 2328 2329
+ 2327 2330
+ 2331 127
= 2325 2332
+ 236 0
* 18 2334
* 597 2335
+ 2336 128
* 1 451
+ 2338 2326
* 0 1082
* 597 1085
+ 2340 2341
+ 2339 2342
+ 2343 127
= 2337 2344
* 25 2334
* 597 2346
+ 2347 1109
* 0 451
+ 2349 2326
* 0 1101
* 597 1103
+ 2351 2352
+ 2350 2353
+ 2354 127
= 2348 2355
+ 17 0
* 2357 2334
* 597 2358
+ 2359 1109
= 2360 1
* 5 957
+ 2362 112
* 0 234
+ 2364 1061
* 0 1187
* 453 1189
+ 2366 2367
+ 2365 2368
+ 2369 112
* 0 1118
* 597 1120
+ 2371 2372
+ 2350 2373
+ 2374 127
= 1 2375
+ 1 127
= 2375 2377
= 2374 1
+ 0 2362
spec 3 2362 929
+ 0 2368
+ 0 2373
= 2383 2
= 2373 1
+ 0 2367
+ 0 2372
= 2387 2
= 2372 1
* 453 696
* 597 697
= 2391 1
* 453 218
* 5 2393
* 597 236
* 17 2395
= 2396 70
* 1 597
= 1236 2398
spec 66 453 929
spec 2399 218 2400
refl 2394
law 2402
subst 2397 2393 957 2401 2403
* 5 453
* 2405 218
* 17 597
* 2407 1
* 17 1236
= 2408 2409
* 148 1
* 112 59
= 2411 2412
all 2413
spec 86 5 929
spec 2414 453 2415
spec 2410 218 2416
* 453 5
* 2418 218
* 597 17
* 2420 236
= 2421 1100
spec 2399 5 2400
refl 2419
law 2424
subst 2422 2418 2405 2423 2425
= 1 2421
* 2420 1
* 597 70
= 2428 2429
* 668 5
* 2431 1
* 668 59
= 2432 2433
all 2434
spec 86 453 929
spec 2435 5 2436
spec 2430 218 2437
subst 2427 2419 2390 2438 2425
subst 2392 2419 2406 2426 2439
subst 2392 2406 2394 2417 2440
subst 2392 2394 2362 2404 2441
= 2372 1236
refl 2367
law 2444
subst 2443 1189 696 1222 2445
subst 2389 2390 2362 2442 2446
refl 2386
law 2448
subst 2388 2367 2362 2447 2449
+ 1 2372
= 2373 2451
= 2371 1
= 2371 48
refl 2366
law 2455
subst 2454 1187 0 1254 2456
subst 2453 1098 0 1218 2457
refl 2368
law 2459
subst 2452 2366 0 2458 2460
subst 2385 2386 2380 2450 2461
subst 2385 2380 2362 2381 2462
refl 2382
law 2464
subst 2384 2368 2362 2463 2465
+ 1 2373
= 2374 2467
= 2350 1
+ 0 1061
+ 0 2326
= 2471 2
mul0 112
law 2473
refl 2470
law 2475
subst 2472 1061 0 2474 2476
+ 1 2326
= 2350 2478
spec 49 234 929
refl 2365
law 2481
subst 2479 2364 0 2480 2482
subst 2469 2470 1202 2477 2483
subst 2469 1202 0 1204 2484
refl 2369
law 2486
subst 2468 2365 0 2485 2487
subst 2379 2382 2380 2466 2488
subst 2379 2380 2362 2381 2489
refl 2370
law 2491
subst 2378 2369 2362 2490 2492
subst 2376 2370 2363 2493 2492
+ 2362 1128
* 17 998
+ 2496 1109
+ 2496 1
= 2497 2498
refl 2495
law 2500
subst 2499 1128 112 1173 2501
+ 1 1109
= 2360 2503
+ 5 0
+ 218 0
* 2505 2506
* 453 2507
= 2359 1
= 2359 1236
= 2358 1
* 5 2506
* 17 2334
= 2513 70
add0 218
law 2515
refl 2512
law 2517
subst 2514 2506 218 2516 2518
* 1 2334
= 2358 2520
add0 5
law 2522
refl 2507
law 2524
subst 2521 2505 5 2523 2525
subst 2511 2512 696 2519 2526
refl 2508
law 2528
subst 2510 2507 696 2527 2529
subst 2509 2390 2362 2442 2530
+ 2508 1128
refl 2532
law 2533
subst 2504 2508 2362 2531 2534
subst 2361 2495 2363 2502 2535
subst 2361 2363 2370 2494 2536
subst 2356 0 1 1116 2537
subst 2345 0 17 1097 2538
subst 2333 0 127 1078 2539
subst 2322 0 236 1060 2540
subst 2316 0 451 1046 2541
mp 2307 2311 2542
mp 1305 2306 2543
mp 952 1297 2544
intro 2545
imp 1675 182
imp 1647 2547
spec 374 5 929
spec 2548 1 2549
mp 263 2550 929
mp 363 2551 929
mp 182 2546 2552
intro 2553
= 282 0
= 7 218
imp 2556 89
all 2557
imp 2558 89
imp 2559 182
imp 2555 2560
spec 374 112 929
spec 2561 17 2562
mp 320 2563 929
mp 500 2564 929
mp 945 2554 2565
intro 2566
* 236 1
= 2568 0
= 7 234
imp 2570 89
all 2571
imp 2572 89
imp 2573 182
imp 2569 2574
spec 374 218 929
spec 2575 127 2576
mp 426 2577 929
mp 439 2578 929
mp 944 2567 2579
intro 2580
* 451 1
= 2582 0
= 7 453
imp 2584 89
all 2585
imp 2586 89
imp 2587 182
imp 2583 2588
spec 374 234 929
spec 2589 236 2590
mp 576 2591 929
mp 596 2592 929
mp 943 2581 2593
intro 2594
= 1236 0
= 7 668
imp 2597 89
all 2598
imp 2599 89
imp 2600 182
imp 2596 2601
spec 374 453 929
spec 2602 451 2603
mp 574 2604 929
mp 939 2605 929
mp 940 2595 2606
intro 2607
mp 685 929 929
intro 2609
intro 2610
mp 687 929 2611
intro 2612
dne 2613
mp 439 929 929
intro 2615
intro 2616
mp 684 2614 2617
intro 2618
dne 2619
mp 439 2608 2620
intro 2621
= 355 218
imp 2623 89
all 2624
imp 2625 89
imp 2626 2559
spec 365 112 929
spec 2627 17 2628
mp 433 2629 929
mp 500 2622 2630
intro 2631
+ 628 265
* 453 2633
+ 1100 2568
* 597 2635
+ 2634 2636
+ 1588 2637
+ 2638 0
* 597 2633
* 453 2635
+ 2640 2641
+ 1598 2642
+ 2643 51
= 2639 2644
imp 2573 1639
imp 2646 89
imp 2647 89
imp 1611 2648
imp 2649 89
imp 2650 1809
imp 2645 2651
imp 2569 2652
imp 1584 2653
imp 1582 2654
+ 1694 1747
+ 2656 0
+ 1701 1752
+ 2658 51
= 2657 2659
imp 363 1739
imp 2661 89
imp 2662 89
imp 1714 2663
imp 2664 89
imp 2665 939
imp 2660 2666
imp 263 2667
imp 574 2668
imp 1692 2669
all 2670
= 2420 0
+ 1783 322
+ 2673 1842
+ 2674 0
+ 2407 2420
+ 2676 1846
+ 2677 51
= 2675 2678
= 429 668
imp 2680 89
all 2681
imp 2682 89
+ 2157 1
= 2684 220
imp 2685 89
all 2686
imp 2687 89
imp 433 2688
imp 1819 2689
imp 263 2690
imp 320 2691
all 2692
all 2693
all 2694
all 2695
imp 2696 89
imp 363 2697
imp 2698 89
imp 2699 89
imp 2683 2700
imp 2701 89
= 496 668
imp 2703 89
all 2704
imp 2705 89
imp 2702 2706
imp 2679 2707
imp 263 2708
imp 2672 2709
imp 1782 2710
all 2711
all 2712
imp 1906 470
imp 263 2714
imp 320 2715
all 2716
all 2717
all 2718
all 2719
imp 2720 89
imp 363 2721
imp 2722 89
imp 2723 89
imp 433 2724
imp 2725 89
imp 2726 500
imp 667 2727
imp 263 2728
imp 320 2729
imp 1874 2730
all 2731
all 2732
all 2733
* 1458 127
= 2735 0
+ 324 1616
+ 323 2737
+ 2738 0
+ 1620 332
+ 330 2740
+ 2741 51
= 2739 2742
imp 2268 470
imp 263 2744
imp 320 2745
all 2746
all 2747
all 2748
all 2749
imp 2750 89
imp 363 2751
imp 2752 89
imp 2753 89
imp 433 2754
imp 2755 89
imp 2756 500
imp 2743 2757
imp 263 2758
imp 320 2759
imp 2736 2760
all 2761
all 2762
all 2763
all 2764
spec 510 453 929
spec 2765 451 2766
spec 2734 234 2767
spec 2713 236 2768
spec 2671 218 2769
spec 2655 127 2770
mp 574 2771 929
mp 576 2772 929
mp 426 2773 929
mp 647 2774 929
mp 688 2775 929
mp 596 2632 2776
intro 2777
= 1364 1
* 18 18
* 1 2780
+ 1364 2781
= 1364 2782
+ 329 321
+ 329 2784
+ 322 2785
* 0 269
+ 338 2787
* 0 2780
+ 1364 2789
= 1 2790
= 2790 1
+ 2786 0
add0 2786
law 2794
+ 2786 2787
+ 1657 631
+ 1657 2797
+ 321 2798
+ 2799 2789
+ 2799 1
= 2800 2801
= 2789 1
+ 64 264
+ 64 2804
+ 265 2805
* 0 2806
spec 49 2806 929
= 2789 48
= 2780 1
* 13 13
* 255 255
= 2812 1
+ 265 64
+ 2814 2804
* 5 17
+ 264 2816
+ 2817 1
+ 2816 1
+ 264 2819
= 2818 2820
+ 322 5
+ 2822 1
+ 322 8
= 2823 2824
all 2825
spec 23 265 929
spec 2826 64 2827
spec 2821 2804 2828
* 1 13
* 5 13
+ 2830 2831
* 5 255
* 17 255
+ 2833 2834
= 2835 1
+ 2814 2831
+ 2817 2834
= 2838 2818
= 2834 1
+ 59 264
+ 69 322
+ 1 322
= 2842 2843
= 70 1651
spec 66 5 929
spec 2845 1 2846
refl 2841
law 2848
subst 2844 59 64 2847 2849
* 112 8
+ 148 284
= 2851 2852
all 2853
spec 74 5 929
spec 2854 1 2855
spec 72 5 2856
subst 2840 2841 2804 2850 2857
refl 2837
law 2859
subst 2839 2831 2804 2858 2860
+ 1 2834
= 2835 2862
* 5 8
+ 264 59
= 2864 2865
spec 74 1 929
spec 73 1 2867
spec 2866 5 2868
refl 2832
law 2870
subst 2863 2830 2814 2869 2871
subst 2836 2837 2815 2861 2872
* 255 1
+ 59 70
= 2874 2875
spec 80 1 929
spec 79 5 2877
spec 2876 13 2878
subst 2813 2832 2815 2873 2879
subst 2813 2815 2806 2829 2880
* 13 8
* 255 18
= 2883 2874
= 25 42
spec 15 5 929
spec 2885 1 2886
refl 2882
law 2888
subst 2884 8 13 2887 2889
* 1 18
= 2780 2891
refl 269
law 2893
subst 2892 8 13 2887 2894
subst 2810 2882 2811 2890 2895
subst 2810 2811 2806 2881 2896
refl 2787
law 2898
subst 2809 269 2806 2897 2899
subst 2803 2807 0 2808 2900
refl 2796
law 2902
subst 2802 2787 0 2901 2903
+ 1 2789
= 2790 2905
+ 17 112
* 2907 2907
+ 112 127
* 2909 2909
= 2910 1
+ 322 329
+ 2912 2784
+ 321 1657
+ 2914 1
+ 1657 1
+ 321 2916
= 2915 2917
+ 631 5
+ 2919 1
+ 631 8
= 2920 2921
all 2922
spec 23 322 929
spec 2923 329 2924
spec 2918 2784 2925
* 17 2907
* 112 2907
+ 2927 2928
* 112 2909
* 127 2909
+ 2930 2931
= 2932 1
+ 2912 2928
+ 2914 2931
= 2935 2915
= 2931 1
+ 319 321
+ 1645 631
+ 1 631
= 2939 2940
= 282 992
spec 66 112 929
spec 2942 17 2943
refl 2938
law 2945
subst 2941 319 329 2944 2946
* 127 113
+ 1645 282
= 2948 2949
* 218 8
+ 281 288
= 2951 2952
all 2953
spec 74 112 929
spec 2954 17 2955
spec 2950 112 2956
subst 2937 2938 2784 2947 2957
refl 2934
law 2959
subst 2936 2928 2784 2958 2960
+ 1 2931
= 2932 2962
* 112 113
+ 321 284
= 2964 2965
* 127 8
+ 287 282
= 2967 2968
all 2969
spec 74 17 929
spec 2970 17 2971
spec 2966 112 2972
refl 2929
law 2974
subst 2963 2927 2912 2973 2975
subst 2933 2934 2913 2961 2976
* 2909 1
+ 284 282
= 2978 2979
* 224 1
+ 282 59
= 2981 2982
all 2983
spec 80 17 929
spec 2984 112 2985
spec 2980 2907 2986
subst 2911 2929 2913 2977 2987
subst 2911 2913 2786 2926 2988
* 2907 337
* 2909 220
= 2991 2978
= 128 2377
spec 15 112 929
spec 2993 17 2994
refl 2990
law 2996
subst 2992 337 2907 2995 2997
* 1 220
= 1364 2999
refl 338
law 3001
subst 3000 337 2907 2995 3002
subst 2779 2990 2908 2998 3003
subst 2779 2908 2786 2989 3004
refl 2788
law 3006
subst 2906 338 2786 3005 3007
subst 2792 2796 2793 2904 3008
subst 2792 2793 2786 2795 3009
subst 2791 2788 2786 3010 3007
subst 2779 2786 2788 3011 3005
subst 2783 0 451 1046 3012
subst 2779 587 589 929 3013
mp 942 2778 3014
intro 3015
= 1359 1
* 1 1360
+ 1359 3018
= 1359 3019
+ 640 627
+ 640 3021
+ 628 3022
* 0 580
+ 578 3024
* 0 1360
+ 1359 3026
= 1 3027
= 3027 1
+ 3023 0
add0 3023
law 3031
+ 3023 3024
+ 1597 1587
+ 1597 3034
+ 627 3035
+ 3036 3026
+ 3036 1
= 3037 3038
= 3026 1
+ 634 630
+ 634 3041
+ 631 3042
* 0 3043
spec 49 3043 929
= 3026 48
= 1360 1
+ 127 218
* 3048 3048
+ 218 236
* 3050 3050
= 3051 1
+ 631 634
+ 3053 3041
+ 630 1591
+ 3055 1
+ 1591 1
+ 630 3057
= 3056 3058
+ 628 5
+ 3060 1
+ 628 8
= 3061 3062
all 3063
spec 23 631 929
spec 3064 634 3065
spec 3059 3041 3066
* 127 3048
* 218 3048
+ 3068 3069
* 218 3050
* 236 3050
+ 3071 3072
= 3073 1
+ 3053 3069
+ 3055 3072
= 3076 3056
= 3072 1
+ 425 630
+ 1585 628
+ 1 628
= 3080 3081
= 2568 1100
spec 66 218 929
spec 3083 127 3084
refl 3079
law 3086
subst 3082 425 634 3085 3087
* 236 223
+ 1585 2568
= 3089 3090
* 234 8
* 234 5
* 234 1
+ 3093 3094
= 3092 3095
all 3096
spec 74 218 929
spec 3097 127 3098
spec 3091 218 3099
subst 3078 3079 3041 3088 3100
refl 3075
law 3102
subst 3077 3069 3041 3101 3103
+ 1 3072
= 3073 3105
* 218 223
+ 630 288
= 3107 3108
* 236 8
* 236 5
+ 3111 2568
= 3110 3112
all 3113
spec 74 127 929
spec 3114 127 3115
spec 3109 218 3116
refl 3070
law 3118
subst 3106 3068 3053 3117 3119
subst 3074 3075 3054 3104 3120
* 3050 1
+ 288 2568
= 3122 3123
+ 236 5
* 3125 1
+ 2568 59
= 3126 3127
all 3128
spec 80 127 929
spec 3129 218 3130
spec 3124 3048 3131
subst 3052 3070 3054 3121 3132
subst 3052 3054 3043 3067 3133
* 3048 579
* 3050 237
= 3136 3122
+ 1 236
= 1523 3138
spec 15 218 929
spec 3139 127 3140
refl 3135
law 3142
subst 3137 579 3048 3141 3143
* 1 237
= 1360 3145
refl 580
law 3147
subst 3146 579 3048 3141 3148
subst 3047 3135 3049 3144 3149
subst 3047 3049 3043 3134 3150
refl 3024
law 3152
subst 3046 580 3043 3151 3153
subst 3040 3044 0 3045 3154
refl 3033
law 3156
subst 3039 3024 0 3155 3157
+ 1 3026
= 3027 3159
+ 236 234
* 3161 3161
+ 234 451
* 3163 3163
= 3164 1
+ 628 640
+ 3166 3021
+ 627 1597
+ 3168 1
+ 1597 1
+ 627 3170
= 3169 3171
+ 1587 5
+ 3173 1
+ 1587 8
= 3174 3175
all 3176
spec 23 628 929
spec 3177 640 3178
spec 3172 3021 3179
* 236 3161
* 234 3161
+ 3181 3182
* 234 3163
* 451 3163
+ 3184 3185
= 3186 1
+ 3166 3182
+ 3168 3185
= 3189 3169
= 3185 1
+ 575 627
+ 1583 1587
+ 1 1587
= 3193 3194
= 2582 2338
spec 66 234 929
spec 3196 236 3197
refl 3192
law 3199
subst 3195 575 640 3198 3200
* 451 1536
+ 1583 2582
= 3202 3203
* 453 8
* 453 1
+ 2418 3206
= 3205 3207
all 3208
spec 74 234 929
spec 3209 236 3210
spec 3204 234 3211
subst 3191 3192 3021 3201 3212
refl 3188
law 3214
subst 3190 3182 3021 3213 3215
+ 1 3185
= 3186 3217
* 234 1536
+ 627 3094
= 3219 3220
* 451 8
* 451 5
+ 3223 2582
= 3222 3224
all 3225
spec 74 236 929
spec 3226 236 3227
spec 3221 234 3228
refl 3183
law 3230
subst 3218 3181 3166 3229 3231
subst 3187 3188 3167 3216 3232
* 3163 1
+ 3094 2582
= 3234 3235
+ 451 5
* 3237 1
+ 2582 59
= 3238 3239
all 3240
spec 80 236 929
spec 3241 234 3242
spec 3236 3161 3243
subst 3165 3183 3167 3233 3244
subst 3165 3167 3023 3180 3245
* 3161 577
* 3163 464
= 3248 3234
+ 1 451
= 1053 3250
spec 15 234 929
spec 3251 236 3252
refl 3247
law 3254
subst 3249 577 3161 3253 3255
* 1 464
= 1359 3257
refl 578
law 3259
subst 3258 577 3161 3253 3260
subst 3017 3247 3162 3256 3261
subst 3017 3162 3023 3246 3262
refl 3025
law 3264
subst 3160 578 3023 3263 3265
subst 3029 3033 3030 3158 3266
subst 3029 3030 3023 3032 3267
subst 3028 3025 3023 3268 3265
subst 3017 3023 3025 3269 3263
subst 3020 0 451 1046 3270
subst 3017 582 584 929 3271
mp 941 3016 3272
intro 3273
mp 940 3274 2606
intro 3275
= 1497 668
imp 3277 89
all 3278
imp 3279 89
imp 2650 3280
imp 2645 3281
imp 2569 3282
imp 1584 3283
imp 1582 3284
s 668
+ 3286 1
= 3287 655
imp 3288 89
all 3289
imp 3290 89
imp 2665 3291
imp 2660 3292
imp 263 3293
imp 574 3294
imp 1692 3295
all 3296
s 655
+ 3298 1
= 3299 657
imp 3300 89
all 3301
imp 3302 89
imp 2702 3303
imp 2679 3304
imp 263 3305
imp 2672 3306
imp 1782 3307
all 3308
all 3309
s 657
+ 3311 1
= 3312 1458
imp 3313 89
all 3314
imp 3315 89
imp 2726 3316
imp 667 3317
imp 263 3318
imp 320 3319
imp 1874 3320
all 3321
all 3322
all 3323
= 435 1715
imp 3325 89
all 3326
imp 3327 89
imp 2756 3328
imp 2743 3329
imp 263 3330
imp 320 3331
imp 2736 3332
all 3333
all 3334
all 3335
all 3336
spec 493 453 929
spec 3337 451 3338
spec 3324 234 3339
spec 3310 236 3340
spec 3297 218 3341
spec 3285 127 3342
mp 574 3343 929
mp 576 3344 929
mp 426 3345 929
mp 647 3346 929
mp 688 3347 929
mp 939 3276 3348
intro 3349
* 25 25
* 453 3351
+ 1364 3352
* 597 3351
+ 51 3354
= 3353 3355
imp 1664 3356
imp 1647 3357
imp 1646 3358
* 597 269
+ 580 3360
* 668 269
+ 51 3362
= 3361 3363
imp 1755 3364
imp 263 3365
imp 426 3366
all 3367
* 241 241
+ 3369 3362
* 655 269
+ 51 3371
= 3370 3372
imp 1849 3373
imp 263 3374
imp 1840 3375
all 3376
all 3377
+ 338 3371
* 657 269
+ 51 3380
= 3379 3381
imp 667 3382
imp 263 3383
imp 320 3384
all 3385
all 3386
all 3387
* 1458 269
+ 51 3389
= 340 3390
imp 2743 3391
imp 263 3392
imp 320 3393
all 3394
all 3395
all 3396
all 3397
spec 351 453 929
spec 3398 451 3399
spec 3388 112 3400
spec 3378 17 3401
spec 3368 5 3402
spec 3359 1 3403
mp 320 3404 929
mp 263 3405 929
mp 463 3406 929
mp 590 3350 3407
intro 3408
* 1523 1523
* 453 3410
+ 1359 3411
* 597 3410
+ 51 3413
= 3412 3414
imp 2645 3415
imp 2569 3416
imp 1584 3417
+ 1395 3360
= 3419 3363
imp 2660 3420
imp 263 3421
imp 574 3422
all 3423
+ 597 17
* 3425 3425
+ 3426 3362
= 3427 3372
imp 2679 3428
imp 263 3429
imp 2672 3430
all 3431
all 3432
spec 3388 234 3400
spec 3433 236 3434
spec 3424 218 3435
spec 3418 127 3436
mp 576 3437 929
mp 426 3438 929
mp 647 3439 929
mp 585 3409 3440
intro 3441
intro 3442
intro 3443
intro 3444
intro 3445
intro 3446
intro 3447
intro 3448
intro 3449
intro 3450
gen 3451
gen 3452
gen 3453
gen 3454
gen 3455
gen 3456
gen 3457
gen 3458
gen 3459
gen 3460
mp 928 933 3461
intro 3462
+ 577 1
= 3464 5
imp 3465 89
all 3466
imp 3467 89
imp 3468 1374
imp 1367 3469
imp 1363 3470
= 465 5
imp 3472 89
all 3473
imp 3474 89
imp 3475 1408
imp 1401 3476
imp 1398 3477
all 3478
imp 121 1441
imp 1435 3480
imp 1432 3481
all 3482
all 3483
imp 1468 813
imp 1465 3485
all 3486
all 3487
all 3488
spec 819 453 929
spec 3489 577 3490
spec 3484 579 3491
spec 3479 337 3492
spec 3471 8 3493
mp 941 3494 929
mp 942 3495 929
= 3464 135
imp 3497 89
all 3498
imp 3499 89
imp 1675 3500
imp 1671 3501
imp 1664 3502
imp 1647 3503
imp 1646 3504
imp 1644 3505
imp 1604 3506
imp 1586 3507
imp 1584 3508
imp 1582 3509
= 465 18
imp 3511 89
all 3512
imp 3513 89
imp 363 3514
imp 1762 3515
imp 1755 3516
imp 263 3517
imp 426 3518
imp 1744 3519
imp 1707 3520
imp 576 3521
imp 574 3522
imp 1692 3523
all 3524
+ 970 1
= 3526 18
imp 3527 89
all 3528
imp 3529 89
imp 363 3530
imp 1853 3531
imp 1849 3532
imp 263 3533
imp 1840 3534
imp 1839 3535
imp 1797 3536
imp 1584 3537
imp 1582 3538
imp 1782 3539
all 3540
all 3541
+ 598 1
= 3543 18
imp 3544 89
all 3545
imp 3546 89
imp 363 3547
imp 433 3548
imp 667 3549
imp 263 3550
imp 320 3551
imp 1926 3552
imp 1889 3553
imp 574 3554
imp 1692 3555
imp 1874 3556
all 3557
all 3558
all 3559
+ 2010 1
= 3561 18
imp 3562 89
all 3563
imp 3564 89
imp 363 3565
imp 433 3566
imp 1624 3567
imp 263 3568
imp 320 3569
imp 2009 3570
imp 1968 3571
imp 1950 3572
imp 1782 3573
imp 1948 3574
all 3575
all 3576
all 3577
all 3578
imp 1724 855
imp 263 3580
imp 320 3581
imp 2085 3582
imp 2048 3583
imp 426 3584
imp 1874 3585
imp 2033 3586
all 3587
all 3588
all 3589
all 3590
all 3591
imp 1819 855
imp 263 3593
imp 320 3594
imp 2156 3595
imp 2122 3596
imp 426 3597
imp 2109 3598
imp 2107 3599
all 3600
all 3601
all 3602
all 3603
all 3604
all 3605
imp 1906 855
imp 263 3607
imp 320 3608
imp 2212 3609
imp 2189 3610
imp 426 3611
imp 576 3612
imp 2180 3613
all 3614
all 3615
all 3616
all 3617
all 3618
all 3619
all 3620
imp 2268 855
imp 263 3622
imp 320 3623
imp 2261 3624
imp 2238 3625
imp 426 3626
imp 576 3627
imp 2229 3628
all 3629
all 3630
all 3631
all 3632
all 3633
all 3634
all 3635
all 3636
spec 872 453 929
spec 3637 451 3638
spec 3621 234 3639
spec 3606 236 3640
spec 3592 218 3641
spec 3579 127 3642
spec 3560 112 3643
spec 3542 17 3644
spec 3525 5 3645
spec 3510 1 3646
mp 574 3647 929
mp 576 3648 929
mp 426 3649 929
mp 647 3650 929
mp 688 3651 929
mp 320 3652 929
mp 263 3653 929
mp 463 3654 929
mp 433 3655 929
mp 363 3656 929
mp 853 3496 3657
intro 3658
mp 942 3659 3014
intro 3660
mp 941 3661 3272
intro 3662
mp 940 3663 2606
intro 3664
mp 939 3665 3348
intro 3666
mp 590 3667 3407
intro 3668
mp 585 3669 3440
intro 3670
intro 3671
intro 3672
intro 3673
intro 3674
intro 3675
intro 3676
intro 3677
intro 3678
intro 3679
gen 3680
gen 3681
gen 3682
gen 3683
gen 3684
gen 3685
gen 3686
gen 3687
gen 3688
gen 3689
mp 900 3463 3690
intro 3691
= 3526 579
imp 3693 89
all 3694
imp 3695 89
imp 3696 3468
imp 1367 3697
imp 1363 3698
imp 1354 3699
= 3543 17
imp 3701 89
all 3702
imp 3703 89
imp 3704 3475
imp 1401 3705
imp 1398 3706
imp 1390 3707
all 3708
+ 1436 1
= 3710 17
imp 3711 89
all 3712
imp 3713 89
imp 3714 121
imp 1435 3715
imp 1432 3716
imp 1428 3717
all 3718
all 3719
imp 1468 825
imp 1465 3721
imp 1462 3722
all 3723
all 3724
all 3725
spec 832 453 929
spec 3726 577 3727
spec 3720 579 3728
spec 3709 337 3729
spec 3700 8 3730
mp 1350 3731 929
mp 941 3732 929
mp 942 3733 929
imp 1671 3696
imp 1664 3735
imp 1647 3736
imp 1646 3737
imp 1644 3738
imp 1604 3739
imp 1586 3740
imp 1584 3741
imp 1582 3742
= 3543 237
imp 3744 89
all 3745
imp 3746 89
imp 1762 3747
imp 1755 3748
imp 263 3749
imp 426 3750
imp 1744 3751
imp 1707 3752
imp 576 3753
imp 574 3754
imp 1692 3755
all 3756
= 3710 239
imp 3758 89
all 3759
imp 3760 89
imp 1853 3761
imp 1849 3762
imp 263 3763
imp 1840 3764
imp 1839 3765
imp 1797 3766
imp 1584 3767
imp 1582 3768
imp 1782 3769
all 3770
all 3771
imp 1926 678
imp 1889 3773
imp 574 3774
imp 1692 3775
imp 1874 3776
all 3777
all 3778
all 3779
imp 2009 1634
imp 1968 3781
imp 1950 3782
imp 1782 3783
imp 1948 3784
all 3785
all 3786
all 3787
all 3788
imp 2085 1734
imp 2048 3790
imp 426 3791
imp 1874 3792
imp 2033 3793
all 3794
all 3795
all 3796
all 3797
all 3798
imp 2156 2692
imp 2122 3800
imp 426 3801
imp 2109 3802
imp 2107 3803
all 3804
all 3805
all 3806
all 3807
all 3808
all 3809
imp 2212 2716
imp 2189 3811
imp 426 3812
imp 576 3813
imp 2180 3814
all 3815
all 3816
all 3817
all 3818
all 3819
all 3820
all 3821
imp 2261 2746
imp 2238 3823
imp 426 3824
imp 576 3825
imp 2229 3826
all 3827
all 3828
all 3829
all 3830
all 3831
all 3832
all 3833
all 3834
spec 847 453 929
spec 3835 451 3836
spec 3822 234 3837
spec 3810 236 3838
spec 3799 218 3839
spec 3789 127 3840
spec 3780 112 3841
spec 3772 17 3842
spec 3757 5 3843
spec 3743 1 3844
mp 574 3845 929
mp 576 3846 929
mp 426 3847 929
mp 647 3848 929
mp 688 3849 929
mp 320 3850 929
mp 263 3851 929
mp 463 3852 929
mp 433 3853 929
mp 469 3734 3854
intro 3855
mp 942 3856 3014
intro 3857
mp 941 3858 3272
intro 3859
mp 1350 3860 1521
intro 3861
mp 940 3862 2606
intro 3863
imp 1611 3280
imp 3415 3865
imp 2569 3866
imp 1584 3867
imp 1582 3868
imp 1714 3291
imp 3420 3870
imp 263 3871
imp 574 3872
imp 1692 3873
all 3874
imp 2683 3303
imp 3428 3876
imp 263 3877
imp 2672 3878
imp 1782 3879
all 3880
all 3881
imp 433 3316
imp 3382 3883
imp 263 3884
imp 320 3885
imp 1874 3886
all 3887
all 3888
all 3889
imp 433 3328
imp 3391 3891
imp 263 3892
imp 320 3893
imp 2736 3894
all 3895
all 3896
all 3897
all 3898
spec 449 453 929
spec 3899 451 3900
spec 3890 234 3901
spec 3882 236 3902
spec 3875 218 3903
spec 3869 127 3904
mp 574 3905 929
mp 576 3906 929
mp 426 3907 929
mp 585 3908 929
mp 654 3909 929
mp 939 3864 3910
intro 3911
mp 590 3912 3407
intro 3913
mp 585 3914 3440
intro 3915
mp 682 929 929
intro 3917
intro 3918
mp 684 929 3919
intro 3920
dne 3921
mp 682 3916 3922
intro 3923
mp 684 929 2617
intro 3925
dne 3926
mp 439 3924 3927
intro 3928
mp 685 3929 2614
intro 3930
mp 654 929 929
intro 3932
intro 3933
mp 687 929 3934
intro 3935
dne 3936
mp 654 3931 3937
intro 3938
mp 688 3939 929
intro 3940
intro 3941
intro 3942
intro 3943
intro 3944
intro 3945
intro 3946
intro 3947
intro 3948
intro 3949
gen 3950
gen 3951
gen 3952
gen 3953
gen 3954
gen 3955
gen 3956
gen 3957
gen 3958
gen 3959
mp 873 3692 3960
intro 3961
all 3751
all 3765
all 3964
spec 681 112 929
spec 3965 17 3966
spec 3963 5 3967
spec 3738 1 3968
mp 320 3969 929
mp 263 3970 929
mp 463 3971 929
mp 433 3972 929
intro 3973
mp 682 3974 3922
intro 3975
mp 439 3976 3927
intro 3977
mp 685 3978 2614
intro 3979
mp 654 3980 3937
intro 3981
mp 688 3982 929
intro 3983
intro 3984
intro 3985
intro 3986
intro 3987
intro 3988
intro 3989
intro 3990
intro 3991
gen 3992
gen 3993
gen 3994
gen 3995
gen 3996
gen 3997
gen 3998
gen 3999
gen 4000
gen 4001
mp 848 3962 4002
intro 4003
imp 1675 89
spec 803 1 929
spec 802 17 4006
= 565 631
imp 4008 89
all 4009
imp 4010 89
= 565 322
imp 4012 89
all 4013
imp 4014 89
spec 172 264 929
+ 631 1
= 4017 322
imp 4018 89
all 4019
imp 4020 89
s 321
+ 4022 1
= 4023 630
imp 4024 89
all 4025
imp 4026 89
+ 630 1
= 4028 5
imp 4029 89
all 4030
imp 4031 89
= 4023 5
imp 4033 89
all 4034
imp 4035 89
imp 4032 4036
imp 4027 4037
s 631
+ 4039 1
= 4040 17
imp 4041 89
all 4042
imp 4043 89
= 4040 5
imp 4045 89
all 4046
imp 4047 89
imp 108 4048
imp 4044 4049
all 4050
spec 125 805 929
spec 4051 321 4052
spec 4038 264 4053
mp 4011 4054 929
= 223 112
imp 4056 89
all 4057
imp 4058 89
= 223 5
imp 4060 89
all 4061
imp 4062 89
= 4028 148
imp 4064 89
all 4065
imp 4066 89
imp 4063 4067
imp 4059 4068
= 1523 127
imp 4070 89
all 4071
imp 4072 89
+ 301 1
= 4074 287
imp 4075 89
all 4076
imp 4077 89
imp 108 4078
imp 4073 4079
all 4080
= 1536 112
imp 4082 89
all 4083
imp 4084 89
+ 305 1
= 4086 148
imp 4087 89
all 4088
imp 4089 89
imp 108 4090
imp 4085 4091
all 4092
all 4093
spec 157 112 929
spec 4094 5 4095
spec 4081 112 4096
spec 4069 5 4097
mp 824 4098 929
mp 824 4099 929
mp 4021 4055 4100
mp 4015 4016 4101
intro 4102
* 218 264
+ 51 4104
s 4105
+ 4106 1
= 4107 631
imp 4108 89
all 4109
imp 4110 89
= 565 4106
imp 4112 89
all 4113
imp 4114 89
* 236 322
+ 51 4116
s 4117
= 4023 4118
imp 4119 89
all 4120
imp 4121 89
+ 4118 1
= 4123 5
imp 4124 89
all 4125
imp 4126 89
imp 4127 4036
imp 4122 4128
s 773
spec 4051 4130 4052
spec 4129 321 4131
= 805 4130
= 564 1
imp 4134 4036
spec 110 805 929
spec 4135 4130 4136
= 184 4106
= 1 322
refl 264
law 4140
subst 4139 264 773 929 4141
refl 4130
law 4143
subst 4138 773 264 4142 4144
mp 4133 4137 4145
mp 4115 4132 4146
* 218 321
+ 51 4148
+ 4149 1
= 4150 631
imp 4151 89
all 4152
imp 4153 89
= 4107 4149
imp 4155 89
all 4156
imp 4157 89
* 236 631
+ 51 4159
= 4123 4160
imp 4161 89
all 4162
imp 4163 89
+ 4160 1
= 4165 5
imp 4166 89
all 4167
imp 4168 89
imp 4169 4127
imp 4164 4170
* 234 321
+ 51 4172
s 4173
+ 4174 1
= 4175 17
imp 4176 89
all 4177
imp 4178 89
= 4175 5
imp 4180 89
all 4181
imp 4182 89
imp 108 4183
imp 4179 4184
all 4185
spec 125 4130 929
spec 4186 770 4187
spec 4171 321 4188
+ 4104 51
s 4190
+ 4191 1
= 4192 4149
imp 4193 89
all 4194
imp 4195 89
= 4107 4191
imp 4197 89
all 4198
imp 4199 89
+ 4116 51
s 4201
= 4123 4202
imp 4203 89
all 4204
imp 4205 89
+ 4202 1
= 4207 5
imp 4208 89
all 4209
imp 4210 89
imp 4211 4127
imp 4206 4212
+ 772 51
s 4214
spec 4186 4215 4187
spec 4213 770 4216
= 4130 4215
= 4106 1
imp 4219 4127
spec 110 4130 929
spec 4220 4215 4221
* 1 992
+ 51 4223
+ 51 4224
= 1 4191
= 4191 1
+ 4224 51
* 5 696
+ 51 4229
+ 4230 51
= 4231 1
+ 4223 51
+ 51 4233
+ 4229 51
+ 51 4235
= 4236 392
+ 4229 1
+ 1 4229
= 4238 4239
spec 15 4223 929
spec 4240 51 4241
refl 4234
law 4243
subst 4237 4233 4224 4242 4244
+ 4230 1
+ 51 4238
= 4246 4247
+ 353 1
+ 51 8
= 4249 4250
all 4251
spec 23 51 929
spec 4252 4223 4253
spec 4248 51 4254
subst 4232 4234 4225 4245 4255
s 4224
= 1 4231
+ 4224 0
s 4259
+ 4230 0
s 4261
= 4262 184
add0 4224
law 4264
refl 4260
law 4266
subst 4263 4259 4224 4265 4267
addS 4224 0
law 4269
subst 4232 4260 4257 4268 4270
refl 4228
law 4272
subst 4258 4228 4257 4271 4273
= 4191 184
= 4190 1
+ 1 51
= 4190 4277
= 4104 1
* 1 282
* 5 281
= 4281 59
= 288 989
spec 66 127 929
spec 4283 1 4284
refl 4280
law 4286
subst 4282 282 992 4285 4287
* 992 1
* 696 1
* 5 288
= 4290 4291
spec 86 1 929
spec 85 127 4293
spec 4292 1 4294
* 282 1
* 281 5
= 4297 64
refl 4296
law 4299
subst 4298 282 992 4285 4300
= 1 4297
* 281 1
* 218 59
= 4303 4304
* 3111 1
* 236 59
= 4306 4307
all 4308
spec 86 127 929
spec 4309 1 4310
spec 4305 1 4311
subst 4302 4296 772 4312 4300
subst 4279 4296 4289 4301 4313
subst 4279 4289 4280 4295 4314
subst 4279 4280 4223 4288 4315
refl 4214
law 4317
subst 4278 772 4223 4316 4318
subst 4276 4233 4224 4242 4319
refl 4215
law 4321
subst 4275 4214 4224 4320 4322
subst 4227 4257 4228 4274 4323
subst 4227 4228 4225 4256 4324
subst 4226 4215 4225 4325 4322
= 4106 184
= 4105 392
refl 773
law 4329
subst 4328 772 4223 4316 4330
subst 4327 773 4224 4331 4144
subst 4219 4257 4228 4274 4332
subst 4219 4228 4225 4256 4333
subst 4219 4225 4215 4326 4334
mp 4218 4222 4335
mp 4200 4217 4336
+ 4148 51
+ 4338 1
= 4339 4149
imp 4340 89
all 4341
imp 4342 89
= 4192 4338
imp 4344 89
all 4345
imp 4346 89
+ 4159 51
= 4207 4348
imp 4349 89
all 4350
imp 4351 89
+ 4348 1
= 4353 5
imp 4354 89
all 4355
imp 4356 89
imp 4357 4211
imp 4352 4358
+ 4172 51
s 4360
+ 4361 1
= 4362 17
imp 4363 89
all 4364
imp 4365 89
= 4362 5
imp 4367 89
all 4368
imp 4369 89
imp 108 4370
imp 4366 4371
all 4372
+ 769 51
spec 125 4215 929
spec 4373 4374 4375
spec 4359 770 4376
= 392 51
imp 4378 89
all 4379
imp 4380 89
s 4104
+ 4382 1
= 4383 4148
imp 4384 89
all 4385
imp 4386 89
s 4116
+ 4388 1
= 4389 4159
imp 4390 89
all 4391
imp 4392 89
+ 4159 5
= 4207 4394
imp 4395 89
all 4396
imp 4397 89
imp 519 4398
imp 4393 4399
s 4172
+ 4401 1
* 234 630
= 4402 4403
imp 4404 89
all 4405
imp 4406 89
+ 4172 17
s 4408
+ 4409 1
+ 4403 5
= 4410 4411
imp 4412 89
all 4413
imp 4414 89
imp 108 4415
imp 4407 4416
all 4417
* 451 631
s 4419
+ 4420 1
= 4421 112
imp 4422 89
all 4423
imp 4424 89
+ 4419 17
s 4426
+ 4427 1
= 4428 135
imp 4429 89
all 4430
imp 4431 89
imp 108 4432
imp 4425 4433
all 4434
all 4435
spec 759 772 929
spec 4436 769 4437
spec 4418 51 4438
spec 4400 51 4439
* 264 218
s 4441
+ 4442 1
= 4443 4148
imp 4444 89
all 4445
imp 4446 89
= 4383 4442
imp 4448 89
all 4449
imp 4450 89
* 322 236
s 4452
= 4389 4453
imp 4454 89
all 4455
imp 4456 89
+ 4453 1
= 4458 5
imp 4459 89
all 4460
imp 4461 89
= 4389 5
imp 4463 89
all 4464
imp 4465 89
imp 4462 4466
imp 4457 4467
= 4402 17
imp 4469 89
all 4470
imp 4471 89
= 4402 5
imp 4473 89
all 4474
imp 4475 89
imp 108 4476
imp 4472 4477
all 4478
* 265 127
s 4480
s 772
spec 125 4482 929
spec 4479 4481 4483
spec 4468 769 4484
= 4482 4481
= 4382 1
imp 4487 4466
spec 110 4482 929
spec 4488 4481 4489
= 1 4442
= 4442 1
s 4223
= 1 4235
= 4235 1
+ 4223 0
s 4496
+ 4229 0
s 4498
= 4499 184
add0 4223
law 4501
refl 4497
law 4503
subst 4500 4496 4223 4502 4504
addS 4223 0
law 4506
subst 4495 4497 4493 4505 4507
refl 4233
law 4509
subst 4494 4233 4493 4508 4510
= 4442 184
* 264 1
* 5 59
= 4513 4514
spec 85 1 4293
spec 4515 127 4516
refl 4481
law 4518
subst 4512 4480 4223 4517 4519
subst 4492 4493 4233 4511 4520
subst 4492 4233 4224 4242 4521
subst 4491 4481 4224 4522 4519
= 4382 184
refl 4482
law 4525
subst 4524 772 4223 4316 4526
subst 4487 4493 4233 4511 4527
subst 4487 4233 4224 4242 4528
subst 4487 4224 4481 4523 4529
mp 4486 4490 4530
mp 4451 4485 4531
* 321 218
+ 4533 1
= 4534 4148
imp 4535 89
all 4536
imp 4537 89
= 4443 4533
imp 4539 89
all 4540
imp 4541 89
* 631 236
= 4458 4543
imp 4544 89
all 4545
imp 4546 89
+ 4543 1
= 4548 5
imp 4549 89
all 4550
imp 4551 89
imp 4552 4462
imp 4547 4553
* 321 234
s 4555
+ 4556 1
= 4557 17
imp 4558 89
all 4559
imp 4560 89
= 4557 5
imp 4562 89
all 4563
imp 4564 89
imp 108 4565
imp 4561 4566
all 4567
* 322 127
spec 125 4481 929
spec 4568 4569 4570
spec 4554 769 4571
= 223 218
imp 4573 89
all 4574
imp 4575 89
= 806 321
imp 4577 89
all 4578
imp 4579 89
= 1523 5
imp 4581 89
all 4582
imp 4583 89
* 631 5
= 4458 4585
imp 4586 89
all 4587
imp 4588 89
imp 4584 4589
imp 1531 4590
imp 4011 4591
* 321 17
s 4593
+ 4594 1
* 630 5
= 4595 4596
imp 4597 89
all 4598
imp 4599 89
imp 108 4600
imp 396 4601
imp 4027 4602
all 4603
= 4040 112
imp 4605 89
all 4606
imp 4607 89
* 631 17
s 4609
+ 4610 1
= 4611 148
imp 4612 89
all 4613
imp 4614 89
imp 108 4615
imp 396 4616
imp 4608 4617
all 4618
all 4619
spec 408 265 929
spec 4620 322 4621
spec 4604 127 4622
spec 4592 127 4623
+ 807 1
= 4625 321
imp 4626 89
all 4627
imp 4628 89
* 159 159
= 565 4630
imp 4631 89
all 4632
imp 4633 89
+ 4630 1
= 4635 5
imp 4636 89
all 4637
imp 4638 89
= 565 5
imp 4640 89
all 4641
imp 4642 89
imp 4639 4643
imp 4634 4644
= 4023 17
imp 4646 89
all 4647
imp 4648 89
imp 108 4036
imp 4649 4650
all 4651
* 184 184
s 265
spec 125 4654 929
spec 4652 4653 4655
spec 4645 322 4656
spec 811 1 929
mp 811 4657 4658
= 160 127
imp 4660 89
all 4661
imp 4662 89
= 4635 287
imp 4664 89
all 4665
imp 4666 89
imp 177 4667
imp 4663 4668
= 496 218
imp 4670 89
all 4671
imp 4672 89
* 495 17
+ 4674 1
= 4675 281
imp 4676 89
all 4677
imp 4678 89
imp 108 4679
imp 4673 4680
all 4681
* 386 17
+ 4683 1
= 4684 148
imp 4685 89
all 4686
imp 4687 89
imp 108 4688
imp 391 4689
all 4690
all 4691
spec 157 184 929
spec 4692 17 4693
spec 4682 184 4694
spec 4669 17 4695
mp 1675 4696 929
mp 1675 4697 929
mp 4629 4659 4698
mp 4580 4624 4699
mp 764 4700 929
spec 92 127 929
mp 4576 4701 4702
mp 4542 4572 4703
= 4569 769
= 4533 1
imp 4706 4552
spec 110 4569 929
spec 4707 769 4708
* 17 781
= 1 4148
= 4148 1
* 17 146
* 218 112
* 112 4714
= 4715 284
spec 4283 17 4284
refl 4713
law 4718
subst 4716 146 781 4717 4719
* 781 17
* 112 218
* 4722 1
* 112 288
= 4723 4724
* 287 1
* 127 59
= 4726 4727
all 4728
spec 86 17 929
spec 4729 127 4730
spec 4725 17 4731
* 146 17
* 4714 112
* 1 112
= 4734 4735
refl 4733
law 4737
subst 4736 146 781 4717 4738
= 1 4734
* 4714 1
* 218 284
= 4741 4742
spec 4309 17 4310
spec 4743 17 4744
subst 4740 4733 769 4745 4738
subst 4712 4733 4721 4739 4746
subst 4712 4721 4713 4732 4747
subst 4712 4713 4710 4720 4748
refl 769
law 4750
subst 4711 769 4710 4749 4751
* 321 1
* 112 284
= 4753 4754
spec 4729 17 4730
spec 4755 127 4756
subst 4706 4710 769 4752 4757
mp 4705 4709 4758
mp 4538 4704 4759
mp 4447 4532 4760
mp 4387 4440 4761
spec 92 51 929
mp 4381 4762 4763
mp 4347 4377 4764
= 4374 770
= 4338 1
imp 4767 4357
spec 110 4374 929
spec 4768 770 4769
+ 51 4710
= 1 4149
= 4149 392
refl 770
law 4774
subst 4773 769 4710 4749 4775
subst 4772 770 4771 4776 4775
+ 4710 51
* 112 4722
+ 4779 1
+ 1 4779
= 4780 4781
spec 15 4710 929
spec 4782 51 4783
= 4338 4277
refl 4374
law 4786
subst 4785 769 4710 4749 4787
subst 4767 4778 4771 4784 4788
subst 4767 4771 770 4777 4789
mp 4766 4770 4790
mp 4343 4765 4791
mp 4196 4337 4792
mp 4158 4189 4793
= 770 321
= 4149 1
imp 4796 4169
spec 110 770 929
spec 4797 321 4798
= 1 631
refl 321
law 4801
subst 4800 321 770 929 4802
mp 4795 4799 4803
mp 4154 4794 4804
mp 4111 4147 4805
mp 4011 4103 4806
intro 4807
mp 4005 4007 4808
intro 4809
intro 4810
intro 4811
intro 4812
gen 4813
gen 4814
gen 4815
gen 4816
gen 4817
mp 833 4004 4818
intro 4819
s 776
+ 4821 1
= 4822 329
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
s 692
+ 4828 1
= 4829 5
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
= 8 692
imp 4835 89
all 4836
imp 4837 89
imp 4834 4838
spec 803 4735 929
spec 4839 2816 4840
* 776 776
s 4842
+ 4843 1
= 4844 4842
imp 4845 89
all 4846
imp 4847 89
* 4735 4735
spec 172 4849 929
* 329 329
+ 4851 1
= 4852 4842
imp 4853 89
all 4854
imp 4855 89
= 4844 4851
imp 4857 89
all 4858
imp 4859 89
* 692 692
s 4861
+ 4862 1
* 1657 1657
= 4863 4864
imp 4865 89
all 4866
imp 4867 89
+ 4864 1
= 4869 5
imp 4870 89
all 4871
imp 4872 89
= 4863 5
imp 4874 89
all 4875
imp 4876 89
imp 4873 4877
imp 4868 4878
* 959 959
s 4880
+ 4881 1
= 4882 17
imp 4883 89
all 4884
imp 4885 89
= 4882 5
imp 4887 89
all 4888
imp 4889 89
imp 108 4890
imp 4886 4891
all 4892
* 2816 2816
s 4849
spec 125 4895 929
spec 4893 4894 4896
spec 4879 4849 4897
* 4821 4821
+ 4899 1
= 4900 4851
imp 4901 89
all 4902
imp 4903 89
= 4844 4899
imp 4905 89
all 4906
imp 4907 89
* 4828 4828
= 4863 4909
imp 4910 89
all 4911
imp 4912 89
+ 4909 1
= 4914 5
imp 4915 89
all 4916
imp 4917 89
imp 4918 4877
imp 4913 4919
s 4735
* 4921 4921
spec 4893 4922 4896
spec 4920 4894 4923
spec 811 4735 929
mp 4908 4924 4925
= 4829 1657
imp 4927 89
all 4928
imp 4929 89
* 1657 5
= 4914 4931
imp 4932 89
all 4933
imp 4934 89
imp 4833 4935
imp 4930 4936
s 959
+ 4938 1
= 4939 634
imp 4940 89
all 4941
imp 4942 89
* 4938 17
+ 4944 1
* 634 5
= 4945 4946
imp 4947 89
all 4948
imp 4949 89
imp 108 4950
imp 4943 4951
all 4952
s 690
+ 4954 1
= 4955 112
imp 4956 89
all 4957
imp 4958 89
* 4954 17
+ 4960 1
= 4961 148
imp 4962 89
all 4963
imp 4964 89
imp 108 4965
imp 4959 4966
all 4967
all 4968
spec 157 4921 929
spec 4969 2816 4970
spec 4953 4921 4971
spec 4937 2816 4972
mp 4826 4973 929
mp 4826 4974 929
mp 4904 4926 4975
mp 4860 4898 4976
* 264 321
* 218 4978
+ 321 4979
+ 4980 1
= 4981 4842
imp 4982 89
all 4983
imp 4984 89
= 4852 4980
imp 4986 89
all 4987
imp 4988 89
* 322 631
* 236 4990
+ 631 4991
= 4869 4992
imp 4993 89
all 4994
imp 4995 89
+ 4992 1
= 4997 5
imp 4998 89
all 4999
imp 5000 89
imp 5001 4873
imp 4996 5002
* 634 634
+ 5004 1
= 5005 17
imp 5006 89
all 5007
imp 5008 89
= 5005 5
imp 5010 89
all 5011
imp 5012 89
imp 108 5013
imp 5009 5014
all 5015
* 265 322
* 127 5017
+ 322 5018
spec 125 4894 929
spec 5016 5019 5020
spec 5003 4849 5021
= 4894 5019
= 4851 1
imp 5024 4873
spec 110 4894 929
spec 5025 5019 5026
* 264 322
* 322 321
= 5029 1
* 773 322
* 4105 321
= 5032 1
* 1 4710
* 1 5034
+ 5035 322
= 1 4980
= 4980 1
+ 322 5035
+ 321 1
+ 1 321
= 5040 5041
spec 15 322 929
spec 5042 5035 5043
= 4980 5040
= 4979 1
* 1 322
* 1 5047
* 127 5048
* 5 321
* 5 5050
* 218 5051
= 5052 1
* 127 5047
* 1 5054
* 218 5050
* 5 5056
= 5057 59
= 5056 1
* 1 769
* 5 4148
= 5061 59
refl 5060
law 5063
subst 5062 769 4710 4749 5064
* 992 322
spec 4292 322 4294
* 282 322
* 281 321
* 1 321
= 5069 5070
refl 5068
law 5072
subst 5071 282 992 4285 5073
= 1 5069
spec 4305 322 4311
subst 5075 5068 5054 5076 5073
subst 5059 5068 5066 5074 5077
subst 5059 5066 5060 5067 5078
subst 5059 5060 5034 5065 5079
refl 5055
law 5081
subst 5058 5054 5034 5080 5082
* 992 5047
spec 4292 5047 4294
* 282 5047
* 281 5050
* 1 5050
= 5087 5088
refl 5086
law 5090
subst 5089 282 992 4285 5091
= 1 5087
spec 4305 5047 4311
subst 5093 5086 5049 5094 5091
subst 5053 5086 5084 5092 5095
subst 5053 5084 5055 5085 5096
subst 5053 5055 5035 5083 5097
= 4979 288
spec 4515 322 4516
refl 5018
law 5101
subst 5099 5017 5048 5100 5102
subst 5046 5049 5035 5098 5103
refl 5019
law 5105
subst 5045 5018 5035 5104 5106
subst 5038 5039 5036 5044 5107
subst 5037 5019 5036 5108 5106
* 4224 322
* 4230 321
= 5111 1
* 51 322
* 4223 322
+ 5113 5114
* 51 321
* 4229 321
+ 5116 5117
= 5118 1
+ 322 5114
+ 321 5117
= 5121 5040
= 5117 1
* 1 5066
* 696 321
* 5 5125
= 5126 59
= 5125 1
subst 5128 5060 5034 5065 5067
refl 5124
law 5130
subst 5127 5066 5034 5129 5131
* 4229 1
* 5 4290
= 5133 5134
spec 85 992 4293
spec 5135 322 5136
subst 5123 5124 5035 5132 5137
refl 5120
law 5139
subst 5122 5114 5035 5138 5140
+ 1 5117
= 5118 5142
spec 56 322 929
refl 5115
law 5145
subst 5143 5113 322 5144 5146
subst 5119 5120 5039 5141 5147
* 4230 1
+ 55 5133
= 5149 5150
* 353 1
+ 55 59
= 5152 5153
all 5154
spec 80 51 929
spec 5155 4223 5156
spec 5151 322 5157
subst 5112 5115 5039 5148 5158
subst 5112 5039 5036 5044 5159
= 5032 5070
refl 5031
law 5162
subst 5161 773 4224 4331 5163
subst 5033 5110 5036 5160 5164
subst 5033 5036 5019 5109 5165
= 5029 5070
refl 5028
law 5168
subst 5167 264 773 929 5169
subst 5030 5031 5019 5166 5170
* 5 322
* 5 5172
= 1 5029
* 322 1
* 17 70
= 5175 5176
spec 2414 5 2415
spec 5177 322 5178
subst 5174 5028 5173 5179 5169
* 17 2816
* 5 5181
* 112 329
* 17 5183
= 5184 70
= 5183 1
* 2816 17
* 329 1
* 17 284
= 5188 5189
spec 2414 17 2415
spec 5190 17 5191
* 69 17
* 319 112
= 5194 4735
= 284 4735
spec 66 17 929
spec 5196 5 5197
refl 5193
law 5199
subst 5195 69 2816 5198 5200
= 1 5194
* 319 1
* 112 70
= 5203 5204
spec 4729 5 4730
spec 5205 17 5206
subst 5202 5193 5181 5207 5200
subst 5186 5193 5187 5201 5208
subst 5186 5187 5172 5192 5209
refl 5182
law 5211
subst 5185 5181 5172 5210 5212
spec 5190 2816 5191
subst 5024 5182 5173 5213 5214
subst 5024 5173 5028 5180 5215
subst 5024 5028 5019 5171 5216
mp 5023 5027 5217
mp 4989 5022 5218
+ 264 4979
+ 5220 1
= 5221 4842
imp 5222 89
all 5223
imp 5224 89
= 4981 5220
imp 5226 89
all 5227
imp 5228 89
+ 322 4991
= 4997 5230
imp 5231 89
all 5232
imp 5233 89
+ 5230 1
= 5235 5
imp 5236 89
all 5237
imp 5238 89
imp 5239 5001
imp 5234 5240
* 321 630
* 234 5242
+ 630 5243
+ 5244 1
= 5245 17
imp 5246 89
all 5247
imp 5248 89
= 5245 5
imp 5250 89
all 5251
imp 5252 89
imp 108 5253
imp 5249 5254
all 5255
+ 265 5018
spec 125 5019 929
spec 5256 5257 5258
spec 5241 4849 5259
+ 4979 1
= 5261 4979
imp 5262 89
all 5263
imp 5264 89
= 5040 264
imp 5266 89
all 5267
imp 5268 89
+ 4991 1
= 5270 5
imp 5271 89
all 5272
imp 5273 89
= 4997 2822
imp 5275 89
all 5276
imp 5277 89
imp 5274 5278
imp 4021 5279
= 4028 321
imp 5281 89
all 5282
imp 5283 89
+ 630 17
+ 5285 1
+ 321 5
= 5286 5287
imp 5288 89
all 5289
imp 5290 89
imp 108 5291
imp 5284 5292
all 5293
+ 628 1
= 5295 112
imp 5296 89
all 5297
imp 5298 89
+ 628 17
+ 5300 1
= 5301 135
imp 5302 89
all 5303
imp 5304 89
imp 108 5305
imp 5299 5306
all 5307
all 5308
spec 144 322 929
spec 5309 265 5310
spec 5294 5018 5311
spec 5280 5018 5312
= 128 5
imp 5314 89
all 5315
imp 5316 89
= 4017 69
imp 5318 89
all 5319
imp 5320 89
imp 5317 5321
imp 824 5322
* 218 17
+ 5324 1
= 5325 148
imp 5326 89
all 5327
imp 5328 89
imp 108 5329
imp 4059 5330
all 5331
= 1523 112
imp 5333 89
all 5334
imp 5335 89
= 4074 148
imp 5337 89
all 5338
imp 5339 89
imp 108 5340
imp 5336 5341
all 5342
all 5343
spec 157 17 929
spec 5344 1 5345
spec 5332 17 5346
spec 5323 1 5347
mp 121 5348 929
mp 121 5349 929
mp 5269 5313 5350
spec 92 5018 929
mp 5265 5351 5352
mp 5229 5260 5353
= 5257 4849
= 5220 1
imp 5356 5239
spec 110 5257 929
spec 5357 4849 5358
= 1 4842
= 4842 1
* 265 321
* 264 631
= 5363 1
* 265 770
* 264 4149
= 5366 1
+ 265 5035
= 1 5220
+ 264 1
= 5220 5370
refl 5257
law 5372
subst 5371 5018 5035 5104 5373
subst 5369 5257 5368 5374 5373
* 265 4771
+ 51 4779
* 264 5377
= 5378 1
* 265 51
* 265 4710
+ 5380 5381
* 264 51
* 264 4779
+ 5383 5384
= 5385 1
+ 265 5381
+ 264 5384
= 5388 5370
spec 4515 4710 4516
refl 5387
law 5391
subst 5389 5381 5035 5390 5392
+ 1 5384
= 5385 5394
spec 53 265 929
refl 5382
law 5397
subst 5395 5380 265 5396 5398
subst 5386 5387 5368 5393 5399
* 264 392
+ 5383 4513
= 5401 5402
* 322 8
* 322 5
+ 5405 5175
= 5404 5406
all 5407
spec 74 265 929
spec 5408 51 5409
spec 5403 4710 5410
subst 5379 5382 5368 5400 5411
= 5366 4513
refl 5365
law 5414
subst 5413 770 4771 4776 5415
subst 5367 5376 5368 5412 5416
subst 5367 5368 5257 5375 5417
= 5363 4513
refl 5362
law 5420
subst 5419 321 770 929 5421
subst 5364 5365 5257 5418 5422
* 1 5070
= 1 5363
spec 4515 321 4516
subst 5425 5362 5424 5426 5421
* 112 4735
* 1 5428
* 127 776
* 5 5430
= 5431 59
= 5430 1
* 4735 112
* 776 1
* 5 282
= 5435 5436
spec 85 112 4293
spec 5437 112 5438
* 284 112
* 287 127
= 5441 992
spec 2942 1 2943
refl 5440
law 5444
subst 5442 284 4735 5443 5445
= 1 5441
all 4305
spec 86 112 929
spec 5448 1 5449
spec 4728 112 5450
subst 5447 5440 5428 5451 5445
subst 5433 5440 5434 5446 5452
subst 5433 5434 5070 5439 5453
refl 5429
law 5455
subst 5432 5428 5070 5454 5456
spec 5437 4735 5438
subst 5361 5429 5424 5457 5458
subst 5361 5424 5362 5427 5459
subst 5361 5362 5257 5423 5460
refl 4849
law 5462
subst 5360 4849 5257 5461 5463
mp 5355 5359 5464
mp 5225 5354 5465
mp 4985 5219 5466
mp 4856 4977 5467
mp 4848 4850 5468
intro 5469
mp 4827 4841 5470
intro 5471
intro 5472
intro 5473
gen 5474
gen 5475
gen 5476
gen 5477
gen 5478
mp 820 4820 5479
intro 5480
+ 1 1
+ 4654 5482
= 5483 4653
spec 809 5482 929
+ 5 5
+ 805 5486
= 5487 1
+ 1 265
+ 1 5489
+ 51 5490
= 1 807
= 807 1
* 392 392
* 353 353
= 5495 1
+ 392 5489
spec 4252 1 4253
spec 4251 5489 5498
* 51 392
* 1 392
+ 5500 5501
* 51 353
* 5 353
+ 5503 5504
= 5505 1
+ 392 5501
+ 353 5504
= 5508 4249
= 5504 1
+ 52 265
* 5 51
+ 5512 264
+ 1 264
= 5513 5514
spec 53 1 929
refl 5511
law 5517
subst 5515 52 1 5516 5518
* 5 392
+ 5512 59
= 5520 5521
spec 73 51 2867
spec 5522 1 5523
subst 5510 5511 5489 5519 5524
refl 5507
law 5526
subst 5509 5501 5489 5525 5527
+ 1 5504
= 5505 5529
= 5503 1
* 51 51
+ 5532 55
* 51 5
+ 5532 5534
= 5535 1
+ 51 55
+ 51 5534
= 5538 392
spec 56 1 929
refl 5537
law 5541
subst 5539 55 1 5540 5542
+ 1 5534
= 5535 5544
spec 56 51 929
refl 5533
law 5547
subst 5545 5532 51 5546 5548
subst 5536 5537 392 5543 5549
= 5500 5533
* 51 8
+ 5534 55
= 5552 5553
all 5554
spec 74 51 929
spec 5555 51 5556
spec 5551 1 5557
subst 5531 5533 392 5550 5558
refl 5502
law 5560
subst 5530 5500 392 5559 5561
subst 5506 5507 5497 5528 5562
spec 5155 1 5156
spec 5154 392 5564
subst 5496 5502 5497 5563 5565
subst 5496 5497 5491 5499 5566
* 392 184
* 353 6
= 5569 5152
= 6 1
spec 15 1 929
spec 14 51 5572
+ 5 51
= 1 5574
= 5574 1
s 1195
s 2505
= 5578 184
add0 1
law 5580
refl 5577
law 5582
subst 5579 1195 1 5581 5583
addS 1 0
law 5585
subst 5576 5577 184 5584 5586
refl 4277
law 5588
subst 5575 4277 184 5587 5589
subst 5571 4277 392 5573 5590
refl 5568
law 5592
subst 5570 184 392 5591 5593
* 1 6
= 807 5595
refl 4653
law 5597
subst 5596 184 392 5591 5598
subst 5493 5568 5494 5594 5599
subst 5493 5494 5491 5567 5600
subst 5492 4653 5491 5601 5598
+ 51 265
+ 5603 5482
+ 51 264
+ 5605 5486
= 5606 1
+ 265 5482
+ 51 5608
+ 264 5486
+ 51 5610
= 5611 392
= 5610 1
+ 265 1
+ 1 5614
+ 264 5
+ 5 5616
= 5617 8
= 5370 5514
spec 15 265 929
spec 5619 1 5620
refl 5615
law 5622
subst 5618 5614 5489 5621 5623
+ 264 8
+ 5 5370
= 5625 5626
+ 322 1
+ 5 5628
= 2824 5629
all 5630
spec 34 265 929
spec 5631 1 5632
spec 5627 1 5633
subst 5613 5615 5490 5624 5634
refl 5609
law 5636
subst 5612 5608 5490 5635 5637
+ 5605 1
+ 51 5370
= 5639 5640
spec 4252 265 4253
spec 5641 5482 5642
subst 5607 5609 5491 5638 5643
+ 1 5486
= 5487 5645
= 805 1
+ 265 51
spec 5619 51 5620
+ 264 51
= 1 5650
= 5650 1
+ 265 0
s 5653
+ 264 0
s 5655
= 5656 184
add0 265
law 5658
refl 5654
law 5660
subst 5657 5653 265 5659 5661
addS 265 0
law 5663
subst 5652 5654 4654 5662 5664
refl 5648
law 5666
subst 5651 5648 4654 5665 5667
subst 5647 5648 5603 5649 5668
refl 5483
law 5670
subst 5646 4654 5603 5669 5671
subst 5488 5604 5491 5644 5672
subst 5488 5491 4653 5602 5673
mp 5484 5485 5674
intro 5675
gen 5676
mp 812 5481 5677
intro 5678
imp 195 89
spec 562 1 929
spec 561 5 5681
mp 5680 5682 929
mp 177 929 5683
intro 5684
dne 5685
intro 5686
gen 5687
gen 5688
mp 804 5679 5689
intro 5690
* 781 112
s 5692
+ 5693 1
* 786 112
= 5694 5695
imp 5696 89
all 5697
imp 5698 89
* 4722 5
s 5700
+ 5701 1
* 236 781
+ 5703 112
* 5704 5
= 5702 5705
imp 5706 89
all 5707
imp 5708 89
s 4722
+ 5710 1
= 5711 5704
imp 5712 89
all 5713
imp 5714 89
imp 5709 5715
* 127 236
* 5717 5
s 5718
+ 5719 1
= 5720 69
imp 5721 89
all 5722
imp 5723 89
s 5717
+ 5725 1
= 5726 17
imp 5727 89
all 5728
imp 5729 89
imp 5724 5730
all 5731
* 127 1651
+ 5733 5
spec 747 784 929
spec 5732 5734 5735
spec 5716 17 5736
= 5694 5693
imp 5738 89
all 5739
imp 5740 89
* 4722 127
s 5742
+ 5743 1
= 5744 5743
imp 5745 89
all 5746
imp 5747 89
= 5744 5
imp 5749 89
all 5750
imp 5751 89
imp 5752 5752
imp 5748 5753
* 5734 17
* 5717 218
s 5756
+ 5757 1
= 5758 17
imp 5759 89
all 5760
imp 5761 89
= 5758 5
imp 5763 89
all 5764
imp 5765 89
imp 108 5766
imp 5762 5767
all 5768
* 784 17
s 5770
spec 125 5771 929
spec 5769 5771 5772
spec 5754 5755 5773
= 5771 5771
= 5693 1
imp 5776 5752
spec 110 5771 929
spec 5777 5771 5778
refl 5771
law 5780
mp 5775 5779 5781
mp 5741 5774 5782
+ 5056 329
+ 5784 1
= 5785 5695
imp 5786 89
all 5787
imp 5788 89
= 5694 5784
imp 5790 89
all 5791
imp 5792 89
* 17 631
* 236 5794
+ 5795 1657
= 5744 5796
imp 5797 89
all 5798
imp 5799 89
+ 5796 1
= 5801 5
imp 5802 89
all 5803
imp 5804 89
imp 5805 5752
imp 5800 5806
+ 5054 2816
spec 5769 5808 5772
spec 5807 5755 5809
+ 5056 5
s 5811
+ 5812 1
= 5813 5784
imp 5814 89
all 5815
imp 5816 89
= 5694 5812
imp 5818 89
all 5819
imp 5820 89
+ 5795 17
s 5822
= 5744 5823
imp 5824 89
all 5825
imp 5826 89
+ 5823 1
= 5828 5
imp 5829 89
all 5830
imp 5831 89
imp 5832 5752
imp 5827 5833
+ 5054 1
s 5835
spec 5769 5836 5772
spec 5834 5808 5837
+ 5692 1
= 5839 5811
imp 5840 89
all 5841
imp 5842 89
+ 5742 1
= 5844 5
imp 5845 89
all 5846
imp 5847 89
= 5744 6
imp 5849 89
all 5850
imp 5851 89
imp 5848 5852
spec 166 5770 929
spec 5853 5835 5854
* 5 631
+ 5856 1
= 5857 5811
imp 5858 89
all 5859
imp 5860 89
= 5839 5856
imp 5862 89
all 5863
imp 5864 89
* 17 630
= 5844 5866
imp 5867 89
all 5868
imp 5869 89
+ 5866 1
= 5871 5
imp 5872 89
all 5873
imp 5874 89
imp 5875 5848
imp 5870 5876
+ 5756 1
= 5878 17
imp 5879 89
all 5880
imp 5881 89
= 5878 5
imp 5883 89
all 5884
imp 5885 89
imp 108 5886
imp 5882 5887
all 5888
spec 125 5770 929
spec 5889 5070 5890
spec 5877 5835 5891
* 329 127
+ 5893 1
= 5894 5856
imp 5895 89
all 5896
imp 5897 89
= 5839 5893
imp 5899 89
all 5900
imp 5901 89
* 1657 218
= 5844 5903
imp 5904 89
all 5905
imp 5906 89
+ 5903 1
= 5908 5
imp 5909 89
all 5910
imp 5911 89
imp 5912 5848
imp 5907 5913
* 2816 112
spec 5889 5915 5890
spec 5914 5070 5916
= 5770 5915
= 5692 1
imp 5919 5848
spec 110 5770 929
spec 5920 5915 5921
* 5 329
= 1 5893
spec 5190 112 5191
refl 5915
law 5926
subst 5924 5915 5923 5925 5927
* 5 319
* 17 1645
= 5930 70
refl 5929
law 5932
subst 5931 319 329 2944 5933
* 781 1
* 17 282
= 5935 5936
spec 2414 112 2415
spec 5937 17 5938
subst 5919 5929 5923 5934 5939
subst 5919 5923 5915 5928 5940
mp 5918 5922 5941
mp 5902 5917 5942
* 776 127
+ 5944 1
= 5945 5856
imp 5946 89
all 5947
imp 5948 89
= 5894 5944
imp 5950 89
all 5951
imp 5952 89
* 692 218
= 5908 5954
imp 5955 89
all 5956
imp 5957 89
+ 5954 1
= 5959 5
imp 5960 89
all 5961
imp 5962 89
imp 5963 5912
imp 5958 5964
* 634 236
+ 5966 1
= 5967 17
imp 5968 89
all 5969
imp 5970 89
= 5967 5
imp 5972 89
all 5973
imp 5974 89
imp 108 5975
imp 5971 5976
all 5977
spec 125 5915 929
spec 5978 5434 5979
spec 5965 5070 5980
= 128 127
imp 5982 89
all 5983
imp 5984 89
= 2916 692
imp 5986 89
all 5987
imp 5988 89
* 692 5
= 5908 5990
imp 5991 89
all 5992
imp 5993 89
imp 4063 5994
imp 5989 5995
+ 634 1
= 5997 959
imp 5998 89
all 5999
imp 6000 89
* 634 17
+ 6002 1
* 959 5
= 6003 6004
imp 6005 89
all 6006
imp 6007 89
imp 108 6008
imp 6001 6009
all 6010
= 3057 112
imp 6012 89
all 6013
imp 6014 89
* 1591 17
+ 6016 1
= 6017 148
imp 6018 89
all 6019
imp 6020 89
imp 108 6021
imp 6015 6022
all 6023
all 6024
spec 157 2816 929
spec 6025 4735 6026
spec 6011 112 6027
spec 5996 112 6028
mp 780 6029 929
spec 92 112 929
mp 5985 6030 6031
mp 5953 5981 6032
= 5434 5070
= 5944 1
imp 6035 5963
spec 110 5434 929
spec 6036 5070 6037
mp 6034 6038 5439
mp 5949 6033 6039
mp 5898 5943 6040
mp 5865 5892 6041
= 5070 5835
= 5856 1
imp 6044 5875
spec 110 5070 929
spec 6045 5835 6046
= 59 5811
* 5 4149
= 6049 1
+ 1 5034
= 1 5811
= 5811 1
+ 5034 1
* 5 4779
+ 6055 1
+ 1 6055
= 6056 6057
spec 15 5034 929
spec 6058 1 6059
= 5811 13
refl 5835
law 6062
subst 6061 5054 5034 5080 6063
subst 6053 6054 6051 6060 6064
subst 6052 5835 6051 6065 6063
* 1 4771
* 5 5377
= 6068 1
+ 52 5034
+ 5512 6055
= 6071 6057
refl 6070
law 6073
subst 6072 52 1 5516 6074
spec 5522 4710 5523
subst 6069 6070 6051 6075 6076
= 6049 59
* 1 770
refl 6079
law 6080
subst 6078 770 4771 4776 6081
subst 6050 6067 6051 6077 6082
subst 6050 6051 5835 6066 6083
subst 6048 770 321 4803 6084
mp 6043 6047 6085
mp 5861 6042 6086
mp 5843 5855 6087
mp 5821 5838 6088
+ 5 5056
s 6090
+ 6091 1
= 6092 5784
imp 6093 89
all 6094
imp 6095 89
= 5813 6091
imp 6097 89
all 6098
imp 6099 89
+ 17 5795
s 6101
= 5828 6102
imp 6103 89
all 6104
imp 6105 89
+ 6102 1
= 6107 5
imp 6108 89
all 6109
imp 6110 89
imp 6111 5832
imp 6106 6112
* 112 630
* 234 6114
+ 6115 112
s 6116
+ 6117 1
= 6118 17
imp 6119 89
all 6120
imp 6121 89
= 6118 5
imp 6123 89
all 6124
imp 6125 89
imp 108 6126
imp 6122 6127
all 6128
+ 1 5054
s 6130
spec 125 5836 929
spec 6129 6131 6132
spec 6113 5808 6133
= 5836 6131
= 5812 1
imp 6136 5832
spec 110 5836 929
spec 6137 6131 6138
+ 51 6051
= 1 6091
= 6091 1
+ 6051 51
+ 5 6055
+ 6144 51
= 6145 1
+ 51 5034
+ 1 6147
+ 5 392
= 6149 4250
spec 34 1 929
spec 33 51 6151
spec 6150 5034 6152
+ 5034 51
+ 1 6154
+ 6055 51
+ 5 6156
= 6157 8
spec 6058 51 6059
refl 6155
law 6160
subst 6158 6154 6147 6159 6161
+ 6144 1
+ 5 6056
= 6163 6164
spec 23 1 929
spec 22 5034 6166
spec 6165 51 6167
subst 6146 6155 6148 6162 6168
subst 6146 6148 6140 6153 6169
s 6051
= 1 6145
+ 6051 0
s 6173
+ 6144 0
s 6175
= 6176 184
add0 6051
law 6178
refl 6174
law 6180
subst 6177 6173 6051 6179 6181
addS 6051 0
law 6183
subst 6146 6174 6171 6182 6184
refl 6143
law 6186
subst 6172 6143 6171 6185 6187
= 6091 184
= 6090 8
refl 6130
law 6191
subst 6190 5054 5034 5080 6192
refl 6131
law 6194
subst 6189 6130 6051 6193 6195
subst 6142 6171 6143 6188 6196
subst 6142 6143 6140 6170 6197
subst 6141 6131 6140 6198 6195
= 5812 184
refl 5836
law 6201
subst 6200 5835 6051 6065 6202
subst 6136 6171 6143 6188 6203
subst 6136 6143 6140 6170 6204
subst 6136 6140 6131 6199 6205
mp 6135 6139 6206
mp 6100 6134 6207
+ 329 5056
+ 6209 1
= 6210 5784
imp 6211 89
all 6212
imp 6213 89
= 6092 6209
imp 6215 89
all 6216
imp 6217 89
+ 1657 5795
= 6107 6219
imp 6220 89
all 6221
imp 6222 89
+ 6219 1
= 6224 5
imp 6225 89
all 6226
imp 6227 89
imp 6228 6111
imp 6223 6229
+ 112 6115
s 6231
+ 6232 1
= 6233 17
imp 6234 89
all 6235
imp 6236 89
= 6233 5
imp 6238 89
all 6239
imp 6240 89
imp 108 6241
imp 6237 6242
all 6243
+ 2816 5054
spec 125 6131 929
spec 6244 6245 6246
spec 6230 5808 6247
+ 5056 1
= 6249 5056
imp 6250 89
all 6251
imp 6252 89
= 7 329
imp 6254 89
all 6255
imp 6256 89
= 160 1657
imp 6258 89
all 6259
imp 6260 89
+ 5795 1
= 6262 5
imp 6263 89
all 6264
imp 6265 89
+ 1657 5
= 6107 6267
imp 6268 89
all 6269
imp 6270 89
imp 6266 6271
imp 6261 6272
= 496 634
imp 6274 89
all 6275
imp 6276 89
s 337
+ 6278 1
+ 634 5
= 6279 6280
imp 6281 89
all 6282
imp 6283 89
imp 108 6284
imp 6277 6285
all 6286
spec 759 1 929
spec 758 2816 6288
spec 6287 5054 6289
spec 6273 5054 6290
= 25 329
imp 6292 89
all 6293
imp 6294 89
= 160 112
imp 6296 89
all 6297
imp 6298 89
imp 121 177
imp 6299 6300
= 496 5
imp 6302 89
all 6303
imp 6304 89
imp 108 6305
imp 744 6306
all 6307
spec 125 184 929
spec 6308 5 6309
spec 6301 2816 6310
= 806 322
imp 6312 89
all 6313
imp 6314 89
spec 571 1 929
spec 570 5 6316
= 4383 322
imp 6318 89
all 6319
imp 6320 89
= 806 4382
imp 6322 89
all 6323
imp 6324 89
= 565 4388
imp 6326 89
all 6327
imp 6328 89
imp 4466 4643
imp 6329 6330
spec 4652 4482 4655
spec 6331 264 6332
= 5370 4104
imp 6334 89
all 6335
imp 6336 89
= 5628 5
imp 6338 89
all 6339
imp 6340 89
= 565 6
imp 6342 89
all 6343
imp 6344 89
imp 6341 6345
spec 166 265 929
spec 6346 772 6347
* 51 264
+ 6349 1
= 6350 4104
imp 6351 89
all 6352
imp 6353 89
= 5370 6349
imp 6355 89
all 6356
imp 6357 89
= 5628 5113
imp 6359 89
all 6360
imp 6361 89
+ 5113 1
= 6363 5
imp 6364 89
all 6365
imp 6366 89
imp 6367 6341
imp 6362 6368
= 5040 17
imp 6370 89
all 6371
imp 6372 89
= 5040 5
imp 6374 89
all 6375
imp 6376 89
imp 108 6377
imp 6373 6378
all 6379
* 51 265
spec 125 265 929
spec 6380 6381 6382
spec 6369 772 6383
= 265 6381
= 264 1
imp 6386 6341
spec 110 265 929
spec 6387 6381 6388
= 1 6349
spec 56 265 929
refl 6381
law 6392
subst 6390 6381 265 6391 6393
mp 6385 6389 6394
mp 6358 6384 6395
+ 4104 1
= 6397 4104
imp 6398 89
all 6399
imp 6400 89
= 6363 4116
imp 6402 89
all 6403
imp 6404 89
+ 4116 1
= 6406 5
imp 6407 89
all 6408
imp 6409 89
imp 6410 6367
imp 6405 6411
+ 5116 1
= 6413 17
imp 6414 89
all 6415
imp 6416 89
= 6413 5
imp 6418 89
all 6419
imp 6420 89
imp 108 6421
imp 6417 6422
all 6423
spec 125 6381 929
spec 6424 772 6425
spec 6412 772 6426
= 5370 264
imp 6428 89
all 6429
imp 6430 89
= 6363 3111
imp 6432 89
all 6433
imp 6434 89
imp 6341 6435
imp 1531 6436
* 51 17
+ 6438 1
= 6439 3093
imp 6440 89
all 6441
imp 6442 89
imp 108 6443
imp 1535 6444
all 6445
= 6439 148
imp 6447 89
all 6448
imp 6449 89
imp 108 6450
imp 768 6451
all 6452
all 6453
spec 157 51 929
spec 6454 127 6455
spec 6446 265 6456
spec 6437 265 6457
mp 764 6458 929
spec 92 265 929
mp 6431 6459 6460
mp 6354 6427 6461
= 772 772
imp 4279 6410
spec 110 772 929
spec 6464 772 6465
refl 772
law 6467
mp 6463 6466 6468
mp 6401 6462 6469
mp 6354 6396 6470
mp 6337 6348 6471
mp 6325 6333 6472
= 4482 264
spec 4488 264 4489
= 1 4105
subst 6476 773 4224 4331 4330
subst 4487 4224 773 6477 4529
subst 4487 773 264 4142 6478
mp 6474 6475 6479
mp 6321 6473 6480
mp 6315 6317 6481
mp 363 6311 6482
* 17 51
+ 6484 1
= 6485 329
imp 6486 89
all 6487
imp 6488 89
= 25 6484
imp 6490 89
all 6491
imp 6492 89
* 112 51
= 113 6494
imp 6495 89
all 6496
imp 6497 89
+ 6494 1
= 6499 5
imp 6500 89
all 6501
imp 6502 89
imp 6503 121
imp 6498 6504
imp 108 5317
imp 824 6506
all 6507
spec 125 5 929
spec 6508 5512 6509
spec 6505 2816 6510
= 5 5512
= 17 1
imp 6513 121
spec 110 5 929
spec 6514 5512 6515
= 1 6484
spec 53 5 929
refl 5512
law 6519
subst 6517 5512 5 6518 6520
mp 6512 6516 6521
mp 6493 6511 6522
= 775 329
imp 6524 89
all 6525
imp 6526 89
= 6499 1657
imp 6528 89
all 6529
imp 6530 89
= 2916 5
imp 6532 89
all 6533
imp 6534 89
imp 6535 6503
imp 6531 6536
* 127 51
+ 6538 1
= 6539 17
imp 6540 89
all 6541
imp 6542 89
= 6539 5
imp 6544 89
all 6545
imp 6546 89
imp 108 6547
imp 6543 6548
all 6549
spec 125 5512 929
spec 6550 2816 6551
spec 6537 2816 6552
= 25 17
imp 6554 89
all 6555
imp 6556 89
= 113 112
imp 6558 89
all 6559
imp 6560 89
= 6499 148
imp 6562 89
all 6563
imp 6564 89
imp 519 6565
imp 6561 6566
= 147 287
imp 6568 89
all 6569
imp 6570 89
imp 108 6571
imp 5985 6572
all 6573
all 5332
spec 157 5 929
spec 6575 5 6576
spec 6574 51 6577
spec 6567 17 6578
spec 92 5 929
mp 6557 6579 6580
mp 768 6581 929
mp 6489 6553 6582
= 2816 2816
= 329 1
imp 6585 6535
spec 110 2816 929
spec 6586 2816 6587
refl 2816
law 6589
mp 6584 6588 6590
mp 6527 6583 6591
mp 6489 6523 6592
mp 6295 6483 6593
mp 6257 6291 6594
spec 92 5054 929
mp 6253 6595 6596
mp 6218 6248 6597
= 6245 5808
= 6209 1
imp 6600 6228
spec 110 6245 929
spec 6601 5808 6602
+ 5034 2816
= 1 5784
+ 1 329
= 5784 6606
refl 5808
law 6608
subst 6607 5054 5034 5080 6609
subst 6605 5808 6604 6610 6609
+ 2816 5034
= 775 6606
spec 15 2816 929
spec 6613 5034 6614
= 6209 775
refl 6245
law 6617
subst 6616 5054 5034 5080 6618
subst 6600 6612 6604 6615 6619
subst 6600 6604 5808 6611 6620
mp 6599 6603 6621
mp 6214 6598 6622
mp 6096 6208 6623
mp 5817 6089 6624
mp 5793 5810 6625
= 5808 5755
= 5784 1
imp 6628 5805
spec 110 5808 929
spec 6629 5755 6630
= 1 5695
= 5695 1
* 1 781
+ 6634 5
* 6635 17
* 5 4722
+ 6637 17
* 6638 112
= 6639 1
* 6634 17
+ 6641 2816
* 6637 112
+ 6643 329
= 6644 6606
= 6643 1
* 1 4721
* 4722 112
* 5 6648
= 6649 59
= 6648 1
subst 6651 4713 4710 4720 4732
refl 6647
law 6653
subst 6650 4721 4710 6652 6654
* 6637 1
* 5 4723
= 6656 6657
spec 85 781 4293
spec 6658 17 6659
subst 6646 6647 5034 6655 6660
refl 6642
law 6662
subst 6645 6641 5034 6661 6663
* 6638 1
+ 6656 70
= 6665 6666
* 17 5717
+ 6668 5
* 6669 1
* 6668 1
+ 6671 59
= 6670 6672
all 6673
spec 80 6634 929
spec 6674 5 6675
spec 6667 17 6676
subst 6640 6642 6604 6664 6677
= 5695 4735
= 786 42
= 785 1
* 1 146
* 5 4714
= 6683 59
refl 6682
law 6685
subst 6684 146 781 4717 6686
* 992 17
spec 4292 17 4294
* 282 17
* 281 112
= 6691 4735
refl 6690
law 6693
subst 6692 282 992 4285 6694
= 1 6691
spec 4305 17 4311
subst 6696 6690 5733 6697 6694
subst 6681 6690 6688 6695 6698
subst 6681 6688 6682 6689 6699
subst 6681 6682 6634 6687 6700
refl 5734
law 6702
subst 6680 5733 6634 6701 6703
refl 5755
law 6705
subst 6679 5734 6635 6704 6706
subst 6633 6636 6604 6678 6707
subst 6632 5755 6604 6708 6706
subst 6628 6604 5755 6709 6610
mp 6627 6631 6710
mp 5789 6626 6711
mp 5699 5783 6712
mp 5699 5737 6713
intro 6714
intro 6715
intro 6716
intro 6717
intro 6718
gen 6719
gen 6720
gen 6721
gen 6722
gen 6723
mp 800 5691 6724
intro 6725
+ 386 17
+ 6727 1
= 6728 135
imp 6729 89
all 6730
imp 6731 89
= 750 6727
imp 6733 89
all 6734
imp 6735 89
+ 218 112
s 6737
+ 6738 1
+ 434 112
= 6739 6740
imp 6741 89
all 6742
imp 6743 89
+ 6740 1
= 6745 5
imp 6746 89
all 6747
imp 6748 89
= 6739 5
imp 6750 89
all 6751
imp 6752 89
imp 6749 6753
imp 6744 6754
+ 236 127
s 6756
+ 6757 1
= 6758 17
imp 6759 89
all 6760
imp 6761 89
= 6758 5
imp 6763 89
all 6764
imp 6765 89
imp 108 6766
imp 6762 6767
all 6768
+ 495 5
s 135
spec 125 6771 929
spec 6769 6770 6772
spec 6755 25 6773
= 6771 6770
= 749 1
imp 6776 6753
spec 110 6771 929
spec 6777 6770 6778
= 1 6727
s 128
= 387 6781
spec 11 112 929
spec 6782 5 6783
refl 6770
law 6785
subst 6780 6770 6771 6784 6786
mp 6775 6779 6787
mp 6736 6774 6788
= 435 127
imp 6790 89
all 6791
imp 6792 89
= 6745 224
imp 6794 89
all 6795
imp 6796 89
imp 121 6797
imp 6793 6798
+ 534 17
+ 6800 1
= 6801 242
imp 6802 89
all 6803
imp 6804 89
imp 108 6805
imp 539 6806
all 6807
= 592 112
imp 6809 89
all 6810
imp 6811 89
+ 591 17
+ 6813 1
= 6814 135
imp 6815 89
all 6816
imp 6817 89
imp 108 6818
imp 6812 6819
all 6820
all 6821
spec 144 495 929
spec 6822 17 6823
spec 6808 5 6824
spec 6799 1 6825
mp 391 6826 929
mp 108 6827 929
mp 6732 6789 6828
intro 6829
intro 6830
gen 6831
gen 6832
gen 6833
gen 6834
mp 760 6726 6835
intro 6836
= 25 112
imp 6838 89
all 6839
imp 6840 89
imp 6841 89
imp 121 89
imp 6843 1675
spec 562 5 929
spec 6844 17 6845
= 736 148
imp 6847 89
all 6848
imp 6849 89
spec 172 70 929
+ 69 1
= 6852 148
imp 6853 89
all 6854
imp 6855 89
= 398 319
imp 6857 89
all 6858
imp 6859 89
+ 319 1
= 6861 5
imp 6862 89
all 6863
imp 6864 89
= 398 5
imp 6866 89
all 6867
imp 6868 89
imp 6865 6869
imp 6860 6870
s 4714
+ 6872 1
= 6873 17
imp 6874 89
all 6875
imp 6876 89
= 6873 5
imp 6878 89
all 6879
imp 6880 89
imp 108 6881
imp 6877 6882
all 6883
s 70
spec 125 6885 929
spec 6884 59 6886
spec 6871 70 6887
mp 740 6888 929
= 113 127
imp 6890 89
all 6891
imp 6892 89
= 6861 287
imp 6894 89
all 6895
imp 6896 89
imp 108 6897
imp 6893 6898
= 128 218
imp 6900 89
all 6901
imp 6902 89
= 147 281
imp 6904 89
all 6905
imp 6906 89
imp 108 6907
imp 6903 6908
all 6909
spec 6575 17 6576
spec 6910 1 6911
spec 6899 1 6912
mp 6841 6913 929
spec 92 1 929
mp 92 6914 6915
mp 6856 6889 6916
mp 6850 6851 6917
intro 6918
mp 6842 6846 6919
intro 6920
gen 6921
gen 6922
gen 6923
mp 748 6837 6924
intro 6925
* 598 1298
s 6927
+ 6928 1
= 6929 710
imp 6930 89
all 6931
imp 6932 89
= 703 6928
imp 6934 89
all 6935
imp 6936 89
* 127 453
* 218 451
+ 6938 6939
* 597 961
* 668 963
+ 6941 6942
+ 6940 6943
s 6944
+ 6945 1
* 1436 1020
s 6947
= 6946 6948
imp 6949 89
all 6950
imp 6951 89
+ 6948 1
= 6953 5
imp 6954 89
all 6955
imp 6956 89
= 6946 5
imp 6958 89
all 6959
imp 6960 89
imp 6957 6961
imp 6952 6962
* 218 597
* 236 453
+ 6964 6965
* 668 1000
* 655 1002
+ 6967 6968
+ 6966 6969
s 6970
+ 6971 1
= 6972 17
imp 6973 89
all 6974
imp 6975 89
= 6972 5
imp 6977 89
all 6978
imp 6979 89
imp 108 6980
imp 6976 6981
all 6982
* 970 1337
s 6984
s 996
spec 125 6986 929
spec 6983 6985 6987
spec 6963 1026 6988
= 6986 6985
= 702 1
imp 6991 6961
spec 110 6986 929
spec 6992 6985 6993
s 2314
+ 597 1
* 6996 1298
s 6997
= 6995 6998
s 2320
+ 597 0
* 7001 1298
s 7002
= 7000 7003
s 2331
* 7001 2323
s 7006
= 7005 7007
s 2343
* 7001 2335
s 7010
= 7009 7011
s 2354
* 7001 2346
s 7014
= 7013 7015
s 2374
= 7017 1
+ 51 2362
+ 453 0
* 7020 2507
s 7021
* 7001 2358
s 7023
= 1 7024
= 7024 1
+ 2362 51
+ 1 2496
= 2498 7028
spec 15 2362 929
spec 7029 51 7030
s 2362
+ 2496 51
= 1 7033
= 7033 1
+ 2362 0
s 7036
+ 2496 0
s 7038
= 7039 184
add0 2362
law 7041
refl 7037
law 7043
subst 7040 7036 2362 7042 7044
addS 2362 0
law 7046
subst 7035 7037 7032 7045 7047
refl 7027
law 7049
subst 7034 7027 7032 7048 7050
= 7024 184
= 7023 1
* 1 2358
= 7023 7054
add0 453
law 7056
refl 7021
law 7058
subst 7055 7020 453 7057 7059
subst 7053 2508 2390 2530 7060
subst 7053 2390 2362 2442 7061
refl 7022
law 7063
subst 7052 7021 2362 7062 7064
subst 7026 7032 7027 7051 7065
subst 7026 7027 7019 7031 7066
subst 7025 7022 7019 7067 7064
= 7017 184
s 2369
refl 7070
law 7071
subst 7069 2369 2362 2490 7072
subst 7018 7032 7027 7051 7073
subst 7018 7027 7019 7031 7074
subst 7018 7019 7022 7068 7075
subst 7016 0 1 1116 7076
subst 7012 0 17 1097 7077
subst 7008 0 127 1078 7078
subst 7004 0 236 1060 7079
subst 6999 0 451 1046 7080
mp 6990 6994 7081
mp 6937 6989 7082
+ 946 1
= 7084 710
imp 7085 89
all 7086
imp 7087 89
= 6929 946
imp 7089 89
all 7090
imp 7091 89
= 6953 971
imp 7093 89
all 7094
imp 7095 89
+ 971 1
= 7097 5
imp 7098 89
all 7099
imp 7100 89
imp 7101 6957
imp 7096 7102
* 669 946
s 7104
+ 7105 1
= 7106 17
imp 7107 89
all 7108
imp 7109 89
= 7106 5
imp 7111 89
all 7112
imp 7113 89
imp 108 7114
imp 7110 7115
all 7116
spec 125 6985 929
spec 7117 1020 7118
spec 7103 1026 7119
= 69 0
* 453 2780
+ 1364 7122
* 597 2780
+ 51 7124
= 7123 7125
= 387 218
imp 7127 89
all 7128
imp 7129 89
+ 234 5
* 337 7131
* 1436 7132
s 7133
+ 7134 1
= 7135 971
imp 7136 89
all 7137
imp 7138 89
imp 1809 7139
imp 7130 7140
imp 3415 7141
imp 7126 7142
imp 2569 7143
imp 1584 7144
imp 7121 7145
imp 1646 7146
imp 1582 7147
* 597 338
+ 580 7149
* 668 338
+ 51 7151
= 7150 7152
* 220 18
* 669 7154
s 7155
+ 7156 1
= 7157 1323
imp 7158 89
all 7159
imp 7160 89
imp 939 7161
imp 439 7162
imp 3420 7163
imp 7153 7164
imp 263 7165
imp 574 7166
imp 320 7167
imp 426 7168
imp 1692 7169
all 7170
* 668 1364
+ 1360 7172
* 655 1364
+ 51 7174
= 7173 7175
* 579 18
* 1625 7177
s 7178
+ 7179 1
+ 668 112
* 577 7181
= 7180 7182
imp 7183 89
all 7184
imp 7185 89
imp 2706 7186
imp 1615 7187
imp 3428 7188
imp 7176 7189
imp 263 7190
imp 2672 7191
imp 1646 7192
imp 1586 7193
imp 1782 7194
all 7195
all 7196
* 655 580
+ 578 7198
* 657 580
+ 51 7200
= 7199 7201
* 1725 599
s 7203
+ 7204 1
= 7205 603
imp 7206 89
all 7207
imp 7208 89
imp 500 7209
imp 596 7210
imp 3382 7211
imp 7202 7212
imp 263 7213
imp 320 7214
imp 426 7215
imp 576 7216
imp 1874 7217
all 7218
all 7219
all 7220
* 236 127
= 7222 0
* 6756 6756
* 657 7224
+ 1359 7225
* 1458 7224
+ 51 7227
= 7226 7228
+ 338 3380
= 7230 3390
+ 234 218
* 7232 18
* 1820 7233
s 7234
+ 7235 1
* 970 220
= 7236 7237
imp 7238 89
all 7239
imp 7240 89
imp 500 7241
imp 1809 7242
imp 7231 7243
imp 7229 7244
imp 263 7245
imp 320 7246
imp 7223 7247
imp 1584 7248
imp 1948 7249
all 7250
all 7251
all 7252
all 7253
* 1458 580
+ 1395 7255
* 1715 580
+ 51 7257
= 7256 7258
+ 338 3389
* 1715 269
+ 51 7261
= 7260 7262
* 1907 599
s 7264
+ 7265 1
* 598 220
= 7266 7267
imp 7268 89
all 7269
imp 7270 89
imp 500 7271
imp 939 7272
imp 7263 7273
imp 7259 7274
imp 263 7275
imp 320 7276
imp 426 7277
imp 574 7278
imp 2033 7279
all 7280
all 7281
all 7282
all 7283
all 7284
= 2395 0
+ 597 236
* 7287 7287
+ 7288 7257
* 1810 580
+ 51 7290
= 7289 7291
+ 338 7261
* 1810 269
+ 51 7294
= 7293 7295
= 592 668
imp 7297 89
all 7298
imp 7299 89
* 1990 599
s 7301
+ 7302 1
+ 668 234
* 7304 220
= 7303 7305
imp 7306 89
all 7307
imp 7308 89
imp 500 7309
imp 7300 7310
imp 7296 7311
imp 7292 7312
imp 263 7313
imp 320 7314
imp 426 7315
imp 7286 7316
imp 2107 7317
all 7318
all 7319
all 7320
all 7321
all 7322
all 7323
+ 578 7290
* 1897 580
+ 51 7326
= 7325 7327
+ 338 7294
* 1897 269
+ 51 7330
= 7329 7331
* 2066 599
s 7333
+ 7334 1
= 7335 603
imp 7336 89
all 7337
imp 7338 89
imp 500 7339
imp 596 7340
imp 7332 7341
imp 7328 7342
imp 263 7343
imp 320 7344
imp 426 7345
imp 576 7346
imp 2180 7347
all 7348
all 7349
all 7350
all 7351
all 7352
all 7353
all 7354
* 1980 580
+ 51 7356
= 582 7357
* 1980 269
+ 51 7359
= 587 7360
+ 2056 453
* 7362 599
s 7363
+ 7364 1
= 7365 603
imp 7366 89
all 7367
imp 7368 89
imp 500 7369
imp 596 7370
imp 7361 7371
imp 7358 7372
imp 263 7373
imp 320 7374
imp 426 7375
imp 576 7376
imp 2229 7377
all 7378
all 7379
all 7380
all 7381
all 7382
all 7383
all 7384
all 7385
spec 625 453 929
spec 7386 451 7387
spec 7355 112 7388
spec 7324 17 7389
spec 7285 5 7390
spec 7254 1 7391
spec 7221 234 7392
spec 7197 236 7393
spec 7171 218 7394
spec 7148 127 7395
mp 574 7396 929
mp 320 7397 929
mp 263 7398 929
mp 576 7399 929
mp 426 7400 929
mp 590 7401 929
mp 585 7402 929
mp 500 7403 929
mp 596 7404 929
mp 7092 7120 7405
= 1020 1026
= 946 1
imp 7408 7101
spec 110 1020 929
spec 7409 1026 7410
= 946 1039
= 1054 1050
= 1072 1068
= 1091 1088
= 1110 1106
= 1 1123
subst 7417 1192 705 1279 1276
subst 1161 705 1192 7418 1177
subst 7416 0 1 1116 7419
subst 7415 0 17 1097 7420
subst 7414 0 127 1078 7421
subst 7413 0 236 1060 7422
subst 7412 0 451 1046 7423
mp 7407 7411 7424
mp 7088 7406 7425
mp 6933 7083 7426
intro 7427
mp 590 7428 3407
intro 7429
mp 585 7430 3440
intro 7431
mp 182 7432 2552
intro 7433
mp 945 7434 2565
intro 7435
mp 944 7436 2579
intro 7437
mp 943 7438 2593
intro 7439
mp 940 7440 2606
intro 7441
mp 439 7442 2620
intro 7443
mp 500 7444 2630
intro 7445
mp 596 7446 2776
intro 7447
mp 939 7448 3348
intro 7449
intro 7450
intro 7451
intro 7452
intro 7453
intro 7454
intro 7455
intro 7456
intro 7457
intro 7458
gen 7459
gen 7460
gen 7461
gen 7462
gen 7463
gen 7464
gen 7465
gen 7466
gen 7467
gen 7468
mp 734 6926 7469
intro 7470
imp 940 89
= 453 0
= 1497 453
imp 7474 89
all 7475
imp 7476 89
= 579 0
= 392 603
imp 7479 89
all 7480
imp 7481 89
= 602 51
imp 7483 89
all 7484
imp 7485 89
* 577 337
* 1436 7487
s 7488
+ 7489 1
= 7490 51
imp 7491 89
all 7492
imp 7493 89
= 7490 5
imp 7495 89
all 7496
imp 7497 89
imp 519 7498
imp 7494 7499
* 669 603
s 7501
+ 7502 1
= 7503 17
imp 7504 89
all 7505
imp 7506 89
= 7503 5
imp 7508 89
all 7509
imp 7510 89
imp 108 7511
imp 7507 7512
all 7513
* 579 8
* 970 7515
s 7516
spec 125 7517 929
spec 7514 51 7518
spec 7500 7487 7519
= 7517 51
= 601 1
imp 7522 7498
spec 110 7517 929
spec 7523 51 7524
* 598 2891
s 7526
= 7527 51
= 1 237
subst 7529 579 0 929 1574
* 0 18
* 598 7531
s 7532
= 7533 184
* 0 8
* 970 7535
= 7532 1
+ 451 453
* 7538 0
mul0 7538
law 7540
* 7538 7535
+ 453 597
* 7543 7531
* 7543 1
= 7544 7545
= 7531 1
* 0 13
spec 49 13 929
= 7531 48
refl 7535
law 7551
subst 7550 8 13 2887 7552
subst 7547 7548 0 7549 7553
refl 7542
law 7555
subst 7546 7535 0 7554 7556
* 1 7531
= 7532 7558
+ 1 597
= 6996 7560
spec 15 453 929
spec 7561 451 7562
refl 7536
law 7564
subst 7559 970 7538 7563 7565
subst 7537 7542 7539 7557 7566
subst 7537 7539 0 7541 7567
s 7536
refl 7569
law 7570
subst 7534 7536 0 7568 7571
subst 7528 0 579 7530 7572
mp 7521 7525 7573
mp 7486 7520 7574
+ 603 1
= 7576 603
imp 7577 89
all 7578
imp 7579 89
* 970 579
= 392 7581
imp 7582 89
all 7583
imp 7584 89
+ 7581 1
= 7586 5
imp 7587 89
all 7588
imp 7589 89
imp 7590 519
imp 7585 7591
spec 1506 7487 1508
spec 7592 7487 7593
= 392 220
imp 7595 89
all 7596
imp 7597 89
= 392 970
imp 7599 89
all 7600
imp 7601 89
* 970 5
= 392 7603
imp 7604 89
all 7605
imp 7606 89
imp 519 7607
imp 7602 7608
spec 526 577 929
spec 7609 337 7610
+ 453 5
= 392 7612
imp 7613 89
all 7614
imp 7615 89
imp 2587 7616
spec 559 234 929
spec 7617 236 7618
mp 596 7619 929
mp 1394 7611 7620
= 392 242
imp 7622 89
all 7623
imp 7624 89
imp 2559 7625
spec 559 112 929
spec 7626 17 7627
mp 500 7628 929
mp 7598 7621 7629
mp 7482 7594 7630
= 7487 7487
= 603 1
imp 7633 7590
spec 110 7487 929
spec 7634 7487 7635
refl 7487
law 7637
mp 7632 7636 7638
mp 7580 7631 7639
mp 7482 7575 7640
intro 7641
= 3287 597
imp 7643 89
all 7644
imp 7645 89
= 220 0
imp 7647 89
= 25 0
imp 7648 7649
imp 7646 7650
imp 3356 7651
imp 1647 7652
imp 1646 7653
imp 1582 7654
= 3299 668
imp 7656 89
all 7657
imp 7658 89
imp 7478 89
imp 7660 203
imp 7659 7661
imp 3364 7662
imp 263 7663
imp 426 7664
imp 1692 7665
all 7666
= 3312 655
imp 7668 89
all 7669
imp 7670 89
= 241 0
imp 7672 89
imp 7673 203
imp 7671 7674
imp 3373 7675
imp 263 7676
imp 1840 7677
imp 1782 7678
all 7679
all 7680
s 1458
+ 7682 1
= 7683 657
imp 7684 89
all 7685
imp 7686 89
imp 7687 542
imp 3382 7688
imp 263 7689
imp 320 7690
imp 1874 7691
all 7692
all 7693
all 7694
s 1715
+ 7696 1
= 7697 218
imp 7698 89
all 7699
imp 7700 89
imp 7701 542
imp 3391 7702
imp 263 7703
imp 320 7704
imp 2736 7705
all 7706
all 7707
all 7708
all 7709
spec 552 453 929
spec 7710 451 7711
spec 7695 112 7712
spec 7681 17 7713
spec 7667 5 7714
spec 7655 1 7715
mp 574 7716 929
mp 320 7717 929
mp 263 7718 929
mp 590 7719 929
mp 7477 7720 929
= 0 337
= 0 1
imp 7723 89
imp 519 7724
spec 180 0 929
spec 7725 337 7726
mp 7598 7727 7629
= 1 220
refl 337
law 7730
subst 7729 337 0 929 7731
mp 7722 7728 7732
intro 7733
mp 541 7721 7734
mp 203 7642 7735
intro 7736
= 577 0
imp 7738 89
= 464 0
imp 7740 89
= 1523 0
imp 7741 7742
imp 7646 7743
imp 3415 7744
imp 2569 7745
imp 1584 7746
imp 1582 7747
= 970 0
imp 7749 89
imp 7750 203
imp 7659 7751
imp 3420 7752
imp 263 7753
imp 574 7754
imp 1692 7755
all 7756
= 3425 0
imp 7758 89
imp 7759 203
imp 7671 7760
imp 3428 7761
imp 263 7762
imp 2672 7763
imp 1782 7764
all 7765
all 7766
spec 7695 234 7712
spec 7767 236 7768
spec 7757 218 7769
spec 7748 127 7770
mp 574 7771 929
mp 576 7772 929
mp 426 7773 929
mp 585 7774 929
mp 7477 7775 929
= 0 577
spec 7725 577 7726
mp 1394 7778 7620
= 1 464
refl 577
law 7781
subst 7780 577 0 929 7782
mp 7777 7779 7783
intro 7784
mp 7739 7776 7785
mp 7478 7737 7786
intro 7787
= 7 597
imp 7789 89
all 7790
imp 7791 89
= 1 597
refl 453
law 7794
subst 7793 453 0 929 7795
= 0 451
imp 7797 89
imp 7724 519
imp 97 7799
spec 201 0 929
spec 7800 451 7801
mp 1514 7802 1518
refl 0
law 7804
subst 182 0 451 929 7805
mp 940 929 7806
intro 7807
mp 7798 7803 7808
subst 7792 0 453 7796 7809
mp 7477 7788 7810
intro 7811
= 597 0
imp 183 7813
imp 2596 7814
spec 370 453 929
spec 7815 451 7816
mp 574 7817 929
mp 7472 7818 929
mp 7473 7812 7819
mp 607 929 7820
intro 7821
* 600 600
s 7823
+ 7824 1
* 603 603
= 7825 7826
imp 7827 89
all 7828
imp 7829 89
* 7488 7488
s 7831
+ 7832 1
= 7833 264
imp 7834 89
all 7835
imp 7836 89
imp 7837 7498
spec 571 7516 929
spec 7838 7487 7839
mp 7830 7840 929
intro 7841
* 7487 7487
* 7516 7516
+ 583 588
+ 51 7845
+ 7844 7846
= 7843 7847
s 7844
+ 7849 7845
= 7850 7843
spec 7828 7845 929
+ 1361 7124
+ 7824 7853
= 7854 1
= 1 7826
refl 7843
law 7857
subst 7856 7843 7847 929 7858
* 127 1587
* 127 7860
* 1 7861
* 1 7862
* 127 1700
* 127 7864
* 1 7865
* 1 7866
* 127 1693
* 127 7868
* 1 7869
* 1 7870
* 218 1587
* 127 7872
* 1 7873
* 1 7874
* 218 1700
* 127 7876
* 1 7877
* 1 7878
* 218 1693
* 127 7880
* 1 7881
* 1 7882
* 218 7872
* 1 7884
* 1 7885
* 218 7876
* 1 7887
* 1 7888
* 218 7880
* 1 7890
* 1 7891
* 1 453
* 1 7893
* 5 7861
* 1 7895
* 5 7865
* 1 7897
* 5 7869
* 1 7899
* 5 7873
* 1 7901
* 5 7877
* 1 7903
* 5 7881
* 1 7905
* 5 7884
* 1 7907
* 5 7887
* 1 7909
* 5 7890
* 1 7911
* 1 2405
* 5 7895
* 5 7897
* 5 7899
* 5 7901
* 5 7903
* 5 7905
* 5 7907
* 5 7909
* 5 7911
* 5 2405
* 127 6938
* 127 957
* 218 957
+ 7925 7926
+ 7925 7927
+ 7924 7928
+ 7923 7929
+ 7922 7930
+ 7921 7931
+ 7921 7932
+ 7920 7933
+ 7919 7934
+ 7919 7935
+ 7918 7936
+ 7918 7937
+ 7918 7938
+ 7918 7939
+ 7917 7940
+ 7917 7941
+ 7916 7942
+ 7915 7943
+ 7915 7944
+ 7914 7945
+ 7913 7946
+ 7913 7947
+ 7912 7948
+ 7912 7949
+ 7910 7950
+ 7910 7951
+ 7910 7952
+ 7910 7953
+ 7908 7954
+ 7908 7955
+ 7906 7956
+ 7906 7957
+ 7906 7958
+ 7906 7959
+ 7904 7960
+ 7904 7961
+ 7904 7962
+ 7904 7963
+ 7904 7964
+ 7904 7965
+ 7904 7966
+ 7904 7967
+ 7902 7968
+ 7902 7969
+ 7902 7970
+ 7902 7971
+ 7900 7972
+ 7900 7973
+ 7898 7974
+ 7898 7975
+ 7898 7976
+ 7898 7977
+ 7896 7978
+ 7896 7979
+ 7894 7980
+ 7892 7981
+ 7889 7982
+ 7889 7983
+ 7886 7984
+ 7883 7985
+ 7883 7986
+ 7879 7987
+ 7879 7988
+ 7879 7989
+ 7879 7990
+ 7875 7991
+ 7875 7992
+ 7871 7993
+ 7867 7994
+ 7867 7995
+ 7863 7996
+ 51 7997
+ 51 7853
+ 7823 7999
= 1 8000
= 8000 1
+ 7921 7922
+ 7921 8003
+ 7920 8004
+ 7919 8005
+ 7919 8006
+ 7918 8007
+ 7918 8008
+ 7918 8009
+ 7918 8010
+ 7917 8011
+ 7917 8012
+ 7916 8013
+ 7915 8014
+ 7915 8015
+ 7914 8016
+ 7912 8017
+ 7912 8018
+ 7910 8019
+ 7910 8020
+ 7910 8021
+ 7910 8022
+ 7908 8023
+ 7908 8024
+ 7906 8025
+ 7906 8026
+ 7906 8027
+ 7906 8028
+ 7904 8029
+ 7904 8030
+ 7904 8031
+ 7904 8032
+ 7904 8033
+ 7904 8034
+ 7904 8035
+ 7904 8036
+ 7902 8037
+ 7902 8038
+ 7902 8039
+ 7902 8040
+ 7900 8041
+ 7900 8042
+ 7898 8043
+ 7898 8044
+ 7898 8045
+ 7898 8046
+ 7896 8047
+ 7896 8048
+ 7892 8049
+ 7889 8050
+ 7889 8051
+ 7886 8052
+ 7883 8053
+ 7883 8054
+ 7879 8055
+ 7879 8056
+ 7879 8057
+ 7879 8058
+ 7875 8059
+ 7875 8060
+ 7871 8061
+ 7867 8062
+ 7867 8063
+ 7863 8064
+ 7913 7930
+ 7913 8066
+ 7894 8067
+ 51 8068
+ 8065 8069
* 218 1790
* 218 8071
* 5 8072
* 5 8073
* 218 1783
* 218 8075
* 5 8076
* 5 8077
* 236 1693
* 218 8079
* 5 8080
* 5 8081
* 236 1790
* 218 8083
* 5 8084
* 5 8085
* 236 1783
* 218 8087
* 5 8088
* 5 8089
* 236 8079
* 5 8091
* 5 8092
* 236 8083
* 5 8094
* 5 8095
* 236 8087
* 5 8097
* 5 8098
* 17 7890
* 5 8100
* 17 8072
* 5 8102
* 17 8076
* 5 8104
* 17 8080
* 5 8106
* 17 8084
* 5 8108
* 17 8088
* 5 8110
* 17 8091
* 5 8112
* 17 8094
* 5 8114
* 17 8097
* 5 8116
* 17 8100
* 17 8102
* 17 8104
* 17 8106
* 17 8108
* 17 8110
* 17 8112
* 17 8114
* 17 8116
+ 8125 8126
+ 8125 8127
+ 8124 8128
+ 8123 8129
+ 8123 8130
+ 8122 8131
+ 8122 8132
+ 8122 8133
+ 8122 8134
+ 8121 8135
+ 8121 8136
+ 8120 8137
+ 8119 8138
+ 8119 8139
+ 8118 8140
+ 8117 8141
+ 8117 8142
+ 8115 8143
+ 8115 8144
+ 8115 8145
+ 8115 8146
+ 8113 8147
+ 8113 8148
+ 8111 8149
+ 8111 8150
+ 8111 8151
+ 8111 8152
+ 8109 8153
+ 8109 8154
+ 8109 8155
+ 8109 8156
+ 8109 8157
+ 8109 8158
+ 8109 8159
+ 8109 8160
+ 8107 8161
+ 8107 8162
+ 8107 8163
+ 8107 8164
+ 8105 8165
+ 8105 8166
+ 8103 8167
+ 8103 8168
+ 8103 8169
+ 8103 8170
+ 8101 8171
+ 8101 8172
+ 8099 8173
+ 8096 8174
+ 8096 8175
+ 8093 8176
+ 8090 8177
+ 8090 8178
+ 8086 8179
+ 8086 8180
+ 8086 8181
+ 8086 8182
+ 8082 8183
+ 8082 8184
+ 8078 8185
+ 8074 8186
+ 8074 8187
+ 7922 8188
* 5 597
* 5 8190
* 5 2407
* 17 2407
* 218 6964
* 218 998
* 236 998
+ 8195 8196
+ 8195 8197
+ 8194 8198
+ 8193 8199
+ 8192 8200
+ 8192 8201
+ 8191 8202
+ 51 8203
+ 8189 8204
= 8205 1
+ 51 7996
+ 7863 8207
+ 7922 392
+ 7922 1
+ 51 8210
= 8209 8211
+ 8126 8
+ 8126 1
+ 5 8214
= 8213 8215
all 8216
spec 34 7863 929
spec 8217 51 8218
spec 8212 7996 8219
+ 8064 8069
+ 7863 8221
+ 8188 8204
+ 7922 8223
= 8224 8210
= 8223 1
+ 51 7995
+ 7867 8227
+ 8074 392
+ 8074 1
+ 51 8230
= 8229 8231
* 236 1882
* 236 8233
* 17 8234
* 17 8235
+ 8236 8
+ 8236 1
+ 5 8238
= 8237 8239
all 8240
spec 34 7867 929
spec 8241 51 8242
spec 8232 7995 8243
+ 8063 8069
+ 7867 8245
+ 8187 8204
+ 8074 8247
= 8248 8230
= 8247 1
+ 51 7994
+ 7867 8251
spec 8232 7994 8243
+ 8062 8069
+ 7867 8254
+ 8186 8204
+ 8074 8256
= 8257 8230
= 8256 1
+ 51 7993
+ 7871 8260
+ 8078 392
+ 8078 1
+ 51 8263
= 8262 8264
* 236 1875
* 236 8266
* 17 8267
* 17 8268
+ 8269 8
+ 8269 1
+ 5 8271
= 8270 8272
all 8273
spec 34 7871 929
spec 8274 51 8275
spec 8265 7993 8276
+ 8061 8069
+ 7871 8278
+ 8185 8204
+ 8078 8280
= 8281 8263
= 8280 1
+ 51 7992
+ 7875 8284
+ 8082 392
+ 8082 1
+ 51 8287
= 8286 8288
* 234 1783
* 236 8290
* 17 8291
* 17 8292
+ 8293 8
+ 8293 1
+ 5 8295
= 8294 8296
all 8297
spec 34 7875 929
spec 8298 51 8299
spec 8289 7992 8300
+ 8060 8069
+ 7875 8302
+ 8184 8204
+ 8082 8304
= 8305 8287
= 8304 1
+ 51 7991
+ 7875 8308
spec 8289 7991 8300
+ 8059 8069
+ 7875 8311
+ 8183 8204
+ 8082 8313
= 8314 8287
= 8313 1
+ 51 7990
+ 7879 8317
+ 8086 392
+ 8086 1
+ 51 8320
= 8319 8321
* 234 1882
* 236 8323
* 17 8324
* 17 8325
+ 8326 8
+ 8326 1
+ 5 8328
= 8327 8329
all 8330
spec 34 7879 929
spec 8331 51 8332
spec 8322 7990 8333
+ 8058 8069
+ 7879 8335
+ 8182 8204
+ 8086 8337
= 8338 8320
= 8337 1
+ 51 7989
+ 7879 8341
spec 8322 7989 8333
+ 8057 8069
+ 7879 8344
+ 8181 8204
+ 8086 8346
= 8347 8320
= 8346 1
+ 51 7988
+ 7879 8350
spec 8322 7988 8333
+ 8056 8069
+ 7879 8353
+ 8180 8204
+ 8086 8355
= 8356 8320
= 8355 1
+ 51 7987
+ 7879 8359
spec 8322 7987 8333
+ 8055 8069
+ 7879 8362
+ 8179 8204
+ 8086 8364
= 8365 8320
= 8364 1
+ 51 7986
+ 7883 8368
+ 8090 392
+ 8090 1
+ 51 8371
= 8370 8372
* 234 1875
* 236 8374
* 17 8375
* 17 8376
+ 8377 8
+ 8377 1
+ 5 8379
= 8378 8380
all 8381
spec 34 7883 929
spec 8382 51 8383
spec 8373 7986 8384
+ 8054 8069
+ 7883 8386
+ 8178 8204
+ 8090 8388
= 8389 8371
= 8388 1
+ 51 7985
+ 7883 8392
spec 8373 7985 8384
+ 8053 8069
+ 7883 8395
+ 8177 8204
+ 8090 8397
= 8398 8371
= 8397 1
+ 51 7984
+ 7886 8401
+ 8093 392
+ 8093 1
+ 51 8404
= 8403 8405
* 234 8290
* 17 8407
* 17 8408
+ 8409 8
+ 8409 1
+ 5 8411
= 8410 8412
all 8413
spec 34 7886 929
spec 8414 51 8415
spec 8406 7984 8416
+ 8052 8069
+ 7886 8418
+ 8176 8204
+ 8093 8420
= 8421 8404
= 8420 1
+ 51 7983
+ 7889 8424
+ 8096 392
+ 8096 1
+ 51 8427
= 8426 8428
* 234 8323
* 17 8430
* 17 8431
+ 8432 8
+ 8432 1
+ 5 8434
= 8433 8435
all 8436
spec 34 7889 929
spec 8437 51 8438
spec 8429 7983 8439
+ 8051 8069
+ 7889 8441
+ 8175 8204
+ 8096 8443
= 8444 8427
= 8443 1
+ 51 7982
+ 7889 8447
spec 8429 7982 8439
+ 8050 8069
+ 7889 8450
+ 8174 8204
+ 8096 8452
= 8453 8427
= 8452 1
+ 51 7981
+ 7892 8456
+ 8099 392
+ 8099 1
+ 51 8459
= 8458 8460
* 234 8374
* 17 8462
* 17 8463
+ 8464 8
+ 8464 1
+ 5 8466
= 8465 8467
all 8468
spec 34 7892 929
spec 8469 51 8470
spec 8461 7981 8471
+ 8049 8069
+ 7892 8473
+ 8173 8204
+ 8099 8475
= 8476 8459
= 8475 1
+ 7894 7979
+ 51 8479
+ 7896 8480
+ 8126 8200
+ 8125 8482
+ 8125 8483
+ 8124 8484
+ 8123 8485
+ 8123 8486
+ 8122 8487
+ 8122 8488
+ 8122 8489
+ 8122 8490
+ 8121 8491
+ 8121 8492
+ 8120 8493
+ 8119 8494
+ 8119 8495
+ 8118 8496
+ 8192 8497
+ 8192 8498
+ 8117 8499
+ 8117 8500
+ 8115 8501
+ 8115 8502
+ 8115 8503
+ 8115 8504
+ 8113 8505
+ 8113 8506
+ 8111 8507
+ 8111 8508
+ 8111 8509
+ 8111 8510
+ 8109 8511
+ 8109 8512
+ 8109 8513
+ 8109 8514
+ 8109 8515
+ 8109 8516
+ 8109 8517
+ 8109 8518
+ 8107 8519
+ 8107 8520
+ 8107 8521
+ 8107 8522
+ 8105 8523
+ 8105 8524
+ 8103 8525
+ 8103 8526
+ 8103 8527
+ 8103 8528
+ 8101 8529
+ 8191 8530
+ 51 8531
+ 8101 8532
= 8533 1
+ 7896 8479
+ 51 8535
+ 8101 8531
+ 51 8537
= 8538 392
+ 8191 1
+ 8101 8540
+ 8101 1
+ 8191 8542
= 8541 8543
* 112 8097
* 17 8545
+ 8546 8
+ 8546 1
+ 5 8548
= 8547 8549
all 8550
spec 34 7896 929
spec 8551 7894 8552
spec 8544 7979 8553
refl 8536
law 8555
subst 8539 8535 7981 8554 8556
+ 8101 392
+ 51 8542
= 8558 8559
spec 8551 51 8552
spec 8560 8479 8561
subst 8534 8536 8456 8557 8562
+ 8048 8069
+ 7896 8564
+ 8172 8204
+ 8101 8566
= 8567 8542
= 8566 1
+ 7894 7978
+ 51 8570
+ 7896 8571
+ 8191 8529
+ 51 8573
+ 8101 8574
= 8575 1
+ 7896 8570
+ 51 8577
+ 8101 8573
+ 51 8579
= 8580 392
spec 8544 7978 8553
refl 8578
law 8583
subst 8581 8577 8479 8582 8584
spec 8560 8570 8561
subst 8576 8578 8480 8585 8586
+ 8047 8069
+ 7896 8588
+ 8171 8204
+ 8101 8590
= 8591 8542
= 8590 1
+ 7894 7977
+ 51 8594
+ 7898 8595
+ 8191 8528
+ 51 8597
+ 8103 8598
= 8599 1
+ 7898 8594
+ 51 8601
+ 8103 8597
+ 51 8603
= 8604 392
+ 8103 8540
+ 8103 1
+ 8191 8607
= 8606 8608
* 112 8234
* 17 8610
+ 8611 8
+ 8611 1
+ 5 8613
= 8612 8614
all 8615
spec 34 7898 929
spec 8616 7894 8617
spec 8609 7977 8618
refl 8602
law 8620
subst 8605 8601 8570 8619 8621
+ 8103 392
+ 51 8607
= 8623 8624
spec 8616 51 8617
spec 8625 8594 8626
subst 8600 8602 8571 8622 8627
+ 8046 8069
+ 7898 8629
+ 8170 8204
+ 8103 8631
= 8632 8607
= 8631 1
+ 7894 7976
+ 51 8635
+ 7898 8636
+ 8191 8527
+ 51 8638
+ 8103 8639
= 8640 1
+ 7898 8635
+ 51 8642
+ 8103 8638
+ 51 8644
= 8645 392
spec 8609 7976 8618
refl 8643
law 8648
subst 8646 8642 8594 8647 8649
spec 8625 8635 8626
subst 8641 8643 8595 8650 8651
+ 8045 8069
+ 7898 8653
+ 8169 8204
+ 8103 8655
= 8656 8607
= 8655 1
+ 7894 7975
+ 51 8659
+ 7898 8660
+ 8191 8526
+ 51 8662
+ 8103 8663
= 8664 1
+ 7898 8659
+ 51 8666
+ 8103 8662
+ 51 8668
= 8669 392
spec 8609 7975 8618
refl 8667
law 8672
subst 8670 8666 8635 8671 8673
spec 8625 8659 8626
subst 8665 8667 8636 8674 8675
+ 8044 8069
+ 7898 8677
+ 8168 8204
+ 8103 8679
= 8680 8607
= 8679 1
+ 7894 7974
+ 51 8683
+ 7898 8684
+ 8191 8525
+ 51 8686
+ 8103 8687
= 8688 1
+ 7898 8683
+ 51 8690
+ 8103 8686
+ 51 8692
= 8693 392
spec 8609 7974 8618
refl 8691
law 8696
subst 8694 8690 8659 8695 8697
spec 8625 8683 8626
subst 8689 8691 8660 8698 8699
+ 8043 8069
+ 7898 8701
+ 8167 8204
+ 8103 8703
= 8704 8607
= 8703 1
+ 7894 7973
+ 51 8707
+ 7900 8708
+ 8191 8524
+ 51 8710
+ 8105 8711
= 8712 1
+ 7900 8707
+ 51 8714
+ 8105 8710
+ 51 8716
= 8717 392
+ 8105 8540
+ 8105 1
+ 8191 8720
= 8719 8721
* 112 8267
* 17 8723
+ 8724 8
+ 8724 1
+ 5 8726
= 8725 8727
all 8728
spec 34 7900 929
spec 8729 7894 8730
spec 8722 7973 8731
refl 8715
law 8733
subst 8718 8714 8683 8732 8734
+ 8105 392
+ 51 8720
= 8736 8737
spec 8729 51 8730
spec 8738 8707 8739
subst 8713 8715 8684 8735 8740
+ 8042 8069
+ 7900 8742
+ 8166 8204
+ 8105 8744
= 8745 8720
= 8744 1
+ 7894 7972
+ 51 8748
+ 7900 8749
+ 8191 8523
+ 51 8751
+ 8105 8752
= 8753 1
+ 7900 8748
+ 51 8755
+ 8105 8751
+ 51 8757
= 8758 392
spec 8722 7972 8731
refl 8756
law 8761
subst 8759 8755 8707 8760 8762
spec 8738 8748 8739
subst 8754 8756 8708 8763 8764
+ 8041 8069
+ 7900 8766
+ 8165 8204
+ 8105 8768
= 8769 8720
= 8768 1
+ 7894 7971
+ 51 8772
+ 7902 8773
+ 8191 8522
+ 51 8775
+ 8107 8776
= 8777 1
+ 7902 8772
+ 51 8779
+ 8107 8775
+ 51 8781
= 8782 392
+ 8107 8540
+ 8107 1
+ 8191 8785
= 8784 8786
* 112 8291
* 17 8788
+ 8789 8
+ 8789 1
+ 5 8791
= 8790 8792
all 8793
spec 34 7902 929
spec 8794 7894 8795
spec 8787 7971 8796
refl 8780
law 8798
subst 8783 8779 8748 8797 8799
+ 8107 392
+ 51 8785
= 8801 8802
spec 8794 51 8795
spec 8803 8772 8804
subst 8778 8780 8749 8800 8805
+ 8040 8069
+ 7902 8807
+ 8164 8204
+ 8107 8809
= 8810 8785
= 8809 1
+ 7894 7970
+ 51 8813
+ 7902 8814
+ 8191 8521
+ 51 8816
+ 8107 8817
= 8818 1
+ 7902 8813
+ 51 8820
+ 8107 8816
+ 51 8822
= 8823 392
spec 8787 7970 8796
refl 8821
law 8826
subst 8824 8820 8772 8825 8827
spec 8803 8813 8804
subst 8819 8821 8773 8828 8829
+ 8039 8069
+ 7902 8831
+ 8163 8204
+ 8107 8833
= 8834 8785
= 8833 1
+ 7894 7969
+ 51 8837
+ 7902 8838
+ 8191 8520
+ 51 8840
+ 8107 8841
= 8842 1
+ 7902 8837
+ 51 8844
+ 8107 8840
+ 51 8846
= 8847 392
spec 8787 7969 8796
refl 8845
law 8850
subst 8848 8844 8813 8849 8851
spec 8803 8837 8804
subst 8843 8845 8814 8852 8853
+ 8038 8069
+ 7902 8855
+ 8162 8204
+ 8107 8857
= 8858 8785
= 8857 1
+ 7894 7968
+ 51 8861
+ 7902 8862
+ 8191 8519
+ 51 8864
+ 8107 8865
= 8866 1
+ 7902 8861
+ 51 8868
+ 8107 8864
+ 51 8870
= 8871 392
spec 8787 7968 8796
refl 8869
law 8874
subst 8872 8868 8837 8873 8875
spec 8803 8861 8804
subst 8867 8869 8838 8876 8877
+ 8037 8069
+ 7902 8879
+ 8161 8204
+ 8107 8881
= 8882 8785
= 8881 1
+ 7894 7967
+ 51 8885
+ 7904 8886
+ 8191 8518
+ 51 8888
+ 8109 8889
= 8890 1
+ 7904 8885
+ 51 8892
+ 8109 8888
+ 51 8894
= 8895 392
+ 8109 8540
+ 8109 1
+ 8191 8898
= 8897 8899
* 112 8324
* 17 8901
+ 8902 8
+ 8902 1
+ 5 8904
= 8903 8905
all 8906
spec 34 7904 929
spec 8907 7894 8908
spec 8900 7967 8909
refl 8893
law 8911
subst 8896 8892 8861 8910 8912
+ 8109 392
+ 51 8898
= 8914 8915
spec 8907 51 8908
spec 8916 8885 8917
subst 8891 8893 8862 8913 8918
+ 8036 8069
+ 7904 8920
+ 8160 8204
+ 8109 8922
= 8923 8898
= 8922 1
+ 7894 7966
+ 51 8926
+ 7904 8927
+ 8191 8517
+ 51 8929
+ 8109 8930
= 8931 1
+ 7904 8926
+ 51 8933
+ 8109 8929
+ 51 8935
= 8936 392
spec 8900 7966 8909
refl 8934
law 8939
subst 8937 8933 8885 8938 8940
spec 8916 8926 8917
subst 8932 8934 8886 8941 8942
+ 8035 8069
+ 7904 8944
+ 8159 8204
+ 8109 8946
= 8947 8898
= 8946 1
+ 7894 7965
+ 51 8950
+ 7904 8951
+ 8191 8516
+ 51 8953
+ 8109 8954
= 8955 1
+ 7904 8950
+ 51 8957
+ 8109 8953
+ 51 8959
= 8960 392
spec 8900 7965 8909
refl 8958
law 8963
subst 8961 8957 8926 8962 8964
spec 8916 8950 8917
subst 8956 8958 8927 8965 8966
+ 8034 8069
+ 7904 8968
+ 8158 8204
+ 8109 8970
= 8971 8898
= 8970 1
+ 7894 7964
+ 51 8974
+ 7904 8975
+ 8191 8515
+ 51 8977
+ 8109 8978
= 8979 1
+ 7904 8974
+ 51 8981
+ 8109 8977
+ 51 8983
= 8984 392
spec 8900 7964 8909
refl 8982
law 8987
subst 8985 8981 8950 8986 8988
spec 8916 8974 8917
subst 8980 8982 8951 8989 8990
+ 8033 8069
+ 7904 8992
+ 8157 8204
+ 8109 8994
= 8995 8898
= 8994 1
+ 7894 7963
+ 51 8998
+ 7904 8999
+ 8191 8514
+ 51 9001
+ 8109 9002
= 9003 1
+ 7904 8998
+ 51 9005
+ 8109 9001
+ 51 9007
= 9008 392
spec 8900 7963 8909
refl 9006
law 9011
subst 9009 9005 8974 9010 9012
spec 8916 8998 8917
subst 9004 9006 8975 9013 9014
+ 8032 8069
+ 7904 9016
+ 8156 8204
+ 8109 9018
= 9019 8898
= 9018 1
+ 7894 7962
+ 51 9022
+ 7904 9023
+ 8191 8513
+ 51 9025
+ 8109 9026
= 9027 1
+ 7904 9022
+ 51 9029
+ 8109 9025
+ 51 9031
= 9032 392
spec 8900 7962 8909
refl 9030
law 9035
subst 9033 9029 8998 9034 9036
spec 8916 9022 8917
subst 9028 9030 8999 9037 9038
+ 8031 8069
+ 7904 9040
+ 8155 8204
+ 8109 9042
= 9043 8898
= 9042 1
+ 7894 7961
+ 51 9046
+ 7904 9047
+ 8191 8512
+ 51 9049
+ 8109 9050
= 9051 1
+ 7904 9046
+ 51 9053
+ 8109 9049
+ 51 9055
= 9056 392
spec 8900 7961 8909
refl 9054
law 9059
subst 9057 9053 9022 9058 9060
spec 8916 9046 8917
subst 9052 9054 9023 9061 9062
+ 8030 8069
+ 7904 9064
+ 8154 8204
+ 8109 9066
= 9067 8898
= 9066 1
+ 7894 7960
+ 51 9070
+ 7904 9071
+ 8191 8511
+ 51 9073
+ 8109 9074
= 9075 1
+ 7904 9070
+ 51 9077
+ 8109 9073
+ 51 9079
= 9080 392
spec 8900 7960 8909
refl 9078
law 9083
subst 9081 9077 9046 9082 9084
spec 8916 9070 8917
subst 9076 9078 9047 9085 9086
+ 8029 8069
+ 7904 9088
+ 8153 8204
+ 8109 9090
= 9091 8898
= 9090 1
+ 7894 7959
+ 51 9094
+ 7906 9095
+ 8191 8510
+ 51 9097
+ 8111 9098
= 9099 1
+ 7906 9094
+ 51 9101
+ 8111 9097
+ 51 9103
= 9104 392
+ 8111 8540
+ 8111 1
+ 8191 9107
= 9106 9108
* 112 8375
* 17 9110
+ 9111 8
+ 9111 1
+ 5 9113
= 9112 9114
all 9115
spec 34 7906 929
spec 9116 7894 9117
spec 9109 7959 9118
refl 9102
law 9120
subst 9105 9101 9070 9119 9121
+ 8111 392
+ 51 9107
= 9123 9124
spec 9116 51 9117
spec 9125 9094 9126
subst 9100 9102 9071 9122 9127
+ 8028 8069
+ 7906 9129
+ 8152 8204
+ 8111 9131
= 9132 9107
= 9131 1
+ 7894 7958
+ 51 9135
+ 7906 9136
+ 8191 8509
+ 51 9138
+ 8111 9139
= 9140 1
+ 7906 9135
+ 51 9142
+ 8111 9138
+ 51 9144
= 9145 392
spec 9109 7958 9118
refl 9143
law 9148
subst 9146 9142 9094 9147 9149
spec 9125 9135 9126
subst 9141 9143 9095 9150 9151
+ 8027 8069
+ 7906 9153
+ 8151 8204
+ 8111 9155
= 9156 9107
= 9155 1
+ 7894 7957
+ 51 9159
+ 7906 9160
+ 8191 8508
+ 51 9162
+ 8111 9163
= 9164 1
+ 7906 9159
+ 51 9166
+ 8111 9162
+ 51 9168
= 9169 392
spec 9109 7957 9118
refl 9167
law 9172
subst 9170 9166 9135 9171 9173
spec 9125 9159 9126
subst 9165 9167 9136 9174 9175
+ 8026 8069
+ 7906 9177
+ 8150 8204
+ 8111 9179
= 9180 9107
= 9179 1
+ 7894 7956
+ 51 9183
+ 7906 9184
+ 8191 8507
+ 51 9186
+ 8111 9187
= 9188 1
+ 7906 9183
+ 51 9190
+ 8111 9186
+ 51 9192
= 9193 392
spec 9109 7956 9118
refl 9191
law 9196
subst 9194 9190 9159 9195 9197
spec 9125 9183 9126
subst 9189 9191 9160 9198 9199
+ 8025 8069
+ 7906 9201
+ 8149 8204
+ 8111 9203
= 9204 9107
= 9203 1
+ 7894 7955
+ 51 9207
+ 7908 9208
+ 8191 8506
+ 51 9210
+ 8113 9211
= 9212 1
+ 7908 9207
+ 51 9214
+ 8113 9210
+ 51 9216
= 9217 392
+ 8113 8540
+ 8113 1
+ 8191 9220
= 9219 9221
* 112 8407
* 17 9223
+ 9224 8
+ 9224 1
+ 5 9226
= 9225 9227
all 9228
spec 34 7908 929
spec 9229 7894 9230
spec 9222 7955 9231
refl 9215
law 9233
subst 9218 9214 9183 9232 9234
+ 8113 392
+ 51 9220
= 9236 9237
spec 9229 51 9230
spec 9238 9207 9239
subst 9213 9215 9184 9235 9240
+ 8024 8069
+ 7908 9242
+ 8148 8204
+ 8113 9244
= 9245 9220
= 9244 1
+ 7894 7954
+ 51 9248
+ 7908 9249
+ 8191 8505
+ 51 9251
+ 8113 9252
= 9253 1
+ 7908 9248
+ 51 9255
+ 8113 9251
+ 51 9257
= 9258 392
spec 9222 7954 9231
refl 9256
law 9261
subst 9259 9255 9207 9260 9262
spec 9238 9248 9239
subst 9254 9256 9208 9263 9264
+ 8023 8069
+ 7908 9266
+ 8147 8204
+ 8113 9268
= 9269 9220
= 9268 1
+ 7894 7953
+ 51 9272
+ 7910 9273
+ 8191 8504
+ 51 9275
+ 8115 9276
= 9277 1
+ 7910 9272
+ 51 9279
+ 8115 9275
+ 51 9281
= 9282 392
+ 8115 8540
+ 8115 1
+ 8191 9285
= 9284 9286
* 112 8430
* 17 9288
+ 9289 8
+ 9289 1
+ 5 9291
= 9290 9292
all 9293
spec 34 7910 929
spec 9294 7894 9295
spec 9287 7953 9296
refl 9280
law 9298
subst 9283 9279 9248 9297 9299
+ 8115 392
+ 51 9285
= 9301 9302
spec 9294 51 9295
spec 9303 9272 9304
subst 9278 9280 9249 9300 9305
+ 8022 8069
+ 7910 9307
+ 8146 8204
+ 8115 9309
= 9310 9285
= 9309 1
+ 7894 7952
+ 51 9313
+ 7910 9314
+ 8191 8503
+ 51 9316
+ 8115 9317
= 9318 1
+ 7910 9313
+ 51 9320
+ 8115 9316
+ 51 9322
= 9323 392
spec 9287 7952 9296
refl 9321
law 9326
subst 9324 9320 9272 9325 9327
spec 9303 9313 9304
subst 9319 9321 9273 9328 9329
+ 8021 8069
+ 7910 9331
+ 8145 8204
+ 8115 9333
= 9334 9285
= 9333 1
+ 7894 7951
+ 51 9337
+ 7910 9338
+ 8191 8502
+ 51 9340
+ 8115 9341
= 9342 1
+ 7910 9337
+ 51 9344
+ 8115 9340
+ 51 9346
= 9347 392
spec 9287 7951 9296
refl 9345
law 9350
subst 9348 9344 9313 9349 9351
spec 9303 9337 9304
subst 9343 9345 9314 9352 9353
+ 8020 8069
+ 7910 9355
+ 8144 8204
+ 8115 9357
= 9358 9285
= 9357 1
+ 7894 7950
+ 51 9361
+ 7910 9362
+ 8191 8501
+ 51 9364
+ 8115 9365
= 9366 1
+ 7910 9361
+ 51 9368
+ 8115 9364
+ 51 9370
= 9371 392
spec 9287 7950 9296
refl 9369
law 9374
subst 9372 9368 9337 9373 9375
spec 9303 9361 9304
subst 9367 9369 9338 9376 9377
+ 8019 8069
+ 7910 9379
+ 8143 8204
+ 8115 9381
= 9382 9285
= 9381 1
+ 7894 7949
+ 51 9385
+ 7912 9386
+ 8191 8500
+ 51 9388
+ 8117 9389
= 9390 1
+ 7912 9385
+ 51 9392
+ 8117 9388
+ 51 9394
= 9395 392
+ 8117 8540
+ 8117 1
+ 8191 9398
= 9397 9399
* 112 8462
* 17 9401
+ 9402 8
+ 9402 1
+ 5 9404
= 9403 9405
all 9406
spec 34 7912 929
spec 9407 7894 9408
spec 9400 7949 9409
refl 9393
law 9411
subst 9396 9392 9361 9410 9412
+ 8117 392
+ 51 9398
= 9414 9415
spec 9407 51 9408
spec 9416 9385 9417
subst 9391 9393 9362 9413 9418
+ 8018 8069
+ 7912 9420
+ 8142 8204
+ 8117 9422
= 9423 9398
= 9422 1
+ 7894 7948
+ 51 9426
+ 7912 9427
+ 8191 8499
+ 51 9429
+ 8117 9430
= 9431 1
+ 7912 9426
+ 51 9433
+ 8117 9429
+ 51 9435
= 9436 392
spec 9400 7948 9409
refl 9434
law 9439
subst 9437 9433 9385 9438 9440
spec 9416 9426 9417
subst 9432 9434 9386 9441 9442
+ 8017 8069
+ 7912 9444
+ 8141 8204
+ 8117 9446
= 9447 9398
= 9446 1
+ 7913 7945
+ 7913 9450
+ 7894 9451
+ 51 9452
+ 7914 9453
+ 8192 8496
+ 8192 9455
+ 8191 9456
+ 51 9457
+ 8118 9458
= 9459 1
+ 7914 9452
+ 51 9461
+ 8118 9457
+ 51 9463
= 9464 392
= 9463 1
+ 7914 9451
+ 7894 9467
+ 8118 9456
+ 8191 9469
= 9470 8540
= 9469 1
+ 7914 9450
+ 7913 9473
+ 8118 9455
+ 8192 9475
+ 8192 1
= 9476 9477
+ 8118 9477
+ 8118 1
+ 8192 9480
= 9479 9481
* 112 8545
+ 9483 8
+ 9483 1
+ 5 9485
= 9484 9486
all 9487
spec 34 7914 929
spec 9488 7913 9489
spec 9482 7945 9490
refl 9474
law 9492
subst 9478 9473 7947 9491 9493
spec 9482 9450 9490
subst 9472 9474 7948 9494 9495
refl 9468
law 9497
subst 9471 9467 7948 9496 9498
+ 8118 8540
+ 8191 9480
= 9500 9501
spec 9488 7894 9489
spec 9502 9451 9503
subst 9466 9468 9426 9499 9504
refl 9462
law 9506
subst 9465 9461 9426 9505 9507
+ 8118 392
+ 51 9480
= 9509 9510
spec 9488 51 9489
spec 9511 9452 9512
subst 9460 9462 9427 9508 9513
+ 8016 8069
+ 7914 9515
+ 8140 8204
+ 8118 9517
= 9518 9480
= 9517 1
+ 7913 7944
+ 7913 9521
+ 7894 9522
+ 51 9523
+ 7915 9524
+ 8192 8495
+ 8192 9526
+ 8191 9527
+ 51 9528
+ 8119 9529
= 9530 1
+ 7915 9523
+ 51 9532
+ 8119 9528
+ 51 9534
= 9535 392
= 9534 1
+ 7915 9522
+ 7894 9538
+ 8119 9527
+ 8191 9540
= 9541 8540
= 9540 1
+ 7915 9521
+ 7913 9544
+ 8119 9526
+ 8192 9546
= 9547 9477
+ 8119 9477
+ 8119 1
+ 8192 9550
= 9549 9551
* 112 8610
+ 9553 8
+ 9553 1
+ 5 9555
= 9554 9556
all 9557
spec 34 7915 929
spec 9558 7913 9559
spec 9552 7944 9560
refl 9545
law 9562
subst 9548 9544 9450 9561 9563
spec 9552 9521 9560
subst 9543 9545 9451 9564 9565
refl 9539
law 9567
subst 9542 9538 9451 9566 9568
+ 8119 8540
+ 8191 9550
= 9570 9571
spec 9558 7894 9559
spec 9572 9522 9573
subst 9537 9539 9452 9569 9574
refl 9533
law 9576
subst 9536 9532 9452 9575 9577
+ 8119 392
+ 51 9550
= 9579 9580
spec 9558 51 9559
spec 9581 9523 9582
subst 9531 9533 9453 9578 9583
+ 8015 8069
+ 7915 9585
+ 8139 8204
+ 8119 9587
= 9588 9550
= 9587 1
+ 7913 7943
+ 7913 9591
+ 7894 9592
+ 51 9593
+ 7915 9594
+ 8192 8494
+ 8192 9596
+ 8191 9597
+ 51 9598
+ 8119 9599
= 9600 1
+ 7915 9593
+ 51 9602
+ 8119 9598
+ 51 9604
= 9605 392
= 9604 1
+ 7915 9592
+ 7894 9608
+ 8119 9597
+ 8191 9610
= 9611 8540
= 9610 1
+ 7915 9591
+ 7913 9614
+ 8119 9596
+ 8192 9616
= 9617 9477
spec 9552 7943 9560
refl 9615
law 9620
subst 9618 9614 9521 9619 9621
spec 9552 9591 9560
subst 9613 9615 9522 9622 9623
refl 9609
law 9625
subst 9612 9608 9522 9624 9626
spec 9572 9592 9573
subst 9607 9609 9523 9627 9628
refl 9603
law 9630
subst 9606 9602 9523 9629 9631
spec 9581 9593 9582
subst 9601 9603 9524 9632 9633
+ 8014 8069
+ 7915 9635
+ 8138 8204
+ 8119 9637
= 9638 9550
= 9637 1
+ 7913 7942
+ 7913 9641
+ 7894 9642
+ 51 9643
+ 7916 9644
+ 8192 8493
+ 8192 9646
+ 8191 9647
+ 51 9648
+ 8120 9649
= 9650 1
+ 7916 9643
+ 51 9652
+ 8120 9648
+ 51 9654
= 9655 392
= 9654 1
+ 7916 9642
+ 7894 9658
+ 8120 9647
+ 8191 9660
= 9661 8540
= 9660 1
+ 7916 9641
+ 7913 9664
+ 8120 9646
+ 8192 9666
= 9667 9477
+ 8120 9477
+ 8120 1
+ 8192 9670
= 9669 9671
* 112 8723
+ 9673 8
+ 9673 1
+ 5 9675
= 9674 9676
all 9677
spec 34 7916 929
spec 9678 7913 9679
spec 9672 7942 9680
refl 9665
law 9682
subst 9668 9664 9591 9681 9683
spec 9672 9641 9680
subst 9663 9665 9592 9684 9685
refl 9659
law 9687
subst 9662 9658 9592 9686 9688
+ 8120 8540
+ 8191 9670
= 9690 9691
spec 9678 7894 9679
spec 9692 9642 9693
subst 9657 9659 9593 9689 9694
refl 9653
law 9696
subst 9656 9652 9593 9695 9697
+ 8120 392
+ 51 9670
= 9699 9700
spec 9678 51 9679
spec 9701 9643 9702
subst 9651 9653 9594 9698 9703
+ 8013 8069
+ 7916 9705
+ 8137 8204
+ 8120 9707
= 9708 9670
= 9707 1
+ 7913 7941
+ 7913 9711
+ 7894 9712
+ 51 9713
+ 7917 9714
+ 8192 8492
+ 8192 9716
+ 8191 9717
+ 51 9718
+ 8121 9719
= 9720 1
+ 7917 9713
+ 51 9722
+ 8121 9718
+ 51 9724
= 9725 392
= 9724 1
+ 7917 9712
+ 7894 9728
+ 8121 9717
+ 8191 9730
= 9731 8540
= 9730 1
+ 7917 9711
+ 7913 9734
+ 8121 9716
+ 8192 9736
= 9737 9477
+ 8121 9477
+ 8121 1
+ 8192 9740
= 9739 9741
* 112 8788
+ 9743 8
+ 9743 1
+ 5 9745
= 9744 9746
all 9747
spec 34 7917 929
spec 9748 7913 9749
spec 9742 7941 9750
refl 9735
law 9752
subst 9738 9734 9641 9751 9753
spec 9742 9711 9750
subst 9733 9735 9642 9754 9755
refl 9729
law 9757
subst 9732 9728 9642 9756 9758
+ 8121 8540
+ 8191 9740
= 9760 9761
spec 9748 7894 9749
spec 9762 9712 9763
subst 9727 9729 9643 9759 9764
refl 9723
law 9766
subst 9726 9722 9643 9765 9767
+ 8121 392
+ 51 9740
= 9769 9770
spec 9748 51 9749
spec 9771 9713 9772
subst 9721 9723 9644 9768 9773
+ 8012 8069
+ 7917 9775
+ 8136 8204
+ 8121 9777
= 9778 9740
= 9777 1
+ 7913 7940
+ 7913 9781
+ 7894 9782
+ 51 9783
+ 7917 9784
+ 8192 8491
+ 8192 9786
+ 8191 9787
+ 51 9788
+ 8121 9789
= 9790 1
+ 7917 9783
+ 51 9792
+ 8121 9788
+ 51 9794
= 9795 392
= 9794 1
+ 7917 9782
+ 7894 9798
+ 8121 9787
+ 8191 9800
= 9801 8540
= 9800 1
+ 7917 9781
+ 7913 9804
+ 8121 9786
+ 8192 9806
= 9807 9477
spec 9742 7940 9750
refl 9805
law 9810
subst 9808 9804 9711 9809 9811
spec 9742 9781 9750
subst 9803 9805 9712 9812 9813
refl 9799
law 9815
subst 9802 9798 9712 9814 9816
spec 9762 9782 9763
subst 9797 9799 9713 9817 9818
refl 9793
law 9820
subst 9796 9792 9713 9819 9821
spec 9771 9783 9772
subst 9791 9793 9714 9822 9823
+ 8011 8069
+ 7917 9825
+ 8135 8204
+ 8121 9827
= 9828 9740
= 9827 1
+ 7913 7939
+ 7913 9831
+ 7894 9832
+ 51 9833
+ 7918 9834
+ 8192 8490
+ 8192 9836
+ 8191 9837
+ 51 9838
+ 8122 9839
= 9840 1
+ 7918 9833
+ 51 9842
+ 8122 9838
+ 51 9844
= 9845 392
= 9844 1
+ 7918 9832
+ 7894 9848
+ 8122 9837
+ 8191 9850
= 9851 8540
= 9850 1
+ 7918 9831
+ 7913 9854
+ 8122 9836
+ 8192 9856
= 9857 9477
+ 8122 9477
+ 8122 1
+ 8192 9860
= 9859 9861
* 112 8901
+ 9863 8
+ 9863 1
+ 5 9865
= 9864 9866
all 9867
spec 34 7918 929
spec 9868 7913 9869
spec 9862 7939 9870
refl 9855
law 9872
subst 9858 9854 9781 9871 9873
spec 9862 9831 9870
subst 9853 9855 9782 9874 9875
refl 9849
law 9877
subst 9852 9848 9782 9876 9878
+ 8122 8540
+ 8191 9860
= 9880 9881
spec 9868 7894 9869
spec 9882 9832 9883
subst 9847 9849 9783 9879 9884
refl 9843
law 9886
subst 9846 9842 9783 9885 9887
+ 8122 392
+ 51 9860
= 9889 9890
spec 9868 51 9869
spec 9891 9833 9892
subst 9841 9843 9784 9888 9893
+ 8010 8069
+ 7918 9895
+ 8134 8204
+ 8122 9897
= 9898 9860
= 9897 1
+ 7913 7938
+ 7913 9901
+ 7894 9902
+ 51 9903
+ 7918 9904
+ 8192 8489
+ 8192 9906
+ 8191 9907
+ 51 9908
+ 8122 9909
= 9910 1
+ 7918 9903
+ 51 9912
+ 8122 9908
+ 51 9914
= 9915 392
= 9914 1
+ 7918 9902
+ 7894 9918
+ 8122 9907
+ 8191 9920
= 9921 8540
= 9920 1
+ 7918 9901
+ 7913 9924
+ 8122 9906
+ 8192 9926
= 9927 9477
spec 9862 7938 9870
refl 9925
law 9930
subst 9928 9924 9831 9929 9931
spec 9862 9901 9870
subst 9923 9925 9832 9932 9933
refl 9919
law 9935
subst 9922 9918 9832 9934 9936
spec 9882 9902 9883
subst 9917 9919 9833 9937 9938
refl 9913
law 9940
subst 9916 9912 9833 9939 9941
spec 9891 9903 9892
subst 9911 9913 9834 9942 9943
+ 8009 8069
+ 7918 9945
+ 8133 8204
+ 8122 9947
= 9948 9860
= 9947 1
+ 7913 7937
+ 7913 9951
+ 7894 9952
+ 51 9953
+ 7918 9954
+ 8192 8488
+ 8192 9956
+ 8191 9957
+ 51 9958
+ 8122 9959
= 9960 1
+ 7918 9953
+ 51 9962
+ 8122 9958
+ 51 9964
= 9965 392
= 9964 1
+ 7918 9952
+ 7894 9968
+ 8122 9957
+ 8191 9970
= 9971 8540
= 9970 1
+ 7918 9951
+ 7913 9974
+ 8122 9956
+ 8192 9976
= 9977 9477
spec 9862 7937 9870
refl 9975
law 9980
subst 9978 9974 9901 9979 9981
spec 9862 9951 9870
subst 9973 9975 9902 9982 9983
refl 9969
law 9985
subst 9972 9968 9902 9984 9986
spec 9882 9952 9883
subst 9967 9969 9903 9987 9988
refl 9963
law 9990
subst 9966 9962 9903 9989 9991
spec 9891 9953 9892
subst 9961 9963 9904 9992 9993
+ 8008 8069
+ 7918 9995
+ 8132 8204
+ 8122 9997
= 9998 9860
= 9997 1
+ 7913 7936
+ 7913 10001
+ 7894 10002
+ 51 10003
+ 7918 10004
+ 8192 8487
+ 8192 10006
+ 8191 10007
+ 51 10008
+ 8122 10009
= 10010 1
+ 7918 10003
+ 51 10012
+ 8122 10008
+ 51 10014
= 10015 392
= 10014 1
+ 7918 10002
+ 7894 10018
+ 8122 10007
+ 8191 10020
= 10021 8540
= 10020 1
+ 7918 10001
+ 7913 10024
+ 8122 10006
+ 8192 10026
= 10027 9477
spec 9862 7936 9870
refl 10025
law 10030
subst 10028 10024 9951 10029 10031
spec 9862 10001 9870
subst 10023 10025 9952 10032 10033
refl 10019
law 10035
subst 10022 10018 9952 10034 10036
spec 9882 10002 9883
subst 10017 10019 9953 10037 10038
refl 10013
law 10040
subst 10016 10012 9953 10039 10041
spec 9891 10003 9892
subst 10011 10013 9954 10042 10043
+ 8007 8069
+ 7918 10045
+ 8131 8204
+ 8122 10047
= 10048 9860
= 10047 1
+ 7913 7935
+ 7913 10051
+ 7894 10052
+ 51 10053
+ 7919 10054
+ 8192 8486
+ 8192 10056
+ 8191 10057
+ 51 10058
+ 8123 10059
= 10060 1
+ 7919 10053
+ 51 10062
+ 8123 10058
+ 51 10064
= 10065 392
= 10064 1
+ 7919 10052
+ 7894 10068
+ 8123 10057
+ 8191 10070
= 10071 8540
= 10070 1
+ 7919 10051
+ 7913 10074
+ 8123 10056
+ 8192 10076
= 10077 9477
+ 8123 9477
+ 8123 1
+ 8192 10080
= 10079 10081
* 112 9110
+ 10083 8
+ 10083 1
+ 5 10085
= 10084 10086
all 10087
spec 34 7919 929
spec 10088 7913 10089
spec 10082 7935 10090
refl 10075
law 10092
subst 10078 10074 10001 10091 10093
spec 10082 10051 10090
subst 10073 10075 10002 10094 10095
refl 10069
law 10097
subst 10072 10068 10002 10096 10098
+ 8123 8540
+ 8191 10080
= 10100 10101
spec 10088 7894 10089
spec 10102 10052 10103
subst 10067 10069 10003 10099 10104
refl 10063
law 10106
subst 10066 10062 10003 10105 10107
+ 8123 392
+ 51 10080
= 10109 10110
spec 10088 51 10089
spec 10111 10053 10112
subst 10061 10063 10004 10108 10113
+ 8006 8069
+ 7919 10115
+ 8130 8204
+ 8123 10117
= 10118 10080
= 10117 1
+ 7913 7934
+ 7913 10121
+ 7894 10122
+ 51 10123
+ 7919 10124
+ 8192 8485
+ 8192 10126
+ 8191 10127
+ 51 10128
+ 8123 10129
= 10130 1
+ 7919 10123
+ 51 10132
+ 8123 10128
+ 51 10134
= 10135 392
= 10134 1
+ 7919 10122
+ 7894 10138
+ 8123 10127
+ 8191 10140
= 10141 8540
= 10140 1
+ 7919 10121
+ 7913 10144
+ 8123 10126
+ 8192 10146
= 10147 9477
spec 10082 7934 10090
refl 10145
law 10150
subst 10148 10144 10051 10149 10151
spec 10082 10121 10090
subst 10143 10145 10052 10152 10153
refl 10139
law 10155
subst 10142 10138 10052 10154 10156
spec 10102 10122 10103
subst 10137 10139 10053 10157 10158
refl 10133
law 10160
subst 10136 10132 10053 10159 10161
spec 10111 10123 10112
subst 10131 10133 10054 10162 10163
+ 8005 8069
+ 7919 10165
+ 8129 8204
+ 8123 10167
= 10168 10080
= 10167 1
+ 7913 7933
+ 7913 10171
+ 7894 10172
+ 51 10173
+ 7920 10174
+ 8192 8484
+ 8192 10176
+ 8191 10177
+ 51 10178
+ 8124 10179
= 10180 1
+ 7920 10173
+ 51 10182
+ 8124 10178
+ 51 10184
= 10185 392
= 10184 1
+ 7920 10172
+ 7894 10188
+ 8124 10177
+ 8191 10190
= 10191 8540
= 10190 1
+ 7920 10171
+ 7913 10194
+ 8124 10176
+ 8192 10196
= 10197 9477
+ 8124 9477
+ 8124 1
+ 8192 10200
= 10199 10201
* 112 9223
+ 10203 8
+ 10203 1
+ 5 10205
= 10204 10206
all 10207
spec 34 7920 929
spec 10208 7913 10209
spec 10202 7933 10210
refl 10195
law 10212
subst 10198 10194 10121 10211 10213
spec 10202 10171 10210
subst 10193 10195 10122 10214 10215
refl 10189
law 10217
subst 10192 10188 10122 10216 10218
+ 8124 8540
+ 8191 10200
= 10220 10221
spec 10208 7894 10209
spec 10222 10172 10223
subst 10187 10189 10123 10219 10224
refl 10183
law 10226
subst 10186 10182 10123 10225 10227
+ 8124 392
+ 51 10200
= 10229 10230
spec 10208 51 10209
spec 10231 10173 10232
subst 10181 10183 10124 10228 10233
+ 8004 8069
+ 7920 10235
+ 8128 8204
+ 8124 10237
= 10238 10200
= 10237 1
+ 7913 7932
+ 7913 10241
+ 7894 10242
+ 51 10243
+ 7921 10244
+ 8192 8483
+ 8192 10246
+ 8191 10247
+ 51 10248
+ 8125 10249
= 10250 1
+ 7921 10243
+ 51 10252
+ 8125 10248
+ 51 10254
= 10255 392
= 10254 1
+ 7921 10242
+ 7894 10258
+ 8125 10247
+ 8191 10260
= 10261 8540
= 10260 1
+ 7921 10241
+ 7913 10264
+ 8125 10246
+ 8192 10266
= 10267 9477
+ 8125 9477
+ 8125 1
+ 8192 10270
= 10269 10271
* 112 9288
+ 10273 8
+ 10273 1
+ 5 10275
= 10274 10276
all 10277
spec 34 7921 929
spec 10278 7913 10279
spec 10272 7932 10280
refl 10265
law 10282
subst 10268 10264 10171 10281 10283
spec 10272 10241 10280
subst 10263 10265 10172 10284 10285
refl 10259
law 10287
subst 10262 10258 10172 10286 10288
+ 8125 8540
+ 8191 10270
= 10290 10291
spec 10278 7894 10279
spec 10292 10242 10293
subst 10257 10259 10173 10289 10294
refl 10253
law 10296
subst 10256 10252 10173 10295 10297
+ 8125 392
+ 51 10270
= 10299 10300
spec 10278 51 10279
spec 10301 10243 10302
subst 10251 10253 10174 10298 10303
+ 8003 8069
+ 7921 10305
+ 8127 8204
+ 8125 10307
= 10308 10270
= 10307 1
+ 7913 7931
+ 7913 10311
+ 7894 10312
+ 51 10313
+ 7921 10314
+ 8192 8482
+ 8192 10316
+ 8191 10317
+ 51 10318
+ 8125 10319
= 10320 1
+ 7921 10313
+ 51 10322
+ 8125 10318
+ 51 10324
= 10325 392
= 10324 1
+ 7921 10312
+ 7894 10328
+ 8125 10317
+ 8191 10330
= 10331 8540
= 10330 1
+ 7921 10311
+ 7913 10334
+ 8125 10316
+ 8192 10336
= 10337 9477
spec 10272 7931 10280
refl 10335
law 10340
subst 10338 10334 10241 10339 10341
spec 10272 10311 10280
subst 10333 10335 10242 10342 10343
refl 10329
law 10345
subst 10332 10328 10242 10344 10346
spec 10292 10312 10293
subst 10327 10329 10243 10347 10348
refl 10323
law 10350
subst 10326 10322 10243 10349 10351
spec 10301 10313 10302
subst 10321 10323 10244 10352 10353
+ 7922 8069
+ 7921 10355
+ 8126 8204
+ 8125 10357
= 10358 10270
= 10357 1
+ 7922 8068
+ 51 10361
+ 8126 8203
+ 51 10363
= 10364 392
= 10363 1
+ 7922 8067
+ 7894 10367
+ 8126 8202
+ 8191 10369
= 10370 8540
= 10369 1
+ 7922 8066
+ 7913 10373
+ 8126 8201
+ 8192 10375
= 10376 9477
+ 8126 9477
+ 8192 8214
= 10378 10379
* 112 9401
+ 10381 8
+ 10381 1
+ 5 10383
= 10382 10384
all 10385
spec 34 7922 929
spec 10386 7913 10387
spec 10380 7930 10388
refl 10374
law 10390
subst 10377 10373 10311 10389 10391
spec 10380 8066 10388
subst 10372 10374 10312 10392 10393
refl 10368
law 10395
subst 10371 10367 10312 10394 10396
+ 8126 8540
+ 8191 8214
= 10398 10399
spec 10386 7894 10387
spec 10400 8067 10401
subst 10366 10368 10313 10397 10402
refl 10362
law 10404
subst 10365 10361 10313 10403 10405
+ 8126 392
+ 51 8214
= 10407 10408
spec 10386 51 10387
spec 10409 8068 10410
subst 10360 10362 10314 10406 10411
refl 10356
law 10413
subst 10359 10355 10314 10412 10414
+ 8127 1
+ 8125 8214
= 10416 10417
+ 10273 5
+ 10419 1
= 10420 10274
all 10421
spec 23 7921 929
spec 10422 7922 10423
spec 10418 8069 10424
subst 10310 10356 10315 10415 10425
subst 10310 10315 10244 10354 10426
refl 10306
law 10428
subst 10309 10305 10244 10427 10429
+ 8128 1
+ 8125 10416
= 10431 10432
spec 10422 8003 10423
spec 10433 8069 10434
subst 10240 10306 10245 10430 10435
subst 10240 10245 10174 10304 10436
refl 10236
law 10438
subst 10239 10235 10174 10437 10439
+ 8129 1
+ 8124 10431
= 10441 10442
+ 10203 5
+ 10444 1
= 10445 10204
all 10446
spec 23 7920 929
spec 10447 8004 10448
spec 10443 8069 10449
subst 10170 10236 10175 10440 10450
subst 10170 10175 10124 10234 10451
refl 10166
law 10453
subst 10169 10165 10124 10452 10454
+ 8130 1
+ 8123 10441
= 10456 10457
+ 10083 5
+ 10459 1
= 10460 10084
all 10461
spec 23 7919 929
spec 10462 8005 10463
spec 10458 8069 10464
subst 10120 10166 10125 10455 10465
subst 10120 10125 10054 10164 10466
refl 10116
law 10468
subst 10119 10115 10054 10467 10469
+ 8131 1
+ 8123 10456
= 10471 10472
spec 10462 8006 10463
spec 10473 8069 10474
subst 10050 10116 10055 10470 10475
subst 10050 10055 10004 10114 10476
refl 10046
law 10478
subst 10049 10045 10004 10477 10479
+ 8132 1
+ 8122 10471
= 10481 10482
+ 9863 5
+ 10484 1
= 10485 9864
all 10486
spec 23 7918 929
spec 10487 8007 10488
spec 10483 8069 10489
subst 10000 10046 10005 10480 10490
subst 10000 10005 9954 10044 10491
refl 9996
law 10493
subst 9999 9995 9954 10492 10494
+ 8133 1
+ 8122 10481
= 10496 10497
spec 10487 8008 10488
spec 10498 8069 10499
subst 9950 9996 9955 10495 10500
subst 9950 9955 9904 9994 10501
refl 9946
law 10503
subst 9949 9945 9904 10502 10504
+ 8134 1
+ 8122 10496
= 10506 10507
spec 10487 8009 10488
spec 10508 8069 10509
subst 9900 9946 9905 10505 10510
subst 9900 9905 9834 9944 10511
refl 9896
law 10513
subst 9899 9895 9834 10512 10514
+ 8135 1
+ 8122 10506
= 10516 10517
spec 10487 8010 10488
spec 10518 8069 10519
subst 9830 9896 9835 10515 10520
subst 9830 9835 9784 9894 10521
refl 9826
law 10523
subst 9829 9825 9784 10522 10524
+ 8136 1
+ 8121 10516
= 10526 10527
+ 9743 5
+ 10529 1
= 10530 9744
all 10531
spec 23 7917 929
spec 10532 8011 10533
spec 10528 8069 10534
subst 9780 9826 9785 10525 10535
subst 9780 9785 9714 9824 10536
refl 9776
law 10538
subst 9779 9775 9714 10537 10539
+ 8137 1
+ 8121 10526
= 10541 10542
spec 10532 8012 10533
spec 10543 8069 10544
subst 9710 9776 9715 10540 10545
subst 9710 9715 9644 9774 10546
refl 9706
law 10548
subst 9709 9705 9644 10547 10549
+ 8138 1
+ 8120 10541
= 10551 10552
+ 9673 5
+ 10554 1
= 10555 9674
all 10556
spec 23 7916 929
spec 10557 8013 10558
spec 10553 8069 10559
subst 9640 9706 9645 10550 10560
subst 9640 9645 9594 9704 10561
refl 9636
law 10563
subst 9639 9635 9594 10562 10564
+ 8139 1
+ 8119 10551
= 10566 10567
+ 9553 5
+ 10569 1
= 10570 9554
all 10571
spec 23 7915 929
spec 10572 8014 10573
spec 10568 8069 10574
subst 9590 9636 9595 10565 10575
subst 9590 9595 9524 9634 10576
refl 9586
law 10578
subst 9589 9585 9524 10577 10579
+ 8140 1
+ 8119 10566
= 10581 10582
spec 10572 8015 10573
spec 10583 8069 10584
subst 9520 9586 9525 10580 10585
subst 9520 9525 9453 9584 10586
refl 9516
law 10588
subst 9519 9515 9453 10587 10589
+ 8141 1
+ 8118 10581
= 10591 10592
+ 9483 5
+ 10594 1
= 10595 9484
all 10596
spec 23 7914 929
spec 10597 8016 10598
spec 10593 8069 10599
subst 9449 9516 9454 10590 10600
subst 9449 9454 9427 9514 10601
refl 9445
law 10603
subst 9448 9444 9427 10602 10604
+ 8142 1
+ 8117 10591
= 10606 10607
+ 9402 5
+ 10609 1
= 10610 9403
all 10611
spec 23 7912 929
spec 10612 8017 10613
spec 10608 8069 10614
subst 9425 9445 9428 10605 10615
subst 9425 9428 9386 9443 10616
refl 9421
law 10618
subst 9424 9420 9386 10617 10619
+ 8143 1
+ 8117 10606
= 10621 10622
spec 10612 8018 10613
spec 10623 8069 10624
subst 9384 9421 9387 10620 10625
subst 9384 9387 9362 9419 10626
refl 9380
law 10628
subst 9383 9379 9362 10627 10629
+ 8144 1
+ 8115 10621
= 10631 10632
+ 9289 5
+ 10634 1
= 10635 9290
all 10636
spec 23 7910 929
spec 10637 8019 10638
spec 10633 8069 10639
subst 9360 9380 9363 10630 10640
subst 9360 9363 9338 9378 10641
refl 9356
law 10643
subst 9359 9355 9338 10642 10644
+ 8145 1
+ 8115 10631
= 10646 10647
spec 10637 8020 10638
spec 10648 8069 10649
subst 9336 9356 9339 10645 10650
subst 9336 9339 9314 9354 10651
refl 9332
law 10653
subst 9335 9331 9314 10652 10654
+ 8146 1
+ 8115 10646
= 10656 10657
spec 10637 8021 10638
spec 10658 8069 10659
subst 9312 9332 9315 10655 10660
subst 9312 9315 9273 9330 10661
refl 9308
law 10663
subst 9311 9307 9273 10662 10664
+ 8147 1
+ 8115 10656
= 10666 10667
spec 10637 8022 10638
spec 10668 8069 10669
subst 9271 9308 9274 10665 10670
subst 9271 9274 9249 9306 10671
refl 9267
law 10673
subst 9270 9266 9249 10672 10674
+ 8148 1
+ 8113 10666
= 10676 10677
+ 9224 5
+ 10679 1
= 10680 9225
all 10681
spec 23 7908 929
spec 10682 8023 10683
spec 10678 8069 10684
subst 9247 9267 9250 10675 10685
subst 9247 9250 9208 9265 10686
refl 9243
law 10688
subst 9246 9242 9208 10687 10689
+ 8149 1
+ 8113 10676
= 10691 10692
spec 10682 8024 10683
spec 10693 8069 10694
subst 9206 9243 9209 10690 10695
subst 9206 9209 9184 9241 10696
refl 9202
law 10698
subst 9205 9201 9184 10697 10699
+ 8150 1
+ 8111 10691
= 10701 10702
+ 9111 5
+ 10704 1
= 10705 9112
all 10706
spec 23 7906 929
spec 10707 8025 10708
spec 10703 8069 10709
subst 9182 9202 9185 10700 10710
subst 9182 9185 9160 9200 10711
refl 9178
law 10713
subst 9181 9177 9160 10712 10714
+ 8151 1
+ 8111 10701
= 10716 10717
spec 10707 8026 10708
spec 10718 8069 10719
subst 9158 9178 9161 10715 10720
subst 9158 9161 9136 9176 10721
refl 9154
law 10723
subst 9157 9153 9136 10722 10724
+ 8152 1
+ 8111 10716
= 10726 10727
spec 10707 8027 10708
spec 10728 8069 10729
subst 9134 9154 9137 10725 10730
subst 9134 9137 9095 9152 10731
refl 9130
law 10733
subst 9133 9129 9095 10732 10734
+ 8153 1
+ 8111 10726
= 10736 10737
spec 10707 8028 10708
spec 10738 8069 10739
subst 9093 9130 9096 10735 10740
subst 9093 9096 9071 9128 10741
refl 9089
law 10743
subst 9092 9088 9071 10742 10744
+ 8154 1
+ 8109 10736
= 10746 10747
+ 8902 5
+ 10749 1
= 10750 8903
all 10751
spec 23 7904 929
spec 10752 8029 10753
spec 10748 8069 10754
subst 9069 9089 9072 10745 10755
subst 9069 9072 9047 9087 10756
refl 9065
law 10758
subst 9068 9064 9047 10757 10759
+ 8155 1
+ 8109 10746
= 10761 10762
spec 10752 8030 10753
spec 10763 8069 10764
subst 9045 9065 9048 10760 10765
subst 9045 9048 9023 9063 10766
refl 9041
law 10768
subst 9044 9040 9023 10767 10769
+ 8156 1
+ 8109 10761
= 10771 10772
spec 10752 8031 10753
spec 10773 8069 10774
subst 9021 9041 9024 10770 10775
subst 9021 9024 8999 9039 10776
refl 9017
law 10778
subst 9020 9016 8999 10777 10779
+ 8157 1
+ 8109 10771
= 10781 10782
spec 10752 8032 10753
spec 10783 8069 10784
subst 8997 9017 9000 10780 10785
subst 8997 9000 8975 9015 10786
refl 8993
law 10788
subst 8996 8992 8975 10787 10789
+ 8158 1
+ 8109 10781
= 10791 10792
spec 10752 8033 10753
spec 10793 8069 10794
subst 8973 8993 8976 10790 10795
subst 8973 8976 8951 8991 10796
refl 8969
law 10798
subst 8972 8968 8951 10797 10799
+ 8159 1
+ 8109 10791
= 10801 10802
spec 10752 8034 10753
spec 10803 8069 10804
subst 8949 8969 8952 10800 10805
subst 8949 8952 8927 8967 10806
refl 8945
law 10808
subst 8948 8944 8927 10807 10809
+ 8160 1
+ 8109 10801
= 10811 10812
spec 10752 8035 10753
spec 10813 8069 10814
subst 8925 8945 8928 10810 10815
subst 8925 8928 8886 8943 10816
refl 8921
law 10818
subst 8924 8920 8886 10817 10819
+ 8161 1
+ 8109 10811
= 10821 10822
spec 10752 8036 10753
spec 10823 8069 10824
subst 8884 8921 8887 10820 10825
subst 8884 8887 8862 8919 10826
refl 8880
law 10828
subst 8883 8879 8862 10827 10829
+ 8162 1
+ 8107 10821
= 10831 10832
+ 8789 5
+ 10834 1
= 10835 8790
all 10836
spec 23 7902 929
spec 10837 8037 10838
spec 10833 8069 10839
subst 8860 8880 8863 10830 10840
subst 8860 8863 8838 8878 10841
refl 8856
law 10843
subst 8859 8855 8838 10842 10844
+ 8163 1
+ 8107 10831
= 10846 10847
spec 10837 8038 10838
spec 10848 8069 10849
subst 8836 8856 8839 10845 10850
subst 8836 8839 8814 8854 10851
refl 8832
law 10853
subst 8835 8831 8814 10852 10854
+ 8164 1
+ 8107 10846
= 10856 10857
spec 10837 8039 10838
spec 10858 8069 10859
subst 8812 8832 8815 10855 10860
subst 8812 8815 8773 8830 10861
refl 8808
law 10863
subst 8811 8807 8773 10862 10864
+ 8165 1
+ 8107 10856
= 10866 10867
spec 10837 8040 10838
spec 10868 8069 10869
subst 8771 8808 8774 10865 10870
subst 8771 8774 8749 8806 10871
refl 8767
law 10873
subst 8770 8766 8749 10872 10874
+ 8166 1
+ 8105 10866
= 10876 10877
+ 8724 5
+ 10879 1
= 10880 8725
all 10881
spec 23 7900 929
spec 10882 8041 10883
spec 10878 8069 10884
subst 8747 8767 8750 10875 10885
subst 8747 8750 8708 8765 10886
refl 8743
law 10888
subst 8746 8742 8708 10887 10889
+ 8167 1
+ 8105 10876
= 10891 10892
spec 10882 8042 10883
spec 10893 8069 10894
subst 8706 8743 8709 10890 10895
subst 8706 8709 8684 8741 10896
refl 8702
law 10898
subst 8705 8701 8684 10897 10899
+ 8168 1
+ 8103 10891
= 10901 10902
+ 8611 5
+ 10904 1
= 10905 8612
all 10906
spec 23 7898 929
spec 10907 8043 10908
spec 10903 8069 10909
subst 8682 8702 8685 10900 10910
subst 8682 8685 8660 8700 10911
refl 8678
law 10913
subst 8681 8677 8660 10912 10914
+ 8169 1
+ 8103 10901
= 10916 10917
spec 10907 8044 10908
spec 10918 8069 10919
subst 8658 8678 8661 10915 10920
subst 8658 8661 8636 8676 10921
refl 8654
law 10923
subst 8657 8653 8636 10922 10924
+ 8170 1
+ 8103 10916
= 10926 10927
spec 10907 8045 10908
spec 10928 8069 10929
subst 8634 8654 8637 10925 10930
subst 8634 8637 8595 8652 10931
refl 8630
law 10933
subst 8633 8629 8595 10932 10934
+ 8171 1
+ 8103 10926
= 10936 10937
spec 10907 8046 10908
spec 10938 8069 10939
subst 8593 8630 8596 10935 10940
subst 8593 8596 8571 8628 10941
refl 8589
law 10943
subst 8592 8588 8571 10942 10944
+ 8172 1
+ 8101 10936
= 10946 10947
+ 8546 5
+ 10949 1
= 10950 8547
all 10951
spec 23 7896 929
spec 10952 8047 10953
spec 10948 8069 10954
subst 8569 8589 8572 10945 10955
subst 8569 8572 8480 8587 10956
refl 8565
law 10958
subst 8568 8564 8480 10957 10959
+ 8173 1
+ 8101 10946
= 10961 10962
spec 10952 8048 10953
spec 10963 8069 10964
subst 8478 8565 8481 10960 10965
subst 8478 8481 8456 8563 10966
refl 8474
law 10968
subst 8477 8473 8456 10967 10969
+ 8174 1
+ 8099 10961
= 10971 10972
+ 8464 5
+ 10974 1
= 10975 8465
all 10976
spec 23 7892 929
spec 10977 8049 10978
spec 10973 8069 10979
subst 8455 8474 8457 10970 10980
subst 8455 8457 8447 8472 10981
refl 8451
law 10983
subst 8454 8450 8447 10982 10984
+ 8175 1
+ 8096 10971
= 10986 10987
+ 8432 5
+ 10989 1
= 10990 8433
all 10991
spec 23 7889 929
spec 10992 8050 10993
spec 10988 8069 10994
subst 8446 8451 8448 10985 10995
subst 8446 8448 8424 8449 10996
refl 8442
law 10998
subst 8445 8441 8424 10997 10999
+ 8176 1
+ 8096 10986
= 11001 11002
spec 10992 8051 10993
spec 11003 8069 11004
subst 8423 8442 8425 11000 11005
subst 8423 8425 8401 8440 11006
refl 8419
law 11008
subst 8422 8418 8401 11007 11009
+ 8177 1
+ 8093 11001
= 11011 11012
+ 8409 5
+ 11014 1
= 11015 8410
all 11016
spec 23 7886 929
spec 11017 8052 11018
spec 11013 8069 11019
subst 8400 8419 8402 11010 11020
subst 8400 8402 8392 8417 11021
refl 8396
law 11023
subst 8399 8395 8392 11022 11024
+ 8178 1
+ 8090 11011
= 11026 11027
+ 8377 5
+ 11029 1
= 11030 8378
all 11031
spec 23 7883 929
spec 11032 8053 11033
spec 11028 8069 11034
subst 8391 8396 8393 11025 11035
subst 8391 8393 8368 8394 11036
refl 8387
law 11038
subst 8390 8386 8368 11037 11039
+ 8179 1
+ 8090 11026
= 11041 11042
spec 11032 8054 11033
spec 11043 8069 11044
subst 8367 8387 8369 11040 11045
subst 8367 8369 8359 8385 11046
refl 8363
law 11048
subst 8366 8362 8359 11047 11049
+ 8180 1
+ 8086 11041
= 11051 11052
+ 8326 5
+ 11054 1
= 11055 8327
all 11056
spec 23 7879 929
spec 11057 8055 11058
spec 11053 8069 11059
subst 8358 8363 8360 11050 11060
subst 8358 8360 8350 8361 11061
refl 8354
law 11063
subst 8357 8353 8350 11062 11064
+ 8181 1
+ 8086 11051
= 11066 11067
spec 11057 8056 11058
spec 11068 8069 11069
subst 8349 8354 8351 11065 11070
subst 8349 8351 8341 8352 11071
refl 8345
law 11073
subst 8348 8344 8341 11072 11074
+ 8182 1
+ 8086 11066
= 11076 11077
spec 11057 8057 11058
spec 11078 8069 11079
subst 8340 8345 8342 11075 11080
subst 8340 8342 8317 8343 11081
refl 8336
law 11083
subst 8339 8335 8317 11082 11084
+ 8183 1
+ 8086 11076
= 11086 11087
spec 11057 8058 11058
spec 11088 8069 11089
subst 8316 8336 8318 11085 11090
subst 8316 8318 8308 8334 11091
refl 8312
law 11093
subst 8315 8311 8308 11092 11094
+ 8184 1
+ 8082 11086
= 11096 11097
+ 8293 5
+ 11099 1
= 11100 8294
all 11101
spec 23 7875 929
spec 11102 8059 11103
spec 11098 8069 11104
subst 8307 8312 8309 11095 11105
subst 8307 8309 8284 8310 11106
refl 8303
law 11108
subst 8306 8302 8284 11107 11109
+ 8185 1
+ 8082 11096
= 11111 11112
spec 11102 8060 11103
spec 11113 8069 11114
subst 8283 8303 8285 11110 11115
subst 8283 8285 8260 8301 11116
refl 8279
law 11118
subst 8282 8278 8260 11117 11119
+ 8186 1
+ 8078 11111
= 11121 11122
+ 8269 5
+ 11124 1
= 11125 8270
all 11126
spec 23 7871 929
spec 11127 8061 11128
spec 11123 8069 11129
subst 8259 8279 8261 11120 11130
subst 8259 8261 8251 8277 11131
refl 8255
law 11133
subst 8258 8254 8251 11132 11134
+ 8187 1
+ 8074 11121
= 11136 11137
+ 8236 5
+ 11139 1
= 11140 8237
all 11141
spec 23 7867 929
spec 11142 8062 11143
spec 11138 8069 11144
subst 8250 8255 8252 11135 11145
subst 8250 8252 8227 8253 11146
refl 8246
law 11148
subst 8249 8245 8227 11147 11149
+ 8188 1
+ 8074 11136
= 11151 11152
spec 11142 8063 11143
spec 11153 8069 11154
subst 8226 8246 8228 11150 11155
subst 8226 8228 8207 8244 11156
refl 8222
law 11158
subst 8225 8221 8207 11157 11159
+ 8189 1
+ 7922 11151
= 11161 11162
+ 8126 5
+ 11164 1
= 11165 8213
all 11166
spec 23 7863 929
spec 11167 8064 11168
spec 11163 8069 11169
subst 8206 8222 8208 11160 11170
subst 8206 8208 7998 8220 11171
+ 8065 7846
+ 8189 7999
= 11174 11161
= 7999 392
= 7853 1
+ 7913 7923
+ 7913 11178
+ 7894 11179
+ 7929 11180
+ 8192 8193
+ 8192 11182
+ 8191 11183
+ 8199 11184
= 11185 1
+ 7923 7928
+ 7913 11187
+ 7913 11188
+ 7894 11189
+ 7924 11190
+ 8193 8198
+ 8192 11192
+ 8192 11193
+ 8191 11194
+ 8194 11195
= 11196 1
+ 7924 11189
+ 7894 11198
+ 8194 11194
+ 8191 11200
= 11201 8540
= 11200 1
+ 7924 11188
+ 7913 11204
+ 8194 11193
+ 8192 11206
= 11207 9477
= 11206 1
+ 7924 11187
+ 7913 11210
+ 8194 11192
+ 8192 11212
= 11213 9477
+ 8193 1
+ 8194 11215
+ 8194 1
+ 8193 11217
= 11216 11218
* 236 668
* 236 11220
+ 11221 8
+ 11221 1
+ 5 11223
= 11222 11224
all 11225
spec 34 7924 929
spec 11226 7923 11227
spec 11219 7928 11228
refl 11211
law 11230
subst 11214 11210 7930 11229 11231
+ 8194 9477
+ 8192 11217
= 11233 11234
spec 11226 7913 11227
spec 11235 11187 11236
subst 11209 11211 8066 11232 11237
refl 11205
law 11239
subst 11208 11204 8066 11238 11240
spec 11235 11188 11236
subst 11203 11205 8067 11241 11242
refl 11199
law 11244
subst 11202 11198 8067 11243 11245
+ 8194 8540
+ 8191 11217
= 11247 11248
spec 11226 7894 11227
spec 11249 11189 11250
subst 11197 11199 8068 11246 11251
+ 7928 11180
+ 7924 11253
+ 8198 11184
+ 8194 11255
= 11256 11217
= 11255 1
+ 7923 7927
+ 7913 11259
+ 7913 11260
+ 7894 11261
+ 7925 11262
+ 8193 8197
+ 8192 11264
+ 8192 11265
+ 8191 11266
+ 8195 11267
= 11268 1
+ 7925 11261
+ 7894 11270
+ 8195 11266
+ 8191 11272
= 11273 8540
= 11272 1
+ 7925 11260
+ 7913 11276
+ 8195 11265
+ 8192 11278
= 11279 9477
= 11278 1
+ 7925 11259
+ 7913 11282
+ 8195 11264
+ 8192 11284
= 11285 9477
+ 8195 11215
+ 8195 1
+ 8193 11288
= 11287 11289
* 234 668
* 236 11291
+ 11292 8
+ 11292 1
+ 5 11294
= 11293 11295
all 11296
spec 34 7925 929
spec 11297 7923 11298
spec 11290 7927 11299
refl 11283
law 11301
subst 11286 11282 11187 11300 11302
+ 8195 9477
+ 8192 11288
= 11304 11305
spec 11297 7913 11298
spec 11306 11259 11307
subst 11281 11283 11188 11303 11308
refl 11277
law 11310
subst 11280 11276 11188 11309 11311
spec 11306 11260 11307
subst 11275 11277 11189 11312 11313
refl 11271
law 11315
subst 11274 11270 11189 11314 11316
+ 8195 8540
+ 8191 11288
= 11318 11319
spec 11297 7894 11298
spec 11320 11261 11321
subst 11269 11271 11190 11317 11322
+ 7927 11180
+ 7925 11324
+ 8197 11184
+ 8195 11326
= 11327 11288
= 11326 1
+ 7923 7926
+ 7913 11330
+ 7913 11331
+ 7894 11332
+ 7925 11333
+ 8193 8196
+ 8192 11335
+ 8192 11336
+ 8191 11337
+ 8195 11338
= 11339 1
+ 7925 11332
+ 7894 11341
+ 8195 11337
+ 8191 11343
= 11344 8540
= 11343 1
+ 7925 11331
+ 7913 11347
+ 8195 11336
+ 8192 11349
= 11350 9477
= 11349 1
+ 7925 11330
+ 7913 11353
+ 8195 11335
+ 8192 11355
= 11356 9477
spec 11290 7926 11299
refl 11354
law 11359
subst 11357 11353 11259 11358 11360
spec 11306 11330 11307
subst 11352 11354 11260 11361 11362
refl 11348
law 11364
subst 11351 11347 11260 11363 11365
spec 11306 11331 11307
subst 11346 11348 11261 11366 11367
refl 11342
law 11369
subst 11345 11341 11261 11368 11370
spec 11320 11332 11321
subst 11340 11342 11262 11371 11372
+ 7926 11180
+ 7925 11374
+ 8196 11184
+ 8195 11376
= 11377 11288
= 11376 1
+ 7926 11179
+ 7894 11380
+ 8196 11183
+ 8191 11382
= 11383 8540
= 11382 1
+ 7926 11178
+ 7913 11386
+ 8196 11182
+ 8192 11388
= 11389 9477
= 11388 1
+ 7926 7923
+ 7913 11392
+ 8196 8193
+ 8192 11394
= 11395 9477
+ 8196 1
+ 1 8196
= 11397 11398
spec 15 7926 929
spec 11399 7923 11400
refl 11393
law 11402
subst 11396 11392 11330 11401 11403
+ 8196 9477
+ 8192 11397
= 11405 11406
* 234 11291
+ 11408 8
+ 11408 1
+ 5 11410
= 11409 11411
all 11412
spec 34 7926 929
spec 11413 7913 11414
spec 11407 7923 11415
subst 11391 11393 11331 11404 11416
refl 11387
law 11418
subst 11390 11386 11331 11417 11419
spec 11407 11178 11415
subst 11385 11387 11332 11420 11421
refl 11381
law 11423
subst 11384 11380 11332 11422 11424
+ 8196 8540
+ 8191 11397
= 11426 11427
spec 11413 7894 11414
spec 11428 11179 11429
subst 11379 11381 11333 11425 11430
refl 11375
law 11432
subst 11378 11374 11333 11431 11433
+ 8197 1
+ 8195 11397
= 11435 11436
+ 11292 5
+ 11438 1
= 11439 11293
all 11440
spec 23 7925 929
spec 11441 7926 11442
spec 11437 11180 11443
subst 11329 11375 11334 11434 11444
subst 11329 11334 11262 11373 11445
refl 11325
law 11447
subst 11328 11324 11262 11446 11448
+ 8198 1
+ 8195 11435
= 11450 11451
spec 11441 7927 11442
spec 11452 11180 11453
subst 11258 11325 11263 11449 11454
subst 11258 11263 11190 11323 11455
refl 11254
law 11457
subst 11257 11253 11190 11456 11458
+ 8199 1
+ 8194 11450
= 11460 11461
+ 11221 5
+ 11463 1
= 11464 11222
all 11465
spec 23 7924 929
spec 11466 7928 11467
spec 11462 11180 11468
subst 11186 11254 11191 11459 11469
subst 11186 11191 8068 11252 11470
+ 7929 588
+ 8199 7124
= 11473 11460
= 7124 1
* 453 2806
+ 2816 322
+ 2816 11477
+ 264 11478
* 597 11479
= 11480 1
* 453 265
* 453 2805
+ 11482 11483
* 597 264
* 597 11478
+ 11485 11486
= 11487 1
+ 7894 11483
+ 8191 11486
= 11490 8540
= 11486 1
* 453 64
* 453 2804
+ 11493 11494
* 597 2816
* 597 11477
+ 11496 11497
= 11498 1
+ 7913 11494
+ 8192 11497
= 11501 9477
= 11497 1
* 453 264
+ 11493 11504
* 597 322
+ 11496 11506
= 11507 1
+ 7913 11504
+ 8192 11506
= 11510 9477
= 11506 1
* 5 2418
* 17 2420
= 11514 70
refl 11513
law 11516
subst 11515 2418 2405 2423 11517
* 2405 5
spec 2410 5 2416
* 2418 5
* 2420 17
= 11522 1651
refl 11521
law 11524
subst 11523 2418 2405 2423 11525
= 1 11522
spec 2430 5 2437
subst 11527 11521 11504 11528 11525
subst 11512 11521 11519 11526 11529
subst 11512 11519 11513 11520 11530
subst 11512 11513 7923 11518 11531
refl 11509
law 11533
subst 11511 11504 7923 11532 11534
+ 1 11506
= 11507 11536
= 11496 1
* 1 2418
* 5 2420
= 11540 59
refl 11539
law 11542
subst 11541 2418 2405 2423 11543
* 7893 5
* 8190 1
* 5 1236
= 11546 11547
spec 85 453 4293
spec 11548 5 11549
* 3206 5
* 597 5
* 11552 17
= 11553 1651
spec 2399 1 2400
refl 11551
law 11556
subst 11554 3206 7893 11555 11557
= 1 11553
* 11552 1
* 597 59
= 11560 11561
spec 2435 1 2436
spec 11562 5 11563
subst 11559 11551 11493 11564 11557
subst 11538 11551 11545 11558 11565
subst 11538 11545 11539 11550 11566
subst 11538 11539 7913 11544 11567
refl 11505
law 11569
subst 11537 11493 7913 11568 11570
subst 11508 11509 11178 11535 11571
* 597 2819
+ 11496 1236
= 11573 11574
* 668 8
* 668 1
+ 2431 11577
= 11576 11578
all 11579
spec 74 453 929
spec 11580 64 11581
spec 11575 264 11582
subst 11503 11505 11178 11572 11583
refl 11500
law 11585
subst 11502 11494 11178 11584 11586
+ 1 11497
= 11498 11588
refl 11495
law 11590
subst 11589 11493 7913 11568 11591
subst 11499 11500 11179 11587 11592
spec 11575 2804 11582
subst 11492 11495 11179 11593 11594
refl 11489
law 11596
subst 11491 11483 11179 11595 11597
+ 1 11486
= 11487 11599
= 11485 1
* 1 3206
* 5 11552
= 11603 59
refl 11602
law 11605
subst 11604 3206 7893 11555 11606
* 7893 1
spec 11548 1 11549
* 3206 1
* 11552 5
= 11611 64
refl 11610
law 11613
subst 11612 3206 7893 11555 11614
= 1 11611
spec 11562 1 11563
subst 11616 11610 11482 11617 11614
subst 11601 11610 11608 11615 11618
subst 11601 11608 11602 11609 11619
subst 11601 11602 7894 11607 11620
refl 11484
law 11622
subst 11600 11482 7894 11621 11623
subst 11488 11489 11180 11598 11624
* 597 5370
+ 11485 1236
= 11626 11627
spec 11580 265 11581
spec 11628 2805 11629
subst 11481 11484 11180 11625 11630
= 7124 1236
refl 588
law 11633
subst 11632 269 2806 2897 11634
subst 11475 11476 11180 11631 11635
refl 11472
law 11637
subst 11474 588 11180 11636 11638
+ 1 7124
= 7853 11640
= 1361 1
* 453 3043
+ 1591 628
+ 1591 11644
+ 630 11645
* 597 11646
= 11647 1
* 453 631
* 453 3042
+ 11649 11650
* 597 630
* 597 11645
+ 11652 11653
= 11654 1
+ 7924 11650
+ 8194 11653
= 11657 11217
= 11653 1
* 453 634
* 453 3041
+ 11660 11661
* 597 1591
* 597 11644
+ 11663 11664
= 11665 1
+ 7925 11661
+ 8195 11664
= 11668 11288
= 11664 1
* 453 630
+ 11660 11671
* 597 628
+ 11663 11673
= 11674 1
+ 7925 11671
+ 8195 11673
= 11677 11288
= 11673 1
* 218 2393
* 236 2395
= 11681 2568
refl 11680
law 11683
subst 11682 2393 957 2401 11684
* 957 218
* 998 1
* 236 1236
= 11687 11688
* 3093 1
* 234 59
= 11690 11691
all 11692
spec 86 218 929
spec 11693 453 11694
spec 11689 218 11695
* 2393 218
* 2395 236
= 11698 1100
refl 11697
law 11700
subst 11699 2393 957 2401 11701
= 1 11698
* 2395 1
* 597 2568
= 11704 11705
spec 2435 218 2436
spec 11706 218 11707
subst 11703 11697 11671 11708 11701
subst 11679 11697 11686 11702 11709
subst 11679 11686 11680 11696 11710
subst 11679 11680 7926 11685 11711
refl 11676
law 11713
subst 11678 11671 7926 11712 11714
+ 1 11673
= 11674 11716
= 11663 1
* 127 2393
* 218 2395
= 11720 288
refl 11719
law 11722
subst 11721 2393 957 2401 11723
* 6938 218
* 6964 1
* 218 1236
= 11726 11727
spec 4309 453 4310
spec 11728 218 11729
* 453 127
* 11731 218
* 597 218
* 11733 236
= 11734 1100
spec 2399 127 2400
refl 11732
law 11737
subst 11735 11731 6938 11736 11738
= 1 11734
* 11733 1
* 597 288
= 11741 11742
spec 2435 127 2436
spec 11743 218 11744
subst 11740 11732 11660 11745 11738
subst 11718 11732 11725 11739 11746
subst 11718 11725 11719 11730 11747
subst 11718 11719 7925 11724 11748
refl 11672
law 11750
subst 11717 11660 7925 11749 11751
subst 11675 11676 7927 11715 11752
* 597 3057
+ 11663 1236
= 11754 11755
spec 11580 634 11581
spec 11756 630 11757
subst 11670 11672 7927 11753 11758
refl 11667
law 11760
subst 11669 11661 7927 11759 11761
+ 1 11664
= 11665 11763
refl 11662
law 11765
subst 11764 11660 7925 11749 11766
subst 11666 11667 7928 11762 11767
spec 11756 3041 11757
subst 11659 11662 7928 11768 11769
refl 11656
law 11771
subst 11658 11650 7928 11770 11772
+ 1 11653
= 11654 11774
= 11652 1
* 127 11731
* 218 11733
= 11778 288
refl 11777
law 11780
subst 11779 11731 6938 11736 11781
* 6938 127
spec 11728 127 11729
* 11731 127
* 11733 218
= 11786 989
refl 11785
law 11788
subst 11787 11731 6938 11736 11789
= 1 11786
spec 11743 127 11744
subst 11791 11785 11649 11792 11789
subst 11776 11785 11783 11790 11793
subst 11776 11783 11777 11784 11794
subst 11776 11777 7924 11782 11795
refl 11651
law 11797
subst 11775 11649 7924 11796 11798
subst 11655 11656 7929 11773 11799
* 597 4028
+ 11652 1236
= 11801 11802
spec 11580 631 11581
spec 11803 3042 11804
subst 11648 11651 7929 11800 11805
= 1361 1236
refl 583
law 11808
subst 11807 580 3043 3151 11809
subst 11642 11643 7929 11806 11810
refl 7845
law 11812
subst 11641 583 7929 11811 11813
subst 11177 11472 11181 11639 11814
subst 11177 11181 8068 11471 11815
refl 7846
law 11817
subst 11176 7845 8068 11816 11818
refl 11173
law 11820
subst 11175 7846 8069 11819 11821
+ 1 7999
= 8000 11823
= 7823 1
* 1 704
* 1 6938
* 1 6939
* 1 957
* 5 704
* 5 6938
* 5 6939
+ 11832 2362
+ 11831 11833
+ 11830 11834
+ 11829 11835
+ 11828 11836
+ 11827 11837
+ 11826 11838
* 11839 11839
* 5 6964
* 5 6965
* 5 998
* 17 957
* 17 6964
* 17 6965
+ 11846 2496
+ 11845 11847
+ 11844 11848
+ 11843 11849
+ 11842 11850
+ 11841 11851
+ 2362 11852
* 11853 11853
= 11854 1
+ 7902 7904
+ 7898 11856
+ 7896 11857
+ 7879 11858
+ 7875 11859
+ 7867 11860
+ 7863 11861
+ 7902 8036
+ 7902 11863
+ 7902 11864
+ 7900 11865
+ 7900 11866
+ 7898 11867
+ 7898 11868
+ 7898 11869
+ 7896 11870
+ 7892 11871
+ 7889 11872
+ 7889 11873
+ 7886 11874
+ 7883 11875
+ 7883 11876
+ 7879 11877
+ 7879 11878
+ 7879 11879
+ 7875 11880
+ 7871 11881
+ 7867 11882
+ 11862 11883
+ 8107 8109
+ 8103 11885
+ 8101 11886
+ 8086 11887
+ 8082 11888
+ 8074 11889
+ 7922 11890
+ 8107 8160
+ 8107 11892
+ 8107 11893
+ 8105 11894
+ 8105 11895
+ 8103 11896
+ 8103 11897
+ 8103 11898
+ 8101 11899
+ 8099 11900
+ 8096 11901
+ 8096 11902
+ 8093 11903
+ 8090 11904
+ 8090 11905
+ 8086 11906
+ 8086 11907
+ 8086 11908
+ 8082 11909
+ 8078 11910
+ 8074 11911
+ 11891 11912
= 11913 1
+ 11861 11883
+ 7863 11915
+ 11890 11912
+ 7922 11917
= 11918 8210
= 11917 1
+ 11860 11883
+ 7867 11921
+ 11889 11912
+ 8074 11923
= 11924 8230
= 11923 1
+ 7871 8060
+ 7867 11927
+ 7875 11928
+ 8078 8184
+ 8074 11930
+ 8082 11931
= 11932 1
+ 7875 11927
+ 7867 11934
+ 8082 11930
+ 8074 11936
= 11937 8230
+ 8082 8263
+ 8078 8287
= 11939 11940
spec 8298 7871 8299
spec 11941 8060 11942
refl 11935
law 11944
subst 11938 11934 8062 11943 11945
+ 8082 8230
+ 8074 8287
= 11947 11948
spec 8298 7867 8299
spec 11949 11927 11950
subst 11933 11935 8063 11946 11951
+ 11859 11883
+ 7875 11953
+ 11888 11912
+ 8082 11955
= 11956 8287
= 11955 1
+ 7875 8058
+ 7871 11959
+ 7867 11960
+ 7879 11961
+ 8082 8182
+ 8078 11963
+ 8074 11964
+ 8086 11965
= 11966 1
+ 7879 11960
+ 7867 11968
+ 8086 11964
+ 8074 11970
= 11971 8230
= 11970 1
+ 7879 11959
+ 7871 11974
+ 8086 11963
+ 8078 11976
= 11977 8263
+ 8086 8287
+ 8082 8320
= 11979 11980
spec 8331 7875 8332
spec 11981 8058 11982
refl 11975
law 11984
subst 11978 11974 8060 11983 11985
+ 8086 8263
+ 8078 8320
= 11987 11988
spec 8331 7871 8332
spec 11989 11959 11990
subst 11973 11975 11927 11986 11991
refl 11969
law 11993
subst 11972 11968 11927 11992 11994
+ 8086 8230
+ 8074 8320
= 11996 11997
spec 8331 7867 8332
spec 11998 11960 11999
subst 11967 11969 11928 11995 12000
+ 11858 11883
+ 7879 12002
+ 11887 11912
+ 8086 12004
= 12005 8320
= 12004 1
+ 7892 8048
+ 7889 12008
+ 7889 12009
+ 7886 12010
+ 7883 12011
+ 7883 12012
+ 7879 12013
+ 7879 12014
+ 7879 12015
+ 7875 12016
+ 7871 12017
+ 7867 12018
+ 7896 12019
+ 8099 8172
+ 8096 12021
+ 8096 12022
+ 8093 12023
+ 8090 12024
+ 8090 12025
+ 8086 12026
+ 8086 12027
+ 8086 12028
+ 8082 12029
+ 8078 12030
+ 8074 12031
+ 8101 12032
= 12033 1
+ 7896 12018
+ 7867 12035
+ 8101 12031
+ 8074 12037
= 12038 8230
= 12037 1
+ 7896 12017
+ 7871 12041
+ 8101 12030
+ 8078 12043
= 12044 8263
= 12043 1
+ 7896 12016
+ 7875 12047
+ 8101 12029
+ 8082 12049
= 12050 8287
= 12049 1
+ 7896 12015
+ 7879 12053
+ 8101 12028
+ 8086 12055
= 12056 8320
= 12055 1
+ 7896 12014
+ 7879 12059
+ 8101 12027
+ 8086 12061
= 12062 8320
= 12061 1
+ 7896 12013
+ 7879 12065
+ 8101 12026
+ 8086 12067
= 12068 8320
= 12067 1
+ 7896 12012
+ 7883 12071
+ 8101 12025
+ 8090 12073
= 12074 8371
= 12073 1
+ 7896 12011
+ 7883 12077
+ 8101 12024
+ 8090 12079
= 12080 8371
= 12079 1
+ 7896 12010
+ 7886 12083
+ 8101 12023
+ 8093 12085
= 12086 8404
= 12085 1
+ 7896 12009
+ 7889 12089
+ 8101 12022
+ 8096 12091
= 12092 8427
= 12091 1
+ 7896 12008
+ 7889 12095
+ 8101 12021
+ 8096 12097
= 12098 8427
+ 8101 8459
+ 8099 8542
= 12100 12101
spec 8551 7892 8552
spec 12102 8048 12103
refl 12096
law 12105
subst 12099 12095 8050 12104 12106
+ 8101 8427
+ 8096 8542
= 12108 12109
spec 8551 7889 8552
spec 12110 12008 12111
subst 12094 12096 8051 12107 12112
refl 12090
law 12114
subst 12093 12089 8051 12113 12115
spec 12110 12009 12111
subst 12088 12090 8052 12116 12117
refl 12084
law 12119
subst 12087 12083 8052 12118 12120
+ 8101 8404
+ 8093 8542
= 12122 12123
spec 8551 7886 8552
spec 12124 12010 12125
subst 12082 12084 8053 12121 12126
refl 12078
law 12128
subst 12081 12077 8053 12127 12129
+ 8101 8371
+ 8090 8542
= 12131 12132
spec 8551 7883 8552
spec 12133 12011 12134
subst 12076 12078 8054 12130 12135
refl 12072
law 12137
subst 12075 12071 8054 12136 12138
spec 12133 12012 12134
subst 12070 12072 8055 12139 12140
refl 12066
law 12142
subst 12069 12065 8055 12141 12143
+ 8101 8320
+ 8086 8542
= 12145 12146
spec 8551 7879 8552
spec 12147 12013 12148
subst 12064 12066 8056 12144 12149
refl 12060
law 12151
subst 12063 12059 8056 12150 12152
spec 12147 12014 12148
subst 12058 12060 8057 12153 12154
refl 12054
law 12156
subst 12057 12053 8057 12155 12157
spec 12147 12015 12148
subst 12052 12054 8058 12158 12159
refl 12048
law 12161
subst 12051 12047 8058 12160 12162
+ 8101 8287
+ 8082 8542
= 12164 12165
spec 8551 7875 8552
spec 12166 12016 12167
subst 12046 12048 11959 12163 12168
refl 12042
law 12170
subst 12045 12041 11959 12169 12171
+ 8101 8263
+ 8078 8542
= 12173 12174
spec 8551 7871 8552
spec 12175 12017 12176
subst 12040 12042 11960 12172 12177
refl 12036
law 12179
subst 12039 12035 11960 12178 12180
+ 8101 8230
+ 8074 8542
= 12182 12183
spec 8551 7867 8552
spec 12184 12018 12185
subst 12034 12036 11961 12181 12186
+ 11857 11883
+ 7896 12188
+ 11886 11912
+ 8101 12190
= 12191 8542
= 12190 1
+ 7896 8046
+ 7892 12194
+ 7889 12195
+ 7889 12196
+ 7886 12197
+ 7883 12198
+ 7883 12199
+ 7879 12200
+ 7879 12201
+ 7879 12202
+ 7875 12203
+ 7871 12204
+ 7867 12205
+ 7898 12206
+ 8101 8170
+ 8099 12208
+ 8096 12209
+ 8096 12210
+ 8093 12211
+ 8090 12212
+ 8090 12213
+ 8086 12214
+ 8086 12215
+ 8086 12216
+ 8082 12217
+ 8078 12218
+ 8074 12219
+ 8103 12220
= 12221 1
+ 7898 12205
+ 7867 12223
+ 8103 12219
+ 8074 12225
= 12226 8230
= 12225 1
+ 7898 12204
+ 7871 12229
+ 8103 12218
+ 8078 12231
= 12232 8263
= 12231 1
+ 7898 12203
+ 7875 12235
+ 8103 12217
+ 8082 12237
= 12238 8287
= 12237 1
+ 7898 12202
+ 7879 12241
+ 8103 12216
+ 8086 12243
= 12244 8320
= 12243 1
+ 7898 12201
+ 7879 12247
+ 8103 12215
+ 8086 12249
= 12250 8320
= 12249 1
+ 7898 12200
+ 7879 12253
+ 8103 12214
+ 8086 12255
= 12256 8320
= 12255 1
+ 7898 12199
+ 7883 12259
+ 8103 12213
+ 8090 12261
= 12262 8371
= 12261 1
+ 7898 12198
+ 7883 12265
+ 8103 12212
+ 8090 12267
= 12268 8371
= 12267 1
+ 7898 12197
+ 7886 12271
+ 8103 12211
+ 8093 12273
= 12274 8404
= 12273 1
+ 7898 12196
+ 7889 12277
+ 8103 12210
+ 8096 12279
= 12280 8427
= 12279 1
+ 7898 12195
+ 7889 12283
+ 8103 12209
+ 8096 12285
= 12286 8427
= 12285 1
+ 7898 12194
+ 7892 12289
+ 8103 12208
+ 8099 12291
= 12292 8459
+ 8103 8542
+ 8101 8607
= 12294 12295
spec 8616 7896 8617
spec 12296 8046 12297
refl 12290
law 12299
subst 12293 12289 8048 12298 12300
+ 8103 8459
+ 8099 8607
= 12302 12303
spec 8616 7892 8617
spec 12304 12194 12305
subst 12288 12290 12008 12301 12306
refl 12284
law 12308
subst 12287 12283 12008 12307 12309
+ 8103 8427
+ 8096 8607
= 12311 12312
spec 8616 7889 8617
spec 12313 12195 12314
subst 12282 12284 12009 12310 12315
refl 12278
law 12317
subst 12281 12277 12009 12316 12318
spec 12313 12196 12314
subst 12276 12278 12010 12319 12320
refl 12272
law 12322
subst 12275 12271 12010 12321 12323
+ 8103 8404
+ 8093 8607
= 12325 12326
spec 8616 7886 8617
spec 12327 12197 12328
subst 12270 12272 12011 12324 12329
refl 12266
law 12331
subst 12269 12265 12011 12330 12332
+ 8103 8371
+ 8090 8607
= 12334 12335
spec 8616 7883 8617
spec 12336 12198 12337
subst 12264 12266 12012 12333 12338
refl 12260
law 12340
subst 12263 12259 12012 12339 12341
spec 12336 12199 12337
subst 12258 12260 12013 12342 12343
refl 12254
law 12345
subst 12257 12253 12013 12344 12346
+ 8103 8320
+ 8086 8607
= 12348 12349
spec 8616 7879 8617
spec 12350 12200 12351
subst 12252 12254 12014 12347 12352
refl 12248
law 12354
subst 12251 12247 12014 12353 12355
spec 12350 12201 12351
subst 12246 12248 12015 12356 12357
refl 12242
law 12359
subst 12245 12241 12015 12358 12360
spec 12350 12202 12351
subst 12240 12242 12016 12361 12362
refl 12236
law 12364
subst 12239 12235 12016 12363 12365
+ 8103 8287
+ 8082 8607
= 12367 12368
spec 8616 7875 8617
spec 12369 12203 12370
subst 12234 12236 12017 12366 12371
refl 12230
law 12373
subst 12233 12229 12017 12372 12374
+ 8103 8263
+ 8078 8607
= 12376 12377
spec 8616 7871 8617
spec 12378 12204 12379
subst 12228 12230 12018 12375 12380
refl 12224
law 12382
subst 12227 12223 12018 12381 12383
+ 8103 8230
+ 8074 8607
= 12385 12386
spec 8616 7867 8617
spec 12387 12205 12388
subst 12222 12224 12019 12384 12389
+ 11856 11883
+ 7898 12391
+ 11885 11912
+ 8103 12393
= 12394 8607
= 12393 1
+ 7900 8040
+ 7900 12397
+ 7898 12398
+ 7898 12399
+ 7898 12400
+ 7896 12401
+ 7892 12402
+ 7889 12403
+ 7889 12404
+ 7886 12405
+ 7883 12406
+ 7883 12407
+ 7879 12408
+ 7879 12409
+ 7879 12410
+ 7875 12411
+ 7871 12412
+ 7867 12413
+ 7902 12414
+ 8105 8164
+ 8105 12416
+ 8103 12417
+ 8103 12418
+ 8103 12419
+ 8101 12420
+ 8099 12421
+ 8096 12422
+ 8096 12423
+ 8093 12424
+ 8090 12425
+ 8090 12426
+ 8086 12427
+ 8086 12428
+ 8086 12429
+ 8082 12430
+ 8078 12431
+ 8074 12432
+ 8107 12433
= 12434 1
+ 7902 12413
+ 7867 12436
+ 8107 12432
+ 8074 12438
= 12439 8230
= 12438 1
+ 7902 12412
+ 7871 12442
+ 8107 12431
+ 8078 12444
= 12445 8263
= 12444 1
+ 7902 12411
+ 7875 12448
+ 8107 12430
+ 8082 12450
= 12451 8287
= 12450 1
+ 7902 12410
+ 7879 12454
+ 8107 12429
+ 8086 12456
= 12457 8320
= 12456 1
+ 7902 12409
+ 7879 12460
+ 8107 12428
+ 8086 12462
= 12463 8320
= 12462 1
+ 7902 12408
+ 7879 12466
+ 8107 12427
+ 8086 12468
= 12469 8320
= 12468 1
+ 7902 12407
+ 7883 12472
+ 8107 12426
+ 8090 12474
= 12475 8371
= 12474 1
+ 7902 12406
+ 7883 12478
+ 8107 12425
+ 8090 12480
= 12481 8371
= 12480 1
+ 7902 12405
+ 7886 12484
+ 8107 12424
+ 8093 12486
= 12487 8404
= 12486 1
+ 7902 12404
+ 7889 12490
+ 8107 12423
+ 8096 12492
= 12493 8427
= 12492 1
+ 7902 12403
+ 7889 12496
+ 8107 12422
+ 8096 12498
= 12499 8427
= 12498 1
+ 7902 12402
+ 7892 12502
+ 8107 12421
+ 8099 12504
= 12505 8459
= 12504 1
+ 7902 12401
+ 7896 12508
+ 8107 12420
+ 8101 12510
= 12511 8542
= 12510 1
+ 7902 12400
+ 7898 12514
+ 8107 12419
+ 8103 12516
= 12517 8607
= 12516 1
+ 7902 12399
+ 7898 12520
+ 8107 12418
+ 8103 12522
= 12523 8607
= 12522 1
+ 7902 12398
+ 7898 12526
+ 8107 12417
+ 8103 12528
= 12529 8607
= 12528 1
+ 7902 12397
+ 7900 12532
+ 8107 12416
+ 8105 12534
= 12535 8720
+ 8107 8720
+ 8105 8785
= 12537 12538
spec 8794 7900 8795
spec 12539 8040 12540
refl 12533
law 12542
subst 12536 12532 8042 12541 12543
spec 12539 12397 12540
subst 12531 12533 8043 12544 12545
refl 12527
law 12547
subst 12530 12526 8043 12546 12548
+ 8107 8607
+ 8103 8785
= 12550 12551
spec 8794 7898 8795
spec 12552 12398 12553
subst 12525 12527 8044 12549 12554
refl 12521
law 12556
subst 12524 12520 8044 12555 12557
spec 12552 12399 12553
subst 12519 12521 8045 12558 12559
refl 12515
law 12561
subst 12518 12514 8045 12560 12562
spec 12552 12400 12553
subst 12513 12515 8046 12563 12564
refl 12509
law 12566
subst 12512 12508 8046 12565 12567
+ 8107 8542
+ 8101 8785
= 12569 12570
spec 8794 7896 8795
spec 12571 12401 12572
subst 12507 12509 12194 12568 12573
refl 12503
law 12575
subst 12506 12502 12194 12574 12576
+ 8107 8459
+ 8099 8785
= 12578 12579
spec 8794 7892 8795
spec 12580 12402 12581
subst 12501 12503 12195 12577 12582
refl 12497
law 12584
subst 12500 12496 12195 12583 12585
+ 8107 8427
+ 8096 8785
= 12587 12588
spec 8794 7889 8795
spec 12589 12403 12590
subst 12495 12497 12196 12586 12591
refl 12491
law 12593
subst 12494 12490 12196 12592 12594
spec 12589 12404 12590
subst 12489 12491 12197 12595 12596
refl 12485
law 12598
subst 12488 12484 12197 12597 12599
+ 8107 8404
+ 8093 8785
= 12601 12602
spec 8794 7886 8795
spec 12603 12405 12604
subst 12483 12485 12198 12600 12605
refl 12479
law 12607
subst 12482 12478 12198 12606 12608
+ 8107 8371
+ 8090 8785
= 12610 12611
spec 8794 7883 8795
spec 12612 12406 12613
subst 12477 12479 12199 12609 12614
refl 12473
law 12616
subst 12476 12472 12199 12615 12617
spec 12612 12407 12613
subst 12471 12473 12200 12618 12619
refl 12467
law 12621
subst 12470 12466 12200 12620 12622
+ 8107 8320
+ 8086 8785
= 12624 12625
spec 8794 7879 8795
spec 12626 12408 12627
subst 12465 12467 12201 12623 12628
refl 12461
law 12630
subst 12464 12460 12201 12629 12631
spec 12626 12409 12627
subst 12459 12461 12202 12632 12633
refl 12455
law 12635
subst 12458 12454 12202 12634 12636
spec 12626 12410 12627
subst 12453 12455 12203 12637 12638
refl 12449
law 12640
subst 12452 12448 12203 12639 12641
+ 8107 8287
+ 8082 8785
= 12643 12644
spec 8794 7875 8795
spec 12645 12411 12646
subst 12447 12449 12204 12642 12647
refl 12443
law 12649
subst 12446 12442 12204 12648 12650
+ 8107 8263
+ 8078 8785
= 12652 12653
spec 8794 7871 8795
spec 12654 12412 12655
subst 12441 12443 12205 12651 12656
refl 12437
law 12658
subst 12440 12436 12205 12657 12659
+ 8107 8230
+ 8074 8785
= 12661 12662
spec 8794 7867 8795
spec 12663 12413 12664
subst 12435 12437 12206 12660 12665
+ 7904 11883
+ 7902 12667
+ 8109 11912
+ 8107 12669
= 12670 8785
= 12669 1
+ 7904 11882
+ 7867 12673
+ 8109 11911
+ 8074 12675
= 12676 8230
= 12675 1
+ 7904 11881
+ 7871 12679
+ 8109 11910
+ 8078 12681
= 12682 8263
= 12681 1
+ 7904 11880
+ 7875 12685
+ 8109 11909
+ 8082 12687
= 12688 8287
= 12687 1
+ 7904 11879
+ 7879 12691
+ 8109 11908
+ 8086 12693
= 12694 8320
= 12693 1
+ 7904 11878
+ 7879 12697
+ 8109 11907
+ 8086 12699
= 12700 8320
= 12699 1
+ 7904 11877
+ 7879 12703
+ 8109 11906
+ 8086 12705
= 12706 8320
= 12705 1
+ 7904 11876
+ 7883 12709
+ 8109 11905
+ 8090 12711
= 12712 8371
= 12711 1
+ 7904 11875
+ 7883 12715
+ 8109 11904
+ 8090 12717
= 12718 8371
= 12717 1
+ 7904 11874
+ 7886 12721
+ 8109 11903
+ 8093 12723
= 12724 8404
= 12723 1
+ 7904 11873
+ 7889 12727
+ 8109 11902
+ 8096 12729
= 12730 8427
= 12729 1
+ 7904 11872
+ 7889 12733
+ 8109 11901
+ 8096 12735
= 12736 8427
= 12735 1
+ 7904 11871
+ 7892 12739
+ 8109 11900
+ 8099 12741
= 12742 8459
= 12741 1
+ 7904 11870
+ 7896 12745
+ 8109 11899
+ 8101 12747
= 12748 8542
= 12747 1
+ 7904 11869
+ 7898 12751
+ 8109 11898
+ 8103 12753
= 12754 8607
= 12753 1
+ 7904 11868
+ 7898 12757
+ 8109 11897
+ 8103 12759
= 12760 8607
= 12759 1
+ 7904 11867
+ 7898 12763
+ 8109 11896
+ 8103 12765
= 12766 8607
= 12765 1
+ 7904 11866
+ 7900 12769
+ 8109 11895
+ 8105 12771
= 12772 8720
= 12771 1
+ 7904 11865
+ 7900 12775
+ 8109 11894
+ 8105 12777
= 12778 8720
= 12777 1
+ 7904 11864
+ 7902 12781
+ 8109 11893
+ 8107 12783
= 12784 8785
= 12783 1
+ 7904 11863
+ 7902 12787
+ 8109 11892
+ 8107 12789
= 12790 8785
+ 8109 8785
+ 8107 8898
= 12792 12793
spec 8907 7902 8908
spec 12794 8036 12795
refl 12788
law 12797
subst 12791 12787 8038 12796 12798
spec 12794 11863 12795
subst 12786 12788 8039 12799 12800
refl 12782
law 12802
subst 12785 12781 8039 12801 12803
spec 12794 11864 12795
subst 12780 12782 8040 12804 12805
refl 12776
law 12807
subst 12779 12775 8040 12806 12808
+ 8109 8720
+ 8105 8898
= 12810 12811
spec 8907 7900 8908
spec 12812 11865 12813
subst 12774 12776 12397 12809 12814
refl 12770
law 12816
subst 12773 12769 12397 12815 12817
spec 12812 11866 12813
subst 12768 12770 12398 12818 12819
refl 12764
law 12821
subst 12767 12763 12398 12820 12822
+ 8109 8607
+ 8103 8898
= 12824 12825
spec 8907 7898 8908
spec 12826 11867 12827
subst 12762 12764 12399 12823 12828
refl 12758
law 12830
subst 12761 12757 12399 12829 12831
spec 12826 11868 12827
subst 12756 12758 12400 12832 12833
refl 12752
law 12835
subst 12755 12751 12400 12834 12836
spec 12826 11869 12827
subst 12750 12752 12401 12837 12838
refl 12746
law 12840
subst 12749 12745 12401 12839 12841
+ 8109 8542
+ 8101 8898
= 12843 12844
spec 8907 7896 8908
spec 12845 11870 12846
subst 12744 12746 12402 12842 12847
refl 12740
law 12849
subst 12743 12739 12402 12848 12850
+ 8109 8459
+ 8099 8898
= 12852 12853
spec 8907 7892 8908
spec 12854 11871 12855
subst 12738 12740 12403 12851 12856
refl 12734
law 12858
subst 12737 12733 12403 12857 12859
+ 8109 8427
+ 8096 8898
= 12861 12862
spec 8907 7889 8908
spec 12863 11872 12864
subst 12732 12734 12404 12860 12865
refl 12728
law 12867
subst 12731 12727 12404 12866 12868
spec 12863 11873 12864
subst 12726 12728 12405 12869 12870
refl 12722
law 12872
subst 12725 12721 12405 12871 12873
+ 8109 8404
+ 8093 8898
= 12875 12876
spec 8907 7886 8908
spec 12877 11874 12878
subst 12720 12722 12406 12874 12879
refl 12716
law 12881
subst 12719 12715 12406 12880 12882
+ 8109 8371
+ 8090 8898
= 12884 12885
spec 8907 7883 8908
spec 12886 11875 12887
subst 12714 12716 12407 12883 12888
refl 12710
law 12890
subst 12713 12709 12407 12889 12891
spec 12886 11876 12887
subst 12708 12710 12408 12892 12893
refl 12704
law 12895
subst 12707 12703 12408 12894 12896
+ 8109 8320
+ 8086 8898
= 12898 12899
spec 8907 7879 8908
spec 12900 11877 12901
subst 12702 12704 12409 12897 12902
refl 12698
law 12904
subst 12701 12697 12409 12903 12905
spec 12900 11878 12901
subst 12696 12698 12410 12906 12907
refl 12692
law 12909
subst 12695 12691 12410 12908 12910
spec 12900 11879 12901
subst 12690 12692 12411 12911 12912
refl 12686
law 12914
subst 12689 12685 12411 12913 12915
+ 8109 8287
+ 8082 8898
= 12917 12918
spec 8907 7875 8908
spec 12919 11880 12920
subst 12684 12686 12412 12916 12921
refl 12680
law 12923
subst 12683 12679 12412 12922 12924
+ 8109 8263
+ 8078 8898
= 12926 12927
spec 8907 7871 8908
spec 12928 11881 12929
subst 12678 12680 12413 12925 12930
refl 12674
law 12932
subst 12677 12673 12413 12931 12933
+ 8109 8230
+ 8074 8898
= 12935 12936
spec 8907 7867 8908
spec 12937 11882 12938
subst 12672 12674 12414 12934 12939
refl 12668
law 12941
subst 12671 12667 12414 12940 12942
+ 11885 1
= 12944 12793
spec 10837 7904 10838
spec 12945 11883 12946
subst 12396 12668 12415 12943 12947
subst 12396 12415 12206 12666 12948
refl 12392
law 12950
subst 12395 12391 12206 12949 12951
+ 11886 1
+ 8103 12944
= 12953 12954
spec 10907 11856 10908
spec 12955 11883 12956
subst 12193 12392 12207 12952 12957
subst 12193 12207 12019 12390 12958
refl 12189
law 12960
subst 12192 12188 12019 12959 12961
+ 11887 1
+ 8101 12953
= 12963 12964
spec 10952 11857 10953
spec 12965 11883 12966
subst 12007 12189 12020 12962 12967
subst 12007 12020 11961 12187 12968
refl 12003
law 12970
subst 12006 12002 11961 12969 12971
+ 11888 1
+ 8086 12963
= 12973 12974
spec 11057 11858 11058
spec 12975 11883 12976
subst 11958 12003 11962 12972 12977
subst 11958 11962 11928 12001 12978
refl 11954
law 12980
subst 11957 11953 11928 12979 12981
+ 11889 1
+ 8082 12973
= 12983 12984
spec 11102 11859 11103
spec 12985 11883 12986
subst 11926 11954 11929 12982 12987
subst 11926 11929 8063 11952 12988
refl 11922
law 12990
subst 11925 11921 8063 12989 12991
+ 11890 1
+ 8074 12983
= 12993 12994
spec 11142 11860 11143
spec 12995 11883 12996
subst 11920 11922 8064 12992 12997
refl 11916
law 12999
subst 11919 11915 8064 12998 13000
+ 11891 1
+ 7922 12993
= 13002 13003
spec 11167 11861 11168
spec 13004 11883 13005
subst 11914 11916 8065 13001 13006
* 11826 11839
* 11838 11839
+ 13008 13009
* 2362 11853
* 11852 11853
+ 13011 13012
= 13013 1
+ 11862 13009
+ 11891 13012
= 13016 13002
= 13012 1
+ 7904 7906
+ 7900 13019
+ 7898 13020
+ 7883 13021
+ 7879 13022
+ 7871 13023
+ 7867 13024
+ 7904 8028
+ 7904 13026
+ 7904 13027
+ 7904 13028
+ 7904 13029
+ 7904 13030
+ 7902 13031
+ 7902 13032
+ 7902 13033
+ 7900 13034
+ 7898 13035
+ 7898 13036
+ 7896 13037
+ 7892 13038
+ 7889 13039
+ 7889 13040
+ 7886 13041
+ 7883 13042
+ 7879 13043
+ 7879 13044
+ 7875 13045
+ 13025 13046
+ 8109 8111
+ 8105 13048
+ 8103 13049
+ 8090 13050
+ 8086 13051
+ 8078 13052
+ 8074 13053
+ 8109 8152
+ 8109 13055
+ 8109 13056
+ 8109 13057
+ 8109 13058
+ 8109 13059
+ 8107 13060
+ 8107 13061
+ 8107 13062
+ 8105 13063
+ 8103 13064
+ 8103 13065
+ 8101 13066
+ 8099 13067
+ 8096 13068
+ 8096 13069
+ 8093 13070
+ 8090 13071
+ 8086 13072
+ 8086 13073
+ 8082 13074
+ 13054 13075
= 13076 1
+ 13024 13046
+ 7867 13078
+ 13053 13075
+ 8074 13080
= 13081 8230
= 13080 1
+ 13023 13046
+ 7871 13084
+ 13052 13075
+ 8078 13086
= 13087 8263
= 13086 1
+ 7875 11879
+ 7879 13090
spec 11981 11879 11982
+ 13022 13046
+ 7879 13093
+ 13051 13075
+ 8086 13095
= 13096 8320
= 13095 1
+ 7879 11876
+ 7879 13099
+ 7875 13100
+ 7883 13101
+ 8086 11905
+ 8086 13103
+ 8082 13104
+ 8090 13105
= 13106 1
+ 7883 13100
+ 7875 13108
+ 8090 13104
+ 8082 13110
= 13111 8287
= 13110 1
+ 7883 13099
+ 7879 13114
+ 8090 13103
+ 8086 13116
= 13117 8320
+ 8090 8320
+ 8086 8371
= 13119 13120
spec 8382 7879 8383
spec 13121 11876 13122
refl 13115
law 13124
subst 13118 13114 11878 13123 13125
spec 13121 13099 13122
subst 13113 13115 11879 13126 13127
refl 13109
law 13129
subst 13112 13108 11879 13128 13130
+ 8090 8287
+ 8082 8371
= 13132 13133
spec 8382 7875 8383
spec 13134 13100 13135
subst 13107 13109 13090 13131 13136
+ 13021 13046
+ 7883 13138
+ 13050 13075
+ 8090 13140
= 13141 8371
= 13140 1
+ 7896 11869
+ 7892 13144
+ 7889 13145
+ 7889 13146
+ 7886 13147
+ 7883 13148
+ 7879 13149
+ 7879 13150
+ 7875 13151
+ 7898 13152
+ 8101 11898
+ 8099 13154
+ 8096 13155
+ 8096 13156
+ 8093 13157
+ 8090 13158
+ 8086 13159
+ 8086 13160
+ 8082 13161
+ 8103 13162
= 13163 1
+ 7898 13151
+ 7875 13165
+ 8103 13161
+ 8082 13167
= 13168 8287
= 13167 1
+ 7898 13150
+ 7879 13171
+ 8103 13160
+ 8086 13173
= 13174 8320
= 13173 1
+ 7898 13149
+ 7879 13177
+ 8103 13159
+ 8086 13179
= 13180 8320
= 13179 1
+ 7898 13148
+ 7883 13183
+ 8103 13158
+ 8090 13185
= 13186 8371
= 13185 1
+ 7898 13147
+ 7886 13189
+ 8103 13157
+ 8093 13191
= 13192 8404
= 13191 1
+ 7898 13146
+ 7889 13195
+ 8103 13156
+ 8096 13197
= 13198 8427
= 13197 1
+ 7898 13145
+ 7889 13201
+ 8103 13155
+ 8096 13203
= 13204 8427
= 13203 1
+ 7898 13144
+ 7892 13207
+ 8103 13154
+ 8099 13209
= 13210 8459
spec 12296 11869 12297
refl 13208
law 13213
subst 13211 13207 11871 13212 13214
spec 12304 13144 12305
subst 13206 13208 11872 13215 13216
refl 13202
law 13218
subst 13205 13201 11872 13217 13219
spec 12313 13145 12314
subst 13200 13202 11873 13220 13221
refl 13196
law 13223
subst 13199 13195 11873 13222 13224
spec 12313 13146 12314
subst 13194 13196 11874 13225 13226
refl 13190
law 13228
subst 13193 13189 11874 13227 13229
spec 12327 13147 12328
subst 13188 13190 11875 13230 13231
refl 13184
law 13233
subst 13187 13183 11875 13232 13234
spec 12336 13148 12337
subst 13182 13184 11876 13235 13236
refl 13178
law 13238
subst 13181 13177 11876 13237 13239
spec 12350 13149 12351
subst 13176 13178 13099 13240 13241
refl 13172
law 13243
subst 13175 13171 13099 13242 13244
spec 12350 13150 12351
subst 13170 13172 13100 13245 13246
refl 13166
law 13248
subst 13169 13165 13100 13247 13249
spec 12369 13151 12370
subst 13164 13166 13101 13250 13251
+ 13020 13046
+ 7898 13253
+ 13049 13075
+ 8103 13255
= 13256 8607
= 13255 1
+ 7898 11866
+ 7898 13259
+ 7896 13260
+ 7892 13261
+ 7889 13262
+ 7889 13263
+ 7886 13264
+ 7883 13265
+ 7879 13266
+ 7879 13267
+ 7875 13268
+ 7900 13269
+ 8103 11895
+ 8103 13271
+ 8101 13272
+ 8099 13273
+ 8096 13274
+ 8096 13275
+ 8093 13276
+ 8090 13277
+ 8086 13278
+ 8086 13279
+ 8082 13280
+ 8105 13281
= 13282 1
+ 7900 13268
+ 7875 13284
+ 8105 13280
+ 8082 13286
= 13287 8287
= 13286 1
+ 7900 13267
+ 7879 13290
+ 8105 13279
+ 8086 13292
= 13293 8320
= 13292 1
+ 7900 13266
+ 7879 13296
+ 8105 13278
+ 8086 13298
= 13299 8320
= 13298 1
+ 7900 13265
+ 7883 13302
+ 8105 13277
+ 8090 13304
= 13305 8371
= 13304 1
+ 7900 13264
+ 7886 13308
+ 8105 13276
+ 8093 13310
= 13311 8404
= 13310 1
+ 7900 13263
+ 7889 13314
+ 8105 13275
+ 8096 13316
= 13317 8427
= 13316 1
+ 7900 13262
+ 7889 13320
+ 8105 13274
+ 8096 13322
= 13323 8427
= 13322 1
+ 7900 13261
+ 7892 13326
+ 8105 13273
+ 8099 13328
= 13329 8459
= 13328 1
+ 7900 13260
+ 7896 13332
+ 8105 13272
+ 8101 13334
= 13335 8542
= 13334 1
+ 7900 13259
+ 7898 13338
+ 8105 13271
+ 8103 13340
= 13341 8607
+ 8105 8607
+ 8103 8720
= 13343 13344
spec 8729 7898 8730
spec 13345 11866 13346
refl 13339
law 13348
subst 13342 13338 11868 13347 13349
spec 13345 13259 13346
subst 13337 13339 11869 13350 13351
refl 13333
law 13353
subst 13336 13332 11869 13352 13354
+ 8105 8542
+ 8101 8720
= 13356 13357
spec 8729 7896 8730
spec 13358 13260 13359
subst 13331 13333 13144 13355 13360
refl 13327
law 13362
subst 13330 13326 13144 13361 13363
+ 8105 8459
+ 8099 8720
= 13365 13366
spec 8729 7892 8730
spec 13367 13261 13368
subst 13325 13327 13145 13364 13369
refl 13321
law 13371
subst 13324 13320 13145 13370 13372
+ 8105 8427
+ 8096 8720
= 13374 13375
spec 8729 7889 8730
spec 13376 13262 13377
subst 13319 13321 13146 13373 13378
refl 13315
law 13380
subst 13318 13314 13146 13379 13381
spec 13376 13263 13377
subst 13313 13315 13147 13382 13383
refl 13309
law 13385
subst 13312 13308 13147 13384 13386
+ 8105 8404
+ 8093 8720
= 13388 13389
spec 8729 7886 8730
spec 13390 13264 13391
subst 13307 13309 13148 13387 13392
refl 13303
law 13394
subst 13306 13302 13148 13393 13395
+ 8105 8371
+ 8090 8720
= 13397 13398
spec 8729 7883 8730
spec 13399 13265 13400
subst 13301 13303 13149 13396 13401
refl 13297
law 13403
subst 13300 13296 13149 13402 13404
+ 8105 8320
+ 8086 8720
= 13406 13407
spec 8729 7879 8730
spec 13408 13266 13409
subst 13295 13297 13150 13405 13410
refl 13291
law 13412
subst 13294 13290 13150 13411 13413
spec 13408 13267 13409
subst 13289 13291 13151 13414 13415
refl 13285
law 13417
subst 13288 13284 13151 13416 13418
+ 8105 8287
+ 8082 8720
= 13420 13421
spec 8729 7875 8730
spec 13422 13268 13423
subst 13283 13285 13152 13419 13424
+ 13019 13046
+ 7900 13426
+ 13048 13075
+ 8105 13428
= 13429 8720
= 13428 1
+ 7902 8035
+ 7902 13432
+ 7902 13433
+ 7900 13434
+ 7898 13435
+ 7898 13436
+ 7896 13437
+ 7892 13438
+ 7889 13439
+ 7889 13440
+ 7886 13441
+ 7883 13442
+ 7879 13443
+ 7879 13444
+ 7875 13445
+ 7904 13446
+ 8107 8159
+ 8107 13448
+ 8107 13449
+ 8105 13450
+ 8103 13451
+ 8103 13452
+ 8101 13453
+ 8099 13454
+ 8096 13455
+ 8096 13456
+ 8093 13457
+ 8090 13458
+ 8086 13459
+ 8086 13460
+ 8082 13461
+ 8109 13462
= 13463 1
+ 7904 13445
+ 7875 13465
+ 8109 13461
+ 8082 13467
= 13468 8287
= 13467 1
+ 7904 13444
+ 7879 13471
+ 8109 13460
+ 8086 13473
= 13474 8320
= 13473 1
+ 7904 13443
+ 7879 13477
+ 8109 13459
+ 8086 13479
= 13480 8320
= 13479 1
+ 7904 13442
+ 7883 13483
+ 8109 13458
+ 8090 13485
= 13486 8371
= 13485 1
+ 7904 13441
+ 7886 13489
+ 8109 13457
+ 8093 13491
= 13492 8404
= 13491 1
+ 7904 13440
+ 7889 13495
+ 8109 13456
+ 8096 13497
= 13498 8427
= 13497 1
+ 7904 13439
+ 7889 13501
+ 8109 13455
+ 8096 13503
= 13504 8427
= 13503 1
+ 7904 13438
+ 7892 13507
+ 8109 13454
+ 8099 13509
= 13510 8459
= 13509 1
+ 7904 13437
+ 7896 13513
+ 8109 13453
+ 8101 13515
= 13516 8542
= 13515 1
+ 7904 13436
+ 7898 13519
+ 8109 13452
+ 8103 13521
= 13522 8607
= 13521 1
+ 7904 13435
+ 7898 13525
+ 8109 13451
+ 8103 13527
= 13528 8607
= 13527 1
+ 7904 13434
+ 7900 13531
+ 8109 13450
+ 8105 13533
= 13534 8720
= 13533 1
+ 7904 13433
+ 7902 13537
+ 8109 13449
+ 8107 13539
= 13540 8785
= 13539 1
+ 7904 13432
+ 7902 13543
+ 8109 13448
+ 8107 13545
= 13546 8785
spec 12794 8035 12795
refl 13544
law 13549
subst 13547 13543 11863 13548 13550
spec 12794 13432 12795
subst 13542 13544 11864 13551 13552
refl 13538
law 13554
subst 13541 13537 11864 13553 13555
spec 12794 13433 12795
subst 13536 13538 11865 13556 13557
refl 13532
law 13559
subst 13535 13531 11865 13558 13560
spec 12812 13434 12813
subst 13530 13532 11866 13561 13562
refl 13526
law 13564
subst 13529 13525 11866 13563 13565
spec 12826 13435 12827
subst 13524 13526 13259 13566 13567
refl 13520
law 13569
subst 13523 13519 13259 13568 13570
spec 12826 13436 12827
subst 13518 13520 13260 13571 13572
refl 13514
law 13574
subst 13517 13513 13260 13573 13575
spec 12845 13437 12846
subst 13512 13514 13261 13576 13577
refl 13508
law 13579
subst 13511 13507 13261 13578 13580
spec 12854 13438 12855
subst 13506 13508 13262 13581 13582
refl 13502
law 13584
subst 13505 13501 13262 13583 13585
spec 12863 13439 12864
subst 13500 13502 13263 13586 13587
refl 13496
law 13589
subst 13499 13495 13263 13588 13590
spec 12863 13440 12864
subst 13494 13496 13264 13591 13592
refl 13490
law 13594
subst 13493 13489 13264 13593 13595
spec 12877 13441 12878
subst 13488 13490 13265 13596 13597
refl 13484
law 13599
subst 13487 13483 13265 13598 13600
spec 12886 13442 12887
subst 13482 13484 13266 13601 13602
refl 13478
law 13604
subst 13481 13477 13266 13603 13605
spec 12900 13443 12901
subst 13476 13478 13267 13606 13607
refl 13472
law 13609
subst 13475 13471 13267 13608 13610
spec 12900 13444 12901
subst 13470 13472 13268 13611 13612
refl 13466
law 13614
subst 13469 13465 13268 13613 13615
spec 12919 13445 12920
subst 13464 13466 13269 13616 13617
+ 7906 13046
+ 7904 13619
+ 8111 13075
+ 8109 13621
= 13622 8898
= 13621 1
+ 7906 13045
+ 7875 13625
+ 8111 13074
+ 8082 13627
= 13628 8287
= 13627 1
+ 7906 13044
+ 7879 13631
+ 8111 13073
+ 8086 13633
= 13634 8320
= 13633 1
+ 7906 13043
+ 7879 13637
+ 8111 13072
+ 8086 13639
= 13640 8320
= 13639 1
+ 7906 13042
+ 7883 13643
+ 8111 13071
+ 8090 13645
= 13646 8371
= 13645 1
+ 7906 13041
+ 7886 13649
+ 8111 13070
+ 8093 13651
= 13652 8404
= 13651 1
+ 7906 13040
+ 7889 13655
+ 8111 13069
+ 8096 13657
= 13658 8427
= 13657 1
+ 7906 13039
+ 7889 13661
+ 8111 13068
+ 8096 13663
= 13664 8427
= 13663 1
+ 7906 13038
+ 7892 13667
+ 8111 13067
+ 8099 13669
= 13670 8459
= 13669 1
+ 7906 13037
+ 7896 13673
+ 8111 13066
+ 8101 13675
= 13676 8542
= 13675 1
+ 7906 13036
+ 7898 13679
+ 8111 13065
+ 8103 13681
= 13682 8607
= 13681 1
+ 7906 13035
+ 7898 13685
+ 8111 13064
+ 8103 13687
= 13688 8607
= 13687 1
+ 7906 13034
+ 7900 13691
+ 8111 13063
+ 8105 13693
= 13694 8720
= 13693 1
+ 7906 13033
+ 7902 13697
+ 8111 13062
+ 8107 13699
= 13700 8785
= 13699 1
+ 7906 13032
+ 7902 13703
+ 8111 13061
+ 8107 13705
= 13706 8785
= 13705 1
+ 7906 13031
+ 7902 13709
+ 8111 13060
+ 8107 13711
= 13712 8785
= 13711 1
+ 7906 13030
+ 7904 13715
+ 8111 13059
+ 8109 13717
= 13718 8898
= 13717 1
+ 7906 13029
+ 7904 13721
+ 8111 13058
+ 8109 13723
= 13724 8898
= 13723 1
+ 7906 13028
+ 7904 13727
+ 8111 13057
+ 8109 13729
= 13730 8898
= 13729 1
+ 7906 13027
+ 7904 13733
+ 8111 13056
+ 8109 13735
= 13736 8898
= 13735 1
+ 7906 13026
+ 7904 13739
+ 8111 13055
+ 8109 13741
= 13742 8898
+ 8111 8898
+ 8109 9107
= 13744 13745
spec 9116 7904 9117
spec 13746 8028 13747
refl 13740
law 13749
subst 13743 13739 8030 13748 13750
spec 13746 13026 13747
subst 13738 13740 8031 13751 13752
refl 13734
law 13754
subst 13737 13733 8031 13753 13755
spec 13746 13027 13747
subst 13732 13734 8032 13756 13757
refl 13728
law 13759
subst 13731 13727 8032 13758 13760
spec 13746 13028 13747
subst 13726 13728 8033 13761 13762
refl 13722
law 13764
subst 13725 13721 8033 13763 13765
spec 13746 13029 13747
subst 13720 13722 8034 13766 13767
refl 13716
law 13769
subst 13719 13715 8034 13768 13770
spec 13746 13030 13747
subst 13714 13716 8035 13771 13772
refl 13710
law 13774
subst 13713 13709 8035 13773 13775
+ 8111 8785
+ 8107 9107
= 13777 13778
spec 9116 7902 9117
spec 13779 13031 13780
subst 13708 13710 13432 13776 13781
refl 13704
law 13783
subst 13707 13703 13432 13782 13784
spec 13779 13032 13780
subst 13702 13704 13433 13785 13786
refl 13698
law 13788
subst 13701 13697 13433 13787 13789
spec 13779 13033 13780
subst 13696 13698 13434 13790 13791
refl 13692
law 13793
subst 13695 13691 13434 13792 13794
+ 8111 8720
+ 8105 9107
= 13796 13797
spec 9116 7900 9117
spec 13798 13034 13799
subst 13690 13692 13435 13795 13800
refl 13686
law 13802
subst 13689 13685 13435 13801 13803
+ 8111 8607
+ 8103 9107
= 13805 13806
spec 9116 7898 9117
spec 13807 13035 13808
subst 13684 13686 13436 13804 13809
refl 13680
law 13811
subst 13683 13679 13436 13810 13812
spec 13807 13036 13808
subst 13678 13680 13437 13813 13814
refl 13674
law 13816
subst 13677 13673 13437 13815 13817
+ 8111 8542
+ 8101 9107
= 13819 13820
spec 9116 7896 9117
spec 13821 13037 13822
subst 13672 13674 13438 13818 13823
refl 13668
law 13825
subst 13671 13667 13438 13824 13826
+ 8111 8459
+ 8099 9107
= 13828 13829
spec 9116 7892 9117
spec 13830 13038 13831
subst 13666 13668 13439 13827 13832
refl 13662
law 13834
subst 13665 13661 13439 13833 13835
+ 8111 8427
+ 8096 9107
= 13837 13838
spec 9116 7889 9117
spec 13839 13039 13840
subst 13660 13662 13440 13836 13841
refl 13656
law 13843
subst 13659 13655 13440 13842 13844
spec 13839 13040 13840
subst 13654 13656 13441 13845 13846
refl 13650
law 13848
subst 13653 13649 13441 13847 13849
+ 8111 8404
+ 8093 9107
= 13851 13852
spec 9116 7886 9117
spec 13853 13041 13854
subst 13648 13650 13442 13850 13855
refl 13644
law 13857
subst 13647 13643 13442 13856 13858
+ 8111 8371
+ 8090 9107
= 13860 13861
spec 9116 7883 9117
spec 13862 13042 13863
subst 13642 13644 13443 13859 13864
refl 13638
law 13866
subst 13641 13637 13443 13865 13867
+ 8111 8320
+ 8086 9107
= 13869 13870
spec 9116 7879 9117
spec 13871 13043 13872
subst 13636 13638 13444 13868 13873
refl 13632
law 13875
subst 13635 13631 13444 13874 13876
spec 13871 13044 13872
subst 13630 13632 13445 13877 13878
refl 13626
law 13880
subst 13629 13625 13445 13879 13881
+ 8111 8287
+ 8082 9107
= 13883 13884
spec 9116 7875 9117
spec 13885 13045 13886
subst 13624 13626 13446 13882 13887
refl 13620
law 13889
subst 13623 13619 13446 13888 13890
+ 13048 1
= 13892 13745
spec 10752 7906 10753
spec 13893 13046 13894
subst 13431 13620 13447 13891 13895
subst 13431 13447 13269 13618 13896
refl 13427
law 13898
subst 13430 13426 13269 13897 13899
+ 13049 1
+ 8105 13892
= 13901 13902
spec 10882 13019 10883
spec 13903 13046 13904
subst 13258 13427 13270 13900 13905
subst 13258 13270 13152 13425 13906
refl 13254
law 13908
subst 13257 13253 13152 13907 13909
+ 13050 1
+ 8103 13901
= 13911 13912
spec 10907 13020 10908
spec 13913 13046 13914
subst 13143 13254 13153 13910 13915
subst 13143 13153 13101 13252 13916
refl 13139
law 13918
subst 13142 13138 13101 13917 13919
+ 13051 1
+ 8090 13911
= 13921 13922
spec 11032 13021 11033
spec 13923 13046 13924
subst 13098 13139 13102 13920 13925
subst 13098 13102 13090 13137 13926
refl 13094
law 13928
subst 13097 13093 13090 13927 13929
+ 13052 1
+ 8086 13921
= 13931 13932
spec 11057 13022 11058
spec 13933 13046 13934
subst 13089 13094 13091 13930 13935
subst 13089 13091 11881 13092 13936
refl 13085
law 13938
subst 13088 13084 11881 13937 13939
+ 13053 1
+ 8078 13931
= 13941 13942
spec 11127 13023 11128
spec 13943 13046 13944
subst 13083 13085 11882 13940 13945
refl 13079
law 13947
subst 13082 13078 11882 13946 13948
+ 13054 1
+ 8074 13941
= 13950 13951
spec 11142 13024 11143
spec 13952 13046 13953
subst 13077 13079 11883 13949 13954
* 11827 11839
* 11837 11839
+ 13956 13957
* 11841 11853
* 11851 11853
+ 13959 13960
= 13961 1
+ 13025 13957
+ 13054 13960
= 13964 13950
= 13960 1
+ 7908 7910
+ 7904 13967
+ 7902 13968
+ 7889 13969
+ 7886 13970
+ 7879 13971
+ 7875 13972
+ 7908 8022
+ 7906 13974
+ 7906 13975
+ 7906 13976
+ 7904 13977
+ 7904 13978
+ 7904 13979
+ 7904 13980
+ 7904 13981
+ 7902 13982
+ 7902 13983
+ 7900 13984
+ 7898 13985
+ 7898 13986
+ 7896 13987
+ 7892 13988
+ 7889 13989
+ 7883 13990
+ 7879 13991
+ 13973 13992
+ 8113 8115
+ 8109 13994
+ 8107 13995
+ 8096 13996
+ 8093 13997
+ 8086 13998
+ 8082 13999
+ 8113 8146
+ 8111 14001
+ 8111 14002
+ 8111 14003
+ 8109 14004
+ 8109 14005
+ 8109 14006
+ 8109 14007
+ 8109 14008
+ 8107 14009
+ 8107 14010
+ 8105 14011
+ 8103 14012
+ 8103 14013
+ 8101 14014
+ 8099 14015
+ 8096 14016
+ 8090 14017
+ 8086 14018
+ 14000 14019
= 14020 1
+ 13972 13992
+ 7875 14022
+ 13999 14019
+ 8082 14024
= 14025 8287
= 14024 1
+ 13971 13992
+ 7879 14028
+ 13998 14019
+ 8086 14030
= 14031 8320
= 14030 1
+ 7883 13041
+ 7879 14034
+ 7886 14035
+ 8090 13070
+ 8086 14037
+ 8093 14038
= 14039 1
+ 7886 14034
+ 7879 14041
+ 8093 14037
+ 8086 14043
= 14044 8320
+ 8093 8371
+ 8090 8404
= 14046 14047
spec 8414 7883 8415
spec 14048 13041 14049
refl 14042
law 14051
subst 14045 14041 13043 14050 14052
+ 8093 8320
+ 8086 8404
= 14054 14055
spec 8414 7879 8415
spec 14056 14034 14057
subst 14040 14042 13044 14053 14058
+ 13970 13992
+ 7886 14060
+ 13997 14019
+ 8093 14062
= 14063 8404
= 14062 1
+ 7883 13040
+ 7879 14066
+ 7889 14067
+ 8090 13069
+ 8086 14069
+ 8096 14070
= 14071 1
+ 7889 14066
+ 7879 14073
+ 8096 14069
+ 8086 14075
= 14076 8320
+ 8096 8371
+ 8090 8427
= 14078 14079
spec 8437 7883 8438
spec 14080 13040 14081
refl 14074
law 14083
subst 14077 14073 14034 14082 14084
+ 8096 8320
+ 8086 8427
= 14086 14087
spec 8437 7879 8438
spec 14088 14066 14089
subst 14072 14074 14035 14085 14090
+ 13969 13992
+ 7889 14092
+ 13996 14019
+ 8096 14094
= 14095 8427
= 14094 1
+ 7900 13033
+ 7898 14098
+ 7898 14099
+ 7896 14100
+ 7892 14101
+ 7889 14102
+ 7883 14103
+ 7879 14104
+ 7902 14105
+ 8105 13062
+ 8103 14107
+ 8103 14108
+ 8101 14109
+ 8099 14110
+ 8096 14111
+ 8090 14112
+ 8086 14113
+ 8107 14114
= 14115 1
+ 7902 14104
+ 7879 14117
+ 8107 14113
+ 8086 14119
= 14120 8320
= 14119 1
+ 7902 14103
+ 7883 14123
+ 8107 14112
+ 8090 14125
= 14126 8371
= 14125 1
+ 7902 14102
+ 7889 14129
+ 8107 14111
+ 8096 14131
= 14132 8427
= 14131 1
+ 7902 14101
+ 7892 14135
+ 8107 14110
+ 8099 14137
= 14138 8459
= 14137 1
+ 7902 14100
+ 7896 14141
+ 8107 14109
+ 8101 14143
= 14144 8542
= 14143 1
+ 7902 14099
+ 7898 14147
+ 8107 14108
+ 8103 14149
= 14150 8607
= 14149 1
+ 7902 14098
+ 7898 14153
+ 8107 14107
+ 8103 14155
= 14156 8607
spec 12539 13033 12540
refl 14154
law 14159
subst 14157 14153 13035 14158 14160
spec 12552 14098 12553
subst 14152 14154 13036 14161 14162
refl 14148
law 14164
subst 14151 14147 13036 14163 14165
spec 12552 14099 12553
subst 14146 14148 13037 14166 14167
refl 14142
law 14169
subst 14145 14141 13037 14168 14170
spec 12571 14100 12572
subst 14140 14142 13038 14171 14172
refl 14136
law 14174
subst 14139 14135 13038 14173 14175
spec 12580 14101 12581
subst 14134 14136 13039 14176 14177
refl 14130
law 14179
subst 14133 14129 13039 14178 14180
spec 12589 14102 12590
subst 14128 14130 13040 14181 14182
refl 14124
law 14184
subst 14127 14123 13040 14183 14185
spec 12612 14103 12613
subst 14122 14124 14066 14186 14187
refl 14118
law 14189
subst 14121 14117 14066 14188 14190
spec 12626 14104 12627
subst 14116 14118 14067 14191 14192
+ 13968 13992
+ 7902 14194
+ 13995 14019
+ 8107 14196
= 14197 8785
= 14196 1
+ 7902 13030
+ 7902 14200
+ 7900 14201
+ 7898 14202
+ 7898 14203
+ 7896 14204
+ 7892 14205
+ 7889 14206
+ 7883 14207
+ 7879 14208
+ 7904 14209
+ 8107 13059
+ 8107 14211
+ 8105 14212
+ 8103 14213
+ 8103 14214
+ 8101 14215
+ 8099 14216
+ 8096 14217
+ 8090 14218
+ 8086 14219
+ 8109 14220
= 14221 1
+ 7904 14208
+ 7879 14223
+ 8109 14219
+ 8086 14225
= 14226 8320
= 14225 1
+ 7904 14207
+ 7883 14229
+ 8109 14218
+ 8090 14231
= 14232 8371
= 14231 1
+ 7904 14206
+ 7889 14235
+ 8109 14217
+ 8096 14237
= 14238 8427
= 14237 1
+ 7904 14205
+ 7892 14241
+ 8109 14216
+ 8099 14243
= 14244 8459
= 14243 1
+ 7904 14204
+ 7896 14247
+ 8109 14215
+ 8101 14249
= 14250 8542
= 14249 1
+ 7904 14203
+ 7898 14253
+ 8109 14214
+ 8103 14255
= 14256 8607
= 14255 1
+ 7904 14202
+ 7898 14259
+ 8109 14213
+ 8103 14261
= 14262 8607
= 14261 1
+ 7904 14201
+ 7900 14265
+ 8109 14212
+ 8105 14267
= 14268 8720
= 14267 1
+ 7904 14200
+ 7902 14271
+ 8109 14211
+ 8107 14273
= 14274 8785
spec 12794 13030 12795
refl 14272
law 14277
subst 14275 14271 13032 14276 14278
spec 12794 14200 12795
subst 14270 14272 13033 14279 14280
refl 14266
law 14282
subst 14269 14265 13033 14281 14283
spec 12812 14201 12813
subst 14264 14266 14098 14284 14285
refl 14260
law 14287
subst 14263 14259 14098 14286 14288
spec 12826 14202 12827
subst 14258 14260 14099 14289 14290
refl 14254
law 14292
subst 14257 14253 14099 14291 14293
spec 12826 14203 12827
subst 14252 14254 14100 14294 14295
refl 14248
law 14297
subst 14251 14247 14100 14296 14298
spec 12845 14204 12846
subst 14246 14248 14101 14299 14300
refl 14242
law 14302
subst 14245 14241 14101 14301 14303
spec 12854 14205 12855
subst 14240 14242 14102 14304 14305
refl 14236
law 14307
subst 14239 14235 14102 14306 14308
spec 12863 14206 12864
subst 14234 14236 14103 14309 14310
refl 14230
law 14312
subst 14233 14229 14103 14311 14313
spec 12886 14207 12887
subst 14228 14230 14104 14314 14315
refl 14224
law 14317
subst 14227 14223 14104 14316 14318
spec 12900 14208 12901
subst 14222 14224 14105 14319 14320
+ 13967 13992
+ 7904 14322
+ 13994 14019
+ 8109 14324
= 14325 8898
= 14324 1
+ 7906 8024
+ 7906 14328
+ 7906 14329
+ 7904 14330
+ 7904 14331
+ 7904 14332
+ 7904 14333
+ 7904 14334
+ 7902 14335
+ 7902 14336
+ 7900 14337
+ 7898 14338
+ 7898 14339
+ 7896 14340
+ 7892 14341
+ 7889 14342
+ 7883 14343
+ 7879 14344
+ 7908 14345
+ 8111 8148
+ 8111 14347
+ 8111 14348
+ 8109 14349
+ 8109 14350
+ 8109 14351
+ 8109 14352
+ 8109 14353
+ 8107 14354
+ 8107 14355
+ 8105 14356
+ 8103 14357
+ 8103 14358
+ 8101 14359
+ 8099 14360
+ 8096 14361
+ 8090 14362
+ 8086 14363
+ 8113 14364
= 14365 1
+ 7908 14344
+ 7879 14367
+ 8113 14363
+ 8086 14369
= 14370 8320
= 14369 1
+ 7908 14343
+ 7883 14373
+ 8113 14362
+ 8090 14375
= 14376 8371
= 14375 1
+ 7908 14342
+ 7889 14379
+ 8113 14361
+ 8096 14381
= 14382 8427
= 14381 1
+ 7908 14341
+ 7892 14385
+ 8113 14360
+ 8099 14387
= 14388 8459
= 14387 1
+ 7908 14340
+ 7896 14391
+ 8113 14359
+ 8101 14393
= 14394 8542
= 14393 1
+ 7908 14339
+ 7898 14397
+ 8113 14358
+ 8103 14399
= 14400 8607
= 14399 1
+ 7908 14338
+ 7898 14403
+ 8113 14357
+ 8103 14405
= 14406 8607
= 14405 1
+ 7908 14337
+ 7900 14409
+ 8113 14356
+ 8105 14411
= 14412 8720
= 14411 1
+ 7908 14336
+ 7902 14415
+ 8113 14355
+ 8107 14417
= 14418 8785
= 14417 1
+ 7908 14335
+ 7902 14421
+ 8113 14354
+ 8107 14423
= 14424 8785
= 14423 1
+ 7908 14334
+ 7904 14427
+ 8113 14353
+ 8109 14429
= 14430 8898
= 14429 1
+ 7908 14333
+ 7904 14433
+ 8113 14352
+ 8109 14435
= 14436 8898
= 14435 1
+ 7908 14332
+ 7904 14439
+ 8113 14351
+ 8109 14441
= 14442 8898
= 14441 1
+ 7908 14331
+ 7904 14445
+ 8113 14350
+ 8109 14447
= 14448 8898
= 14447 1
+ 7908 14330
+ 7904 14451
+ 8113 14349
+ 8109 14453
= 14454 8898
= 14453 1
+ 7908 14329
+ 7906 14457
+ 8113 14348
+ 8111 14459
= 14460 9107
= 14459 1
+ 7908 14328
+ 7906 14463
+ 8113 14347
+ 8111 14465
= 14466 9107
+ 8113 9107
+ 8111 9220
= 14468 14469
spec 9229 7906 9230
spec 14470 8024 14471
refl 14464
law 14473
subst 14467 14463 8026 14472 14474
spec 14470 14328 14471
subst 14462 14464 8027 14475 14476
refl 14458
law 14478
subst 14461 14457 8027 14477 14479
spec 14470 14329 14471
subst 14456 14458 8028 14480 14481
refl 14452
law 14483
subst 14455 14451 8028 14482 14484
+ 8113 8898
+ 8109 9220
= 14486 14487
spec 9229 7904 9230
spec 14488 14330 14489
subst 14450 14452 13026 14485 14490
refl 14446
law 14492
subst 14449 14445 13026 14491 14493
spec 14488 14331 14489
subst 14444 14446 13027 14494 14495
refl 14440
law 14497
subst 14443 14439 13027 14496 14498
spec 14488 14332 14489
subst 14438 14440 13028 14499 14500
refl 14434
law 14502
subst 14437 14433 13028 14501 14503
spec 14488 14333 14489
subst 14432 14434 13029 14504 14505
refl 14428
law 14507
subst 14431 14427 13029 14506 14508
spec 14488 14334 14489
subst 14426 14428 13030 14509 14510
refl 14422
law 14512
subst 14425 14421 13030 14511 14513
+ 8113 8785
+ 8107 9220
= 14515 14516
spec 9229 7902 9230
spec 14517 14335 14518
subst 14420 14422 14200 14514 14519
refl 14416
law 14521
subst 14419 14415 14200 14520 14522
spec 14517 14336 14518
subst 14414 14416 14201 14523 14524
refl 14410
law 14526
subst 14413 14409 14201 14525 14527
+ 8113 8720
+ 8105 9220
= 14529 14530
spec 9229 7900 9230
spec 14531 14337 14532
subst 14408 14410 14202 14528 14533
refl 14404
law 14535
subst 14407 14403 14202 14534 14536
+ 8113 8607
+ 8103 9220
= 14538 14539
spec 9229 7898 9230
spec 14540 14338 14541
subst 14402 14404 14203 14537 14542
refl 14398
law 14544
subst 14401 14397 14203 14543 14545
spec 14540 14339 14541
subst 14396 14398 14204 14546 14547
refl 14392
law 14549
subst 14395 14391 14204 14548 14550
+ 8113 8542
+ 8101 9220
= 14552 14553
spec 9229 7896 9230
spec 14554 14340 14555
subst 14390 14392 14205 14551 14556
refl 14386
law 14558
subst 14389 14385 14205 14557 14559
+ 8113 8459
+ 8099 9220
= 14561 14562
spec 9229 7892 9230
spec 14563 14341 14564
subst 14384 14386 14206 14560 14565
refl 14380
law 14567
subst 14383 14379 14206 14566 14568
+ 8113 8427
+ 8096 9220
= 14570 14571
spec 9229 7889 9230
spec 14572 14342 14573
subst 14378 14380 14207 14569 14574
refl 14374
law 14576
subst 14377 14373 14207 14575 14577
+ 8113 8371
+ 8090 9220
= 14579 14580
spec 9229 7883 9230
spec 14581 14343 14582
subst 14372 14374 14208 14578 14583
refl 14368
law 14585
subst 14371 14367 14208 14584 14586
+ 8113 8320
+ 8086 9220
= 14588 14589
spec 9229 7879 9230
spec 14590 14344 14591
subst 14366 14368 14209 14587 14592
+ 7910 13992
+ 7908 14594
+ 8115 14019
+ 8113 14596
= 14597 9220
= 14596 1
+ 7910 13991
+ 7879 14600
+ 8115 14018
+ 8086 14602
= 14603 8320
= 14602 1
+ 7910 13990
+ 7883 14606
+ 8115 14017
+ 8090 14608
= 14609 8371
= 14608 1
+ 7910 13989
+ 7889 14612
+ 8115 14016
+ 8096 14614
= 14615 8427
= 14614 1
+ 7910 13988
+ 7892 14618
+ 8115 14015
+ 8099 14620
= 14621 8459
= 14620 1
+ 7910 13987
+ 7896 14624
+ 8115 14014
+ 8101 14626
= 14627 8542
= 14626 1
+ 7910 13986
+ 7898 14630
+ 8115 14013
+ 8103 14632
= 14633 8607
= 14632 1
+ 7910 13985
+ 7898 14636
+ 8115 14012
+ 8103 14638
= 14639 8607
= 14638 1
+ 7910 13984
+ 7900 14642
+ 8115 14011
+ 8105 14644
= 14645 8720
= 14644 1
+ 7910 13983
+ 7902 14648
+ 8115 14010
+ 8107 14650
= 14651 8785
= 14650 1
+ 7910 13982
+ 7902 14654
+ 8115 14009
+ 8107 14656
= 14657 8785
= 14656 1
+ 7910 13981
+ 7904 14660
+ 8115 14008
+ 8109 14662
= 14663 8898
= 14662 1
+ 7910 13980
+ 7904 14666
+ 8115 14007
+ 8109 14668
= 14669 8898
= 14668 1
+ 7910 13979
+ 7904 14672
+ 8115 14006
+ 8109 14674
= 14675 8898
= 14674 1
+ 7910 13978
+ 7904 14678
+ 8115 14005
+ 8109 14680
= 14681 8898
= 14680 1
+ 7910 13977
+ 7904 14684
+ 8115 14004
+ 8109 14686
= 14687 8898
= 14686 1
+ 7910 13976
+ 7906 14690
+ 8115 14003
+ 8111 14692
= 14693 9107
= 14692 1
+ 7910 13975
+ 7906 14696
+ 8115 14002
+ 8111 14698
= 14699 9107
= 14698 1
+ 7910 13974
+ 7906 14702
+ 8115 14001
+ 8111 14704
= 14705 9107
+ 8115 9220
+ 8113 9285
= 14707 14708
spec 9294 7908 9295
spec 14709 8022 14710
refl 14703
law 14712
subst 14706 14702 8024 14711 14713
+ 8115 9107
+ 8111 9285
= 14715 14716
spec 9294 7906 9295
spec 14717 13974 14718
subst 14701 14703 14328 14714 14719
refl 14697
law 14721
subst 14700 14696 14328 14720 14722
spec 14717 13975 14718
subst 14695 14697 14329 14723 14724
refl 14691
law 14726
subst 14694 14690 14329 14725 14727
spec 14717 13976 14718
subst 14689 14691 14330 14728 14729
refl 14685
law 14731
subst 14688 14684 14330 14730 14732
+ 8115 8898
+ 8109 9285
= 14734 14735
spec 9294 7904 9295
spec 14736 13977 14737
subst 14683 14685 14331 14733 14738
refl 14679
law 14740
subst 14682 14678 14331 14739 14741
spec 14736 13978 14737
subst 14677 14679 14332 14742 14743
refl 14673
law 14745
subst 14676 14672 14332 14744 14746
spec 14736 13979 14737
subst 14671 14673 14333 14747 14748
refl 14667
law 14750
subst 14670 14666 14333 14749 14751
spec 14736 13980 14737
subst 14665 14667 14334 14752 14753
refl 14661
law 14755
subst 14664 14660 14334 14754 14756
spec 14736 13981 14737
subst 14659 14661 14335 14757 14758
refl 14655
law 14760
subst 14658 14654 14335 14759 14761
+ 8115 8785
+ 8107 9285
= 14763 14764
spec 9294 7902 9295
spec 14765 13982 14766
subst 14653 14655 14336 14762 14767
refl 14649
law 14769
subst 14652 14648 14336 14768 14770
spec 14765 13983 14766
subst 14647 14649 14337 14771 14772
refl 14643
law 14774
subst 14646 14642 14337 14773 14775
+ 8115 8720
+ 8105 9285
= 14777 14778
spec 9294 7900 9295
spec 14779 13984 14780
subst 14641 14643 14338 14776 14781
refl 14637
law 14783
subst 14640 14636 14338 14782 14784
+ 8115 8607
+ 8103 9285
= 14786 14787
spec 9294 7898 9295
spec 14788 13985 14789
subst 14635 14637 14339 14785 14790
refl 14631
law 14792
subst 14634 14630 14339 14791 14793
spec 14788 13986 14789
subst 14629 14631 14340 14794 14795
refl 14625
law 14797
subst 14628 14624 14340 14796 14798
+ 8115 8542
+ 8101 9285
= 14800 14801
spec 9294 7896 9295
spec 14802 13987 14803
subst 14623 14625 14341 14799 14804
refl 14619
law 14806
subst 14622 14618 14341 14805 14807
+ 8115 8459
+ 8099 9285
= 14809 14810
spec 9294 7892 9295
spec 14811 13988 14812
subst 14617 14619 14342 14808 14813
refl 14613
law 14815
subst 14616 14612 14342 14814 14816
+ 8115 8427
+ 8096 9285
= 14818 14819
spec 9294 7889 9295
spec 14820 13989 14821
subst 14611 14613 14343 14817 14822
refl 14607
law 14824
subst 14610 14606 14343 14823 14825
+ 8115 8371
+ 8090 9285
= 14827 14828
spec 9294 7883 9295
spec 14829 13990 14830
subst 14605 14607 14344 14826 14831
refl 14601
law 14833
subst 14604 14600 14344 14832 14834
+ 8115 8320
+ 8086 9285
= 14836 14837
spec 9294 7879 9295
spec 14838 13991 14839
subst 14599 14601 14345 14835 14840
refl 14595
law 14842
subst 14598 14594 14345 14841 14843
+ 13994 1
= 14845 14708
spec 10682 7910 10683
spec 14846 13992 14847
subst 14327 14595 14346 14844 14848
subst 14327 14346 14209 14593 14849
refl 14323
law 14851
subst 14326 14322 14209 14850 14852
+ 13995 1
+ 8109 14845
= 14854 14855
spec 10752 13967 10753
spec 14856 13992 14857
subst 14199 14323 14210 14853 14858
subst 14199 14210 14105 14321 14859
refl 14195
law 14861
subst 14198 14194 14105 14860 14862
+ 13996 1
+ 8107 14854
= 14864 14865
spec 10837 13968 10838
spec 14866 13992 14867
subst 14097 14195 14106 14863 14868
subst 14097 14106 14067 14193 14869
refl 14093
law 14871
subst 14096 14092 14067 14870 14872
+ 13997 1
+ 8096 14864
= 14874 14875
spec 10992 13969 10993
spec 14876 13992 14877
subst 14065 14093 14068 14873 14878
subst 14065 14068 14035 14091 14879
refl 14061
law 14881
subst 14064 14060 14035 14880 14882
+ 13998 1
+ 8093 14874
= 14884 14885
spec 11017 13970 11018
spec 14886 13992 14887
subst 14033 14061 14036 14883 14888
subst 14033 14036 13044 14059 14889
refl 14029
law 14891
subst 14032 14028 13044 14890 14892
+ 13999 1
+ 8086 14884
= 14894 14895
spec 11057 13971 11058
spec 14896 13992 14897
subst 14027 14029 13045 14893 14898
refl 14023
law 14900
subst 14026 14022 13045 14899 14901
+ 14000 1
+ 8082 14894
= 14903 14904
spec 11102 13972 11103
spec 14905 13992 14906
subst 14021 14023 13046 14902 14907
* 11828 11839
* 11836 11839
+ 14909 14910
* 11842 11853
* 11850 11853
+ 14912 14913
= 14914 1
+ 13973 14910
+ 14000 14913
= 14917 14903
= 14913 1
+ 7910 7912
+ 7906 14920
+ 7904 14921
+ 7892 14922
+ 7889 14923
+ 7883 14924
+ 7879 14925
+ 7910 8018
+ 7910 14927
+ 7908 14928
+ 7906 14929
+ 7906 14930
+ 7904 14931
+ 7904 14932
+ 7904 14933
+ 7904 14934
+ 7902 14935
+ 7902 14936
+ 7900 14937
+ 7898 14938
+ 7898 14939
+ 7896 14940
+ 14926 14941
+ 8115 8117
+ 8111 14943
+ 8109 14944
+ 8099 14945
+ 8096 14946
+ 8090 14947
+ 8086 14948
+ 8115 8142
+ 8115 14950
+ 8113 14951
+ 8111 14952
+ 8111 14953
+ 8109 14954
+ 8109 14955
+ 8109 14956
+ 8109 14957
+ 8107 14958
+ 8107 14959
+ 8105 14960
+ 8103 14961
+ 8103 14962
+ 8101 14963
+ 14949 14964
= 14965 1
+ 14925 14941
+ 7879 14967
+ 14948 14964
+ 8086 14969
= 14970 8320
= 14969 1
+ 14924 14941
+ 7883 14973
+ 14947 14964
+ 8090 14975
= 14976 8371
= 14975 1
+ 14923 14941
+ 7889 14979
+ 14946 14964
+ 8096 14981
= 14982 8427
= 14981 1
+ 14922 14941
+ 7892 14985
+ 14945 14964
+ 8099 14987
= 14988 8459
= 14987 1
+ 7902 13981
+ 7902 14991
+ 7900 14992
+ 7898 14993
+ 7898 14994
+ 7896 14995
+ 7904 14996
+ 8107 14008
+ 8107 14998
+ 8105 14999
+ 8103 15000
+ 8103 15001
+ 8101 15002
+ 8109 15003
= 15004 1
+ 7904 14995
+ 7896 15006
+ 8109 15002
+ 8101 15008
= 15009 8542
= 15008 1
+ 7904 14994
+ 7898 15012
+ 8109 15001
+ 8103 15014
= 15015 8607
= 15014 1
+ 7904 14993
+ 7898 15018
+ 8109 15000
+ 8103 15020
= 15021 8607
= 15020 1
+ 7904 14992
+ 7900 15024
+ 8109 14999
+ 8105 15026
= 15027 8720
= 15026 1
+ 7904 14991
+ 7902 15030
+ 8109 14998
+ 8107 15032
= 15033 8785
spec 12794 13981 12795
refl 15031
law 15036
subst 15034 15030 13983 15035 15037
spec 12794 14991 12795
subst 15029 15031 13984 15038 15039
refl 15025
law 15041
subst 15028 15024 13984 15040 15042
spec 12812 14992 12813
subst 15023 15025 13985 15043 15044
refl 15019
law 15046
subst 15022 15018 13985 15045 15047
spec 12826 14993 12827
subst 15017 15019 13986 15048 15049
refl 15013
law 15051
subst 15016 15012 13986 15050 15052
spec 12826 14994 12827
subst 15011 15013 13987 15053 15054
refl 15007
law 15056
subst 15010 15006 13987 15055 15057
spec 12845 14995 12846
subst 15005 15007 13988 15058 15059
+ 14921 14941
+ 7904 15061
+ 14944 14964
+ 8109 15063
= 15064 8898
= 15063 1
+ 7904 13976
+ 7904 15067
+ 7904 15068
+ 7904 15069
+ 7902 15070
+ 7902 15071
+ 7900 15072
+ 7898 15073
+ 7898 15074
+ 7896 15075
+ 7906 15076
+ 8109 14003
+ 8109 15078
+ 8109 15079
+ 8109 15080
+ 8107 15081
+ 8107 15082
+ 8105 15083
+ 8103 15084
+ 8103 15085
+ 8101 15086
+ 8111 15087
= 15088 1
+ 7906 15075
+ 7896 15090
+ 8111 15086
+ 8101 15092
= 15093 8542
= 15092 1
+ 7906 15074
+ 7898 15096
+ 8111 15085
+ 8103 15098
= 15099 8607
= 15098 1
+ 7906 15073
+ 7898 15102
+ 8111 15084
+ 8103 15104
= 15105 8607
= 15104 1
+ 7906 15072
+ 7900 15108
+ 8111 15083
+ 8105 15110
= 15111 8720
= 15110 1
+ 7906 15071
+ 7902 15114
+ 8111 15082
+ 8107 15116
= 15117 8785
= 15116 1
+ 7906 15070
+ 7902 15120
+ 8111 15081
+ 8107 15122
= 15123 8785
= 15122 1
+ 7906 15069
+ 7904 15126
+ 8111 15080
+ 8109 15128
= 15129 8898
= 15128 1
+ 7906 15068
+ 7904 15132
+ 8111 15079
+ 8109 15134
= 15135 8898
= 15134 1
+ 7906 15067
+ 7904 15138
+ 8111 15078
+ 8109 15140
= 15141 8898
spec 13746 13976 13747
refl 15139
law 15144
subst 15142 15138 13978 15143 15145
spec 13746 15067 13747
subst 15137 15139 13979 15146 15147
refl 15133
law 15149
subst 15136 15132 13979 15148 15150
spec 13746 15068 13747
subst 15131 15133 13980 15151 15152
refl 15127
law 15154
subst 15130 15126 13980 15153 15155
spec 13746 15069 13747
subst 15125 15127 13981 15156 15157
refl 15121
law 15159
subst 15124 15120 13981 15158 15160
spec 13779 15070 13780
subst 15119 15121 14991 15161 15162
refl 15115
law 15164
subst 15118 15114 14991 15163 15165
spec 13779 15071 13780
subst 15113 15115 14992 15166 15167
refl 15109
law 15169
subst 15112 15108 14992 15168 15170
spec 13798 15072 13799
subst 15107 15109 14993 15171 15172
refl 15103
law 15174
subst 15106 15102 14993 15173 15175
spec 13807 15073 13808
subst 15101 15103 14994 15176 15177
refl 15097
law 15179
subst 15100 15096 14994 15178 15180
spec 13807 15074 13808
subst 15095 15097 14995 15181 15182
refl 15091
law 15184
subst 15094 15090 14995 15183 15185
spec 13821 15075 13822
subst 15089 15091 14996 15186 15187
+ 14920 14941
+ 7906 15189
+ 14943 14964
+ 8111 15191
= 15192 9107
= 15191 1
+ 7908 8021
+ 7906 15195
+ 7906 15196
+ 7904 15197
+ 7904 15198
+ 7904 15199
+ 7904 15200
+ 7902 15201
+ 7902 15202
+ 7900 15203
+ 7898 15204
+ 7898 15205
+ 7896 15206
+ 7910 15207
+ 8113 8145
+ 8111 15209
+ 8111 15210
+ 8109 15211
+ 8109 15212
+ 8109 15213
+ 8109 15214
+ 8107 15215
+ 8107 15216
+ 8105 15217
+ 8103 15218
+ 8103 15219
+ 8101 15220
+ 8115 15221
= 15222 1
+ 7910 15206
+ 7896 15224
+ 8115 15220
+ 8101 15226
= 15227 8542
= 15226 1
+ 7910 15205
+ 7898 15230
+ 8115 15219
+ 8103 15232
= 15233 8607
= 15232 1
+ 7910 15204
+ 7898 15236
+ 8115 15218
+ 8103 15238
= 15239 8607
= 15238 1
+ 7910 15203
+ 7900 15242
+ 8115 15217
+ 8105 15244
= 15245 8720
= 15244 1
+ 7910 15202
+ 7902 15248
+ 8115 15216
+ 8107 15250
= 15251 8785
= 15250 1
+ 7910 15201
+ 7902 15254
+ 8115 15215
+ 8107 15256
= 15257 8785
= 15256 1
+ 7910 15200
+ 7904 15260
+ 8115 15214
+ 8109 15262
= 15263 8898
= 15262 1
+ 7910 15199
+ 7904 15266
+ 8115 15213
+ 8109 15268
= 15269 8898
= 15268 1
+ 7910 15198
+ 7904 15272
+ 8115 15212
+ 8109 15274
= 15275 8898
= 15274 1
+ 7910 15197
+ 7904 15278
+ 8115 15211
+ 8109 15280
= 15281 8898
= 15280 1
+ 7910 15196
+ 7906 15284
+ 8115 15210
+ 8111 15286
= 15287 9107
= 15286 1
+ 7910 15195
+ 7906 15290
+ 8115 15209
+ 8111 15292
= 15293 9107
spec 14709 8021 14710
refl 15291
law 15296
subst 15294 15290 13974 15295 15297
spec 14717 15195 14718
subst 15289 15291 13975 15298 15299
refl 15285
law 15301
subst 15288 15284 13975 15300 15302
spec 14717 15196 14718
subst 15283 15285 13976 15303 15304
refl 15279
law 15306
subst 15282 15278 13976 15305 15307
spec 14736 15197 14737
subst 15277 15279 15067 15308 15309
refl 15273
law 15311
subst 15276 15272 15067 15310 15312
spec 14736 15198 14737
subst 15271 15273 15068 15313 15314
refl 15267
law 15316
subst 15270 15266 15068 15315 15317
spec 14736 15199 14737
subst 15265 15267 15069 15318 15319
refl 15261
law 15321
subst 15264 15260 15069 15320 15322
spec 14736 15200 14737
subst 15259 15261 15070 15323 15324
refl 15255
law 15326
subst 15258 15254 15070 15325 15327
spec 14765 15201 14766
subst 15253 15255 15071 15328 15329
refl 15249
law 15331
subst 15252 15248 15071 15330 15332
spec 14765 15202 14766
subst 15247 15249 15072 15333 15334
refl 15243
law 15336
subst 15246 15242 15072 15335 15337
spec 14779 15203 14780
subst 15241 15243 15073 15338 15339
refl 15237
law 15341
subst 15240 15236 15073 15340 15342
spec 14788 15204 14789
subst 15235 15237 15074 15343 15344
refl 15231
law 15346
subst 15234 15230 15074 15345 15347
spec 14788 15205 14789
subst 15229 15231 15075 15348 15349
refl 15225
law 15351
subst 15228 15224 15075 15350 15352
spec 14802 15206 14803
subst 15223 15225 15076 15353 15354
+ 7912 14941
+ 7910 15356
+ 8117 14964
+ 8115 15358
= 15359 9285
= 15358 1
+ 7912 14940
+ 7896 15362
+ 8117 14963
+ 8101 15364
= 15365 8542
= 15364 1
+ 7912 14939
+ 7898 15368
+ 8117 14962
+ 8103 15370
= 15371 8607
= 15370 1
+ 7912 14938
+ 7898 15374
+ 8117 14961
+ 8103 15376
= 15377 8607
= 15376 1
+ 7912 14937
+ 7900 15380
+ 8117 14960
+ 8105 15382
= 15383 8720
= 15382 1
+ 7912 14936
+ 7902 15386
+ 8117 14959
+ 8107 15388
= 15389 8785
= 15388 1
+ 7912 14935
+ 7902 15392
+ 8117 14958
+ 8107 15394
= 15395 8785
= 15394 1
+ 7912 14934
+ 7904 15398
+ 8117 14957
+ 8109 15400
= 15401 8898
= 15400 1
+ 7912 14933
+ 7904 15404
+ 8117 14956
+ 8109 15406
= 15407 8898
= 15406 1
+ 7912 14932
+ 7904 15410
+ 8117 14955
+ 8109 15412
= 15413 8898
= 15412 1
+ 7912 14931
+ 7904 15416
+ 8117 14954
+ 8109 15418
= 15419 8898
= 15418 1
+ 7912 14930
+ 7906 15422
+ 8117 14953
+ 8111 15424
= 15425 9107
= 15424 1
+ 7912 14929
+ 7906 15428
+ 8117 14952
+ 8111 15430
= 15431 9107
= 15430 1
+ 7912 14928
+ 7908 15434
+ 8117 14951
+ 8113 15436
= 15437 9220
= 15436 1
+ 7912 14927
+ 7910 15440
+ 8117 14950
+ 8115 15442
= 15443 9285
+ 8117 9285
+ 8115 9398
= 15445 15446
spec 9407 7910 9408
spec 15447 8018 15448
refl 15441
law 15450
subst 15444 15440 8020 15449 15451
spec 15447 14927 15448
subst 15439 15441 8021 15452 15453
refl 15435
law 15455
subst 15438 15434 8021 15454 15456
+ 8117 9220
+ 8113 9398
= 15458 15459
spec 9407 7908 9408
spec 15460 14928 15461
subst 15433 15435 15195 15457 15462
refl 15429
law 15464
subst 15432 15428 15195 15463 15465
+ 8117 9107
+ 8111 9398
= 15467 15468
spec 9407 7906 9408
spec 15469 14929 15470
subst 15427 15429 15196 15466 15471
refl 15423
law 15473
subst 15426 15422 15196 15472 15474
spec 15469 14930 15470
subst 15421 15423 15197 15475 15476
refl 15417
law 15478
subst 15420 15416 15197 15477 15479
+ 8117 8898
+ 8109 9398
= 15481 15482
spec 9407 7904 9408
spec 15483 14931 15484
subst 15415 15417 15198 15480 15485
refl 15411
law 15487
subst 15414 15410 15198 15486 15488
spec 15483 14932 15484
subst 15409 15411 15199 15489 15490
refl 15405
law 15492
subst 15408 15404 15199 15491 15493
spec 15483 14933 15484
subst 15403 15405 15200 15494 15495
refl 15399
law 15497
subst 15402 15398 15200 15496 15498
spec 15483 14934 15484
subst 15397 15399 15201 15499 15500
refl 15393
law 15502
subst 15396 15392 15201 15501 15503
+ 8117 8785
+ 8107 9398
= 15505 15506
spec 9407 7902 9408
spec 15507 14935 15508
subst 15391 15393 15202 15504 15509
refl 15387
law 15511
subst 15390 15386 15202 15510 15512
spec 15507 14936 15508
subst 15385 15387 15203 15513 15514
refl 15381
law 15516
subst 15384 15380 15203 15515 15517
+ 8117 8720
+ 8105 9398
= 15519 15520
spec 9407 7900 9408
spec 15521 14937 15522
subst 15379 15381 15204 15518 15523
refl 15375
law 15525
subst 15378 15374 15204 15524 15526
+ 8117 8607
+ 8103 9398
= 15528 15529
spec 9407 7898 9408
spec 15530 14938 15531
subst 15373 15375 15205 15527 15532
refl 15369
law 15534
subst 15372 15368 15205 15533 15535
spec 15530 14939 15531
subst 15367 15369 15206 15536 15537
refl 15363
law 15539
subst 15366 15362 15206 15538 15540
+ 8117 8542
+ 8101 9398
= 15542 15543
spec 9407 7896 9408
spec 15544 14940 15545
subst 15361 15363 15207 15541 15546
refl 15357
law 15548
subst 15360 15356 15207 15547 15549
+ 14943 1
= 15551 15446
spec 10637 7912 10638
spec 15552 14941 15553
subst 15194 15357 15208 15550 15554
subst 15194 15208 15076 15355 15555
refl 15190
law 15557
subst 15193 15189 15076 15556 15558
+ 14944 1
+ 8111 15551
= 15560 15561
spec 10707 14920 10708
spec 15562 14941 15563
subst 15066 15190 15077 15559 15564
subst 15066 15077 14996 15188 15565
refl 15062
law 15567
subst 15065 15061 14996 15566 15568
+ 14945 1
+ 8109 15560
= 15570 15571
spec 10752 14921 10753
spec 15572 14941 15573
subst 14990 15062 14997 15569 15574
subst 14990 14997 13988 15060 15575
refl 14986
law 15577
subst 14989 14985 13988 15576 15578
+ 14946 1
+ 8099 15570
= 15580 15581
spec 10977 14922 10978
spec 15582 14941 15583
subst 14984 14986 13989 15579 15584
refl 14980
law 15586
subst 14983 14979 13989 15585 15587
+ 14947 1
+ 8096 15580
= 15589 15590
spec 10992 14923 10993
spec 15591 14941 15592
subst 14978 14980 13990 15588 15593
refl 14974
law 15595
subst 14977 14973 13990 15594 15596
+ 14948 1
+ 8090 15589
= 15598 15599
spec 11032 14924 11033
spec 15600 14941 15601
subst 14972 14974 13991 15597 15602
refl 14968
law 15604
subst 14971 14967 13991 15603 15605
+ 14949 1
+ 8086 15598
= 15607 15608
spec 11057 14925 11058
spec 15609 14941 15610
subst 14966 14968 13992 15606 15611
* 11829 11839
* 11835 11839
+ 15613 15614
* 11843 11853
* 11849 11853
+ 15616 15617
= 15618 1
+ 14926 15614
+ 14949 15617
= 15621 15607
= 15617 1
+ 7917 7918
+ 7915 15624
+ 7914 15625
+ 7904 15626
+ 7902 15627
+ 7898 15628
+ 7896 15629
+ 7917 8010
+ 7916 15631
+ 7915 15632
+ 7912 15633
+ 7910 15634
+ 7910 15635
+ 7908 15636
+ 7906 15637
+ 7906 15638
+ 7904 15639
+ 7904 15640
+ 7904 15641
+ 7902 15642
+ 7900 15643
+ 7898 15644
+ 15630 15645
+ 8121 8122
+ 8119 15647
+ 8118 15648
+ 8109 15649
+ 8107 15650
+ 8103 15651
+ 8101 15652
+ 8121 8134
+ 8120 15654
+ 8119 15655
+ 8117 15656
+ 8115 15657
+ 8115 15658
+ 8113 15659
+ 8111 15660
+ 8111 15661
+ 8109 15662
+ 8109 15663
+ 8109 15664
+ 8107 15665
+ 8105 15666
+ 8103 15667
+ 15653 15668
= 15669 1
+ 15629 15645
+ 7896 15671
+ 15652 15668
+ 8101 15673
= 15674 8542
= 15673 1
+ 15628 15645
+ 7898 15677
+ 15651 15668
+ 8103 15679
= 15680 8607
= 15679 1
+ 7900 14936
+ 7898 15683
+ 7902 15684
+ 8105 14959
+ 8103 15686
+ 8107 15687
= 15688 1
+ 7902 15683
+ 7898 15690
+ 8107 15686
+ 8103 15692
= 15693 8607
spec 12539 14936 12540
refl 15691
law 15696
subst 15694 15690 14938 15695 15697
spec 12552 15683 12553
subst 15689 15691 14939 15698 15699
+ 15627 15645
+ 7902 15701
+ 15650 15668
+ 8107 15703
= 15704 8785
= 15703 1
+ 7902 14934
+ 7900 15707
+ 7898 15708
+ 7904 15709
+ 8107 14957
+ 8105 15711
+ 8103 15712
+ 8109 15713
= 15714 1
+ 7904 15708
+ 7898 15716
+ 8109 15712
+ 8103 15718
= 15719 8607
= 15718 1
+ 7904 15707
+ 7900 15722
+ 8109 15711
+ 8105 15724
= 15725 8720
spec 12794 14934 12795
refl 15723
law 15728
subst 15726 15722 14936 15727 15729
spec 12812 15707 12813
subst 15721 15723 15683 15730 15731
refl 15717
law 15733
subst 15720 15716 15683 15732 15734
spec 12826 15708 12827
subst 15715 15717 15684 15735 15736
+ 15626 15645
+ 7904 15738
+ 15649 15668
+ 8109 15740
= 15741 8898
= 15740 1
+ 7912 8016
+ 7910 15744
+ 7910 15745
+ 7908 15746
+ 7906 15747
+ 7906 15748
+ 7904 15749
+ 7904 15750
+ 7904 15751
+ 7902 15752
+ 7900 15753
+ 7898 15754
+ 7914 15755
+ 8117 8140
+ 8115 15757
+ 8115 15758
+ 8113 15759
+ 8111 15760
+ 8111 15761
+ 8109 15762
+ 8109 15763
+ 8109 15764
+ 8107 15765
+ 8105 15766
+ 8103 15767
+ 8118 15768
= 15769 1
+ 7914 15754
+ 7898 15771
+ 8118 15767
+ 8103 15773
= 15774 8607
= 15773 1
+ 7914 15753
+ 7900 15777
+ 8118 15766
+ 8105 15779
= 15780 8720
= 15779 1
+ 7914 15752
+ 7902 15783
+ 8118 15765
+ 8107 15785
= 15786 8785
= 15785 1
+ 7914 15751
+ 7904 15789
+ 8118 15764
+ 8109 15791
= 15792 8898
= 15791 1
+ 7914 15750
+ 7904 15795
+ 8118 15763
+ 8109 15797
= 15798 8898
= 15797 1
+ 7914 15749
+ 7904 15801
+ 8118 15762
+ 8109 15803
= 15804 8898
= 15803 1
+ 7914 15748
+ 7906 15807
+ 8118 15761
+ 8111 15809
= 15810 9107
= 15809 1
+ 7914 15747
+ 7906 15813
+ 8118 15760
+ 8111 15815
= 15816 9107
= 15815 1
+ 7914 15746
+ 7908 15819
+ 8118 15759
+ 8113 15821
= 15822 9220
= 15821 1
+ 7914 15745
+ 7910 15825
+ 8118 15758
+ 8115 15827
= 15828 9285
= 15827 1
+ 7914 15744
+ 7910 15831
+ 8118 15757
+ 8115 15833
= 15834 9285
+ 8118 9398
+ 8117 9480
= 15836 15837
spec 9488 7912 9489
spec 15838 8016 15839
refl 15832
law 15841
subst 15835 15831 8018 15840 15842
+ 8118 9285
+ 8115 9480
= 15844 15845
spec 9488 7910 9489
spec 15846 15744 15847
subst 15830 15832 14927 15843 15848
refl 15826
law 15850
subst 15829 15825 14927 15849 15851
spec 15846 15745 15847
subst 15824 15826 14928 15852 15853
refl 15820
law 15855
subst 15823 15819 14928 15854 15856
+ 8118 9220
+ 8113 9480
= 15858 15859
spec 9488 7908 9489
spec 15860 15746 15861
subst 15818 15820 14929 15857 15862
refl 15814
law 15864
subst 15817 15813 14929 15863 15865
+ 8118 9107
+ 8111 9480
= 15867 15868
spec 9488 7906 9489
spec 15869 15747 15870
subst 15812 15814 14930 15866 15871
refl 15808
law 15873
subst 15811 15807 14930 15872 15874
spec 15869 15748 15870
subst 15806 15808 14931 15875 15876
refl 15802
law 15878
subst 15805 15801 14931 15877 15879
+ 8118 8898
+ 8109 9480
= 15881 15882
spec 9488 7904 9489
spec 15883 15749 15884
subst 15800 15802 14932 15880 15885
refl 15796
law 15887
subst 15799 15795 14932 15886 15888
spec 15883 15750 15884
subst 15794 15796 14933 15889 15890
refl 15790
law 15892
subst 15793 15789 14933 15891 15893
spec 15883 15751 15884
subst 15788 15790 14934 15894 15895
refl 15784
law 15897
subst 15787 15783 14934 15896 15898
+ 8118 8785
+ 8107 9480
= 15900 15901
spec 9488 7902 9489
spec 15902 15752 15903
subst 15782 15784 15707 15899 15904
refl 15778
law 15906
subst 15781 15777 15707 15905 15907
+ 8118 8720
+ 8105 9480
= 15909 15910
spec 9488 7900 9489
spec 15911 15753 15912
subst 15776 15778 15708 15908 15913
refl 15772
law 15915
subst 15775 15771 15708 15914 15916
+ 8118 8607
+ 8103 9480
= 15918 15919
spec 9488 7898 9489
spec 15920 15754 15921
subst 15770 15772 15709 15917 15922
+ 15625 15645
+ 7914 15924
+ 15648 15668
+ 8118 15926
= 15927 9480
= 15926 1
+ 7912 8015
+ 7910 15930
+ 7910 15931
+ 7908 15932
+ 7906 15933
+ 7906 15934
+ 7904 15935
+ 7904 15936
+ 7904 15937
+ 7902 15938
+ 7900 15939
+ 7898 15940
+ 7915 15941
+ 8117 8139
+ 8115 15943
+ 8115 15944
+ 8113 15945
+ 8111 15946
+ 8111 15947
+ 8109 15948
+ 8109 15949
+ 8109 15950
+ 8107 15951
+ 8105 15952
+ 8103 15953
+ 8119 15954
= 15955 1
+ 7915 15940
+ 7898 15957
+ 8119 15953
+ 8103 15959
= 15960 8607
= 15959 1
+ 7915 15939
+ 7900 15963
+ 8119 15952
+ 8105 15965
= 15966 8720
= 15965 1
+ 7915 15938
+ 7902 15969
+ 8119 15951
+ 8107 15971
= 15972 8785
= 15971 1
+ 7915 15937
+ 7904 15975
+ 8119 15950
+ 8109 15977
= 15978 8898
= 15977 1
+ 7915 15936
+ 7904 15981
+ 8119 15949
+ 8109 15983
= 15984 8898
= 15983 1
+ 7915 15935
+ 7904 15987
+ 8119 15948
+ 8109 15989
= 15990 8898
= 15989 1
+ 7915 15934
+ 7906 15993
+ 8119 15947
+ 8111 15995
= 15996 9107
= 15995 1
+ 7915 15933
+ 7906 15999
+ 8119 15946
+ 8111 16001
= 16002 9107
= 16001 1
+ 7915 15932
+ 7908 16005
+ 8119 15945
+ 8113 16007
= 16008 9220
= 16007 1
+ 7915 15931
+ 7910 16011
+ 8119 15944
+ 8115 16013
= 16014 9285
= 16013 1
+ 7915 15930
+ 7910 16017
+ 8119 15943
+ 8115 16019
= 16020 9285
+ 8119 9398
+ 8117 9550
= 16022 16023
spec 9558 7912 9559
spec 16024 8015 16025
refl 16018
law 16027
subst 16021 16017 15744 16026 16028
+ 8119 9285
+ 8115 9550
= 16030 16031
spec 9558 7910 9559
spec 16032 15930 16033
subst 16016 16018 15745 16029 16034
refl 16012
law 16036
subst 16015 16011 15745 16035 16037
spec 16032 15931 16033
subst 16010 16012 15746 16038 16039
refl 16006
law 16041
subst 16009 16005 15746 16040 16042
+ 8119 9220
+ 8113 9550
= 16044 16045
spec 9558 7908 9559
spec 16046 15932 16047
subst 16004 16006 15747 16043 16048
refl 16000
law 16050
subst 16003 15999 15747 16049 16051
+ 8119 9107
+ 8111 9550
= 16053 16054
spec 9558 7906 9559
spec 16055 15933 16056
subst 15998 16000 15748 16052 16057
refl 15994
law 16059
subst 15997 15993 15748 16058 16060
spec 16055 15934 16056
subst 15992 15994 15749 16061 16062
refl 15988
law 16064
subst 15991 15987 15749 16063 16065
+ 8119 8898
+ 8109 9550
= 16067 16068
spec 9558 7904 9559
spec 16069 15935 16070
subst 15986 15988 15750 16066 16071
refl 15982
law 16073
subst 15985 15981 15750 16072 16074
spec 16069 15936 16070
subst 15980 15982 15751 16075 16076
refl 15976
law 16078
subst 15979 15975 15751 16077 16079
spec 16069 15937 16070
subst 15974 15976 15752 16080 16081
refl 15970
law 16083
subst 15973 15969 15752 16082 16084
+ 8119 8785
+ 8107 9550
= 16086 16087
spec 9558 7902 9559
spec 16088 15938 16089
subst 15968 15970 15753 16085 16090
refl 15964
law 16092
subst 15967 15963 15753 16091 16093
+ 8119 8720
+ 8105 9550
= 16095 16096
spec 9558 7900 9559
spec 16097 15939 16098
subst 15962 15964 15754 16094 16099
refl 15958
law 16101
subst 15961 15957 15754 16100 16102
+ 8119 8607
+ 8103 9550
= 16104 16105
spec 9558 7898 9559
spec 16106 15940 16107
subst 15956 15958 15755 16103 16108
+ 15624 15645
+ 7915 16110
+ 15647 15668
+ 8119 16112
= 16113 9550
= 16112 1
+ 7916 8012
+ 7915 16116
+ 7912 16117
+ 7910 16118
+ 7910 16119
+ 7908 16120
+ 7906 16121
+ 7906 16122
+ 7904 16123
+ 7904 16124
+ 7904 16125
+ 7902 16126
+ 7900 16127
+ 7898 16128
+ 7917 16129
+ 8120 8136
+ 8119 16131
+ 8117 16132
+ 8115 16133
+ 8115 16134
+ 8113 16135
+ 8111 16136
+ 8111 16137
+ 8109 16138
+ 8109 16139
+ 8109 16140
+ 8107 16141
+ 8105 16142
+ 8103 16143
+ 8121 16144
= 16145 1
+ 7917 16128
+ 7898 16147
+ 8121 16143
+ 8103 16149
= 16150 8607
= 16149 1
+ 7917 16127
+ 7900 16153
+ 8121 16142
+ 8105 16155
= 16156 8720
= 16155 1
+ 7917 16126
+ 7902 16159
+ 8121 16141
+ 8107 16161
= 16162 8785
= 16161 1
+ 7917 16125
+ 7904 16165
+ 8121 16140
+ 8109 16167
= 16168 8898
= 16167 1
+ 7917 16124
+ 7904 16171
+ 8121 16139
+ 8109 16173
= 16174 8898
= 16173 1
+ 7917 16123
+ 7904 16177
+ 8121 16138
+ 8109 16179
= 16180 8898
= 16179 1
+ 7917 16122
+ 7906 16183
+ 8121 16137
+ 8111 16185
= 16186 9107
= 16185 1
+ 7917 16121
+ 7906 16189
+ 8121 16136
+ 8111 16191
= 16192 9107
= 16191 1
+ 7917 16120
+ 7908 16195
+ 8121 16135
+ 8113 16197
= 16198 9220
= 16197 1
+ 7917 16119
+ 7910 16201
+ 8121 16134
+ 8115 16203
= 16204 9285
= 16203 1
+ 7917 16118
+ 7910 16207
+ 8121 16133
+ 8115 16209
= 16210 9285
= 16209 1
+ 7917 16117
+ 7912 16213
+ 8121 16132
+ 8117 16215
= 16216 9398
= 16215 1
+ 7917 16116
+ 7915 16219
+ 8121 16131
+ 8119 16221
= 16222 9550
+ 8121 9670
+ 8120 9740
= 16224 16225
spec 9748 7916 9749
spec 16226 8012 16227
refl 16220
law 16229
subst 16223 16219 8014 16228 16230
+ 8121 9550
+ 8119 9740
= 16232 16233
spec 9748 7915 9749
spec 16234 16116 16235
subst 16218 16220 8015 16231 16236
refl 16214
law 16238
subst 16217 16213 8015 16237 16239
+ 8121 9398
+ 8117 9740
= 16241 16242
spec 9748 7912 9749
spec 16243 16117 16244
subst 16212 16214 15930 16240 16245
refl 16208
law 16247
subst 16211 16207 15930 16246 16248
+ 8121 9285
+ 8115 9740
= 16250 16251
spec 9748 7910 9749
spec 16252 16118 16253
subst 16206 16208 15931 16249 16254
refl 16202
law 16256
subst 16205 16201 15931 16255 16257
spec 16252 16119 16253
subst 16200 16202 15932 16258 16259
refl 16196
law 16261
subst 16199 16195 15932 16260 16262
+ 8121 9220
+ 8113 9740
= 16264 16265
spec 9748 7908 9749
spec 16266 16120 16267
subst 16194 16196 15933 16263 16268
refl 16190
law 16270
subst 16193 16189 15933 16269 16271
+ 8121 9107
+ 8111 9740
= 16273 16274
spec 9748 7906 9749
spec 16275 16121 16276
subst 16188 16190 15934 16272 16277
refl 16184
law 16279
subst 16187 16183 15934 16278 16280
spec 16275 16122 16276
subst 16182 16184 15935 16281 16282
refl 16178
law 16284
subst 16181 16177 15935 16283 16285
+ 8121 8898
+ 8109 9740
= 16287 16288
spec 9748 7904 9749
spec 16289 16123 16290
subst 16176 16178 15936 16286 16291
refl 16172
law 16293
subst 16175 16171 15936 16292 16294
spec 16289 16124 16290
subst 16170 16172 15937 16295 16296
refl 16166
law 16298
subst 16169 16165 15937 16297 16299
spec 16289 16125 16290
subst 16164 16166 15938 16300 16301
refl 16160
law 16303
subst 16163 16159 15938 16302 16304
+ 8121 8785
+ 8107 9740
= 16306 16307
spec 9748 7902 9749
spec 16308 16126 16309
subst 16158 16160 15939 16305 16310
refl 16154
law 16312
subst 16157 16153 15939 16311 16313
+ 8121 8720
+ 8105 9740
= 16315 16316
spec 9748 7900 9749
spec 16317 16127 16318
subst 16152 16154 15940 16314 16319
refl 16148
law 16321
subst 16151 16147 15940 16320 16322
+ 8121 8607
+ 8103 9740
= 16324 16325
spec 9748 7898 9749
spec 16326 16128 16327
subst 16146 16148 15941 16323 16328
+ 7918 15645
+ 7917 16330
+ 8122 15668
+ 8121 16332
= 16333 9740
= 16332 1
+ 7918 15644
+ 7898 16336
+ 8122 15667
+ 8103 16338
= 16339 8607
= 16338 1
+ 7918 15643
+ 7900 16342
+ 8122 15666
+ 8105 16344
= 16345 8720
= 16344 1
+ 7918 15642
+ 7902 16348
+ 8122 15665
+ 8107 16350
= 16351 8785
= 16350 1
+ 7918 15641
+ 7904 16354
+ 8122 15664
+ 8109 16356
= 16357 8898
= 16356 1
+ 7918 15640
+ 7904 16360
+ 8122 15663
+ 8109 16362
= 16363 8898
= 16362 1
+ 7918 15639
+ 7904 16366
+ 8122 15662
+ 8109 16368
= 16369 8898
= 16368 1
+ 7918 15638
+ 7906 16372
+ 8122 15661
+ 8111 16374
= 16375 9107
= 16374 1
+ 7918 15637
+ 7906 16378
+ 8122 15660
+ 8111 16380
= 16381 9107
= 16380 1
+ 7918 15636
+ 7908 16384
+ 8122 15659
+ 8113 16386
= 16387 9220
= 16386 1
+ 7918 15635
+ 7910 16390
+ 8122 15658
+ 8115 16392
= 16393 9285
= 16392 1
+ 7918 15634
+ 7910 16396
+ 8122 15657
+ 8115 16398
= 16399 9285
= 16398 1
+ 7918 15633
+ 7912 16402
+ 8122 15656
+ 8117 16404
= 16405 9398
= 16404 1
+ 7918 15632
+ 7915 16408
+ 8122 15655
+ 8119 16410
= 16411 9550
= 16410 1
+ 7918 15631
+ 7916 16414
+ 8122 15654
+ 8120 16416
= 16417 9670
+ 8122 9740
+ 8121 9860
= 16419 16420
spec 9868 7917 9869
spec 16421 8010 16422
refl 16415
law 16424
subst 16418 16414 8012 16423 16425
+ 8122 9670
+ 8120 9860
= 16427 16428
spec 9868 7916 9869
spec 16429 15631 16430
subst 16413 16415 16116 16426 16431
refl 16409
law 16433
subst 16412 16408 16116 16432 16434
+ 8122 9550
+ 8119 9860
= 16436 16437
spec 9868 7915 9869
spec 16438 15632 16439
subst 16407 16409 16117 16435 16440
refl 16403
law 16442
subst 16406 16402 16117 16441 16443
+ 8122 9398
+ 8117 9860
= 16445 16446
spec 9868 7912 9869
spec 16447 15633 16448
subst 16401 16403 16118 16444 16449
refl 16397
law 16451
subst 16400 16396 16118 16450 16452
+ 8122 9285
+ 8115 9860
= 16454 16455
spec 9868 7910 9869
spec 16456 15634 16457
subst 16395 16397 16119 16453 16458
refl 16391
law 16460
subst 16394 16390 16119 16459 16461
spec 16456 15635 16457
subst 16389 16391 16120 16462 16463
refl 16385
law 16465
subst 16388 16384 16120 16464 16466
+ 8122 9220
+ 8113 9860
= 16468 16469
spec 9868 7908 9869
spec 16470 15636 16471
subst 16383 16385 16121 16467 16472
refl 16379
law 16474
subst 16382 16378 16121 16473 16475
+ 8122 9107
+ 8111 9860
= 16477 16478
spec 9868 7906 9869
spec 16479 15637 16480
subst 16377 16379 16122 16476 16481
refl 16373
law 16483
subst 16376 16372 16122 16482 16484
spec 16479 15638 16480
subst 16371 16373 16123 16485 16486
refl 16367
law 16488
subst 16370 16366 16123 16487 16489
+ 8122 8898
+ 8109 9860
= 16491 16492
spec 9868 7904 9869
spec 16493 15639 16494
subst 16365 16367 16124 16490 16495
refl 16361
law 16497
subst 16364 16360 16124 16496 16498
spec 16493 15640 16494
subst 16359 16361 16125 16499 16500
refl 16355
law 16502
subst 16358 16354 16125 16501 16503
spec 16493 15641 16494
subst 16353 16355 16126 16504 16505
refl 16349
law 16507
subst 16352 16348 16126 16506 16508
+ 8122 8785
+ 8107 9860
= 16510 16511
spec 9868 7902 9869
spec 16512 15642 16513
subst 16347 16349 16127 16509 16514
refl 16343
law 16516
subst 16346 16342 16127 16515 16517
+ 8122 8720
+ 8105 9860
= 16519 16520
spec 9868 7900 9869
spec 16521 15643 16522
subst 16341 16343 16128 16518 16523
refl 16337
law 16525
subst 16340 16336 16128 16524 16526
+ 8122 8607
+ 8103 9860
= 16528 16529
spec 9868 7898 9869
spec 16530 15644 16531
subst 16335 16337 16129 16527 16532
refl 16331
law 16534
subst 16334 16330 16129 16533 16535
+ 15647 1
= 16537 16420
spec 10532 7918 10533
spec 16538 15645 16539
subst 16115 16331 16130 16536 16540
subst 16115 16130 15941 16329 16541
refl 16111
law 16543
subst 16114 16110 15941 16542 16544
+ 15648 1
+ 8119 16537
= 16546 16547
spec 10572 15624 10573
spec 16548 15645 16549
subst 15929 16111 15942 16545 16550
subst 15929 15942 15755 16109 16551
refl 15925
law 16553
subst 15928 15924 15755 16552 16554
+ 15649 1
+ 8118 16546
= 16556 16557
spec 10597 15625 10598
spec 16558 15645 16559
subst 15743 15925 15756 16555 16560
subst 15743 15756 15709 15923 16561
refl 15739
law 16563
subst 15742 15738 15709 16562 16564
+ 15650 1
+ 8109 16556
= 16566 16567
spec 10752 15626 10753
spec 16568 15645 16569
subst 15706 15739 15710 16565 16570
subst 15706 15710 15684 15737 16571
refl 15702
law 16573
subst 15705 15701 15684 16572 16574
+ 15651 1
+ 8107 16566
= 16576 16577
spec 10837 15627 10838
spec 16578 15645 16579
subst 15682 15702 15685 16575 16580
subst 15682 15685 14939 15700 16581
refl 15678
law 16583
subst 15681 15677 14939 16582 16584
+ 15652 1
+ 8103 16576
= 16586 16587
spec 10907 15628 10908
spec 16588 15645 16589
subst 15676 15678 14940 16585 16590
refl 15672
law 16592
subst 15675 15671 14940 16591 16593
+ 15653 1
+ 8101 16586
= 16595 16596
spec 10952 15629 10953
spec 16597 15645 16598
subst 15670 15672 14941 16594 16599
* 11830 11839
* 11834 11839
+ 16601 16602
* 11844 11853
* 11848 11853
+ 16604 16605
= 16606 1
+ 15630 16602
+ 15653 16605
= 16609 16595
= 16605 1
+ 7918 7919
+ 7916 16612
+ 7915 16613
+ 7906 16614
+ 7904 16615
+ 7900 16616
+ 7898 16617
+ 7918 8006
+ 7918 16619
+ 7917 16620
+ 7912 16621
+ 7910 16622
+ 7910 16623
+ 7908 16624
+ 7906 16625
+ 7904 16626
+ 7904 16627
+ 7902 16628
+ 16618 16629
+ 8122 8123
+ 8120 16631
+ 8119 16632
+ 8111 16633
+ 8109 16634
+ 8105 16635
+ 8103 16636
+ 8122 8130
+ 8122 16638
+ 8121 16639
+ 8117 16640
+ 8115 16641
+ 8115 16642
+ 8113 16643
+ 8111 16644
+ 8109 16645
+ 8109 16646
+ 8107 16647
+ 16637 16648
= 16649 1
+ 16617 16629
+ 7898 16651
+ 16636 16648
+ 8103 16653
= 16654 8607
= 16653 1
+ 16616 16629
+ 7900 16657
+ 16635 16648
+ 8105 16659
= 16660 8720
= 16659 1
+ 7902 15641
+ 7904 16663
spec 12794 15641 12795
+ 16615 16629
+ 7904 16666
+ 16634 16648
+ 8109 16668
= 16669 8898
= 16668 1
+ 7904 15638
+ 7904 16672
+ 7902 16673
+ 7906 16674
+ 8109 15661
+ 8109 16676
+ 8107 16677
+ 8111 16678
= 16679 1
+ 7906 16673
+ 7902 16681
+ 8111 16677
+ 8107 16683
= 16684 8785
= 16683 1
+ 7906 16672
+ 7904 16687
+ 8111 16676
+ 8109 16689
= 16690 8898
spec 13746 15638 13747
refl 16688
law 16693
subst 16691 16687 15640 16692 16694
spec 13746 16672 13747
subst 16686 16688 15641 16695 16696
refl 16682
law 16698
subst 16685 16681 15641 16697 16699
spec 13779 16673 13780
subst 16680 16682 16663 16700 16701
+ 16614 16629
+ 7906 16703
+ 16633 16648
+ 8111 16705
= 16706 9107
= 16705 1
+ 7912 15632
+ 7910 16709
+ 7910 16710
+ 7908 16711
+ 7906 16712
+ 7904 16713
+ 7904 16714
+ 7902 16715
+ 7915 16716
+ 8117 15655
+ 8115 16718
+ 8115 16719
+ 8113 16720
+ 8111 16721
+ 8109 16722
+ 8109 16723
+ 8107 16724
+ 8119 16725
= 16726 1
+ 7915 16715
+ 7902 16728
+ 8119 16724
+ 8107 16730
= 16731 8785
= 16730 1
+ 7915 16714
+ 7904 16734
+ 8119 16723
+ 8109 16736
= 16737 8898
= 16736 1
+ 7915 16713
+ 7904 16740
+ 8119 16722
+ 8109 16742
= 16743 8898
= 16742 1
+ 7915 16712
+ 7906 16746
+ 8119 16721
+ 8111 16748
= 16749 9107
= 16748 1
+ 7915 16711
+ 7908 16752
+ 8119 16720
+ 8113 16754
= 16755 9220
= 16754 1
+ 7915 16710
+ 7910 16758
+ 8119 16719
+ 8115 16760
= 16761 9285
= 16760 1
+ 7915 16709
+ 7910 16764
+ 8119 16718
+ 8115 16766
= 16767 9285
spec 16024 15632 16025
refl 16765
law 16770
subst 16768 16764 15634 16769 16771
spec 16032 16709 16033
subst 16763 16765 15635 16772 16773
refl 16759
law 16775
subst 16762 16758 15635 16774 16776
spec 16032 16710 16033
subst 16757 16759 15636 16777 16778
refl 16753
law 16780
subst 16756 16752 15636 16779 16781
spec 16046 16711 16047
subst 16751 16753 15637 16782 16783
refl 16747
law 16785
subst 16750 16746 15637 16784 16786
spec 16055 16712 16056
subst 16745 16747 15638 16787 16788
refl 16741
law 16790
subst 16744 16740 15638 16789 16791
spec 16069 16713 16070
subst 16739 16741 16672 16792 16793
refl 16735
law 16795
subst 16738 16734 16672 16794 16796
spec 16069 16714 16070
subst 16733 16735 16673 16797 16798
refl 16729
law 16800
subst 16732 16728 16673 16799 16801
spec 16088 16715 16089
subst 16727 16729 16674 16802 16803
+ 16613 16629
+ 7915 16805
+ 16632 16648
+ 8119 16807
= 16808 9550
= 16807 1
+ 7912 15631
+ 7910 16811
+ 7910 16812
+ 7908 16813
+ 7906 16814
+ 7904 16815
+ 7904 16816
+ 7902 16817
+ 7916 16818
+ 8117 15654
+ 8115 16820
+ 8115 16821
+ 8113 16822
+ 8111 16823
+ 8109 16824
+ 8109 16825
+ 8107 16826
+ 8120 16827
= 16828 1
+ 7916 16817
+ 7902 16830
+ 8120 16826
+ 8107 16832
= 16833 8785
= 16832 1
+ 7916 16816
+ 7904 16836
+ 8120 16825
+ 8109 16838
= 16839 8898
= 16838 1
+ 7916 16815
+ 7904 16842
+ 8120 16824
+ 8109 16844
= 16845 8898
= 16844 1
+ 7916 16814
+ 7906 16848
+ 8120 16823
+ 8111 16850
= 16851 9107
= 16850 1
+ 7916 16813
+ 7908 16854
+ 8120 16822
+ 8113 16856
= 16857 9220
= 16856 1
+ 7916 16812
+ 7910 16860
+ 8120 16821
+ 8115 16862
= 16863 9285
= 16862 1
+ 7916 16811
+ 7910 16866
+ 8120 16820
+ 8115 16868
= 16869 9285
+ 8120 9398
+ 8117 9670
= 16871 16872
spec 9678 7912 9679
spec 16873 15631 16874
refl 16867
law 16876
subst 16870 16866 16709 16875 16877
+ 8120 9285
+ 8115 9670
= 16879 16880
spec 9678 7910 9679
spec 16881 16811 16882
subst 16865 16867 16710 16878 16883
refl 16861
law 16885
subst 16864 16860 16710 16884 16886
spec 16881 16812 16882
subst 16859 16861 16711 16887 16888
refl 16855
law 16890
subst 16858 16854 16711 16889 16891
+ 8120 9220
+ 8113 9670
= 16893 16894
spec 9678 7908 9679
spec 16895 16813 16896
subst 16853 16855 16712 16892 16897
refl 16849
law 16899
subst 16852 16848 16712 16898 16900
+ 8120 9107
+ 8111 9670
= 16902 16903
spec 9678 7906 9679
spec 16904 16814 16905
subst 16847 16849 16713 16901 16906
refl 16843
law 16908
subst 16846 16842 16713 16907 16909
+ 8120 8898
+ 8109 9670
= 16911 16912
spec 9678 7904 9679
spec 16913 16815 16914
subst 16841 16843 16714 16910 16915
refl 16837
law 16917
subst 16840 16836 16714 16916 16918
spec 16913 16816 16914
subst 16835 16837 16715 16919 16920
refl 16831
law 16922
subst 16834 16830 16715 16921 16923
+ 8120 8785
+ 8107 9670
= 16925 16926
spec 9678 7902 9679
spec 16927 16817 16928
subst 16829 16831 16716 16924 16929
+ 16612 16629
+ 7916 16931
+ 16631 16648
+ 8120 16933
= 16934 9670
= 16933 1
+ 7917 8009
+ 7912 16937
+ 7910 16938
+ 7910 16939
+ 7908 16940
+ 7906 16941
+ 7904 16942
+ 7904 16943
+ 7902 16944
+ 7918 16945
+ 8121 8133
+ 8117 16947
+ 8115 16948
+ 8115 16949
+ 8113 16950
+ 8111 16951
+ 8109 16952
+ 8109 16953
+ 8107 16954
+ 8122 16955
= 16956 1
+ 7918 16944
+ 7902 16958
+ 8122 16954
+ 8107 16960
= 16961 8785
= 16960 1
+ 7918 16943
+ 7904 16964
+ 8122 16953
+ 8109 16966
= 16967 8898
= 16966 1
+ 7918 16942
+ 7904 16970
+ 8122 16952
+ 8109 16972
= 16973 8898
= 16972 1
+ 7918 16941
+ 7906 16976
+ 8122 16951
+ 8111 16978
= 16979 9107
= 16978 1
+ 7918 16940
+ 7908 16982
+ 8122 16950
+ 8113 16984
= 16985 9220
= 16984 1
+ 7918 16939
+ 7910 16988
+ 8122 16949
+ 8115 16990
= 16991 9285
= 16990 1
+ 7918 16938
+ 7910 16994
+ 8122 16948
+ 8115 16996
= 16997 9285
= 16996 1
+ 7918 16937
+ 7912 17000
+ 8122 16947
+ 8117 17002
= 17003 9398
spec 16421 8009 16422
refl 17001
law 17006
subst 17004 17000 15631 17005 17007
spec 16447 16937 16448
subst 16999 17001 16811 17008 17009
refl 16995
law 17011
subst 16998 16994 16811 17010 17012
spec 16456 16938 16457
subst 16993 16995 16812 17013 17014
refl 16989
law 17016
subst 16992 16988 16812 17015 17017
spec 16456 16939 16457
subst 16987 16989 16813 17018 17019
refl 16983
law 17021
subst 16986 16982 16813 17020 17022
spec 16470 16940 16471
subst 16981 16983 16814 17023 17024
refl 16977
law 17026
subst 16980 16976 16814 17025 17027
spec 16479 16941 16480
subst 16975 16977 16815 17028 17029
refl 16971
law 17031
subst 16974 16970 16815 17030 17032
spec 16493 16942 16494
subst 16969 16971 16816 17033 17034
refl 16965
law 17036
subst 16968 16964 16816 17035 17037
spec 16493 16943 16494
subst 16963 16965 16817 17038 17039
refl 16959
law 17041
subst 16962 16958 16817 17040 17042
spec 16512 16944 16513
subst 16957 16959 16818 17043 17044
+ 7919 16629
+ 7918 17046
+ 8123 16648
+ 8122 17048
= 17049 9860
= 17048 1
+ 7919 16628
+ 7902 17052
+ 8123 16647
+ 8107 17054
= 17055 8785
= 17054 1
+ 7919 16627
+ 7904 17058
+ 8123 16646
+ 8109 17060
= 17061 8898
= 17060 1
+ 7919 16626
+ 7904 17064
+ 8123 16645
+ 8109 17066
= 17067 8898
= 17066 1
+ 7919 16625
+ 7906 17070
+ 8123 16644
+ 8111 17072
= 17073 9107
= 17072 1
+ 7919 16624
+ 7908 17076
+ 8123 16643
+ 8113 17078
= 17079 9220
= 17078 1
+ 7919 16623
+ 7910 17082
+ 8123 16642
+ 8115 17084
= 17085 9285
= 17084 1
+ 7919 16622
+ 7910 17088
+ 8123 16641
+ 8115 17090
= 17091 9285
= 17090 1
+ 7919 16621
+ 7912 17094
+ 8123 16640
+ 8117 17096
= 17097 9398
= 17096 1
+ 7919 16620
+ 7917 17100
+ 8123 16639
+ 8121 17102
= 17103 9740
= 17102 1
+ 7919 16619
+ 7918 17106
+ 8123 16638
+ 8122 17108
= 17109 9860
+ 8123 9860
+ 8122 10080
= 17111 17112
spec 10088 7918 10089
spec 17113 8006 17114
refl 17107
law 17116
subst 17110 17106 8008 17115 17117
spec 17113 16619 17114
subst 17105 17107 8009 17118 17119
refl 17101
law 17121
subst 17104 17100 8009 17120 17122
+ 8123 9740
+ 8121 10080
= 17124 17125
spec 10088 7917 10089
spec 17126 16620 17127
subst 17099 17101 16937 17123 17128
refl 17095
law 17130
subst 17098 17094 16937 17129 17131
+ 8123 9398
+ 8117 10080
= 17133 17134
spec 10088 7912 10089
spec 17135 16621 17136
subst 17093 17095 16938 17132 17137
refl 17089
law 17139
subst 17092 17088 16938 17138 17140
+ 8123 9285
+ 8115 10080
= 17142 17143
spec 10088 7910 10089
spec 17144 16622 17145
subst 17087 17089 16939 17141 17146
refl 17083
law 17148
subst 17086 17082 16939 17147 17149
spec 17144 16623 17145
subst 17081 17083 16940 17150 17151
refl 17077
law 17153
subst 17080 17076 16940 17152 17154
+ 8123 9220
+ 8113 10080
= 17156 17157
spec 10088 7908 10089
spec 17158 16624 17159
subst 17075 17077 16941 17155 17160
refl 17071
law 17162
subst 17074 17070 16941 17161 17163
+ 8123 9107
+ 8111 10080
= 17165 17166
spec 10088 7906 10089
spec 17167 16625 17168
subst 17069 17071 16942 17164 17169
refl 17065
law 17171
subst 17068 17064 16942 17170 17172
+ 8123 8898
+ 8109 10080
= 17174 17175
spec 10088 7904 10089
spec 17176 16626 17177
subst 17063 17065 16943 17173 17178
refl 17059
law 17180
subst 17062 17058 16943 17179 17181
spec 17176 16627 17177
subst 17057 17059 16944 17182 17183
refl 17053
law 17185
subst 17056 17052 16944 17184 17186
+ 8123 8785
+ 8107 10080
= 17188 17189
spec 10088 7902 10089
spec 17190 16628 17191
subst 17051 17053 16945 17187 17192
refl 17047
law 17194
subst 17050 17046 16945 17193 17195
+ 16631 1
= 17197 17112
spec 10487 7919 10488
spec 17198 16629 17199
subst 16936 17047 16946 17196 17200
subst 16936 16946 16818 17045 17201
refl 16932
law 17203
subst 16935 16931 16818 17202 17204
+ 16632 1
+ 8120 17197
= 17206 17207
spec 10557 16612 10558
spec 17208 16629 17209
subst 16810 16932 16819 17205 17210
subst 16810 16819 16716 16930 17211
refl 16806
law 17213
subst 16809 16805 16716 17212 17214
+ 16633 1
+ 8119 17206
= 17216 17217
spec 10572 16613 10573
spec 17218 16629 17219
subst 16708 16806 16717 17215 17220
subst 16708 16717 16674 16804 17221
refl 16704
law 17223
subst 16707 16703 16674 17222 17224
+ 16634 1
+ 8111 17216
= 17226 17227
spec 10707 16614 10708
spec 17228 16629 17229
subst 16671 16704 16675 17225 17230
subst 16671 16675 16663 16702 17231
refl 16667
law 17233
subst 16670 16666 16663 17232 17234
+ 16635 1
+ 8109 17226
= 17236 17237
spec 10752 16615 10753
spec 17238 16629 17239
subst 16662 16667 16664 17235 17240
subst 16662 16664 15643 16665 17241
refl 16658
law 17243
subst 16661 16657 15643 17242 17244
+ 16636 1
+ 8105 17236
= 17246 17247
spec 10882 16616 10883
spec 17248 16629 17249
subst 16656 16658 15644 17245 17250
refl 16652
law 17252
subst 16655 16651 15644 17251 17253
+ 16637 1
+ 8103 17246
= 17255 17256
spec 10907 16617 10908
spec 17257 16629 17258
subst 16650 16652 15645 17254 17259
* 11831 11839
* 11833 11839
+ 17261 17262
* 11845 11853
* 11847 11853
+ 17264 17265
= 17266 1
+ 16618 17262
+ 16637 17265
= 17269 17255
= 17265 1
+ 7920 7921
+ 7918 17272
+ 7917 17273
+ 7910 17274
+ 7908 17275
+ 7904 17276
+ 7902 17277
+ 7919 8003
+ 7918 17279
+ 7912 17280
+ 7910 17281
+ 7906 17282
+ 7904 17283
+ 17278 17284
+ 8124 8125
+ 8122 17286
+ 8121 17287
+ 8115 17288
+ 8113 17289
+ 8109 17290
+ 8107 17291
+ 8123 8127
+ 8122 17293
+ 8117 17294
+ 8115 17295
+ 8111 17296
+ 8109 17297
+ 17292 17298
= 17299 1
+ 17277 17284
+ 7902 17301
+ 17291 17298
+ 8107 17303
= 17304 8785
= 17303 1
+ 17276 17284
+ 7904 17307
+ 17290 17298
+ 8109 17309
= 17310 8898
= 17309 1
+ 7906 16624
+ 7904 17313
+ 7908 17314
+ 8111 16643
+ 8109 17316
+ 8113 17317
= 17318 1
+ 7908 17313
+ 7904 17320
+ 8113 17316
+ 8109 17322
= 17323 8898
spec 14470 16624 14471
refl 17321
law 17326
subst 17324 17320 16626 17325 17327
spec 14488 17313 14489
subst 17319 17321 16627 17328 17329
+ 17275 17284
+ 7908 17331
+ 17289 17298
+ 8113 17333
= 17334 9220
= 17333 1
+ 7906 16623
+ 7904 17337
+ 7910 17338
+ 8111 16642
+ 8109 17340
+ 8115 17341
= 17342 1
+ 7910 17337
+ 7904 17344
+ 8115 17340
+ 8109 17346
= 17347 8898
spec 14717 16623 14718
refl 17345
law 17350
subst 17348 17344 17313 17349 17351
spec 14736 17337 14737
subst 17343 17345 17314 17352 17353
+ 17274 17284
+ 7910 17355
+ 17288 17298
+ 8115 17357
= 17358 9285
= 17357 1
+ 7912 16620
+ 7910 17361
+ 7906 17362
+ 7904 17363
+ 7917 17364
+ 8117 16639
+ 8115 17366
+ 8111 17367
+ 8109 17368
+ 8121 17369
= 17370 1
+ 7917 17363
+ 7904 17372
+ 8121 17368
+ 8109 17374
= 17375 8898
= 17374 1
+ 7917 17362
+ 7906 17378
+ 8121 17367
+ 8111 17380
= 17381 9107
= 17380 1
+ 7917 17361
+ 7910 17384
+ 8121 17366
+ 8115 17386
= 17387 9285
spec 16243 16620 16244
refl 17385
law 17390
subst 17388 17384 16622 17389 17391
spec 16252 17361 16253
subst 17383 17385 16623 17392 17393
refl 17379
law 17395
subst 17382 17378 16623 17394 17396
spec 16275 17362 16276
subst 17377 17379 17337 17397 17398
refl 17373
law 17400
subst 17376 17372 17337 17399 17401
spec 16289 17363 16290
subst 17371 17373 17338 17402 17403
+ 17273 17284
+ 7917 17405
+ 17287 17298
+ 8121 17407
= 17408 9740
= 17407 1
+ 7912 16619
+ 7910 17411
+ 7906 17412
+ 7904 17413
+ 7918 17414
+ 8117 16638
+ 8115 17416
+ 8111 17417
+ 8109 17418
+ 8122 17419
= 17420 1
+ 7918 17413
+ 7904 17422
+ 8122 17418
+ 8109 17424
= 17425 8898
= 17424 1
+ 7918 17412
+ 7906 17428
+ 8122 17417
+ 8111 17430
= 17431 9107
= 17430 1
+ 7918 17411
+ 7910 17434
+ 8122 17416
+ 8115 17436
= 17437 9285
spec 16447 16619 16448
refl 17435
law 17440
subst 17438 17434 17361 17439 17441
spec 16456 17411 16457
subst 17433 17435 17362 17442 17443
refl 17429
law 17445
subst 17432 17428 17362 17444 17446
spec 16479 17412 16480
subst 17427 17429 17363 17447 17448
refl 17423
law 17450
subst 17426 17422 17363 17449 17451
spec 16493 17413 16494
subst 17421 17423 17364 17452 17453
+ 17272 17284
+ 7918 17455
+ 17286 17298
+ 8122 17457
= 17458 9860
= 17457 1
+ 7919 8004
+ 7918 17461
+ 7912 17462
+ 7910 17463
+ 7906 17464
+ 7904 17465
+ 7920 17466
+ 8123 8128
+ 8122 17468
+ 8117 17469
+ 8115 17470
+ 8111 17471
+ 8109 17472
+ 8124 17473
= 17474 1
+ 7920 17465
+ 7904 17476
+ 8124 17472
+ 8109 17478
= 17479 8898
= 17478 1
+ 7920 17464
+ 7906 17482
+ 8124 17471
+ 8111 17484
= 17485 9107
= 17484 1
+ 7920 17463
+ 7910 17488
+ 8124 17470
+ 8115 17490
= 17491 9285
= 17490 1
+ 7920 17462
+ 7912 17494
+ 8124 17469
+ 8117 17496
= 17497 9398
= 17496 1
+ 7920 17461
+ 7918 17500
+ 8124 17468
+ 8122 17502
= 17503 9860
+ 8124 10080
+ 8123 10200
= 17505 17506
spec 10208 7919 10209
spec 17507 8004 17508
refl 17501
law 17510
subst 17504 17500 8006 17509 17511
+ 8124 9860
+ 8122 10200
= 17513 17514
spec 10208 7918 10209
spec 17515 17461 17516
subst 17499 17501 16619 17512 17517
refl 17495
law 17519
subst 17498 17494 16619 17518 17520
+ 8124 9398
+ 8117 10200
= 17522 17523
spec 10208 7912 10209
spec 17524 17462 17525
subst 17493 17495 17411 17521 17526
refl 17489
law 17528
subst 17492 17488 17411 17527 17529
+ 8124 9285
+ 8115 10200
= 17531 17532
spec 10208 7910 10209
spec 17533 17463 17534
subst 17487 17489 17412 17530 17535
refl 17483
law 17537
subst 17486 17482 17412 17536 17538
+ 8124 9107
+ 8111 10200
= 17540 17541
spec 10208 7906 10209
spec 17542 17464 17543
subst 17481 17483 17413 17539 17544
refl 17477
law 17546
subst 17480 17476 17413 17545 17547
+ 8124 8898
+ 8109 10200
= 17549 17550
spec 10208 7904 10209
spec 17551 17465 17552
subst 17475 17477 17414 17548 17553
+ 7921 17284
+ 7920 17555
+ 8125 17298
+ 8124 17557
= 17558 10200
= 17557 1
+ 7921 17283
+ 7904 17561
+ 8125 17297
+ 8109 17563
= 17564 8898
= 17563 1
+ 7921 17282
+ 7906 17567
+ 8125 17296
+ 8111 17569
= 17570 9107
= 17569 1
+ 7921 17281
+ 7910 17573
+ 8125 17295
+ 8115 17575
= 17576 9285
= 17575 1
+ 7921 17280
+ 7912 17579
+ 8125 17294
+ 8117 17581
= 17582 9398
= 17581 1
+ 7921 17279
+ 7918 17585
+ 8125 17293
+ 8122 17587
= 17588 9860
+ 8125 10080
+ 8123 10270
= 17590 17591
spec 10278 7919 10279
spec 17592 8003 17593
refl 17586
law 17595
subst 17589 17585 17461 17594 17596
+ 8125 9860
+ 8122 10270
= 17598 17599
spec 10278 7918 10279
spec 17600 17279 17601
subst 17584 17586 17462 17597 17602
refl 17580
law 17604
subst 17583 17579 17462 17603 17605
+ 8125 9398
+ 8117 10270
= 17607 17608
spec 10278 7912 10279
spec 17609 17280 17610
subst 17578 17580 17463 17606 17611
refl 17574
law 17613
subst 17577 17573 17463 17612 17614
+ 8125 9285
+ 8115 10270
= 17616 17617
spec 10278 7910 10279
spec 17618 17281 17619
subst 17572 17574 17464 17615 17620
refl 17568
law 17622
subst 17571 17567 17464 17621 17623
+ 8125 9107
+ 8111 10270
= 17625 17626
spec 10278 7906 10279
spec 17627 17282 17628
subst 17566 17568 17465 17624 17629
refl 17562
law 17631
subst 17565 17561 17465 17630 17632
+ 8125 8898
+ 8109 10270
= 17634 17635
spec 10278 7904 10279
spec 17636 17283 17637
subst 17560 17562 17466 17633 17638
refl 17556
law 17640
subst 17559 17555 17466 17639 17641
+ 17286 1
+ 8124 10270
= 17643 17644
spec 10447 7921 10448
spec 17645 17284 17646
subst 17460 17556 17467 17642 17647
subst 17460 17467 17414 17554 17648
refl 17456
law 17650
subst 17459 17455 17414 17649 17651
+ 17287 1
+ 8122 17643
= 17653 17654
spec 10487 17272 10488
spec 17655 17284 17656
subst 17410 17456 17415 17652 17657
subst 17410 17415 17364 17454 17658
refl 17406
law 17660
subst 17409 17405 17364 17659 17661
+ 17288 1
+ 8121 17653
= 17663 17664
spec 10532 17273 10533
spec 17665 17284 17666
subst 17360 17406 17365 17662 17667
subst 17360 17365 17338 17404 17668
refl 17356
law 17670
subst 17359 17355 17338 17669 17671
+ 17289 1
+ 8115 17663
= 17673 17674
spec 10637 17274 10638
spec 17675 17284 17676
subst 17336 17356 17339 17672 17677
subst 17336 17339 17314 17354 17678
refl 17332
law 17680
subst 17335 17331 17314 17679 17681
+ 17290 1
+ 8113 17673
= 17683 17684
spec 10682 17275 10683
spec 17685 17284 17686
subst 17312 17332 17315 17682 17687
subst 17312 17315 16627 17330 17688
refl 17308
law 17690
subst 17311 17307 16627 17689 17691
+ 17291 1
+ 8109 17683
= 17693 17694
spec 10752 17276 10753
spec 17695 17284 17696
subst 17306 17308 16628 17692 17697
refl 17302
law 17699
subst 17305 17301 16628 17698 17700
+ 17292 1
+ 8107 17693
= 17702 17703
spec 10837 17277 10838
spec 17704 17284 17705
subst 17300 17302 16629 17701 17706
* 11832 11839
* 2362 11839
+ 17708 17709
* 11846 11853
* 2496 11853
+ 17711 17712
= 17713 1
+ 17278 17709
+ 17292 17712
= 17716 17702
= 17712 1
* 2362 11826
* 2362 11838
+ 17719 17720
* 2496 2362
* 2496 11852
+ 17722 17723
= 17724 1
+ 7904 17720
+ 8109 17723
= 17727 8898
= 17723 1
* 2362 11827
* 2362 11837
+ 17730 17731
* 2496 11841
* 2496 11851
+ 17733 17734
= 17735 1
+ 7906 17731
+ 8111 17734
= 17738 9107
= 17734 1
* 2362 11828
* 2362 11836
+ 17741 17742
* 2496 11842
* 2496 11850
+ 17744 17745
= 17746 1
+ 7910 17742
+ 8115 17745
= 17749 9285
= 17745 1
* 2362 11829
* 2362 11835
+ 17752 17753
* 2496 11843
* 2496 11849
+ 17755 17756
= 17757 1
+ 7912 17753
+ 8117 17756
= 17760 9398
= 17756 1
* 2362 11830
* 2362 11834
+ 17763 17764
* 2496 11844
* 2496 11848
+ 17766 17767
= 17768 1
+ 7918 17764
+ 8122 17767
= 17771 9860
= 17767 1
* 2362 11831
* 2362 11833
+ 17774 17775
* 2496 11845
* 2496 11847
+ 17777 17778
= 17779 1
+ 7919 17775
+ 8123 17778
= 17782 10080
= 17778 1
* 2362 11832
* 2362 2362
+ 17785 17786
* 2496 11846
* 2496 2496
+ 17788 17789
= 17790 1
+ 7921 17786
+ 8125 17789
= 17793 10270
= 17789 1
* 957 2362
* 5 17796
* 998 2496
* 17 17798
= 17799 70
= 17798 1
* 5 7880
* 218 17802
* 17 8087
* 236 17804
= 17805 1
* 696 7880
* 697 1
* 17 2568
= 17808 17809
spec 2414 218 2415
spec 17810 7880 17811
* 281 7880
* 301 8087
* 1 8087
= 17814 17815
spec 3083 5 3084
refl 17813
law 17818
subst 17816 281 696 17817 17819
= 1 17814
* 301 1
* 236 70
= 17822 17823
spec 11693 5 11694
spec 17824 7880 17825
subst 17821 17813 17803 17826 17819
subst 17806 17813 17807 17820 17827
subst 17806 17807 7911 17812 17828
* 453 2362
* 218 17830
* 597 2496
* 236 17832
= 17833 2568
= 17832 1
* 453 957
* 5 17836
* 597 998
* 17 17838
= 17839 70
= 17838 1
* 957 453
spec 11689 453 11695
* 2393 453
* 2395 597
= 17845 2398
refl 17844
law 17847
subst 17846 2393 957 2401 17848
= 1 17845
spec 11706 453 11707
subst 17850 17844 17836 17851 17848
subst 17841 17844 17842 17849 17852
subst 17841 17842 7880 17843 17853
refl 17837
law 17855
subst 17840 17836 7880 17854 17856
* 2405 957
spec 2410 957 2416
* 2418 957
* 2420 998
* 1 998
= 17861 17862
refl 17860
law 17864
subst 17863 2418 2405 2423 17865
= 1 17861
spec 2430 957 2437
subst 17867 17860 17830 17868 17865
subst 17835 17860 17858 17866 17869
subst 17835 17858 17837 17859 17870
subst 17835 17837 17802 17857 17871
refl 17831
law 17873
subst 17834 17830 17802 17872 17874
spec 11689 2362 11695
subst 17801 17831 17803 17875 17876
subst 17801 17803 7911 17829 17877
refl 17797
law 17879
subst 17800 17796 7911 17878 17880
* 2496 1
* 17 11687
= 17882 17883
spec 2414 957 2415
spec 17884 2362 17885
subst 17795 17797 7922 17881 17886
refl 17792
law 17888
subst 17794 17786 7922 17887 17889
+ 1 17789
= 17790 17891
= 17788 1
* 957 11832
* 5 17894
* 998 11846
* 17 17896
= 17897 70
= 17896 1
* 5 7876
* 218 17900
* 17 8083
* 236 17902
= 17903 1
* 696 7876
spec 17810 7876 17811
* 281 7876
* 301 8083
* 1 8083
= 17908 17909
refl 17907
law 17911
subst 17910 281 696 17817 17912
= 1 17908
spec 17824 7876 17825
subst 17914 17907 17901 17915 17912
subst 17904 17907 17905 17913 17916
subst 17904 17905 7909 17906 17917
* 453 11832
* 218 17919
* 597 11846
* 236 17921
= 17922 2568
= 17921 1
* 453 6939
* 5 17925
* 597 6965
* 17 17927
= 17928 70
= 17927 1
* 218 573
* 236 1581
= 17932 2568
spec 2399 451 2400
refl 17931
law 17935
subst 17933 573 1700 17934 17936
* 957 451
spec 11689 451 11695
* 2393 451
* 2395 453
= 17941 7893
refl 17940
law 17943
subst 17942 2393 957 2401 17944
= 1 17941
spec 11706 451 11707
subst 17946 17940 17925 17947 17944
subst 17930 17940 17938 17945 17948
subst 17930 17938 17931 17939 17949
subst 17930 17931 7876 17937 17950
refl 17926
law 17952
subst 17929 17925 7876 17951 17953
* 2405 6939
spec 2410 6939 2416
* 2418 6939
* 2420 6965
* 1 6965
= 17958 17959
refl 17957
law 17961
subst 17960 2418 2405 2423 17962
= 1 17958
spec 2430 6939 2437
subst 17964 17957 17919 17965 17962
subst 17924 17957 17955 17963 17966
subst 17924 17955 17926 17956 17967
subst 17924 17926 17900 17954 17968
refl 17920
law 17970
subst 17923 17919 17900 17969 17971
spec 11689 11832 11695
subst 17899 17920 17901 17972 17973
subst 17899 17901 7909 17918 17974
refl 17895
law 17976
subst 17898 17894 7909 17975 17977
spec 17884 11832 17885
subst 17893 17895 7921 17978 17979
refl 17787
law 17981
subst 17892 17785 7921 17980 17982
subst 17791 17792 8003 17890 17983
+ 11846 1
* 2496 17985
+ 17788 17882
= 17986 17987
* 112 11291
* 17989 8
* 17989 5
* 17989 1
+ 17991 17992
= 17990 17993
all 17994
spec 74 2362 929
spec 17995 11832 17996
spec 17988 2362 17997
subst 17784 17787 8003 17984 17998
refl 17781
law 18000
subst 17783 17775 8003 17999 18001
+ 1 17778
= 17779 18003
= 17777 1
* 957 11831
* 5 18006
* 998 11845
* 17 18008
= 18009 70
= 18008 1
* 5 7868
* 218 18012
* 17 8075
* 236 18014
= 18015 1
* 218 7868
* 5 18017
* 236 8075
* 17 18019
= 18020 70
= 18019 1
* 634 1693
* 1591 1
* 218 2568
= 18024 18025
spec 4309 218 4310
spec 18026 1693 18027
* 425 1693
* 1585 1783
* 1 1783
= 18030 18031
refl 18029
law 18033
subst 18032 425 634 3085 18034
= 1 18030
* 1585 1
* 236 288
= 18037 18038
spec 11693 127 11694
spec 18039 1693 18040
subst 18036 18029 18017 18041 18034
subst 18022 18029 18023 18035 18042
subst 18022 18023 7881 18028 18043
refl 18018
law 18045
subst 18021 18017 7881 18044 18046
* 696 7868
spec 17810 7868 17811
* 281 7868
* 301 8075
* 1 8075
= 18051 18052
refl 18050
law 18054
subst 18053 281 696 17817 18055
= 1 18051
spec 17824 7868 17825
subst 18057 18050 18013 18058 18055
subst 18016 18050 18048 18056 18059
subst 18016 18048 18018 18049 18060
subst 18016 18018 7905 18047 18061
* 453 11831
* 218 18063
* 597 11845
* 236 18065
= 18066 2568
= 18065 1
* 453 6938
* 5 18069
* 597 6964
* 17 18071
= 18072 70
= 18071 1
* 6938 453
spec 11728 453 11729
* 11731 453
* 11733 597
= 18078 2398
refl 18077
law 18080
subst 18079 11731 6938 11736 18081
= 1 18078
spec 11743 453 11744
subst 18083 18077 18069 18084 18081
subst 18074 18077 18075 18082 18085
subst 18074 18075 7868 18076 18086
refl 18070
law 18088
subst 18073 18069 7868 18087 18089
* 2405 6938
spec 2410 6938 2416
* 2418 6938
* 2420 6964
* 1 6964
= 18094 18095
refl 18093
law 18097
subst 18096 2418 2405 2423 18098
= 1 18094
spec 2430 6938 2437
subst 18100 18093 18063 18101 18098
subst 18068 18093 18091 18099 18102
subst 18068 18091 18070 18092 18103
subst 18068 18070 18012 18090 18104
refl 18064
law 18106
subst 18067 18063 18012 18105 18107
spec 11689 11831 11695
subst 18011 18064 18013 18108 18109
subst 18011 18013 7905 18062 18110
refl 18007
law 18112
subst 18010 18006 7905 18111 18113
spec 17884 11831 17885
subst 18005 18007 7919 18114 18115
refl 17776
law 18117
subst 18004 17774 7919 18116 18118
subst 17780 17781 17279 18002 18119
+ 11845 1
* 2496 18121
+ 17777 17882
= 18122 18123
spec 17995 11831 17996
spec 18124 11833 18125
subst 17773 17776 17279 18120 18126
refl 17770
law 18128
subst 17772 17764 17279 18127 18129
+ 1 17767
= 17768 18131
= 17766 1
* 957 11830
* 5 18134
* 998 11844
* 17 18136
= 18137 70
= 18136 1
* 5 7864
* 218 18140
* 17 8071
* 236 18142
= 18143 1
* 218 7864
* 5 18145
* 236 8071
* 17 18147
= 18148 70
= 18147 1
* 634 1700
spec 18026 1700 18027
* 425 1700
* 1585 1790
* 1 1790
= 18154 18155
refl 18153
law 18157
subst 18156 425 634 3085 18158
= 1 18154
spec 18039 1700 18040
subst 18160 18153 18145 18161 18158
subst 18150 18153 18151 18159 18162
subst 18150 18151 7877 18152 18163
refl 18146
law 18165
subst 18149 18145 7877 18164 18166
* 696 7864
spec 17810 7864 17811
* 281 7864
* 301 8071
* 1 8071
= 18171 18172
refl 18170
law 18174
subst 18173 281 696 17817 18175
= 1 18171
spec 17824 7864 17825
subst 18177 18170 18141 18178 18175
subst 18144 18170 18168 18176 18179
subst 18144 18168 18146 18169 18180
subst 18144 18146 7903 18167 18181
* 453 11830
* 218 18183
* 597 11844
* 236 18185
= 18186 2568
= 18185 1
* 453 704
* 5 18189
* 597 957
* 17 18191
= 18192 70
= 18191 1
* 127 573
* 218 1581
= 18196 288
refl 18195
law 18198
subst 18197 573 1700 17934 18199
* 6938 451
spec 11728 451 11729
* 11731 451
* 11733 453
= 18204 7893
refl 18203
law 18206
subst 18205 11731 6938 11736 18207
= 1 18204
spec 11743 451 11744
subst 18209 18203 18189 18210 18207
subst 18194 18203 18201 18208 18211
subst 18194 18201 18195 18202 18212
subst 18194 18195 7864 18200 18213
refl 18190
law 18215
subst 18193 18189 7864 18214 18216
* 2405 704
spec 2410 704 2416
* 2418 704
* 2420 957
= 18221 11829
refl 18220
law 18223
subst 18222 2418 2405 2423 18224
= 1 18221
spec 2430 704 2437
subst 18226 18220 18183 18227 18224
subst 18188 18220 18218 18225 18228
subst 18188 18218 18190 18219 18229
subst 18188 18190 18140 18217 18230
refl 18184
law 18232
subst 18187 18183 18140 18231 18233
spec 11689 11830 11695
subst 18139 18184 18141 18234 18235
subst 18139 18141 7903 18182 18236
refl 18135
law 18238
subst 18138 18134 7903 18237 18239
spec 17884 11830 17885
subst 18133 18135 7918 18240 18241
refl 17765
law 18243
subst 18132 17763 7918 18242 18244
subst 17769 17770 17280 18130 18245
+ 11844 1
* 2496 18247
+ 17766 17882
= 18248 18249
spec 17995 11830 17996
spec 18250 11834 18251
subst 17762 17765 17280 18246 18252
refl 17759
law 18254
subst 17761 17753 17280 18253 18255
+ 1 17756
= 17757 18257
= 17755 1
* 5 7891
* 17 8098
= 18261 1
* 64 7890
* 2816 1
* 5 70
= 18264 18265
spec 85 5 4293
spec 18266 7890 18267
* 59 7890
* 69 8097
* 1 8097
= 18270 18271
refl 18269
law 18273
subst 18272 59 64 2847 18274
= 1 18270
spec 2414 1 2415
spec 84 7890 18277
subst 18276 18269 18260 18278 18274
subst 18262 18269 18263 18275 18279
subst 18262 18263 7912 18268 18280
* 957 11829
* 5 18282
* 998 11843
* 17 18284
= 18285 70
= 18284 1
* 1 7880
* 218 18288
* 5 8087
* 236 18290
= 18291 1
* 989 7880
* 693 1
* 5 2568
= 18294 18295
spec 85 218 4293
spec 18296 7880 18297
* 288 7880
* 3111 8087
= 18300 17815
spec 3083 1 3084
refl 18299
law 18303
subst 18301 288 989 18302 18304
= 1 18300
spec 11693 1 11694
spec 4308 7880 18307
subst 18306 18299 18289 18308 18304
subst 18292 18299 18293 18305 18309
subst 18292 18293 7891 18298 18310
* 453 11829
* 218 18312
* 597 11843
* 236 18314
= 18315 2568
= 18314 1
* 1 17836
* 5 17838
= 18319 59
refl 18318
law 18321
subst 18320 17836 7880 17854 18322
* 7893 957
spec 11548 957 11549
* 3206 957
* 11552 998
= 18327 17862
refl 18326
law 18329
subst 18328 3206 7893 11555 18330
= 1 18327
spec 11562 957 11563
subst 18332 18326 18312 18333 18330
subst 18317 18326 18324 18331 18334
subst 18317 18324 18318 18325 18335
subst 18317 18318 18288 18323 18336
refl 18313
law 18338
subst 18316 18312 18288 18337 18339
spec 11689 11829 11695
subst 18287 18313 18289 18340 18341
subst 18287 18289 7891 18311 18342
refl 18283
law 18344
subst 18286 18282 7891 18343 18345
spec 17884 11829 17885
subst 18259 18283 18260 18346 18347
subst 18259 18260 7912 18281 18348
refl 17754
law 18350
subst 18258 17752 7912 18349 18351
subst 17758 17759 17281 18256 18352
+ 11843 1
* 2496 18354
+ 17755 17882
= 18355 18356
spec 17995 11829 17996
spec 18357 11835 18358
subst 17751 17754 17281 18353 18359
refl 17748
law 18361
subst 17750 17742 17281 18360 18362
+ 1 17745
= 17746 18364
= 17744 1
* 5 7888
* 17 8095
= 18368 1
* 64 7887
spec 18266 7887 18267
* 59 7887
* 69 8094
* 1 8094
= 18373 18374
refl 18372
law 18376
subst 18375 59 64 2847 18377
= 1 18373
spec 84 7887 18277
subst 18379 18372 18367 18380 18377
subst 18369 18372 18370 18378 18381
subst 18369 18370 7910 18371 18382
* 957 11828
* 5 18384
* 998 11842
* 17 18386
= 18387 70
= 18386 1
* 1 7876
* 218 18390
* 5 8083
* 236 18392
= 18393 1
* 989 7876
spec 18296 7876 18297
* 288 7876
* 3111 8083
= 18398 17909
refl 18397
law 18400
subst 18399 288 989 18302 18401
= 1 18398
spec 4308 7876 18307
subst 18403 18397 18391 18404 18401
subst 18394 18397 18395 18402 18405
subst 18394 18395 7888 18396 18406
* 453 11828
* 218 18408
* 597 11842
* 236 18410
= 18411 2568
= 18410 1
* 1 17925
* 5 17927
= 18415 59
refl 18414
law 18417
subst 18416 17925 7876 17951 18418
* 7893 6939
spec 11548 6939 11549
* 3206 6939
* 11552 6965
= 18423 17959
refl 18422
law 18425
subst 18424 3206 7893 11555 18426
= 1 18423
spec 11562 6939 11563
subst 18428 18422 18408 18429 18426
subst 18413 18422 18420 18427 18430
subst 18413 18420 18414 18421 18431
subst 18413 18414 18390 18419 18432
refl 18409
law 18434
subst 18412 18408 18390 18433 18435
spec 11689 11828 11695
subst 18389 18409 18391 18436 18437
subst 18389 18391 7888 18407 18438
refl 18385
law 18440
subst 18388 18384 7888 18439 18441
spec 17884 11828 17885
subst 18366 18385 18367 18442 18443
subst 18366 18367 7910 18383 18444
refl 17743
law 18446
subst 18365 17741 7910 18445 18447
subst 17747 17748 17282 18363 18448
+ 11842 1
* 2496 18450
+ 17744 17882
= 18451 18452
spec 17995 11828 17996
spec 18453 11836 18454
subst 17740 17743 17282 18449 18455
refl 17737
law 18457
subst 17739 17731 17282 18456 18458
+ 1 17734
= 17735 18460
= 17733 1
* 5 7882
* 17 8089
= 18464 1
* 64 7881
spec 18266 7881 18267
* 59 7881
* 69 8088
* 1 8088
= 18469 18470
refl 18468
law 18472
subst 18471 59 64 2847 18473
= 1 18469
spec 84 7881 18277
subst 18475 18468 18463 18476 18473
subst 18465 18468 18466 18474 18477
subst 18465 18466 7906 18467 18478
* 957 11827
* 5 18480
* 998 11841
* 17 18482
= 18483 70
= 18482 1
* 1 7868
* 218 18486
* 5 8075
* 236 18488
= 18489 1
* 1 18017
* 5 18019
= 18492 59
refl 18491
law 18494
subst 18493 18017 7881 18044 18495
* 989 7868
spec 18296 7868 18297
* 288 7868
* 3111 8075
= 18500 18052
refl 18499
law 18502
subst 18501 288 989 18302 18503
= 1 18500
spec 4308 7868 18307
subst 18505 18499 18487 18506 18503
subst 18490 18499 18497 18504 18507
subst 18490 18497 18491 18498 18508
subst 18490 18491 7882 18496 18509
* 453 11827
* 218 18511
* 597 11841
* 236 18513
= 18514 2568
= 18513 1
* 1 18069
* 5 18071
= 18518 59
refl 18517
law 18520
subst 18519 18069 7868 18087 18521
* 7893 6938
spec 11548 6938 11549
* 3206 6938
* 11552 6964
= 18526 18095
refl 18525
law 18528
subst 18527 3206 7893 11555 18529
= 1 18526
spec 11562 6938 11563
subst 18531 18525 18511 18532 18529
subst 18516 18525 18523 18530 18533
subst 18516 18523 18517 18524 18534
subst 18516 18517 18486 18522 18535
refl 18512
law 18537
subst 18515 18511 18486 18536 18538
spec 11689 11827 11695
subst 18485 18512 18487 18539 18540
subst 18485 18487 7882 18510 18541
refl 18481
law 18543
subst 18484 18480 7882 18542 18544
spec 17884 11827 17885
subst 18462 18481 18463 18545 18546
subst 18462 18463 7906 18479 18547
refl 17732
law 18549
subst 18461 17730 7906 18548 18550
subst 17736 17737 17283 18459 18551
+ 11841 1
* 2496 18553
+ 17733 17882
= 18554 18555
spec 17995 11827 17996
spec 18556 11837 18557
subst 17729 17732 17283 18552 18558
refl 17726
law 18560
subst 17728 17720 17283 18559 18561
+ 1 17723
= 17724 18563
= 17722 1
* 5 7878
* 17 8085
= 18567 1
* 64 7877
spec 18266 7877 18267
* 59 7877
* 69 8084
* 1 8084
= 18572 18573
refl 18571
law 18575
subst 18574 59 64 2847 18576
= 1 18572
spec 84 7877 18277
subst 18578 18571 18566 18579 18576
subst 18568 18571 18569 18577 18580
subst 18568 18569 7904 18570 18581
* 957 11826
* 5 18583
* 998 2362
* 17 18585
= 18586 70
= 18585 1
* 1 7864
* 218 18589
* 5 8071
* 236 18591
= 18592 1
* 1 18145
* 5 18147
= 18595 59
refl 18594
law 18597
subst 18596 18145 7877 18164 18598
* 989 7864
spec 18296 7864 18297
* 288 7864
* 3111 8071
= 18603 18172
refl 18602
law 18605
subst 18604 288 989 18302 18606
= 1 18603
spec 4308 7864 18307
subst 18608 18602 18590 18609 18606
subst 18593 18602 18600 18607 18610
subst 18593 18600 18594 18601 18611
subst 18593 18594 7878 18599 18612
* 453 11826
* 218 18614
* 597 2362
* 236 18616
= 18617 2568
= 18616 1
* 1 18189
* 5 18191
= 18621 59
refl 18620
law 18623
subst 18622 18189 7864 18214 18624
* 7893 704
spec 11548 704 11549
* 3206 704
* 11552 957
= 18629 11829
refl 18628
law 18631
subst 18630 3206 7893 11555 18632
= 1 18629
spec 11562 704 11563
subst 18634 18628 18614 18635 18632
subst 18619 18628 18626 18633 18636
subst 18619 18626 18620 18627 18637
subst 18619 18620 18589 18625 18638
refl 18615
law 18640
subst 18618 18614 18589 18639 18641
spec 11689 11826 11695
subst 18588 18615 18590 18642 18643
subst 18588 18590 7878 18613 18644
refl 18584
law 18646
subst 18587 18583 7878 18645 18647
spec 17884 11826 17885
subst 18565 18584 18566 18648 18649
subst 18565 18566 7904 18582 18650
refl 17721
law 18652
subst 18564 17719 7904 18651 18653
subst 17725 17726 17284 18562 18654
+ 2362 1
* 2496 18656
+ 17722 17882
= 18657 18658
spec 17995 11826 17996
spec 18659 11838 18660
subst 17718 17721 17284 18655 18661
refl 17715
law 18663
subst 17717 17709 17284 18662 18664
+ 1 17712
= 17713 18666
= 17711 1
* 11832 11826
* 11832 11838
+ 18669 18670
* 11846 2362
* 11846 11852
+ 18672 18673
= 18674 1
+ 7902 18670
+ 8107 18673
= 18677 8785
= 18673 1
* 11832 11827
* 11832 11837
+ 18680 18681
* 11846 11841
* 11846 11851
+ 18683 18684
= 18685 1
+ 7904 18681
+ 8109 18684
= 18688 8898
= 18684 1
* 11832 11828
* 11832 11836
+ 18691 18692
* 11846 11842
* 11846 11850
+ 18694 18695
= 18696 1
+ 7908 18692
+ 8113 18695
= 18699 9220
= 18695 1
* 11832 11829
* 11832 11835
+ 18702 18703
* 11846 11843
* 11846 11849
+ 18705 18706
= 18707 1
+ 7910 18703
+ 8115 18706
= 18710 9285
= 18706 1
* 11832 11830
* 11832 11834
+ 18713 18714
* 11846 11844
* 11846 11848
+ 18716 18717
= 18718 1
+ 7917 18714
+ 8121 18717
= 18721 9740
= 18717 1
* 11832 11831
* 11832 11833
+ 18724 18725
* 11846 11845
* 11846 11847
+ 18727 18728
= 18729 1
+ 7918 18725
+ 8122 18728
= 18732 9860
= 18728 1
* 11832 11832
* 11832 2362
+ 18735 18736
* 11846 11846
* 11846 2496
+ 18738 18739
= 18740 1
+ 7920 18736
+ 8124 18739
= 18743 10200
= 18739 1
* 6939 2362
* 5 18746
* 6965 2496
* 17 18748
= 18749 70
= 18748 1
* 451 2362
* 218 18752
* 453 2496
* 236 18754
= 18755 2568
= 18754 1
* 451 957
* 5 18758
* 453 998
* 17 18760
= 18761 70
= 18760 1
* 6939 453
* 6965 1
* 236 3206
= 18765 18766
spec 11693 451 11694
spec 18767 453 18768
* 451 218
* 18770 453
* 453 236
* 18772 597
= 18773 2398
= 3206 7893
spec 66 451 929
spec 18775 218 18776
refl 18771
law 18778
subst 18774 18770 6939 18777 18779
= 1 18773
* 18772 1
* 453 2568
= 18782 18783
all 11562
spec 86 451 929
spec 18785 218 18786
spec 18784 453 18787
subst 18781 18771 18758 18788 18779
subst 18763 18771 18764 18780 18789
subst 18763 18764 7876 18769 18790
refl 18759
law 18792
subst 18762 18758 7876 18791 18793
* 5 451
* 18795 957
* 17 453
* 18797 1
* 17 3206
= 18798 18799
spec 2414 451 2415
spec 18800 957 18801
* 3223 957
* 453 17
* 18804 998
= 18805 17862
spec 18775 5 18776
refl 18803
law 18808
subst 18806 3223 18795 18807 18809
= 1 18805
* 18804 1
* 453 70
= 18812 18813
spec 18785 5 18786
spec 18814 957 18815
subst 18811 18803 18752 18816 18809
subst 18757 18803 18796 18810 18817
subst 18757 18796 18759 18802 18818
subst 18757 18759 17900 18794 18819
refl 18753
law 18821
subst 18756 18752 17900 18820 18822
spec 18767 2362 18768
subst 18751 18753 17901 18823 18824
subst 18751 17901 7909 17918 18825
refl 18747
law 18827
subst 18750 18746 7909 18826 18828
* 11846 1
* 17 18765
= 18830 18831
spec 2414 6939 2415
spec 18832 2362 18833
subst 18745 18747 7921 18829 18834
refl 18742
law 18836
subst 18744 18736 7921 18835 18837
+ 1 18739
= 18740 18839
= 18738 1
* 6939 11832
* 5 18842
* 6965 11846
* 17 18844
= 18845 70
= 18844 1
* 5 7872
* 218 18848
* 17 8079
* 236 18850
= 18851 1
* 696 7872
spec 17810 7872 17811
* 281 7872
* 301 8079
* 1 8079
= 18856 18857
refl 18855
law 18859
subst 18858 281 696 17817 18860
= 1 18856
spec 17824 7872 17825
subst 18862 18855 18849 18863 18860
subst 18852 18855 18853 18861 18864
subst 18852 18853 7907 18854 18865
* 451 11832
* 218 18867
* 453 11846
* 236 18869
= 18870 2568
= 18869 1
* 451 6939
* 5 18873
* 453 6965
* 17 18875
= 18876 70
= 18875 1
* 6939 451
spec 18767 451 18768
* 18770 451
* 18772 453
= 18882 7893
refl 18881
law 18884
subst 18883 18770 6939 18777 18885
= 1 18882
spec 18784 451 18787
subst 18887 18881 18873 18888 18885
subst 18878 18881 18879 18886 18889
subst 18878 18879 7872 18880 18890
refl 18874
law 18892
subst 18877 18873 7872 18891 18893
* 18795 6939
spec 18800 6939 18801
* 3223 6939
* 18804 6965
= 18898 17959
refl 18897
law 18900
subst 18899 3223 18795 18807 18901
= 1 18898
spec 18814 6939 18815
subst 18903 18897 18867 18904 18901
subst 18872 18897 18895 18902 18905
subst 18872 18895 18874 18896 18906
subst 18872 18874 18848 18894 18907
refl 18868
law 18909
subst 18871 18867 18848 18908 18910
spec 18767 11832 18768
subst 18847 18868 18849 18911 18912
subst 18847 18849 7907 18866 18913
refl 18843
law 18915
subst 18846 18842 7907 18914 18916
spec 18832 11832 18833
subst 18841 18843 7920 18917 18918
refl 18737
law 18920
subst 18840 18735 7920 18919 18921
subst 18741 18742 17272 18838 18922
* 11846 17985
+ 18738 18830
= 18924 18925
* 234 597
* 112 18927
* 18928 8
* 18928 5
* 18928 1
+ 18930 18931
= 18929 18932
all 18933
spec 74 11832 929
spec 18934 11832 18935
spec 18926 2362 18936
subst 18734 18737 17272 18923 18937
refl 18731
law 18939
subst 18733 18725 17272 18938 18940
+ 1 18728
= 18729 18942
= 18727 1
* 6939 11831
* 5 18945
* 6965 11845
* 17 18947
= 18948 70
= 18947 1
* 451 11831
* 218 18951
* 453 11845
* 236 18953
= 18954 2568
= 18953 1
* 451 6938
* 5 18957
* 453 6964
* 17 18959
= 18960 70
= 18959 1
* 704 453
* 957 1
* 218 3206
= 18964 18965
spec 4309 451 4310
spec 18966 453 18967
* 451 127
* 18969 453
* 2393 597
= 18971 2398
spec 18775 127 18776
refl 18970
law 18974
subst 18972 18969 704 18973 18975
= 1 18971
* 2393 1
* 453 288
= 18978 18979
spec 18785 127 18786
spec 18980 453 18981
subst 18977 18970 18957 18982 18975
subst 18962 18970 18963 18976 18983
subst 18962 18963 7864 18968 18984
refl 18958
law 18986
subst 18961 18957 7864 18985 18987
* 18795 6938
spec 18800 6938 18801
* 3223 6938
* 18804 6964
= 18992 18095
refl 18991
law 18994
subst 18993 3223 18795 18807 18995
= 1 18992
spec 18814 6938 18815
subst 18997 18991 18951 18998 18995
subst 18956 18991 18989 18996 18999
subst 18956 18989 18958 18990 19000
subst 18956 18958 18140 18988 19001
refl 18952
law 19003
subst 18955 18951 18140 19002 19004
spec 18767 11831 18768
subst 18950 18952 18141 19005 19006
subst 18950 18141 7903 18182 19007
refl 18946
law 19009
subst 18949 18945 7903 19008 19010
spec 18832 11831 18833
subst 18944 18946 7918 19011 19012
refl 18726
law 19014
subst 18943 18724 7918 19013 19015
subst 18730 18731 17273 18941 19016
* 11846 18121
+ 18727 18830
= 19018 19019
spec 18934 11831 18935
spec 19020 11833 19021
subst 18723 18726 17273 19017 19022
refl 18720
law 19024
subst 18722 18714 17273 19023 19025
+ 1 18717
= 18718 19027
= 18716 1
* 6939 11830
* 5 19030
* 6965 11844
* 17 19032
= 19033 70
= 19032 1
* 5 7860
* 218 19036
* 17 7880
* 236 19038
= 19039 1
* 218 7860
* 5 19041
* 236 7880
* 17 19043
= 19044 70
= 19043 1
* 634 1587
spec 18026 1587 18027
* 425 1587
* 1585 1693
* 1 1693
= 19050 19051
refl 19049
law 19053
subst 19052 425 634 3085 19054
= 1 19050
spec 18039 1587 18040
subst 19056 19049 19041 19057 19054
subst 19046 19049 19047 19055 19058
subst 19046 19047 7873 19048 19059
refl 19042
law 19061
subst 19045 19041 7873 19060 19062
* 696 7860
spec 17810 7860 17811
* 281 7860
* 301 7880
= 19067 18288
refl 19066
law 19069
subst 19068 281 696 17817 19070
= 1 19067
spec 17824 7860 17825
subst 19072 19066 19037 19073 19070
subst 19040 19066 19064 19071 19074
subst 19040 19064 19042 19065 19075
subst 19040 19042 7901 19063 19076
* 451 11830
* 218 19078
* 453 11844
* 236 19080
= 19081 2568
= 19080 1
* 451 704
* 5 19084
* 17 17836
= 19086 70
= 17836 1
* 704 451
spec 18966 451 18967
* 18969 451
= 17844 7893
refl 19091
law 19093
subst 19092 18969 704 18973 19094
= 1 17844
spec 18980 451 18981
subst 19096 19091 19084 19097 19094
subst 19088 19091 19089 19095 19098
subst 19088 19089 7860 19090 19099
refl 19085
law 19101
subst 19087 19084 7860 19100 19102
* 18795 704
spec 18800 704 18801
* 3223 704
* 18804 957
= 19107 11829
refl 19106
law 19109
subst 19108 3223 18795 18807 19110
= 1 19107
spec 18814 704 18815
subst 19112 19106 19078 19113 19110
subst 19083 19106 19104 19111 19114
subst 19083 19104 19085 19105 19115
subst 19083 19085 19036 19103 19116
refl 19079
law 19118
subst 19082 19078 19036 19117 19119
spec 18767 11830 18768
subst 19035 19079 19037 19120 19121
subst 19035 19037 7901 19077 19122
refl 19031
law 19124
subst 19034 19030 7901 19123 19125
spec 18832 11830 18833
subst 19029 19031 7917 19126 19127
refl 18715
law 19129
subst 19028 18713 7917 19128 19130
subst 18719 18720 17274 19026 19131
* 11846 18247
+ 18716 18830
= 19133 19134
spec 18934 11830 18935
spec 19135 11834 19136
subst 18712 18715 17274 19132 19137
refl 18709
law 19139
subst 18711 18703 17274 19138 19140
+ 1 18706
= 18707 19142
= 18705 1
* 6939 11829
* 5 19145
* 6965 11843
* 17 19147
= 19148 70
= 19147 1
* 451 11829
* 218 19151
* 453 11843
* 236 19153
= 19154 2568
= 19153 1
* 1 18758
* 5 18760
= 19158 59
refl 19157
law 19160
subst 19159 18758 7876 18791 19161
* 2338 957
* 2405 1
* 5 3206
= 19164 19165
spec 85 451 4293
spec 19166 957 19167
* 2582 957
* 2418 998
= 19170 17862
spec 18775 1 18776
refl 19169
law 19173
subst 19171 2582 2338 19172 19174
= 1 19170
* 2418 1
* 453 59
= 19177 19178
spec 18785 1 18786
spec 19179 957 19180
subst 19176 19169 19151 19181 19174
subst 19156 19169 19163 19175 19182
subst 19156 19163 19157 19168 19183
subst 19156 19157 18390 19162 19184
refl 19152
law 19186
subst 19155 19151 18390 19185 19187
spec 18767 11829 18768
subst 19150 19152 18391 19188 19189
subst 19150 18391 7888 18407 19190
refl 19146
law 19192
subst 19149 19145 7888 19191 19193
spec 18832 11829 18833
subst 19144 19146 18367 19194 19195
subst 19144 18367 7910 18383 19196
refl 18704
law 19198
subst 19143 18702 7910 19197 19199
subst 18708 18709 17275 19141 19200
* 11846 18354
+ 18705 18830
= 19202 19203
spec 18934 11829 18935
spec 19204 11835 19205
subst 18701 18704 17275 19201 19206
refl 18698
law 19208
subst 18700 18692 17275 19207 19209
+ 1 18695
= 18696 19211
= 18694 1
* 5 7885
* 17 8092
= 19215 1
* 64 7884
spec 18266 7884 18267
* 59 7884
* 69 8091
* 1 8091
= 19220 19221
refl 19219
law 19223
subst 19222 59 64 2847 19224
= 1 19220
spec 84 7884 18277
subst 19226 19219 19214 19227 19224
subst 19216 19219 19217 19225 19228
subst 19216 19217 7908 19218 19229
* 6939 11828
* 5 19231
* 6965 11842
* 17 19233
= 19234 70
= 19233 1
* 1 7872
* 218 19237
* 5 8079
* 236 19239
= 19240 1
* 989 7872
spec 18296 7872 18297
* 288 7872
* 3111 8079
= 19245 18857
refl 19244
law 19247
subst 19246 288 989 18302 19248
= 1 19245
spec 4308 7872 18307
subst 19250 19244 19238 19251 19248
subst 19241 19244 19242 19249 19252
subst 19241 19242 7885 19243 19253
* 451 11828
* 218 19255
* 453 11842
* 236 19257
= 19258 2568
= 19257 1
* 1 18873
* 5 18875
= 19262 59
refl 19261
law 19264
subst 19263 18873 7872 18891 19265
* 2338 6939
spec 19166 6939 19167
* 2582 6939
* 2418 6965
= 19270 17959
refl 19269
law 19272
subst 19271 2582 2338 19172 19273
= 1 19270
spec 19179 6939 19180
subst 19275 19269 19255 19276 19273
subst 19260 19269 19267 19274 19277
subst 19260 19267 19261 19268 19278
subst 19260 19261 19237 19266 19279
refl 19256
law 19281
subst 19259 19255 19237 19280 19282
spec 18767 11828 18768
subst 19236 19256 19238 19283 19284
subst 19236 19238 7885 19254 19285
refl 19232
law 19287
subst 19235 19231 7885 19286 19288
spec 18832 11828 18833
subst 19213 19232 19214 19289 19290
subst 19213 19214 7908 19230 19291
refl 18693
law 19293
subst 19212 18691 7908 19292 19294
subst 18697 18698 17276 19210 19295
* 11846 18450
+ 18694 18830
= 19297 19298
spec 18934 11828 18935
spec 19299 11836 19300
subst 18690 18693 17276 19296 19301
refl 18687
law 19303
subst 18689 18681 17276 19302 19304
+ 1 18684
= 18685 19306
= 18683 1
* 6939 11827
* 5 19309
* 6965 11841
* 17 19311
= 19312 70
= 19311 1
* 451 11827
* 218 19315
* 453 11841
* 236 19317
= 19318 2568
= 19317 1
* 1 18957
* 5 18959
= 19322 59
refl 19321
law 19324
subst 19323 18957 7864 18985 19325
* 2338 6938
spec 19166 6938 19167
* 2582 6938
* 2418 6964
= 19330 18095
refl 19329
law 19332
subst 19331 2582 2338 19172 19333
= 1 19330
spec 19179 6938 19180
subst 19335 19329 19315 19336 19333
subst 19320 19329 19327 19334 19337
subst 19320 19327 19321 19328 19338
subst 19320 19321 18589 19326 19339
refl 19316
law 19341
subst 19319 19315 18589 19340 19342
spec 18767 11827 18768
subst 19314 19316 18590 19343 19344
subst 19314 18590 7878 18613 19345
refl 19310
law 19347
subst 19313 19309 7878 19346 19348
spec 18832 11827 18833
subst 19308 19310 18566 19349 19350
subst 19308 18566 7904 18582 19351
refl 18682
law 19353
subst 19307 18680 7904 19352 19354
subst 18686 18687 17277 19305 19355
* 11846 18553
+ 18683 18830
= 19357 19358
spec 18934 11827 18935
spec 19359 11837 19360
subst 18679 18682 17277 19356 19361
refl 18676
law 19363
subst 18678 18670 17277 19362 19364
+ 1 18673
= 18674 19366
= 18672 1
* 5 7874
* 17 8081
= 19370 1
* 64 7873
spec 18266 7873 18267
* 59 7873
* 69 8080
* 1 8080
= 19375 19376
refl 19374
law 19378
subst 19377 59 64 2847 19379
= 1 19375
spec 84 7873 18277
subst 19381 19374 19369 19382 19379
subst 19371 19374 19372 19380 19383
subst 19371 19372 7902 19373 19384
* 6939 11826
* 5 19386
* 6965 2362
* 17 19388
= 19389 70
= 19388 1
* 1 7860
* 218 19392
* 236 17802
= 19394 1
* 1 19041
* 5 19043
= 19397 59
refl 19396
law 19399
subst 19398 19041 7873 19060 19400
* 989 7860
spec 18296 7860 18297
* 288 7860
* 3111 7880
= 19405 18288
refl 19404
law 19407
subst 19406 288 989 18302 19408
= 1 19405
spec 4308 7860 18307
subst 19410 19404 19393 19411 19408
subst 19395 19404 19402 19409 19412
subst 19395 19402 19396 19403 19413
subst 19395 19396 7874 19401 19414
* 451 11826
* 218 19416
* 236 17830
= 19418 2568
= 17830 1
* 1 19084
= 17837 59
refl 19421
law 19423
subst 19422 19084 7860 19100 19424
* 2338 704
spec 19166 704 19167
* 2582 704
= 17860 11829
refl 19428
law 19430
subst 19429 2582 2338 19172 19431
= 1 17860
spec 19179 704 19180
subst 19433 19428 19416 19434 19431
subst 19420 19428 19426 19432 19435
subst 19420 19426 19421 19427 19436
subst 19420 19421 19392 19425 19437
refl 19417
law 19439
subst 19419 19416 19392 19438 19440
spec 18767 11826 18768
subst 19391 19417 19393 19441 19442
subst 19391 19393 7874 19415 19443
refl 19387
law 19445
subst 19390 19386 7874 19444 19446
spec 18832 11826 18833
subst 19368 19387 19369 19447 19448
subst 19368 19369 7902 19385 19449
refl 18671
law 19451
subst 19367 18669 7902 19450 19452
subst 18675 18676 17278 19365 19453
* 11846 18656
+ 18672 18830
= 19455 19456
spec 18934 11826 18935
spec 19457 11838 19458
subst 18668 18671 17278 19454 19459
refl 17710
law 19461
subst 18667 17708 17278 19460 19462
subst 17714 17715 17285 18665 19463
* 11847 1
+ 18830 17882
= 19465 19466
+ 18928 5
* 19468 1
+ 18931 59
= 19469 19470
all 19471
spec 80 11832 929
spec 19472 2362 19473
spec 19467 11839 19474
subst 17271 17710 17285 19464 19475
subst 17271 17285 16629 17707 19476
refl 17268
law 19478
subst 17270 17262 16629 19477 19479
+ 1 17265
= 17266 19481
= 17264 1
* 11831 11826
* 11831 11838
+ 19484 19485
* 11845 2362
* 11845 11852
+ 19487 19488
= 19489 1
+ 7898 19485
+ 8103 19488
= 19492 8607
= 19488 1
* 11831 11827
* 11831 11837
+ 19495 19496
* 11845 11841
* 11845 11851
+ 19498 19499
= 19500 1
+ 7900 19496
+ 8105 19499
= 19503 8720
= 19499 1
* 11831 11828
* 11831 11836
+ 19506 19507
* 11845 11842
* 11845 11850
+ 19509 19510
= 19511 1
+ 7904 19507
+ 8109 19510
= 19514 8898
= 19510 1
* 11831 11829
* 11831 11835
+ 19517 19518
* 11845 11843
* 11845 11849
+ 19520 19521
= 19522 1
+ 7906 19518
+ 8111 19521
= 19525 9107
= 19521 1
* 11831 11830
* 11831 11834
+ 19528 19529
* 11845 11844
* 11845 11848
+ 19531 19532
= 19533 1
+ 7915 19529
+ 8119 19532
= 19536 9550
= 19532 1
* 11831 11831
* 11831 11833
+ 19539 19540
* 11845 11845
* 11845 11847
+ 19542 19543
= 19544 1
+ 7916 19540
+ 8120 19543
= 19547 9670
= 19543 1
* 11831 11832
* 11831 2362
+ 19550 19551
* 11845 11846
* 11845 2496
+ 19553 19554
= 19555 1
+ 7918 19551
+ 8122 19554
= 19558 9860
= 19554 1
* 6938 2362
* 5 19561
* 6964 2496
* 17 19563
= 19564 70
= 19563 1
* 127 17802
* 218 17804
= 19568 1
* 776 7880
* 692 1
* 17 288
= 19571 19572
spec 2414 127 2415
spec 19573 7880 19574
* 287 7880
* 5324 8087
= 19577 17815
spec 4283 5 4284
refl 19576
law 19580
subst 19578 287 776 19579 19581
= 1 19577
* 5324 1
* 218 70
= 19584 19585
spec 4309 5 4310
spec 19586 7880 19587
subst 19583 19576 19567 19588 19581
subst 19569 19576 19570 19582 19589
subst 19569 19570 7905 19575 19590
* 127 17830
* 218 17832
= 19593 288
refl 19592
law 19595
subst 19594 17830 17802 17872 19596
spec 11728 2362 11729
subst 19566 19592 19567 19597 19598
subst 19566 19567 7905 19591 19599
refl 19562
law 19601
subst 19565 19561 7905 19600 19602
* 11845 1
* 17 11726
= 19604 19605
spec 2414 6938 2415
spec 19606 2362 19607
subst 19560 19562 7919 19603 19608
refl 19557
law 19610
subst 19559 19551 7919 19609 19611
+ 1 19554
= 19555 19613
= 19553 1
* 6938 11832
* 5 19616
* 6964 11846
* 17 19618
= 19619 70
= 19618 1
* 127 17900
* 218 17902
= 19623 1
* 776 7876
spec 19573 7876 19574
* 287 7876
* 5324 8083
= 19628 17909
refl 19627
law 19630
subst 19629 287 776 19579 19631
= 1 19628
spec 19586 7876 19587
subst 19633 19627 19622 19634 19631
subst 19624 19627 19625 19632 19635
subst 19624 19625 7903 19626 19636
* 127 17919
* 218 17921
= 19639 288
refl 19638
law 19641
subst 19640 17919 17900 17969 19642
spec 11728 11832 11729
subst 19621 19638 19622 19643 19644
subst 19621 19622 7903 19637 19645
refl 19617
law 19647
subst 19620 19616 7903 19646 19648
spec 19606 11832 19607
subst 19615 19617 7918 19649 19650
refl 19552
law 19652
subst 19614 19550 7918 19651 19653
subst 19556 19557 16612 19612 19654
* 11845 17985
+ 19553 19604
= 19656 19657
* 112 11220
* 19659 8
* 19659 5
* 19659 1
+ 19661 19662
= 19660 19663
all 19664
spec 74 11831 929
spec 19665 11832 19666
spec 19658 2362 19667
subst 19549 19552 16612 19655 19668
refl 19546
law 19670
subst 19548 19540 16612 19669 19671
+ 1 19543
= 19544 19673
= 19542 1
* 6938 11831
* 5 19676
* 6964 11845
* 17 19678
= 19679 70
= 19678 1
* 127 18012
* 218 18014
= 19683 1
* 776 7868
spec 19573 7868 19574
* 287 7868
* 5324 8075
= 19688 18052
refl 19687
law 19690
subst 19689 287 776 19579 19691
= 1 19688
spec 19586 7868 19587
subst 19693 19687 19682 19694 19691
subst 19684 19687 19685 19692 19695
subst 19684 19685 7899 19686 19696
* 127 18063
* 218 18065
= 19699 288
refl 19698
law 19701
subst 19700 18063 18012 18105 19702
spec 11728 11831 11729
subst 19681 19698 19682 19703 19704
subst 19681 19682 7899 19697 19705
refl 19677
law 19707
subst 19680 19676 7899 19706 19708
spec 19606 11831 19607
subst 19675 19677 7916 19709 19710
refl 19541
law 19712
subst 19674 19539 7916 19711 19713
subst 19545 19546 16613 19672 19714
* 11845 18121
+ 19542 19604
= 19716 19717
spec 19665 11831 19666
spec 19718 11833 19719
subst 19538 19541 16613 19715 19720
refl 19535
law 19722
subst 19537 19529 16613 19721 19723
+ 1 19532
= 19533 19725
= 19531 1
* 6938 11830
* 5 19728
* 6964 11844
* 17 19730
= 19731 70
= 19730 1
* 127 18140
* 218 18142
= 19735 1
* 776 7864
spec 19573 7864 19574
* 287 7864
* 5324 8071
= 19740 18172
refl 19739
law 19742
subst 19741 287 776 19579 19743
= 1 19740
spec 19586 7864 19587
subst 19745 19739 19734 19746 19743
subst 19736 19739 19737 19744 19747
subst 19736 19737 7897 19738 19748
* 127 18183
* 218 18185
= 19751 288
refl 19750
law 19753
subst 19752 18183 18140 18231 19754
spec 11728 11830 11729
subst 19733 19750 19734 19755 19756
subst 19733 19734 7897 19749 19757
refl 19729
law 19759
subst 19732 19728 7897 19758 19760
spec 19606 11830 19607
subst 19727 19729 7915 19761 19762
refl 19530
law 19764
subst 19726 19528 7915 19763 19765
subst 19534 19535 16614 19724 19766
* 11845 18247
+ 19531 19604
= 19768 19769
spec 19665 11830 19666
spec 19770 11834 19771
subst 19527 19530 16614 19767 19772
refl 19524
law 19774
subst 19526 19518 16614 19773 19775
+ 1 19521
= 19522 19777
= 19520 1
* 6938 11829
* 5 19780
* 6964 11843
* 17 19782
= 19783 70
= 19782 1
* 127 18288
* 218 18290
= 19787 1
* 992 7880
spec 4292 7880 4294
* 282 7880
* 281 8087
= 19792 17815
refl 19791
law 19794
subst 19793 282 992 4285 19795
= 1 19792
spec 4305 7880 4311
subst 19797 19791 19786 19798 19795
subst 19788 19791 19789 19796 19799
subst 19788 19789 7882 19790 19800
* 127 18312
* 218 18314
= 19803 288
refl 19802
law 19805
subst 19804 18312 18288 18337 19806
spec 11728 11829 11729
subst 19785 19802 19786 19807 19808
subst 19785 19786 7882 19801 19809
refl 19781
law 19811
subst 19784 19780 7882 19810 19812
spec 19606 11829 19607
subst 19779 19781 18463 19813 19814
subst 19779 18463 7906 18479 19815
refl 19519
law 19817
subst 19778 19517 7906 19816 19818
subst 19523 19524 16615 19776 19819
* 11845 18354
+ 19520 19604
= 19821 19822
spec 19665 11829 19666
spec 19823 11835 19824
subst 19516 19519 16615 19820 19825
refl 19513
law 19827
subst 19515 19507 16615 19826 19828
+ 1 19510
= 19511 19830
= 19509 1
* 6938 11828
* 5 19833
* 6964 11842
* 17 19835
= 19836 70
= 19835 1
* 127 18390
* 218 18392
= 19840 1
* 992 7876
spec 4292 7876 4294
* 282 7876
* 281 8083
= 19845 17909
refl 19844
law 19847
subst 19846 282 992 4285 19848
= 1 19845
spec 4305 7876 4311
subst 19850 19844 19839 19851 19848
subst 19841 19844 19842 19849 19852
subst 19841 19842 7878 19843 19853
* 127 18408
* 218 18410
= 19856 288
refl 19855
law 19858
subst 19857 18408 18390 18433 19859
spec 11728 11828 11729
subst 19838 19855 19839 19860 19861
subst 19838 19839 7878 19854 19862
refl 19834
law 19864
subst 19837 19833 7878 19863 19865
spec 19606 11828 19607
subst 19832 19834 18566 19866 19867
subst 19832 18566 7904 18582 19868
refl 19508
law 19870
subst 19831 19506 7904 19869 19871
subst 19512 19513 16616 19829 19872
* 11845 18450
+ 19509 19604
= 19874 19875
spec 19665 11828 19666
spec 19876 11836 19877
subst 19505 19508 16616 19873 19878
refl 19502
law 19880
subst 19504 19496 16616 19879 19881
+ 1 19499
= 19500 19883
= 19498 1
* 5 7870
* 17 8077
= 19887 1
* 64 7869
spec 18266 7869 18267
* 59 7869
* 69 8076
* 1 8076
= 19892 19893
refl 19891
law 19895
subst 19894 59 64 2847 19896
= 1 19892
spec 84 7869 18277
subst 19898 19891 19886 19899 19896
subst 19888 19891 19889 19897 19900
subst 19888 19889 7900 19890 19901
* 6938 11827
* 5 19903
* 6964 11841
* 17 19905
= 19906 70
= 19905 1
* 127 18486
* 218 18488
= 19910 1
* 992 7868
spec 4292 7868 4294
* 282 7868
* 281 8075
= 19915 18052
refl 19914
law 19917
subst 19916 282 992 4285 19918
= 1 19915
spec 4305 7868 4311
subst 19920 19914 19909 19921 19918
subst 19911 19914 19912 19919 19922
subst 19911 19912 7870 19913 19923
* 127 18511
* 218 18513
= 19926 288
refl 19925
law 19928
subst 19927 18511 18486 18536 19929
spec 11728 11827 11729
subst 19908 19925 19909 19930 19931
subst 19908 19909 7870 19924 19932
refl 19904
law 19934
subst 19907 19903 7870 19933 19935
spec 19606 11827 19607
subst 19885 19904 19886 19936 19937
subst 19885 19886 7900 19902 19938
refl 19497
law 19940
subst 19884 19495 7900 19939 19941
subst 19501 19502 16617 19882 19942
* 11845 18553
+ 19498 19604
= 19944 19945
spec 19665 11827 19666
spec 19946 11837 19947
subst 19494 19497 16617 19943 19948
refl 19491
law 19950
subst 19493 19485 16617 19949 19951
+ 1 19488
= 19489 19953
= 19487 1
* 5 7866
* 17 8073
= 19957 1
* 64 7865
spec 18266 7865 18267
* 59 7865
* 69 8072
* 1 8072
= 19962 19963
refl 19961
law 19965
subst 19964 59 64 2847 19966
= 1 19962
spec 84 7865 18277
subst 19968 19961 19956 19969 19966
subst 19958 19961 19959 19967 19970
subst 19958 19959 7898 19960 19971
* 6938 11826
* 5 19973
* 6964 2362
* 17 19975
= 19976 70
= 19975 1
* 127 18589
* 218 18591
= 19980 1
* 992 7864
spec 4292 7864 4294
* 282 7864
* 281 8071
= 19985 18172
refl 19984
law 19987
subst 19986 282 992 4285 19988
= 1 19985
spec 4305 7864 4311
subst 19990 19984 19979 19991 19988
subst 19981 19984 19982 19989 19992
subst 19981 19982 7866 19983 19993
* 127 18614
* 218 18616
= 19996 288
refl 19995
law 19998
subst 19997 18614 18589 18639 19999
spec 11728 11826 11729
subst 19978 19995 19979 20000 20001
subst 19978 19979 7866 19994 20002
refl 19974
law 20004
subst 19977 19973 7866 20003 20005
spec 19606 11826 19607
subst 19955 19974 19956 20006 20007
subst 19955 19956 7898 19972 20008
refl 19486
law 20010
subst 19954 19484 7898 20009 20011
subst 19490 19491 16618 19952 20012
* 11845 18656
+ 19487 19604
= 20014 20015
spec 19665 11826 19666
spec 20016 11838 20017
subst 19483 19486 16618 20013 20018
refl 17263
law 20020
subst 19482 17261 16618 20019 20021
subst 17267 17268 16630 19480 20022
* 11848 1
+ 19604 19465
= 20024 20025
+ 19659 5
* 20027 1
+ 19662 59
= 20028 20029
all 20030
spec 80 11831 929
spec 20031 11833 20032
spec 20026 11839 20033
subst 16611 17263 16630 20023 20034
subst 16611 16630 15645 17260 20035
refl 16608
law 20037
subst 16610 16602 15645 20036 20038
+ 1 16605
= 16606 20040
= 16604 1
* 11830 11826
* 11830 11838
+ 20043 20044
* 11844 2362
* 11844 11852
+ 20046 20047
= 20048 1
+ 7896 20044
+ 8101 20047
= 20051 8542
= 20047 1
* 11830 11827
* 11830 11837
+ 20054 20055
* 11844 11841
* 11844 11851
+ 20057 20058
= 20059 1
+ 7898 20055
+ 8103 20058
= 20062 8607
= 20058 1
* 11830 11828
* 11830 11836
+ 20065 20066
* 11844 11842
* 11844 11850
+ 20068 20069
= 20070 1
+ 7902 20066
+ 8107 20069
= 20073 8785
= 20069 1
* 11830 11829
* 11830 11835
+ 20076 20077
* 11844 11843
* 11844 11849
+ 20079 20080
= 20081 1
+ 7904 20077
+ 8109 20080
= 20084 8898
= 20080 1
* 11830 11830
* 11830 11834
+ 20087 20088
* 11844 11844
* 11844 11848
+ 20090 20091
= 20092 1
+ 7914 20088
+ 8118 20091
= 20095 9480
= 20091 1
* 11830 11831
* 11830 11833
+ 20098 20099
* 11844 11845
* 11844 11847
+ 20101 20102
= 20103 1
+ 7915 20099
+ 8119 20102
= 20106 9550
= 20102 1
* 11830 11832
* 11830 2362
+ 20109 20110
* 11844 11846
* 11844 2496
+ 20112 20113
= 20114 1
+ 7917 20110
+ 8121 20113
= 20117 9740
= 20113 1
* 704 2362
* 5 20120
* 957 2496
* 17 20122
= 20123 70
= 20122 1
* 127 18752
* 218 18754
= 20127 288
refl 20126
law 20129
subst 20128 18752 17900 18820 20130
spec 18966 2362 18967
subst 20125 20126 19622 20131 20132
subst 20125 19622 7903 19637 20133
refl 20121
law 20135
subst 20124 20120 7903 20134 20136
* 11844 1
* 17 18964
= 20138 20139
spec 2414 704 2415
spec 20140 2362 20141
subst 20119 20121 7918 20137 20142
refl 20116
law 20144
subst 20118 20110 7918 20143 20145
+ 1 20113
= 20114 20147
= 20112 1
* 704 11832
* 5 20150
* 957 11846
* 17 20152
= 20153 70
= 20152 1
* 127 18848
* 218 18850
= 20157 1
* 776 7872
spec 19573 7872 19574
* 287 7872
* 5324 8079
= 20162 18857
refl 20161
law 20164
subst 20163 287 776 19579 20165
= 1 20162
spec 19586 7872 19587
subst 20167 20161 20156 20168 20165
subst 20158 20161 20159 20166 20169
subst 20158 20159 7901 20160 20170
* 127 18867
* 218 18869
= 20173 288
refl 20172
law 20175
subst 20174 18867 18848 18908 20176
spec 18966 11832 18967
subst 20155 20172 20156 20177 20178
subst 20155 20156 7901 20171 20179
refl 20151
law 20181
subst 20154 20150 7901 20180 20182
spec 20140 11832 20141
subst 20149 20151 7917 20183 20184
refl 20111
law 20186
subst 20148 20109 7917 20185 20187
subst 20115 20116 15624 20146 20188
* 11844 17985
+ 20112 20138
= 20190 20191
* 112 998
* 20193 8
* 20193 5
* 20193 1
+ 20195 20196
= 20194 20197
all 20198
spec 74 11830 929
spec 20199 11832 20200
spec 20192 2362 20201
subst 20108 20111 15624 20189 20202
refl 20105
law 20204
subst 20107 20099 15624 20203 20205
+ 1 20102
= 20103 20207
= 20101 1
* 704 11831
* 5 20210
* 957 11845
* 17 20212
= 20213 70
= 20212 1
* 127 18951
* 218 18953
= 20217 288
refl 20216
law 20219
subst 20218 18951 18140 19002 20220
spec 18966 11831 18967
subst 20215 20216 19734 20221 20222
subst 20215 19734 7897 19749 20223
refl 20211
law 20225
subst 20214 20210 7897 20224 20226
spec 20140 11831 20141
subst 20209 20211 7915 20227 20228
refl 20100
law 20230
subst 20208 20098 7915 20229 20231
subst 20104 20105 15625 20206 20232
* 11844 18121
+ 20101 20138
= 20234 20235
spec 20199 11831 20200
spec 20236 11833 20237
subst 20097 20100 15625 20233 20238
refl 20094
law 20240
subst 20096 20088 15625 20239 20241
+ 1 20091
= 20092 20243
= 20090 1
* 704 11830
* 5 20246
* 957 11844
* 17 20248
= 20249 70
= 20248 1
* 127 19036
* 218 19038
= 20253 1
* 776 7860
spec 19573 7860 19574
* 287 7860
* 5324 7880
= 20258 18288
refl 20257
law 20260
subst 20259 287 776 19579 20261
= 1 20258
spec 19586 7860 19587
subst 20263 20257 20252 20264 20261
subst 20254 20257 20255 20262 20265
subst 20254 20255 7895 20256 20266
* 127 19078
* 218 19080
= 20269 288
refl 20268
law 20271
subst 20270 19078 19036 19117 20272
spec 18966 11830 18967
subst 20251 20268 20252 20273 20274
subst 20251 20252 7895 20267 20275
refl 20247
law 20277
subst 20250 20246 7895 20276 20278
spec 20140 11830 20141
subst 20245 20247 7914 20279 20280
refl 20089
law 20282
subst 20244 20087 7914 20281 20283
subst 20093 20094 15626 20242 20284
* 11844 18247
+ 20090 20138
= 20286 20287
spec 20199 11830 20200
spec 20288 11834 20289
subst 20086 20089 15626 20285 20290
refl 20083
law 20292
subst 20085 20077 15626 20291 20293
+ 1 20080
= 20081 20295
= 20079 1
* 704 11829
* 5 20298
* 957 11843
* 17 20300
= 20301 70
= 20300 1
* 127 19151
* 218 19153
= 20305 288
refl 20304
law 20307
subst 20306 19151 18390 19185 20308
spec 18966 11829 18967
subst 20303 20304 19839 20309 20310
subst 20303 19839 7878 19854 20311
refl 20299
law 20313
subst 20302 20298 7878 20312 20314
spec 20140 11829 20141
subst 20297 20299 18566 20315 20316
subst 20297 18566 7904 18582 20317
refl 20078
law 20319
subst 20296 20076 7904 20318 20320
subst 20082 20083 15627 20294 20321
* 11844 18354
+ 20079 20138
= 20323 20324
spec 20199 11829 20200
spec 20325 11835 20326
subst 20075 20078 15627 20322 20327
refl 20072
law 20329
subst 20074 20066 15627 20328 20330
+ 1 20069
= 20070 20332
= 20068 1
* 704 11828
* 5 20335
* 957 11842
* 17 20337
= 20338 70
= 20337 1
* 127 19237
* 218 19239
= 20342 1
* 992 7872
spec 4292 7872 4294
* 282 7872
* 281 8079
= 20347 18857
refl 20346
law 20349
subst 20348 282 992 4285 20350
= 1 20347
spec 4305 7872 4311
subst 20352 20346 20341 20353 20350
subst 20343 20346 20344 20351 20354
subst 20343 20344 7874 20345 20355
* 127 19255
* 218 19257
= 20358 288
refl 20357
law 20360
subst 20359 19255 19237 19280 20361
spec 18966 11828 18967
subst 20340 20357 20341 20362 20363
subst 20340 20341 7874 20356 20364
refl 20336
law 20366
subst 20339 20335 7874 20365 20367
spec 20140 11828 20141
subst 20334 20336 19369 20368 20369
subst 20334 19369 7902 19385 20370
refl 20067
law 20372
subst 20333 20065 7902 20371 20373
subst 20071 20072 15628 20331 20374
* 11844 18450
+ 20068 20138
= 20376 20377
spec 20199 11828 20200
spec 20378 11836 20379
subst 20064 20067 15628 20375 20380
refl 20061
law 20382
subst 20063 20055 15628 20381 20383
+ 1 20058
= 20059 20385
= 20057 1
* 704 11827
* 5 20388
* 957 11841
* 17 20390
= 20391 70
= 20390 1
* 127 19315
* 218 19317
= 20395 288
refl 20394
law 20397
subst 20396 19315 18589 19340 20398
spec 18966 11827 18967
subst 20393 20394 19979 20399 20400
subst 20393 19979 7866 19994 20401
refl 20389
law 20403
subst 20392 20388 7866 20402 20404
spec 20140 11827 20141
subst 20387 20389 19956 20405 20406
subst 20387 19956 7898 19972 20407
refl 20056
law 20409
subst 20386 20054 7898 20408 20410
subst 20060 20061 15629 20384 20411
* 11844 18553
+ 20057 20138
= 20413 20414
spec 20199 11827 20200
spec 20415 11837 20416
subst 20053 20056 15629 20412 20417
refl 20050
law 20419
subst 20052 20044 15629 20418 20420
+ 1 20047
= 20048 20422
= 20046 1
* 5 7862
* 17 7911
= 20426 1
* 64 7861
spec 18266 7861 18267
* 59 7861
* 69 7890
= 20431 7891
refl 20430
law 20433
subst 20432 59 64 2847 20434
= 1 20431
spec 84 7861 18277
subst 20436 20430 20425 20437 20434
subst 20427 20430 20428 20435 20438
subst 20427 20428 7896 20429 20439
* 704 11826
* 5 20441
* 17 17796
= 20443 70
= 17796 1
* 127 19392
= 17803 1
* 992 7860
spec 4292 7860 4294
* 282 7860
= 17813 18288
refl 20450
law 20452
subst 20451 282 992 4285 20453
= 1 17813
spec 4305 7860 4311
subst 20455 20450 20446 20456 20453
subst 20447 20450 20448 20454 20457
subst 20447 20448 7862 20449 20458
* 127 19416
= 17831 288
refl 20460
law 20462
subst 20461 19416 19392 19438 20463
spec 18966 11826 18967
subst 20445 20460 20446 20464 20465
subst 20445 20446 7862 20459 20466
refl 20442
law 20468
subst 20444 20441 7862 20467 20469
spec 20140 11826 20141
subst 20424 20442 20425 20470 20471
subst 20424 20425 7896 20440 20472
refl 20045
law 20474
subst 20423 20043 7896 20473 20475
subst 20049 20050 15630 20421 20476
* 11844 18656
+ 20046 20138
= 20478 20479
spec 20199 11826 20200
spec 20480 11838 20481
subst 20042 20045 15630 20477 20482
refl 16603
law 20484
subst 20041 16601 15630 20483 20485
subst 16607 16608 15646 20039 20486
* 11849 1
+ 20138 20024
= 20488 20489
+ 20193 5
* 20491 1
+ 20196 59
= 20492 20493
all 20494
spec 80 11830 929
spec 20495 11834 20496
spec 20490 11839 20497
subst 15623 16603 15646 20487 20498
subst 15623 15646 14941 16600 20499
refl 15620
law 20501
subst 15622 15614 14941 20500 20502
+ 1 15617
= 15618 20504
= 15616 1
* 11829 11826
* 11829 11838
+ 20507 20508
* 11843 2362
* 11843 11852
+ 20510 20511
= 20512 1
+ 7879 20508
+ 8086 20511
= 20515 8320
= 20511 1
* 11829 11827
* 11829 11837
+ 20518 20519
* 11843 11841
* 11843 11851
+ 20521 20522
= 20523 1
+ 7883 20519
+ 8090 20522
= 20526 8371
= 20522 1
* 11829 11828
* 11829 11836
+ 20529 20530
* 11843 11842
* 11843 11850
+ 20532 20533
= 20534 1
+ 7889 20530
+ 8096 20533
= 20537 8427
= 20533 1
* 11829 11829
* 11829 11835
+ 20540 20541
* 11843 11843
* 11843 11849
+ 20543 20544
= 20545 1
+ 7892 20541
+ 8099 20544
= 20548 8459
= 20544 1
* 11829 11830
* 11829 11834
+ 20551 20552
* 11843 11844
* 11843 11848
+ 20554 20555
= 20556 1
+ 7904 20552
+ 8109 20555
= 20559 8898
= 20555 1
* 11829 11831
* 11829 11833
+ 20562 20563
* 11843 11845
* 11843 11847
+ 20565 20566
= 20567 1
+ 7906 20563
+ 8111 20566
= 20570 9107
= 20566 1
* 11829 11832
* 11829 2362
+ 20573 20574
* 11843 11846
* 11843 2496
+ 20576 20577
= 20578 1
+ 7910 20574
+ 8115 20577
= 20581 9285
= 20577 1
* 1 17796
* 5 17798
= 20585 59
refl 20584
law 20587
subst 20586 17796 7911 17878 20588
* 11843 1
* 5 11687
= 20590 20591
spec 85 957 4293
spec 20592 2362 20593
subst 20583 20584 7912 20589 20594
refl 20580
law 20596
subst 20582 20574 7912 20595 20597
+ 1 20577
= 20578 20599
= 20576 1
* 1 17894
* 5 17896
= 20603 59
refl 20602
law 20605
subst 20604 17894 7909 17975 20606
spec 20592 11832 20593
subst 20601 20602 7910 20607 20608
refl 20575
law 20610
subst 20600 20573 7910 20609 20611
subst 20579 20580 14920 20598 20612
* 11843 17985
+ 20576 20590
= 20614 20615
* 17 11291
* 20617 8
* 20617 5
* 20617 1
+ 20619 20620
= 20618 20621
all 20622
spec 74 11829 929
spec 20623 11832 20624
spec 20616 2362 20625
subst 20572 20575 14920 20613 20626
refl 20569
law 20628
subst 20571 20563 14920 20627 20629
+ 1 20566
= 20567 20631
= 20565 1
* 1 18006
* 5 18008
= 20635 59
refl 20634
law 20637
subst 20636 18006 7905 18111 20638
spec 20592 11831 20593
subst 20633 20634 7906 20639 20640
refl 20564
law 20642
subst 20632 20562 7906 20641 20643
subst 20568 20569 14921 20630 20644
* 11843 18121
+ 20565 20590
= 20646 20647
spec 20623 11831 20624
spec 20648 11833 20649
subst 20561 20564 14921 20645 20650
refl 20558
law 20652
subst 20560 20552 14921 20651 20653
+ 1 20555
= 20556 20655
= 20554 1
* 1 18134
* 5 18136
= 20659 59
refl 20658
law 20661
subst 20660 18134 7903 18237 20662
spec 20592 11830 20593
subst 20657 20658 7904 20663 20664
refl 20553
law 20666
subst 20656 20551 7904 20665 20667
subst 20557 20558 14922 20654 20668
* 11843 18247
+ 20554 20590
= 20670 20671
spec 20623 11830 20624
spec 20672 11834 20673
subst 20550 20553 14922 20669 20674
refl 20547
law 20676
subst 20549 20541 14922 20675 20677
+ 1 20544
= 20545 20679
= 20543 1
* 1 18282
* 5 18284
= 20683 59
refl 20682
law 20685
subst 20684 18282 7891 18343 20686
spec 20592 11829 20593
subst 20681 20682 7892 20687 20688
refl 20542
law 20690
subst 20680 20540 7892 20689 20691
subst 20546 20547 14923 20678 20692
* 11843 18354
+ 20543 20590
= 20694 20695
spec 20623 11829 20624
spec 20696 11835 20697
subst 20539 20542 14923 20693 20698
refl 20536
law 20700
subst 20538 20530 14923 20699 20701
+ 1 20533
= 20534 20703
= 20532 1
* 1 18384
* 5 18386
= 20707 59
refl 20706
law 20709
subst 20708 18384 7888 18439 20710
spec 20592 11828 20593
subst 20705 20706 7889 20711 20712
refl 20531
law 20714
subst 20704 20529 7889 20713 20715
subst 20535 20536 14924 20702 20716
* 11843 18450
+ 20532 20590
= 20718 20719
spec 20623 11828 20624
spec 20720 11836 20721
subst 20528 20531 14924 20717 20722
refl 20525
law 20724
subst 20527 20519 14924 20723 20725
+ 1 20522
= 20523 20727
= 20521 1
* 1 18480
* 5 18482
= 20731 59
refl 20730
law 20733
subst 20732 18480 7882 18542 20734
spec 20592 11827 20593
subst 20729 20730 7883 20735 20736
refl 20520
law 20738
subst 20728 20518 7883 20737 20739
subst 20524 20525 14925 20726 20740
* 11843 18553
+ 20521 20590
= 20742 20743
spec 20623 11827 20624
spec 20744 11837 20745
subst 20517 20520 14925 20741 20746
refl 20514
law 20748
subst 20516 20508 14925 20747 20749
+ 1 20511
= 20512 20751
= 20510 1
* 1 18583
* 5 18585
= 20755 59
refl 20754
law 20757
subst 20756 18583 7878 18645 20758
spec 20592 11826 20593
subst 20753 20754 7879 20759 20760
refl 20509
law 20762
subst 20752 20507 7879 20761 20763
subst 20513 20514 14926 20750 20764
* 11843 18656
+ 20510 20590
= 20766 20767
spec 20623 11826 20624
spec 20768 11838 20769
subst 20506 20509 14926 20765 20770
refl 15615
law 20772
subst 20505 15613 14926 20771 20773
subst 15619 15620 14942 20503 20774
* 11850 1
+ 20590 20488
= 20776 20777
+ 20617 5
* 20779 1
+ 20620 59
= 20780 20781
all 20782
spec 80 11829 929
spec 20783 11835 20784
spec 20778 11839 20785
subst 14919 15615 14942 20775 20786
subst 14919 14942 13992 15612 20787
refl 14916
law 20789
subst 14918 14910 13992 20788 20790
+ 1 14913
= 14914 20792
= 14912 1
* 11828 11826
* 11828 11838
+ 20795 20796
* 11842 2362
* 11842 11852
+ 20798 20799
= 20800 1
+ 7875 20796
+ 8082 20799
= 20803 8287
= 20799 1
* 11828 11827
* 11828 11837
+ 20806 20807
* 11842 11841
* 11842 11851
+ 20809 20810
= 20811 1
+ 7879 20807
+ 8086 20810
= 20814 8320
= 20810 1
* 11828 11828
* 11828 11836
+ 20817 20818
* 11842 11842
* 11842 11850
+ 20820 20821
= 20822 1
+ 7886 20818
+ 8093 20821
= 20825 8404
= 20821 1
* 11828 11829
* 11828 11835
+ 20828 20829
* 11842 11843
* 11842 11849
+ 20831 20832
= 20833 1
+ 7889 20829
+ 8096 20832
= 20836 8427
= 20832 1
* 11828 11830
* 11828 11834
+ 20839 20840
* 11842 11844
* 11842 11848
+ 20842 20843
= 20844 1
+ 7902 20840
+ 8107 20843
= 20847 8785
= 20843 1
* 11828 11831
* 11828 11833
+ 20850 20851
* 11842 11845
* 11842 11847
+ 20853 20854
= 20855 1
+ 7904 20851
+ 8109 20854
= 20858 8898
= 20854 1
* 11828 11832
* 11828 2362
+ 20861 20862
* 11842 11846
* 11842 2496
+ 20864 20865
= 20866 1
+ 7908 20862
+ 8113 20865
= 20869 9220
= 20865 1
* 1 18746
* 5 18748
= 20873 59
refl 20872
law 20875
subst 20874 18746 7909 18826 20876
* 11842 1
* 5 18765
= 20878 20879
spec 85 6939 4293
spec 20880 2362 20881
subst 20871 20872 7910 20877 20882
refl 20868
law 20884
subst 20870 20862 7910 20883 20885
+ 1 20865
= 20866 20887
= 20864 1
* 1 18842
* 5 18844
= 20891 59
refl 20890
law 20893
subst 20892 18842 7907 18914 20894
spec 20880 11832 20881
subst 20889 20890 7908 20895 20896
refl 20863
law 20898
subst 20888 20861 7908 20897 20899
subst 20867 20868 13967 20886 20900
* 11842 17985
+ 20864 20878
= 20902 20903
* 17 18927
* 20905 8
* 20905 5
* 20905 1
+ 20907 20908
= 20906 20909
all 20910
spec 74 11828 929
spec 20911 11832 20912
spec 20904 2362 20913
subst 20860 20863 13967 20901 20914
refl 20857
law 20916
subst 20859 20851 13967 20915 20917
+ 1 20854
= 20855 20919
= 20853 1
* 1 18945
* 5 18947
= 20923 59
refl 20922
law 20925
subst 20924 18945 7903 19008 20926
spec 20880 11831 20881
subst 20921 20922 7904 20927 20928
refl 20852
law 20930
subst 20920 20850 7904 20929 20931
subst 20856 20857 13968 20918 20932
* 11842 18121
+ 20853 20878
= 20934 20935
spec 20911 11831 20912
spec 20936 11833 20937
subst 20849 20852 13968 20933 20938
refl 20846
law 20940
subst 20848 20840 13968 20939 20941
+ 1 20843
= 20844 20943
= 20842 1
* 1 19030
* 5 19032
= 20947 59
refl 20946
law 20949
subst 20948 19030 7901 19123 20950
spec 20880 11830 20881
subst 20945 20946 7902 20951 20952
refl 20841
law 20954
subst 20944 20839 7902 20953 20955
subst 20845 20846 13969 20942 20956
* 11842 18247
+ 20842 20878
= 20958 20959
spec 20911 11830 20912
spec 20960 11834 20961
subst 20838 20841 13969 20957 20962
refl 20835
law 20964
subst 20837 20829 13969 20963 20965
+ 1 20832
= 20833 20967
= 20831 1
* 1 19145
* 5 19147
= 20971 59
refl 20970
law 20973
subst 20972 19145 7888 19191 20974
spec 20880 11829 20881
subst 20969 20970 7889 20975 20976
refl 20830
law 20978
subst 20968 20828 7889 20977 20979
subst 20834 20835 13970 20966 20980
* 11842 18354
+ 20831 20878
= 20982 20983
spec 20911 11829 20912
spec 20984 11835 20985
subst 20827 20830 13970 20981 20986
refl 20824
law 20988
subst 20826 20818 13970 20987 20989
+ 1 20821
= 20822 20991
= 20820 1
* 1 19231
* 5 19233
= 20995 59
refl 20994
law 20997
subst 20996 19231 7885 19286 20998
spec 20880 11828 20881
subst 20993 20994 7886 20999 21000
refl 20819
law 21002
subst 20992 20817 7886 21001 21003
subst 20823 20824 13971 20990 21004
* 11842 18450
+ 20820 20878
= 21006 21007
spec 20911 11828 20912
spec 21008 11836 21009
subst 20816 20819 13971 21005 21010
refl 20813
law 21012
subst 20815 20807 13971 21011 21013
+ 1 20810
= 20811 21015
= 20809 1
* 1 19309
* 5 19311
= 21019 59
refl 21018
law 21021
subst 21020 19309 7878 19346 21022
spec 20880 11827 20881
subst 21017 21018 7879 21023 21024
refl 20808
law 21026
subst 21016 20806 7879 21025 21027
subst 20812 20813 13972 21014 21028
* 11842 18553
+ 20809 20878
= 21030 21031
spec 20911 11827 20912
spec 21032 11837 21033
subst 20805 20808 13972 21029 21034
refl 20802
law 21036
subst 20804 20796 13972 21035 21037
+ 1 20799
= 20800 21039
= 20798 1
* 1 19386
* 5 19388
= 21043 59
refl 21042
law 21045
subst 21044 19386 7874 19444 21046
spec 20880 11826 20881
subst 21041 21042 7875 21047 21048
refl 20797
law 21050
subst 21040 20795 7875 21049 21051
subst 20801 20802 13973 21038 21052
* 11842 18656
+ 20798 20878
= 21054 21055
spec 20911 11826 20912
spec 21056 11838 21057
subst 20794 20797 13973 21053 21058
refl 14911
law 21060
subst 20793 14909 13973 21059 21061
subst 14915 14916 13993 20791 21062
* 11851 1
+ 20878 20776
= 21064 21065
+ 20905 5
* 21067 1
+ 20908 59
= 21068 21069
all 21070
spec 80 11828 929
spec 21071 11836 21072
spec 21066 11839 21073
subst 13966 14911 13993 21063 21074
subst 13966 13993 13046 14908 21075
refl 13963
law 21077
subst 13965 13957 13046 21076 21078
+ 1 13960
= 13961 21080
= 13959 1
* 11827 11826
* 11827 11838
+ 21083 21084
* 11841 2362
* 11841 11852
+ 21086 21087
= 21088 1
+ 7867 21084
+ 8074 21087
= 21091 8230
= 21087 1
* 11827 11827
* 11827 11837
+ 21094 21095
* 11841 11841
* 11841 11851
+ 21097 21098
= 21099 1
+ 7871 21095
+ 8078 21098
= 21102 8263
= 21098 1
* 11827 11828
* 11827 11836
+ 21105 21106
* 11841 11842
* 11841 11850
+ 21108 21109
= 21110 1
+ 7879 21106
+ 8086 21109
= 21113 8320
= 21109 1
* 11827 11829
* 11827 11835
+ 21116 21117
* 11841 11843
* 11841 11849
+ 21119 21120
= 21121 1
+ 7883 21117
+ 8090 21120
= 21124 8371
= 21120 1
* 11827 11830
* 11827 11834
+ 21127 21128
* 11841 11844
* 11841 11848
+ 21130 21131
= 21132 1
+ 7898 21128
+ 8103 21131
= 21135 8607
= 21131 1
* 11827 11831
* 11827 11833
+ 21138 21139
* 11841 11845
* 11841 11847
+ 21141 21142
= 21143 1
+ 7900 21139
+ 8105 21142
= 21146 8720
= 21142 1
* 11827 11832
* 11827 2362
+ 21149 21150
* 11841 11846
* 11841 2496
+ 21152 21153
= 21154 1
+ 7904 21150
+ 8109 21153
= 21157 8898
= 21153 1
* 1 19561
* 5 19563
= 21161 59
refl 21160
law 21163
subst 21162 19561 7905 19600 21164
* 11841 1
* 5 11726
= 21166 21167
spec 85 6938 4293
spec 21168 2362 21169
subst 21159 21160 7906 21165 21170
refl 21156
law 21172
subst 21158 21150 7906 21171 21173
+ 1 21153
= 21154 21175
= 21152 1
* 1 19616
* 5 19618
= 21179 59
refl 21178
law 21181
subst 21180 19616 7903 19646 21182
spec 21168 11832 21169
subst 21177 21178 7904 21183 21184
refl 21151
law 21186
subst 21176 21149 7904 21185 21187
subst 21155 21156 13019 21174 21188
* 11841 17985
+ 21152 21166
= 21190 21191
* 17 11220
* 21193 8
* 21193 5
* 21193 1
+ 21195 21196
= 21194 21197
all 21198
spec 74 11827 929
spec 21199 11832 21200
spec 21192 2362 21201
subst 21148 21151 13019 21189 21202
refl 21145
law 21204
subst 21147 21139 13019 21203 21205
+ 1 21142
= 21143 21207
= 21141 1
* 1 19676
* 5 19678
= 21211 59
refl 21210
law 21213
subst 21212 19676 7899 19706 21214
spec 21168 11831 21169
subst 21209 21210 7900 21215 21216
refl 21140
law 21218
subst 21208 21138 7900 21217 21219
subst 21144 21145 13020 21206 21220
* 11841 18121
+ 21141 21166
= 21222 21223
spec 21199 11831 21200
spec 21224 11833 21225
subst 21137 21140 13020 21221 21226
refl 21134
law 21228
subst 21136 21128 13020 21227 21229
+ 1 21131
= 21132 21231
= 21130 1
* 1 19728
* 5 19730
= 21235 59
refl 21234
law 21237
subst 21236 19728 7897 19758 21238
spec 21168 11830 21169
subst 21233 21234 7898 21239 21240
refl 21129
law 21242
subst 21232 21127 7898 21241 21243
subst 21133 21134 13021 21230 21244
* 11841 18247
+ 21130 21166
= 21246 21247
spec 21199 11830 21200
spec 21248 11834 21249
subst 21126 21129 13021 21245 21250
refl 21123
law 21252
subst 21125 21117 13021 21251 21253
+ 1 21120
= 21121 21255
= 21119 1
* 1 19780
* 5 19782
= 21259 59
refl 21258
law 21261
subst 21260 19780 7882 19810 21262
spec 21168 11829 21169
subst 21257 21258 7883 21263 21264
refl 21118
law 21266
subst 21256 21116 7883 21265 21267
subst 21122 21123 13022 21254 21268
* 11841 18354
+ 21119 21166
= 21270 21271
spec 21199 11829 21200
spec 21272 11835 21273
subst 21115 21118 13022 21269 21274
refl 21112
law 21276
subst 21114 21106 13022 21275 21277
+ 1 21109
= 21110 21279
= 21108 1
* 1 19833
* 5 19835
= 21283 59
refl 21282
law 21285
subst 21284 19833 7878 19863 21286
spec 21168 11828 21169
subst 21281 21282 7879 21287 21288
refl 21107
law 21290
subst 21280 21105 7879 21289 21291
subst 21111 21112 13023 21278 21292
* 11841 18450
+ 21108 21166
= 21294 21295
spec 21199 11828 21200
spec 21296 11836 21297
subst 21104 21107 13023 21293 21298
refl 21101
law 21300
subst 21103 21095 13023 21299 21301
+ 1 21098
= 21099 21303
= 21097 1
* 1 19903
* 5 19905
= 21307 59
refl 21306
law 21309
subst 21308 19903 7870 19933 21310
spec 21168 11827 21169
subst 21305 21306 7871 21311 21312
refl 21096
law 21314
subst 21304 21094 7871 21313 21315
subst 21100 21101 13024 21302 21316
* 11841 18553
+ 21097 21166
= 21318 21319
spec 21199 11827 21200
spec 21320 11837 21321
subst 21093 21096 13024 21317 21322
refl 21090
law 21324
subst 21092 21084 13024 21323 21325
+ 1 21087
= 21088 21327
= 21086 1
* 1 19973
* 5 19975
= 21331 59
refl 21330
law 21333
subst 21332 19973 7866 20003 21334
spec 21168 11826 21169
subst 21329 21330 7867 21335 21336
refl 21085
law 21338
subst 21328 21083 7867 21337 21339
subst 21089 21090 13025 21326 21340
* 11841 18656
+ 21086 21166
= 21342 21343
spec 21199 11826 21200
spec 21344 11838 21345
subst 21082 21085 13025 21341 21346
refl 13958
law 21348
subst 21081 13956 13025 21347 21349
subst 13962 13963 13047 21079 21350
* 11852 1
+ 21166 21064
= 21352 21353
+ 21193 5
* 21355 1
+ 21196 59
= 21356 21357
all 21358
spec 80 11827 929
spec 21359 11837 21360
spec 21354 11839 21361
subst 13018 13958 13047 21351 21362
subst 13018 13047 11883 13955 21363
refl 13015
law 21365
subst 13017 13009 11883 21364 21366
+ 1 13012
= 13013 21368
= 13011 1
* 11826 11826
* 11826 11838
+ 21371 21372
* 2362 11852
+ 17786 21374
= 21375 1
+ 7863 21372
+ 7922 21374
= 21378 8210
= 21374 1
* 11826 11827
* 11826 11837
+ 21381 21382
* 2362 11841
* 2362 11851
+ 21384 21385
= 21386 1
+ 7867 21382
+ 8074 21385
= 21389 8230
= 21385 1
* 11826 11828
* 11826 11836
+ 21392 21393
* 2362 11842
* 2362 11850
+ 21395 21396
= 21397 1
+ 7875 21393
+ 8082 21396
= 21400 8287
= 21396 1
* 11826 11829
* 11826 11835
+ 21403 21404
* 2362 11843
* 2362 11849
+ 21406 21407
= 21408 1
+ 7879 21404
+ 8086 21407
= 21411 8320
= 21407 1
* 11826 11830
* 11826 11834
+ 21414 21415
* 2362 11844
* 2362 11848
+ 21417 21418
= 21419 1
+ 7896 21415
+ 8101 21418
= 21422 8542
= 21418 1
* 11826 11831
* 11826 11833
+ 21425 21426
* 2362 11845
* 2362 11847
+ 21428 21429
= 21430 1
+ 7898 21426
+ 8103 21429
= 21433 8607
= 21429 1
* 11826 11832
* 11826 2362
+ 21436 21437
* 2362 11846
* 2362 2496
+ 21439 21440
= 21441 1
+ 7902 21437
+ 8107 21440
= 21444 8785
= 21440 1
* 1 20120
* 5 20122
= 21448 59
refl 21447
law 21450
subst 21449 20120 7903 20134 21451
* 2362 1
* 5 18964
= 21453 21454
spec 85 704 4293
spec 21455 2362 21456
subst 21446 21447 7904 21452 21457
refl 21443
law 21459
subst 21445 21437 7904 21458 21460
+ 1 21440
= 21441 21462
= 21439 1
* 1 20150
* 5 20152
= 21466 59
refl 21465
law 21468
subst 21467 20150 7901 20180 21469
spec 21455 11832 21456
subst 21464 21465 7902 21470 21471
refl 21438
law 21473
subst 21463 21436 7902 21472 21474
subst 21442 21443 11856 21461 21475
* 2362 17985
+ 21439 21453
= 21477 21478
* 2496 8
* 2496 5
+ 21481 17882
= 21480 21482
all 21483
spec 74 11826 929
spec 21484 11832 21485
spec 21479 2362 21486
subst 21435 21438 11856 21476 21487
refl 21432
law 21489
subst 21434 21426 11856 21488 21490
+ 1 21429
= 21430 21492
= 21428 1
* 1 20210
* 5 20212
= 21496 59
refl 21495
law 21498
subst 21497 20210 7897 20224 21499
spec 21455 11831 21456
subst 21494 21495 7898 21500 21501
refl 21427
law 21503
subst 21493 21425 7898 21502 21504
subst 21431 21432 11857 21491 21505
* 2362 18121
+ 21428 21453
= 21507 21508
spec 21484 11831 21485
spec 21509 11833 21510
subst 21424 21427 11857 21506 21511
refl 21421
law 21513
subst 21423 21415 11857 21512 21514
+ 1 21418
= 21419 21516
= 21417 1
* 1 20246
* 5 20248
= 21520 59
refl 21519
law 21522
subst 21521 20246 7895 20276 21523
spec 21455 11830 21456
subst 21518 21519 7896 21524 21525
refl 21416
law 21527
subst 21517 21414 7896 21526 21528
subst 21420 21421 11858 21515 21529
* 2362 18247
+ 21417 21453
= 21531 21532
spec 21484 11830 21485
spec 21533 11834 21534
subst 21413 21416 11858 21530 21535
refl 21410
law 21537
subst 21412 21404 11858 21536 21538
+ 1 21407
= 21408 21540
= 21406 1
* 1 20298
* 5 20300
= 21544 59
refl 21543
law 21546
subst 21545 20298 7878 20312 21547
spec 21455 11829 21456
subst 21542 21543 7879 21548 21549
refl 21405
law 21551
subst 21541 21403 7879 21550 21552
subst 21409 21410 11859 21539 21553
* 2362 18354
+ 21406 21453
= 21555 21556
spec 21484 11829 21485
spec 21557 11835 21558
subst 21402 21405 11859 21554 21559
refl 21399
law 21561
subst 21401 21393 11859 21560 21562
+ 1 21396
= 21397 21564
= 21395 1
* 1 20335
* 5 20337
= 21568 59
refl 21567
law 21570
subst 21569 20335 7874 20365 21571
spec 21455 11828 21456
subst 21566 21567 7875 21572 21573
refl 21394
law 21575
subst 21565 21392 7875 21574 21576
subst 21398 21399 11860 21563 21577
* 2362 18450
+ 21395 21453
= 21579 21580
spec 21484 11828 21485
spec 21581 11836 21582
subst 21391 21394 11860 21578 21583
refl 21388
law 21585
subst 21390 21382 11860 21584 21586
+ 1 21385
= 21386 21588
= 21384 1
* 1 20388
* 5 20390
= 21592 59
refl 21591
law 21594
subst 21593 20388 7866 20402 21595
spec 21455 11827 21456
subst 21590 21591 7867 21596 21597
refl 21383
law 21599
subst 21589 21381 7867 21598 21600
subst 21387 21388 11861 21587 21601
* 2362 18553
+ 21384 21453
= 21603 21604
spec 21484 11827 21485
spec 21605 11837 21606
subst 21380 21383 11861 21602 21607
refl 21377
law 21609
subst 21379 21372 11861 21608 21610
+ 1 21374
= 21375 21612
= 17786 1
* 1 20441
= 17797 59
refl 21615
law 21617
subst 21616 20441 7862 20467 21618
spec 21455 11826 21456
subst 21614 21615 7863 21619 21620
refl 21373
law 21622
subst 21613 21371 7863 21621 21623
subst 21376 21377 11862 21611 21624
* 2362 18656
+ 17786 21453
= 21626 21627
spec 21484 11826 21485
spec 21628 11838 21629
subst 21370 21373 11862 21625 21630
refl 13010
law 21632
subst 21369 13008 11862 21631 21633
subst 13014 13015 11884 21367 21634
* 11853 1
+ 21453 21352
= 21636 21637
+ 2496 5
* 21639 1
+ 17882 59
= 21640 21641
all 21642
spec 80 11826 929
spec 21643 11838 21644
spec 21638 11839 21645
subst 11855 13010 11884 21635 21646
subst 11855 11884 8065 13007 21647
* 11839 7516
* 11853 600
= 21650 21636
= 600 1
+ 776 696
+ 989 21653
+ 992 21654
* 7538 21655
+ 692 697
+ 693 21657
+ 696 21658
* 7543 21659
= 21660 1
+ 11830 11832
+ 11828 21662
+ 11826 21663
+ 11831 2362
+ 11829 21665
+ 11827 21666
+ 21664 21667
+ 11844 11846
+ 11842 21669
+ 2362 21670
+ 11845 2496
+ 11843 21672
+ 11841 21673
+ 21671 21674
= 21675 1
+ 21663 21667
+ 11826 21677
+ 21670 21674
+ 2362 21679
= 21680 18656
= 21679 1
+ 11827 11836
+ 11828 21683
+ 11842 18553
+ 11841 18450
= 21685 21686
+ 20905 8
+ 20905 1
+ 5 21689
= 21688 21690
all 21691
spec 34 11828 929
spec 21692 11827 21693
spec 21687 11836 21694
+ 21662 21667
+ 11828 21696
+ 21669 21674
+ 11842 21698
= 21699 18450
= 21698 1
+ 11829 11834
+ 11827 21702
+ 11830 21703
+ 11843 11848
+ 11841 21705
+ 11844 21706
= 21707 1
+ 11830 21702
+ 11827 21709
+ 11844 21705
+ 11841 21711
= 21712 18553
+ 11844 18354
+ 11843 18247
= 21714 21715
+ 20193 8
+ 20193 1
+ 5 21718
= 21717 21719
all 21720
spec 34 11830 929
spec 21721 11829 21722
spec 21716 11834 21723
refl 21710
law 21725
subst 21713 21709 11836 21724 21726
+ 11844 18553
+ 11841 18247
= 21728 21729
spec 21721 11827 21722
spec 21730 21702 21731
subst 21708 21710 21683 21727 21732
+ 11832 21667
+ 11830 21734
+ 11846 21674
+ 11844 21736
= 21737 18247
= 21736 1
+ 11832 21666
+ 11827 21740
+ 11846 21673
+ 11841 21742
= 21743 18553
= 21742 1
+ 11832 21665
+ 11829 21746
+ 11846 21672
+ 11843 21748
= 21749 18354
+ 11846 18121
+ 11845 17985
= 21751 21752
+ 18928 8
+ 18928 1
+ 5 21755
= 21754 21756
all 21757
spec 34 11832 929
spec 21758 11831 21759
spec 21753 2362 21760
refl 21747
law 21762
subst 21750 21746 11834 21761 21763
+ 11846 18354
+ 11843 17985
= 21765 21766
spec 21758 11829 21759
spec 21767 21665 21768
subst 21745 21747 21702 21764 21769
refl 21741
law 21771
subst 21744 21740 21702 21770 21772
+ 11846 18553
+ 11841 17985
= 21774 21775
spec 21758 11827 21759
spec 21776 21666 21777
subst 21739 21741 21703 21773 21778
refl 21735
law 21780
subst 21738 21734 21703 21779 21781
+ 21669 1
+ 11844 17985
= 21783 21784
+ 20491 1
= 21786 21717
all 21787
spec 23 11830 929
spec 21788 11832 21789
spec 21785 21667 21790
subst 21701 21735 21704 21782 21791
subst 21701 21704 21683 21733 21792
refl 21697
law 21794
subst 21700 21696 21683 21793 21795
+ 21670 1
+ 11842 21783
= 21797 21798
+ 21067 1
= 21800 21688
all 21801
spec 23 11828 929
spec 21802 21662 21803
spec 21799 21667 21804
subst 21682 21697 21684 21796 21805
subst 21682 21684 11838 21695 21806
refl 21678
law 21808
subst 21681 21677 11838 21807 21809
+ 21671 1
+ 2362 21797
= 21811 21812
+ 21639 1
+ 2496 8
= 21814 21815
all 21816
spec 23 11826 929
spec 21817 21663 21818
spec 21813 21667 21819
subst 21676 21678 11839 21810 21820
* 451 21655
* 453 21655
+ 21822 21823
* 453 21659
* 597 21659
+ 21825 21826
= 21827 1
+ 21664 21823
+ 21671 21826
= 21830 21811
= 21826 1
* 453 992
* 453 21654
+ 21833 21834
* 597 696
* 597 21658
+ 21836 21837
= 21838 1
+ 11827 21834
+ 11841 21837
= 21841 18553
= 21837 1
* 453 989
* 453 21653
+ 21844 21845
* 597 693
* 597 21657
+ 21847 21848
= 21849 1
+ 11829 21845
+ 11843 21848
= 21852 18354
= 21848 1
* 453 776
+ 21855 2390
* 597 692
+ 21857 2391
= 21858 1
+ 11831 2390
+ 11845 2391
= 21861 18121
refl 21860
law 21863
subst 21862 2390 2362 2442 21864
+ 1 2391
= 21858 21866
= 21857 1
* 5 11731
* 17 11733
= 21870 70
refl 21869
law 21872
subst 21871 11731 6938 11736 21873
* 2405 127
spec 2410 127 2416
* 2418 127
* 2420 218
= 21878 989
refl 21877
law 21880
subst 21879 2418 2405 2423 21881
= 1 21878
spec 2430 127 2437
subst 21883 21877 21855 21884 21881
subst 21868 21877 21875 21882 21885
subst 21868 21875 21869 21876 21886
subst 21868 21869 11831 21874 21887
refl 21856
law 21889
subst 21867 21855 11831 21888 21890
subst 21859 21860 21665 21865 21891
+ 692 1
* 597 21893
+ 21857 1236
= 21894 21895
spec 11580 776 11581
spec 21896 696 21897
subst 21854 21856 21665 21892 21898
refl 21851
law 21900
subst 21853 21845 21665 21899 21901
+ 1 21848
= 21849 21903
= 21847 1
* 1 2393
* 5 2395
= 21907 59
refl 21906
law 21909
subst 21908 2393 957 2401 21910
* 7893 218
spec 11548 218 11549
* 3206 218
* 11552 236
= 21915 1100
refl 21914
law 21917
subst 21916 3206 7893 11555 21918
= 1 21915
spec 11562 218 11563
subst 21920 21914 21844 21921 21918
subst 21905 21914 21912 21919 21922
subst 21905 21912 21906 21913 21923
subst 21905 21906 11829 21911 21924
refl 21846
law 21926
subst 21904 21844 11829 21925 21927
subst 21850 21851 21666 21902 21928
+ 693 1
* 597 21930
+ 21847 1236
= 21931 21932
spec 11580 989 11581
spec 21933 21653 21934
subst 21843 21846 21666 21929 21935
refl 21840
law 21937
subst 21842 21834 21666 21936 21938
+ 1 21837
= 21838 21940
= 21836 1
* 1 11731
* 5 11733
= 21944 59
refl 21943
law 21946
subst 21945 11731 6938 11736 21947
* 7893 127
spec 11548 127 11549
* 3206 127
* 11552 218
= 21952 989
refl 21951
law 21954
subst 21953 3206 7893 11555 21955
= 1 21952
spec 11562 127 11563
subst 21957 21951 21833 21958 21955
subst 21942 21951 21949 21956 21959
subst 21942 21949 21943 21950 21960
subst 21942 21943 11827 21948 21961
refl 21835
law 21963
subst 21941 21833 11827 21962 21964
subst 21839 21840 21667 21939 21965
+ 696 1
* 597 21967
+ 21836 1236
= 21968 21969
spec 11580 992 11581
spec 21970 21654 21971
subst 21832 21835 21667 21966 21972
refl 21829
law 21974
subst 21831 21823 21667 21973 21975
+ 1 21826
= 21827 21977
= 21825 1
* 451 992
* 451 21654
+ 21980 21981
* 453 21658
+ 2390 21983
= 21984 1
+ 11826 21981
+ 2362 21983
= 21987 18656
= 21983 1
* 451 989
* 451 21653
+ 21990 21991
* 453 693
* 453 21657
+ 21993 21994
= 21995 1
+ 11828 21991
+ 11842 21994
= 21998 18450
= 21994 1
* 451 776
* 451 696
+ 22001 22002
* 453 692
* 453 697
+ 22004 22005
= 22006 1
+ 11830 22002
+ 11844 22005
= 22009 18247
= 22005 1
* 5 18770
* 17 18772
= 22013 70
refl 22012
law 22015
subst 22014 18770 6939 18777 22016
* 18795 218
spec 18800 218 18801
* 3223 218
* 18804 236
= 22021 1100
refl 22020
law 22023
subst 22022 3223 18795 18807 22024
= 1 22021
spec 18814 218 18815
subst 22026 22020 22002 22027 22024
subst 22011 22020 22018 22025 22028
subst 22011 22018 22012 22019 22029
subst 22011 22012 11832 22017 22030
refl 22008
law 22032
subst 22010 22002 11832 22031 22033
+ 1 22005
= 22006 22035
= 22004 1
* 5 18969
* 17 2393
= 22039 70
refl 22038
law 22041
subst 22040 18969 704 18973 22042
* 18795 127
spec 18800 127 18801
* 3223 127
* 18804 218
= 22047 989
refl 22046
law 22049
subst 22048 3223 18795 18807 22050
= 1 22047
spec 18814 127 18815
subst 22052 22046 22001 22053 22050
subst 22037 22046 22044 22051 22054
subst 22037 22044 22038 22045 22055
subst 22037 22038 11830 22043 22056
refl 22003
law 22058
subst 22036 22001 11830 22057 22059
subst 22007 22008 21662 22034 22060
* 453 21893
+ 22004 3206
= 22062 22063
* 597 8
+ 11552 1236
= 22065 22066
all 22067
spec 74 451 929
spec 22068 776 22069
spec 22064 696 22070
subst 22000 22003 21662 22061 22071
refl 21997
law 22073
subst 21999 21991 21662 22072 22074
+ 1 21994
= 21995 22076
= 21993 1
* 1 18770
* 5 18772
= 22080 59
refl 22079
law 22082
subst 22081 18770 6939 18777 22083
* 2338 218
spec 19166 218 19167
* 2582 218
* 2418 236
= 22088 1100
refl 22087
law 22090
subst 22089 2582 2338 19172 22091
= 1 22088
spec 19179 218 19180
subst 22093 22087 21990 22094 22091
subst 22078 22087 22085 22092 22095
subst 22078 22085 22079 22086 22096
subst 22078 22079 11828 22084 22097
refl 21992
law 22099
subst 22077 21990 11828 22098 22100
subst 21996 21997 21663 22075 22101
* 453 21930
+ 21993 3206
= 22103 22104
spec 22068 989 22069
spec 22105 21653 22106
subst 21989 21992 21663 22102 22107
refl 21986
law 22109
subst 21988 21981 21663 22108 22110
+ 1 21983
= 21984 22112
= 2390 1
* 1 18969
= 2394 59
refl 22115
law 22117
subst 22116 18969 704 18973 22118
* 2338 127
spec 19166 127 19167
* 2582 127
= 2419 989
refl 22122
law 22124
subst 22123 2582 2338 19172 22125
= 1 2419
spec 19179 127 19180
subst 22127 22122 21980 22128 22125
subst 22114 22122 22120 22126 22129
subst 22114 22120 22115 22121 22130
subst 22114 22115 11826 22119 22131
refl 21982
law 22133
subst 22113 21980 11826 22132 22134
subst 21985 21986 21664 22111 22135
* 453 21967
+ 2390 3206
= 22137 22138
spec 22068 992 22069
spec 22139 21654 22140
subst 21979 21982 21664 22136 22141
refl 21824
law 22143
subst 21978 21822 21664 22142 22144
subst 21828 21829 21668 21976 22145
+ 3206 1236
= 7545 22147
+ 597 5
* 22149 1
+ 1236 59
= 22150 22151
all 22152
spec 80 451 929
spec 22153 453 22154
spec 22148 21655 22155
subst 21661 21824 21668 22146 22156
subst 21661 21668 11839 21821 22157
* 7538 7515
* 7543 599
= 22160 7545
= 599 1
* 3048 13
* 3050 255
= 22164 1
+ 992 776
+ 989 696
+ 22166 22167
+ 696 692
+ 693 697
+ 22169 22170
= 22171 1
+ 776 22167
+ 992 22173
+ 692 22170
+ 696 22175
= 22176 21967
+ 692 21930
+ 693 21893
= 22178 22179
+ 959 8
+ 959 1
+ 5 22182
= 22181 22183
all 22184
spec 34 776 929
spec 22185 989 22186
spec 22180 696 22187
refl 22174
law 22189
subst 22177 22173 21654 22188 22190
+ 22169 1
+ 696 21893
= 22192 22193
+ 697 5
+ 22195 1
+ 697 8
= 22196 22197
all 22198
spec 23 992 929
spec 22199 776 22200
spec 22194 22167 22201
subst 22172 22174 21655 22191 22202
* 127 13
* 218 13
+ 22204 22205
* 218 255
* 236 255
+ 22207 22208
= 22209 1
+ 22166 22205
+ 22169 22208
= 22212 22192
= 22208 1
+ 288 281
+ 3111 301
= 22216 1
+ 989 281
+ 693 301
= 22219 21930
refl 22218
law 22221
subst 22220 281 696 17817 22222
+ 1 301
= 22216 22224
refl 22215
law 22226
subst 22225 288 989 18302 22227
subst 22217 22218 22167 22223 22228
spec 3097 1 3098
spec 3113 5 22230
subst 22214 22215 22167 22229 22231
refl 22211
law 22233
subst 22213 22205 22167 22232 22234
+ 1 22208
= 22209 22236
= 22207 1
+ 282 287
+ 281 5324
= 22240 1
+ 992 287
+ 696 5324
= 22243 21967
refl 22242
law 22245
subst 22244 287 776 19579 22246
+ 1 5324
= 22240 22248
refl 22239
law 22250
subst 22249 282 992 4285 22251
subst 22241 22242 22166 22247 22252
spec 3114 1 3115
spec 2953 5 22254
subst 22238 22239 22166 22253 22255
refl 22206
law 22257
subst 22237 22204 22166 22256 22258
subst 22210 22211 22168 22235 22259
spec 3124 13 3131
subst 22165 22206 22168 22260 22261
subst 22165 22168 21655 22203 22262
* 3048 8
* 3050 18
= 22265 3122
refl 22264
law 22267
subst 22266 8 13 2887 22268
= 599 2891
refl 7515
law 22271
subst 22270 579 3048 3141 22272
subst 22162 22264 22163 22269 22273
subst 22162 22163 21655 22263 22274
refl 22159
law 22276
subst 22161 7515 21655 22275 22277
* 1 599
= 600 22279
refl 7516
law 22281
subst 22280 970 7538 7563 22282
subst 21652 22159 21656 22278 22283
subst 21652 21656 11839 22158 22284
refl 21649
law 22286
subst 21651 7516 11839 22285 22287
* 1 600
= 7823 22289
refl 7844
law 22291
subst 22290 7516 11839 22285 22292
subst 11825 21649 11840 22288 22293
subst 11825 11840 8065 21648 22294
refl 7847
law 22296
subst 11824 7844 8065 22295 22297
subst 8002 11173 8070 11822 22298
subst 8002 8070 7998 11172 22299
subst 8001 7847 7998 22300 22297
+ 51 8065
+ 22302 8068
+ 51 8189
+ 22304 8203
= 22305 1
+ 8065 8068
+ 51 22307
+ 8189 8203
+ 51 22309
= 22310 392
= 22309 1
+ 8064 8068
+ 7863 22313
+ 8188 8203
+ 7922 22315
= 22316 8210
= 22315 1
+ 8063 8068
+ 7867 22319
+ 8187 8203
+ 8074 22321
= 22322 8230
= 22321 1
+ 8062 8068
+ 7867 22325
+ 8186 8203
+ 8074 22327
= 22328 8230
= 22327 1
+ 8061 8068
+ 7871 22331
+ 8185 8203
+ 8078 22333
= 22334 8263
= 22333 1
+ 8060 8068
+ 7875 22337
+ 8184 8203
+ 8082 22339
= 22340 8287
= 22339 1
+ 8059 8068
+ 7875 22343
+ 8183 8203
+ 8082 22345
= 22346 8287
= 22345 1
+ 8058 8068
+ 7879 22349
+ 8182 8203
+ 8086 22351
= 22352 8320
= 22351 1
+ 8057 8068
+ 7879 22355
+ 8181 8203
+ 8086 22357
= 22358 8320
= 22357 1
+ 8056 8068
+ 7879 22361
+ 8180 8203
+ 8086 22363
= 22364 8320
= 22363 1
+ 8055 8068
+ 7879 22367
+ 8179 8203
+ 8086 22369
= 22370 8320
= 22369 1
+ 8054 8068
+ 7883 22373
+ 8178 8203
+ 8090 22375
= 22376 8371
= 22375 1
+ 8053 8068
+ 7883 22379
+ 8177 8203
+ 8090 22381
= 22382 8371
= 22381 1
+ 8052 8068
+ 7886 22385
+ 8176 8203
+ 8093 22387
= 22388 8404
= 22387 1
+ 8051 8068
+ 7889 22391
+ 8175 8203
+ 8096 22393
= 22394 8427
= 22393 1
+ 8050 8068
+ 7889 22397
+ 8174 8203
+ 8096 22399
= 22400 8427
= 22399 1
+ 8049 8068
+ 7892 22403
+ 8173 8203
+ 8099 22405
= 22406 8459
= 22405 1
+ 8048 8068
+ 7896 22409
+ 8172 8203
+ 8101 22411
= 22412 8542
= 22411 1
+ 8047 8068
+ 7896 22415
+ 8171 8203
+ 8101 22417
= 22418 8542
= 22417 1
+ 8046 8068
+ 7898 22421
+ 8170 8203
+ 8103 22423
= 22424 8607
= 22423 1
+ 8045 8068
+ 7898 22427
+ 8169 8203
+ 8103 22429
= 22430 8607
= 22429 1
+ 8044 8068
+ 7898 22433
+ 8168 8203
+ 8103 22435
= 22436 8607
= 22435 1
+ 8043 8068
+ 7898 22439
+ 8167 8203
+ 8103 22441
= 22442 8607
= 22441 1
+ 8042 8068
+ 7900 22445
+ 8166 8203
+ 8105 22447
= 22448 8720
= 22447 1
+ 8041 8068
+ 7900 22451
+ 8165 8203
+ 8105 22453
= 22454 8720
= 22453 1
+ 8040 8068
+ 7902 22457
+ 8164 8203
+ 8107 22459
= 22460 8785
= 22459 1
+ 8039 8068
+ 7902 22463
+ 8163 8203
+ 8107 22465
= 22466 8785
= 22465 1
+ 8038 8068
+ 7902 22469
+ 8162 8203
+ 8107 22471
= 22472 8785
= 22471 1
+ 8037 8068
+ 7902 22475
+ 8161 8203
+ 8107 22477
= 22478 8785
= 22477 1
+ 8036 8068
+ 7904 22481
+ 8160 8203
+ 8109 22483
= 22484 8898
= 22483 1
+ 8035 8068
+ 7904 22487
+ 8159 8203
+ 8109 22489
= 22490 8898
= 22489 1
+ 8034 8068
+ 7904 22493
+ 8158 8203
+ 8109 22495
= 22496 8898
= 22495 1
+ 8033 8068
+ 7904 22499
+ 8157 8203
+ 8109 22501
= 22502 8898
= 22501 1
+ 8032 8068
+ 7904 22505
+ 8156 8203
+ 8109 22507
= 22508 8898
= 22507 1
+ 8031 8068
+ 7904 22511
+ 8155 8203
+ 8109 22513
= 22514 8898
= 22513 1
+ 8030 8068
+ 7904 22517
+ 8154 8203
+ 8109 22519
= 22520 8898
= 22519 1
+ 8029 8068
+ 7904 22523
+ 8153 8203
+ 8109 22525
= 22526 8898
= 22525 1
+ 8028 8068
+ 7906 22529
+ 8152 8203
+ 8111 22531
= 22532 9107
= 22531 1
+ 8027 8068
+ 7906 22535
+ 8151 8203
+ 8111 22537
= 22538 9107
= 22537 1
+ 8026 8068
+ 7906 22541
+ 8150 8203
+ 8111 22543
= 22544 9107
= 22543 1
+ 8025 8068
+ 7906 22547
+ 8149 8203
+ 8111 22549
= 22550 9107
= 22549 1
+ 8024 8068
+ 7908 22553
+ 8148 8203
+ 8113 22555
= 22556 9220
= 22555 1
+ 8023 8068
+ 7908 22559
+ 8147 8203
+ 8113 22561
= 22562 9220
= 22561 1
+ 8022 8068
+ 7910 22565
+ 8146 8203
+ 8115 22567
= 22568 9285
= 22567 1
+ 8021 8068
+ 7910 22571
+ 8145 8203
+ 8115 22573
= 22574 9285
= 22573 1
+ 8020 8068
+ 7910 22577
+ 8144 8203
+ 8115 22579
= 22580 9285
= 22579 1
+ 8019 8068
+ 7910 22583
+ 8143 8203
+ 8115 22585
= 22586 9285
= 22585 1
+ 8018 8068
+ 7912 22589
+ 8142 8203
+ 8117 22591
= 22592 9398
= 22591 1
+ 8017 8068
+ 7912 22595
+ 8141 8203
+ 8117 22597
= 22598 9398
= 22597 1
+ 8016 8068
+ 7914 22601
+ 8140 8203
+ 8118 22603
= 22604 9480
= 22603 1
+ 8015 8068
+ 7915 22607
+ 8139 8203
+ 8119 22609
= 22610 9550
= 22609 1
+ 8014 8068
+ 7915 22613
+ 8138 8203
+ 8119 22615
= 22616 9550
= 22615 1
+ 8013 8068
+ 7916 22619
+ 8137 8203
+ 8120 22621
= 22622 9670
= 22621 1
+ 8012 8068
+ 7917 22625
+ 8136 8203
+ 8121 22627
= 22628 9740
= 22627 1
+ 8011 8068
+ 7917 22631
+ 8135 8203
+ 8121 22633
= 22634 9740
= 22633 1
+ 8010 8068
+ 7918 22637
+ 8134 8203
+ 8122 22639
= 22640 9860
= 22639 1
+ 8009 8068
+ 7918 22643
+ 8133 8203
+ 8122 22645
= 22646 9860
= 22645 1
+ 8008 8068
+ 7918 22649
+ 8132 8203
+ 8122 22651
= 22652 9860
= 22651 1
+ 8007 8068
+ 7918 22655
+ 8131 8203
+ 8122 22657
= 22658 9860
= 22657 1
+ 8006 8068
+ 7919 22661
+ 8130 8203
+ 8123 22663
= 22664 10080
= 22663 1
+ 8005 8068
+ 7919 22667
+ 8129 8203
+ 8123 22669
= 22670 10080
= 22669 1
+ 8004 8068
+ 7920 22673
+ 8128 8203
+ 8124 22675
= 22676 10200
= 22675 1
+ 8003 8068
+ 7921 22679
+ 8127 8203
+ 8125 22681
= 22682 10270
= 22681 1
+ 7921 10361
+ 8125 10363
= 22686 10270
refl 22685
law 22688
subst 22687 10361 10313 10403 22689
spec 10418 8068 10424
subst 22684 22685 10322 22690 22691
subst 22684 10322 10243 10349 22692
refl 22680
law 22694
subst 22683 22679 10243 22693 22695
spec 10433 8068 10434
subst 22678 22680 10252 22696 22697
subst 22678 10252 10173 10295 22698
refl 22674
law 22700
subst 22677 22673 10173 22699 22701
spec 10443 8068 10449
subst 22672 22674 10182 22702 22703
subst 22672 10182 10123 10225 22704
refl 22668
law 22706
subst 22671 22667 10123 22705 22707
spec 10458 8068 10464
subst 22666 22668 10132 22708 22709
subst 22666 10132 10053 10159 22710
refl 22662
law 22712
subst 22665 22661 10053 22711 22713
spec 10473 8068 10474
subst 22660 22662 10062 22714 22715
subst 22660 10062 10003 10105 22716
refl 22656
law 22718
subst 22659 22655 10003 22717 22719
spec 10483 8068 10489
subst 22654 22656 10012 22720 22721
subst 22654 10012 9953 10039 22722
refl 22650
law 22724
subst 22653 22649 9953 22723 22725
spec 10498 8068 10499
subst 22648 22650 9962 22726 22727
subst 22648 9962 9903 9989 22728
refl 22644
law 22730
subst 22647 22643 9903 22729 22731
spec 10508 8068 10509
subst 22642 22644 9912 22732 22733
subst 22642 9912 9833 9939 22734
refl 22638
law 22736
subst 22641 22637 9833 22735 22737
spec 10518 8068 10519
subst 22636 22638 9842 22738 22739
subst 22636 9842 9783 9885 22740
refl 22632
law 22742
subst 22635 22631 9783 22741 22743
spec 10528 8068 10534
subst 22630 22632 9792 22744 22745
subst 22630 9792 9713 9819 22746
refl 22626
law 22748
subst 22629 22625 9713 22747 22749
spec 10543 8068 10544
subst 22624 22626 9722 22750 22751
subst 22624 9722 9643 9765 22752
refl 22620
law 22754
subst 22623 22619 9643 22753 22755
spec 10553 8068 10559
subst 22618 22620 9652 22756 22757
subst 22618 9652 9593 9695 22758
refl 22614
law 22760
subst 22617 22613 9593 22759 22761
spec 10568 8068 10574
subst 22612 22614 9602 22762 22763
subst 22612 9602 9523 9629 22764
refl 22608
law 22766
subst 22611 22607 9523 22765 22767
spec 10583 8068 10584
subst 22606 22608 9532 22768 22769
subst 22606 9532 9452 9575 22770
refl 22602
law 22772
subst 22605 22601 9452 22771 22773
spec 10593 8068 10599
subst 22600 22602 9461 22774 22775
subst 22600 9461 9426 9505 22776
refl 22596
law 22778
subst 22599 22595 9426 22777 22779
spec 10608 8068 10614
subst 22594 22596 9433 22780 22781
subst 22594 9433 9385 9438 22782
refl 22590
law 22784
subst 22593 22589 9385 22783 22785
spec 10623 8068 10624
subst 22588 22590 9392 22786 22787
subst 22588 9392 9361 9410 22788
refl 22584
law 22790
subst 22587 22583 9361 22789 22791
spec 10633 8068 10639
subst 22582 22584 9368 22792 22793
subst 22582 9368 9337 9373 22794
refl 22578
law 22796
subst 22581 22577 9337 22795 22797
spec 10648 8068 10649
subst 22576 22578 9344 22798 22799
subst 22576 9344 9313 9349 22800
refl 22572
law 22802
subst 22575 22571 9313 22801 22803
spec 10658 8068 10659
subst 22570 22572 9320 22804 22805
subst 22570 9320 9272 9325 22806
refl 22566
law 22808
subst 22569 22565 9272 22807 22809
spec 10668 8068 10669
subst 22564 22566 9279 22810 22811
subst 22564 9279 9248 9297 22812
refl 22560
law 22814
subst 22563 22559 9248 22813 22815
spec 10678 8068 10684
subst 22558 22560 9255 22816 22817
subst 22558 9255 9207 9260 22818
refl 22554
law 22820
subst 22557 22553 9207 22819 22821
spec 10693 8068 10694
subst 22552 22554 9214 22822 22823
subst 22552 9214 9183 9232 22824
refl 22548
law 22826
subst 22551 22547 9183 22825 22827
spec 10703 8068 10709
subst 22546 22548 9190 22828 22829
subst 22546 9190 9159 9195 22830
refl 22542
law 22832
subst 22545 22541 9159 22831 22833
spec 10718 8068 10719
subst 22540 22542 9166 22834 22835
subst 22540 9166 9135 9171 22836
refl 22536
law 22838
subst 22539 22535 9135 22837 22839
spec 10728 8068 10729
subst 22534 22536 9142 22840 22841
subst 22534 9142 9094 9147 22842
refl 22530
law 22844
subst 22533 22529 9094 22843 22845
spec 10738 8068 10739
subst 22528 22530 9101 22846 22847
subst 22528 9101 9070 9119 22848
refl 22524
law 22850
subst 22527 22523 9070 22849 22851
spec 10748 8068 10754
subst 22522 22524 9077 22852 22853
subst 22522 9077 9046 9082 22854
refl 22518
law 22856
subst 22521 22517 9046 22855 22857
spec 10763 8068 10764
subst 22516 22518 9053 22858 22859
subst 22516 9053 9022 9058 22860
refl 22512
law 22862
subst 22515 22511 9022 22861 22863
spec 10773 8068 10774
subst 22510 22512 9029 22864 22865
subst 22510 9029 8998 9034 22866
refl 22506
law 22868
subst 22509 22505 8998 22867 22869
spec 10783 8068 10784
subst 22504 22506 9005 22870 22871
subst 22504 9005 8974 9010 22872
refl 22500
law 22874
subst 22503 22499 8974 22873 22875
spec 10793 8068 10794
subst 22498 22500 8981 22876 22877
subst 22498 8981 8950 8986 22878
refl 22494
law 22880
subst 22497 22493 8950 22879 22881
spec 10803 8068 10804
subst 22492 22494 8957 22882 22883
subst 22492 8957 8926 8962 22884
refl 22488
law 22886
subst 22491 22487 8926 22885 22887
spec 10813 8068 10814
subst 22486 22488 8933 22888 22889
subst 22486 8933 8885 8938 22890
refl 22482
law 22892
subst 22485 22481 8885 22891 22893
spec 10823 8068 10824
subst 22480 22482 8892 22894 22895
subst 22480 8892 8861 8910 22896
refl 22476
law 22898
subst 22479 22475 8861 22897 22899
spec 10833 8068 10839
subst 22474 22476 8868 22900 22901
subst 22474 8868 8837 8873 22902
refl 22470
law 22904
subst 22473 22469 8837 22903 22905
spec 10848 8068 10849
subst 22468 22470 8844 22906 22907
subst 22468 8844 8813 8849 22908
refl 22464
law 22910
subst 22467 22463 8813 22909 22911
spec 10858 8068 10859
subst 22462 22464 8820 22912 22913
subst 22462 8820 8772 8825 22914
refl 22458
law 22916
subst 22461 22457 8772 22915 22917
spec 10868 8068 10869
subst 22456 22458 8779 22918 22919
subst 22456 8779 8748 8797 22920
refl 22452
law 22922
subst 22455 22451 8748 22921 22923
spec 10878 8068 10884
subst 22450 22452 8755 22924 22925
subst 22450 8755 8707 8760 22926
refl 22446
law 22928
subst 22449 22445 8707 22927 22929
spec 10893 8068 10894
subst 22444 22446 8714 22930 22931
subst 22444 8714 8683 8732 22932
refl 22440
law 22934
subst 22443 22439 8683 22933 22935
spec 10903 8068 10909
subst 22438 22440 8690 22936 22937
subst 22438 8690 8659 8695 22938
refl 22434
law 22940
subst 22437 22433 8659 22939 22941
spec 10918 8068 10919
subst 22432 22434 8666 22942 22943
subst 22432 8666 8635 8671 22944
refl 22428
law 22946
subst 22431 22427 8635 22945 22947
spec 10928 8068 10929
subst 22426 22428 8642 22948 22949
subst 22426 8642 8594 8647 22950
refl 22422
law 22952
subst 22425 22421 8594 22951 22953
spec 10938 8068 10939
subst 22420 22422 8601 22954 22955
subst 22420 8601 8570 8619 22956
refl 22416
law 22958
subst 22419 22415 8570 22957 22959
spec 10948 8068 10954
subst 22414 22416 8577 22960 22961
subst 22414 8577 8479 8582 22962
refl 22410
law 22964
subst 22413 22409 8479 22963 22965
spec 10963 8068 10964
subst 22408 22410 8535 22966 22967
subst 22408 8535 7981 8554 22968
refl 22404
law 22970
subst 22407 22403 7981 22969 22971
spec 10973 8068 10979
subst 22402 22404 7982 22972 22973
refl 22398
law 22975
subst 22401 22397 7982 22974 22976
spec 10988 8068 10994
subst 22396 22398 7983 22977 22978
refl 22392
law 22980
subst 22395 22391 7983 22979 22981
spec 11003 8068 11004
subst 22390 22392 7984 22982 22983
refl 22386
law 22985
subst 22389 22385 7984 22984 22986
spec 11013 8068 11019
subst 22384 22386 7985 22987 22988
refl 22380
law 22990
subst 22383 22379 7985 22989 22991
spec 11028 8068 11034
subst 22378 22380 7986 22992 22993
refl 22374
law 22995
subst 22377 22373 7986 22994 22996
spec 11043 8068 11044
subst 22372 22374 7987 22997 22998
refl 22368
law 23000
subst 22371 22367 7987 22999 23001
spec 11053 8068 11059
subst 22366 22368 7988 23002 23003
refl 22362
law 23005
subst 22365 22361 7988 23004 23006
spec 11068 8068 11069
subst 22360 22362 7989 23007 23008
refl 22356
law 23010
subst 22359 22355 7989 23009 23011
spec 11078 8068 11079
subst 22354 22356 7990 23012 23013
refl 22350
law 23015
subst 22353 22349 7990 23014 23016
spec 11088 8068 11089
subst 22348 22350 7991 23017 23018
refl 22344
law 23020
subst 22347 22343 7991 23019 23021
spec 11098 8068 11104
subst 22342 22344 7992 23022 23023
refl 22338
law 23025
subst 22341 22337 7992 23024 23026
spec 11113 8068 11114
subst 22336 22338 7993 23027 23028
refl 22332
law 23030
subst 22335 22331 7993 23029 23031
spec 11123 8068 11129
subst 22330 22332 7994 23032 23033
refl 22326
law 23035
subst 22329 22325 7994 23034 23036
spec 11138 8068 11144
subst 22324 22326 7995 23037 23038
refl 22320
law 23040
subst 22323 22319 7995 23039 23041
spec 11153 8068 11154
subst 22318 22320 7996 23042 23043
refl 22314
law 23045
subst 22317 22313 7996 23044 23046
spec 11163 8068 11169
subst 22312 22314 7997 23047 23048
refl 22308
law 23050
subst 22311 22307 7997 23049 23051
+ 22304 1
+ 51 11161
= 23053 23054
spec 4252 8065 4253
spec 23055 8068 23056
subst 22306 22308 7998 23052 23057
+ 22302 7845
+ 22304 7853
= 23060 23053
refl 23059
law 23062
subst 23061 7845 8068 11816 23063
+ 1 7853
= 7854 23065
= 7824 1
+ 8065 51
+ 8189 51
= 23069 1
+ 51 8064
+ 7863 23071
spec 8212 8064 8219
+ 8064 51
+ 7863 23074
+ 8188 51
+ 7922 23076
= 23077 8210
= 23076 1
+ 51 8063
+ 7867 23080
spec 8232 8063 8243
+ 8063 51
+ 7867 23083
+ 8187 51
+ 8074 23085
= 23086 8230
= 23085 1
+ 51 8062
+ 7867 23089
spec 8232 8062 8243
+ 8062 51
+ 7867 23092
+ 8186 51
+ 8074 23094
= 23095 8230
= 23094 1
+ 51 8061
+ 7871 23098
spec 8265 8061 8276
+ 8061 51
+ 7871 23101
+ 8185 51
+ 8078 23103
= 23104 8263
= 23103 1
+ 51 8060
+ 7875 23107
spec 8289 8060 8300
+ 8060 51
+ 7875 23110
+ 8184 51
+ 8082 23112
= 23113 8287
= 23112 1
+ 51 8059
+ 7875 23116
spec 8289 8059 8300
+ 8059 51
+ 7875 23119
+ 8183 51
+ 8082 23121
= 23122 8287
= 23121 1
+ 51 8058
+ 7879 23125
spec 8322 8058 8333
+ 8058 51
+ 7879 23128
+ 8182 51
+ 8086 23130
= 23131 8320
= 23130 1
+ 51 8057
+ 7879 23134
spec 8322 8057 8333
+ 8057 51
+ 7879 23137
+ 8181 51
+ 8086 23139
= 23140 8320
= 23139 1
+ 51 8056
+ 7879 23143
spec 8322 8056 8333
+ 8056 51
+ 7879 23146
+ 8180 51
+ 8086 23148
= 23149 8320
= 23148 1
+ 51 8055
+ 7879 23152
spec 8322 8055 8333
+ 8055 51
+ 7879 23155
+ 8179 51
+ 8086 23157
= 23158 8320
= 23157 1
+ 51 8054
+ 7883 23161
spec 8373 8054 8384
+ 8054 51
+ 7883 23164
+ 8178 51
+ 8090 23166
= 23167 8371
= 23166 1
+ 51 8053
+ 7883 23170
spec 8373 8053 8384
+ 8053 51
+ 7883 23173
+ 8177 51
+ 8090 23175
= 23176 8371
= 23175 1
+ 51 8052
+ 7886 23179
spec 8406 8052 8416
+ 8052 51
+ 7886 23182
+ 8176 51
+ 8093 23184
= 23185 8404
= 23184 1
+ 51 8051
+ 7889 23188
spec 8429 8051 8439
+ 8051 51
+ 7889 23191
+ 8175 51
+ 8096 23193
= 23194 8427
= 23193 1
+ 51 8050
+ 7889 23197
spec 8429 8050 8439
+ 8050 51
+ 7889 23200
+ 8174 51
+ 8096 23202
= 23203 8427
= 23202 1
+ 51 8049
+ 7892 23206
spec 8461 8049 8471
+ 8049 51
+ 7892 23209
+ 8173 51
+ 8099 23211
= 23212 8459
= 23211 1
+ 51 8048
+ 7896 23215
spec 8560 8048 8561
+ 8048 51
+ 7896 23218
+ 8172 51
+ 8101 23220
= 23221 8542
= 23220 1
+ 51 8047
+ 7896 23224
spec 8560 8047 8561
+ 8047 51
+ 7896 23227
+ 8171 51
+ 8101 23229
= 23230 8542
= 23229 1
+ 51 8046
+ 7898 23233
spec 8625 8046 8626
+ 8046 51
+ 7898 23236
+ 8170 51
+ 8103 23238
= 23239 8607
= 23238 1
+ 51 8045
+ 7898 23242
spec 8625 8045 8626
+ 8045 51
+ 7898 23245
+ 8169 51
+ 8103 23247
= 23248 8607
= 23247 1
+ 51 8044
+ 7898 23251
spec 8625 8044 8626
+ 8044 51
+ 7898 23254
+ 8168 51
+ 8103 23256
= 23257 8607
= 23256 1
+ 51 8043
+ 7898 23260
spec 8625 8043 8626
+ 8043 51
+ 7898 23263
+ 8167 51
+ 8103 23265
= 23266 8607
= 23265 1
+ 51 8042
+ 7900 23269
spec 8738 8042 8739
+ 8042 51
+ 7900 23272
+ 8166 51
+ 8105 23274
= 23275 8720
= 23274 1
+ 51 8041
+ 7900 23278
spec 8738 8041 8739
+ 8041 51
+ 7900 23281
+ 8165 51
+ 8105 23283
= 23284 8720
= 23283 1
+ 51 8040
+ 7902 23287
spec 8803 8040 8804
+ 8040 51
+ 7902 23290
+ 8164 51
+ 8107 23292
= 23293 8785
= 23292 1
+ 51 8039
+ 7902 23296
spec 8803 8039 8804
+ 8039 51
+ 7902 23299
+ 8163 51
+ 8107 23301
= 23302 8785
= 23301 1
+ 51 8038
+ 7902 23305
spec 8803 8038 8804
+ 8038 51
+ 7902 23308
+ 8162 51
+ 8107 23310
= 23311 8785
= 23310 1
+ 51 8037
+ 7902 23314
spec 8803 8037 8804
+ 8037 51
+ 7902 23317
+ 8161 51
+ 8107 23319
= 23320 8785
= 23319 1
+ 51 8036
+ 7904 23323
spec 8916 8036 8917
+ 8036 51
+ 7904 23326
+ 8160 51
+ 8109 23328
= 23329 8898
= 23328 1
+ 51 8035
+ 7904 23332
spec 8916 8035 8917
+ 8035 51
+ 7904 23335
+ 8159 51
+ 8109 23337
= 23338 8898
= 23337 1
+ 51 8034
+ 7904 23341
spec 8916 8034 8917
+ 8034 51
+ 7904 23344
+ 8158 51
+ 8109 23346
= 23347 8898
= 23346 1
+ 51 8033
+ 7904 23350
spec 8916 8033 8917
+ 8033 51
+ 7904 23353
+ 8157 51
+ 8109 23355
= 23356 8898
= 23355 1
+ 51 8032
+ 7904 23359
spec 8916 8032 8917
+ 8032 51
+ 7904 23362
+ 8156 51
+ 8109 23364
= 23365 8898
= 23364 1
+ 51 8031
+ 7904 23368
spec 8916 8031 8917
+ 8031 51
+ 7904 23371
+ 8155 51
+ 8109 23373
= 23374 8898
= 23373 1
+ 51 8030
+ 7904 23377
spec 8916 8030 8917
+ 8030 51
+ 7904 23380
+ 8154 51
+ 8109 23382
= 23383 8898
= 23382 1
+ 51 8029
+ 7904 23386
spec 8916 8029 8917
+ 8029 51
+ 7904 23389
+ 8153 51
+ 8109 23391
= 23392 8898
= 23391 1
+ 51 8028
+ 7906 23395
spec 9125 8028 9126
+ 8028 51
+ 7906 23398
+ 8152 51
+ 8111 23400
= 23401 9107
= 23400 1
+ 51 8027
+ 7906 23404
spec 9125 8027 9126
+ 8027 51
+ 7906 23407
+ 8151 51
+ 8111 23409
= 23410 9107
= 23409 1
+ 51 8026
+ 7906 23413
spec 9125 8026 9126
+ 8026 51
+ 7906 23416
+ 8150 51
+ 8111 23418
= 23419 9107
= 23418 1
+ 51 8025
+ 7906 23422
spec 9125 8025 9126
+ 8025 51
+ 7906 23425
+ 8149 51
+ 8111 23427
= 23428 9107
= 23427 1
+ 51 8024
+ 7908 23431
spec 9238 8024 9239
+ 8024 51
+ 7908 23434
+ 8148 51
+ 8113 23436
= 23437 9220
= 23436 1
+ 51 8023
+ 7908 23440
spec 9238 8023 9239
+ 8023 51
+ 7908 23443
+ 8147 51
+ 8113 23445
= 23446 9220
= 23445 1
+ 51 8022
+ 7910 23449
spec 9303 8022 9304
+ 8022 51
+ 7910 23452
+ 8146 51
+ 8115 23454
= 23455 9285
= 23454 1
+ 51 8021
+ 7910 23458
spec 9303 8021 9304
+ 8021 51
+ 7910 23461
+ 8145 51
+ 8115 23463
= 23464 9285
= 23463 1
+ 51 8020
+ 7910 23467
spec 9303 8020 9304
+ 8020 51
+ 7910 23470
+ 8144 51
+ 8115 23472
= 23473 9285
= 23472 1
+ 51 8019
+ 7910 23476
spec 9303 8019 9304
+ 8019 51
+ 7910 23479
+ 8143 51
+ 8115 23481
= 23482 9285
= 23481 1
+ 51 8018
+ 7912 23485
spec 9416 8018 9417
+ 8018 51
+ 7912 23488
+ 8142 51
+ 8117 23490
= 23491 9398
= 23490 1
+ 51 8017
+ 7912 23494
spec 9416 8017 9417
+ 8017 51
+ 7912 23497
+ 8141 51
+ 8117 23499
= 23500 9398
= 23499 1
+ 51 8016
+ 7914 23503
spec 9511 8016 9512
+ 8016 51
+ 7914 23506
+ 8140 51
+ 8118 23508
= 23509 9480
= 23508 1
+ 51 8015
+ 7915 23512
spec 9581 8015 9582
+ 8015 51
+ 7915 23515
+ 8139 51
+ 8119 23517
= 23518 9550
= 23517 1
+ 51 8014
+ 7915 23521
spec 9581 8014 9582
+ 8014 51
+ 7915 23524
+ 8138 51
+ 8119 23526
= 23527 9550
= 23526 1
+ 51 8013
+ 7916 23530
spec 9701 8013 9702
+ 8013 51
+ 7916 23533
+ 8137 51
+ 8120 23535
= 23536 9670
= 23535 1
+ 51 8012
+ 7917 23539
spec 9771 8012 9772
+ 8012 51
+ 7917 23542
+ 8136 51
+ 8121 23544
= 23545 9740
= 23544 1
+ 51 8011
+ 7917 23548
spec 9771 8011 9772
+ 8011 51
+ 7917 23551
+ 8135 51
+ 8121 23553
= 23554 9740
= 23553 1
+ 51 8010
+ 7918 23557
spec 9891 8010 9892
+ 8010 51
+ 7918 23560
+ 8134 51
+ 8122 23562
= 23563 9860
= 23562 1
+ 51 8009
+ 7918 23566
spec 9891 8009 9892
+ 8009 51
+ 7918 23569
+ 8133 51
+ 8122 23571
= 23572 9860
= 23571 1
+ 51 8008
+ 7918 23575
spec 9891 8008 9892
+ 8008 51
+ 7918 23578
+ 8132 51
+ 8122 23580
= 23581 9860
= 23580 1
+ 51 8007
+ 7918 23584
spec 9891 8007 9892
+ 8007 51
+ 7918 23587
+ 8131 51
+ 8122 23589
= 23590 9860
= 23589 1
+ 51 8006
+ 7919 23593
spec 10111 8006 10112
+ 8006 51
+ 7919 23596
+ 8130 51
+ 8123 23598
= 23599 10080
= 23598 1
+ 51 8005
+ 7919 23602
spec 10111 8005 10112
+ 8005 51
+ 7919 23605
+ 8129 51
+ 8123 23607
= 23608 10080
= 23607 1
+ 51 8004
+ 7920 23611
spec 10231 8004 10232
+ 8004 51
+ 7920 23614
+ 8128 51
+ 8124 23616
= 23617 10200
= 23616 1
+ 51 8003
+ 7921 23620
spec 10301 8003 10302
+ 8003 51
+ 7921 23623
+ 8127 51
+ 8125 23625
= 23626 10270
= 23625 1
+ 51 7922
+ 7921 23629
spec 10301 7922 10302
+ 7922 51
+ 7921 23632
+ 8126 51
+ 8125 23634
= 23635 10270
+ 1 8126
= 8214 23637
spec 15 7922 929
spec 23638 51 23639
refl 23633
law 23641
subst 23636 23632 23629 23640 23642
spec 10418 51 10424
subst 23628 23633 23630 23643 23644
subst 23628 23630 23620 23631 23645
refl 23624
law 23647
subst 23627 23623 23620 23646 23648
spec 10433 51 10434
subst 23619 23624 23621 23649 23650
subst 23619 23621 23611 23622 23651
refl 23615
law 23653
subst 23618 23614 23611 23652 23654
spec 10443 51 10449
subst 23610 23615 23612 23655 23656
subst 23610 23612 23602 23613 23657
refl 23606
law 23659
subst 23609 23605 23602 23658 23660
spec 10458 51 10464
subst 23601 23606 23603 23661 23662
subst 23601 23603 23593 23604 23663
refl 23597
law 23665
subst 23600 23596 23593 23664 23666
spec 10473 51 10474
subst 23592 23597 23594 23667 23668
subst 23592 23594 23584 23595 23669
refl 23588
law 23671
subst 23591 23587 23584 23670 23672
spec 10483 51 10489
subst 23583 23588 23585 23673 23674
subst 23583 23585 23575 23586 23675
refl 23579
law 23677
subst 23582 23578 23575 23676 23678
spec 10498 51 10499
subst 23574 23579 23576 23679 23680
subst 23574 23576 23566 23577 23681
refl 23570
law 23683
subst 23573 23569 23566 23682 23684
spec 10508 51 10509
subst 23565 23570 23567 23685 23686
subst 23565 23567 23557 23568 23687
refl 23561
law 23689
subst 23564 23560 23557 23688 23690
spec 10518 51 10519
subst 23556 23561 23558 23691 23692
subst 23556 23558 23548 23559 23693
refl 23552
law 23695
subst 23555 23551 23548 23694 23696
spec 10528 51 10534
subst 23547 23552 23549 23697 23698
subst 23547 23549 23539 23550 23699
refl 23543
law 23701
subst 23546 23542 23539 23700 23702
spec 10543 51 10544
subst 23538 23543 23540 23703 23704
subst 23538 23540 23530 23541 23705
refl 23534
law 23707
subst 23537 23533 23530 23706 23708
spec 10553 51 10559
subst 23529 23534 23531 23709 23710
subst 23529 23531 23521 23532 23711
refl 23525
law 23713
subst 23528 23524 23521 23712 23714
spec 10568 51 10574
subst 23520 23525 23522 23715 23716
subst 23520 23522 23512 23523 23717
refl 23516
law 23719
subst 23519 23515 23512 23718 23720
spec 10583 51 10584
subst 23511 23516 23513 23721 23722
subst 23511 23513 23503 23514 23723
refl 23507
law 23725
subst 23510 23506 23503 23724 23726
spec 10593 51 10599
subst 23502 23507 23504 23727 23728
subst 23502 23504 23494 23505 23729
refl 23498
law 23731
subst 23501 23497 23494 23730 23732
spec 10608 51 10614
subst 23493 23498 23495 23733 23734
subst 23493 23495 23485 23496 23735
refl 23489
law 23737
subst 23492 23488 23485 23736 23738
spec 10623 51 10624
subst 23484 23489 23486 23739 23740
subst 23484 23486 23476 23487 23741
refl 23480
law 23743
subst 23483 23479 23476 23742 23744
spec 10633 51 10639
subst 23475 23480 23477 23745 23746
subst 23475 23477 23467 23478 23747
refl 23471
law 23749
subst 23474 23470 23467 23748 23750
spec 10648 51 10649
subst 23466 23471 23468 23751 23752
subst 23466 23468 23458 23469 23753
refl 23462
law 23755
subst 23465 23461 23458 23754 23756
spec 10658 51 10659
subst 23457 23462 23459 23757 23758
subst 23457 23459 23449 23460 23759
refl 23453
law 23761
subst 23456 23452 23449 23760 23762
spec 10668 51 10669
subst 23448 23453 23450 23763 23764
subst 23448 23450 23440 23451 23765
refl 23444
law 23767
subst 23447 23443 23440 23766 23768
spec 10678 51 10684
subst 23439 23444 23441 23769 23770
subst 23439 23441 23431 23442 23771
refl 23435
law 23773
subst 23438 23434 23431 23772 23774
spec 10693 51 10694
subst 23430 23435 23432 23775 23776
subst 23430 23432 23422 23433 23777
refl 23426
law 23779
subst 23429 23425 23422 23778 23780
spec 10703 51 10709
subst 23421 23426 23423 23781 23782
subst 23421 23423 23413 23424 23783
refl 23417
law 23785
subst 23420 23416 23413 23784 23786
spec 10718 51 10719
subst 23412 23417 23414 23787 23788
subst 23412 23414 23404 23415 23789
refl 23408
law 23791
subst 23411 23407 23404 23790 23792
spec 10728 51 10729
subst 23403 23408 23405 23793 23794
subst 23403 23405 23395 23406 23795
refl 23399
law 23797
subst 23402 23398 23395 23796 23798
spec 10738 51 10739
subst 23394 23399 23396 23799 23800
subst 23394 23396 23386 23397 23801
refl 23390
law 23803
subst 23393 23389 23386 23802 23804
spec 10748 51 10754
subst 23385 23390 23387 23805 23806
subst 23385 23387 23377 23388 23807
refl 23381
law 23809
subst 23384 23380 23377 23808 23810
spec 10763 51 10764
subst 23376 23381 23378 23811 23812
subst 23376 23378 23368 23379 23813
refl 23372
law 23815
subst 23375 23371 23368 23814 23816
spec 10773 51 10774
subst 23367 23372 23369 23817 23818
subst 23367 23369 23359 23370 23819
refl 23363
law 23821
subst 23366 23362 23359 23820 23822
spec 10783 51 10784
subst 23358 23363 23360 23823 23824
subst 23358 23360 23350 23361 23825
refl 23354
law 23827
subst 23357 23353 23350 23826 23828
spec 10793 51 10794
subst 23349 23354 23351 23829 23830
subst 23349 23351 23341 23352 23831
refl 23345
law 23833
subst 23348 23344 23341 23832 23834
spec 10803 51 10804
subst 23340 23345 23342 23835 23836
subst 23340 23342 23332 23343 23837
refl 23336
law 23839
subst 23339 23335 23332 23838 23840
spec 10813 51 10814
subst 23331 23336 23333 23841 23842
subst 23331 23333 23323 23334 23843
refl 23327
law 23845
subst 23330 23326 23323 23844 23846
spec 10823 51 10824
subst 23322 23327 23324 23847 23848
subst 23322 23324 23314 23325 23849
refl 23318
law 23851
subst 23321 23317 23314 23850 23852
spec 10833 51 10839
subst 23313 23318 23315 23853 23854
subst 23313 23315 23305 23316 23855
refl 23309
law 23857
subst 23312 23308 23305 23856 23858
spec 10848 51 10849
subst 23304 23309 23306 23859 23860
subst 23304 23306 23296 23307 23861
refl 23300
law 23863
subst 23303 23299 23296 23862 23864
spec 10858 51 10859
subst 23295 23300 23297 23865 23866
subst 23295 23297 23287 23298 23867
refl 23291
law 23869
subst 23294 23290 23287 23868 23870
spec 10868 51 10869
subst 23286 23291 23288 23871 23872
subst 23286 23288 23278 23289 23873
refl 23282
law 23875
subst 23285 23281 23278 23874 23876
spec 10878 51 10884
subst 23277 23282 23279 23877 23878
subst 23277 23279 23269 23280 23879
refl 23273
law 23881
subst 23276 23272 23269 23880 23882
spec 10893 51 10894
subst 23268 23273 23270 23883 23884
subst 23268 23270 23260 23271 23885
refl 23264
law 23887
subst 23267 23263 23260 23886 23888
spec 10903 51 10909
subst 23259 23264 23261 23889 23890
subst 23259 23261 23251 23262 23891
refl 23255
law 23893
subst 23258 23254 23251 23892 23894
spec 10918 51 10919
subst 23250 23255 23252 23895 23896
subst 23250 23252 23242 23253 23897
refl 23246
law 23899
subst 23249 23245 23242 23898 23900
spec 10928 51 10929
subst 23241 23246 23243 23901 23902
subst 23241 23243 23233 23244 23903
refl 23237
law 23905
subst 23240 23236 23233 23904 23906
spec 10938 51 10939
subst 23232 23237 23234 23907 23908
subst 23232 23234 23224 23235 23909
refl 23228
law 23911
subst 23231 23227 23224 23910 23912
spec 10948 51 10954
subst 23223 23228 23225 23913 23914
subst 23223 23225 23215 23226 23915
refl 23219
law 23917
subst 23222 23218 23215 23916 23918
spec 10963 51 10964
subst 23214 23219 23216 23919 23920
subst 23214 23216 23206 23217 23921
refl 23210
law 23923
subst 23213 23209 23206 23922 23924
spec 10973 51 10979
subst 23205 23210 23207 23925 23926
subst 23205 23207 23197 23208 23927
refl 23201
law 23929
subst 23204 23200 23197 23928 23930
spec 10988 51 10994
subst 23196 23201 23198 23931 23932
subst 23196 23198 23188 23199 23933
refl 23192
law 23935
subst 23195 23191 23188 23934 23936
spec 11003 51 11004
subst 23187 23192 23189 23937 23938
subst 23187 23189 23179 23190 23939
refl 23183
law 23941
subst 23186 23182 23179 23940 23942
spec 11013 51 11019
subst 23178 23183 23180 23943 23944
subst 23178 23180 23170 23181 23945
refl 23174
law 23947
subst 23177 23173 23170 23946 23948
spec 11028 51 11034
subst 23169 23174 23171 23949 23950
subst 23169 23171 23161 23172 23951
refl 23165
law 23953
subst 23168 23164 23161 23952 23954
spec 11043 51 11044
subst 23160 23165 23162 23955 23956
subst 23160 23162 23152 23163 23957
refl 23156
law 23959
subst 23159 23155 23152 23958 23960
spec 11053 51 11059
subst 23151 23156 23153 23961 23962
subst 23151 23153 23143 23154 23963
refl 23147
law 23965
subst 23150 23146 23143 23964 23966
spec 11068 51 11069
subst 23142 23147 23144 23967 23968
subst 23142 23144 23134 23145 23969
refl 23138
law 23971
subst 23141 23137 23134 23970 23972
spec 11078 51 11079
subst 23133 23138 23135 23973 23974
subst 23133 23135 23125 23136 23975
refl 23129
law 23977
subst 23132 23128 23125 23976 23978
spec 11088 51 11089
subst 23124 23129 23126 23979 23980
subst 23124 23126 23116 23127 23981
refl 23120
law 23983
subst 23123 23119 23116 23982 23984
spec 11098 51 11104
subst 23115 23120 23117 23985 23986
subst 23115 23117 23107 23118 23987
refl 23111
law 23989
subst 23114 23110 23107 23988 23990
spec 11113 51 11114
subst 23106 23111 23108 23991 23992
subst 23106 23108 23098 23109 23993
refl 23102
law 23995
subst 23105 23101 23098 23994 23996
spec 11123 51 11129
subst 23097 23102 23099 23997 23998
subst 23097 23099 23089 23100 23999
refl 23093
law 24001
subst 23096 23092 23089 24000 24002
spec 11138 51 11144
subst 23088 23093 23090 24003 24004
subst 23088 23090 23080 23091 24005
refl 23084
law 24007
subst 23087 23083 23080 24006 24008
spec 11153 51 11154
subst 23079 23084 23081 24009 24010
subst 23079 23081 23071 23082 24011
refl 23075
law 24013
subst 23078 23074 23071 24012 24014
spec 11163 51 11169
subst 23070 23075 23072 24015 24016
subst 23070 23072 22302 23073 24017
s 8065
= 1 23069
+ 8065 0
s 24021
+ 8189 0
s 24023
= 24024 184
add0 8065
law 24026
refl 24022
law 24028
subst 24025 24021 8065 24027 24029
addS 8065 0
law 24031
subst 23070 24022 24019 24030 24032
refl 23068
law 24034
subst 24020 23068 24019 24033 24035
= 7824 184
refl 7849
law 24038
subst 24037 7844 8065 22295 24039
subst 23067 24019 23068 24036 24040
subst 23067 23068 22302 24018 24041
refl 7850
law 24043
subst 23066 7849 22302 24042 24044
subst 7855 23059 22303 23064 24045
subst 7855 22303 7998 23058 24046
subst 7855 7998 7847 22301 24047
subst 7855 7847 7843 7859 24048
mp 7851 7852 24049
intro 24050
intro 24051
= 7826 1
* 578 338
* 1359 1364
= 24055 1
* 584 338
* 1362 1364
= 24058 1
* 584 589
* 1362 7125
* 6996 599
* 24062 24062
+ 24063 7999
= 24061 24064
= 24061 1
+ 7919 7931
+ 7919 24067
+ 7916 24068
+ 7913 24069
+ 7913 24070
+ 7912 24071
+ 7912 24072
+ 7906 24073
+ 7906 24074
+ 7906 24075
+ 7906 24076
+ 7900 24077
+ 7900 24078
+ 7894 24079
+ 7892 24080
+ 7883 24081
+ 7883 24082
+ 7871 24083
+ 51 24084
* 7020 7515
* 24086 24086
+ 24087 7846
* 7001 599
* 24089 24089
+ 24090 7999
= 1 24091
= 24091 1
+ 7919 7922
+ 7919 24094
+ 7916 24095
+ 7912 24096
+ 7912 24097
+ 7906 24098
+ 7906 24099
+ 7906 24100
+ 7906 24101
+ 7900 24102
+ 7900 24103
+ 7892 24104
+ 7883 24105
+ 7883 24106
+ 7871 24107
+ 24108 8069
+ 8123 8126
+ 8123 24110
+ 8120 24111
+ 8117 24112
+ 8117 24113
+ 8111 24114
+ 8111 24115
+ 8111 24116
+ 8111 24117
+ 8105 24118
+ 8105 24119
+ 8099 24120
+ 8090 24121
+ 8090 24122
+ 8078 24123
+ 24124 8204
= 24125 1
+ 51 24083
+ 7871 24127
spec 8265 24083 8276
+ 24107 8069
+ 7871 24130
+ 24123 8204
+ 8078 24132
= 24133 8263
= 24132 1
+ 51 24082
+ 7883 24136
spec 8373 24082 8384
+ 24106 8069
+ 7883 24139
+ 24122 8204
+ 8090 24141
= 24142 8371
= 24141 1
+ 51 24081
+ 7883 24145
spec 8373 24081 8384
+ 24105 8069
+ 7883 24148
+ 24121 8204
+ 8090 24150
= 24151 8371
= 24150 1
+ 51 24080
+ 7892 24154
spec 8461 24080 8471
+ 24104 8069
+ 7892 24157
+ 24120 8204
+ 8099 24159
= 24160 8459
= 24159 1
+ 7894 24078
+ 51 24163
+ 7900 24164
+ 8123 8482
+ 8123 24166
+ 8120 24167
+ 8192 24168
+ 8192 24169
+ 8117 24170
+ 8117 24171
+ 8111 24172
+ 8111 24173
+ 8111 24174
+ 8111 24175
+ 8105 24176
+ 8191 24177
+ 51 24178
+ 8105 24179
= 24180 1
+ 7900 24163
+ 51 24182
+ 8105 24178
+ 51 24184
= 24185 392
spec 8722 24078 8731
refl 24183
law 24188
subst 24186 24182 24080 24187 24189
spec 8738 24163 8739
subst 24181 24183 24154 24190 24191
+ 24103 8069
+ 7900 24193
+ 24119 8204
+ 8105 24195
= 24196 8720
= 24195 1
+ 7894 24077
+ 51 24199
+ 7900 24200
+ 8191 24176
+ 51 24202
+ 8105 24203
= 24204 1
+ 7900 24199
+ 51 24206
+ 8105 24202
+ 51 24208
= 24209 392
spec 8722 24077 8731
refl 24207
law 24212
subst 24210 24206 24163 24211 24213
spec 8738 24199 8739
subst 24205 24207 24164 24214 24215
+ 24102 8069
+ 7900 24217
+ 24118 8204
+ 8105 24219
= 24220 8720
= 24219 1
+ 7894 24076
+ 51 24223
+ 7906 24224
+ 8191 24175
+ 51 24226
+ 8111 24227
= 24228 1
+ 7906 24223
+ 51 24230
+ 8111 24226
+ 51 24232
= 24233 392
spec 9109 24076 9118
refl 24231
law 24236
subst 24234 24230 24199 24235 24237
spec 9125 24223 9126
subst 24229 24231 24200 24238 24239
+ 24101 8069
+ 7906 24241
+ 24117 8204
+ 8111 24243
= 24244 9107
= 24243 1
+ 7894 24075
+ 51 24247
+ 7906 24248
+ 8191 24174
+ 51 24250
+ 8111 24251
= 24252 1
+ 7906 24247
+ 51 24254
+ 8111 24250
+ 51 24256
= 24257 392
spec 9109 24075 9118
refl 24255
law 24260
subst 24258 24254 24223 24259 24261
spec 9125 24247 9126
subst 24253 24255 24224 24262 24263
+ 24100 8069
+ 7906 24265
+ 24116 8204
+ 8111 24267
= 24268 9107
= 24267 1
+ 7894 24074
+ 51 24271
+ 7906 24272
+ 8191 24173
+ 51 24274
+ 8111 24275
= 24276 1
+ 7906 24271
+ 51 24278
+ 8111 24274
+ 51 24280
= 24281 392
spec 9109 24074 9118
refl 24279
law 24284
subst 24282 24278 24247 24283 24285
spec 9125 24271 9126
subst 24277 24279 24248 24286 24287
+ 24099 8069
+ 7906 24289
+ 24115 8204
+ 8111 24291
= 24292 9107
= 24291 1
+ 7894 24073
+ 51 24295
+ 7906 24296
+ 8191 24172
+ 51 24298
+ 8111 24299
= 24300 1
+ 7906 24295
+ 51 24302
+ 8111 24298
+ 51 24304
= 24305 392
spec 9109 24073 9118
refl 24303
law 24308
subst 24306 24302 24271 24307 24309
spec 9125 24295 9126
subst 24301 24303 24272 24310 24311
+ 24098 8069
+ 7906 24313
+ 24114 8204
+ 8111 24315
= 24316 9107
= 24315 1
+ 7894 24072
+ 51 24319
+ 7912 24320
+ 8191 24171
+ 51 24322
+ 8117 24323
= 24324 1
+ 7912 24319
+ 51 24326
+ 8117 24322
+ 51 24328
= 24329 392
spec 9400 24072 9409
refl 24327
law 24332
subst 24330 24326 24295 24331 24333
spec 9416 24319 9417
subst 24325 24327 24296 24334 24335
+ 24097 8069
+ 7912 24337
+ 24113 8204
+ 8117 24339
= 24340 9398
= 24339 1
+ 7894 24071
+ 51 24343
+ 7912 24344
+ 8191 24170
+ 51 24346
+ 8117 24347
= 24348 1
+ 7912 24343
+ 51 24350
+ 8117 24346
+ 51 24352
= 24353 392
spec 9400 24071 9409
refl 24351
law 24356
subst 24354 24350 24319 24355 24357
spec 9416 24343 9417
subst 24349 24351 24320 24358 24359
+ 24096 8069
+ 7912 24361
+ 24112 8204
+ 8117 24363
= 24364 9398
= 24363 1
+ 7913 24068
+ 7913 24367
+ 7894 24368
+ 51 24369
+ 7916 24370
+ 8192 24167
+ 8192 24372
+ 8191 24373
+ 51 24374
+ 8120 24375
= 24376 1
+ 7916 24369
+ 51 24378
+ 8120 24374
+ 51 24380
= 24381 392
= 24380 1
+ 7916 24368
+ 7894 24384
+ 8120 24373
+ 8191 24386
= 24387 8540
= 24386 1
+ 7916 24367
+ 7913 24390
+ 8120 24372
+ 8192 24392
= 24393 9477
spec 9672 24068 9680
refl 24391
law 24396
subst 24394 24390 24070 24395 24397
spec 9672 24367 9680
subst 24389 24391 24071 24398 24399
refl 24385
law 24401
subst 24388 24384 24071 24400 24402
spec 9692 24368 9693
subst 24383 24385 24343 24403 24404
refl 24379
law 24406
subst 24382 24378 24343 24405 24407
spec 9701 24369 9702
subst 24377 24379 24344 24408 24409
+ 24095 8069
+ 7916 24411
+ 24111 8204
+ 8120 24413
= 24414 9670
= 24413 1
+ 7913 24067
+ 7913 24417
+ 7894 24418
+ 51 24419
+ 7919 24420
+ 8192 24166
+ 8192 24422
+ 8191 24423
+ 51 24424
+ 8123 24425
= 24426 1
+ 7919 24419
+ 51 24428
+ 8123 24424
+ 51 24430
= 24431 392
= 24430 1
+ 7919 24418
+ 7894 24434
+ 8123 24423
+ 8191 24436
= 24437 8540
= 24436 1
+ 7919 24417
+ 7913 24440
+ 8123 24422
+ 8192 24442
= 24443 9477
spec 10082 24067 10090
refl 24441
law 24446
subst 24444 24440 24367 24445 24447
spec 10082 24417 10090
subst 24439 24441 24368 24448 24449
refl 24435
law 24451
subst 24438 24434 24368 24450 24452
spec 10102 24418 10103
subst 24433 24435 24369 24453 24454
refl 24429
law 24456
subst 24432 24428 24369 24455 24457
spec 10111 24419 10112
subst 24427 24429 24370 24458 24459
+ 24094 8069
+ 7919 24461
+ 24110 8204
+ 8123 24463
= 24464 10080
= 24463 1
+ 7919 10314
+ 8123 10319
= 24468 1
+ 7919 10313
+ 51 24470
+ 8123 10318
+ 51 24472
= 24473 392
= 24472 1
+ 7919 10312
+ 7894 24476
+ 8123 10317
+ 8191 24478
= 24479 8540
= 24478 1
+ 7919 10311
+ 7913 24482
+ 8123 10316
+ 8192 24484
= 24485 9477
spec 10082 7931 10090
refl 24483
law 24488
subst 24486 24482 24417 24487 24489
spec 10082 10311 10090
subst 24481 24483 24418 24490 24491
refl 24477
law 24493
subst 24480 24476 24418 24492 24494
spec 10102 10312 10103
subst 24475 24477 24419 24495 24496
refl 24471
law 24498
subst 24474 24470 24419 24497 24499
spec 10111 10313 10112
subst 24469 24471 24420 24500 24501
+ 7919 10355
+ 8123 10357
= 24504 10080
refl 24503
law 24506
subst 24505 10355 10314 10412 24507
+ 24110 1
+ 8123 8214
= 24509 24510
spec 10462 7922 10463
spec 24511 8069 24512
subst 24466 24503 24467 24508 24513
subst 24466 24467 24420 24502 24514
refl 24462
law 24516
subst 24465 24461 24420 24515 24517
+ 24111 1
+ 8123 24509
= 24519 24520
spec 10462 24094 10463
spec 24521 8069 24522
subst 24416 24462 24421 24518 24523
subst 24416 24421 24370 24460 24524
refl 24412
law 24526
subst 24415 24411 24370 24525 24527
+ 24112 1
+ 8120 24519
= 24529 24530
spec 10557 24095 10558
spec 24531 8069 24532
subst 24366 24412 24371 24528 24533
subst 24366 24371 24344 24410 24534
refl 24362
law 24536
subst 24365 24361 24344 24535 24537
+ 24113 1
+ 8117 24529
= 24539 24540
spec 10612 24096 10613
spec 24541 8069 24542
subst 24342 24362 24345 24538 24543
subst 24342 24345 24320 24360 24544
refl 24338
law 24546
subst 24341 24337 24320 24545 24547
+ 24114 1
+ 8117 24539
= 24549 24550
spec 10612 24097 10613
spec 24551 8069 24552
subst 24318 24338 24321 24548 24553
subst 24318 24321 24296 24336 24554
refl 24314
law 24556
subst 24317 24313 24296 24555 24557
+ 24115 1
+ 8111 24549
= 24559 24560
spec 10707 24098 10708
spec 24561 8069 24562
subst 24294 24314 24297 24558 24563
subst 24294 24297 24272 24312 24564
refl 24290
law 24566
subst 24293 24289 24272 24565 24567
+ 24116 1
+ 8111 24559
= 24569 24570
spec 10707 24099 10708
spec 24571 8069 24572
subst 24270 24290 24273 24568 24573
subst 24270 24273 24248 24288 24574
refl 24266
law 24576
subst 24269 24265 24248 24575 24577
+ 24117 1
+ 8111 24569
= 24579 24580
spec 10707 24100 10708
spec 24581 8069 24582
subst 24246 24266 24249 24578 24583
subst 24246 24249 24224 24264 24584
refl 24242
law 24586
subst 24245 24241 24224 24585 24587
+ 24118 1
+ 8111 24579
= 24589 24590
spec 10707 24101 10708
spec 24591 8069 24592
subst 24222 24242 24225 24588 24593
subst 24222 24225 24200 24240 24594
refl 24218
law 24596
subst 24221 24217 24200 24595 24597
+ 24119 1
+ 8105 24589
= 24599 24600
spec 10882 24102 10883
spec 24601 8069 24602
subst 24198 24218 24201 24598 24603
subst 24198 24201 24164 24216 24604
refl 24194
law 24606
subst 24197 24193 24164 24605 24607
+ 24120 1
+ 8105 24599
= 24609 24610
spec 10882 24103 10883
spec 24611 8069 24612
subst 24162 24194 24165 24608 24613
subst 24162 24165 24154 24192 24614
refl 24158
law 24616
subst 24161 24157 24154 24615 24617
+ 24121 1
+ 8099 24609
= 24619 24620
spec 10977 24104 10978
spec 24621 8069 24622
subst 24153 24158 24155 24618 24623
subst 24153 24155 24145 24156 24624
refl 24149
law 24626
subst 24152 24148 24145 24625 24627
+ 24122 1
+ 8090 24619
= 24629 24630
spec 11032 24105 11033
spec 24631 8069 24632
subst 24144 24149 24146 24628 24633
subst 24144 24146 24136 24147 24634
refl 24140
law 24636
subst 24143 24139 24136 24635 24637
+ 24123 1
+ 8090 24629
= 24639 24640
spec 11032 24106 11033
spec 24641 8069 24642
subst 24135 24140 24137 24638 24643
subst 24135 24137 24127 24138 24644
refl 24131
law 24646
subst 24134 24130 24127 24645 24647
+ 24124 1
+ 8078 24639
= 24649 24650
spec 11127 24107 11128
spec 24651 8069 24652
subst 24126 24131 24128 24648 24653
subst 24126 24128 24085 24129 24654
+ 24108 7846
+ 24124 7999
= 24657 24649
refl 24656
law 24659
subst 24658 7846 8069 11819 24660
= 24091 11823
= 24090 1
* 21667 21667
* 21674 21674
= 24665 1
+ 7900 7906
+ 7883 24667
+ 7871 24668
+ 7900 24101
+ 7892 24670
+ 7883 24671
+ 24669 24672
+ 8105 8111
+ 8090 24674
+ 8078 24675
+ 8105 24117
+ 8099 24677
+ 8090 24678
+ 24676 24679
= 24680 1
+ 24668 24672
+ 7871 24682
+ 24675 24679
+ 8078 24684
= 24685 8263
= 24684 1
+ 24667 24672
+ 7883 24688
+ 24674 24679
+ 8090 24690
= 24691 8371
= 24690 1
+ 7892 24103
+ 7883 24694
+ 7900 24695
+ 8099 24119
+ 8090 24697
+ 8105 24698
= 24699 1
+ 7900 24694
+ 7883 24701
+ 8105 24697
+ 8090 24703
= 24704 8371
spec 13367 24103 13368
refl 24702
law 24707
subst 24705 24701 24105 24706 24708
spec 13399 24694 13400
subst 24700 24702 24106 24709 24710
+ 7906 24672
+ 7900 24712
+ 8111 24679
+ 8105 24714
= 24715 8720
= 24714 1
+ 7906 24671
+ 7883 24718
+ 8111 24678
+ 8090 24720
= 24721 8371
= 24720 1
+ 7906 24670
+ 7892 24724
+ 8111 24677
+ 8099 24726
= 24727 8459
spec 13798 24101 13799
refl 24725
law 24730
subst 24728 24724 24103 24729 24731
spec 13830 24670 13831
subst 24723 24725 24694 24732 24733
refl 24719
law 24735
subst 24722 24718 24694 24734 24736
spec 13862 24671 13863
subst 24717 24719 24695 24737 24738
refl 24713
law 24740
subst 24716 24712 24695 24739 24741
+ 24674 1
= 24743 13797
spec 10882 7906 10883
spec 24744 24672 24745
subst 24693 24713 24696 24742 24746
subst 24693 24696 24106 24711 24747
refl 24689
law 24749
subst 24692 24688 24106 24748 24750
+ 24675 1
+ 8090 24743
= 24752 24753
spec 11032 24667 11033
spec 24754 24672 24755
subst 24687 24689 24107 24751 24756
refl 24683
law 24758
subst 24686 24682 24107 24757 24759
+ 24676 1
+ 8078 24752
= 24761 24762
spec 11127 24668 11128
spec 24763 24672 24764
subst 24681 24683 24108 24760 24765
* 11827 21667
* 21666 21667
+ 24767 24768
* 11841 21674
* 21673 21674
+ 24770 24771
= 24772 1
+ 24669 24768
+ 24676 24771
= 24775 24761
= 24771 1
+ 7906 7912
+ 7892 24778
+ 7883 24779
+ 7906 24097
+ 7906 24781
+ 7900 24782
+ 24780 24783
+ 8111 8117
+ 8099 24785
+ 8090 24786
+ 8111 24113
+ 8111 24788
+ 8105 24789
+ 24787 24790
= 24791 1
+ 24779 24783
+ 7883 24793
+ 24786 24790
+ 8090 24795
= 24796 8371
= 24795 1
+ 24778 24783
+ 7892 24799
+ 24785 24790
+ 8099 24801
= 24802 8459
= 24801 1
+ 7900 24100
+ 7906 24805
spec 13798 24100 13799
+ 7912 24783
+ 7906 24808
+ 8117 24790
+ 8111 24810
= 24811 9107
= 24810 1
+ 7912 24782
+ 7900 24814
+ 8117 24789
+ 8105 24816
= 24817 8720
= 24816 1
+ 7912 24781
+ 7906 24820
+ 8117 24788
+ 8111 24822
= 24823 9107
spec 15469 24097 15470
refl 24821
law 24826
subst 24824 24820 24099 24825 24827
spec 15469 24781 15470
subst 24819 24821 24100 24828 24829
refl 24815
law 24831
subst 24818 24814 24100 24830 24832
spec 15521 24782 15522
subst 24813 24815 24805 24833 24834
refl 24809
law 24836
subst 24812 24808 24805 24835 24837
+ 24785 1
= 24839 15468
spec 10707 7912 10708
spec 24840 24783 24841
subst 24804 24809 24806 24838 24842
subst 24804 24806 24670 24807 24843
refl 24800
law 24845
subst 24803 24799 24670 24844 24846
+ 24786 1
+ 8099 24839
= 24848 24849
spec 10977 24778 10978
spec 24850 24783 24851
subst 24798 24800 24671 24847 24852
refl 24794
law 24854
subst 24797 24793 24671 24853 24855
+ 24787 1
+ 8090 24848
= 24857 24858
spec 11032 24779 11033
spec 24859 24783 24860
subst 24792 24794 24672 24856 24861
* 11829 21667
* 21665 21667
+ 24863 24864
* 11843 21674
* 21672 21674
+ 24866 24867
= 24868 1
+ 24780 24864
+ 24787 24867
= 24871 24857
= 24867 1
+ 7916 7919
+ 7906 24874
+ 7900 24875
+ 7912 24094
+ 7906 24877
+ 24876 24878
+ 8120 8123
+ 8111 24880
+ 8105 24881
+ 8117 24110
+ 8111 24883
+ 24882 24884
= 24885 1
+ 24875 24878
+ 7900 24887
+ 24881 24884
+ 8105 24889
= 24890 8720
= 24889 1
+ 24874 24878
+ 7906 24893
+ 24880 24884
+ 8111 24895
= 24896 9107
= 24895 1
+ 7912 24095
+ 7906 24899
+ 7916 24900
+ 8117 24111
+ 8111 24902
+ 8120 24903
= 24904 1
+ 7916 24899
+ 7906 24906
+ 8120 24902
+ 8111 24908
= 24909 9107
spec 16873 24095 16874
refl 24907
law 24912
subst 24910 24906 24097 24911 24913
spec 16904 24899 16905
subst 24905 24907 24781 24914 24915
+ 7919 24878
+ 7916 24917
+ 8123 24884
+ 8120 24919
= 24920 9670
= 24919 1
+ 7919 24877
+ 7906 24923
+ 8123 24883
+ 8111 24925
= 24926 9107
spec 17135 24094 17136
refl 24924
law 24929
subst 24927 24923 24899 24928 24930
spec 17167 24877 17168
subst 24922 24924 24900 24931 24932
refl 24918
law 24934
subst 24921 24917 24900 24933 24935
+ 24880 1
+ 8120 10080
= 24937 24938
spec 10557 7919 10558
spec 24939 24878 24940
subst 24898 24918 24901 24936 24941
subst 24898 24901 24781 24916 24942
refl 24894
law 24944
subst 24897 24893 24781 24943 24945
+ 24881 1
+ 8111 24937
= 24947 24948
spec 10707 24874 10708
spec 24949 24878 24950
subst 24892 24894 24782 24946 24951
refl 24888
law 24953
subst 24891 24887 24782 24952 24954
+ 24882 1
+ 8105 24947
= 24956 24957
spec 10882 24875 10883
spec 24958 24878 24959
subst 24886 24888 24783 24955 24960
* 11831 21667
* 2362 21667
+ 24962 24963
* 11845 21674
* 2496 21674
+ 24965 24966
= 24967 1
+ 24876 24963
+ 24882 24966
= 24970 24956
= 24966 1
* 2362 21666
+ 17730 24973
* 2496 21673
+ 17733 24975
= 24976 1
+ 7906 24973
+ 8111 24975
= 24979 9107
= 24975 1
* 2362 21665
+ 17752 24982
* 2496 21672
+ 17755 24984
= 24985 1
+ 7912 24982
+ 8117 24984
= 24988 9398
= 24984 1
+ 17774 17786
+ 17777 17789
= 24992 1
+ 7919 17786
+ 8123 17789
= 24995 10080
refl 24994
law 24997
subst 24996 17786 7922 17887 24998
= 24992 17891
refl 24991
law 25001
subst 25000 17774 7919 18116 25002
subst 24993 24994 24094 24999 25003
spec 18124 2362 18125
subst 24990 24991 24094 25004 25005
refl 24987
law 25007
subst 24989 24982 24094 25006 25008
+ 1 24984
= 24985 25010
refl 24983
law 25012
subst 25011 17752 7912 18349 25013
subst 24986 24987 24877 25009 25014
spec 18357 21665 18358
subst 24981 24983 24877 25015 25016
refl 24978
law 25018
subst 24980 24973 24877 25017 25019
+ 1 24975
= 24976 25021
refl 24974
law 25023
subst 25022 17730 7906 18548 25024
subst 24977 24978 24878 25020 25025
spec 18556 21666 18557
subst 24972 24974 24878 25026 25027
refl 24969
law 25029
subst 24971 24963 24878 25028 25030
+ 1 24966
= 24967 25032
= 24965 1
* 11831 21666
+ 19495 25035
* 11845 21673
+ 19498 25037
= 25038 1
+ 7900 25035
+ 8105 25037
= 25041 8720
= 25037 1
* 11831 21665
+ 19517 25044
* 11845 21672
+ 19520 25046
= 25047 1
+ 7906 25044
+ 8111 25046
= 25050 9107
= 25046 1
+ 19539 19551
+ 19542 19554
= 25054 1
+ 7916 19551
+ 8120 19554
= 25057 9670
refl 25056
law 25059
subst 25058 19551 7919 19609 25060
= 25054 19613
refl 25053
law 25063
subst 25062 19539 7916 19711 25064
subst 25055 25056 24874 25061 25065
spec 19718 2362 19719
subst 25052 25053 24874 25066 25067
refl 25049
law 25069
subst 25051 25044 24874 25068 25070
+ 1 25046
= 25047 25072
refl 25045
law 25074
subst 25073 19517 7906 19816 25075
subst 25048 25049 24875 25071 25076
spec 19823 21665 19824
subst 25043 25045 24875 25077 25078
refl 25040
law 25080
subst 25042 25035 24875 25079 25081
+ 1 25037
= 25038 25083
refl 25036
law 25085
subst 25084 19495 7900 19939 25086
subst 25039 25040 24876 25082 25087
spec 19946 21666 19947
subst 25034 25036 24876 25088 25089
refl 24964
law 25091
subst 25033 24962 24876 25090 25092
subst 24968 24969 24879 25031 25093
* 21672 1
+ 19604 17882
= 25095 25096
spec 20031 2362 20032
spec 25097 21667 25098
subst 24873 24964 24879 25094 25099
subst 24873 24879 24783 24961 25100
refl 24870
law 25102
subst 24872 24864 24783 25101 25103
+ 1 24867
= 24868 25105
= 24866 1
* 11829 21666
+ 20518 25108
* 11843 21673
+ 20521 25110
= 25111 1
+ 7883 25108
+ 8090 25110
= 25114 8371
= 25110 1
* 11829 21665
+ 20540 25117
* 11843 21672
+ 20543 25119
= 25120 1
+ 7892 25117
+ 8099 25119
= 25123 8459
= 25119 1
+ 20562 20574
+ 20565 20577
= 25127 1
+ 7906 20574
+ 8111 20577
= 25130 9107
refl 25129
law 25132
subst 25131 20574 7912 20595 25133
= 25127 20599
refl 25126
law 25136
subst 25135 20562 7906 20641 25137
subst 25128 25129 24778 25134 25138
spec 20648 2362 20649
subst 25125 25126 24778 25139 25140
refl 25122
law 25142
subst 25124 25117 24778 25141 25143
+ 1 25119
= 25120 25145
refl 25118
law 25147
subst 25146 20540 7892 20689 25148
subst 25121 25122 24779 25144 25149
spec 20696 21665 20697
subst 25116 25118 24779 25150 25151
refl 25113
law 25153
subst 25115 25108 24779 25152 25154
+ 1 25110
= 25111 25156
refl 25109
law 25158
subst 25157 20518 7883 20737 25159
subst 25112 25113 24780 25155 25160
spec 20744 21666 20745
subst 25107 25109 24780 25161 25162
refl 24865
law 25164
subst 25106 24863 24780 25163 25165
subst 24869 24870 24784 25104 25166
* 21673 1
+ 20590 25095
= 25168 25169
spec 20783 21665 20784
spec 25170 21667 25171
subst 24777 24865 24784 25167 25172
subst 24777 24784 24672 24862 25173
refl 24774
law 25175
subst 24776 24768 24672 25174 25176
+ 1 24771
= 24772 25178
= 24770 1
* 11827 21666
+ 21094 25181
* 11841 21673
+ 21097 25183
= 25184 1
+ 7871 25181
+ 8078 25183
= 25187 8263
= 25183 1
* 11827 21665
+ 21116 25190
* 11841 21672
+ 21119 25192
= 25193 1
+ 7883 25190
+ 8090 25192
= 25196 8371
= 25192 1
+ 21138 21150
+ 21141 21153
= 25200 1
+ 7900 21150
+ 8105 21153
= 25203 8720
refl 25202
law 25205
subst 25204 21150 7906 21171 25206
= 25200 21175
refl 25199
law 25209
subst 25208 21138 7900 21217 25210
subst 25201 25202 24667 25207 25211
spec 21224 2362 21225
subst 25198 25199 24667 25212 25213
refl 25195
law 25215
subst 25197 25190 24667 25214 25216
+ 1 25192
= 25193 25218
refl 25191
law 25220
subst 25219 21116 7883 21265 25221
subst 25194 25195 24668 25217 25222
spec 21272 21665 21273
subst 25189 25191 24668 25223 25224
refl 25186
law 25226
subst 25188 25181 24668 25225 25227
+ 1 25183
= 25184 25229
refl 25182
law 25231
subst 25230 21094 7871 21313 25232
subst 25185 25186 24669 25228 25233
spec 21320 21666 21321
subst 25180 25182 24669 25234 25235
refl 24769
law 25237
subst 25179 24767 24669 25236 25238
subst 24773 24774 24673 25177 25239
* 21674 1
+ 21166 25168
= 25241 25242
spec 21359 21666 21360
spec 25243 21667 25244
subst 24666 24769 24673 25240 25245
subst 24666 24673 24108 24766 25246
* 21667 24086
* 21674 24089
= 25249 25241
= 24089 1
* 453 7515
* 597 599
= 25253 1236
refl 25252
law 25255
subst 25254 7515 21655 22275 25256
= 24089 22279
refl 24086
law 25259
subst 25258 7020 453 7057 25260
subst 25251 25252 21823 25257 25261
subst 25251 21823 21667 21973 25262
refl 25248
law 25264
subst 25250 24086 21667 25263 25265
* 1 24089
= 24090 25267
refl 24087
law 25269
subst 25268 24086 21667 25263 25270
subst 24663 25248 24664 25266 25271
subst 24663 24664 24108 25247 25272
refl 24088
law 25274
subst 24662 24087 24108 25273 25275
subst 24093 24656 24109 24661 25276
subst 24093 24109 24085 24655 25277
subst 24092 24088 24085 25278 25275
+ 51 7929
+ 51 11180
* 25280 25281
+ 51 8199
+ 51 11184
* 25283 25284
= 25285 1
+ 7922 7929
+ 7919 25287
+ 7919 25288
+ 7916 25289
+ 7912 25290
+ 7912 25291
+ 7906 25292
+ 7906 25293
+ 7906 25294
+ 7906 25295
+ 7900 25296
+ 7900 25297
+ 7892 25298
+ 7883 25299
+ 7883 25300
+ 7871 25301
+ 25281 25302
+ 8126 8199
+ 8123 25304
+ 8123 25305
+ 8120 25306
+ 8117 25307
+ 8117 25308
+ 8111 25309
+ 8111 25310
+ 8111 25311
+ 8111 25312
+ 8105 25313
+ 8105 25314
+ 8099 25315
+ 8090 25316
+ 8090 25317
+ 8078 25318
+ 25284 25319
= 25320 1
+ 11180 25302
+ 51 25322
+ 11184 25319
+ 51 25324
= 25325 392
= 25324 1
+ 7892 24079
+ 7883 25328
+ 7883 25329
+ 7871 25330
+ 7894 25331
+ 8105 24177
+ 8099 25333
+ 8090 25334
+ 8090 25335
+ 8078 25336
+ 8191 25337
= 25338 1
+ 7894 25330
+ 7871 25340
+ 8191 25336
+ 8078 25342
= 25343 8263
= 25342 1
+ 7894 25329
+ 7883 25346
+ 8191 25335
+ 8090 25348
= 25349 8371
= 25348 1
+ 7894 25328
+ 7883 25352
+ 8191 25334
+ 8090 25354
= 25355 8371
+ 8191 8459
+ 8099 8540
= 25357 25358
* 17 668
* 17 25360
+ 25361 8
+ 25361 1
+ 5 25363
= 25362 25364
all 25365
spec 34 7894 929
spec 25366 7892 25367
spec 25359 24079 25368
refl 25353
law 25370
subst 25356 25352 24081 25369 25371
+ 8191 8371
+ 8090 8540
= 25373 25374
spec 25366 7883 25367
spec 25375 25328 25376
subst 25351 25353 24082 25372 25377
refl 25347
law 25379
subst 25350 25346 24082 25378 25380
spec 25375 25329 25376
subst 25345 25347 24083 25381 25382
refl 25341
law 25384
subst 25344 25340 24083 25383 25385
+ 8191 8263
+ 8078 8540
= 25387 25388
spec 25366 7871 25367
spec 25389 25330 25390
subst 25339 25341 24084 25386 25391
+ 11179 25302
+ 7894 25393
+ 11183 25319
+ 8191 25395
= 25396 8540
= 25395 1
+ 7912 24070
+ 7912 25399
+ 7906 25400
+ 7906 25401
+ 7906 25402
+ 7906 25403
+ 7900 25404
+ 7900 25405
+ 7892 25406
+ 7883 25407
+ 7883 25408
+ 7871 25409
+ 7913 25410
+ 8117 24169
+ 8117 25412
+ 8111 25413
+ 8111 25414
+ 8111 25415
+ 8111 25416
+ 8105 25417
+ 8105 25418
+ 8099 25419
+ 8090 25420
+ 8090 25421
+ 8078 25422
+ 8192 25423
= 25424 1
+ 7913 25409
+ 7871 25426
+ 8192 25422
+ 8078 25428
= 25429 8263
= 25428 1
+ 7913 25408
+ 7883 25432
+ 8192 25421
+ 8090 25434
= 25435 8371
= 25434 1
+ 7913 25407
+ 7883 25438
+ 8192 25420
+ 8090 25440
= 25441 8371
= 25440 1
+ 7913 25406
+ 7892 25444
+ 8192 25419
+ 8099 25446
= 25447 8459
= 25446 1
+ 7913 25405
+ 7900 25450
+ 8192 25418
+ 8105 25452
= 25453 8720
= 25452 1
+ 7913 25404
+ 7900 25456
+ 8192 25417
+ 8105 25458
= 25459 8720
= 25458 1
+ 7913 25403
+ 7906 25462
+ 8192 25416
+ 8111 25464
= 25465 9107
= 25464 1
+ 7913 25402
+ 7906 25468
+ 8192 25415
+ 8111 25470
= 25471 9107
= 25470 1
+ 7913 25401
+ 7906 25474
+ 8192 25414
+ 8111 25476
= 25477 9107
= 25476 1
+ 7913 25400
+ 7906 25480
+ 8192 25413
+ 8111 25482
= 25483 9107
= 25482 1
+ 7913 25399
+ 7912 25486
+ 8192 25412
+ 8117 25488
= 25489 9398
+ 8192 9398
+ 8117 9477
= 25491 25492
* 112 668
* 17 25494
+ 25495 8
+ 25495 1
+ 5 25497
= 25496 25498
all 25499
spec 34 7913 929
spec 25500 7912 25501
spec 25493 24070 25502
refl 25487
law 25504
subst 25490 25486 24072 25503 25505
spec 25493 25399 25502
subst 25485 25487 24073 25506 25507
refl 25481
law 25509
subst 25484 25480 24073 25508 25510
+ 8192 9107
+ 8111 9477
= 25512 25513
spec 25500 7906 25501
spec 25514 25400 25515
subst 25479 25481 24074 25511 25516
refl 25475
law 25518
subst 25478 25474 24074 25517 25519
spec 25514 25401 25515
subst 25473 25475 24075 25520 25521
refl 25469
law 25523
subst 25472 25468 24075 25522 25524
spec 25514 25402 25515
subst 25467 25469 24076 25525 25526
refl 25463
law 25528
subst 25466 25462 24076 25527 25529
spec 25514 25403 25515
subst 25461 25463 24077 25530 25531
refl 25457
law 25533
subst 25460 25456 24077 25532 25534
+ 8192 8720
+ 8105 9477
= 25536 25537
spec 25500 7900 25501
spec 25538 25404 25539
subst 25455 25457 24078 25535 25540
refl 25451
law 25542
subst 25454 25450 24078 25541 25543
spec 25538 25405 25539
subst 25449 25451 24079 25544 25545
refl 25445
law 25547
subst 25448 25444 24079 25546 25548
+ 8192 8459
+ 8099 9477
= 25550 25551
spec 25500 7892 25501
spec 25552 25406 25553
subst 25443 25445 25328 25549 25554
refl 25439
law 25556
subst 25442 25438 25328 25555 25557
+ 8192 8371
+ 8090 9477
= 25559 25560
spec 25500 7883 25501
spec 25561 25407 25562
subst 25437 25439 25329 25558 25563
refl 25433
law 25565
subst 25436 25432 25329 25564 25566
spec 25561 25408 25562
subst 25431 25433 25330 25567 25568
refl 25427
law 25570
subst 25430 25426 25330 25569 25571
+ 8192 8263
+ 8078 9477
= 25573 25574
spec 25500 7871 25501
spec 25575 25409 25576
subst 25425 25427 25331 25572 25577
+ 11178 25302
+ 7913 25579
+ 11182 25319
+ 8192 25581
= 25582 9477
= 25581 1
+ 7912 24069
+ 7912 25585
+ 7906 25586
+ 7906 25587
+ 7906 25588
+ 7906 25589
+ 7900 25590
+ 7900 25591
+ 7892 25592
+ 7883 25593
+ 7883 25594
+ 7871 25595
+ 7913 25596
+ 8117 24168
+ 8117 25598
+ 8111 25599
+ 8111 25600
+ 8111 25601
+ 8111 25602
+ 8105 25603
+ 8105 25604
+ 8099 25605
+ 8090 25606
+ 8090 25607
+ 8078 25608
+ 8192 25609
= 25610 1
+ 7913 25595
+ 7871 25612
+ 8192 25608
+ 8078 25614
= 25615 8263
= 25614 1
+ 7913 25594
+ 7883 25618
+ 8192 25607
+ 8090 25620
= 25621 8371
= 25620 1
+ 7913 25593
+ 7883 25624
+ 8192 25606
+ 8090 25626
= 25627 8371
= 25626 1
+ 7913 25592
+ 7892 25630
+ 8192 25605
+ 8099 25632
= 25633 8459
= 25632 1
+ 7913 25591
+ 7900 25636
+ 8192 25604
+ 8105 25638
= 25639 8720
= 25638 1
+ 7913 25590
+ 7900 25642
+ 8192 25603
+ 8105 25644
= 25645 8720
= 25644 1
+ 7913 25589
+ 7906 25648
+ 8192 25602
+ 8111 25650
= 25651 9107
= 25650 1
+ 7913 25588
+ 7906 25654
+ 8192 25601
+ 8111 25656
= 25657 9107
= 25656 1
+ 7913 25587
+ 7906 25660
+ 8192 25600
+ 8111 25662
= 25663 9107
= 25662 1
+ 7913 25586
+ 7906 25666
+ 8192 25599
+ 8111 25668
= 25669 9107
= 25668 1
+ 7913 25585
+ 7912 25672
+ 8192 25598
+ 8117 25674
= 25675 9398
spec 25493 24069 25502
refl 25673
law 25678
subst 25676 25672 25399 25677 25679
spec 25493 25585 25502
subst 25671 25673 25400 25680 25681
refl 25667
law 25683
subst 25670 25666 25400 25682 25684
spec 25514 25586 25515
subst 25665 25667 25401 25685 25686
refl 25661
law 25688
subst 25664 25660 25401 25687 25689
spec 25514 25587 25515
subst 25659 25661 25402 25690 25691
refl 25655
law 25693
subst 25658 25654 25402 25692 25694
spec 25514 25588 25515
subst 25653 25655 25403 25695 25696
refl 25649
law 25698
subst 25652 25648 25403 25697 25699
spec 25514 25589 25515
subst 25647 25649 25404 25700 25701
refl 25643
law 25703
subst 25646 25642 25404 25702 25704
spec 25538 25590 25539
subst 25641 25643 25405 25705 25706
refl 25637
law 25708
subst 25640 25636 25405 25707 25709
spec 25538 25591 25539
subst 25635 25637 25406 25710 25711
refl 25631
law 25713
subst 25634 25630 25406 25712 25714
spec 25552 25592 25553
subst 25629 25631 25407 25715 25716
refl 25625
law 25718
subst 25628 25624 25407 25717 25719
spec 25561 25593 25562
subst 25623 25625 25408 25720 25721
refl 25619
law 25723
subst 25622 25618 25408 25722 25724
spec 25561 25594 25562
subst 25617 25619 25409 25725 25726
refl 25613
law 25728
subst 25616 25612 25409 25727 25729
spec 25575 25595 25576
subst 25611 25613 25410 25730 25731
+ 7923 25302
+ 7913 25733
+ 8193 25319
+ 8192 25735
= 25736 9477
= 25735 1
+ 7923 25301
+ 7871 25739
+ 8193 25318
+ 8078 25741
= 25742 8263
= 25741 1
+ 7923 25300
+ 7883 25745
+ 8193 25317
+ 8090 25747
= 25748 8371
= 25747 1
+ 7923 25299
+ 7883 25751
+ 8193 25316
+ 8090 25753
= 25754 8371
= 25753 1
+ 7923 25298
+ 7892 25757
+ 8193 25315
+ 8099 25759
= 25760 8459
= 25759 1
+ 7923 25297
+ 7900 25763
+ 8193 25314
+ 8105 25765
= 25766 8720
= 25765 1
+ 7923 25296
+ 7900 25769
+ 8193 25313
+ 8105 25771
= 25772 8720
= 25771 1
+ 7923 25295
+ 7906 25775
+ 8193 25312
+ 8111 25777
= 25778 9107
= 25777 1
+ 7923 25294
+ 7906 25781
+ 8193 25311
+ 8111 25783
= 25784 9107
= 25783 1
+ 7923 25293
+ 7906 25787
+ 8193 25310
+ 8111 25789
= 25790 9107
= 25789 1
+ 7923 25292
+ 7906 25793
+ 8193 25309
+ 8111 25795
= 25796 9107
= 25795 1
+ 7923 25291
+ 7912 25799
+ 8193 25308
+ 8117 25801
= 25802 9398
= 25801 1
+ 7923 25290
+ 7912 25805
+ 8193 25307
+ 8117 25807
= 25808 9398
= 25807 1
+ 7923 25289
+ 7916 25811
+ 8193 25306
+ 8120 25813
= 25814 9670
= 25813 1
+ 7923 25288
+ 7919 25817
+ 8193 25305
+ 8123 25819
= 25820 10080
= 25819 1
+ 7923 25287
+ 7919 25823
+ 8193 25304
+ 8123 25825
= 25826 10080
+ 8193 8214
+ 8126 11215
= 25828 25829
* 112 25494
+ 25831 8
+ 25831 1
+ 5 25833
= 25832 25834
all 25835
spec 34 7923 929
spec 25836 7922 25837
spec 25830 7929 25838
refl 25824
law 25840
subst 25827 25823 7931 25839 25841
+ 8193 10080
+ 8123 11215
= 25843 25844
spec 25836 7919 25837
spec 25845 25287 25846
subst 25822 25824 24067 25842 25847
refl 25818
law 25849
subst 25821 25817 24067 25848 25850
spec 25845 25288 25846
subst 25816 25818 24068 25851 25852
refl 25812
law 25854
subst 25815 25811 24068 25853 25855
+ 8193 9670
+ 8120 11215
= 25857 25858
spec 25836 7916 25837
spec 25859 25289 25860
subst 25810 25812 24069 25856 25861
refl 25806
law 25863
subst 25809 25805 24069 25862 25864
+ 8193 9398
+ 8117 11215
= 25866 25867
spec 25836 7912 25837
spec 25868 25290 25869
subst 25804 25806 25585 25865 25870
refl 25800
law 25872
subst 25803 25799 25585 25871 25873
spec 25868 25291 25869
subst 25798 25800 25586 25874 25875
refl 25794
law 25877
subst 25797 25793 25586 25876 25878
+ 8193 9107
+ 8111 11215
= 25880 25881
spec 25836 7906 25837
spec 25882 25292 25883
subst 25792 25794 25587 25879 25884
refl 25788
law 25886
subst 25791 25787 25587 25885 25887
spec 25882 25293 25883
subst 25786 25788 25588 25888 25889
refl 25782
law 25891
subst 25785 25781 25588 25890 25892
spec 25882 25294 25883
subst 25780 25782 25589 25893 25894
refl 25776
law 25896
subst 25779 25775 25589 25895 25897
spec 25882 25295 25883
subst 25774 25776 25590 25898 25899
refl 25770
law 25901
subst 25773 25769 25590 25900 25902
+ 8193 8720
+ 8105 11215
= 25904 25905
spec 25836 7900 25837
spec 25906 25296 25907
subst 25768 25770 25591 25903 25908
refl 25764
law 25910
subst 25767 25763 25591 25909 25911
spec 25906 25297 25907
subst 25762 25764 25592 25912 25913
refl 25758
law 25915
subst 25761 25757 25592 25914 25916
+ 8193 8459
+ 8099 11215
= 25918 25919
spec 25836 7892 25837
spec 25920 25298 25921
subst 25756 25758 25593 25917 25922
refl 25752
law 25924
subst 25755 25751 25593 25923 25925
+ 8193 8371
+ 8090 11215
= 25927 25928
spec 25836 7883 25837
spec 25929 25299 25930
subst 25750 25752 25594 25926 25931
refl 25746
law 25933
subst 25749 25745 25594 25932 25934
spec 25929 25300 25930
subst 25744 25746 25595 25935 25936
refl 25740
law 25938
subst 25743 25739 25595 25937 25939
+ 8193 8263
+ 8078 11215
= 25941 25942
spec 25836 7871 25837
spec 25943 25301 25944
subst 25738 25740 25596 25940 25945
refl 25734
law 25947
subst 25737 25733 25596 25946 25948
+ 11182 1
+ 8192 11215
= 25950 25951
+ 25495 5
+ 25953 1
= 25954 25496
all 25955
spec 23 7913 929
spec 25956 7923 25957
spec 25952 25302 25958
subst 25584 25734 25597 25949 25959
subst 25584 25597 25410 25732 25960
refl 25580
law 25962
subst 25583 25579 25410 25961 25963
+ 11183 1
+ 8192 25950
= 25965 25966
spec 25956 11178 25957
spec 25967 25302 25968
subst 25398 25580 25411 25964 25969
subst 25398 25411 25331 25578 25970
refl 25394
law 25972
subst 25397 25393 25331 25971 25973
+ 11184 1
+ 8191 25965
= 25975 25976
+ 25361 5
+ 25978 1
= 25979 25362
all 25980
spec 23 7894 929
spec 25981 11179 25982
spec 25977 25302 25983
subst 25327 25394 25332 25974 25984
subst 25327 25332 24084 25392 25985
refl 25323
law 25987
subst 25326 25322 24084 25986 25988
+ 25284 1
+ 51 25975
= 25990 25991
spec 4252 11180 4253
spec 25992 25302 25993
subst 25321 25323 24085 25989 25994
* 51 25281
* 7929 25281
+ 25996 25997
* 51 25284
* 8199 25284
+ 25999 26000
= 26001 1
+ 25281 25997
+ 25284 26000
= 26004 25990
= 26000 1
+ 7916 7924
+ 7900 26007
+ 7900 26008
+ 7871 26009
+ 7922 7928
+ 7919 26011
+ 7919 26012
+ 7912 26013
+ 7912 26014
+ 7906 26015
+ 7906 26016
+ 7906 26017
+ 7906 26018
+ 7892 26019
+ 7883 26020
+ 7883 26021
+ 26010 26022
+ 8120 8194
+ 8105 26024
+ 8105 26025
+ 8078 26026
+ 8126 8198
+ 8123 26028
+ 8123 26029
+ 8117 26030
+ 8117 26031
+ 8111 26032
+ 8111 26033
+ 8111 26034
+ 8111 26035
+ 8099 26036
+ 8090 26037
+ 8090 26038
+ 26027 26039
= 26040 1
+ 26009 26022
+ 7871 26042
+ 26026 26039
+ 8078 26044
= 26045 8263
= 26044 1
+ 7892 25297
+ 7883 26048
+ 7883 26049
+ 7900 26050
+ 8099 25314
+ 8090 26052
+ 8090 26053
+ 8105 26054
= 26055 1
+ 7900 26049
+ 7883 26057
+ 8105 26053
+ 8090 26059
= 26060 8371
= 26059 1
+ 7900 26048
+ 7883 26063
+ 8105 26052
+ 8090 26065
= 26066 8371
spec 13367 25297 13368
refl 26064
law 26069
subst 26067 26063 25299 26068 26070
spec 13399 26048 13400
subst 26062 26064 25300 26071 26072
refl 26058
law 26074
subst 26061 26057 25300 26073 26075
spec 13399 26049 13400
subst 26056 26058 25301 26076 26077
+ 26008 26022
+ 7900 26079
+ 26025 26039
+ 8105 26081
= 26082 8720
= 26081 1
+ 7892 25296
+ 7883 26085
+ 7883 26086
+ 7900 26087
+ 8099 25313
+ 8090 26089
+ 8090 26090
+ 8105 26091
= 26092 1
+ 7900 26086
+ 7883 26094
+ 8105 26090
+ 8090 26096
= 26097 8371
= 26096 1
+ 7900 26085
+ 7883 26100
+ 8105 26089
+ 8090 26102
= 26103 8371
spec 13367 25296 13368
refl 26101
law 26106
subst 26104 26100 26048 26105 26107
spec 13399 26085 13400
subst 26099 26101 26049 26108 26109
refl 26095
law 26111
subst 26098 26094 26049 26110 26112
spec 13399 26086 13400
subst 26093 26095 26050 26113 26114
+ 26007 26022
+ 7900 26116
+ 26024 26039
+ 8105 26118
= 26119 8720
= 26118 1
+ 7912 25289
+ 7912 26122
+ 7906 26123
+ 7906 26124
+ 7906 26125
+ 7906 26126
+ 7892 26127
+ 7883 26128
+ 7883 26129
+ 7916 26130
+ 8117 25306
+ 8117 26132
+ 8111 26133
+ 8111 26134
+ 8111 26135
+ 8111 26136
+ 8099 26137
+ 8090 26138
+ 8090 26139
+ 8120 26140
= 26141 1
+ 7916 26129
+ 7883 26143
+ 8120 26139
+ 8090 26145
= 26146 8371
= 26145 1
+ 7916 26128
+ 7883 26149
+ 8120 26138
+ 8090 26151
= 26152 8371
= 26151 1
+ 7916 26127
+ 7892 26155
+ 8120 26137
+ 8099 26157
= 26158 8459
= 26157 1
+ 7916 26126
+ 7906 26161
+ 8120 26136
+ 8111 26163
= 26164 9107
= 26163 1
+ 7916 26125
+ 7906 26167
+ 8120 26135
+ 8111 26169
= 26170 9107
= 26169 1
+ 7916 26124
+ 7906 26173
+ 8120 26134
+ 8111 26175
= 26176 9107
= 26175 1
+ 7916 26123
+ 7906 26179
+ 8120 26133
+ 8111 26181
= 26182 9107
= 26181 1
+ 7916 26122
+ 7912 26185
+ 8120 26132
+ 8117 26187
= 26188 9398
spec 16873 25289 16874
refl 26186
law 26191
subst 26189 26185 25291 26190 26192
spec 16873 26122 16874
subst 26184 26186 25292 26193 26194
refl 26180
law 26196
subst 26183 26179 25292 26195 26197
spec 16904 26123 16905
subst 26178 26180 25293 26198 26199
refl 26174
law 26201
subst 26177 26173 25293 26200 26202
spec 16904 26124 16905
subst 26172 26174 25294 26203 26204
refl 26168
law 26206
subst 26171 26167 25294 26205 26207
spec 16904 26125 16905
subst 26166 26168 25295 26208 26209
refl 26162
law 26211
subst 26165 26161 25295 26210 26212
spec 16904 26126 16905
subst 26160 26162 25296 26213 26214
refl 26156
law 26216
subst 26159 26155 25296 26215 26217
+ 8120 8459
+ 8099 9670
= 26219 26220
spec 9678 7892 9679
spec 26221 26127 26222
subst 26154 26156 26085 26218 26223
refl 26150
law 26225
subst 26153 26149 26085 26224 26226
+ 8120 8371
+ 8090 9670
= 26228 26229
spec 9678 7883 9679
spec 26230 26128 26231
subst 26148 26150 26086 26227 26232
refl 26144
law 26234
subst 26147 26143 26086 26233 26235
spec 26230 26129 26231
subst 26142 26144 26087 26236 26237
+ 7924 26022
+ 7916 26239
+ 8194 26039
+ 8120 26241
= 26242 9670
= 26241 1
+ 7924 26021
+ 7883 26245
+ 8194 26038
+ 8090 26247
= 26248 8371
= 26247 1
+ 7924 26020
+ 7883 26251
+ 8194 26037
+ 8090 26253
= 26254 8371
= 26253 1
+ 7924 26019
+ 7892 26257
+ 8194 26036
+ 8099 26259
= 26260 8459
= 26259 1
+ 7924 26018
+ 7906 26263
+ 8194 26035
+ 8111 26265
= 26266 9107
= 26265 1
+ 7924 26017
+ 7906 26269
+ 8194 26034
+ 8111 26271
= 26272 9107
= 26271 1
+ 7924 26016
+ 7906 26275
+ 8194 26033
+ 8111 26277
= 26278 9107
= 26277 1
+ 7924 26015
+ 7906 26281
+ 8194 26032
+ 8111 26283
= 26284 9107
= 26283 1
+ 7924 26014
+ 7912 26287
+ 8194 26031
+ 8117 26289
= 26290 9398
= 26289 1
+ 7924 26013
+ 7912 26293
+ 8194 26030
+ 8117 26295
= 26296 9398
= 26295 1
+ 7924 26012
+ 7919 26299
+ 8194 26029
+ 8123 26301
= 26302 10080
= 26301 1
+ 7924 26011
+ 7919 26305
+ 8194 26028
+ 8123 26307
= 26308 10080
+ 8194 8214
+ 8126 11217
= 26310 26311
spec 11226 7922 11227
spec 26312 7928 26313
refl 26306
law 26315
subst 26309 26305 25287 26314 26316
+ 8194 10080
+ 8123 11217
= 26318 26319
spec 11226 7919 11227
spec 26320 26011 26321
subst 26304 26306 25288 26317 26322
refl 26300
law 26324
subst 26303 26299 25288 26323 26325
spec 26320 26012 26321
subst 26298 26300 25289 26326 26327
refl 26294
law 26329
subst 26297 26293 25289 26328 26330
+ 8194 9398
+ 8117 11217
= 26332 26333
spec 11226 7912 11227
spec 26334 26013 26335
subst 26292 26294 26122 26331 26336
refl 26288
law 26338
subst 26291 26287 26122 26337 26339
spec 26334 26014 26335
subst 26286 26288 26123 26340 26341
refl 26282
law 26343
subst 26285 26281 26123 26342 26344
+ 8194 9107
+ 8111 11217
= 26346 26347
spec 11226 7906 11227
spec 26348 26015 26349
subst 26280 26282 26124 26345 26350
refl 26276
law 26352
subst 26279 26275 26124 26351 26353
spec 26348 26016 26349
subst 26274 26276 26125 26354 26355
refl 26270
law 26357
subst 26273 26269 26125 26356 26358
spec 26348 26017 26349
subst 26268 26270 26126 26359 26360
refl 26264
law 26362
subst 26267 26263 26126 26361 26363
spec 26348 26018 26349
subst 26262 26264 26127 26364 26365
refl 26258
law 26367
subst 26261 26257 26127 26366 26368
+ 8194 8459
+ 8099 11217
= 26370 26371
spec 11226 7892 11227
spec 26372 26019 26373
subst 26256 26258 26128 26369 26374
refl 26252
law 26376
subst 26255 26251 26128 26375 26377
+ 8194 8371
+ 8090 11217
= 26379 26380
spec 11226 7883 11227
spec 26381 26020 26382
subst 26250 26252 26129 26378 26383
refl 26246
law 26385
subst 26249 26245 26129 26384 26386
spec 26381 26021 26382
subst 26244 26246 26130 26387 26388
refl 26240
law 26390
subst 26243 26239 26130 26389 26391
+ 26024 1
+ 8120 11217
= 26393 26394
spec 10557 7924 10558
spec 26395 26022 26396
subst 26121 26240 26131 26392 26397
subst 26121 26131 26087 26238 26398
refl 26117
law 26400
subst 26120 26116 26087 26399 26401
+ 26025 1
+ 8105 26393
= 26403 26404
spec 10882 26007 10883
spec 26405 26022 26406
subst 26084 26117 26088 26402 26407
subst 26084 26088 26050 26115 26408
refl 26080
law 26410
subst 26083 26079 26050 26409 26411
+ 26026 1
+ 8105 26403
= 26413 26414
spec 10882 26008 10883
spec 26415 26022 26416
subst 26047 26080 26051 26412 26417
subst 26047 26051 25301 26078 26418
refl 26043
law 26420
subst 26046 26042 25301 26419 26421
+ 26027 1
+ 8078 26413
= 26423 26424
spec 11127 26009 11128
spec 26425 26022 26426
subst 26041 26043 25302 26422 26427
* 7924 25281
* 7928 25281
+ 26429 26430
* 8194 25284
* 8198 25284
+ 26432 26433
= 26434 1
+ 26010 26430
+ 26027 26433
= 26437 26423
= 26433 1
+ 7919 7925
+ 7906 26440
+ 7906 26441
+ 7883 26442
+ 7922 7927
+ 7919 26444
+ 7912 26445
+ 7912 26446
+ 7906 26447
+ 7906 26448
+ 7892 26449
+ 7883 26450
+ 26443 26451
+ 8123 8195
+ 8111 26453
+ 8111 26454
+ 8090 26455
+ 8126 8197
+ 8123 26457
+ 8117 26458
+ 8117 26459
+ 8111 26460
+ 8111 26461
+ 8099 26462
+ 8090 26463
+ 26456 26464
= 26465 1
+ 26442 26451
+ 7883 26467
+ 26455 26464
+ 8090 26469
= 26470 8371
= 26469 1
+ 7892 26018
+ 7883 26473
+ 7906 26474
+ 8099 26035
+ 8090 26476
+ 8111 26477
= 26478 1
+ 7906 26473
+ 7883 26480
+ 8111 26476
+ 8090 26482
= 26483 8371
spec 13830 26018 13831
refl 26481
law 26486
subst 26484 26480 26020 26485 26487
spec 13862 26473 13863
subst 26479 26481 26021 26488 26489
+ 26441 26451
+ 7906 26491
+ 26454 26464
+ 8111 26493
= 26494 9107
= 26493 1
+ 7892 26017
+ 7883 26497
+ 7906 26498
+ 8099 26034
+ 8090 26500
+ 8111 26501
= 26502 1
+ 7906 26497
+ 7883 26504
+ 8111 26500
+ 8090 26506
= 26507 8371
spec 13830 26017 13831
refl 26505
law 26510
subst 26508 26504 26473 26509 26511
spec 13862 26497 13863
subst 26503 26505 26474 26512 26513
+ 26440 26451
+ 7906 26515
+ 26453 26464
+ 8111 26517
= 26518 9107
= 26517 1
+ 7912 26012
+ 7912 26521
+ 7906 26522
+ 7906 26523
+ 7892 26524
+ 7883 26525
+ 7919 26526
+ 8117 26029
+ 8117 26528
+ 8111 26529
+ 8111 26530
+ 8099 26531
+ 8090 26532
+ 8123 26533
= 26534 1
+ 7919 26525
+ 7883 26536
+ 8123 26532
+ 8090 26538
= 26539 8371
= 26538 1
+ 7919 26524
+ 7892 26542
+ 8123 26531
+ 8099 26544
= 26545 8459
= 26544 1
+ 7919 26523
+ 7906 26548
+ 8123 26530
+ 8111 26550
= 26551 9107
= 26550 1
+ 7919 26522
+ 7906 26554
+ 8123 26529
+ 8111 26556
= 26557 9107
= 26556 1
+ 7919 26521
+ 7912 26560
+ 8123 26528
+ 8117 26562
= 26563 9398
spec 17135 26012 17136
refl 26561
law 26566
subst 26564 26560 26014 26565 26567
spec 17135 26521 17136
subst 26559 26561 26015 26568 26569
refl 26555
law 26571
subst 26558 26554 26015 26570 26572
spec 17167 26522 17168
subst 26553 26555 26016 26573 26574
refl 26549
law 26576
subst 26552 26548 26016 26575 26577
spec 17167 26523 17168
subst 26547 26549 26017 26578 26579
refl 26543
law 26581
subst 26546 26542 26017 26580 26582
+ 8123 8459
+ 8099 10080
= 26584 26585
spec 10088 7892 10089
spec 26586 26524 26587
subst 26541 26543 26497 26583 26588
refl 26537
law 26590
subst 26540 26536 26497 26589 26591
+ 8123 8371
+ 8090 10080
= 26593 26594
spec 10088 7883 10089
spec 26595 26525 26596
subst 26535 26537 26498 26592 26597
+ 7925 26451
+ 7919 26599
+ 8195 26464
+ 8123 26601
= 26602 10080
= 26601 1
+ 7925 26450
+ 7883 26605
+ 8195 26463
+ 8090 26607
= 26608 8371
= 26607 1
+ 7925 26449
+ 7892 26611
+ 8195 26462
+ 8099 26613
= 26614 8459
= 26613 1
+ 7925 26448
+ 7906 26617
+ 8195 26461
+ 8111 26619
= 26620 9107
= 26619 1
+ 7925 26447
+ 7906 26623
+ 8195 26460
+ 8111 26625
= 26626 9107
= 26625 1
+ 7925 26446
+ 7912 26629
+ 8195 26459
+ 8117 26631
= 26632 9398
= 26631 1
+ 7925 26445
+ 7912 26635
+ 8195 26458
+ 8117 26637
= 26638 9398
= 26637 1
+ 7925 26444
+ 7919 26641
+ 8195 26457
+ 8123 26643
= 26644 10080
+ 8195 8214
+ 8126 11288
= 26646 26647
spec 11297 7922 11298
spec 26648 7927 26649
refl 26642
law 26651
subst 26645 26641 26011 26650 26652
+ 8195 10080
+ 8123 11288
= 26654 26655
spec 11297 7919 11298
spec 26656 26444 26657
subst 26640 26642 26012 26653 26658
refl 26636
law 26660
subst 26639 26635 26012 26659 26661
+ 8195 9398
+ 8117 11288
= 26663 26664
spec 11297 7912 11298
spec 26665 26445 26666
subst 26634 26636 26521 26662 26667
refl 26630
law 26669
subst 26633 26629 26521 26668 26670
spec 26665 26446 26666
subst 26628 26630 26522 26671 26672
refl 26624
law 26674
subst 26627 26623 26522 26673 26675
+ 8195 9107
+ 8111 11288
= 26677 26678
spec 11297 7906 11298
spec 26679 26447 26680
subst 26622 26624 26523 26676 26681
refl 26618
law 26683
subst 26621 26617 26523 26682 26684
spec 26679 26448 26680
subst 26616 26618 26524 26685 26686
refl 26612
law 26688
subst 26615 26611 26524 26687 26689
+ 8195 8459
+ 8099 11288
= 26691 26692
spec 11297 7892 11298
spec 26693 26449 26694
subst 26610 26612 26525 26690 26695
refl 26606
law 26697
subst 26609 26605 26525 26696 26698
+ 8195 8371
+ 8090 11288
= 26700 26701
spec 11297 7883 11298
spec 26702 26450 26703
subst 26604 26606 26526 26699 26704
refl 26600
law 26706
subst 26603 26599 26526 26705 26707
+ 26453 1
= 26709 26655
spec 10462 7925 10463
spec 26710 26451 26711
subst 26520 26600 26527 26708 26712
subst 26520 26527 26498 26598 26713
refl 26516
law 26715
subst 26519 26515 26498 26714 26716
+ 26454 1
+ 8111 26709
= 26718 26719
spec 10707 26440 10708
spec 26720 26451 26721
subst 26496 26516 26499 26717 26722
subst 26496 26499 26474 26514 26723
refl 26492
law 26725
subst 26495 26491 26474 26724 26726
+ 26455 1
+ 8111 26718
= 26728 26729
spec 10707 26441 10708
spec 26730 26451 26731
subst 26472 26492 26475 26727 26732
subst 26472 26475 26021 26490 26733
refl 26468
law 26735
subst 26471 26467 26021 26734 26736
+ 26456 1
+ 8090 26728
= 26738 26739
spec 11032 26442 11033
spec 26740 26451 26741
subst 26466 26468 26022 26737 26742
* 7925 25281
* 7927 25281
+ 26744 26745
* 8195 25284
* 8197 25284
+ 26747 26748
= 26749 1
+ 26443 26745
+ 26456 26748
= 26752 26738
= 26748 1
+ 7922 7926
+ 7912 26755
+ 7912 26756
+ 7892 26757
+ 26443 26758
+ 8126 8196
+ 8117 26760
+ 8117 26761
+ 8099 26762
+ 26456 26763
= 26764 1
+ 26442 26758
+ 7883 26766
+ 26455 26763
+ 8090 26768
= 26769 8371
= 26768 1
+ 7892 26448
+ 7906 26772
spec 13830 26448 13831
+ 26441 26758
+ 7906 26775
+ 26454 26763
+ 8111 26777
= 26778 9107
= 26777 1
+ 7892 26447
+ 7906 26781
spec 13830 26447 13831
+ 26440 26758
+ 7906 26784
+ 26453 26763
+ 8111 26786
= 26787 9107
= 26786 1
+ 7912 26444
+ 7912 26790
+ 7892 26791
+ 7919 26792
+ 8117 26457
+ 8117 26794
+ 8099 26795
+ 8123 26796
= 26797 1
+ 7919 26791
+ 7892 26799
+ 8123 26795
+ 8099 26801
= 26802 8459
= 26801 1
+ 7919 26790
+ 7912 26805
+ 8123 26794
+ 8117 26807
= 26808 9398
spec 17135 26444 17136
refl 26806
law 26811
subst 26809 26805 26446 26810 26812
spec 17135 26790 17136
subst 26804 26806 26447 26813 26814
refl 26800
law 26816
subst 26803 26799 26447 26815 26817
spec 26586 26791 26587
subst 26798 26800 26781 26818 26819
+ 7925 26758
+ 7919 26821
+ 8195 26763
+ 8123 26823
= 26824 10080
= 26823 1
+ 7925 26757
+ 7892 26827
+ 8195 26762
+ 8099 26829
= 26830 8459
= 26829 1
+ 7925 26756
+ 7912 26833
+ 8195 26761
+ 8117 26835
= 26836 9398
= 26835 1
+ 7925 26755
+ 7912 26839
+ 8195 26760
+ 8117 26841
= 26842 9398
spec 26648 7926 26649
refl 26840
law 26845
subst 26843 26839 26444 26844 26846
spec 26665 26755 26666
subst 26838 26840 26790 26847 26848
refl 26834
law 26850
subst 26837 26833 26790 26849 26851
spec 26665 26756 26666
subst 26832 26834 26791 26852 26853
refl 26828
law 26855
subst 26831 26827 26791 26854 26856
spec 26693 26757 26694
subst 26826 26828 26792 26857 26858
refl 26822
law 26860
subst 26825 26821 26792 26859 26861
spec 26710 26758 26711
subst 26789 26822 26793 26862 26863
subst 26789 26793 26781 26820 26864
refl 26785
law 26866
subst 26788 26784 26781 26865 26867
spec 26720 26758 26721
subst 26780 26785 26782 26868 26869
subst 26780 26782 26772 26783 26870
refl 26776
law 26872
subst 26779 26775 26772 26871 26873
spec 26730 26758 26731
subst 26771 26776 26773 26874 26875
subst 26771 26773 26450 26774 26876
refl 26767
law 26878
subst 26770 26766 26450 26877 26879
spec 26740 26758 26741
subst 26765 26767 26451 26880 26881
* 7926 25281
+ 26744 26883
* 8196 25284
+ 26747 26885
= 26886 1
+ 26443 26883
+ 26456 26885
= 26889 26738
= 26885 1
+ 7912 7922
+ 7912 26892
+ 7892 26893
+ 7926 26894
+ 8117 8126
+ 8117 26896
+ 8099 26897
+ 8196 26898
= 26899 1
+ 7926 26893
+ 7892 26901
+ 8196 26897
+ 8099 26903
= 26904 8459
= 26903 1
+ 7926 26892
+ 7912 26907
+ 8196 26896
+ 8117 26909
= 26910 9398
= 26909 1
+ 7926 7922
+ 7912 26913
+ 8196 8126
+ 8117 26915
= 26916 9398
spec 11399 7922 11400
refl 26914
law 26919
subst 26917 26913 26755 26918 26920
+ 8196 9398
+ 8117 11397
= 26922 26923
spec 11413 7912 11414
spec 26924 7922 26925
subst 26912 26914 26756 26921 26926
refl 26908
law 26928
subst 26911 26907 26756 26927 26929
spec 26924 26892 26925
subst 26906 26908 26757 26930 26931
refl 26902
law 26933
subst 26905 26901 26757 26932 26934
+ 8196 8459
+ 8099 11397
= 26936 26937
spec 11413 7892 11414
spec 26938 26893 26939
subst 26900 26902 26758 26935 26940
* 7926 51
* 7926 11180
+ 26942 26943
* 8196 51
* 8196 11184
+ 26945 26946
= 26947 1
+ 7926 26943
+ 8196 26946
= 26950 11397
= 26946 1
* 7926 7894
* 7926 11179
+ 26953 26954
* 8196 8191
* 8196 11183
+ 26956 26957
= 26958 1
+ 7892 26954
+ 8099 26957
= 26961 8459
= 26957 1
* 7926 7913
* 7926 11178
+ 26964 26965
* 8196 8192
* 8196 11182
+ 26967 26968
= 26969 1
+ 7912 26965
+ 8117 26968
= 26972 9398
= 26968 1
* 7926 7923
+ 26964 26975
* 8196 8193
+ 26967 26977
= 26978 1
+ 7912 26975
+ 8117 26977
= 26981 9398
= 26977 1
* 5 17802
* 218 26984
* 17 17804
* 236 26986
= 26987 1
* 5 17803
* 17 17805
= 26990 70
refl 26989
law 26992
subst 26991 17803 7911 17829 26993
* 696 17802
spec 17810 17802 17811
* 281 17802
* 301 17804
* 1 17804
= 26998 26999
refl 26997
law 27001
subst 27000 281 696 17817 27002
= 1 26998
spec 17824 17802 17825
subst 27004 26997 26985 27005 27002
subst 26988 26997 26995 27003 27006
subst 26988 26995 26989 26996 27007
subst 26988 26989 7922 26994 27008
* 957 7923
* 218 27010
* 998 8193
* 236 27012
= 27013 2568
= 27012 1
* 5 1693
* 5 27016
* 218 27017
* 17 1783
* 17 27019
* 236 27020
= 27021 1
* 218 27016
* 5 27023
* 236 27019
* 17 27025
= 27026 70
= 27025 1
* 696 1693
spec 17810 1693 17811
* 281 1693
* 301 1783
= 27032 18031
refl 27031
law 27034
subst 27033 281 696 17817 27035
= 1 27032
spec 17824 1693 17825
subst 27037 27031 27023 27038 27035
subst 27028 27031 27029 27036 27039
subst 27028 27029 17802 27030 27040
refl 27024
law 27042
subst 27027 27023 17802 27041 27043
* 696 27016
spec 17810 27016 17811
* 281 27016
* 301 27019
* 1 27019
= 27048 27049
refl 27047
law 27051
subst 27050 281 696 17817 27052
= 1 27048
spec 17824 27016 17825
subst 27054 27047 27018 27055 27052
subst 27022 27047 27045 27053 27056
subst 27022 27045 27024 27046 27057
subst 27022 27024 26984 27044 27058
* 453 7923
* 218 27060
* 597 8193
* 236 27062
= 27063 2568
= 27062 1
* 453 2405
* 5 27066
* 597 2407
* 17 27068
= 27069 70
= 27068 1
* 2405 453
spec 2410 453 2416
* 2418 453
* 2420 597
= 27075 2398
refl 27074
law 27077
subst 27076 2418 2405 2423 27078
= 1 27075
spec 2430 453 2437
subst 27080 27074 27066 27081 27078
subst 27071 27074 27072 27079 27082
subst 27071 27072 27016 27073 27083
refl 27067
law 27085
subst 27070 27066 27016 27084 27086
* 2405 2405
spec 2410 2405 2416
* 2418 2405
* 2420 2407
* 1 2407
= 27091 27092
refl 27090
law 27094
subst 27093 2418 2405 2423 27095
= 1 27091
spec 2430 2405 2437
subst 27097 27090 27060 27098 27095
subst 27065 27090 27088 27096 27099
subst 27065 27088 27067 27089 27100
subst 27065 27067 27017 27087 27101
refl 27061
law 27103
subst 27064 27060 27017 27102 27104
spec 11689 7923 11695
subst 27015 27061 27018 27105 27106
subst 27015 27018 26984 27059 27107
refl 27011
law 27109
subst 27014 27010 26984 27108 27110
* 8196 1
* 236 11687
= 27112 27113
spec 11693 957 11694
spec 27114 7923 27115
subst 26983 27011 26985 27111 27116
subst 26983 26985 7922 27009 27117
refl 26980
law 27119
subst 26982 26975 7922 27118 27120
+ 1 26977
= 26978 27122
= 26967 1
* 1 17802
* 218 27125
* 5 17804
* 236 27127
= 27128 1
* 1 17803
* 5 17805
= 27131 59
refl 27130
law 27133
subst 27132 17803 7911 17829 27134
* 989 17802
spec 18296 17802 18297
* 288 17802
* 3111 17804
= 27139 26999
refl 27138
law 27141
subst 27140 288 989 18302 27142
= 1 27139
spec 4308 17802 18307
subst 27144 27138 27126 27145 27142
subst 27129 27138 27136 27143 27146
subst 27129 27136 27130 27137 27147
subst 27129 27130 7912 27135 27148
* 957 7913
* 218 27150
* 998 8192
* 236 27152
= 27153 2568
= 27152 1
* 1 27016
* 218 27156
* 5 27019
* 236 27158
= 27159 1
* 1 27023
* 5 27025
= 27162 59
refl 27161
law 27164
subst 27163 27023 17802 27041 27165
* 989 27016
spec 18296 27016 18297
* 288 27016
* 3111 27019
= 27170 27049
refl 27169
law 27172
subst 27171 288 989 18302 27173
= 1 27170
spec 4308 27016 18307
subst 27175 27169 27157 27176 27173
subst 27160 27169 27167 27174 27177
subst 27160 27167 27161 27168 27178
subst 27160 27161 27125 27166 27179
* 453 7913
* 218 27181
* 597 8192
* 236 27183
= 27184 2568
= 27183 1
* 1 27066
* 5 27068
= 27188 59
refl 27187
law 27190
subst 27189 27066 27016 27084 27191
* 7893 2405
spec 11548 2405 11549
* 3206 2405
* 11552 2407
= 27196 27092
refl 27195
law 27198
subst 27197 3206 7893 11555 27199
= 1 27196
spec 11562 2405 11563
subst 27201 27195 27181 27202 27199
subst 27186 27195 27193 27200 27203
subst 27186 27193 27187 27194 27204
subst 27186 27187 27156 27192 27205
refl 27182
law 27207
subst 27185 27181 27156 27206 27208
spec 11689 7913 11695
subst 27155 27182 27157 27209 27210
subst 27155 27157 27125 27180 27211
refl 27151
law 27213
subst 27154 27150 27125 27212 27214
spec 27114 7913 27115
subst 27124 27151 27126 27215 27216
subst 27124 27126 7912 27149 27217
refl 26976
law 27219
subst 27123 26964 7912 27218 27220
subst 26979 26980 26892 27121 27221
* 8196 9477
+ 26967 27112
= 27223 27224
* 11408 8
* 11408 5
* 11408 1
+ 27227 27228
= 27226 27229
all 27230
spec 74 7926 929
spec 27231 7913 27232
spec 27225 7923 27233
subst 26974 26976 26892 27222 27234
refl 26971
law 27236
subst 26973 26965 26892 27235 27237
+ 1 26968
= 26969 27239
refl 26966
law 27241
subst 27240 26964 7912 27218 27242
subst 26970 26971 26893 27238 27243
spec 27225 11178 27233
subst 26963 26966 26893 27244 27245
refl 26960
law 27247
subst 26962 26954 26893 27246 27248
+ 1 26957
= 26958 27250
= 26956 1
* 1 18288
* 218 27253
* 5 18290
* 236 27255
= 27256 1
* 1 18289
* 5 18291
= 27259 59
refl 27258
law 27261
subst 27260 18289 7891 18311 27262
* 989 18288
spec 18296 18288 18297
* 288 18288
* 3111 18290
* 1 18290
= 27267 27268
refl 27266
law 27270
subst 27269 288 989 18302 27271
= 1 27267
spec 4308 18288 18307
subst 27273 27266 27254 27274 27271
subst 27257 27266 27264 27272 27275
subst 27257 27264 27258 27265 27276
subst 27257 27258 7892 27263 27277
* 957 7894
* 218 27279
* 998 8191
* 236 27281
= 27282 2568
= 27281 1
* 1 19051
* 218 27285
* 5 1783
* 5 27287
* 236 27288
= 27289 1
* 218 19051
* 1 27291
* 236 27287
* 5 27293
= 27294 59
= 27293 1
* 989 1693
spec 18296 1693 18297
* 288 1693
* 3111 1783
= 27300 18031
refl 27299
law 27302
subst 27301 288 989 18302 27303
= 1 27300
spec 4308 1693 18307
subst 27305 27299 27291 27306 27303
subst 27296 27299 27297 27304 27307
subst 27296 27297 18288 27298 27308
refl 27292
law 27310
subst 27295 27291 18288 27309 27311
* 989 19051
spec 18296 19051 18297
* 288 19051
* 3111 27287
* 1 27287
= 27316 27317
refl 27315
law 27319
subst 27318 288 989 18302 27320
= 1 27316
spec 4308 19051 18307
subst 27322 27315 27286 27323 27320
subst 27290 27315 27313 27321 27324
subst 27290 27313 27292 27314 27325
subst 27290 27292 27253 27312 27326
* 453 7894
* 218 27328
* 597 8191
* 236 27330
= 27331 2568
= 27330 1
* 453 7893
* 1 27334
* 597 8190
* 5 27336
= 27337 59
= 27336 1
* 7893 453
spec 11548 453 11549
* 3206 453
* 11552 597
= 27343 2398
refl 27342
law 27345
subst 27344 3206 7893 11555 27346
= 1 27343
spec 11562 453 11563
subst 27348 27342 27334 27349 27346
subst 27339 27342 27340 27347 27350
subst 27339 27340 19051 27341 27351
refl 27335
law 27353
subst 27338 27334 19051 27352 27354
* 7893 7893
spec 11548 7893 11549
* 3206 7893
* 11552 8190
* 1 8190
= 27359 27360
refl 27358
law 27362
subst 27361 3206 7893 11555 27363
= 1 27359
spec 11562 7893 11563
subst 27365 27358 27328 27366 27363
subst 27333 27358 27356 27364 27367
subst 27333 27356 27335 27357 27368
subst 27333 27335 27285 27355 27369
refl 27329
law 27371
subst 27332 27328 27285 27370 27372
spec 11689 7894 11695
subst 27284 27329 27286 27373 27374
subst 27284 27286 27253 27327 27375
refl 27280
law 27377
subst 27283 27279 27253 27376 27378
spec 27114 7894 27115
subst 27252 27280 27254 27379 27380
subst 27252 27254 7892 27278 27381
refl 26955
law 27383
subst 27251 26953 7892 27382 27384
subst 26959 26960 26894 27249 27385
* 8196 8540
+ 26956 27112
= 27387 27388
spec 27231 7894 27232
spec 27389 11179 27390
subst 26952 26955 26894 27386 27391
refl 26949
law 27393
subst 26951 26943 26894 27392 27394
+ 1 26946
= 26947 27396
spec 53 7926 929
refl 26944
law 27399
subst 27397 26942 7926 27398 27400
subst 26948 26949 26895 27395 27401
* 8196 392
+ 26945 27112
= 27403 27404
spec 27231 51 27232
spec 27405 11180 27406
subst 26891 26944 26895 27402 27407
subst 26891 26895 26758 26941 27408
refl 26888
law 27410
subst 26890 26883 26758 27409 27411
+ 1 26885
= 26886 27413
= 26747 1
+ 7906 7919
+ 7906 27416
+ 7883 27417
+ 7925 27418
+ 8111 8123
+ 8111 27420
+ 8090 27421
+ 8195 27422
= 27423 1
+ 7925 27417
+ 7883 27425
+ 8195 27421
+ 8090 27427
= 27428 8371
= 27427 1
+ 7925 27416
+ 7906 27431
+ 8195 27420
+ 8111 27433
= 27434 9107
= 27433 1
+ 7925 7919
+ 7906 27437
+ 8195 8123
+ 8111 27439
= 27440 9107
+ 1 8195
= 11288 27442
spec 15 7925 929
spec 27443 7919 27444
refl 27438
law 27446
subst 27441 27437 26440 27445 27447
spec 26679 7919 26680
subst 27436 27438 26441 27448 27449
refl 27432
law 27451
subst 27435 27431 26441 27450 27452
spec 26679 27416 26680
subst 27430 27432 26442 27453 27454
refl 27426
law 27456
subst 27429 27425 26442 27455 27457
spec 26702 27417 26703
subst 27424 27426 26443 27458 27459
* 7925 51
* 7925 11180
+ 27461 27462
* 8195 51
* 8195 11184
+ 27464 27465
= 27466 1
+ 7925 27462
+ 8195 27465
= 27469 11288
= 27465 1
* 7925 7894
* 7925 11179
+ 27472 27473
* 8195 8191
* 8195 11183
+ 27475 27476
= 27477 1
+ 7883 27473
+ 8090 27476
= 27480 8371
= 27476 1
* 7925 7913
* 7925 11178
+ 27483 27484
* 8195 8192
* 8195 11182
+ 27486 27487
= 27488 1
+ 7906 27484
+ 8111 27487
= 27491 9107
= 27487 1
* 7925 7923
+ 27483 27494
* 8195 8193
+ 27486 27496
= 27497 1
+ 7906 27494
+ 8111 27496
= 27500 9107
= 27496 1
* 127 26984
* 218 26986
= 27504 1
* 5 19567
* 17 19568
= 27507 70
refl 27506
law 27509
subst 27508 19567 7905 19591 27510
* 776 17802
spec 19573 17802 19574
* 287 17802
* 5324 17804
= 27515 26999
refl 27514
law 27517
subst 27516 287 776 19579 27518
= 1 27515
spec 19586 17802 19587
subst 27520 27514 27503 27521 27518
subst 27505 27514 27512 27519 27522
subst 27505 27512 27506 27513 27523
subst 27505 27506 7919 27511 27524
* 127 27010
* 218 27012
= 27527 288
refl 27526
law 27529
subst 27528 27010 26984 27108 27530
* 8195 1
* 218 11687
= 27532 27533
spec 4309 957 4310
spec 27534 7923 27535
subst 27502 27526 27503 27531 27536
subst 27502 27503 7919 27525 27537
refl 27499
law 27539
subst 27501 27494 7919 27538 27540
+ 1 27496
= 27497 27542
= 27486 1
* 127 27125
* 218 27127
= 27546 1
* 1 19567
* 5 19568
= 27549 59
refl 27548
law 27551
subst 27550 19567 7905 19591 27552
* 992 17802
spec 4292 17802 4294
* 282 17802
* 281 17804
= 27557 26999
refl 27556
law 27559
subst 27558 282 992 4285 27560
= 1 27557
spec 4305 17802 4311
subst 27562 27556 27545 27563 27560
subst 27547 27556 27554 27561 27564
subst 27547 27554 27548 27555 27565
subst 27547 27548 7906 27553 27566
* 127 27150
* 218 27152
= 27569 288
refl 27568
law 27571
subst 27570 27150 27125 27212 27572
spec 27534 7913 27535
subst 27544 27568 27545 27573 27574
subst 27544 27545 7906 27567 27575
refl 27495
law 27577
subst 27543 27483 7906 27576 27578
subst 27498 27499 27416 27541 27579
* 8195 9477
+ 27486 27532
= 27581 27582
* 11292 8
* 11292 5
* 11292 1
+ 27585 27586
= 27584 27587
all 27588
spec 74 7925 929
spec 27589 7913 27590
spec 27583 7923 27591
subst 27493 27495 27416 27580 27592
refl 27490
law 27594
subst 27492 27484 27416 27593 27595
+ 1 27487
= 27488 27597
refl 27485
law 27599
subst 27598 27483 7906 27576 27600
subst 27489 27490 27417 27596 27601
spec 27583 11178 27591
subst 27482 27485 27417 27602 27603
refl 27479
law 27605
subst 27481 27473 27417 27604 27606
+ 1 27476
= 27477 27608
= 27475 1
* 127 27253
* 218 27255
= 27612 1
* 1 19786
* 5 19787
= 27615 59
refl 27614
law 27617
subst 27616 19786 7882 19801 27618
* 992 18288
spec 4292 18288 4294
* 282 18288
* 281 18290
= 27623 27268
refl 27622
law 27625
subst 27624 282 992 4285 27626
= 1 27623
spec 4305 18288 4311
subst 27628 27622 27611 27629 27626
subst 27613 27622 27620 27627 27630
subst 27613 27620 27614 27621 27631
subst 27613 27614 7883 27619 27632
* 127 27279
* 218 27281
= 27635 288
refl 27634
law 27637
subst 27636 27279 27253 27376 27638
spec 27534 7894 27535
subst 27610 27634 27611 27639 27640
subst 27610 27611 7883 27633 27641
refl 27474
law 27643
subst 27609 27472 7883 27642 27644
subst 27478 27479 27418 27607 27645
* 8195 8540
+ 27475 27532
= 27647 27648
spec 27589 7894 27590
spec 27649 11179 27650
subst 27471 27474 27418 27646 27651
refl 27468
law 27653
subst 27470 27462 27418 27652 27654
+ 1 27465
= 27466 27656
spec 53 7925 929
refl 27463
law 27659
subst 27657 27461 7925 27658 27660
subst 27467 27468 27419 27655 27661
* 8195 392
+ 27464 27532
= 27663 27664
spec 27589 51 27590
spec 27665 11180 27666
subst 27415 27463 27419 27662 27667
subst 27415 27419 26443 27460 27668
refl 26884
law 27670
subst 27414 26744 26443 27669 27671
subst 26887 26888 26759 27412 27672
* 8197 1
+ 27532 27112
= 27674 27675
* 11438 1
+ 27586 59
= 27677 27678
all 27679
spec 80 7925 929
spec 27680 7926 27681
spec 27676 25281 27682
subst 26754 26884 26759 27673 27683
subst 26754 26759 26451 26882 27684
refl 26751
law 27686
subst 26753 26745 26451 27685 27687
+ 1 26748
= 26749 27689
refl 26746
law 27691
subst 27690 26744 26443 27669 27692
subst 26750 26751 26452 27688 27693
* 8198 1
+ 27532 27674
= 27695 27696
spec 27680 7927 27681
spec 27697 25281 27698
subst 26439 26746 26452 27694 27699
subst 26439 26452 26022 26743 27700
refl 26436
law 27702
subst 26438 26430 26022 27701 27703
+ 1 26433
= 26434 27705
= 26432 1
+ 7900 7916
+ 7900 27708
+ 7871 27709
+ 7924 27710
+ 8105 8120
+ 8105 27712
+ 8078 27713
+ 8194 27714
= 27715 1
+ 7924 27709
+ 7871 27717
+ 8194 27713
+ 8078 27719
= 27720 8263
= 27719 1
+ 7924 27708
+ 7900 27723
+ 8194 27712
+ 8105 27725
= 27726 8720
= 27725 1
+ 7924 7916
+ 7900 27729
+ 8194 8120
+ 8105 27731
= 27732 8720
+ 1 8194
= 11217 27734
spec 15 7924 929
spec 27735 7916 27736
refl 27730
law 27738
subst 27733 27729 26007 27737 27739
+ 8194 8720
+ 8105 11217
= 27741 27742
spec 11226 7900 11227
spec 27743 7916 27744
subst 27728 27730 26008 27740 27745
refl 27724
law 27747
subst 27727 27723 26008 27746 27748
spec 27743 27708 27744
subst 27722 27724 26009 27749 27750
refl 27718
law 27752
subst 27721 27717 26009 27751 27753
+ 8194 8263
+ 8078 11217
= 27755 27756
spec 11226 7871 11227
spec 27757 27709 27758
subst 27716 27718 26010 27754 27759
* 7924 51
* 7924 11180
+ 27761 27762
* 8194 51
* 8194 11184
+ 27764 27765
= 27766 1
+ 7924 27762
+ 8194 27765
= 27769 11217
= 27765 1
* 7924 7894
* 7924 11179
+ 27772 27773
* 8194 8191
* 8194 11183
+ 27775 27776
= 27777 1
+ 7871 27773
+ 8078 27776
= 27780 8263
= 27776 1
* 7924 7913
* 7924 11178
+ 27783 27784
* 8194 8192
* 8194 11182
+ 27786 27787
= 27788 1
+ 7900 27784
+ 8105 27787
= 27791 8720
= 27787 1
* 7924 7923
+ 27783 27794
* 8194 8193
+ 27786 27796
= 27797 1
+ 7900 27794
+ 8105 27796
= 27800 8720
= 27796 1
* 5 18012
* 127 27803
* 17 18014
* 218 27805
= 27806 1
* 5 19682
* 17 19683
= 27809 70
refl 27808
law 27811
subst 27810 19682 7899 19697 27812
* 776 18012
spec 19573 18012 19574
* 287 18012
* 5324 18014
* 1 18014
= 27817 27818
refl 27816
law 27820
subst 27819 287 776 19579 27821
= 1 27817
spec 19586 18012 19587
subst 27823 27816 27804 27824 27821
subst 27807 27816 27814 27822 27825
subst 27807 27814 27808 27815 27826
subst 27807 27808 7916 27813 27827
* 6938 7923
* 127 27829
* 6964 8193
* 218 27831
= 27832 288
= 27831 1
* 127 27017
* 218 27020
= 27836 1
* 127 27016
* 5 27838
* 218 27019
* 17 27840
= 27841 70
= 27840 1
* 776 1693
spec 19573 1693 19574
* 287 1693
* 5324 1783
= 27847 18031
refl 27846
law 27849
subst 27848 287 776 19579 27850
= 1 27847
spec 19586 1693 19587
subst 27852 27846 27838 27853 27850
subst 27843 27846 27844 27851 27854
subst 27843 27844 18012 27845 27855
refl 27839
law 27857
subst 27842 27838 18012 27856 27858
* 776 27016
spec 19573 27016 19574
* 287 27016
* 5324 27019
= 27863 27049
refl 27862
law 27865
subst 27864 287 776 19579 27866
= 1 27863
spec 19586 27016 19587
subst 27868 27862 27835 27869 27866
subst 27837 27862 27860 27867 27870
subst 27837 27860 27839 27861 27871
subst 27837 27839 27803 27859 27872
* 127 27060
* 218 27062
= 27875 288
refl 27874
law 27877
subst 27876 27060 27017 27102 27878
spec 11728 7923 11729
subst 27834 27874 27835 27879 27880
subst 27834 27835 27803 27873 27881
refl 27830
law 27883
subst 27833 27829 27803 27882 27884
* 8194 1
* 218 11726
= 27886 27887
spec 4309 6938 4310
spec 27888 7923 27889
subst 27802 27830 27804 27885 27890
subst 27802 27804 7916 27828 27891
refl 27799
law 27893
subst 27801 27794 7916 27892 27894
+ 1 27796
= 27797 27896
= 27786 1
* 1 18012
* 127 27899
* 5 18014
* 218 27901
= 27902 1
* 1 19682
* 5 19683
= 27905 59
refl 27904
law 27907
subst 27906 19682 7899 19697 27908
* 992 18012
spec 4292 18012 4294
* 282 18012
* 281 18014
= 27913 27818
refl 27912
law 27915
subst 27914 282 992 4285 27916
= 1 27913
spec 4305 18012 4311
subst 27918 27912 27900 27919 27916
subst 27903 27912 27910 27917 27920
subst 27903 27910 27904 27911 27921
subst 27903 27904 7900 27909 27922
* 6938 7913
* 127 27924
* 6964 8192
* 218 27926
= 27927 288
= 27926 1
* 127 27156
* 218 27158
= 27931 1
* 1 27838
* 5 27840
= 27934 59
refl 27933
law 27936
subst 27935 27838 18012 27856 27937
* 992 27016
spec 4292 27016 4294
* 282 27016
* 281 27019
= 27942 27049
refl 27941
law 27944
subst 27943 282 992 4285 27945
= 1 27942
spec 4305 27016 4311
subst 27947 27941 27930 27948 27945
subst 27932 27941 27939 27946 27949
subst 27932 27939 27933 27940 27950
subst 27932 27933 27899 27938 27951
* 127 27181
* 218 27183
= 27954 288
refl 27953
law 27956
subst 27955 27181 27156 27206 27957
spec 11728 7913 11729
subst 27929 27953 27930 27958 27959
subst 27929 27930 27899 27952 27960
refl 27925
law 27962
subst 27928 27924 27899 27961 27963
spec 27888 7913 27889
subst 27898 27925 27900 27964 27965
subst 27898 27900 7900 27923 27966
refl 27795
law 27968
subst 27897 27783 7900 27967 27969
subst 27798 27799 27708 27895 27970
* 8194 9477
+ 27786 27886
= 27972 27973
* 11221 8
* 11221 5
* 11221 1
+ 27976 27977
= 27975 27978
all 27979
spec 74 7924 929
spec 27980 7913 27981
spec 27974 7923 27982
subst 27793 27795 27708 27971 27983
refl 27790
law 27985
subst 27792 27784 27708 27984 27986
+ 1 27787
= 27788 27988
refl 27785
law 27990
subst 27989 27783 7900 27967 27991
subst 27789 27790 27709 27987 27992
spec 27974 11178 27982
subst 27782 27785 27709 27993 27994
refl 27779
law 27996
subst 27781 27773 27709 27995 27997
+ 1 27776
= 27777 27999
= 27775 1
* 1 18486
* 127 28002
* 5 18488
* 218 28004
= 28005 1
* 1 19909
* 5 19910
= 28008 59
refl 28007
law 28010
subst 28009 19909 7870 19924 28011
* 992 18486
spec 4292 18486 4294
* 282 18486
* 281 18488
* 1 18488
= 28016 28017
refl 28015
law 28019
subst 28018 282 992 4285 28020
= 1 28016
spec 4305 18486 4311
subst 28022 28015 28003 28023 28020
subst 28006 28015 28013 28021 28024
subst 28006 28013 28007 28014 28025
subst 28006 28007 7871 28012 28026
* 6938 7894
* 127 28028
* 6964 8191
* 218 28030
= 28031 288
= 28030 1
* 127 27285
* 218 27288
= 28035 1
* 127 19051
* 1 28037
* 218 27287
* 5 28039
= 28040 59
= 28039 1
* 992 1693
spec 4292 1693 4294
* 282 1693
* 281 1783
= 28046 18031
refl 28045
law 28048
subst 28047 282 992 4285 28049
= 1 28046
spec 4305 1693 4311
subst 28051 28045 28037 28052 28049
subst 28042 28045 28043 28050 28053
subst 28042 28043 18486 28044 28054
refl 28038
law 28056
subst 28041 28037 18486 28055 28057
* 992 19051
spec 4292 19051 4294
* 282 19051
* 281 27287
= 28062 27317
refl 28061
law 28064
subst 28063 282 992 4285 28065
= 1 28062
spec 4305 19051 4311
subst 28067 28061 28034 28068 28065
subst 28036 28061 28059 28066 28069
subst 28036 28059 28038 28060 28070
subst 28036 28038 28002 28058 28071
* 127 27328
* 218 27330
= 28074 288
refl 28073
law 28076
subst 28075 27328 27285 27370 28077
spec 11728 7894 11729
subst 28033 28073 28034 28078 28079
subst 28033 28034 28002 28072 28080
refl 28029
law 28082
subst 28032 28028 28002 28081 28083
spec 27888 7894 27889
subst 28001 28029 28003 28084 28085
subst 28001 28003 7871 28027 28086
refl 27774
law 28088
subst 28000 27772 7871 28087 28089
subst 27778 27779 27710 27998 28090
* 8194 8540
+ 27775 27886
= 28092 28093
spec 27980 7894 27981
spec 28094 11179 28095
subst 27771 27774 27710 28091 28096
refl 27768
law 28098
subst 27770 27762 27710 28097 28099
+ 1 27765
= 27766 28101
spec 53 7924 929
refl 27763
law 28104
subst 28102 27761 7924 28103 28105
subst 27767 27768 27711 28100 28106
* 8194 392
+ 27764 27886
= 28108 28109
spec 27980 51 27981
spec 28110 11180 28111
subst 27707 27763 27711 28107 28112
subst 27707 27711 26010 27760 28113
refl 26431
law 28115
subst 27706 26429 26010 28114 28116
subst 26435 26436 26023 27704 28117
* 8199 1
+ 27886 27695
= 28119 28120
* 11463 1
+ 27977 59
= 28122 28123
all 28124
spec 80 7924 929
spec 28125 7928 28126
spec 28121 25281 28127
subst 26006 26431 26023 28118 28128
subst 26006 26023 25302 26428 28129
refl 26003
law 28131
subst 26005 25997 25302 28130 28132
+ 1 26000
= 26001 28134
= 25999 1
* 51 11180
+ 5532 28137
* 51 11184
+ 5532 28139
= 28140 1
+ 51 28137
+ 51 28139
= 28143 392
= 28139 1
* 51 7894
* 51 11179
+ 28146 28147
* 51 8191
* 51 11183
+ 28149 28150
= 28151 1
+ 7894 28147
+ 8191 28150
= 28154 8540
= 28150 1
* 51 7913
* 51 11178
+ 28157 28158
* 51 8192
* 51 11182
+ 28160 28161
= 28162 1
+ 7913 28158
+ 8192 28161
= 28165 9477
= 28161 1
* 51 7923
+ 28157 28168
* 51 8193
+ 28160 28170
= 28171 1
+ 7913 28168
+ 8192 28170
= 28174 9477
spec 56 7923 929
refl 28173
law 28177
subst 28175 28168 7923 28176 28178
+ 1 28170
= 28171 28180
spec 56 7913 929
refl 28169
law 28183
subst 28181 28157 7913 28182 28184
subst 28172 28173 11178 28179 28185
* 51 9477
+ 28160 55
= 28187 28188
spec 5555 7913 5556
spec 28189 7923 28190
subst 28167 28169 11178 28186 28191
refl 28164
law 28193
subst 28166 28158 11178 28192 28194
+ 1 28161
= 28162 28196
refl 28159
law 28198
subst 28197 28157 7913 28182 28199
subst 28163 28164 11179 28195 28200
spec 28189 11178 28190
subst 28156 28159 11179 28201 28202
refl 28153
law 28204
subst 28155 28147 11179 28203 28205
+ 1 28150
= 28151 28207
spec 56 7894 929
refl 28148
law 28210
subst 28208 28146 7894 28209 28211
subst 28152 28153 11180 28206 28212
* 51 8540
+ 28149 55
= 28214 28215
spec 5555 7894 5556
spec 28216 11179 28217
subst 28145 28148 11180 28213 28218
refl 28142
law 28220
subst 28144 28137 11180 28219 28221
+ 1 28139
= 28140 28223
refl 28138
law 28225
subst 28224 5532 51 5546 28226
subst 28141 28142 25281 28222 28227
spec 5551 11180 5557
subst 28136 28138 25281 28228 28229
refl 25998
law 28231
subst 28135 25996 25281 28230 28232
subst 26002 26003 25303 28133 28233
* 25283 1
+ 55 28119
= 28235 28236
spec 5155 7929 5156
spec 28237 25281 28238
subst 25286 25998 25303 28234 28239
subst 25286 25303 24085 25995 28240
* 25280 589
* 25283 7125
= 28243 28235
= 7125 392
refl 589
law 28246
subst 28245 588 11180 11636 28247
refl 28242
law 28249
subst 28244 589 25281 28248 28250
* 1 7125
= 24061 28252
= 1362 392
refl 584
law 28255
subst 28254 583 7929 11811 28256
refl 24060
law 28258
subst 28253 584 25280 28257 28259
subst 24066 28242 25282 28251 28260
subst 24066 25282 24085 28241 28261
subst 24066 24085 24088 25279 28262
subst 24065 0 451 1046 28263
* 1362 1
= 24058 28265
refl 24057
law 28267
subst 28266 338 589 929 28268
subst 24059 24060 7847 28264 28269
* 1 1364
= 24055 28271
refl 24054
law 28273
subst 28272 578 584 929 28274
subst 24056 24057 7847 28270 28275
* 17 628
* 17 28277
* 17 640
* 17 28279
* 17 627
* 17 28281
* 112 628
* 17 28283
* 112 640
* 17 28285
* 112 627
* 17 28287
* 112 28283
* 112 28285
* 112 28287
+ 28290 28291
+ 28290 28292
+ 28289 28293
+ 28288 28294
+ 28288 28295
+ 28286 28296
+ 28286 28297
+ 28286 28298
+ 28286 28299
+ 28284 28300
+ 28284 28301
+ 28282 28302
+ 28280 28303
+ 28280 28304
+ 28278 28305
= 1 24055
* 3023 2786
* 3036 2799
= 28309 1
+ 28284 28289
+ 28284 28311
+ 28278 28312
+ 28288 28293
+ 28288 28314
+ 28286 28315
+ 28286 28316
+ 28286 28317
+ 28286 28318
+ 28282 28319
+ 28280 28320
+ 28280 28321
+ 28313 28322
* 127 627
* 112 28324
* 127 28324
+ 28325 28326
+ 28325 28327
+ 28291 28328
* 112 1597
* 112 28330
* 112 1587
* 112 28332
* 127 1597
* 112 28334
* 112 7860
* 127 28334
+ 28337 7861
+ 28337 28338
+ 28336 28339
+ 28336 28340
+ 28335 28341
+ 28335 28342
+ 28335 28343
+ 28335 28344
+ 28333 28345
+ 28331 28346
+ 28331 28347
+ 28329 28348
= 28349 1
+ 28312 28322
+ 28278 28351
+ 28328 28348
+ 28291 28353
+ 28291 1
= 28354 28355
= 28353 1
+ 28282 28301
+ 28280 28358
+ 28280 28359
+ 28284 28360
+ 28326 28339
+ 28336 28362
+ 28336 28363
+ 28335 28364
+ 28335 28365
+ 28335 28366
+ 28335 28367
+ 28325 28368
+ 28333 28369
+ 28331 28370
+ 28331 28371
+ 28325 28372
= 28373 1
+ 28284 28359
+ 28280 28375
+ 28325 28371
+ 28331 28377
+ 28331 1
= 28378 28379
= 28377 1
+ 28284 28358
+ 28280 28382
+ 28325 28370
+ 28331 28384
= 28385 28379
+ 28333 1
+ 28325 28387
+ 28325 1
+ 28333 28389
= 28388 28390
+ 7873 8
+ 7873 1
+ 5 28393
= 28392 28394
all 28395
spec 34 28284 929
spec 28396 28282 28397
spec 28391 28301 28398
refl 28383
law 28400
subst 28386 28382 28303 28399 28401
+ 28325 28379
+ 28331 28389
= 28403 28404
spec 28396 28280 28397
spec 28405 28358 28406
subst 28381 28383 28304 28402 28407
refl 28376
law 28409
subst 28380 28375 28304 28408 28410
spec 28405 28359 28406
subst 28374 28376 28305 28411 28412
+ 28311 28322
+ 28284 28414
+ 28327 28348
+ 28325 28416
= 28417 28389
= 28416 1
+ 28282 28300
+ 28280 28420
+ 28280 28421
+ 28284 28422
+ 28333 28368
+ 28331 28424
+ 28331 28425
+ 28325 28426
= 28427 1
+ 28284 28421
+ 28280 28429
+ 28325 28425
+ 28331 28431
= 28432 28379
= 28431 1
+ 28284 28420
+ 28280 28435
+ 28325 28424
+ 28331 28437
= 28438 28379
spec 28391 28300 28398
refl 28436
law 28441
subst 28439 28435 28358 28440 28442
spec 28405 28420 28406
subst 28434 28436 28359 28443 28444
refl 28430
law 28446
subst 28433 28429 28359 28445 28447
spec 28405 28421 28406
subst 28428 28430 28360 28448 28449
+ 28289 28322
+ 28284 28451
+ 28326 28348
+ 28325 28453
= 28454 28389
= 28453 1
+ 28289 28321
+ 28280 28457
+ 28326 28347
+ 28331 28459
= 28460 28379
= 28459 1
+ 28289 28320
+ 28280 28463
+ 28326 28346
+ 28331 28465
= 28466 28379
= 28465 1
+ 28289 28319
+ 28282 28469
+ 28326 28345
+ 28333 28471
= 28472 28387
= 28471 1
+ 28289 28318
+ 28286 28475
+ 28326 28344
+ 28335 28477
+ 28335 1
= 28478 28479
= 28477 1
+ 28289 28317
+ 28286 28482
+ 28326 28343
+ 28335 28484
= 28485 28479
= 28484 1
+ 28289 28316
+ 28286 28488
+ 28326 28342
+ 28335 28490
= 28491 28479
= 28490 1
+ 28289 28315
+ 28286 28494
+ 28326 28341
+ 28335 28496
= 28497 28479
= 28496 1
+ 28289 28314
+ 28288 28500
+ 28326 28340
+ 28336 28502
+ 28336 1
= 28503 28504
+ 28326 28504
+ 28326 1
+ 28336 28507
= 28506 28508
+ 7884 8
+ 7884 1
+ 5 28511
= 28510 28512
all 28513
spec 34 28289 929
spec 28514 28288 28515
spec 28509 28293 28516
refl 28501
law 28518
subst 28505 28500 28295 28517 28519
spec 28509 28314 28516
subst 28499 28501 28296 28520 28521
refl 28495
law 28523
subst 28498 28494 28296 28522 28524
+ 28326 28479
+ 28335 28507
= 28526 28527
spec 28514 28286 28515
spec 28528 28315 28529
subst 28493 28495 28297 28525 28530
refl 28489
law 28532
subst 28492 28488 28297 28531 28533
spec 28528 28316 28529
subst 28487 28489 28298 28534 28535
refl 28483
law 28537
subst 28486 28482 28298 28536 28538
spec 28528 28317 28529
subst 28481 28483 28299 28539 28540
refl 28476
law 28542
subst 28480 28475 28299 28541 28543
spec 28528 28318 28529
subst 28474 28476 28300 28544 28545
refl 28470
law 28547
subst 28473 28469 28300 28546 28548
+ 28326 28387
+ 28333 28507
= 28550 28551
spec 28514 28282 28515
spec 28552 28319 28553
subst 28468 28470 28420 28549 28554
refl 28464
law 28556
subst 28467 28463 28420 28555 28557
+ 28326 28379
+ 28331 28507
= 28559 28560
spec 28514 28280 28515
spec 28561 28320 28562
subst 28462 28464 28421 28558 28563
refl 28458
law 28565
subst 28461 28457 28421 28564 28566
spec 28561 28321 28562
subst 28456 28458 28422 28567 28568
refl 28452
law 28570
subst 28455 28451 28422 28569 28571
+ 28327 1
+ 28325 28507
= 28573 28574
+ 7873 5
+ 28576 1
= 28577 28392
all 28578
spec 23 28284 929
spec 28579 28289 28580
spec 28575 28322 28581
subst 28419 28452 28423 28572 28582
subst 28419 28423 28360 28450 28583
refl 28415
law 28585
subst 28418 28414 28360 28584 28586
+ 28328 1
+ 28325 28573
= 28588 28589
spec 28579 28311 28580
spec 28590 28322 28591
subst 28357 28415 28361 28587 28592
subst 28357 28361 28305 28413 28593
refl 28352
law 28595
subst 28356 28351 28305 28594 28596
+ 28329 1
+ 28291 28588
= 28598 28599
+ 7861 5
+ 28601 1
+ 7861 8
= 28602 28603
all 28604
spec 23 28278 929
spec 28605 28312 28606
spec 28600 28322 28607
subst 28350 28352 28306 28597 28608
* 628 2786
* 3022 2786
+ 28610 28611
* 627 2799
* 3035 2799
+ 28613 28614
= 28615 1
+ 28313 28611
+ 28329 28614
= 28618 28598
= 28614 1
+ 28286 28290
+ 28286 28621
+ 28280 28622
+ 28288 28292
+ 28288 28624
+ 28286 28625
+ 28286 28626
+ 28282 28627
+ 28280 28628
+ 28623 28629
+ 28335 28337
+ 28335 28631
+ 28331 28632
+ 28336 28338
+ 28336 28634
+ 28335 28635
+ 28335 28636
+ 28333 28637
+ 28331 28638
+ 28633 28639
= 28640 1
+ 28622 28629
+ 28280 28642
+ 28632 28639
+ 28331 28644
= 28645 28379
= 28644 1
+ 28282 28318
+ 28280 28648
+ 28286 28649
+ 28333 28344
+ 28331 28651
+ 28335 28652
= 28653 1
+ 28286 28648
+ 28280 28655
+ 28335 28651
+ 28331 28657
= 28658 28379
+ 28335 28387
+ 28333 28479
= 28660 28661
+ 7877 8
+ 7877 1
+ 5 28664
= 28663 28665
all 28666
spec 34 28286 929
spec 28667 28282 28668
spec 28662 28318 28669
refl 28656
law 28671
subst 28659 28655 28320 28670 28672
+ 28335 28379
+ 28331 28479
= 28674 28675
spec 28667 28280 28668
spec 28676 28648 28677
subst 28654 28656 28321 28673 28678
+ 28621 28629
+ 28286 28680
+ 28631 28639
+ 28335 28682
= 28683 28479
= 28682 1
+ 28282 28317
+ 28280 28686
+ 28286 28687
+ 28333 28343
+ 28331 28689
+ 28335 28690
= 28691 1
+ 28286 28686
+ 28280 28693
+ 28335 28689
+ 28331 28695
= 28696 28379
spec 28662 28317 28669
refl 28694
law 28699
subst 28697 28693 28648 28698 28700
spec 28676 28686 28677
subst 28692 28694 28649 28701 28702
+ 28290 28629
+ 28286 28704
+ 28337 28639
+ 28335 28706
= 28707 28479
= 28706 1
+ 28290 28628
+ 28280 28710
+ 28337 28638
+ 28331 28712
= 28713 28379
= 28712 1
+ 28290 28627
+ 28282 28716
+ 28337 28637
+ 28333 28718
= 28719 28387
= 28718 1
+ 28290 28626
+ 28286 28722
+ 28337 28636
+ 28335 28724
= 28725 28479
= 28724 1
+ 28290 28625
+ 28286 28728
+ 28337 28635
+ 28335 28730
= 28731 28479
= 28730 1
+ 28290 28624
+ 28288 28734
+ 28337 28634
+ 28336 28736
= 28737 28504
+ 28337 28504
+ 28337 1
+ 28336 28740
= 28739 28741
+ 7887 8
+ 7887 1
+ 5 28744
= 28743 28745
all 28746
spec 34 28290 929
spec 28747 28288 28748
spec 28742 28292 28749
refl 28735
law 28751
subst 28738 28734 28314 28750 28752
spec 28742 28624 28749
subst 28733 28735 28315 28753 28754
refl 28729
law 28756
subst 28732 28728 28315 28755 28757
+ 28337 28479
+ 28335 28740
= 28759 28760
spec 28747 28286 28748
spec 28761 28625 28762
subst 28727 28729 28316 28758 28763
refl 28723
law 28765
subst 28726 28722 28316 28764 28766
spec 28761 28626 28762
subst 28721 28723 28317 28767 28768
refl 28717
law 28770
subst 28720 28716 28317 28769 28771
+ 28337 28387
+ 28333 28740
= 28773 28774
spec 28747 28282 28748
spec 28775 28627 28776
subst 28715 28717 28686 28772 28777
refl 28711
law 28779
subst 28714 28710 28686 28778 28780
+ 28337 28379
+ 28331 28740
= 28782 28783
spec 28747 28280 28748
spec 28784 28628 28785
subst 28709 28711 28687 28781 28786
refl 28705
law 28788
subst 28708 28704 28687 28787 28789
+ 28631 1
= 28791 28760
+ 7877 5
+ 28793 1
= 28794 28663
all 28795
spec 23 28286 929
spec 28796 28290 28797
spec 28792 28629 28798
subst 28685 28705 28688 28790 28799
subst 28685 28688 28649 28703 28800
refl 28681
law 28802
subst 28684 28680 28649 28801 28803
+ 28632 1
+ 28335 28791
= 28805 28806
spec 28796 28621 28797
spec 28807 28629 28808
subst 28647 28681 28650 28804 28809
subst 28647 28650 28321 28679 28810
refl 28643
law 28812
subst 28646 28642 28321 28811 28813
+ 28633 1
+ 28331 28805
= 28815 28816
+ 7865 5
+ 28818 1
+ 7865 8
= 28819 28820
all 28821
spec 23 28280 929
spec 28822 28622 28823
spec 28817 28629 28824
subst 28641 28643 28322 28814 28825
* 640 2786
* 3021 2786
+ 28827 28828
* 1597 2799
* 3034 2799
+ 28830 28831
= 28832 1
+ 28623 28828
+ 28633 28831
= 28835 28815
= 28831 1
+ 28288 28291
+ 28288 28838
+ 28282 28839
+ 28623 28840
+ 28336 7861
+ 28336 28842
+ 28333 28843
+ 28633 28844
= 28845 1
+ 28622 28840
+ 28280 28847
+ 28632 28844
+ 28331 28849
= 28850 28379
= 28849 1
+ 28282 28626
+ 28286 28853
spec 28662 28626 28669
+ 28621 28840
+ 28286 28856
+ 28631 28844
+ 28335 28858
= 28859 28479
= 28858 1
+ 28282 28625
+ 28286 28862
spec 28662 28625 28669
+ 28290 28840
+ 28286 28865
+ 28337 28844
+ 28335 28867
= 28868 28479
= 28867 1
+ 28290 28839
+ 28282 28871
+ 28337 28843
+ 28333 28873
= 28874 28387
= 28873 1
+ 28290 28838
+ 28288 28877
+ 28337 28842
+ 28336 28879
= 28880 28504
spec 28742 28291 28749
refl 28878
law 28883
subst 28881 28877 28624 28882 28884
spec 28742 28838 28749
subst 28876 28878 28625 28885 28886
refl 28872
law 28888
subst 28875 28871 28625 28887 28889
spec 28775 28839 28776
subst 28870 28872 28862 28890 28891
refl 28866
law 28893
subst 28869 28865 28862 28892 28894
spec 28792 28840 28798
subst 28861 28866 28863 28895 28896
subst 28861 28863 28853 28864 28897
refl 28857
law 28899
subst 28860 28856 28853 28898 28900
spec 28807 28840 28808
subst 28852 28857 28854 28901 28902
subst 28852 28854 28628 28855 28903
refl 28848
law 28905
subst 28851 28847 28628 28904 28906
spec 28817 28840 28824
subst 28846 28848 28629 28907 28908
* 627 2786
+ 28827 28910
* 1587 2799
+ 28830 28912
= 28913 1
+ 28623 28910
+ 28633 28912
= 28916 28815
= 28912 1
* 627 322
* 627 2785
+ 28919 28920
* 1587 321
* 1587 2798
+ 28922 28923
= 28924 1
+ 28282 28920
+ 28333 28923
= 28927 28387
= 28923 1
* 627 329
* 627 2784
+ 28930 28931
* 1587 1657
* 1587 2797
+ 28933 28934
= 28935 1
+ 28288 28931
+ 28336 28934
= 28938 28504
= 28934 1
* 627 321
+ 28930 28941
* 1587 631
+ 28933 28943
= 28944 1
+ 28288 28941
+ 28336 28943
= 28947 28504
= 28943 1
* 112 705
* 234 28950
* 127 704
* 451 28952
= 28953 1
* 234 705
* 112 28955
* 127 19084
= 28957 282
= 19084 1
* 705 234
* 704 1
* 127 2582
= 28961 28962
spec 5448 234 5449
spec 28963 234 28964
* 300 234
= 19091 2338
spec 3196 112 3197
refl 28966
law 28969
subst 28967 300 705 28968 28970
= 1 19091
* 18969 1
* 451 282
= 28973 28974
all 19179
spec 86 234 929
spec 28976 112 28977
spec 28975 234 28978
subst 28972 28966 28955 28979 28970
subst 28959 28966 28960 28971 28980
subst 28959 28960 28287 28965 28981
refl 28956
law 28983
subst 28958 28955 28287 28982 28984
* 705 705
spec 28963 705 28964
* 300 705
* 18969 704
= 28989 11826
refl 28988
law 28991
subst 28990 300 705 28968 28992
= 1 28989
spec 28975 705 28978
subst 28994 28988 28951 28995 28992
subst 28954 28988 28986 28993 28996
subst 28954 28986 28956 28987 28997
subst 28954 28956 28291 28985 28998
* 234 4172
* 451 4419
= 29001 2582
= 4419 1
* 112 300
* 127 18969
= 29005 282
refl 29004
law 29007
subst 29006 300 705 28968 29008
* 705 112
spec 28963 112 28964
* 300 112
* 18969 127
= 29013 992
refl 29012
law 29015
subst 29014 300 705 28968 29016
= 1 29013
spec 28975 112 28978
subst 29018 29012 4172 29019 29016
subst 29003 29012 29010 29017 29020
subst 29003 29010 29004 29011 29021
subst 29003 29004 28950 29009 29022
refl 29000
law 29024
subst 29002 4172 28950 29023 29025
* 1587 1
* 451 2582
= 29027 29028
spec 28976 234 28977
spec 29029 321 29030
subst 28949 29000 28951 29026 29031
subst 28949 28951 28291 28999 29032
refl 28946
law 29034
subst 28948 28941 28291 29033 29035
+ 1 28943
= 28944 29037
= 28933 1
* 17 705
* 234 29040
* 112 704
* 451 29042
= 29043 1
* 17 28955
* 112 19084
= 29046 284
refl 29045
law 29048
subst 29047 28955 28287 28982 29049
* 960 705
* 689 1
* 112 2582
= 29052 29053
spec 4729 234 4730
spec 29054 705 29055
* 305 705
* 451 112
* 29058 704
= 29059 11826
spec 3196 17 3197
refl 29057
law 29062
subst 29060 305 960 29061 29063
= 1 29059
* 29058 1
* 451 284
= 29066 29067
spec 28976 17 28977
spec 29068 705 29069
subst 29065 29057 29041 29070 29063
subst 29044 29057 29051 29064 29071
subst 29044 29051 29045 29056 29072
subst 29044 29045 28288 29050 29073
* 234 329
* 234 29075
* 451 1657
* 451 29077
= 29078 2582
= 29077 1
* 17 300
* 112 18969
= 29082 284
refl 29081
law 29084
subst 29083 300 705 28968 29085
* 960 112
spec 29054 112 29055
* 305 112
* 29058 127
= 29090 992
refl 29089
law 29092
subst 29091 305 960 29061 29093
= 1 29090
spec 29068 112 29069
subst 29095 29089 29075 29096 29093
subst 29080 29089 29087 29094 29097
subst 29080 29087 29081 29088 29098
subst 29080 29081 29040 29086 29099
refl 29076
law 29101
subst 29079 29075 29040 29100 29102
spec 29029 329 29030
subst 29039 29076 29041 29103 29104
subst 29039 29041 28288 29074 29105
refl 28942
law 29107
subst 29038 28930 28288 29106 29108
subst 28945 28946 28838 29036 29109
* 1587 2916
+ 28933 29027
= 29111 29112
* 1693 8
* 1693 5
* 1693 1
+ 29115 29116
= 29114 29117
all 29118
spec 74 627 929
spec 29119 329 29120
spec 29113 321 29121
subst 28940 28942 28838 29110 29122
refl 28937
law 29124
subst 28939 28931 28838 29123 29125
+ 1 28934
= 28935 29127
refl 28932
law 29129
subst 29128 28930 28288 29106 29130
subst 28936 28937 28839 29126 29131
spec 29113 2784 29121
subst 28929 28932 28839 29132 29133
refl 28926
law 29135
subst 28928 28920 28839 29134 29136
+ 1 28923
= 28924 29138
= 28922 1
* 17 960
* 234 29141
* 112 689
* 451 29143
= 29144 1
* 234 960
* 17 29146
* 451 689
* 112 29148
= 29149 284
= 29148 1
* 960 234
spec 29054 234 29055
* 305 234
* 29058 451
= 29155 2338
refl 29154
law 29157
subst 29156 305 960 29061 29158
= 1 29155
spec 29068 234 29069
subst 29160 29154 29146 29161 29158
subst 29151 29154 29152 29159 29162
subst 29151 29152 28281 29153 29163
refl 29147
law 29165
subst 29150 29146 28281 29164 29166
* 960 960
spec 29054 960 29055
* 305 960
* 29058 689
* 1 689
= 29171 29172
refl 29170
law 29174
subst 29173 305 960 29061 29175
= 1 29171
spec 29068 960 29069
subst 29177 29170 29142 29178 29175
subst 29145 29170 29168 29176 29179
subst 29145 29168 29147 29169 29180
subst 29145 29147 28282 29167 29181
* 234 322
* 234 29183
* 451 321
* 451 29185
= 29186 2582
= 29185 1
* 17 305
* 112 29058
= 29190 284
refl 29189
law 29192
subst 29191 305 960 29061 29193
* 960 17
spec 29054 17 29055
* 305 17
* 29058 112
= 29198 4735
refl 29197
law 29200
subst 29199 305 960 29061 29201
= 1 29198
spec 29068 17 29069
subst 29203 29197 29183 29204 29201
subst 29188 29197 29195 29202 29205
subst 29188 29195 29189 29196 29206
subst 29188 29189 29141 29194 29207
refl 29184
law 29209
subst 29187 29183 29141 29208 29210
spec 29029 322 29030
subst 29140 29184 29142 29211 29212
subst 29140 29142 28282 29182 29213
refl 28921
law 29215
subst 29139 28919 28282 29214 29216
subst 28925 28926 28840 29137 29217
* 1587 5040
+ 28922 29027
= 29219 29220
spec 29119 322 29120
spec 29221 2785 29222
subst 28918 28921 28840 29218 29223
refl 28915
law 29225
subst 28917 28910 28840 29224 29226
+ 1 28912
= 28913 29228
= 28830 1
* 640 322
* 640 2785
+ 29231 29232
* 1597 321
* 1597 2798
+ 29234 29235
= 29236 1
+ 28280 29232
+ 28331 29235
= 29239 28379
= 29235 1
* 640 329
* 640 2784
+ 29242 29243
* 1597 1657
* 1597 2797
+ 29245 29246
= 29247 1
+ 28286 29243
+ 28335 29246
= 29250 28479
= 29246 1
* 640 321
+ 29242 29253
* 1597 631
+ 29245 29255
= 29256 1
+ 28286 29253
+ 28335 29255
= 29259 28479
= 29255 1
* 236 28950
* 234 28952
= 29263 1
* 236 705
* 112 29265
* 234 704
* 127 29267
= 29268 282
= 29267 1
* 959 234
* 690 1
* 127 3094
= 29272 29273
spec 5448 236 5449
spec 29274 234 29275
* 304 234
* 234 127
* 29278 451
= 29279 2338
* 1 234
= 3094 29281
spec 66 236 929
spec 29282 112 29283
refl 29277
law 29285
subst 29280 304 959 29284 29286
= 1 29279
* 29278 1
* 234 282
= 29289 29290
* 3223 1
* 451 59
= 29292 29293
all 29294
spec 86 236 929
spec 29295 112 29296
spec 29291 234 29297
subst 29288 29277 29265 29298 29286
subst 29270 29277 29271 29287 29299
subst 29270 29271 28285 29276 29300
refl 29266
law 29302
subst 29269 29265 28285 29301 29303
* 959 705
spec 29274 705 29275
* 304 705
* 29278 704
= 29308 11826
refl 29307
law 29310
subst 29309 304 959 29284 29311
= 1 29308
spec 29291 705 29297
subst 29313 29307 29262 29314 29311
subst 29264 29307 29305 29312 29315
subst 29264 29305 29266 29306 29316
subst 29264 29266 28290 29304 29317
* 236 4172
* 234 4419
= 29320 3094
refl 29319
law 29322
subst 29321 4172 28950 29023 29323
* 1597 1
* 234 2582
= 29325 29326
spec 29295 234 29296
spec 29327 321 29328
subst 29261 29319 29262 29324 29329
subst 29261 29262 28290 29318 29330
refl 29258
law 29332
subst 29260 29253 28290 29331 29333
+ 1 29255
= 29256 29335
= 29245 1
* 236 29040
* 234 29042
= 29339 1
* 17 29265
* 112 29267
= 29342 284
refl 29341
law 29344
subst 29343 29265 28285 29301 29345
* 697 705
* 705 1
* 112 3094
= 29348 29349
spec 4729 236 4730
spec 29350 705 29351
* 301 705
* 300 704
= 29354 11826
spec 29282 17 29283
refl 29353
law 29357
subst 29355 301 697 29356 29358
= 1 29354
* 300 1
* 234 284
= 29361 29362
spec 29295 17 29296
spec 29363 705 29364
subst 29360 29353 29338 29365 29358
subst 29340 29353 29347 29359 29366
subst 29340 29347 29341 29352 29367
subst 29340 29341 28286 29346 29368
* 236 29075
* 234 29077
= 29371 3094
refl 29370
law 29373
subst 29372 29075 29040 29100 29374
spec 29327 329 29328
subst 29337 29370 29338 29375 29376
subst 29337 29338 28286 29369 29377
refl 29254
law 29379
subst 29336 29242 28286 29378 29380
subst 29257 29258 28621 29334 29381
* 1597 2916
+ 29245 29325
= 29383 29384
* 1700 8
* 1700 5
* 1700 1
+ 29387 29388
= 29386 29389
all 29390
spec 74 640 929
spec 29391 329 29392
spec 29385 321 29393
subst 29252 29254 28621 29382 29394
refl 29249
law 29396
subst 29251 29243 28621 29395 29397
+ 1 29246
= 29247 29399
refl 29244
law 29401
subst 29400 29242 28286 29378 29402
subst 29248 29249 28622 29398 29403
spec 29385 2784 29393
subst 29241 29244 28622 29404 29405
refl 29238
law 29407
subst 29240 29232 28622 29406 29408
+ 1 29235
= 29236 29410
= 29234 1
* 236 29141
* 234 29143
= 29414 1
* 236 960
* 17 29416
* 234 689
* 112 29418
= 29419 284
= 29418 1
* 697 234
spec 29350 234 29351
* 301 234
* 300 451
= 29425 2338
refl 29424
law 29427
subst 29426 301 697 29356 29428
= 1 29425
spec 29363 234 29364
subst 29430 29424 29416 29431 29428
subst 29421 29424 29422 29429 29432
subst 29421 29422 28279 29423 29433
refl 29417
law 29435
subst 29420 29416 28279 29434 29436
* 697 960
spec 29350 960 29351
* 301 960
* 300 689
= 29441 29172
refl 29440
law 29443
subst 29442 301 697 29356 29444
= 1 29441
spec 29363 960 29364
subst 29446 29440 29413 29447 29444
subst 29415 29440 29438 29445 29448
subst 29415 29438 29417 29439 29449
subst 29415 29417 28280 29437 29450
* 236 29183
* 234 29185
= 29453 3094
refl 29452
law 29455
subst 29454 29183 29141 29208 29456
spec 29327 322 29328
subst 29412 29452 29413 29457 29458
subst 29412 29413 28280 29451 29459
refl 29233
law 29461
subst 29411 29231 28280 29460 29462
subst 29237 29238 28623 29409 29463
* 1597 5040
+ 29234 29325
= 29465 29466
spec 29391 322 29392
spec 29467 2785 29468
subst 29230 29233 28623 29464 29469
refl 28911
law 29471
subst 29229 28827 28623 29470 29472
subst 28914 28915 28841 29227 29473
* 3034 1
+ 29325 29027
= 29475 29476
+ 1700 5
* 29478 1
+ 29388 59
= 29479 29480
all 29481
spec 80 640 929
spec 29482 627 29483
spec 29477 2786 29484
subst 28837 28911 28841 29474 29485
subst 28837 28841 28629 28909 29486
refl 28834
law 29488
subst 28836 28828 28629 29487 29489
+ 1 28831
= 28832 29491
refl 28829
law 29493
subst 29492 28827 28623 29470 29494
subst 28833 28834 28630 29490 29495
* 3035 1
+ 29325 29475
= 29497 29498
spec 29482 3021 29483
spec 29499 2786 29500
subst 28620 28829 28630 29496 29501
subst 28620 28630 28322 28826 29502
refl 28617
law 29504
subst 28619 28611 28322 29503 29505
+ 1 28614
= 28615 29507
= 28613 1
* 628 322
* 628 2785
+ 29510 29511
* 627 2798
+ 28941 29513
= 29514 1
+ 28278 29511
+ 28291 29513
= 29517 28355
= 29513 1
* 628 329
* 628 2784
+ 29520 29521
* 627 1657
* 627 2797
+ 29523 29524
= 29525 1
+ 28284 29521
+ 28325 29524
= 29528 28389
= 29524 1
* 628 321
+ 29520 29531
* 627 631
+ 29523 29533
= 29534 1
+ 28284 29531
+ 28325 29533
= 29537 28389
= 29533 1
* 112 959
* 236 29540
* 127 690
* 234 29542
= 29543 1
* 236 959
* 112 29545
* 234 690
* 127 29547
= 29548 282
= 29547 1
* 959 236
spec 29274 236 29275
* 304 236
* 29278 234
= 29554 29281
refl 29553
law 29556
subst 29555 304 959 29284 29557
= 1 29554
spec 29291 236 29297
subst 29559 29553 29545 29560 29557
subst 29550 29553 29551 29558 29561
subst 29550 29551 28283 29552 29562
refl 29546
law 29564
subst 29549 29545 28283 29563 29565
spec 29274 959 29275
* 304 959
* 29278 690
* 1 690
= 29569 29570
refl 29568
law 29572
subst 29571 304 959 29284 29573
= 1 29569
spec 29291 959 29297
subst 29575 29568 29541 29576 29573
subst 29544 29568 4880 29574 29577
subst 29544 4880 29546 29567 29578
subst 29544 29546 28289 29566 29579
* 236 321
* 236 29581
* 234 631
* 234 29583
= 29584 3094
= 29583 1
* 112 304
* 127 29278
= 29588 282
refl 29587
law 29590
subst 29589 304 959 29284 29591
* 959 112
spec 29274 112 29275
* 304 112
* 29278 127
= 29596 992
refl 29595
law 29598
subst 29597 304 959 29284 29599
= 1 29596
spec 29291 112 29297
subst 29601 29595 29581 29602 29599
subst 29586 29595 29593 29600 29603
subst 29586 29593 29587 29594 29604
subst 29586 29587 29540 29592 29605
refl 29582
law 29607
subst 29585 29581 29540 29606 29608
* 627 1
* 234 3094
= 29610 29611
spec 29295 236 29296
spec 29612 321 29613
subst 29539 29582 29541 29609 29614
subst 29539 29541 28289 29580 29615
refl 29536
law 29617
subst 29538 29531 28289 29616 29618
+ 1 29533
= 29534 29620
= 29523 1
* 17 959
* 236 29623
* 112 690
* 234 29625
= 29626 1
* 17 29545
* 112 29547
= 29629 284
refl 29628
law 29631
subst 29630 29545 28283 29563 29632
* 697 959
spec 29350 959 29351
* 301 959
* 300 690
= 29637 29570
refl 29636
law 29639
subst 29638 301 697 29356 29640
= 1 29637
spec 29363 959 29364
subst 29642 29636 29624 29643 29640
subst 29627 29636 29634 29641 29644
subst 29627 29634 29628 29635 29645
subst 29627 29628 28284 29633 29646
* 236 329
* 236 29648
* 234 1657
* 234 29650
= 29651 3094
= 29650 1
* 17 304
* 112 29278
= 29655 284
refl 29654
law 29657
subst 29656 304 959 29284 29658
* 697 112
spec 29350 112 29351
* 301 112
* 300 127
= 29663 992
refl 29662
law 29665
subst 29664 301 697 29356 29666
= 1 29663
spec 29363 112 29364
subst 29668 29662 29648 29669 29666
subst 29653 29662 29660 29667 29670
subst 29653 29660 29654 29661 29671
subst 29653 29654 29623 29659 29672
refl 29649
law 29674
subst 29652 29648 29623 29673 29675
spec 29612 329 29613
subst 29622 29649 29624 29676 29677
subst 29622 29624 28284 29647 29678
refl 29532
law 29680
subst 29621 29520 28284 29679 29681
subst 29535 29536 28311 29619 29682
* 627 2916
+ 29523 29610
= 29684 29685
* 1587 8
* 1587 5
+ 29688 29027
= 29687 29689
all 29690
spec 74 628 929
spec 29691 329 29692
spec 29686 321 29693
subst 29530 29532 28311 29683 29694
refl 29527
law 29696
subst 29529 29521 28311 29695 29697
+ 1 29524
= 29525 29699
refl 29522
law 29701
subst 29700 29520 28284 29679 29702
subst 29526 29527 28312 29698 29703
spec 29686 2784 29693
subst 29519 29522 28312 29704 29705
refl 29516
law 29707
subst 29518 29511 28312 29706 29708
+ 1 29513
= 29514 29710
= 28941 1
* 17 697
* 236 29713
= 28951 1
* 236 697
* 17 29716
= 28956 284
= 28955 1
* 697 236
spec 29350 236 29351
* 301 236
= 28966 29281
refl 29722
law 29724
subst 29723 301 697 29356 29725
= 1 28966
spec 29363 236 29364
subst 29727 29722 29716 29728 29725
subst 29719 29722 29720 29726 29729
subst 29719 29720 28277 29721 29730
refl 29717
law 29732
subst 29718 29716 28277 29731 29733
* 697 697
spec 29350 697 29351
* 301 697
* 1 705
= 28988 29738
refl 29737
law 29740
subst 29739 301 697 29356 29741
= 1 28988
spec 29363 697 29364
subst 29743 29737 29714 29744 29741
subst 29715 29737 29735 29742 29745
subst 29715 29735 29717 29736 29746
subst 29715 29717 28278 29734 29747
* 236 4116
= 29000 3094
= 4172 1
* 17 301
= 29004 284
refl 29752
law 29754
subst 29753 301 697 29356 29755
* 697 17
spec 29350 17 29351
* 301 17
= 29012 4735
refl 29759
law 29761
subst 29760 301 697 29356 29762
= 1 29012
spec 29363 17 29364
subst 29764 29759 4116 29765 29762
subst 29751 29759 29757 29763 29766
subst 29751 29757 29752 29758 29767
subst 29751 29752 29713 29756 29768
refl 29749
law 29770
subst 29750 4116 29713 29769 29771
spec 29612 322 29613
subst 29712 29749 29714 29772 29773
subst 29712 29714 28278 29748 29774
refl 29512
law 29776
subst 29711 29510 28278 29775 29777
subst 29515 29516 28313 29709 29778
* 627 5040
+ 28941 29610
= 29780 29781
spec 29691 322 29692
spec 29782 2785 29783
subst 29509 29512 28313 29779 29784
refl 28612
law 29786
subst 29508 28610 28313 29785 29787
subst 28616 28617 28323 29506 29788
* 3036 1
+ 29610 29497
= 29790 29791
* 3173 1
+ 29027 59
= 29793 29794
all 29795
spec 80 628 929
spec 29796 3022 29797
spec 29792 2786 29798
subst 28310 28612 28323 29789 29799
subst 28310 28323 28306 28609 29800
* 3023 338
* 3036 1364
= 29803 29790
refl 29802
law 29805
subst 29804 338 2786 3005 29806
subst 28272 578 3023 3263 28274
subst 24056 29802 28308 29807 29808
subst 24056 28308 28306 29801 29809
subst 28307 24054 28306 29810 28274
+ 959 705
+ 960 29812
+ 697 29813
* 29814 29814
+ 690 704
+ 689 29816
+ 705 29817
* 29818 29818
= 29819 1
+ 28284 28286
+ 28280 29821
+ 28278 29822
+ 28284 28299
+ 28282 29824
+ 28280 29825
+ 29823 29826
+ 28325 28335
+ 28331 29828
+ 28291 29829
+ 28325 28367
+ 28333 29831
+ 28331 29832
+ 29830 29833
= 29834 1
+ 29822 29826
+ 28278 29836
+ 29829 29833
+ 28291 29838
= 29839 28355
= 29838 1
+ 29821 29826
+ 28280 29842
+ 29828 29833
+ 28331 29844
= 29845 28379
= 29844 1
+ 28286 29826
+ 28284 29848
+ 28335 29833
+ 28325 29850
= 29851 28389
= 29850 1
+ 28286 29825
+ 28280 29854
+ 28335 29832
+ 28331 29856
= 29857 28379
= 29856 1
+ 28286 29824
+ 28282 29860
+ 28335 29831
+ 28333 29862
= 29863 28387
+ 28335 28389
+ 28325 28479
= 29865 29866
spec 28667 28284 28668
spec 29867 28299 29868
refl 29861
law 29870
subst 29864 29860 28301 29869 29871
spec 28662 29824 28669
subst 29859 29861 28358 29872 29873
refl 29855
law 29875
subst 29858 29854 28358 29874 29876
spec 28676 29825 28677
subst 29853 29855 28359 29877 29878
refl 29849
law 29880
subst 29852 29848 28359 29879 29881
+ 29828 1
= 29883 29866
spec 28579 28286 28580
spec 29884 29826 29885
subst 29847 29849 28375 29882 29886
subst 29847 28375 28304 28408 29887
refl 29843
law 29889
subst 29846 29842 28304 29888 29890
+ 29829 1
+ 28331 29883
= 29892 29893
spec 28822 29821 28823
spec 29894 29826 29895
subst 29841 29843 28305 29891 29896
refl 29837
law 29898
subst 29840 29836 28305 29897 29899
+ 29830 1
+ 28291 29892
= 29901 29902
spec 28605 29822 28606
spec 29903 29826 29904
subst 29835 29837 28306 29900 29905
* 697 29814
* 29813 29814
+ 29907 29908
* 705 29818
* 29817 29818
+ 29910 29911
= 29912 1
+ 29823 29908
+ 29830 29911
= 29915 29901
= 29911 1
+ 28286 28288
+ 28282 29918
+ 28280 29919
+ 28286 28295
+ 28286 29921
+ 28284 29922
+ 29920 29923
+ 28335 28336
+ 28333 29925
+ 28331 29926
+ 28335 28363
+ 28335 29928
+ 28325 29929
+ 29927 29930
= 29931 1
+ 29919 29923
+ 28280 29933
+ 29926 29930
+ 28331 29935
= 29936 28379
= 29935 1
+ 29918 29923
+ 28282 29939
+ 29925 29930
+ 28333 29941
= 29942 28387
= 29941 1
+ 28284 28298
+ 28286 29945
spec 29867 28298 29868
+ 28288 29923
+ 28286 29948
+ 28336 29930
+ 28335 29950
= 29951 28479
= 29950 1
+ 28288 29922
+ 28284 29954
+ 28336 29929
+ 28325 29956
= 29957 28389
= 29956 1
+ 28288 29921
+ 28286 29960
+ 28336 29928
+ 28335 29962
= 29963 28479
+ 28336 28479
+ 28335 28504
= 29965 29966
+ 7881 8
+ 7881 1
+ 5 29969
= 29968 29970
all 29971
spec 34 28288 929
spec 29972 28286 29973
spec 29967 28295 29974
refl 29961
law 29976
subst 29964 29960 28297 29975 29977
spec 29967 29921 29974
subst 29959 29961 28298 29978 29979
refl 29955
law 29981
subst 29958 29954 28298 29980 29982
+ 28336 28389
+ 28325 28504
= 29984 29985
spec 29972 28284 29973
spec 29986 29922 29987
subst 29953 29955 29945 29983 29988
refl 29949
law 29990
subst 29952 29948 29945 29989 29991
+ 29925 1
= 29993 29966
spec 28796 28288 28797
spec 29994 29923 29995
subst 29944 29949 29946 29992 29996
subst 29944 29946 29824 29947 29997
refl 29940
law 29999
subst 29943 29939 29824 29998 30000
+ 29926 1
+ 28333 29993
= 30002 30003
+ 7869 5
+ 30005 1
+ 7869 8
= 30006 30007
all 30008
spec 23 28282 929
spec 30009 29918 30010
spec 30004 29923 30011
subst 29938 29940 29825 30001 30012
refl 29934
law 30014
subst 29937 29933 29825 30013 30015
+ 29927 1
+ 28331 30002
= 30017 30018
spec 28822 29919 28823
spec 30019 29923 30020
subst 29932 29934 29826 30016 30021
* 960 29814
* 29812 29814
+ 30023 30024
* 689 29818
* 29816 29818
+ 30026 30027
= 30028 1
+ 29920 30024
+ 29927 30027
= 30031 30017
= 30027 1
+ 28289 28290
+ 28286 30034
+ 28284 30035
+ 28286 28624
+ 30036 30037
+ 28326 28337
+ 28335 30039
+ 28325 30040
+ 28335 28634
+ 30041 30042
= 30043 1
+ 30035 30037
+ 28284 30045
+ 30040 30042
+ 28325 30047
= 30048 28389
= 30047 1
+ 30034 30037
+ 28286 30051
+ 30039 30042
+ 28335 30053
= 30054 28479
= 30053 1
+ 28286 28314
+ 28289 30057
+ 28335 28340
+ 28326 30059
= 30060 1
+ 28286 28500
+ 28335 28502
= 30063 28479
refl 30062
law 30065
subst 30064 28500 28295 28517 30066
spec 28528 28314 28529
subst 30061 30062 29921 30067 30068
+ 28290 30037
+ 28289 30070
+ 28337 30042
+ 28326 30072
= 30073 28507
= 30072 1
+ 28286 28734
+ 28335 28736
= 30077 28479
refl 30076
law 30079
subst 30078 28734 28314 28750 30080
spec 28761 28624 28762
subst 30075 30076 30057 30081 30082
refl 30071
law 30084
subst 30074 30070 30057 30083 30085
+ 30039 1
+ 28326 28740
= 30087 30088
+ 7884 5
+ 30090 1
= 30091 28510
all 30092
spec 23 28289 929
spec 30093 28290 30094
spec 30089 30037 30095
subst 30056 30071 30058 30086 30096
subst 30056 30058 29921 30069 30097
refl 30052
law 30099
subst 30055 30051 29921 30098 30100
+ 30040 1
+ 28335 30087
= 30102 30103
spec 28796 30034 28797
spec 30104 30037 30105
subst 30050 30052 29922 30101 30106
refl 30046
law 30108
subst 30049 30045 29922 30107 30109
+ 30041 1
+ 28325 30102
= 30111 30112
spec 28579 30035 28580
spec 30113 30037 30114
subst 30044 30046 29923 30110 30115
* 959 29814
* 705 29814
+ 30117 30118
* 690 29818
* 704 29818
+ 30120 30121
= 30122 1
+ 30036 30118
+ 30041 30121
= 30125 30111
= 30121 1
* 705 697
* 705 29813
+ 30128 30129
* 704 705
* 704 29817
+ 30131 30132
= 30133 1
+ 28286 30129
+ 28335 30132
= 30136 28479
= 30132 1
* 705 960
* 705 29812
+ 30139 30140
* 704 689
* 704 29816
+ 30142 30143
= 30144 1
+ 28288 30140
+ 28336 30143
= 30147 28504
= 30143 1
* 705 959
+ 30150 28986
* 704 690
* 704 704
+ 30152 30153
= 30154 1
+ 28290 28986
+ 28337 30153
= 30157 28740
= 30153 1
subst 30159 28956 28291 28985 28987
refl 30156
law 30161
subst 30158 28986 28291 30160 30162
+ 1 30153
= 30154 30164
= 30152 1
* 234 959
* 112 30167
* 451 690
* 127 30169
= 30170 282
= 30169 1
* 112 575
* 127 1583
= 30174 282
refl 30173
law 30176
subst 30175 575 640 3198 30177
* 705 236
spec 28963 236 28964
* 300 236
* 18969 234
= 30182 29281
refl 30181
law 30184
subst 30183 300 705 28968 30185
= 1 30182
spec 28975 236 28978
subst 30187 30181 30167 30188 30185
subst 30172 30181 30179 30186 30189
subst 30172 30179 30173 30180 30190
subst 30172 30173 28285 30178 30191
refl 30168
law 30193
subst 30171 30167 28285 30192 30194
spec 28963 959 28964
subst 30166 30168 28290 30195 30196
refl 30151
law 30198
subst 30165 30150 28290 30197 30199
subst 30155 30156 28292 30163 30200
+ 690 1
* 704 30202
+ 30152 28961
= 30203 30204
* 957 8
* 957 5
+ 30207 18964
= 30206 30208
all 30209
spec 74 705 929
spec 30210 959 30211
spec 30205 705 30212
subst 30149 30151 28292 30201 30213
refl 30146
law 30215
subst 30148 30140 28292 30214 30216
+ 1 30143
= 30144 30218
= 30142 1
* 112 28281
* 127 28332
= 30222 1
* 329 627
* 1657 1
* 112 282
= 30225 30226
spec 4729 112 4730
spec 30227 627 30228
* 319 627
* 1645 1587
* 1 1587
= 30231 30232
refl 30230
law 30234
subst 30233 319 329 2944 30235
= 1 30231
* 1645 1
* 127 284
= 30238 30239
spec 5448 17 5449
spec 30240 627 30241
subst 30237 30230 30221 30242 30235
subst 30223 30230 30224 30236 30243
subst 30223 30224 28288 30229 30244
* 112 29146
* 127 29148
= 30247 282
refl 30246
law 30249
subst 30248 29146 28281 29164 30250
spec 28963 960 28964
subst 30220 30246 30221 30251 30252
subst 30220 30221 28288 30245 30253
refl 30141
law 30255
subst 30219 30139 28288 30254 30256
subst 30145 30146 28624 30217 30257
+ 689 1
* 704 30259
+ 30142 28961
= 30260 30261
spec 30210 960 30211
spec 30262 29812 30263
subst 30138 30141 28624 30258 30264
refl 30135
law 30266
subst 30137 30129 28624 30265 30267
+ 1 30132
= 30133 30269
= 30131 1
* 112 28279
* 127 28330
= 30273 1
* 329 640
spec 30227 640 30228
* 319 640
* 1645 1597
* 1 1597
= 30278 30279
refl 30277
law 30281
subst 30280 319 329 2944 30282
= 1 30278
spec 30240 640 30241
subst 30284 30277 30272 30285 30282
subst 30274 30277 30275 30283 30286
subst 30274 30275 28286 30276 30287
* 234 697
* 112 30289
* 451 705
* 127 30291
= 30292 282
= 30291 1
* 17 575
* 112 1583
= 30296 284
refl 30295
law 30298
subst 30297 575 640 3198 30299
* 960 236
spec 29054 236 29055
* 305 236
* 29058 234
= 30304 29281
refl 30303
law 30306
subst 30305 305 960 29061 30307
= 1 30304
spec 29068 236 29069
subst 30309 30303 30289 30310 30307
subst 30294 30303 30301 30308 30311
subst 30294 30301 30295 30302 30312
subst 30294 30295 28279 30300 30313
refl 30290
law 30315
subst 30293 30289 28279 30314 30316
spec 28963 697 28964
subst 30271 30290 30272 30317 30318
subst 30271 30272 28286 30288 30319
refl 30130
law 30321
subst 30270 30128 28286 30320 30322
subst 30134 30135 30037 30268 30323
+ 705 1
* 704 30325
+ 30131 28961
= 30326 30327
spec 30210 697 30211
spec 30328 29813 30329
subst 30127 30130 30037 30324 30330
refl 30124
law 30332
subst 30126 30118 30037 30331 30333
+ 1 30121
= 30122 30335
= 30120 1
* 959 697
* 959 29813
+ 30338 30339
* 690 705
* 690 29817
+ 30341 30342
= 30343 1
+ 28284 30339
+ 28325 30342
= 30346 28389
= 30342 1
* 959 960
* 959 29812
+ 30349 30350
* 690 689
* 690 29816
+ 30352 30353
= 30354 1
+ 28286 30350
+ 28335 30353
= 30357 28479
= 30353 1
+ 4880 29305
* 690 690
* 690 704
+ 30361 30362
= 30363 1
+ 28289 29305
+ 28326 30362
= 30366 28507
= 30362 1
subst 30368 29266 28290 29304 29306
refl 30365
law 30370
subst 30367 29305 28290 30369 30371
+ 1 30362
= 30363 30373
= 30361 1
subst 30375 29546 28289 29566 29567
refl 30360
law 30377
subst 30374 4880 28289 30376 30378
subst 30364 30365 30034 30372 30379
* 690 30202
+ 30361 29272
= 30381 30382
* 6939 8
* 6939 5
* 6939 1
+ 30385 30386
= 30384 30387
all 30388
spec 74 959 929
spec 30389 959 30390
spec 30383 705 30391
subst 30359 30360 30034 30380 30392
refl 30356
law 30394
subst 30358 30350 30034 30393 30395
+ 1 30353
= 30354 30397
= 30352 1
* 112 29416
* 127 29418
= 30401 282
refl 30400
law 30403
subst 30402 29416 28279 29434 30404
spec 29274 960 29275
subst 30399 30400 30272 30405 30406
subst 30399 30272 28286 30288 30407
refl 30351
law 30409
subst 30398 30349 28286 30408 30410
subst 30355 30356 30035 30396 30411
* 690 30259
+ 30352 29272
= 30413 30414
spec 30389 960 30390
spec 30415 29812 30416
subst 30348 30351 30035 30412 30417
refl 30345
law 30419
subst 30347 30339 30035 30418 30420
+ 1 30342
= 30343 30422
= 30341 1
* 112 28277
* 127 28287
= 30426 1
* 329 628
spec 30227 628 30228
* 319 628
* 1645 627
* 1 627
= 30431 30432
refl 30430
law 30434
subst 30433 319 329 2944 30435
= 1 30431
spec 30240 628 30241
subst 30437 30430 30425 30438 30435
subst 30427 30430 30428 30436 30439
subst 30427 30428 28284 30429 30440
* 112 29716
* 127 28955
= 30443 282
refl 30442
law 30445
subst 30444 29716 28277 29731 30446
spec 29274 697 29275
subst 30424 30442 30425 30447 30448
subst 30424 30425 28284 30441 30449
refl 30340
law 30451
subst 30423 30338 28284 30450 30452
subst 30344 30345 30036 30421 30453
* 690 30325
+ 30341 29272
= 30455 30456
spec 30389 697 30390
spec 30457 29813 30458
subst 30337 30340 30036 30454 30459
refl 30119
law 30461
subst 30336 30117 30036 30460 30462
subst 30123 30124 30038 30334 30463
* 29816 1
+ 29272 28961
= 30465 30466
+ 6939 5
* 30468 1
+ 30386 59
= 30469 30470
all 30471
spec 80 959 929
spec 30472 705 30473
spec 30467 29814 30474
subst 30033 30119 30038 30464 30475
subst 30033 30038 29923 30116 30476
refl 30030
law 30478
subst 30032 30024 29923 30477 30479
+ 1 30027
= 30028 30481
= 30026 1
* 960 697
* 960 29813
+ 30484 30485
* 689 705
* 689 29817
+ 30487 30488
= 30489 1
+ 28280 30485
+ 28331 30488
= 30492 28379
= 30488 1
* 960 29812
+ 29168 30495
* 689 689
* 689 29816
+ 30497 30498
= 30499 1
+ 28282 30495
+ 28333 30498
= 30502 28387
= 30498 1
* 960 959
+ 30505 29051
* 689 690
* 689 704
+ 30507 30508
= 30509 1
+ 28286 29051
+ 28335 30508
= 30512 28479
= 30508 1
subst 30514 29045 28288 29050 29056
refl 30511
law 30516
subst 30513 29051 28288 30515 30517
+ 1 30508
= 30509 30519
= 30507 1
* 17 30167
* 112 30169
= 30523 284
refl 30522
law 30525
subst 30524 30167 28285 30192 30526
spec 29054 959 29055
subst 30521 30522 28286 30527 30528
refl 30506
law 30530
subst 30520 30505 28286 30529 30531
subst 30510 30511 29918 30518 30532
* 689 30202
+ 30507 29052
= 30534 30535
* 6938 8
* 6938 5
* 6938 1
+ 30538 30539
= 30537 30540
all 30541
spec 74 960 929
spec 30542 959 30543
spec 30536 705 30544
subst 30504 30506 29918 30533 30545
refl 30501
law 30547
subst 30503 30495 29918 30546 30548
+ 1 30498
= 30499 30550
= 30497 1
subst 30552 29147 28282 29167 29169
refl 30496
law 30554
subst 30551 29168 28282 30553 30555
subst 30500 30501 29919 30549 30556
* 689 30259
+ 30497 29052
= 30558 30559
spec 30542 960 30543
spec 30560 29812 30561
subst 30494 30496 29919 30557 30562
refl 30491
law 30564
subst 30493 30485 29919 30563 30565
+ 1 30488
= 30489 30567
= 30487 1
* 17 30289
* 112 30291
= 30571 284
refl 30570
law 30573
subst 30572 30289 28279 30314 30574
spec 29054 697 29055
subst 30569 30570 28280 30575 30576
refl 30486
law 30578
subst 30568 30484 28280 30577 30579
subst 30490 30491 29920 30566 30580
* 689 30325
+ 30487 29052
= 30582 30583
spec 30542 697 30543
spec 30584 29813 30585
subst 30483 30486 29920 30581 30586
refl 30025
law 30588
subst 30482 30023 29920 30587 30589
subst 30029 30030 29924 30480 30590
* 29817 1
+ 29052 30465
= 30592 30593
+ 6938 5
* 30595 1
+ 30539 59
= 30596 30597
all 30598
spec 80 960 929
spec 30599 29812 30600
spec 30594 29814 30601
subst 29917 30025 29924 30591 30602
subst 29917 29924 29826 30022 30603
refl 29914
law 30605
subst 29916 29908 29826 30604 30606
+ 1 29911
= 29912 30608
= 29910 1
* 697 29813
+ 29735 30611
* 705 29817
+ 28986 30613
= 30614 1
+ 28278 30611
+ 28291 30613
= 30617 28355
= 30613 1
* 697 29812
+ 29438 30620
* 705 689
* 705 29816
+ 30622 30623
= 30624 1
+ 28280 30620
+ 28331 30623
= 30627 28379
= 30623 1
+ 29634 29347
* 705 690
* 705 704
+ 30631 30632
= 30633 1
+ 28284 29347
+ 28325 30632
= 30636 28389
= 30632 1
subst 30638 29341 28286 29346 29352
refl 30635
law 30640
subst 30637 29347 28286 30639 30641
+ 1 30632
= 30633 30643
= 30631 1
subst 30645 29628 28284 29633 29635
refl 30630
law 30647
subst 30644 29634 28284 30646 30648
subst 30634 30635 29821 30642 30649
* 705 30202
+ 30631 29348
= 30651 30652
* 704 8
* 704 5
+ 30655 28961
= 30654 30656
all 30657
spec 74 697 929
spec 30658 959 30659
spec 30653 705 30660
subst 30629 30630 29821 30650 30661
refl 30626
law 30663
subst 30628 30620 29821 30662 30664
+ 1 30623
= 30624 30666
= 30622 1
subst 30668 29417 28280 29437 29439
refl 30621
law 30670
subst 30667 29438 28280 30669 30671
subst 30625 30626 29822 30665 30672
* 705 30259
+ 30622 29348
= 30674 30675
spec 30658 960 30659
spec 30676 29812 30677
subst 30619 30621 29822 30673 30678
refl 30616
law 30680
subst 30618 30611 29822 30679 30681
+ 1 30613
= 30614 30683
= 28986 1
subst 30685 29717 28278 29734 29736
refl 30612
law 30687
subst 30684 29735 28278 30686 30688
subst 30615 30616 29823 30682 30689
* 705 30325
+ 28986 29348
= 30691 30692
spec 30658 697 30659
spec 30693 29813 30694
subst 30610 30612 29823 30690 30695
refl 29909
law 30697
subst 30609 29907 29823 30696 30698
subst 29913 29914 29827 30607 30699
* 29818 1
+ 29348 30592
= 30701 30702
+ 704 5
* 30704 1
+ 28961 59
= 30705 30706
all 30707
spec 80 697 929
spec 30708 29813 30709
spec 30703 29814 30710
subst 29820 29909 29827 30700 30711
subst 29820 29827 28306 29906 30712
* 29814 7487
* 29818 603
= 30715 30701
* 3161 2907
* 3163 2909
= 30718 1
+ 697 959
+ 960 705
+ 30720 30721
+ 705 690
+ 689 704
+ 30723 30724
= 30725 1
+ 959 30721
+ 697 30727
+ 690 30724
+ 705 30729
= 30730 30325
+ 690 30259
+ 689 30202
= 30732 30733
+ 6939 8
+ 6939 1
+ 5 30736
= 30735 30737
all 30738
spec 34 959 929
spec 30739 960 30740
spec 30734 705 30741
refl 30728
law 30743
subst 30731 30727 29813 30742 30744
+ 30723 1
+ 705 30202
= 30746 30747
+ 30704 1
+ 704 8
= 30749 30750
all 30751
spec 23 697 929
spec 30752 959 30753
spec 30748 30721 30754
subst 30726 30728 29814 30745 30755
* 236 2907
* 234 2907
+ 30757 30758
* 234 2909
* 451 2909
+ 30760 30761
= 30762 1
+ 30720 30758
+ 30723 30761
= 30765 30746
= 30761 1
+ 305 300
+ 29058 18969
= 30769 1
+ 960 300
+ 689 18969
= 30772 30259
refl 30771
law 30774
subst 30773 300 705 28968 30775
+ 1 18969
= 30769 30777
refl 30768
law 30779
subst 30778 305 960 29061 30780
subst 30770 30771 30721 30776 30781
* 451 113
+ 29058 2582
= 30783 30784
spec 3209 17 3210
spec 30785 112 30786
subst 30767 30768 30721 30782 30787
refl 30764
law 30789
subst 30766 30758 30721 30788 30790
+ 1 30761
= 30762 30792
= 30760 1
+ 301 304
+ 300 29278
= 30796 1
+ 697 304
+ 705 29278
= 30799 30325
refl 30798
law 30801
subst 30800 304 959 29284 30802
+ 1 29278
= 30796 30804
refl 30795
law 30806
subst 30805 301 697 29356 30807
subst 30797 30798 30720 30803 30808
* 234 113
+ 300 3094
= 30810 30811
spec 3226 17 3227
spec 30812 112 30813
subst 30794 30795 30720 30809 30814
refl 30759
law 30816
subst 30793 30757 30720 30815 30817
subst 30763 30764 30722 30791 30818
spec 3236 2907 3243
subst 30719 30759 30722 30819 30820
subst 30719 30722 29814 30756 30821
* 3161 337
* 3163 220
= 30824 3234
refl 30823
law 30826
subst 30825 337 2907 2995 30827
= 603 2999
subst 30829 577 3161 3253 7638
subst 7633 30823 30717 30828 30830
subst 7633 30717 29814 30822 30831
refl 30714
law 30833
subst 30716 7487 29814 30832 30834
* 1 603
= 7826 30836
subst 30837 7487 29814 30832 7858
subst 24053 30714 29815 30835 30838
subst 24053 29815 28306 30713 30839
subst 24053 28306 24054 29811 30840
subst 24053 24054 7847 28276 30841
mp 7848 24052 30842
intro 30843
mp 942 30844 3014
intro 30845
mp 941 30846 3272
mp 7830 7842 30847
mp 607 929 30848
intro 30849
mp 7472 7822 30850
intro 30851
dne 30852
intro 30853
intro 30854
intro 30855
intro 30856
intro 30857
intro 30858
intro 30859
intro 30860
intro 30861
gen 30862
gen 30863
gen 30864
gen 30865
gen 30866
gen 30867
gen 30868
gen 30869
gen 30870
gen 30871
mp 626 7471 30872
intro 30873
= 5370 322
imp 30875 89
all 30876
imp 30877 89
= 4023 322
imp 30879 89
all 30880
imp 30881 89
imp 6341 4036
imp 30882 30883
spec 4051 265 4052
spec 30884 264 30885
mp 569 30886 929
= 5628 148
imp 30888 89
all 30889
imp 30890 89
imp 108 30891
imp 6841 30892
all 6899
spec 157 1 929
spec 156 5 30895
spec 30894 1 30896
spec 30893 5 30897
mp 195 30898 929
mp 195 30899 929
mp 30878 30887 30900
mp 4015 4016 30901
intro 30902
mp 5680 5682 30903
intro 30904
gen 30905
gen 30906
mp 572 30874 30907
intro 30908
imp 1113 89
spec 201 1 929
spec 200 5 30911
= 8 112
imp 30913 89
all 30914
imp 30915 89
imp 6843 30916
spec 197 5 929
spec 30917 1 30918
mp 191 30919 929
mp 195 30912 30920
spec 6514 1 6515
subst 1113 1 5 929 1115
mp 104 30922 30923
mp 108 929 30924
intro 30925
mp 30910 30921 30926
intro 30927
gen 30928
gen 30929
mp 563 30909 30930
intro 30931
= 25 18
imp 30933 89
all 30934
imp 30935 89
imp 121 519
imp 768 30937
spec 1506 5 1508
spec 30938 8 30939
= 392 159
imp 30941 89
all 30942
imp 30943 89
imp 177 519
imp 30944 30945
spec 1506 184 1508
spec 30946 5 30947
spec 1515 1 1516
spec 97 1 929
mp 97 30949 30950
mp 413 30948 30951
mp 363 30952 929
mp 396 30940 30953
= 8 8
spec 30934 1 929
refl 8
law 30957
mp 30955 30956 30958
intro 30959
mp 30936 30954 30960
intro 30961
gen 30962
gen 30963
mp 560 30932 30964
intro 30965
= 218 0
= 340 51
= 392 1364
imp 30969 89
all 30970
imp 30971 89
= 392 2780
imp 30973 89
all 30974
imp 30975 89
* 218 2780
= 392 30977
imp 30978 89
all 30979
imp 30980 89
= 377 51
imp 30982 89
all 30983
imp 30984 89
spec 172 51 929
= 377 376
imp 30987 89
all 30988
imp 30989 89
imp 418 418
imp 30990 30991
= 377 17
imp 30993 89
all 30994
imp 30995 89
imp 108 418
imp 30996 30997
all 30998
spec 125 376 929
spec 30999 376 31000
spec 30992 51 31001
spec 92 376 929
mp 30990 31002 31003
+ 51 51
+ 31005 1
= 31006 51
imp 31007 89
all 31008
imp 31009 89
= 377 31005
imp 31011 89
all 31012
imp 31013 89
= 31006 5
imp 31015 89
all 31016
imp 31017 89
imp 31018 418
imp 31014 31019
spec 30999 31005 31000
spec 31020 51 31021
= 376 31005
= 376 1
imp 31024 418
spec 110 376 929
spec 31025 31005 31026
= 1 31005
= 31005 1
+ 51 0
s 31030
= 31031 184
add0 51
law 31033
refl 31031
law 31035
subst 31032 31030 51 31034 31036
addS 51 0
law 31038
subst 31029 31031 376 31037 31039
refl 31005
law 31041
subst 31028 31005 376 31040 31042
mp 31023 31027 31043
mp 31014 31022 31044
+ 1364 30977
+ 31046 1
= 31047 51
imp 31048 89
all 31049
imp 31050 89
= 31006 31046
imp 31052 89
all 31053
imp 31054 89
* 236 338
+ 580 31056
= 31006 31057
imp 31058 89
all 31059
imp 31060 89
+ 31057 1
= 31062 5
imp 31063 89
all 31064
imp 31065 89
imp 31066 31018
imp 31061 31067
= 31006 17
imp 31069 89
all 31070
imp 31071 89
imp 108 31018
imp 31072 31073
all 31074
spec 125 31005 929
spec 31075 340 31076
spec 31068 51 31077
= 392 580
imp 31079 89
all 31080
imp 31081 89
+ 580 5
= 31006 31083
imp 31084 89
all 31085
imp 31086 89
imp 519 31087
imp 31082 31088
= 392 1360
imp 31090 89
all 31091
imp 31092 89
+ 51 17
+ 31094 1
+ 1360 5
= 31095 31096
imp 31097 89
all 31098
imp 31099 89
imp 108 31100
imp 31093 31101
all 31102
= 31095 135
imp 31104 89
all 31105
imp 31106 89
imp 108 31107
imp 768 31108
all 31109
all 31110
spec 144 51 929
spec 31111 338 31112
spec 31103 51 31113
spec 31089 339 31114
mp 30972 31115 929
mp 30981 31116 929
mp 31055 31078 31117
= 31046 1
imp 31119 31066
spec 110 340 929
spec 31120 51 31121
mp 30968 31122 929
mp 31051 31118 31123
mp 31010 31045 31124
mp 30985 31004 31125
mp 30985 30986 31126
intro 31127
dne 31128
intro 31129
= 392 3111
imp 31131 89
all 31132
imp 31133 89
imp 519 31134
imp 1531 31135
spec 526 127 929
spec 31136 269 31137
mp 764 31138 929
mp 30976 31139 929
mp 30981 31130 31140
intro 31141
= 392 591
imp 31143 89
all 31144
imp 31145 89
= 592 5
imp 31147 89
all 31148
imp 31149 89
imp 31150 519
imp 31146 31151
spec 1506 434 1508
spec 31152 127 31153
= 2 236
imp 31155 89
all 31156
imp 31157 89
spec 1515 218 1516
spec 97 218 929
mp 31158 31159 31160
mp 1552 31154 31161
mp 539 31162 929
mp 764 31142 31163
intro 31164
imp 203 89
spec 532 8 929
mp 31166 31167 929
mp 30976 31165 31168
intro 31169
spec 532 337 929
mp 541 31171 929
mp 30972 31170 31172
intro 31173
dne 31174
intro 31175
+ 51 2781
= 31177 51
= 1 236
refl 218
law 31180
subst 31179 218 0 929 31181
+ 51 2789
= 31183 1
= 31183 392
+ 51 2787
refl 31186
law 31187
subst 31185 2787 0 2901 31188
subst 31184 31030 51 31034 31189
subst 31178 0 218 31182 31190
subst 31119 342 51 31191 929
mp 30968 31176 31192
intro 31193
imp 31150 943
imp 2569 31195
spec 514 218 929
spec 31196 127 31197
mp 426 31198 929
mp 539 31199 929
mp 30967 31194 31200
intro 31201
intro 31202
intro 31203
intro 31204
intro 31205
intro 31206
gen 31207
gen 31208
gen 31209
gen 31210
gen 31211
gen 31212
mp 553 30966 31213
intro 31214
spec 526 1 929
spec 525 1 31216
spec 7800 1 7801
mp 97 31218 30950
subst 182 0 1 929 7805
mp 182 929 31220
intro 31221
mp 7724 31219 31222
mp 519 31217 31223
mp 519 31224 31223
intro 31225
gen 31226
mp 533 31215 31227
intro 31228
+ 5532 1
= 31230 69
imp 31231 89
all 31232
imp 31233 89
= 392 5532
imp 31235 89
all 31236
imp 31237 89
= 31230 5
imp 31239 89
all 31240
imp 31241 89
imp 31242 519
imp 31238 31243
spec 1506 5532 1508
spec 31244 59 31245
= 51 5532
= 51 1
imp 31248 519
spec 110 51 929
spec 31249 5532 31250
= 1 5532
refl 5532
law 31253
subst 31252 5532 51 5546 31254
mp 31247 31251 31255
mp 31238 31246 31256
= 31230 148
imp 31258 89
all 31259
imp 31260 89
imp 519 31261
imp 768 31262
= 392 127
imp 31264 89
all 31265
imp 31266 89
= 6439 287
imp 31268 89
all 31269
imp 31270 89
imp 108 31271
imp 31267 31272
all 31273
spec 6454 5 6455
spec 31274 51 31275
spec 31263 1 31276
mp 396 31277 929
mp 519 31278 929
mp 31234 31257 31279
intro 31280
intro 31281
gen 31282
gen 31283
mp 527 31229 31284
intro 31285
imp 183 945
imp 1647 31287
spec 370 5 929
spec 31288 1 31289
mp 263 31290 929
spec 7725 1 7726
= 392 495
imp 31293 89
all 31294
imp 31295 89
imp 6305 519
imp 31296 31297
spec 1506 6 1508
spec 31298 1 31299
= 2 17
imp 31301 89
all 31302
imp 31303 89
spec 1515 5 1516
spec 97 5 929
mp 31304 31305 31306
mp 30944 31300 31307
mp 177 31308 929
mp 519 31292 31309
mp 7723 31310 1116
intro 31311
mp 183 31291 31312
intro 31313
intro 31314
gen 31315
gen 31316
mp 515 31286 31317
intro 31318
intro 2630
mp 477 929 929
intro 31321
intro 31322
mp 479 929 31323
intro 31324
dne 31325
mp 477 31320 31326
intro 31327
mp 363 929 929
intro 31329
intro 31330
mp 479 929 31331
intro 31332
dne 31333
mp 363 31328 31334
intro 31335
mp 480 929 929
intro 31337
intro 31338
mp 482 929 31339
intro 31340
dne 31341
mp 480 31336 31342
intro 31343
mp 433 929 929
intro 31345
intro 31346
mp 482 929 31347
intro 31348
dne 31349
mp 433 31344 31350
intro 31351
mp 483 31352 929
intro 31353
intro 31354
intro 31355
intro 31356
intro 31357
gen 31358
gen 31359
gen 31360
gen 31361
gen 31362
gen 31363
mp 511 31319 31364
intro 31365
* 218 3351
+ 1364 31367
* 236 3351
+ 51 31369
= 31368 31370
imp 1671 1615
imp 31371 31372
imp 1647 31373
imp 1646 31374
imp 1586 31375
* 236 269
+ 580 31377
* 234 269
+ 51 31379
= 31378 31380
imp 1762 596
imp 31381 31382
imp 263 31383
imp 426 31384
imp 576 31385
all 31386
+ 3369 31379
+ 51 586
= 31388 31389
imp 1853 1809
imp 31390 31391
imp 263 31392
imp 1840 31393
imp 1584 31394
all 31395
all 31396
imp 433 939
imp 590 31398
imp 263 31399
imp 320 31400
imp 574 31401
all 31402
all 31403
all 31404
+ 51 3360
= 340 31406
imp 433 1979
imp 31407 31408
imp 263 31409
imp 320 31410
imp 1950 31411
all 31412
all 31413
all 31414
all 31415
spec 449 218 929
spec 31416 127 31417
spec 31405 112 31418
spec 31397 17 31419
spec 31387 5 31420
spec 31376 1 31421
mp 426 31422 929
mp 320 31423 929
mp 263 31424 929
mp 343 31425 929
mp 433 31426 929
intro 31427
* 218 1649
* 236 1652
+ 31429 31430
+ 1648 31431
+ 31432 0
* 236 1649
* 218 1652
+ 31434 31435
+ 1658 31436
+ 31437 51
= 31433 31438
imp 31439 31371
imp 1647 31440
imp 1646 31441
* 236 266
* 234 268
+ 31443 31444
+ 632 31445
+ 31446 0
* 234 266
* 236 268
+ 31448 31449
+ 635 31450
+ 31451 51
= 31447 31452
imp 31453 31381
imp 263 31454
imp 426 31455
all 31456
+ 31448 459
+ 1841 31458
+ 31459 0
+ 452 31444
+ 1845 31461
+ 31462 51
= 31460 31463
imp 31464 31390
imp 263 31465
imp 1840 31466
all 31467
all 31468
imp 463 590
imp 263 31470
imp 320 31471
all 31472
all 31473
all 31474
+ 324 1751
+ 323 31476
+ 31477 0
+ 1745 332
+ 330 31479
+ 31480 51
= 31478 31481
imp 31482 31407
imp 263 31483
imp 320 31484
all 31485
all 31486
all 31487
all 31488
spec 351 218 929
spec 31489 127 31490
spec 31475 112 31491
spec 31469 17 31492
spec 31457 5 31493
spec 31442 1 31494
mp 320 31495 929
mp 263 31496 929
mp 336 31497 929
mp 343 31428 31498
intro 31499
mp 477 31500 31326
intro 31501
mp 363 31502 31334
intro 31503
mp 480 31504 31342
intro 31505
mp 433 31506 31350
intro 31507
mp 483 31508 929
intro 31509
intro 31510
intro 31511
intro 31512
intro 31513
gen 31514
gen 31515
gen 31516
gen 31517
gen 31518
gen 31519
mp 494 31366 31520
intro 31521
= 377 220
imp 31523 89
all 31524
imp 31525 89
imp 30967 89
= 0 218
imp 31528 89
spec 7800 218 7801
mp 31158 31530 31160
subst 182 0 218 929 7805
mp 30967 929 31532
intro 31533
mp 31529 31531 31534
subst 2573 0 127 1078 31535
intro 31536
= 634 0
= 288 0
imp 183 30967
imp 31539 31540
spec 370 127 929
spec 31541 218 31542
= 1591 1
= 1 1585
refl 425
law 31546
subst 31545 425 634 3085 31547
subst 31544 425 0 929 31548
mp 31538 31543 31549
mp 31527 31550 929
mp 944 31537 31551
intro 31552
+ 1364 1
= 31554 51
imp 31555 89
all 31556
imp 31557 89
= 377 1364
imp 31559 89
all 31560
imp 31561 89
= 377 580
imp 31563 89
all 31564
imp 31565 89
+ 580 1
= 31567 5
imp 31568 89
all 31569
imp 31570 89
imp 31571 418
imp 31566 31572
spec 30999 338 31000
spec 31573 51 31574
spec 423 337 929
mp 31526 31576 929
mp 31562 31575 31577
= 31554 1364
imp 31579 89
all 31580
imp 31581 89
= 31567 580
imp 31583 89
all 31584
imp 31585 89
imp 31571 31571
imp 31586 31587
+ 1360 1
= 31589 17
imp 31590 89
all 31591
imp 31592 89
= 31589 5
imp 31594 89
all 31595
imp 31596 89
imp 108 31597
imp 31593 31598
all 31599
spec 125 338 929
spec 31600 338 31601
spec 31588 51 31602
= 338 338
imp 2779 31571
spec 110 338 929
spec 31605 338 31606
mp 31604 31607 3002
mp 31582 31603 31608
= 31554 31046
imp 31610 89
all 31611
imp 31612 89
= 31567 31057
imp 31614 89
all 31615
imp 31616 89
imp 31066 31571
imp 31617 31618
spec 31600 340 31601
spec 31619 51 31620
= 340 340
spec 31611 339 929
refl 340
law 31624
mp 31622 31623 31625
intro 31626
mp 31613 31621 31627
mp 31051 31628 31123
mp 31558 31609 31629
mp 31558 31578 31630
mp 30985 30986 31631
intro 31632
dne 31633
intro 31634
mp 30968 31635 31192
intro 31636
mp 31527 31553 31637
intro 31638
= 377 242
imp 31640 89
all 31641
imp 31642 89
imp 2626 31643
imp 2555 31644
spec 384 112 929
spec 31645 17 31646
mp 320 31647 929
mp 433 31648 929
mp 31526 31639 31649
intro 31650
intro 31651
intro 31652
intro 31653
intro 31654
gen 31655
gen 31656
gen 31657
gen 31658
gen 31659
gen 31660
mp 450 31522 31661
intro 31662
s 5532
+ 31664 1
= 31665 264
imp 31666 89
all 31667
imp 31668 89
= 377 31664
imp 31670 89
all 31671
imp 31672 89
= 31665 5
imp 31674 89
all 31675
imp 31676 89
imp 31677 418
imp 31673 31678
spec 30999 31664 31000
spec 31679 265 31680
= 376 31664
spec 31025 31664 31026
= 1 31664
= 31664 1
= 31664 184
refl 31664
law 31687
subst 31686 5532 51 5546 31688
subst 31685 376 31005 31043 31689
subst 31684 31664 31005 31690 31688
subst 31024 31005 31664 31691 31043
mp 31682 31683 31692
mp 31673 31681 31693
= 31665 322
imp 31695 89
all 31696
imp 31697 89
imp 6341 31677
imp 31698 31699
= 31665 17
imp 31701 89
all 31702
imp 31703 89
imp 108 31677
imp 31704 31705
all 31706
spec 125 31664 929
spec 31707 265 31708
spec 31700 265 31709
= 31665 69
imp 31711 89
all 31712
imp 31713 89
imp 519 31714
imp 4381 31715
imp 30996 31716
= 377 112
imp 31718 89
all 31719
imp 31720 89
s 6438
+ 31722 1
= 31723 148
imp 31724 89
all 31725
imp 31726 89
imp 108 31727
imp 396 31728
imp 31721 31729
all 31730
all 31731
spec 408 51 929
spec 31732 1 31733
spec 31731 51 31734
spec 31717 1 31735
mp 418 31736 929
spec 413 0 929
mp 4381 31737 31738
= 392 376
imp 31740 89
all 31741
imp 31742 89
imp 418 519
imp 31743 31744
spec 1506 376 1508
spec 31745 1 31746
spec 102 51 929
mp 31743 31747 31748
mp 418 31749 929
mp 519 31739 31750
mp 31669 31710 31751
= 265 265
spec 6387 265 6388
refl 265
law 31755
mp 31753 31754 31756
mp 6431 31752 31757
mp 31669 31694 31758
intro 31759
gen 31760
mp 424 31663 31761
intro 31762
gen 30951
mp 414 31763 31764
intro 31765
= 398 4683
imp 31767 89
all 31768
imp 31769 89
* 434 112
= 6873 31771
imp 31772 89
all 31773
imp 31774 89
+ 31771 1
= 31776 5
imp 31777 89
all 31778
imp 31779 89
imp 31780 6881
imp 31775 31781
s 7222
+ 31783 1
= 31784 17
imp 31785 89
all 31786
imp 31787 89
= 31784 5
imp 31789 89
all 31790
imp 31791 89
imp 108 31792
imp 31788 31793
all 31794
* 495 5
spec 125 735 929
spec 31795 31796 31797
spec 31782 70 31798
+ 146 51
+ 31800 1
= 31801 4683
imp 31802 89
all 31803
imp 31804 89
= 398 31800
imp 31806 89
all 31807
imp 31808 89
+ 4714 51
= 6873 31810
imp 31811 89
all 31812
imp 31813 89
+ 31810 1
= 31815 5
imp 31816 89
all 31817
imp 31818 89
imp 31819 6881
imp 31814 31820
+ 148 51
spec 31795 31822 31797
spec 31821 31796 31823
= 735 31822
= 397 1
imp 31826 6881
spec 110 735 929
spec 31827 31822 31828
+ 51 784
= 1 31800
= 31800 1
+ 784 51
+ 781 1
+ 1 781
= 31834 31835
spec 15 784 929
spec 31836 51 31837
= 31800 4277
spec 2942 5 2943
refl 31822
law 31841
subst 31839 148 784 31840 31842
subst 31832 31833 31830 31838 31843
subst 31831 31822 31830 31844 31842
s 784
+ 781 51
= 1 31847
= 31847 1
+ 784 0
s 31850
+ 781 0
s 31852
= 31853 184
add0 784
law 31855
refl 31851
law 31857
subst 31854 31850 784 31856 31858
addS 784 0
law 31860
subst 31849 31851 31846 31859 31861
refl 31833
law 31863
subst 31848 31833 31846 31862 31864
= 397 184
refl 735
law 31867
subst 31866 148 784 31840 31868
subst 31826 31846 31833 31865 31869
subst 31826 31833 31830 31838 31870
subst 31826 31830 31822 31845 31871
mp 31825 31829 31872
mp 31809 31824 31873
+ 146 17
+ 31875 1
= 31876 4683
imp 31877 89
all 31878
imp 31879 89
= 31801 31875
imp 31881 89
all 31882
imp 31883 89
+ 4714 112
= 31815 31885
imp 31886 89
all 31887
imp 31888 89
+ 31885 1
= 31890 5
imp 31891 89
all 31892
imp 31893 89
imp 31894 31819
imp 31889 31895
+ 7222 51
+ 31897 1
= 31898 17
imp 31899 89
all 31900
imp 31901 89
= 31898 5
imp 31903 89
all 31904
imp 31905 89
imp 108 31906
imp 31902 31907
all 31908
+ 148 5
spec 125 31822 929
spec 31909 31910 31911
spec 31896 31796 31912
= 147 146
imp 31914 89
all 31915
imp 31916 89
+ 4714 1
= 31918 4714
imp 31919 89
all 31920
imp 31921 89
+ 4714 5
= 31815 31923
imp 31924 89
all 31925
imp 31926 89
imp 519 31927
imp 31922 31928
+ 7222 1
= 31930 7222
imp 31931 89
all 31932
imp 31933 89
+ 7222 17
+ 31935 1
+ 7222 5
= 31936 31937
imp 31938 89
all 31939
imp 31940 89
imp 108 31941
imp 31934 31942
all 31943
* 234 218
+ 31945 1
= 31946 112
imp 31947 89
all 31948
imp 31949 89
+ 31945 17
+ 31951 1
= 31952 135
imp 31953 89
all 31954
imp 31955 89
imp 108 31956
imp 31950 31957
all 31958
all 31959
spec 144 148 929
spec 31960 148 31961
spec 31944 51 31962
spec 31929 5 31963
spec 92 148 929
mp 31917 31964 31965
mp 396 31966 929
mp 31884 31913 31967
= 31910 31796
= 31875 1
imp 31970 31894
spec 110 31910 929
spec 31971 31796 31972
+ 5 784
= 1 4683
= 4683 1
* 427 5
* 1665 17
= 31978 1
+ 5534 148
+ 6438 146
= 31981 1
+ 5 148
+ 17 146
= 31984 25
refl 31983
law 31986
subst 31985 148 784 31840 31987
+ 1 146
= 31981 31989
spec 56 5 929
refl 31980
law 31992
subst 31990 5534 5 31991 31993
subst 31982 31983 31974 31988 31994
* 1665 1
+ 55 282
= 31996 31997
spec 5155 112 5156
spec 31998 5 31999
subst 31979 31980 31974 31995 32000
= 4683 1651
= 386 1
+ 112 51
spec 2993 51 2994
+ 127 51
= 1 32006
= 32006 1
s 1128
s 1109
= 32010 184
refl 32009
law 32012
subst 32011 1128 112 1173 32013
addS 112 0
law 32015
subst 32008 32009 495 32014 32016
refl 32004
law 32018
subst 32007 32004 495 32017 32019
subst 32003 32004 427 32005 32020
refl 31796
law 32022
subst 32002 495 427 32021 32023
subst 31976 31977 31974 32001 32024
subst 31975 31796 31974 32025 32023
+ 784 5
spec 31836 5 31837
= 31875 42
refl 31910
law 32030
subst 32029 148 784 31840 32031
subst 31970 32027 31974 32028 32032
subst 31970 31974 31796 32026 32033
mp 31969 31973 32034
mp 31880 31968 32035
mp 31805 31874 32036
mp 31770 31799 32037
= 31776 287
imp 32039 89
all 32040
imp 32041 89
imp 121 32042
imp 6793 32043
* 534 17
+ 32045 1
= 32046 281
imp 32047 89
all 32048
imp 32049 89
imp 108 32050
imp 539 32051
all 32052
* 591 17
+ 32054 1
= 32055 148
imp 32056 89
all 32057
imp 32058 89
imp 108 32059
imp 6812 32060
all 32061
all 32062
spec 157 495 929
spec 32063 17 32064
spec 32053 5 32065
spec 32044 1 32066
mp 391 32067 929
mp 108 32068 929
mp 4688 32038 32069
intro 32070
intro 32071
intro 32072
gen 32073
gen 32074
gen 32075
gen 32076
mp 409 31766 32077
intro 32078
= 355 18
imp 32080 89
all 32081
imp 32082 89
= 377 354
imp 32084 89
all 32085
imp 32086 89
s 31094
= 377 32088
imp 32089 89
all 32090
imp 32091 89
+ 32088 1
= 32093 5
imp 32094 89
all 32095
imp 32096 89
imp 32097 418
imp 32092 32098
s 392
spec 30999 32100 31000
spec 32099 8 32101
= 376 32100
spec 31025 32100 31026
= 1 31031
= 31031 1
subst 32106 376 31005 31043 31037
subst 32105 31031 31005 32107 31036
subst 31024 31005 31031 32108 31043
subst 32103 0 1 1116 32109
mp 32103 32104 32110
mp 32087 32102 32111
= 32093 112
imp 32113 89
all 32114
imp 32115 89
imp 121 32097
imp 32116 32117
= 429 17
imp 32119 89
all 32120
imp 32121 89
= 429 5
imp 32123 89
all 32124
imp 32125 89
imp 108 32126
imp 32122 32127
all 32128
spec 125 32100 929
spec 32129 5 32130
spec 32118 8 32131
mp 359 32132 929
= 5 8
spec 6514 8 6515
= 17 25
= 1 2357
refl 2505
law 32138
subst 32137 2505 5 2523 32139
subst 32136 0 1 1116 32140
mp 32134 32135 32141
mp 30936 32133 32142
mp 32083 32112 32143
intro 32144
mp 182 32145 2552
intro 32146
= 355 112
imp 32148 89
all 32149
imp 32150 89
imp 32151 1675
spec 365 5 929
spec 32152 1 32153
mp 359 32154 929
mp 363 32147 32155
intro 32156
intro 32157
gen 32158
gen 32159
mp 385 32079 32160
intro 32161
imp 367 89
= 64 0
spec 370 1 929
spec 369 5 32165
= 2816 1
= 1 69
refl 59
law 32169
subst 32168 59 64 2847 32170
subst 32167 59 0 929 32171
mp 32164 32166 32172
= 0 5
spec 7725 5 7726
mp 396 32175 30953
= 1 17
refl 5
law 32178
subst 32177 5 0 929 32179
mp 32174 32176 32180
intro 32181
mp 32163 32173 32182
intro 32183
intro 32184
gen 32185
gen 32186
mp 375 32162 32187
intro 32188
spec 189 1 929
mp 183 32190 929
* 0 184
= 207 32192
* 112 184
= 32194 32192
= 112 0
imp 32195 32196
* 127 184
= 32198 208
= 127 5
imp 32199 32200
all 32201
spec 216 17 929
spec 32202 0 32203
spec 32197 1 32204
mp 32193 32205 929
intro 32206
* 112 6
= 32208 1
= 319 1
* 0 6
= 1 32211
spec 49 184 929
refl 32192
law 32214
subst 32212 32192 0 32213 32215
subst 32210 0 32192 32216 929
= 32208 284
subst 32177 5 184 929 32179
refl 207
law 32220
subst 32218 184 5 32219 32221
subst 32209 69 32192 32217 32222
mp 32193 32207 32223
mp 945 929 32224
intro 32225
gen 32226
mp 187 32191 32227
intro 32228
dne 32229
intro 32230
intro 32231
gen 32232
gen 32233
mp 371 32189 32234
intro 32235
= 7 354
imp 32237 89
all 32238
imp 32239 89
= 160 32088
imp 32241 89
all 32242
imp 32243 89
imp 32097 177
imp 32244 32245
spec 6308 32100 6309
spec 32246 5 32247
= 8 353
imp 32249 89
all 32250
imp 32251 89
spec 166 1 929
spec 165 392 32253
= 4277 392
spec 32250 51 929
mp 32255 32256 5573
intro 32257
mp 32252 32254 32258
mp 32240 32248 32259
mp 359 32260 929
intro 32261
gen 32262
gen 32263
mp 366 32236 32264
intro 32265
* 218 0
+ 339 32267
+ 338 32268
+ 32269 0
* 236 0
+ 30977 32271
+ 1364 32272
+ 32273 0
= 32274 1
+ 341 2326
+ 0 32276
+ 32277 51
* 236 2780
+ 32279 32267
+ 0 32280
+ 32281 51
= 32282 1
* 1 989
* 1 696
+ 32285 4229
+ 32285 32286
+ 32284 32287
+ 51 32288
+ 51 32279
= 1 32290
= 32290 392
= 32279 1
* 218 2806
* 236 11479
= 32295 1
* 218 265
* 218 2805
+ 32297 32298
* 236 264
* 236 11478
+ 32300 32301
= 32302 1
+ 32284 32298
* 5 693
+ 32305 32301
+ 32305 1
= 32306 32307
= 32301 1
* 218 64
* 218 2804
+ 32310 32311
* 236 2816
* 236 11477
+ 32313 32314
= 32315 1
+ 32285 32311
* 5 697
+ 32318 32314
+ 32318 1
= 32319 32320
= 32314 1
+ 32310 4104
+ 32313 4116
= 32324 1
+ 32285 4104
+ 32318 4116
= 32327 32320
= 4116 1
= 29752 70
refl 4281
law 32331
subst 32330 281 696 17817 32332
* 696 5
spec 17810 5 17811
= 29759 1651
refl 4297
law 32337
subst 32336 281 696 17817 32338
= 1 29759
spec 17824 5 17825
subst 32340 4297 4104 32341 32338
subst 32329 4297 32334 32339 32342
subst 32329 32334 4281 32335 32343
subst 32329 4281 4229 32333 32344
refl 32326
law 32346
subst 32328 4104 4229 32345 32347
+ 1 4116
= 32324 32349
= 32313 1
* 1 281
* 5 301
= 32353 59
refl 32352
law 32355
subst 32354 281 696 17817 32356
* 989 5
spec 18296 5 18297
* 288 5
* 3111 17
= 32361 1651
refl 32360
law 32363
subst 32362 288 989 18302 32364
= 1 32361
spec 4308 5 18307
subst 32366 32360 32310 32367 32364
subst 32351 32360 32358 32365 32368
subst 32351 32358 32352 32359 32369
subst 32351 32352 32285 32357 32370
refl 32323
law 32372
subst 32350 32310 32285 32371 32373
subst 32325 32326 32286 32348 32374
* 236 2819
+ 32313 2568
= 32376 32377
spec 3097 64 3098
spec 32378 264 32379
subst 32322 32323 32286 32375 32380
refl 32317
law 32382
subst 32321 32311 32286 32381 32383
+ 1 32314
= 32315 32385
refl 32312
law 32387
subst 32386 32310 32285 32371 32388
subst 32316 32317 32287 32384 32389
spec 32378 2804 32379
subst 32309 32312 32287 32390 32391
refl 32304
law 32393
subst 32308 32298 32287 32392 32394
+ 1 32301
= 32302 32396
= 32300 1
* 1 288
* 5 3111
= 32400 59
refl 32399
law 32402
subst 32401 288 989 18302 32403
* 989 1
spec 18296 1 18297
* 288 1
* 3111 5
= 32408 64
refl 32407
law 32410
subst 32409 288 989 18302 32411
= 1 32408
spec 4308 1 18307
subst 32413 32407 32297 32414 32411
subst 32398 32407 32405 32412 32415
subst 32398 32405 32399 32406 32416
subst 32398 32399 32284 32404 32417
refl 32299
law 32419
subst 32397 32297 32284 32418 32420
subst 32303 32304 32288 32395 32421
* 236 5370
+ 32300 2568
= 32423 32424
spec 3097 265 3098
spec 32425 2805 32426
subst 32296 32299 32288 32422 32427
= 32279 2568
refl 341
law 32430
subst 32429 269 2806 2897 32431
subst 32293 32294 32288 32428 32432
refl 342
law 32434
subst 32292 341 32288 32433 32435
subst 32291 342 32289 32436 32435
+ 32288 51
+ 32318 29713
+ 32318 32439
+ 32305 32440
+ 32441 51
= 32442 1
+ 51 32287
+ 32284 32444
+ 32305 392
+ 51 32307
= 32446 32447
+ 29141 8
+ 29141 1
+ 5 32450
= 32449 32451
all 32452
spec 34 32284 929
spec 32453 51 32454
spec 32448 32287 32455
+ 32287 51
+ 32284 32457
+ 32440 51
+ 32305 32459
= 32460 32307
= 32459 1
+ 51 32286
+ 32285 32463
+ 32318 392
+ 51 32320
= 32465 32466
+ 29040 8
+ 29040 1
+ 5 32469
= 32468 32470
all 32471
spec 34 32285 929
spec 32472 51 32473
spec 32467 32286 32474
+ 32286 51
+ 32285 32476
+ 32439 51
+ 32318 32478
= 32479 32320
= 32478 1
+ 32285 4230
spec 32467 4229 32474
+ 32285 4235
+ 29713 51
+ 32318 32485
= 32486 32320
+ 29713 1
+ 1 29713
= 32488 32489
spec 15 4229 929
spec 32490 51 32491
refl 32484
law 32493
subst 32487 4235 4230 32492 32494
+ 32439 1
+ 32318 32488
= 32496 32497
+ 29040 5
+ 32499 1
= 32500 32468
all 32501
spec 23 32285 929
spec 32502 4229 32503
spec 32498 51 32504
subst 32481 32484 32482 32495 32505
subst 32481 32482 32463 32483 32506
refl 32477
law 32508
subst 32480 32476 32463 32507 32509
+ 32440 1
+ 32318 32496
= 32511 32512
spec 32502 32286 32503
spec 32513 51 32514
subst 32462 32477 32464 32510 32515
subst 32462 32464 32444 32475 32516
refl 32458
law 32518
subst 32461 32457 32444 32517 32519
+ 32441 1
+ 32305 32511
= 32521 32522
+ 29141 5
+ 32524 1
= 32525 32449
all 32526
spec 23 32284 929
spec 32527 32287 32528
spec 32523 51 32529
subst 32443 32458 32445 32520 32530
subst 32443 32445 32289 32456 32531
= 32282 4277
= 32281 1
+ 0 32288
spec 3 32288 929
= 32281 2
= 32280 1
+ 32288 0
add0 32288
law 32540
+ 32288 2326
+ 32441 32267
= 32543 32521
mul0 127
law 32545
refl 32542
law 32547
subst 32544 2326 0 32546 32548
+ 1 32267
= 32280 32550
refl 32276
law 32552
subst 32551 341 32288 32433 32553
subst 32538 32542 32539 32549 32554
subst 32538 32539 32288 32541 32555
refl 32277
law 32557
subst 32537 32276 32288 32556 32558
subst 32534 32535 32288 32536 32559
refl 32278
law 32561
subst 32533 32277 32288 32560 32562
subst 32283 32438 32289 32532 32563
subst 32283 32289 342 32437 32564
+ 32269 334
+ 32277 327
= 32566 32567
+ 322 264
* 236 32569
+ 2816 69
* 218 32571
+ 32570 32572
+ 1658 32573
+ 32273 32574
* 218 32569
* 236 32571
+ 32576 32577
+ 1648 32578
+ 32281 32579
= 32575 32580
+ 32579 1
+ 32574 51
= 32582 32583
+ 32273 1
= 32585 32282
imp 32584 32586
imp 32581 32587
* 234 0
+ 31056 32589
+ 580 32590
* 234 323
* 236 330
+ 32592 32593
+ 635 32594
+ 32591 32595
* 234 338
+ 32597 32271
+ 0 32598
* 236 323
* 234 330
+ 32600 32601
+ 632 32602
+ 32599 32603
= 32596 32604
+ 32603 1
+ 32595 5
= 32606 32607
+ 32591 1
+ 32599 5
= 32609 32610
imp 32608 32611
imp 32605 32612
all 32613
* 234 1364
* 451 0
+ 32615 32616
+ 1360 32617
+ 32618 17
* 451 1364
+ 32620 32589
+ 0 32621
* 234 1648
* 451 1658
+ 32623 32624
+ 1589 32625
+ 32622 32626
= 32619 32627
+ 32626 1
= 32629 18
+ 32618 1
+ 32622 5
= 32631 32632
imp 32630 32633
imp 32628 32634
all 32635
all 32636
+ 581 1233
+ 578 32638
+ 32639 17
+ 583 32616
+ 0 32641
+ 32642 112
= 32640 32643
+ 32639 1
+ 32642 5
= 32645 32646
imp 222 32647
imp 32644 32648
all 32649
all 32650
all 32651
* 453 1360
* 597 0
+ 32653 32654
+ 1359 32655
+ 32656 17
= 32657 220
+ 32656 1
= 32659 224
imp 222 32660
imp 32658 32661
all 32662
all 32663
all 32664
all 32665
spec 232 32269 929
spec 32666 32277 32667
spec 32652 327 32668
spec 32637 334 32669
spec 32614 51 32670
spec 32588 0 32671
+ 32268 333
+ 32276 326
= 32673 32674
+ 338 330
+ 0 323
= 32676 32677
+ 1364 1658
+ 0 1648
= 32679 32680
+ 32272 1
+ 32280 32578
= 32682 32683
+ 1658 1
+ 32273 32685
= 32686 32580
imp 32684 32687
imp 32681 32688
+ 580 635
+ 0 632
= 32690 32691
+ 32590 1
+ 32598 5
= 32693 32694
+ 635 1
+ 32591 32696
+ 632 5
+ 32599 32698
= 32697 32699
imp 32695 32700
imp 32692 32701
all 32702
+ 1360 1592
+ 0 1589
= 32704 32705
+ 32617 1
= 32707 18
+ 1592 1
+ 32618 32709
+ 0 17
+ 1589 5
+ 32711 32712
= 32710 32713
imp 32708 32714
imp 32706 32715
all 32716
all 32717
+ 578 641
+ 0 629
= 32719 32720
+ 578 112
+ 641 1
+ 32722 32723
+ 629 5
+ 32711 32725
= 32724 32726
imp 222 32727
imp 32721 32728
all 32729
all 32730
all 32731
+ 1359 127
+ 0 1588
= 32733 32734
+ 1359 112
+ 32736 128
+ 1588 5
+ 32711 32738
= 32737 32739
imp 222 32740
imp 32735 32741
all 32742
all 32743
all 32744
all 32745
+ 1395 127
+ 0 218
= 32747 32748
+ 1395 112
+ 32750 128
+ 32711 242
= 32751 32752
imp 222 32753
imp 32749 32754
all 32755
all 32756
all 32757
all 32758
all 32759
+ 1429 127
= 32761 237
+ 1429 112
+ 32763 128
= 32764 243
imp 222 32765
imp 32762 32766
all 32767
all 32768
all 32769
all 32770
all 32771
all 32772
spec 253 338 929
spec 32773 0 32774
spec 32760 323 32775
spec 32746 330 32776
spec 32732 32268 32777
spec 32718 32276 32778
spec 32703 326 32779
spec 32689 333 32780
+ 323 0
+ 330 338
= 32782 32783
+ 1648 1
+ 1658 1364
= 32785 32786
+ 1 1648
= 32679 32788
imp 32787 32789
+ 632 1
+ 635 5
= 32791 32792
+ 5 635
+ 1 632
= 32794 32795
imp 32793 32796
all 32797
+ 1589 1
= 32799 18
+ 1 1589
= 255 32801
imp 32800 32802
all 32803
all 32804
spec 261 323 929
spec 32805 330 32806
spec 32798 338 32807
spec 32790 0 32808
+ 631 265
+ 32810 0
+ 992 282
* 128 128
+ 32812 32813
= 32811 32814
imp 2555 32815
spec 273 112 929
spec 32816 17 32817
mp 320 32818 929
mp 32784 32809 32819
mp 32678 32781 32820
= 32674 32673
+ 32280 1
+ 32272 32573
= 32823 32824
= 32824 32823
imp 32825 32826
+ 32598 1
+ 32590 5
= 32828 32829
= 32829 32828
imp 32830 32831
all 32832
+ 32621 1
= 32834 18
= 18 32834
imp 32835 32836
all 32837
all 32838
spec 279 32276 929
spec 32839 32268 32840
spec 32833 333 32841
spec 32827 326 32842
+ 269 268
+ 0 266
= 32844 32845
= 579 3048
= 237 3050
+ 2780 1
+ 0 32569
= 32849 32850
+ 32576 2568
+ 32280 32852
+ 32570 288
+ 32272 32854
= 32853 32855
imp 32851 32856
imp 32848 32857
= 577 3161
+ 338 1
+ 0 5
= 32860 32861
+ 3111 3094
+ 32598 32863
+ 3093 2568
+ 32590 32865
= 32864 32866
imp 32862 32867
imp 32859 32868
all 32869
= 464 3163
= 31554 18
+ 32620 305
+ 3093 2582
+ 32873 32874
* 451 17
+ 32615 32876
+ 3223 3094
+ 32877 32878
= 32875 32879
imp 32872 32880
imp 32871 32881
all 32882
all 32883
= 970 7538
* 453 112
+ 32886 32876
+ 3223 3206
+ 32887 32888
+ 29058 18804
+ 2418 2582
+ 32890 32891
= 32889 32892
imp 222 32893
imp 32885 32894
all 32895
all 32896
all 32897
+ 597 127
= 32899 7543
* 597 112
+ 32901 18804
+ 287 1236
+ 32902 32903
+ 32886 2420
+ 11552 282
+ 32905 32906
= 32904 32907
imp 222 32908
imp 32900 32909
all 32910
all 32911
all 32912
all 32913
+ 668 127
+ 597 218
= 32915 32916
* 668 112
+ 32918 2420
+ 32919 289
* 668 17
+ 32901 32921
+ 32922 283
= 32920 32923
imp 222 32924
imp 32917 32925
all 32926
all 32927
all 32928
all 32929
all 32930
+ 655 127
= 32932 237
* 655 112
+ 32934 301
+ 32935 289
* 655 17
+ 304 32937
+ 32938 283
= 32936 32939
imp 222 32940
imp 32933 32941
all 32942
all 32943
all 32944
all 32945
all 32946
all 32947
spec 317 218 929
spec 32948 127 32949
spec 32931 218 32950
spec 32914 127 32951
spec 32898 269 32952
spec 32884 0 32953
spec 32870 266 32954
spec 32858 268 32955
mp 32847 32956 3141
+ 32569 1
+ 32571 2780
= 32958 32959
+ 2780 32571
+ 1 32569
= 32961 32962
imp 32960 32963
+ 323 1
+ 330 5
= 32965 32966
+ 5 330
+ 1 323
= 32968 32969
imp 32967 32970
all 32971
= 32785 18
= 255 32788
imp 32973 32974
all 32975
all 32976
spec 261 266 929
spec 32977 268 32978
spec 32972 269 32979
spec 32964 0 32980
+ 1649 0
+ 1652 3351
= 32982 32983
imp 1647 32984
spec 273 5 929
spec 32985 1 32986
mp 263 32987 929
mp 271 32981 32988
mp 32846 32957 32989
mp 32822 32843 32990
mp 32675 32821 32991
mp 32568 32672 32992
mp 336 32993 929
subst 32275 32278 342 32565 32994
* 1 776
* 5 776
+ 32997 2786
+ 32996 32998
+ 32996 32999
+ 4223 33000
= 1 32274
+ 33001 0
add0 33001
law 33004
= 32274 1195
= 32273 1
+ 32996 32997
+ 32996 33008
+ 4223 33009
+ 2786 33010
* 5 692
* 17 692
+ 33012 33013
+ 33012 33014
+ 4229 33015
+ 2799 33016
= 33017 1
+ 32997 2785
+ 32996 33019
+ 32996 33020
+ 4223 33021
+ 322 33022
+ 33013 2798
+ 33012 33024
+ 33012 33025
+ 4229 33026
+ 321 33027
= 33028 1
+ 322 33021
+ 4223 33030
+ 321 33026
+ 4229 33032
= 33033 4238
= 33032 1
+ 322 33020
+ 32996 33036
+ 321 33025
+ 33012 33038
+ 33012 1
= 33039 33040
= 33038 1
+ 322 33019
+ 32996 33043
+ 321 33024
+ 33012 33045
= 33046 33040
+ 33013 1
+ 321 33048
+ 33013 5040
= 33049 33050
+ 5 4017
= 2921 33052
all 33053
spec 34 322 929
spec 33054 32997 33055
spec 33051 2785 33056
refl 33044
law 33058
subst 33047 33043 32998 33057 33059
+ 321 33040
+ 33012 5040
= 33061 33062
spec 33054 32996 33055
spec 33063 33019 33064
subst 33042 33044 32999 33060 33065
refl 33037
law 33067
subst 33041 33036 32999 33066 33068
spec 33063 33020 33064
subst 33035 33037 33000 33069 33070
refl 33031
law 33072
subst 33034 33030 33000 33071 33073
+ 321 4238
+ 4229 5040
= 33075 33076
spec 33054 4223 33055
spec 33077 33021 33078
subst 33029 33031 33001 33074 33079
+ 2785 33010
+ 322 33081
+ 2798 33016
+ 321 33083
= 33084 5040
= 33083 1
+ 32997 2784
+ 32996 33087
+ 32996 33088
+ 4223 33089
+ 329 33090
+ 33013 2797
+ 33012 33092
+ 33012 33093
+ 4229 33094
+ 1657 33095
= 33096 1
+ 329 33089
+ 4223 33098
+ 1657 33094
+ 4229 33100
= 33101 4238
= 33100 1
+ 329 33088
+ 32996 33104
+ 1657 33093
+ 33012 33106
= 33107 33040
= 33106 1
+ 329 33087
+ 32996 33110
+ 1657 33092
+ 33012 33112
= 33113 33040
+ 1657 33048
+ 33013 2916
= 33115 33116
+ 634 8
+ 5 5997
= 33118 33119
all 33120
spec 34 329 929
spec 33121 32997 33122
spec 33117 2784 33123
refl 33111
law 33125
subst 33114 33110 33019 33124 33126
+ 1657 33040
+ 33012 2916
= 33128 33129
spec 33121 32996 33122
spec 33130 33087 33131
subst 33109 33111 33020 33127 33132
refl 33105
law 33134
subst 33108 33104 33020 33133 33135
spec 33130 33088 33131
subst 33103 33105 33021 33136 33137
refl 33099
law 33139
subst 33102 33098 33021 33138 33140
+ 1657 4238
+ 4229 2916
= 33142 33143
spec 33121 4223 33122
spec 33144 33089 33145
subst 33097 33099 33022 33141 33146
+ 2784 33010
+ 329 33148
+ 2797 33016
+ 1657 33150
= 33151 2916
= 33150 1
+ 32997 321
+ 32996 33154
+ 32996 33155
+ 4223 33156
+ 329 33157
+ 33013 631
+ 33012 33159
+ 33012 33160
+ 4229 33161
+ 1657 33162
= 33163 1
+ 329 33156
+ 4223 33165
+ 1657 33161
+ 4229 33167
= 33168 4238
= 33167 1
+ 329 33155
+ 32996 33171
+ 1657 33160
+ 33012 33173
= 33174 33040
= 33173 1
+ 329 33154
+ 32996 33177
+ 1657 33159
+ 33012 33179
= 33180 33040
spec 33117 321 33123
refl 33178
law 33183
subst 33181 33177 33087 33182 33184
spec 33130 33154 33131
subst 33176 33178 33088 33185 33186
refl 33172
law 33188
subst 33175 33171 33088 33187 33189
spec 33130 33155 33131
subst 33170 33172 33089 33190 33191
refl 33166
law 33193
subst 33169 33165 33089 33192 33194
spec 33144 33156 33145
subst 33164 33166 33090 33195 33196
+ 321 33010
+ 329 33198
+ 631 33016
+ 1657 33200
= 33201 2916
= 33200 1
+ 321 33009
+ 4223 33204
+ 631 33015
+ 4229 33206
= 33207 4238
= 33206 1
+ 321 33008
+ 32996 33210
+ 631 33014
+ 33012 33212
= 33213 33040
= 33212 1
+ 321 32997
+ 32996 33216
+ 631 33013
+ 33012 33218
= 33219 33040
= 4017 2940
spec 15 321 929
spec 33221 32997 33222
refl 33217
law 33224
subst 33220 33216 33154 33223 33225
+ 631 33040
+ 33012 4017
= 33227 33228
+ 630 8
+ 5 4028
= 33230 33231
all 33232
spec 34 321 929
spec 33233 32996 33234
spec 33229 32997 33235
subst 33215 33217 33155 33226 33236
refl 33211
law 33238
subst 33214 33210 33155 33237 33239
spec 33229 33008 33235
subst 33209 33211 33156 33240 33241
refl 33205
law 33243
subst 33208 33204 33156 33242 33244
+ 631 4238
+ 4229 4017
= 33246 33247
spec 33233 4223 33234
spec 33248 33009 33249
subst 33203 33205 33157 33245 33250
refl 33199
law 33252
subst 33202 33198 33157 33251 33253
+ 2797 1
+ 1657 4017
= 33255 33256
+ 6280 1
= 33258 33118
all 33259
spec 23 329 929
spec 33260 321 33261
spec 33257 33010 33262
subst 33153 33199 33158 33254 33263
subst 33153 33158 33090 33197 33264
refl 33149
law 33266
subst 33152 33148 33090 33265 33267
+ 2798 1
+ 1657 33255
= 33269 33270
spec 33260 2784 33261
spec 33271 33010 33272
subst 33086 33149 33091 33268 33273
subst 33086 33091 33022 33147 33274
refl 33082
law 33276
subst 33085 33081 33022 33275 33277
+ 321 33269
= 2801 33279
spec 2923 2785 2924
spec 33280 33010 33281
subst 33018 33082 33023 33278 33282
subst 33018 33023 33001 33080 33283
+ 2786 32268
+ 2799 32272
= 33286 2801
= 32272 1
+ 33010 0
add0 33010
law 33290
+ 33010 32267
+ 33016 32271
+ 33016 1
= 33293 33294
mul0 218
law 33296
refl 33292
law 33298
subst 33295 32267 0 33297 33299
+ 1 32271
= 32272 33301
= 30977 1
* 127 2806
* 218 11479
= 33305 1
* 127 2805
+ 772 33307
* 218 11478
+ 4104 33309
= 33310 1
+ 4223 33307
+ 4229 33309
= 33313 4238
= 33309 1
* 127 64
* 127 2804
+ 33316 33317
* 218 2816
* 218 11477
+ 33319 33320
= 33321 1
+ 32996 33317
+ 33012 33320
= 33324 33040
= 33320 1
* 127 264
+ 33316 33327
* 218 322
+ 33319 33329
= 33330 1
+ 32996 33327
+ 33012 33329
= 33333 33040
= 33329 1
* 5 287
* 17 5324
= 33337 70
refl 33336
law 33339
subst 33338 287 776 19579 33340
* 776 5
spec 19573 5 19574
* 287 5
* 5324 17
= 33345 1651
refl 33344
law 33347
subst 33346 287 776 19579 33348
= 1 33345
spec 19586 5 19587
subst 33350 33344 33327 33351 33348
subst 33335 33344 33342 33349 33352
subst 33335 33342 33336 33343 33353
subst 33335 33336 32997 33341 33354
refl 33332
law 33356
subst 33334 33327 32997 33355 33357
+ 1 33329
= 33330 33359
= 33319 1
* 1 287
* 5 5324
= 33363 59
refl 33362
law 33365
subst 33364 287 776 19579 33366
* 992 5
spec 4292 5 4294
* 282 5
* 281 17
= 33371 1651
refl 33370
law 33373
subst 33372 282 992 4285 33374
= 1 33371
spec 4305 5 4311
subst 33376 33370 33316 33377 33374
subst 33361 33370 33368 33375 33378
subst 33361 33368 33362 33369 33379
subst 33361 33362 32996 33367 33380
refl 33328
law 33382
subst 33360 33316 32996 33381 33383
subst 33331 33332 33008 33358 33384
* 218 2819
+ 33319 288
= 33386 33387
spec 3114 64 3115
spec 33388 264 33389
subst 33326 33328 33008 33385 33390
refl 33323
law 33392
subst 33325 33317 33008 33391 33393
+ 1 33320
= 33321 33395
refl 33318
law 33397
subst 33396 33316 32996 33381 33398
subst 33322 33323 33009 33394 33399
spec 33388 2804 33389
subst 33315 33318 33009 33400 33401
refl 33312
law 33403
subst 33314 33307 33009 33402 33404
+ 1 33309
= 33310 33406
refl 33308
law 33408
subst 33407 772 4223 4316 33409
subst 33311 33312 33010 33405 33410
* 218 5370
+ 4104 288
= 33412 33413
spec 3114 265 3115
spec 33414 2805 33415
subst 33306 33308 33010 33411 33416
= 30977 288
refl 339
law 33419
subst 33418 269 2806 2897 33420
subst 33303 33304 33010 33417 33421
refl 32268
law 33423
subst 33302 339 33010 33422 33424
subst 33288 33292 33289 33300 33425
subst 33288 33289 33010 33291 33426
refl 33285
law 33428
subst 33287 32268 33010 33427 33429
+ 1 32272
= 32273 33431
refl 32269
law 33433
subst 33432 338 2786 3005 33434
subst 33007 33285 33011 33430 33435
subst 33007 33011 33001 33284 33436
refl 32270
law 33438
subst 33006 32269 33001 33437 33439
subst 32275 33003 33001 33005 33440
subst 33002 32270 33001 33441 33439
+ 2786 339
+ 2799 30977
= 33444 2801
refl 33443
law 33446
subst 33445 339 33010 33422 33447
+ 1 30977
= 31046 33449
subst 33450 338 2786 3005 31625
subst 31119 33443 33011 33448 33451
subst 31119 33011 33001 33284 33452
subst 31119 33001 32270 33442 33453
subst 31119 32270 342 32995 33454
intro 33455
intro 33456
intro 33457
gen 33458
gen 33459
gen 33460
gen 33461
gen 33462
gen 33463
mp 352 32266 33464
intro 33465
+ 4714 146
+ 33467 289
+ 1645 5324
+ 33469 283
= 33468 33470
+ 302 33469
+ 306 33467
= 33472 33473
+ 18969 300
+ 425 304
+ 33475 33476
+ 29278 29058
+ 7222 4714
+ 33478 33479
= 33477 33480
+ 33479 1
+ 301 281
+ 33476 33483
= 33482 33484
+ 33475 1
+ 33478 33483
= 33486 33487
imp 33485 33488
imp 33481 33489
+ 2393 18969
+ 1585 29278
+ 33491 33492
+ 18770 11731
+ 31945 7222
+ 33494 33495
= 33493 33496
+ 33495 1
+ 33492 5
= 33498 33499
+ 33491 1
+ 33494 5
= 33501 33502
imp 33500 33503
imp 33497 33504
all 33505
+ 2395 2393
+ 33507 17
+ 18772 11733
* 451 236
+ 33510 31945
+ 33509 33511
= 33508 33512
+ 33511 1
= 33514 18
+ 33507 1
+ 33509 5
= 33516 33517
imp 33515 33518
imp 33513 33519
all 33520
all 33521
* 668 234
+ 33523 2395
+ 33524 17
* 597 234
* 668 236
+ 33526 33527
+ 33528 112
= 33525 33529
+ 33524 1
+ 33528 5
= 33531 33532
imp 222 33533
imp 33530 33534
all 33535
all 33536
all 33537
* 655 451
+ 33539 33523
+ 33540 17
= 33541 220
+ 33540 1
= 33543 224
imp 222 33544
imp 33542 33545
all 33546
all 33547
all 33548
all 33549
spec 232 302 929
spec 33550 306 33551
spec 33538 33467 33552
spec 33522 33469 33553
spec 33506 283 33554
spec 33490 289 33555
+ 451 218
= 33557 577
+ 18969 3094
+ 425 2568
+ 33559 33560
+ 29278 2582
+ 7222 288
+ 33562 33563
= 33561 33564
imp 33558 33565
+ 453 236
= 33567 464
+ 32891 32863
+ 32888 32865
= 33569 33570
imp 33568 33571
all 33572
= 3425 970
+ 11552 3206
+ 69 2582
+ 33575 33576
+ 2418 1236
+ 3223 70
+ 33578 33579
= 33577 33580
imp 33574 33581
all 33582
all 33583
+ 668 17
+ 597 112
= 33585 33586
+ 2431 1236
+ 33588 285
+ 11552 11577
+ 33590 290
= 33589 33591
imp 33587 33592
all 33593
all 33594
all 33595
+ 655 17
= 33597 220
* 655 5
+ 33599 282
+ 33600 285
* 655 1
+ 287 33602
+ 33603 290
= 33601 33604
imp 33598 33605
all 33606
all 33607
all 33608
all 33609
spec 298 234 929
spec 33610 236 33611
spec 33596 218 33612
spec 33584 127 33613
spec 33573 112 33614
spec 33566 17 33615
mp 238 33616 929
mp 33474 33556 33617
+ 4722 781
+ 33619 289
+ 692 1657
+ 33621 283
= 33620 33622
+ 33467 33621
+ 33469 33619
= 33624 33625
+ 959 634
+ 33479 33627
+ 5717 4722
+ 33476 33629
= 33628 33630
+ 33629 1
+ 33627 33483
= 33632 33633
imp 33634 33485
imp 33631 33635
+ 690 1591
+ 33495 33637
* 218 234
+ 33639 5717
+ 33492 33640
= 33638 33641
+ 33640 1
+ 33637 5
= 33643 33644
imp 33645 33500
imp 33642 33646
all 33647
+ 33511 17
+ 575 18770
* 236 451
+ 33651 33639
+ 33650 33652
= 33649 33653
+ 33652 1
= 33655 18
+ 33650 5
= 33514 33657
imp 33656 33658
imp 33654 33659
all 33660
all 33661
* 453 234
+ 33663 33510
+ 33664 17
+ 1583 18772
+ 33666 112
= 33665 33667
+ 33664 1
+ 33666 5
= 33669 33670
imp 222 33671
imp 33668 33672
all 33673
all 33674
all 33675
* 597 451
+ 33677 33663
+ 33678 17
= 33679 220
+ 33678 1
= 33681 224
imp 222 33682
imp 33680 33683
all 33684
all 33685
all 33686
all 33687
spec 232 33467 929
spec 33688 33469 33689
spec 33676 33619 33690
spec 33662 33621 33691
spec 33648 283 33692
spec 33636 289 33693
= 33628 1
+ 1657 4722
+ 692 33696
+ 781 33697
= 1 33630
= 33630 1
+ 781 4722
+ 33621 33701
+ 4722 5717
+ 33627 33703
= 33704 1
+ 781 33696
+ 692 33706
+ 4722 1
+ 959 33708
+ 4722 22182
= 33709 33710
+ 690 8
+ 5 30202
= 33712 33713
all 33714
spec 34 692 929
spec 33715 781 33716
spec 33711 33696 33717
+ 1657 33701
+ 692 33719
+ 634 33703
+ 959 33721
= 33722 22182
+ 634 33708
+ 4722 5997
= 33724 33725
+ 1591 8
+ 5 3057
= 33727 33728
all 33729
spec 34 1657 929
spec 33730 781 33731
spec 33726 4722 33732
refl 33720
law 33734
subst 33723 33719 33706 33733 33735
+ 33627 1
+ 959 5997
= 33737 33738
+ 690 5
+ 33740 1
= 33741 33712
all 33742
spec 23 692 929
spec 33743 1657 33744
spec 33739 33701 33745
subst 33705 33720 33707 33736 33746
subst 33705 33707 33698 33718 33747
+ 33621 33619
+ 33627 33629
= 33750 33737
+ 5717 1
+ 1 5717
= 33752 33753
spec 15 4722 929
spec 33754 781 33755
refl 33749
law 33757
subst 33751 33619 33701 33756 33758
+ 1 33629
= 33630 33760
= 33476 1
+ 1657 692
+ 1 634
= 5997 33764
spec 15 1657 929
spec 33765 692 33766
+ 1657 5324
+ 634 304
= 33769 5997
spec 3083 17 3084
refl 33768
law 33772
subst 33770 5324 692 33771 33773
+ 1 304
= 33476 33775
spec 4283 112 4284
refl 33469
law 33778
subst 33776 1645 1657 33777 33779
subst 33762 33768 33763 33774 33780
subst 33762 33763 33621 33767 33781
refl 33625
law 33783
subst 33761 33469 33621 33782 33784
subst 33700 33749 33702 33759 33785
subst 33700 33702 33698 33748 33786
subst 33699 33625 33698 33787 33784
+ 33701 33621
+ 33703 33627
= 33790 1
+ 4722 33621
+ 781 33792
+ 5717 33627
+ 4722 33794
= 33795 33708
= 33794 1
+ 4722 1657
+ 692 33798
+ 5717 634
+ 959 33800
= 33801 22182
spec 33754 1657 33755
refl 33799
law 33804
subst 33802 33798 33696 33803 33805
+ 5717 22182
+ 959 33752
= 33807 33808
+ 33639 8
+ 33639 1
+ 5 33811
= 33810 33812
all 33813
spec 34 4722 929
spec 33814 692 33815
spec 33809 1657 33816
subst 33797 33799 33697 33806 33817
refl 33793
law 33819
subst 33796 33792 33697 33818 33820
+ 33703 1
+ 4722 33752
= 33822 33823
+ 5717 5
+ 33825 1
+ 5717 8
= 33826 33827
all 33828
spec 23 781 929
spec 33829 4722 33830
spec 33824 33621 33831
subst 33791 33793 33698 33821 33832
+ 1 33627
= 33628 33834
= 33479 1
+ 4722 146
+ 5717 4714
= 33838 33752
refl 33837
law 33840
subst 33839 146 781 4717 33841
+ 1 4714
= 33479 33843
spec 3083 112 3084
refl 33467
law 33846
subst 33844 4714 4722 33845 33847
subst 33836 33837 33619 33842 33848
subst 33836 33619 33701 33756 33849
refl 33624
law 33851
subst 33835 33467 33701 33850 33852
subst 33695 33789 33698 33833 33853
subst 33695 33698 33625 33788 33854
mp 33626 33694 33855
+ 696 992
+ 33857 289
+ 989 776
+ 33859 283
= 33858 33860
+ 33619 33859
+ 33621 33857
= 33862 33863
+ 693 692
+ 33629 33865
+ 697 696
+ 33627 33867
= 33866 33868
+ 33867 1
+ 33865 33483
= 33870 33871
imp 33872 33634
imp 33869 33873
+ 33640 988
+ 33637 1022
= 33875 33876
+ 1022 1
+ 988 5
= 33878 33879
imp 33880 33645
imp 33877 33881
all 33882
+ 33652 17
+ 6939 640
+ 33885 706
= 33884 33886
+ 706 1
= 33888 18
+ 33885 5
= 33655 33890
imp 33889 33891
imp 33887 33892
all 33893
all 33894
* 234 453
+ 33896 33651
+ 33897 17
+ 6965 1597
+ 33899 112
= 33898 33900
+ 33897 1
+ 33899 5
= 33902 33903
imp 222 33904
imp 33901 33905
all 33906
all 33907
all 33908
* 451 597
+ 33910 33896
+ 33911 17
= 33912 220
+ 33911 1
= 33914 224
imp 222 33915
imp 33913 33916
all 33917
all 33918
all 33919
all 33920
spec 232 33619 929
spec 33921 33621 33922
spec 33909 33857 33923
spec 33895 33859 33924
spec 33883 283 33925
spec 33874 289 33926
= 224 337
+ 5717 284
+ 693 70
+ 33929 33930
+ 959 282
+ 697 59
+ 33932 33933
= 33931 33934
imp 33928 33935
= 241 579
+ 3111 288
+ 69 282
+ 33938 33939
+ 281 2568
+ 287 70
+ 33941 33942
= 33940 33943
imp 33937 33944
all 33945
all 33946
+ 234 17
+ 236 112
= 33948 33949
+ 32865 285
+ 32863 290
= 33951 33952
imp 33950 33953
all 33954
all 33955
all 33956
+ 451 17
= 33958 220
+ 3223 282
+ 33960 285
+ 287 2582
+ 33962 290
= 33961 33963
imp 33959 33964
all 33965
all 33966
all 33967
all 33968
spec 298 112 929
spec 33969 17 33970
spec 33957 5 33971
spec 33947 1 33972
spec 294 218 33973
spec 33936 127 33974
mp 222 33975 929
mp 33864 33927 33976
+ 5324 3111
+ 33867 33978
= 33979 1
= 1 33871
= 33871 1
+ 33859 993
+ 33865 698
= 33984 1
+ 992 21653
+ 989 33986
+ 693 21967
+ 696 21930
= 33988 33989
+ 960 8
+ 960 1
+ 5 33992
= 33991 33993
all 33994
spec 34 989 929
spec 33995 992 33996
spec 33990 21653 33997
+ 776 993
+ 989 33999
+ 692 698
+ 693 34001
= 34002 21930
+ 692 21967
= 34004 22193
spec 22185 992 22186
spec 34005 696 34006
refl 34000
law 34008
subst 34003 33999 33986 34007 34009
+ 33865 1
= 34011 22179
+ 960 5
+ 34013 1
= 34014 33991
all 34015
spec 23 989 929
spec 34016 776 34017
spec 34012 993 34018
subst 33985 34000 33987 34010 34019
subst 33985 33987 21655 33998 34020
= 33871 34011
= 33483 1
+ 697 1
= 34024 1215
spec 15 696 929
spec 34025 992 34026
+ 696 282
+ 697 281
= 34029 34024
refl 34028
law 34031
subst 34030 282 992 4285 34032
+ 1 281
= 33483 34034
refl 283
law 34036
subst 34035 281 696 17817 34037
subst 34023 34028 33857 34033 34038
subst 34023 33857 993 34027 34039
refl 33860
law 34041
subst 34022 283 993 34040 34042
subst 33982 33983 21655 34021 34043
subst 33981 33860 21655 34044 34042
+ 993 33859
+ 698 33865
= 34047 1
+ 696 33859
+ 992 34049
+ 697 33865
+ 696 34051
= 34052 21967
= 34051 1
+ 696 776
+ 989 34055
+ 697 692
+ 693 34057
= 34058 21930
spec 34025 776 34026
refl 34056
law 34061
subst 34059 34055 21653 34060 34062
+ 697 21930
+ 693 34024
= 34064 34065
+ 705 8
+ 5 30325
= 34067 34068
all 34069
spec 34 696 929
spec 34070 989 34071
spec 34066 776 34072
subst 34054 34056 21654 34063 34073
refl 34050
law 34075
subst 34053 34049 21654 34074 34076
+ 698 1
+ 696 34024
= 34078 34079
spec 22199 696 22200
spec 34080 33859 34081
subst 34048 34050 21655 34077 34082
+ 993 289
+ 698 33978
= 34085 34078
= 33978 1
+ 1 692
= 21893 34088
spec 15 776 929
spec 34089 989 34090
+ 776 288
+ 692 3111
= 34093 21893
refl 34092
law 34095
subst 34094 288 989 18302 34096
+ 1 3111
= 33978 34098
refl 289
law 34100
subst 34099 287 776 19579 34101
subst 34087 34092 990 34097 34102
subst 34087 990 33859 34091 34103
refl 34084
law 34105
subst 34086 289 33859 34104 34106
+ 1 33978
= 33979 34108
refl 33858
law 34110
subst 34109 33857 993 34027 34111
subst 33980 34084 34046 34107 34112
subst 33980 34046 21655 34083 34113
subst 33980 21655 33860 34045 34114
mp 33861 33977 34115
mp 33623 33856 34116
mp 33471 33618 34117
intro 34118
intro 34119
gen 34120
gen 34121
gen 34122
gen 34123
gen 34124
gen 34125
gen 34126
gen 34127
mp 318 33466 34128
intro 34129
+ 319 287
+ 33483 34131
= 34132 1
* 219 5
* 220 1
+ 34134 34135
* 33949 17
* 579 5
+ 34137 34138
= 34139 1
* 220 5
+ 34141 34135
* 579 17
+ 34143 34138
= 34144 1
* 219 1
+ 34141 34146
* 33949 5
+ 34143 34148
= 34149 1
+ 784 776
+ 989 34151
+ 1651 34152
+ 146 148
+ 33978 34154
= 1 34155
= 34155 1
+ 1651 784
+ 33859 34158
+ 784 781
+ 33865 34160
= 34161 1
+ 1651 34151
+ 989 34163
+ 784 1
+ 693 34165
+ 784 21930
= 34166 34167
spec 33995 1651 33996
spec 34168 34151 34169
+ 776 34158
+ 989 34171
+ 692 34160
+ 693 34173
= 34174 21930
= 34173 1
+ 776 784
+ 1651 34177
+ 692 781
+ 784 34179
= 34180 34165
spec 34089 784 34090
refl 34178
law 34183
subst 34181 34177 34151 34182 34184
+ 692 34165
+ 784 21893
= 34186 34187
spec 22185 1651 22186
spec 34188 784 34189
subst 34176 34178 34163 34185 34190
refl 34172
law 34192
subst 34175 34171 34163 34191 34193
spec 34012 34158 34018
subst 34162 34172 34164 34194 34195
subst 34162 34164 34153 34170 34196
+ 33859 290
+ 33865 34154
= 34199 34011
= 34154 1
+ 784 1651
spec 31836 1651 31837
+ 784 70
+ 781 148
= 34205 31834
spec 5196 1 5197
refl 34204
law 34208
subst 34206 70 1651 34207 34209
+ 1 148
= 34154 34211
refl 290
law 34213
subst 34212 148 784 31840 34214
subst 34201 34204 34202 34210 34215
subst 34201 34202 34158 34203 34216
refl 34198
law 34218
subst 34200 290 34158 34217 34219
+ 1 34154
= 34155 34221
refl 291
law 34223
subst 34222 289 33859 34104 34224
subst 34157 34198 34159 34220 34225
subst 34157 34159 34153 34197 34226
subst 34156 291 34153 34227 34224
+ 1651 989
+ 34151 34229
+ 781 692
+ 784 693
+ 34231 34232
= 34233 1
+ 1651 33859
+ 784 34235
+ 784 33865
+ 781 34237
= 34238 1
+ 784 33859
+ 1651 34240
+ 781 33865
+ 784 34242
= 34243 34165
+ 781 21930
+ 693 31834
= 34245 34246
+ 4722 8
+ 5 33708
= 34248 34249
all 34250
spec 34 784 929
spec 34251 989 34252
spec 34247 776 34253
refl 34241
law 34255
subst 34244 34240 34152 34254 34256
+ 781 34165
+ 784 31834
= 34258 34259
spec 34251 1651 34252
spec 34260 33859 34261
subst 34239 34241 34153 34257 34262
+ 776 34229
+ 784 34264
+ 692 34232
+ 781 34266
= 34267 31834
= 34266 1
+ 1651 990
+ 784 694
= 34271 34165
refl 34270
law 34273
subst 34272 990 33859 34091 34274
spec 34188 989 34189
subst 34269 34270 34235 34275 34276
refl 34265
law 34278
subst 34268 34264 34235 34277 34279
+ 34231 1
+ 781 21893
= 34281 34282
+ 4722 5
+ 34284 1
= 34285 34248
all 34286
spec 23 784 929
spec 34287 776 34288
spec 34283 34229 34289
subst 34234 34265 34236 34280 34290
subst 34234 34236 34153 34263 34291
+ 34151 34146
+ 34231 34148
= 34294 34281
= 34148 1
+ 17 218
* 34297 1
+ 112 236
* 34299 5
= 34300 1
+ 70 288
+ 148 3111
= 34303 1
+ 1651 288
+ 784 3111
= 34306 34165
refl 34305
law 34308
subst 34307 288 989 18302 34309
= 34303 34098
refl 34302
law 34312
subst 34311 70 1651 34207 34313
subst 34304 34305 34229 34310 34314
* 34299 1
+ 284 2568
= 34316 34317
spec 2984 218 2985
spec 34318 1 34319
subst 34301 34302 34229 34315 34320
= 34148 64
spec 3139 17 3140
refl 34146
law 34324
subst 34322 219 34297 34323 34325
subst 34296 34298 34229 34321 34326
refl 34293
law 34328
subst 34295 34146 34229 34327 34329
+ 1 34148
= 34149 34331
= 34143 1
* 2909 5
* 3048 17
= 34335 1
+ 148 287
+ 146 5324
= 34338 1
+ 784 287
+ 781 5324
= 34341 31834
refl 34340
law 34343
subst 34342 287 776 19579 34344
= 34338 22248
refl 34337
law 34347
subst 34346 148 784 31840 34348
subst 34339 34340 34151 34345 34349
* 3048 1
+ 282 288
= 34351 34352
* 242 1
+ 288 59
= 34354 34355
all 34356
spec 80 112 929
spec 34357 127 34358
spec 34353 5 34359
subst 34336 34337 34151 34350 34360
= 34143 1651
+ 1 218
= 223 34363
spec 15 127 929
spec 34364 112 34365
refl 34141
law 34367
subst 34362 220 2909 34366 34368
subst 34333 34334 34151 34361 34369
refl 34147
law 34371
subst 34332 34141 34151 34370 34372
subst 34150 34293 34230 34330 34373
subst 34150 34230 34153 34292 34374
subst 34150 34153 291 34228 34375
+ 34143 64
= 34144 34377
= 1 33949
refl 219
law 34380
subst 34379 219 220 929 34381
refl 34142
law 34383
subst 34378 220 219 34382 34384
subst 34145 34147 291 34376 34385
+ 1651 34138
= 34139 34387
refl 34136
law 34389
subst 34388 219 220 929 34390
subst 34140 34142 291 34386 34391
+ 2816 696
+ 992 34393
+ 4735 34394
= 1 34139
+ 4735 992
+ 34393 34397
+ 329 697
+ 34399 21653
= 34400 1
+ 4735 993
+ 2816 34402
+ 776 698
+ 329 34404
= 34405 1
+ 2816 993
+ 4735 34407
+ 329 698
+ 776 34409
+ 776 1
= 34410 34411
+ 329 21967
+ 696 775
= 34413 34414
+ 1657 8
+ 5 2916
= 34416 34417
all 34418
spec 34 2816 929
spec 34419 992 34420
spec 34415 696 34421
refl 34408
law 34423
subst 34412 34407 34394 34422 34424
+ 329 34411
+ 776 775
= 34426 34427
spec 34419 4735 34420
spec 34428 993 34429
subst 34406 34408 34395 34425 34430
+ 696 34397
+ 2816 34432
+ 697 21653
+ 329 34434
= 34435 775
= 34434 1
+ 4735 33857
+ 776 33867
= 34439 34411
refl 34438
law 34441
subst 34440 33857 993 34027 34442
+ 697 34411
+ 776 34024
= 34444 34445
spec 34070 4735 34071
spec 34446 992 34447
subst 34437 34438 34402 34443 34448
refl 34433
law 34450
subst 34436 34432 34402 34449 34451
+ 34399 1
+ 329 34024
= 34453 34454
+ 6267 1
= 34456 34416
all 34457
spec 23 2816 929
spec 34458 696 34459
spec 34455 34397 34460
subst 34401 34433 34403 34452 34461
subst 34401 34403 34395 34431 34462
+ 34393 34135
+ 34399 34138
= 34465 34453
= 34138 1
* 3048 5
= 34468 1
+ 287 281
= 34470 1
+ 4735 282
+ 776 281
= 34473 34411
refl 34472
law 34475
subst 34474 282 992 4285 34476
= 34470 34034
refl 2979
law 34479
subst 34478 284 4735 5443 34480
subst 34471 34472 34397 34477 34481
spec 34353 1 34359
subst 34469 2979 34397 34482 34483
= 34138 64
refl 34135
law 34486
subst 34485 220 2909 34366 34487
subst 34467 2978 34397 34484 34488
refl 34464
law 34490
subst 34466 34135 34397 34489 34491
+ 1 34138
= 34139 34493
= 34137 1
* 34297 5
* 34299 17
= 34497 1
+ 69 281
+ 319 301
= 34500 1
+ 2816 281
+ 329 301
= 34503 775
refl 34502
law 34505
subst 34504 281 696 17817 34506
= 34500 22224
refl 34499
law 34509
subst 34508 69 2816 5198 34510
subst 34501 34502 34393 34507 34511
spec 34318 5 34319
subst 34498 34499 34393 34512 34513
= 34137 1651
refl 34134
law 34516
subst 34515 219 34297 34323 34517
subst 34495 34496 34393 34514 34518
subst 34494 34134 34393 34519 34390
subst 34140 34464 34398 34492 34520
subst 34140 34398 34395 34463 34521
subst 34396 34136 34395 34522 34390
+ 4735 2816
+ 993 34524
+ 776 329
+ 698 34526
= 34527 1
+ 4735 34393
+ 992 34529
+ 696 34411
+ 776 21967
= 34531 34532
+ 5 34024
= 22197 34534
all 34535
spec 34 992 929
spec 34536 4735 34537
spec 34533 34393 34538
+ 696 34524
+ 992 34540
+ 697 34526
+ 696 34542
= 34543 21967
= 34542 1
+ 696 2816
+ 4735 34546
+ 697 329
+ 776 34548
= 34549 34411
spec 34025 2816 34026
refl 34547
law 34552
subst 34550 34546 34393 34551 34553
spec 34446 2816 34447
subst 34545 34547 34529 34554 34555
refl 34541
law 34557
subst 34544 34540 34529 34556 34558
spec 34080 34524 34081
subst 34528 34541 34530 34559 34560
subst 34528 34530 34395 34539 34561
+ 993 285
+ 698 34131
= 34564 34078
= 34131 1
+ 2816 4735
spec 6613 4735 6614
+ 2816 284
+ 329 287
= 34570 775
refl 34569
law 34572
subst 34571 284 4735 5443 34573
+ 1 287
= 34131 34575
refl 285
law 34577
subst 34576 69 2816 5198 34578
subst 34566 34569 34567 34574 34579
subst 34566 34567 34524 34568 34580
refl 34563
law 34582
subst 34565 285 34524 34581 34583
+ 1 34131
= 34132 34585
refl 286
law 34587
subst 34586 283 993 34040 34588
subst 34133 34563 34525 34584 34589
subst 34133 34525 34395 34562 34590
subst 34133 34395 34136 34523 34591
subst 34133 34136 291 34392 34592
intro 34593
gen 34594
gen 34595
gen 34596
gen 34597
gen 34598
gen 34599
mp 299 34130 34600
intro 34601
= 337 1
refl 113
law 34604
= 1 224
subst 34606 113 18 929 34605
subst 34603 113 113 34605 34607
refl 18
law 34609
subst 34603 18 113 34608 34610
intro 34611
gen 34612
gen 34613
gen 34614
gen 34615
mp 280 34602 34616
intro 34617
+ 32569 0
= 34619 1
= 32569 1
s 376
s 34622
* 34623 59
+ 266 34624
* 34623 69
+ 32569 34626
= 34627 1
+ 64 2805
+ 64 34629
+ 265 34630
= 1 32959
= 32959 1
+ 64 64
+ 34634 2806
+ 2816 2816
+ 34636 11479
= 34637 1
+ 265 34629
+ 64 34639
+ 2816 5370
= 34641 2820
+ 329 8
+ 5 775
= 34643 34644
all 34645
spec 34 64 929
spec 34646 265 34647
spec 34642 34629 34648
+ 64 2806
+ 64 34650
+ 2816 11479
+ 2816 34652
= 34653 2819
spec 34642 2805 34648
refl 34651
law 34656
subst 34654 34650 34639 34655 34657
+ 34636 1
+ 2816 2819
= 34659 34660
+ 329 5
+ 34662 1
= 34663 34643
all 34664
spec 23 64 929
spec 34665 64 34666
spec 34661 2806 34667
subst 34638 34651 34640 34658 34668
subst 34638 34640 34631 34649 34669
+ 34634 269
+ 34636 2780
= 34672 34659
refl 34671
law 34674
subst 34673 269 2806 2897 34675
+ 1 2780
= 32959 34677
= 32571 2819
refl 268
law 34680
subst 34679 59 64 2847 34681
refl 270
law 34683
subst 34678 268 34634 34682 34684
subst 34633 34671 34635 34676 34685
subst 34633 34635 34631 34670 34686
subst 34632 270 34631 34687 34684
+ 265 264
+ 64 34634
+ 64 34690
+ 34689 34691
+ 264 322
+ 2816 34636
+ 2816 34694
+ 34693 34695
= 34696 1
+ 264 34691
+ 265 34698
+ 322 34695
+ 264 34700
= 34701 5370
= 34700 1
+ 264 34690
+ 64 34704
+ 322 34694
+ 2816 34706
= 34707 2819
= 34706 1
+ 264 34634
+ 64 34710
+ 322 34636
+ 2816 34712
= 34713 2819
= 34712 1
+ 264 64
+ 64 34716
+ 322 2816
+ 2816 34718
= 34719 2819
= 5628 2843
spec 15 264 929
spec 34721 64 34722
refl 34717
law 34724
subst 34720 34716 2804 34723 34725
+ 322 2819
+ 2816 5628
= 34727 34728
+ 321 8
+ 5 5040
= 34730 34731
all 34732
spec 34 264 929
spec 34733 64 34734
spec 34729 64 34735
subst 34715 34717 2805 34726 34736
refl 34711
law 34738
subst 34714 34710 2805 34737 34739
spec 34729 34634 34735
subst 34709 34711 34629 34740 34741
refl 34705
law 34743
subst 34708 34704 34629 34742 34744
spec 34729 34690 34735
subst 34703 34705 34630 34745 34746
refl 34699
law 34748
subst 34702 34698 34630 34747 34749
+ 34693 1
+ 264 5628
= 34751 34752
spec 2826 264 2827
spec 34753 34691 34754
subst 34697 34699 34631 34750 34755
+ 34689 34624
+ 34693 34626
= 34758 34751
= 34626 1
+ 51 31005
+ 51 34761
* 34762 64
* 34762 2816
= 34764 1
* 51 64
* 34761 64
+ 34766 34767
* 51 2816
* 34761 2816
+ 34769 34770
= 34771 1
+ 64 34767
+ 2816 34770
= 34774 2819
= 34770 1
* 31005 64
+ 34766 34777
* 31005 2816
+ 34769 34779
= 34780 1
+ 64 34777
+ 2816 34779
= 34783 2819
= 34779 1
+ 34766 34766
+ 34769 34769
= 34787 1
+ 64 34766
+ 2816 34769
= 34790 2819
spec 56 64 929
refl 34789
law 34793
subst 34791 34766 64 34792 34794
+ 1 34769
= 34787 34796
refl 34786
law 34798
subst 34797 34766 64 34792 34799
subst 34788 34789 34634 34795 34800
* 31005 1
+ 55 55
= 34802 34803
spec 5155 51 5156
spec 34804 64 34805
subst 34785 34786 34634 34801 34806
refl 34782
law 34808
subst 34784 34777 34634 34807 34809
+ 1 34779
= 34780 34811
refl 34778
law 34813
subst 34812 34766 64 34792 34814
subst 34781 34782 34690 34810 34815
* 34761 1
+ 55 34802
= 34817 34818
spec 5155 31005 5156
spec 34819 64 34820
subst 34776 34778 34690 34816 34821
refl 34773
law 34823
subst 34775 34767 34690 34822 34824
+ 1 34770
= 34771 34826
refl 34768
law 34828
subst 34827 34766 64 34792 34829
subst 34772 34773 34691 34825 34830
* 34762 1
+ 55 34817
= 34832 34833
spec 5155 34761 5156
spec 34834 64 34835
subst 34765 34768 34691 34831 34836
* 34762 59
* 34762 69
= 34839 34832
refl 34838
law 34841
subst 34840 59 64 2847 34842
* 1 69
= 34626 34844
= 34623 1
+ 34761 51
= 34847 1
+ 31005 51
+ 51 34849
= 34850 392
+ 51 392
= 31006 34852
spec 4252 51 4253
spec 34853 51 34854
refl 34850
law 34856
subst 34851 34849 34761 34855 34857
+ 34761 1
+ 51 31006
= 34859 34860
spec 4252 31005 4253
spec 34861 51 34862
subst 34848 34850 34762 34858 34863
s 34761
= 1 34847
+ 34761 0
s 34867
= 34868 184
add0 34761
law 34870
refl 34868
law 34872
subst 34869 34867 34761 34871 34873
addS 34761 0
law 34875
subst 34848 34868 34865 34874 34876
refl 34847
law 34878
subst 34866 34847 34865 34877 34879
= 34623 184
= 34622 1
s 31005
= 1 34849
= 34849 1
+ 31005 0
s 34886
= 34887 184
add0 31005
law 34889
refl 34887
law 34891
subst 34888 34886 31005 34890 34892
addS 31005 0
law 34894
subst 34885 34887 34883 34893 34895
refl 34849
law 34897
subst 34884 34849 34883 34896 34898
= 34622 184
refl 34622
law 34901
subst 34900 376 31005 31043 34902
subst 34882 34883 34849 34899 34903
subst 34882 34849 34761 34855 34904
refl 34623
law 34906
subst 34881 34622 34761 34905 34907
subst 34846 34865 34847 34880 34908
subst 34846 34847 34762 34864 34909
refl 34624
law 34911
subst 34845 34623 34762 34910 34912
subst 34760 34838 34763 34843 34913
subst 34760 34763 34691 34837 34914
refl 34757
law 34916
subst 34759 34624 34691 34915 34917
+ 1 34626
= 34627 34919
spec 34721 265 34722
refl 34625
law 34922
subst 34920 266 34689 34921 34923
subst 34628 34757 34692 34918 34924
subst 34628 34692 34631 34756 34925
subst 34628 34631 270 34688 34926
* 34623 1
+ 32569 34928
= 32569 34929
subst 32168 59 0 929 32170
* 34623 0
+ 266 34932
+ 32569 34932
= 1 34934
= 34934 1
+ 34689 0
add0 34689
law 34938
+ 34689 34932
+ 34693 34932
= 34941 34751
= 34932 1
* 34762 0
mul0 34762
law 34945
= 34932 1079
refl 34932
law 34948
subst 34947 34623 34762 34910 34949
subst 34943 34944 0 34946 34950
refl 34940
law 34952
subst 34942 34932 0 34951 34953
+ 1 34932
= 34934 34955
refl 34933
law 34957
subst 34956 266 34689 34921 34958
subst 34936 34940 34937 34954 34959
subst 34936 34937 34689 34939 34960
subst 34935 34933 34689 34961 34958
subst 34621 34689 34933 34962 34921
subst 34930 0 59 34931 34963
subst 34621 34625 270 34927 34964
= 1 32569
refl 266
law 34967
subst 34966 266 34689 34921 34968
= 34619 1195
refl 267
law 34971
subst 34970 266 34689 34921 34972
subst 34620 34937 34689 34939 34973
subst 34620 34689 266 34969 34974
subst 34620 266 270 34965 34975
intro 34976
gen 34977
gen 34978
mp 274 34618 34979
intro 34980
= 2907 1
spec 2993 1 2994
subst 34603 113 256 34983 34607
= 1 337
= 113 256
spec 15 17 929
spec 34986 5 34987
subst 34985 18 255 34988 34610
subst 34982 18 256 34984 34989
intro 34990
gen 34991
gen 34992
gen 34993
gen 34994
mp 262 34981 34995
intro 34996
+ 451 127
+ 34998 242
= 34999 1
+ 235 113
+ 33557 224
= 35002 1
+ 237 113
+ 577 224
= 35005 1
+ 237 18
+ 577 337
= 35008 1
+ 17 3050
+ 5 35010
+ 239 241
= 1 35012
= 35012 1
+ 17 236
+ 5 218
+ 35015 35016
+ 112 234
+ 35018 35015
= 35019 1
+ 5 3050
+ 17 35021
+ 112 25
+ 17 113
= 35023 35024
+ 127 8
+ 5 128
= 35026 35027
all 35028
spec 34 17 929
spec 35029 5 35030
spec 35025 3050 35031
+ 236 35016
+ 17 35033
+ 234 35015
+ 112 35035
= 35036 113
= 35035 1
+ 5 237
+ 17 577
= 35040 25
+ 1 234
= 1536 35042
spec 15 236 929
spec 35043 218 35044
refl 35039
law 35046
subst 35041 237 3050 35045 35047
+ 234 25
+ 17 1536
= 35049 35050
+ 451 8
+ 5 1053
= 35052 35053
all 35054
spec 34 236 929
spec 35055 5 35056
spec 35051 218 35057
subst 35038 35039 35021 35048 35058
refl 35034
law 35060
subst 35037 35033 35021 35059 35061
+ 35018 1
+ 112 1536
= 35063 35064
+ 224 1
= 35066 35026
all 35067
spec 23 17 929
spec 35068 236 35069
spec 35065 35016 35070
subst 35020 35034 35022 35062 35071
subst 35020 35022 35011 35032 35072
+ 35015 242
+ 35018 241
= 35075 35063
spec 3139 5 3140
refl 35074
law 35078
subst 35076 242 35016 35077 35079
+ 1 241
= 35012 35081
spec 35043 17 35044
refl 243
law 35084
subst 35082 241 35015 35083 35085
subst 35014 35074 35017 35080 35086
subst 35014 35017 35011 35073 35087
subst 35013 243 35011 35088 35085
+ 3050 255
+ 3161 2907
= 35091 1
+ 5 35015
+ 218 35093
+ 17 35018
+ 236 35095
= 35096 1
+ 218 35015
+ 5 35098
+ 236 35018
+ 17 35100
= 35101 25
+ 236 113
+ 112 1523
= 35103 35104
+ 234 8
+ 5 1536
= 35106 35107
all 35108
spec 34 218 929
spec 35109 17 35110
spec 35105 236 35111
refl 35099
law 35113
subst 35102 35098 35010 35112 35114
+ 236 25
+ 17 1523
= 35116 35117
spec 35109 5 35110
spec 35118 35015 35119
subst 35097 35099 35011 35115 35120
+ 236 255
+ 218 35122
+ 234 2907
+ 236 35124
= 35125 1523
= 35124 1
+ 5 241
+ 17 239
= 35129 25
refl 35128
law 35131
subst 35130 241 35015 35083 35132
spec 35051 17 35057
subst 35127 35128 35093 35133 35134
refl 35123
law 35136
subst 35126 35122 35093 35135 35137
+ 3161 1
+ 236 1536
= 35139 35140
+ 7131 1
= 35142 35106
all 35143
spec 23 218 929
spec 35144 236 35145
spec 35141 255 35146
subst 35092 35123 35094 35138 35147
subst 35092 35094 35011 35121 35148
+ 3050 18
+ 3161 337
= 35151 35139
refl 35150
law 35153
subst 35152 18 255 34988 35154
+ 1 337
= 35008 35156
refl 35007
law 35158
subst 35157 237 3050 35045 35159
subst 35009 35150 35090 35155 35160
subst 35009 35090 35011 35149 35161
subst 35009 35011 243 35089 35162
= 3464 35008
subst 35164 18 113 34607 35159
subst 35006 35007 243 35163 35165
+ 1 224
= 35167 35005
= 1 33557
refl 235
law 35170
subst 35169 235 237 929 35171
refl 35004
law 35173
subst 35168 237 235 35172 35174
subst 35003 35004 243 35166 35175
+ 127 234
+ 112 35177
+ 1 35178
= 1 35002
+ 35177 256
+ 218 451
+ 5 127
+ 35182 35183
= 35184 1
+ 1 35018
+ 127 35186
+ 127 451
+ 5 35188
+ 218 35189
= 35190 1
+ 127 35018
+ 1 35192
+ 218 35188
+ 5 35194
= 35195 8
+ 218 128
+ 127 223
= 35197 35198
+ 236 8
+ 5 1523
= 35200 35201
all 35202
spec 34 127 929
spec 35203 112 35204
spec 35199 234 35205
refl 35193
law 35207
subst 35196 35192 35178 35206 35208
+ 218 8
+ 5 223
= 35210 35211
spec 35203 1 35204
spec 35212 35018 35213
subst 35191 35193 35179 35209 35214
+ 234 256
+ 127 35216
+ 451 35183
+ 218 35218
= 35219 223
= 35218 1
+ 1 239
+ 5 34998
= 35223 8
spec 3251 112 3252
refl 35222
law 35226
subst 35224 239 35018 35225 35227
+ 453 8
+ 453 1
+ 5 35230
= 35229 35231
all 35232
spec 34 234 929
spec 35233 1 35234
spec 35054 112 35235
subst 35221 35222 35186 35228 35236
refl 35217
law 35238
subst 35220 35216 35186 35237 35239
+ 35182 1
+ 218 1053
= 35241 35242
+ 3125 1
= 35244 35200
all 35245
spec 23 127 929
spec 35246 234 35247
spec 35243 256 35248
subst 35185 35217 35187 35240 35249
subst 35185 35187 35179 35215 35250
+ 35177 113
+ 35182 224
= 35253 35241
refl 35252
law 35255
subst 35254 113 256 34983 35256
= 35002 35167
spec 3251 127 3252
refl 35001
law 35260
subst 35258 235 35177 35259 35261
subst 35003 35252 35181 35257 35262
subst 35003 35181 35179 35251 35263
subst 35180 35001 35179 35264 35261
+ 35018 2377
+ 35188 35016
= 35267 1
+ 1 35177
+ 112 35269
all 35212
spec 34 112 929
spec 35271 1 35272
spec 35028 35177 35273
+ 234 2377
+ 112 35275
+ 451 35016
+ 127 35277
= 35278 128
= 35277 1
+ 1 235
+ 5 33557
= 35282 8
refl 35281
law 35284
subst 35283 235 35177 35259 35285
spec 35054 127 35235
subst 35280 35281 35269 35286 35287
refl 35276
law 35289
subst 35279 35275 35269 35288 35290
+ 35188 1
+ 127 1053
= 35292 35293
+ 242 1
= 35295 35210
all 35296
spec 23 112 929
spec 35297 234 35298
spec 35294 2377 35299
subst 35268 35276 35270 35291 35300
subst 35268 35270 35179 35274 35301
+ 35018 128
+ 35188 242
= 35304 35292
spec 34364 1 34365
refl 35303
law 35307
subst 35305 128 2377 35306 35308
+ 1 242
= 34999 35310
refl 240
law 35312
subst 35311 239 35018 35225 35313
subst 35000 35303 35266 35309 35314
subst 35000 35266 35179 35302 35315
subst 35000 35179 35001 35265 35316
subst 35000 35001 243 35176 35317
intro 35318
intro 35319
gen 35320
gen 35321
gen 35322
gen 35323
gen 35324
gen 35325
gen 35326
gen 35327
mp 254 34997 35328
intro 35329
+ 223 337
+ 224 337
= 35331 35332
+ 219 1
= 35244 35334
= 3125 219
imp 35335 35336
+ 33948 1
= 35338 8
= 33948 5
imp 35339 35340
all 35341
spec 40 223 929
spec 35342 224 35343
spec 35337 337 35344
mp 35333 35345 929
intro 35346
+ 3125 220
= 35348 1
+ 219 113
+ 33949 224
= 35351 1
+ 220 18
+ 579 337
= 35354 1
+ 17 2909
+ 5 35356
+ 219 220
= 1 35358
= 35358 1
+ 35183 2907
+ 34297 2909
= 35362 1
+ 127 2907
+ 5 35364
+ 218 2909
+ 17 35366
= 35367 25
= 35366 1
+ 17 220
+ 112 579
= 35371 113
refl 35370
law 35373
subst 35372 220 2909 34366 35374
+ 218 113
+ 112 223
= 35376 35377
spec 35203 17 35204
spec 35378 112 35379
subst 35369 35370 35356 35375 35380
refl 35365
law 35382
subst 35368 35364 35356 35381 35383
+ 34297 1
+ 17 223
= 35385 35386
+ 135 1
+ 112 8
= 35388 35389
all 35390
spec 23 5 929
spec 35391 127 35392
spec 35387 2907 35393
subst 35363 35365 35357 35384 35394
+ 35183 337
+ 34297 220
= 35397 35385
refl 35396
law 35399
subst 35398 337 2907 2995 35400
+ 1 220
= 35358 35402
spec 34364 5 34365
refl 35332
law 35405
subst 35403 224 35183 35404 35406
subst 35360 35396 35361 35401 35407
subst 35360 35361 35357 35395 35408
subst 35359 35332 35357 35409 35406
+ 2909 255
+ 3048 2907
= 35412 1
+ 17 127
+ 5 35414
+ 112 35415
+ 112 218
+ 17 35417
+ 127 35418
= 35419 1
+ 112 35414
+ 5 35421
+ 127 35417
+ 17 35423
= 35424 25
+ 127 113
+ 112 128
= 35426 35427
spec 35271 17 35272
spec 35428 127 35429
refl 35422
law 35431
subst 35425 35421 35356 35430 35432
+ 127 25
+ 17 128
= 35434 35435
spec 35271 5 35272
spec 35436 35414 35437
subst 35420 35422 35357 35433 35438
+ 127 255
+ 112 35440
+ 218 2907
+ 127 35442
= 35443 128
= 35442 1
+ 5 133
+ 17 6737
= 35447 25
spec 34364 17 34365
refl 35446
law 35450
subst 35448 133 35414 35449 35451
+ 218 25
= 35453 35386
spec 35203 5 35204
spec 35454 17 35455
subst 35445 35446 35415 35452 35456
refl 35441
law 35458
subst 35444 35440 35415 35457 35459
+ 3048 1
= 35461 35198
spec 35297 127 35298
spec 35462 255 35463
subst 35413 35441 35416 35460 35464
subst 35413 35416 35357 35439 35465
+ 2909 18
+ 3048 337
= 35468 35461
refl 35467
law 35470
subst 35469 18 255 34988 35471
= 35354 35156
refl 35353
law 35474
subst 35473 220 2909 34366 35475
subst 35355 35467 35411 35472 35476
subst 35355 35411 35357 35466 35477
subst 35355 35357 35332 35410 35478
= 35167 35354
+ 579 1
= 35481 35354
subst 35482 18 113 34607 35475
subst 35480 220 219 34382 35483
subst 35352 35353 35332 35479 35484
+ 1 35418
= 1 35351
+ 34297 256
+ 34299 35183
= 35489 1
+ 1 35417
+ 17 35491
+ 5 113
= 35389 35493
spec 35029 1 35030
spec 35494 35417 35495
+ 218 256
+ 17 35497
+ 236 35183
+ 112 35499
= 35500 113
= 35499 1
+ 1 6737
+ 5 6756
= 35504 8
spec 3139 112 3140
refl 35503
law 35507
subst 35505 6737 35417 35506 35508
spec 35109 1 35110
spec 35202 112 35510
subst 35502 35503 35491 35509 35511
refl 35498
law 35513
subst 35501 35497 35491 35512 35514
+ 34299 1
= 35516 35104
spec 35068 218 35069
spec 35517 256 35518
subst 35490 35498 35492 35515 35519
subst 35490 35492 35486 35496 35520
+ 34297 113
+ 34299 224
= 35523 35516
refl 35522
law 35525
subst 35524 113 256 34983 35526
= 35351 35167
refl 35350
law 35529
subst 35528 219 34297 34323 35530
subst 35352 35522 35488 35527 35531
subst 35352 35488 35486 35521 35532
subst 35487 35350 35486 35533 35530
+ 34363 2907
+ 5 236
+ 35536 2909
= 35537 1
+ 1 35442
+ 236 2909
+ 5 35540
= 35541 8
= 35540 1
+ 112 6756
= 35544 113
refl 35447
law 35546
subst 35545 6737 35417 35506 35547
spec 35105 112 35111
subst 35543 35447 35418 35548 35549
refl 35539
law 35551
subst 35542 35442 35418 35550 35552
+ 35536 1
= 35554 35201
spec 22 218 6166
spec 35555 2907 35556
subst 35538 35539 35486 35553 35557
+ 34363 337
+ 35536 220
= 35560 35554
refl 35559
law 35562
subst 35561 337 2907 2995 35563
= 35348 35402
spec 3139 1 3140
refl 35331
law 35567
subst 35565 223 34363 35566 35568
subst 35349 35559 35535 35564 35569
subst 35349 35535 35486 35558 35570
subst 35349 35486 35350 35534 35571
subst 35349 35350 35332 35485 35572
mp 35333 35347 35573
intro 35574
intro 35575
gen 35576
gen 35577
gen 35578
gen 35579
gen 35580
gen 35581
mp 233 35330 35582
intro 35583
imp 117 89
= 208 207
= 207 32194
= 17 112
imp 35587 35588
imp 6893 35589
= 32194 208
= 112 5
imp 35591 35592
imp 824 35593
all 35594
spec 213 5 929
spec 35595 17 35596
spec 35590 1 35597
imp 5317 89
= 8 127
imp 35600 89
all 35601
imp 35602 89
imp 35599 35603
spec 197 17 929
spec 35604 5 35605
mp 35585 35606 929
mp 6841 35598 35607
= 1 32208
subst 35609 207 208 929 32221
mp 35586 35608 35610
subst 32177 5 17 35611 32179
mp 37 929 35612
intro 35613
= 32194 207
= 112 17
imp 35615 35616
imp 132 35617
= 223 17
imp 35619 89
all 35620
imp 35621 89
imp 35622 32201
all 35623
spec 213 17 929
spec 35624 5 35625
spec 35618 1 35626
mp 117 35627 929
mp 209 35628 929
mp 37 929 35629
intro 35630
mp 35585 35614 35631
intro 35632
dne 35633
intro 35634
gen 35635
gen 35636
gen 35637
mp 217 35584 35638
intro 35639
= 5595 0
= 127 1
= 127 128
= 1 1109
refl 1128
law 35645
subst 35644 1128 112 1173 35646
subst 35643 0 1 1116 35647
subst 35642 113 17 929 35648
intro 35649
+ 64 1
= 35651 0
= 2819 0
imp 35653 182
spec 205 64 929
spec 35654 1 35655
+ 2816 5
= 35657 1
* 5 159
= 1 35659
mulS 1 5
law 35661
refl 5595
law 35663
subst 35660 5595 35651 35662 35664
subst 35658 5595 0 929 35665
mp 35652 35656 35666
mp 182 35650 35667
intro 35668
+ 32208 5595
+ 32208 0
= 35670 35671
+ 1 35659
= 35673 1195
= 35659 0
imp 35674 35675
* 17 495
+ 1 35677
= 35678 13
= 35677 5
imp 35679 35680
all 35681
spec 46 5595 929
spec 35682 0 35683
spec 35676 32208 35684
* 127 159
+ 35686 35659
= 35687 1
* 113 6
* 224 159
= 35690 1
* 17 6
* 112 159
= 35693 1
+ 35686 0
= 1 35695
add0 32208
law 35697
refl 35671
law 35699
subst 35696 35671 32208 35698 35700
= 1 35686
refl 32208
law 35703
subst 35702 32208 35692 929 35704
subst 35694 32208 35671 35701 35705
* 1 159
= 35690 35707
refl 35689
law 35709
subst 35708 113 17 929 35710
subst 35691 35692 35671 35706 35711
+ 784 112
+ 64 35713
+ 1 35714
= 1 35690
* 256 353
* 35183 31094
= 35718 1
+ 1 64
+ 35720 35713
+ 5 2816
+ 35722 1
+ 5 2819
= 35723 35724
spec 22 64 6166
spec 35725 35713 35726
* 1 353
* 112 353
+ 35728 35729
* 5 31094
* 127 31094
+ 35731 35732
= 35733 1
+ 35720 35729
+ 35722 35732
= 35736 35723
= 35732 1
+ 112 784
spec 2993 784 2994
+ 6494 148
+ 6538 146
= 35742 1
+ 112 148
+ 127 146
= 35745 128
refl 35744
law 35747
subst 35746 148 784 31840 35748
= 35742 31989
spec 53 112 929
refl 35741
law 35752
subst 35750 6494 112 35751 35753
subst 35743 35744 35739 35749 35754
* 127 392
+ 6538 282
= 35756 35757
spec 2954 51 2955
spec 35758 5 35759
subst 35738 35741 35739 35755 35760
subst 35738 35739 35713 35740 35761
refl 35735
law 35763
subst 35737 35729 35713 35762 35764
+ 1 35732
= 35733 35766
= 35731 1
+ 52 64
+ 5512 2816
+ 1 2816
= 35770 35771
refl 35769
law 35773
subst 35772 52 1 5516 35774
spec 5522 5 5523
subst 35768 35769 35720 35775 35776
refl 35730
law 35778
subst 35767 35728 35720 35777 35779
subst 35734 35735 35721 35765 35780
* 35183 1
+ 59 282
= 35782 35783
spec 79 112 2877
spec 35784 353 35785
subst 35719 35730 35721 35781 35786
subst 35719 35721 35715 35727 35787
* 256 6
* 35183 159
= 35790 35782
= 159 1
spec 2885 51 2886
+ 17 51
= 1 35794
= 35794 1
s 2357
= 35797 184
refl 5578
law 35799
subst 35798 2505 5 2523 35800
addS 5 0
law 35802
subst 35796 5578 6 35801 35803
refl 5574
law 35805
subst 35795 5574 6 35804 35806
subst 35792 5574 353 35793 35807
refl 35789
law 35809
subst 35791 6 353 35808 35810
subst 35708 113 256 34983 35710
subst 35691 35789 35717 35811 35812
subst 35691 35717 35715 35788 35813
subst 35716 35689 35715 35814 35710
+ 35713 35720
+ 781 127
+ 35817 35722
= 35818 1
+ 64 112
+ 1 35820
+ 784 35821
+ 2816 127
+ 5 35823
+ 781 35824
= 35825 1
+ 784 35820
+ 1 35827
+ 781 35823
+ 5 35829
= 35830 8
+ 781 2819
+ 2816 31834
= 35832 35833
spec 34251 64 34252
spec 35834 112 35835
refl 35828
law 35837
subst 35831 35827 35714 35836 35838
+ 781 8
+ 5 31834
= 35840 35841
spec 34251 1 34252
spec 35842 35820 35843
subst 35826 35828 35715 35839 35844
+ 112 35720
+ 784 35846
+ 127 35722
+ 781 35848
= 35849 31834
= 35848 1
+ 112 64
+ 1 35852
+ 127 2816
+ 5 35854
= 35855 8
spec 2993 64 2994
refl 35853
law 35858
subst 35856 35852 35820 35857 35859
spec 35028 64 35273
subst 35851 35853 35821 35860 35861
refl 35847
law 35863
subst 35850 35846 35821 35862 35864
+ 35817 1
+ 781 128
= 35866 35867
spec 34287 112 34288
spec 35868 35720 35869
subst 35819 35847 35822 35865 35870
subst 35819 35822 35715 35845 35871
+ 35713 5595
+ 35817 35659
= 35874 35866
= 35659 1
= 35659 59
subst 35877 6 353 35808 35664
subst 35876 35728 35720 35777 35878
refl 35873
law 35880
subst 35875 5595 35720 35879 35881
= 35687 35673
= 35686 1
= 35686 282
subst 35885 6 353 35808 35704
subst 35884 35729 35713 35762 35886
refl 35670
law 35888
subst 35883 32208 35713 35887 35889
subst 35688 35873 35816 35882 35890
subst 35688 35816 35715 35872 35891
subst 35688 35715 35689 35815 35892
subst 35688 35689 35671 35712 35893
mp 35672 35685 35894
mp 35641 35669 35895
mp 35616 929 35896
intro 35897
gen 35898
mp 116 929 35899
intro 35900
dne 35901
intro 35902
intro 35903
gen 35904
gen 35905
gen 35906
mp 214 35640 35907
intro 35908
+ 5 184
= 35910 0
= 184 0
imp 35911 35912
imp 204 35913
all 35914
= 1195 0
= 0 0
imp 35916 35917
ind 204
intro 7805
mp 35918 35919 35920
= 9 0
nz 8
law 35923
s 18
= 35925 1
+ 17 6
= 1 35927
addS 5 1
law 35929
refl 35910
law 35931
subst 35928 35910 9 35930 35932
subst 35926 35910 0 929 35933
mp 35922 35924 35934
intro 35935
dne 35936
intro 35937
intro 35938
gen 35939
mp 35915 35921 35940
gen 35941
mp 206 35909 35942
intro 35943
spec 389 1 929
+ 386 5
= 35946 1
= 1 133
refl 135
law 35949
subst 35948 135 17 929 35950
subst 1094 17 135 35951 1096
= 35946 128
+ 51 256
+ 112 184
+ 127 6
= 1 35956
= 35956 1
+ 112 392
+ 127 353
= 35960 1
+ 51 113
+ 51 224
= 35963 392
refl 35962
law 35965
subst 35964 113 256 34983 35966
+ 127 392
+ 51 128
= 35968 35969
spec 35271 51 35272
spec 35970 1 35971
subst 35961 35962 35954 35967 35972
= 35956 128
refl 35955
law 35975
subst 35974 184 392 5591 35976
subst 35958 35959 35954 35973 35977
subst 35957 35955 35954 35978 35976
+ 427 1
+ 1665 5
= 35981 1
+ 1665 1
= 35983 35969
spec 4252 112 4253
spec 35984 1 35985
subst 35982 35962 35954 35967 35986
= 35946 13
refl 496
law 35989
subst 35988 495 427 32021 35990
subst 35947 35980 35954 35987 35991
subst 35947 35954 35955 35979 35992
subst 35953 184 5 32219 35993
subst 35947 135 17 35952 35994
mp 741 35945 35995
intro 35996
mp 391 929 35997
intro 35998
gen 35999
mp 187 32191 36000
intro 36001
dne 36002
mp 744 929 36003
intro 36004
= 112 1
= 112 113
= 1 1128
add0 17
law 36009
refl 2357
law 36011
subst 36008 2357 17 36010 36012
subst 36007 0 1 1116 36013
subst 36006 25 5 929 36014
mp 37 929 36015
intro 36016
dne 36017
mp 744 929 36018
intro 36019
mp 183 36005 36020
intro 36021
dne 36022
mp 744 929 36023
intro 36024
gen 36025
mp 107 929 36026
intro 36027
dne 36028
intro 36029
intro 36030
gen 36031
gen 36032
mp 202 35944 36033
intro 36034
= 8 159
imp 36036 89
all 36037
imp 36038 89
imp 801 36039
all 36040
imp 197 36041
all 36042
imp 97 89
all 31166
imp 36045 89
imp 36044 36046
all 36047
ind 197
mp 97 929 30950
intro 36050
dne 36051
intro 36052
gen 36053
mp 36048 36049 36054
= 25 495
imp 36056 89
all 36057
imp 36058 89
= 8 386
imp 36060 89
all 36061
imp 36062 89
spec 165 17 32253
spec 35604 1 929
= 387 5
imp 36066 89
all 36067
imp 36068 89
= 387 6
imp 36070 89
all 36071
imp 36072 89
imp 5317 36073
spec 166 17 929
spec 36074 1 36075
mp 121 36076 929
subst 36069 184 5 32219 36077
mp 744 929 36078
intro 36079
mp 6843 36065 36080
mp 30916 36064 36081
subst 36063 184 5 32219 36082
mp 36059 929 36083
intro 36084
gen 36085
mp 187 32191 36086
intro 36087
dne 36088
mp 36039 929 36089
intro 36090
= 8 495
imp 36092 89
all 36093
imp 36094 89
spec 97 6 929
subst 36095 0 1 1116 36096
mp 36039 929 36097
intro 36098
mp 183 36091 36099
intro 36100
dne 36101
intro 36102
gen 36103
intro 36104
gen 36105
mp 36043 36055 36106
mp 198 36035 36107
intro 36108
imp 35912 89
= 6 184
imp 36111 89
all 36112
imp 36113 89
imp 36110 36114
imp 189 36115
all 36116
imp 35917 89
= 0 184
imp 36119 89
all 36120
imp 36121 89
imp 36118 36122
ind 189
mp 35917 929 7805
intro 36125
dne 36126
intro 36127
mp 36123 36124 36128
= 184 184
spec 36112 1 929
refl 184
law 36132
mp 36130 36131 36133
intro 36134
intro 36135
intro 36136
gen 36137
mp 36117 36129 36138
mp 190 36109 36139
intro 36140
= 160 17
imp 36142 89
all 36143
imp 36144 89
spec 172 5 929
= 387 17
imp 36147 89
all 36148
imp 36149 89
imp 108 36069
imp 36150 36151
all 36152
spec 125 6 929
spec 36153 1 36154
spec 6307 5 36155
mp 177 36156 929
spec 110 1 929
spec 109 5 36158
subst 32177 5 1 929 32179
mp 1113 36159 36160
mp 195 36157 36161
mp 36145 36146 36162
intro 36163
intro 36164
gen 36165
gen 36166
mp 181 36141 36167
intro 36168
nz 1
law 36170
= 35910 2505
+ 1 6
= 36173 1195
= 6 0
imp 36174 36175
+ 1 159
= 36177 13
= 159 5
imp 36178 36179
all 36180
spec 46 184 929
spec 36181 0 36182
spec 36176 5 36183
= 35927 1
+ 159 5
= 36186 1
subst 36187 5 2505 32140 929
+ 51 13
= 1 36186
+ 31094 5
= 36191 1
+ 51 18
= 36193 392
refl 4250
law 36195
subst 36194 8 13 2887 36196
+ 51 25
= 31095 36198
spec 4252 5 4253
spec 36199 1 36200
subst 36192 4250 36189 36197 36201
= 36186 13
refl 7
law 36204
subst 36203 6 353 35808 36205
subst 36187 4249 36189 36202 36206
subst 36190 7 36189 36207 36205
+ 17 353
= 36209 1
+ 17 392
= 36211 36198
all 35494
spec 34 5 929
spec 36213 51 36214
spec 36212 1 36215
subst 36210 4250 36189 36197 36216
= 35927 25
subst 36218 184 392 5591 35932
subst 36185 6149 36189 36217 36219
subst 36185 36189 7 36208 36220
subst 36185 7 2505 36188 36221
mp 36172 36184 36222
mp 35912 36171 36223
mp 89 929 36224
intro 36225
gen 36226
mp 170 929 36227
intro 36228
dne 36229
intro 36230
gen 36231
mp 173 36169 36232
intro 36233
= 496 159
imp 36235 89
all 36236
imp 36237 89
spec 36236 1 929
= 6770 184
= 1 135
refl 25
law 36242
subst 36241 25 5 929 36243
subst 32177 5 25 36244 32179
= 6770 1
+ 51 42
s 25
= 1 6771
= 6771 1
+ 42 51
+ 5 112
+ 36252 51
= 36253 1
+ 1 31094
spec 6150 17 6152
+ 1 35794
+ 5 32004
= 36258 8
spec 34986 51 34987
refl 36257
law 36261
subst 36259 35794 31094 36260 36262
+ 36252 1
= 36264 35493
spec 22 17 6166
spec 36265 51 36266
subst 36254 36257 36255 36263 36267
subst 36254 36255 36247 36256 36268
s 42
= 1 36253
+ 42 0
s 36272
+ 36252 0
s 36274
= 36275 184
add0 42
law 36277
refl 36273
law 36279
subst 36276 36272 42 36278 36280
addS 42 0
law 36282
subst 36254 36273 36270 36281 36283
refl 36251
law 36285
subst 36271 36251 36270 36284 36286
= 6771 184
spec 34986 1 34987
refl 36248
law 36290
subst 36288 25 42 36289 36291
subst 36250 36270 36251 36287 36292
subst 36250 36251 36247 36269 36293
subst 36249 36248 36247 36294 36291
+ 427 5
= 36296 1
+ 51 135
= 36298 392
refl 36198
law 36300
subst 36299 25 42 36289 36301
= 35980 35962
spec 4252 17 4253
spec 36303 1 36304
subst 36297 36198 36247 36302 36305
= 6770 13
= 495 1
= 1 32004
= 32004 1
= 32009 184
refl 35797
law 36312
subst 36311 2357 17 36010 36313
addS 17 0
law 36315
subst 36310 35797 159 36314 36316
refl 35794
law 36318
subst 36309 35794 159 36317 36319
subst 36308 35794 31094 36260 36320
refl 160
law 36322
subst 36307 159 31094 36321 36323
subst 36246 31095 36247 36306 36324
subst 36246 36247 36248 36295 36325
subst 36240 25 5 36245 36326
mp 161 36239 36327
intro 36328
mp 36238 929 36329
intro 36330
gen 36331
mp 107 929 36332
intro 36333
dne 36334
intro 36335
gen 36336
gen 36337
mp 167 36234 36338
intro 36339
= 31918 146
imp 36341 89
all 36342
imp 36343 89
= 31930 4714
imp 36345 89
all 36346
imp 36347 89
+ 784 282
+ 4714 36349
= 36350 146
spec 36346 36349 929
+ 781 64
+ 7222 36353
= 36354 4735
= 1 241
refl 242
law 36357
subst 36356 242 127 929 36358
subst 1075 127 242 36359 1077
* 241 5
+ 781 36361
+ 7222 36362
* 241 1
= 36363 36364
subst 34606 113 17 929 34605
subst 1094 17 113 36366 1096
= 36363 1
+ 784 4722
+ 989 36369
+ 64 36370
* 242 113
* 241 224
= 1 36373
= 36373 1
* 35016 256
* 35015 35183
= 36377 1
+ 64 784
+ 989 4722
+ 36379 36380
+ 2816 781
+ 693 5717
+ 36382 36383
= 36384 1
+ 784 36380
+ 64 36386
+ 781 36383
+ 2816 36388
= 36389 2819
spec 34247 4722 34253
refl 36387
law 36392
subst 36390 36386 36370 36391 36393
+ 36382 1
= 36395 35833
spec 34665 784 34666
spec 36396 36380 36397
subst 36385 36387 36371 36394 36398
* 5 256
* 218 256
+ 36400 36401
* 17 35183
* 236 35183
+ 36403 36404
= 36405 1
+ 36379 36401
+ 36382 36404
= 36408 36395
= 36404 1
+ 288 4714
+ 3111 7222
= 36412 1
+ 989 4714
+ 693 7222
= 36415 21930
refl 36414
law 36417
subst 36416 4714 4722 33845 36418
+ 1 7222
= 36412 36420
refl 36411
law 36422
subst 36421 288 989 18302 36423
subst 36413 36414 36380 36419 36424
spec 3113 112 22230
subst 36410 36411 36380 36425 36426
refl 36407
law 36428
subst 36409 36401 36380 36427 36429
+ 1 36404
= 36405 36431
= 36403 1
+ 59 784
+ 69 781
= 36435 31835
refl 36434
law 36437
subst 36436 59 64 2847 36438
spec 72 112 2856
subst 36433 36434 36379 36439 36440
refl 36402
law 36442
subst 36432 36400 36379 36441 36443
subst 36406 36407 36381 36430 36444
* 35015 1
+ 70 2568
= 36446 36447
* 135 1
+ 284 59
= 36449 36450
all 36451
spec 80 5 929
spec 36452 218 36453
spec 36448 256 36454
subst 36378 36402 36381 36445 36455
subst 36378 36381 36371 36399 36456
* 35016 113
* 35015 224
= 36459 36446
refl 36458
law 36461
subst 36460 113 256 34983 36462
* 1 224
= 36373 36464
refl 36372
law 36466
subst 36465 242 35016 35077 36467
subst 36375 36458 36376 36463 36468
subst 36375 36376 36371 36457 36469
subst 36374 36372 36371 36470 36467
+ 989 784
+ 64 36472
+ 4722 36473
+ 693 781
+ 2816 36475
+ 5717 36476
= 36477 1
+ 4722 36472
+ 64 36479
+ 5717 36475
+ 2816 36481
= 36482 2819
= 36481 1
+ 4722 784
+ 989 36485
+ 5717 781
+ 693 36487
= 36488 21930
spec 33754 784 33755
refl 36486
law 36491
subst 36489 36485 36369 36490 36492
+ 5717 21930
+ 693 33752
= 36494 36495
spec 33814 989 33815
spec 36496 784 36497
subst 36484 36486 36370 36493 36498
refl 36480
law 36500
subst 36483 36479 36370 36499 36501
+ 5717 2819
+ 2816 33752
= 36503 36504
spec 33814 64 33815
spec 36505 36472 36506
subst 36478 36480 36371 36502 36507
+ 784 34354
+ 4722 36509
+ 5717 36362
= 36511 33752
= 36362 1
+ 64 989
+ 784 36514
+ 2816 693
+ 781 36516
= 36517 1
+ 784 989
+ 64 36519
+ 781 693
+ 2816 36521
= 36522 2819
spec 31836 989 31837
refl 36520
law 36525
subst 36523 36519 36472 36524 36526
spec 35834 989 35835
subst 36518 36520 36473 36527 36528
= 36362 31834
= 36361 1
* 35016 1
* 35015 5
= 36533 1
+ 59 288
+ 69 3111
= 36536 1
+ 64 288
+ 2816 3111
= 36539 2819
refl 36538
law 36541
subst 36540 288 989 18302 36542
= 36536 34098
refl 36535
law 36545
subst 36544 59 64 2847 36546
subst 36537 36538 36514 36543 36547
spec 36448 1 36454
subst 36534 36535 36514 36548 36549
= 36361 64
refl 34354
law 36552
subst 36551 242 35016 35077 36553
subst 36531 36532 36514 36550 36554
refl 36509
law 36556
subst 36530 34354 36514 36555 36557
subst 36513 36515 36473 36529 36558
refl 36510
law 36560
subst 36512 36509 36473 36559 36561
+ 1 36362
= 36363 36563
+ 4714 36509
refl 36565
law 36566
subst 36564 4714 4722 33845 36567
subst 36368 36510 36474 36562 36568
subst 36368 36474 36371 36508 36569
subst 36368 36371 36372 36471 36570
subst 36365 113 17 36367 36571
subst 36355 242 127 36360 36572
mp 36351 36352 36573
intro 36574
mp 36348 929 36575
intro 36576
gen 36577
mp 116 929 36578
intro 36579
dne 36580
mp 36344 929 36581
intro 36582
gen 36583
mp 131 929 36584
intro 36585
dne 36586
intro 36587
intro 36588
gen 36589
gen 36590
gen 36591
gen 36592
mp 158 36340 36593
intro 36594
+ 6737 1
= 36596 133
imp 36597 89
all 36598
imp 36599 89
+ 6756 1
= 36601 6737
imp 36602 89
all 36603
imp 36604 89
+ 6737 8
= 36606 133
spec 36603 8 929
+ 6756 18
= 36609 256
+ 241 1
= 36609 36611
= 36609 1
+ 5 35417
+ 1 36614
+ 242 113
+ 241 224
= 1 36617
= 36617 1
+ 35016 256
+ 35015 35183
= 36621 1
+ 5 35491
spec 36213 1 36214
spec 32 35417 36624
+ 5 35497
+ 17 35499
= 36627 25
refl 36626
law 36629
subst 36628 35497 35491 35512 36630
+ 35015 1
= 36632 35117
spec 35391 218 35392
spec 36633 256 36634
subst 36622 36626 36623 36631 36635
subst 36622 36623 36615 36625 36636
+ 35016 113
+ 35015 224
= 36639 36632
refl 36638
law 36641
subst 36640 113 256 34983 36642
= 36617 35167
refl 36616
law 36645
subst 36644 242 35016 35077 36646
subst 36619 36638 36620 36643 36647
subst 36619 36620 36615 36637 36648
subst 36618 36616 36615 36649 36646
+ 35417 13
+ 127 236
+ 36652 255
= 36653 1
+ 1 35016
+ 112 36655
+ 127 35093
= 36657 1
+ 112 35016
+ 1 36659
+ 127 35015
+ 5 36661
= 36662 8
spec 35436 218 35437
refl 36660
law 36665
subst 36663 36659 36614 36664 36666
spec 35028 35016 35273
subst 36658 36660 36615 36667 36668
+ 218 13
+ 112 36670
+ 127 35122
= 36672 128
= 35122 1
= 35128 8
refl 35310
law 36676
subst 36675 242 35016 35077 36677
spec 35202 5 35510
subst 36674 35310 36655 36678 36679
refl 36671
law 36681
subst 36673 36670 36655 36680 36682
+ 36652 1
+ 127 1523
= 36684 36685
spec 35297 218 35298
spec 36686 13 36687
subst 36654 36671 36656 36683 36688
subst 36654 36656 36615 36669 36689
+ 35417 8
+ 36652 18
= 36692 36684
refl 36691
law 36694
subst 36693 8 13 2887 36695
+ 1 18
= 36609 36697
refl 36606
law 36699
subst 36698 6737 35417 35506 36700
subst 36613 36691 36651 36696 36701
subst 36613 36651 36615 36690 36702
subst 36613 36615 36616 36650 36703
subst 36612 113 17 36367 36704
subst 36610 242 127 36360 36705
mp 36607 36608 36706
intro 36707
mp 36605 929 36708
intro 36709
gen 36710
mp 116 929 36711
intro 36712
dne 36713
mp 36600 929 36714
intro 36715
gen 36716
mp 131 929 36717
intro 36718
dne 36719
intro 36720
intro 36721
gen 36722
gen 36723
gen 36724
gen 36725
mp 145 36595 36726
intro 36727
= 35026 17
spec 4057 8 929
+ 218 18
= 36731 1
= 36731 13
= 1 127
= 1 219
refl 224
law 36736
subst 36735 224 112 929 36737
refl 112
law 36739
subst 36734 112 224 36738 36740
+ 1 35183
+ 219 5
= 1 36743
= 36743 1
+ 35183 1
+ 34297 5
= 36747 1
+ 5 2377
spec 32 127 36624
+ 17 242
= 36751 25
refl 35027
law 36753
subst 36752 128 2377 35306 36754
spec 35387 1 35393
subst 36748 35027 36749 36755 36756
subst 36748 36749 36742 36750 36757
= 36743 13
refl 35066
law 36760
subst 36759 224 35183 35404 36761
subst 36745 36746 36742 36758 36762
subst 36744 35066 36742 36763 36761
+ 127 13
+ 218 255
= 36766 1
+ 5 219
= 36768 8
refl 35167
law 36770
subst 36769 224 35183 35404 36771
spec 35212 5 35213
subst 36767 35167 36742 36772 36773
= 36731 223
refl 35026
law 36776
subst 36775 8 13 2887 36777
subst 36732 36765 36742 36774 36778
subst 36732 36742 35066 36764 36779
subst 36733 224 112 36741 36780
subst 36732 113 17 36367 36781
mp 36729 36730 36782
intro 36783
mp 4059 929 36784
intro 36785
gen 36786
mp 116 929 36787
intro 36788
dne 36789
mp 824 929 36790
intro 36791
gen 36792
mp 116 929 36793
intro 36794
dne 36795
intro 36796
intro 36797
gen 36798
gen 36799
gen 36800
mp 126 36728 36801
intro 36802
= 2505 1
spec 106 0 929
= 2357 1
subst 36806 5 1 929 2523
mp 36804 36805 36807
intro 36808
intro 36809
gen 36810
gen 36811
mp 111 36803 36812
intro 36813
= 4277 184
spec 100 51 929
= 1 6
subst 36817 184 392 5591 36133
subst 5576 392 184 36818 5573
mp 36815 36816 36819
intro 36820
gen 36821
mp 103 36814 36822
intro 36823
spec 95 1 929
spec 3 1 929
mp 3 36825 36826
intro 36827
gen 36828
mp 98 36824 36829
intro 36830
= 1195 1
spec 90 0 929
mp 36832 36833 5581
intro 36834
gen 36835
mp 93 36831 36836
intro 36837
* 69 184
* 17 208
= 36839 36840
imp 84 36841
all 36842
* 59 0
* 5 1079
= 36844 36845
ind 84
* 69 0
= 36848 1
= 1081 70
= 1 1084
mul0 1
law 36852
refl 1079
law 36854
subst 36851 1079 0 36853 36855
refl 1084
law 36857
subst 36850 0 1079 36856 36858
= 1 1081
subst 36860 1084 0 1249 36858
subst 7723 1084 36845 36859 36861
mul0 59
law 36863
subst 36849 0 36845 36862 36864
mp 36846 36847 36865
* 319 6
= 36867 1
+ 82 69
* 319 5
+ 36870 319
= 36871 1
+ 83 69
* 112 69
+ 36874 319
= 36875 1
+ 59 5
* 17 36877
+ 69 17
* 112 36879
= 36880 284
= 1 35692
mulS 5 1
law 36883
refl 208
law 36885
subst 36882 208 36877 36884 36886
refl 36878
law 36888
subst 36881 36877 208 36887 36889
= 1 36880
* 112 6852
+ 36874 284
= 36892 36893
spec 2970 59 2971
spec 36894 5 36895
subst 36891 36878 36873 36896 36889
subst 36876 36878 36840 36890 36897
+ 1 319
= 36871 36899
refl 36869
law 36901
subst 36900 82 83 929 36902
subst 36872 36873 36840 36898 36903
mulS 69 1
law 36905
subst 36868 36869 36840 36904 36906
intro 36907
gen 36908
mp 36843 36866 36909
gen 36910
gen 36911
mp 87 36838 36912
intro 36913
* 337 5
= 36915 1
* 5 337
= 36917 1
+ 1651 64
+ 784 2816
= 36920 1
+ 70 64
+ 148 2816
+ 148 1
= 36923 36924
spec 66 1 929
spec 65 5 36926
refl 36922
law 36928
subst 36925 64 59 36927 36929
= 36920 35771
spec 65 17 36926
refl 36919
law 36933
subst 36931 1651 70 36932 36934
subst 36921 36922 77 36930 36935
* 5 113
+ 784 59
= 36937 36938
spec 73 17 2867
spec 36939 5 36940
subst 36918 36919 77 36936 36941
* 337 1
* 1 337
= 36943 36944
spec 66 18 929
spec 36945 1 36946
subst 36916 2891 77 36942 36947
gen 36948
gen 36949
gen 36950
mp 81 36914 36951
intro 36952
* 17 35910
+ 69 207
= 36954 36955
imp 72 36956
all 36957
* 5 1195
+ 59 1084
= 36959 36960
ind 72
* 17 2505
= 36963 1
= 69 1
+ 59 0
+ 69 0
= 36967 6852
refl 36966
law 36969
subst 36968 0 1084 36861 36970
= 1 36967
add0 59
law 36973
subst 36972 36966 59 36974 36970
subst 36965 36966 36960 36971 36975
= 36963 70
refl 36959
law 36978
subst 36977 1195 1 5581 36979
subst 36964 59 36960 36976 36980
mp 36961 36962 36981
* 112 35927
= 36983 1
* 17 9
* 112 35925
= 36986 1
+ 68 17
* 112 18
+ 36989 112
= 36990 1
+ 71 17
+ 319 148
+ 36993 112
= 36994 1
+ 70 17
+ 69 36996
+ 148 112
+ 319 36998
= 36999 6861
mulS 17 1
law 37001
subst 35609 207 36996 37002 32221
refl 36997
law 37004
subst 37000 36996 207 37003 37005
+ 36993 1
+ 319 36924
= 37007 37008
+ 1645 5
+ 37010 1
+ 1645 8
= 37011 37012
all 37013
spec 23 69 929
spec 37014 70 37015
spec 37009 17 37016
subst 36995 36997 36955 37006 37017
= 36990 256
refl 36988
law 37020
subst 37019 68 71 929 37021
subst 36991 36992 36955 37018 37022
mulS 17 8
law 37024
subst 36987 36988 36955 37023 37025
= 36983 284
refl 36954
law 37028
subst 37027 35910 9 35930 37029
subst 36984 36985 36955 37026 37030
intro 37031
gen 37032
mp 36958 36982 37033
gen 37034
gen 37035
mp 75 36953 37036
intro 37037
* 184 5
= 208 37039
imp 65 37040
all 37041
= 1079 48
ind 65
= 1084 1
* 0 5
= 1 37046
spec 49 1 929
refl 48
law 37049
subst 37047 48 0 37048 37050
subst 37045 0 48 37051 36853
mp 37043 37044 37052
= 35692 1
= 36879 1
+ 64 5
* 6 17
= 1 37057
spec 62 1 929
spec 61 5 37059
refl 37039
law 37061
subst 37058 37039 37056 37060 37062
= 36879 42
refl 36877
law 37065
subst 37064 59 64 929 37066
subst 37055 37056 37039 37063 37067
subst 37054 36877 37039 37068 36884
intro 37069
gen 37070
mp 37042 37053 37071
gen 37072
mp 67 37038 37073
intro 37074
* 6 184
+ 208 184
= 37076 37077
imp 61 37078
all 37079
* 184 0
+ 1079 0
= 37081 37082
ind 61
* 6 0
= 37085 1
+ 1084 0
= 1 37087
add0 1079
law 37089
refl 37082
law 37091
subst 37088 37082 1079 37090 37092
subst 7723 1079 37082 37093 36856
mul0 184
law 37095
subst 37086 0 37082 37094 37096
mp 37083 37084 37097
* 159 6
= 37099 1
+ 58 6
* 159 5
+ 37102 159
= 37103 1
+ 60 6
+ 69 5
+ 37106 159
= 37107 1
+ 60 5
s 37109
+ 37106 17
s 37111
= 37112 1
+ 36877 1
s 37114
+ 36879 5
s 37116
= 37117 1
+ 36877 184
+ 36879 6
= 37120 36173
refl 37119
law 37122
subst 37121 36877 208 36887 37123
= 1 37120
addS 36877 1
law 37126
subst 37125 37119 37115 37127 37123
subst 37118 37119 37077 37124 37128
= 37112 184
+ 37106 1
+ 6852 5
= 37131 37132
+ 319 5
+ 37134 1
+ 6861 5
= 37135 37136
all 37137
spec 29 59 929
spec 37138 1 37139
spec 37133 5 37140
refl 37110
law 37142
subst 37130 37109 37114 37141 37143
subst 37113 37115 37077 37129 37144
addS 60 5
law 37146
subst 37108 37110 37077 37145 37147
= 37103 36177
refl 37101
law 37150
subst 37149 58 60 929 37151
subst 37104 37105 37077 37148 37152
mulS 6 1
law 37154
subst 37100 37101 37077 37153 37155
intro 37156
gen 37157
mp 37080 37098 37158
gen 37159
mp 63 37075 37160
intro 37161
* 51 184
= 37163 184
imp 56 37164
all 37165
* 51 0
= 37167 0
ind 56
mul0 51
law 37170
mp 37168 37169 37171
* 51 6
= 37173 1
+ 55 51
+ 5534 51
= 37176 1
+ 55 0
s 37178
+ 5534 0
s 37180
= 37181 1
s 55
s 5534
= 37184 184
refl 37183
law 37186
subst 37185 55 1 929 37187
= 37181 184
add0 55
law 37190
refl 37179
law 37192
subst 37189 37178 55 37191 37193
subst 37182 37183 184 37188 37194
addS 55 0
law 37196
subst 37177 37179 184 37195 37197
mulS 51 1
law 37199
subst 37174 37175 184 37198 37200
intro 37201
gen 37202
mp 37166 37172 37203
mp 57 37162 37204
intro 37205
= 5512 1
+ 1079 1
+ 1084 5
= 37209 1
= 37209 13
refl 37208
law 37212
subst 37211 1079 0 36853 37213
subst 37210 2 1 36826 37214
mulS 1 0
law 37216
subst 37207 37208 1 37215 37217
gen 37218
mp 54 37206 37219
intro 37220
= 32192 0
imp 49 37222
all 37223
= 1098 0
ind 49
mp 37225 37226 1218
= 32211 1
+ 48 0
+ 37046 0
= 37230 1
add0 48
law 37232
subst 37231 48 0 929 37233
mulS 0 1
law 37235
subst 37228 37229 0 37234 37236
intro 37237
gen 37238
mp 37224 37227 37239
mp 50 37221 37240
intro 37241
= 113 25
imp 37243 35616
= 128 8
imp 37245 32200
all 37246
spec 40 17 929
spec 37247 5 37248
spec 37244 1 37249
= 135 1
= 36252 1
spec 14 5 5572
subst 37252 13 8 37253 929
subst 37251 42 8 37254 36289
mp 36 37250 37255
intro 37256
gen 37257
gen 37258
gen 37259
mp 47 37242 37260
intro 37261
+ 17 184
= 37263 35910
imp 37264 37
imp 38 37265
all 37266
= 2505 1195
imp 37268 104
ind 38
subst 36806 1195 1 5581 929
subst 6513 2505 1 37271 32140
intro 37272
mp 37269 37270 37273
= 36248 9
inj 25 8
law 37276
+ 112 6
= 37278 1
subst 37279 35910 9 35930 929
= 1 37278
addS 17 1
law 37282
refl 37263
law 37284
subst 37281 37263 36248 37283 37285
subst 36250 37263 9 37280 37286
mp 37275 37277 37287
mp 36 929 37288
intro 37289
intro 37290
gen 37291
mp 37267 37274 37292
gen 37293
gen 37294
mp 41 37262 37295
intro 37296
+ 112 18
= 37298 1
+ 337 5
= 37300 1
+ 255 1
+ 2907 1
= 37303 35024
spec 35391 17 35392
spec 37304 1 37305
= 37300 13
refl 19
law 37308
subst 37307 18 255 34988 37309
subst 37301 37302 31 37306 37310
= 1 37300
+ 337 1
= 37313 35023
spec 35068 5 35069
spec 37314 1 37315
subst 37312 19 20 37316 37309
subst 37299 19 31 37311 37317
gen 37318
gen 37319
gen 37320
mp 35 37297 37321
intro 37322
+ 17 13
+ 135 17
= 1 37325
spec 35068 1 35069
spec 35390 5 37327
refl 26
law 37329
subst 37326 26 37324 37328 37330
= 37298 113
refl 20
law 37333
subst 37332 8 13 2887 37334
subst 37299 37324 26 37331 37335
subst 37301 20 26 37336 37316
gen 37337
gen 37338
gen 37339
mp 30 37323 37340
intro 37341
+ 18 184
+ 17 35910
= 37343 37344
imp 21 37345
all 37346
+ 8 0
+ 5 1195
= 37348 37349
ind 21
+ 18 0
= 37352 1
= 18 25
= 1 2505
refl 1195
law 37356
subst 37355 1195 1 5581 37357
subst 37354 1 1195 37358 30958
add0 8
law 37360
subst 37353 8 37349 37359 37361
mp 37350 37351 37362
+ 337 6
= 37364 1
s 19
s 37300
= 37367 1
s 20
s 37298
= 37370 1
+ 17 9
+ 112 35925
= 37373 113
refl 37372
law 37375
subst 37374 9 35910 35933 37376
= 1 37373
addS 17 8
law 37379
subst 37378 37372 37369 37380 37376
subst 37371 37372 37344 37377 37381
= 37367 184
refl 37366
law 37384
subst 37383 19 20 929 37385
subst 37368 37369 37344 37382 37386
addS 18 1
law 37388
subst 37365 37366 37344 37387 37389
intro 37390
gen 37391
mp 37347 37363 37392
gen 37393
gen 37394
mp 24 37342 37395
intro 37396
+ 184 5
= 35910 37398
imp 14 37399
all 37400
= 1195 2
ind 14
= 1 32861
refl 2
law 37405
subst 37404 2 1 36826 37406
subst 36804 1 2 37407 5581
mp 37402 37403 37408
s 13
+ 6 17
= 1 37411
spec 11 1 929
spec 10 5 37413
refl 37398
law 37415
subst 37412 37398 37410 37414 37416
= 35925 184
refl 9
law 37419
subst 37418 8 13 929 37420
subst 35926 37410 37398 37417 37421
subst 36185 9 37398 37422 35930
intro 37423
gen 37424
mp 37401 37409 37425
gen 37426
mp 16 37397 37427
intro 37428
+ 6 184
s 35910
= 37430 37431
imp 10 37432
all 37433
+ 184 0
= 37435 5577
ind 10
+ 6 0
= 37438 1
subst 36111 1 1195 37358 36133
add0 184
law 37441
subst 37439 184 5577 37440 37442
mp 37436 37437 37443
+ 159 6
= 37445 1
s 7
s 36186
= 37448 1
s 9
s 35925
= 37451 184
refl 37450
law 37453
subst 37452 9 35910 35933 37454
= 37448 184
refl 37447
law 37457
subst 37456 7 9 929 37458
subst 37449 37450 37431 37455 37459
addS 6 1
law 37461
subst 37446 37447 37431 37460 37462
intro 37463
gen 37464
mp 37434 37444 37465
gen 37466
mp 12 37429 37467
intro 37468
+ 0 184
= 37470 184
imp 3 37471
all 37472
= 1202 0
ind 3
mp 37474 37475 1204
+ 0 6
= 37477 1
s 2
s 32861
= 37480 184
refl 37479
law 37482
subst 37481 2 1 929 37483
addS 0 1
law 37485
subst 37478 37479 184 37484 37486
intro 37487
gen 37488
mp 37473 37476 37489
mp 4 37469 37490"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → (((∀ n14 : Nat, ((((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10) → False)) → False) → ((∀ n14 : Nat, ((((n2 + n3) + n14) = (n10 + n11)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n8) → False)) → False) → ((∀ n10 : Nat, ((((Nat.succ (((n7 * n2) + (n6 * n3)) + ((n1 * ((n8 * n5) + (n9 * n4))) + (n0 * ((n9 * n5) + (n8 * n4)))))) + n10) = (((n6 * n2) + (n7 * n3)) + ((n0 * ((n8 * n5) + (n9 * n4))) + (n1 * ((n9 * n5) + (n8 * n4)))))) → False)) → False))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → (((∀ n14 : Nat, ((((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10) → False)) → False) → ((∀ n14 : Nat, ((((n2 + n3) + n14) = (n10 + n11)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n8) → False)) → False) → ((∀ n10 : Nat, ((((Nat.succ ((((n6 * n2) + (n7 * n3)) + ((n0 * ((n8 * n5) + (n9 * n4))) + (n1 * ((n9 * n5) + (n8 * n4))))) + n7)) + n10) = ((((n7 * n2) + (n6 * n3)) + ((n1 * ((n8 * n5) + (n9 * n4))) + (n0 * ((n9 * n5) + (n8 * n4))))) + n6)) → False)) → False))))))))))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2)) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = n4)) ∧ (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10)) → (∃ n14 : Nat, (((n2 + n3) + n14) = (n10 + n11))))))))))))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6)) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n8)) → (∃ n10 : Nat, (((Nat.succ (((n7 * n2) + (n6 * n3)) + ((n1 * ((n8 * n5) + (n9 * n4))) + (n0 * ((n9 * n5) + (n8 * n4)))))) + n10) = (((n6 * n2) + (n7 * n3)) + ((n0 * ((n8 * n5) + (n9 * n4))) + (n1 * ((n9 * n5) + (n8 * n4))))))))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2)) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = n4)) ∧ (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10)) → (∃ n14 : Nat, (((n2 + n3) + n14) = (n10 + n11))))))))))))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6)) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n8)) → (∃ n10 : Nat, (((Nat.succ ((((n6 * n2) + (n7 * n3)) + ((n0 * ((n8 * n5) + (n9 * n4))) + (n1 * ((n9 * n5) + (n8 * n4))))) + n7)) + n10) = ((((n7 * n2) + (n6 * n3)) + ((n1 * ((n8 * n5) + (n9 * n4))) + (n0 * ((n9 * n5) + (n8 * n4))))) + n6)))))))))))))))))))))))) :=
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
