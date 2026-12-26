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
+ 1 0
* 2 2
+ 3 1
+ 0 0
* 5 5
+ 6 0
+ 4 7
* 8 8
+ 9 4
s 10
v n0
+ 11 12
v n1
* 1 14
s 15
= 13 16
bot
imp 17 18
all 19
imp 20 18
v n2
* 12 16
+ 23 10
= 22 24
imp 25 18
all 26
imp 27 18
imp 28 18
imp 21 29
imp 30 18
v n6
v n5
+ 32 33
* 34 34
+ 35 32
v n4
v n3
+ 37 38
* 39 39
+ 40 37
+ 36 41
* 42 42
+ 43 36
s 44
+ 45 12
= 46 16
imp 47 18
all 48
imp 49 18
+ 23 44
= 22 51
imp 52 18
all 53
imp 54 18
imp 55 18
imp 50 56
imp 57 18
s 38
+ 59 12
= 60 0
imp 61 18
all 62
imp 63 18
s 22
+ 65 12
* 59 37
s 67
= 66 68
imp 69 18
all 70
imp 71 18
* 12 68
+ 73 22
= 33 74
imp 75 18
all 76
imp 77 18
imp 78 18
imp 72 79
imp 80 18
s 14
+ 82 12
s 59
* 84 37
s 85
= 83 86
imp 87 18
all 88
imp 89 18
* 12 86
+ 91 14
= 33 92
imp 93 18
all 94
imp 95 18
imp 96 18
imp 90 97
imp 98 18
v n9
v n7
+ 101 32
* 102 102
+ 103 101
+ 33 37
* 105 105
+ 106 33
+ 104 107
* 108 108
+ 109 104
= 100 110
v n8
+ 38 22
* 113 113
+ 114 38
+ 14 12
* 116 116
+ 117 14
+ 115 118
* 119 119
+ 120 115
= 112 121
* 38 22
= 123 0
v n20
* 101 125
v n19
* 32 127
+ 126 128
v n22
v n18
* 33 131
v n17
* 37 133
+ 132 134
* 130 135
v n21
* 37 131
* 33 133
+ 138 139
* 137 140
+ 136 141
+ 129 142
+ 143 22
* 32 125
* 101 127
+ 145 146
* 137 135
* 130 140
+ 148 149
+ 147 150
+ 151 38
= 144 152
* 14 12
= 154 0
* 101 131
* 32 133
+ 156 157
* 33 125
* 37 127
+ 159 160
+ 158 161
+ 162 12
* 32 131
* 101 133
+ 164 165
* 37 125
* 33 127
+ 167 168
+ 166 169
+ 170 14
= 163 171
imp 172 18
imp 155 173
imp 174 18
imp 175 18
imp 153 176
imp 177 18
imp 178 18
imp 124 179
imp 180 18
imp 181 18
imp 122 182
imp 183 18
imp 184 18
imp 111 185
imp 186 18
imp 187 18
all 188
imp 189 18
imp 190 18
all 191
imp 192 18
imp 193 18
all 194
imp 195 18
imp 196 18
all 197
imp 198 18
imp 199 18
all 200
imp 201 18
imp 202 18
all 203
imp 204 18
imp 205 18
all 206
imp 207 18
imp 208 18
all 209
imp 210 18
imp 99 211
imp 81 212
imp 64 213
all 214
all 215
all 216
imp 217 18
imp 58 218
imp 219 18
imp 220 18
imp 31 221
imp 222 18
imp 223 18
all 224
imp 225 18
imp 226 18
all 227
imp 228 18
= 1 38
= 0 22
= 0 14
= 0 12
imp 233 18
imp 232 234
imp 235 18
imp 236 18
imp 231 237
imp 238 18
imp 239 18
imp 230 240
imp 241 18
imp 229 242
all 243
all 244
all 245
all 246
all 247
all 248
all 249
all 250
all 251
all 252
s 101
s 254
* 255 14
s 256
= 46 257
imp 258 18
all 259
imp 260 18
* 12 257
+ 262 44
= 22 263
imp 264 18
all 265
imp 266 18
imp 267 18
imp 261 268
imp 269 18
v n10
s 271
= 60 272
imp 273 18
all 274
imp 275 18
* 101 137
+ 277 145
v n23
+ 168 138
* 279 280
+ 160 132
* 130 282
+ 281 283
+ 278 284
+ 285 22
* 32 137
+ 287 126
* 130 280
* 279 282
+ 289 290
+ 288 291
+ 292 38
= 286 293
+ 146 164
* 33 137
+ 296 167
+ 295 297
+ 298 12
+ 128 156
* 37 137
+ 301 159
+ 300 302
+ 303 14
= 299 304
imp 305 18
imp 155 306
imp 307 18
imp 308 18
imp 294 309
imp 310 18
imp 311 18
imp 124 312
imp 313 18
imp 314 18
imp 122 315
imp 316 18
imp 317 18
imp 111 318
imp 319 18
imp 320 18
all 321
imp 322 18
imp 323 18
all 324
imp 325 18
imp 326 18
all 327
imp 328 18
imp 329 18
all 330
imp 331 18
imp 332 18
all 333
imp 334 18
imp 335 18
all 336
imp 337 18
imp 338 18
all 339
imp 340 18
imp 341 18
all 342
imp 343 18
imp 99 344
imp 81 345
imp 276 346
all 347
all 348
all 349
imp 350 18
imp 270 351
imp 352 18
imp 353 18
imp 31 354
imp 355 18
imp 356 18
all 357
imp 358 18
imp 359 18
all 360
imp 361 18
v n11
s 363
* 364 14
s 365
= 46 366
imp 367 18
all 368
imp 369 18
* 12 366
+ 371 44
= 22 372
imp 373 18
all 374
imp 375 18
imp 376 18
imp 370 377
imp 378 18
v n14
= 60 380
imp 381 18
all 382
imp 383 18
v n25
* 101 385
v n24
* 32 387
+ 386 388
v n27
* 33 279
* 37 130
+ 391 392
* 390 393
v n26
* 37 279
* 33 130
+ 396 397
* 395 398
+ 394 399
+ 389 400
+ 401 22
* 32 385
* 101 387
+ 403 404
* 395 393
* 390 398
+ 406 407
+ 405 408
+ 409 38
= 402 410
* 101 279
* 32 130
+ 412 413
* 33 385
* 37 387
+ 415 416
+ 414 417
+ 418 12
* 32 279
* 101 130
+ 420 421
* 37 385
* 33 387
+ 423 424
+ 422 425
+ 426 14
= 419 427
imp 428 18
imp 155 429
imp 430 18
imp 431 18
imp 411 432
imp 433 18
imp 434 18
imp 124 435
imp 436 18
imp 437 18
imp 122 438
imp 439 18
imp 440 18
imp 111 441
imp 442 18
imp 443 18
all 444
imp 445 18
imp 446 18
all 447
imp 448 18
imp 449 18
all 450
imp 451 18
imp 452 18
all 453
imp 454 18
imp 455 18
all 456
imp 457 18
imp 458 18
all 459
imp 460 18
imp 461 18
all 462
imp 463 18
imp 464 18
all 465
imp 466 18
imp 99 467
imp 81 468
imp 384 469
all 470
all 471
all 472
imp 473 18
imp 379 474
imp 475 18
imp 476 18
imp 31 477
imp 478 18
imp 479 18
all 480
imp 481 18
imp 482 18
all 483
imp 484 18
* 101 32
= 486 0
v n12
* 38 488
* 22 363
+ 489 490
* 14 271
* 12 100
+ 492 493
* 380 494
v n13
* 12 271
* 14 100
+ 497 498
* 496 499
+ 495 500
+ 491 501
+ 502 32
* 22 488
* 38 363
+ 504 505
* 496 494
* 380 499
+ 507 508
+ 506 509
+ 510 101
= 503 511
* 33 37
= 513 0
* 38 271
* 22 100
+ 515 516
* 14 488
* 12 363
+ 518 519
+ 517 520
+ 521 37
* 22 271
* 38 100
+ 523 524
* 12 488
* 14 363
+ 526 527
+ 525 528
+ 529 33
= 522 530
imp 531 18
imp 514 532
imp 533 18
imp 534 18
imp 512 535
imp 536 18
imp 537 18
imp 487 538
imp 539 18
imp 540 18
imp 485 541
imp 542 18
imp 543 18
all 544
imp 545 18
imp 546 18
all 547
imp 548 18
imp 549 18
all 550
imp 551 18
imp 552 18
all 553
imp 554 18
imp 362 555
all 556
all 557
all 558
all 559
all 560
all 561
all 562
all 563
all 564
all 565
all 566
+ 271 100
* 568 568
+ 569 271
+ 112 101
* 571 571
+ 572 112
+ 570 573
* 574 574
+ 575 570
s 576
+ 577 12
= 578 366
imp 579 18
all 580
imp 581 18
+ 371 576
= 22 583
imp 584 18
all 585
imp 586 18
imp 587 18
imp 582 588
imp 589 18
imp 590 474
imp 591 18
imp 592 18
imp 31 593
imp 594 18
imp 595 18
all 596
imp 597 18
imp 598 18
all 599
imp 600 18
* 101 488
* 32 363
+ 602 603
* 33 271
* 37 100
+ 605 606
* 380 607
* 37 271
* 33 100
+ 609 610
* 496 611
+ 608 612
+ 604 613
+ 614 22
* 32 488
* 101 363
+ 616 617
* 496 607
* 380 611
+ 619 620
+ 618 621
+ 622 38
= 615 623
* 101 271
* 32 100
+ 625 626
* 33 488
* 37 363
+ 628 629
+ 627 630
+ 631 12
* 32 271
* 101 100
+ 633 634
* 37 488
* 33 363
+ 636 637
+ 635 638
+ 639 14
= 632 640
imp 641 18
imp 155 642
imp 643 18
imp 644 18
imp 624 645
imp 646 18
imp 647 18
imp 124 648
imp 649 18
s 364
* 651 14
s 652
= 46 653
imp 654 18
all 655
imp 656 18
* 12 653
+ 658 44
= 22 659
imp 660 18
all 661
imp 662 18
imp 663 18
imp 657 664
imp 665 18
s 380
= 60 667
imp 668 18
all 669
imp 670 18
imp 671 469
all 672
all 673
all 674
imp 675 18
imp 666 676
imp 677 18
imp 678 18
imp 31 679
imp 680 18
imp 681 18
all 682
imp 683 18
imp 684 18
all 685
imp 686 18
imp 650 687
imp 601 688
all 689
all 690
all 691
all 692
all 693
all 694
all 695
all 696
all 697
all 698
all 699
all 700
all 701
all 702
all 703
* 254 14
s 705
= 46 706
imp 707 18
all 708
imp 709 18
* 12 706
+ 711 44
= 22 712
imp 713 18
all 714
imp 715 18
imp 716 18
imp 710 717
imp 718 18
= 60 271
imp 720 18
all 721
imp 722 18
imp 723 346
all 724
all 725
all 726
imp 727 18
imp 719 728
imp 729 18
imp 730 18
imp 31 731
imp 732 18
imp 733 18
all 734
imp 735 18
imp 736 18
all 737
imp 738 18
imp 739 18
all 740
imp 741 18
imp 742 18
all 743
imp 744 18
imp 745 18
all 746
imp 747 18
imp 748 18
all 749
imp 750 18
all 751
all 752
all 753
all 754
all 755
all 756
all 757
= 101 38
= 32 22
= 33 14
= 37 12
imp 762 18
imp 761 763
imp 764 18
imp 765 18
imp 760 766
imp 767 18
imp 768 18
imp 759 769
imp 770 18
imp 485 771
imp 601 772
all 773
all 774
all 775
all 776
all 777
all 778
all 779
all 780
all 781
all 782
all 783
all 784
all 785
all 786
all 787
imp 687 650
imp 601 789
all 790
all 791
all 792
all 793
all 794
all 795
all 796
all 797
all 798
all 799
all 800
all 801
all 802
all 803
all 804
imp 805 18
imp 788 806
imp 807 18
imp 808 18
imp 758 809
imp 810 18
imp 811 18
imp 704 812
imp 813 18
imp 814 18
imp 567 815
imp 816 18
imp 817 18
imp 253 818
imp 819 18
v n15
* 821 380
= 822 0
* 496 488
= 824 0
* 363 271
= 826 0
* 496 496
* 488 488
+ 828 829
* 363 363
* 271 271
+ 831 832
* 380 833
* 271 363
+ 835 826
* 821 836
+ 834 837
+ 830 838
+ 839 0
* 488 496
+ 841 824
* 821 833
* 380 836
+ 843 844
+ 842 845
+ 846 1
= 840 847
+ 1 496
s 849
+ 850 12
= 851 380
imp 852 18
all 853
imp 854 18
+ 364 12
= 856 488
imp 857 18
all 858
imp 859 18
+ 272 12
= 861 100
imp 862 18
all 863
imp 864 18
s 488
* 866 14
s 867
= 578 868
imp 869 18
all 870
imp 871 18
* 12 868
+ 873 576
= 22 874
imp 875 18
all 876
imp 877 18
imp 878 18
imp 872 879
imp 880 18
= 60 821
imp 882 18
all 883
imp 884 18
* 101 395
+ 886 403
v n28
+ 424 396
* 888 889
+ 416 391
* 390 891
+ 890 892
+ 887 893
+ 894 22
* 32 395
+ 896 386
* 390 889
* 888 891
+ 898 899
+ 897 900
+ 901 38
= 895 902
+ 404 420
* 33 395
+ 905 423
+ 904 906
+ 907 12
+ 388 412
* 37 395
+ 910 415
+ 909 911
+ 912 14
= 908 913
imp 914 18
imp 155 915
imp 916 18
imp 917 18
imp 903 918
imp 919 18
imp 920 18
imp 124 921
imp 922 18
imp 923 18
imp 122 924
imp 925 18
imp 926 18
imp 111 927
imp 928 18
imp 929 18
all 930
imp 931 18
imp 932 18
all 933
imp 934 18
imp 935 18
all 936
imp 937 18
imp 938 18
all 939
imp 940 18
imp 941 18
all 942
imp 943 18
imp 944 18
all 945
imp 946 18
imp 947 18
all 948
imp 949 18
imp 950 18
all 951
imp 952 18
imp 99 953
imp 81 954
imp 885 955
all 956
all 957
all 958
imp 959 18
imp 881 960
imp 961 18
imp 962 18
imp 31 963
imp 964 18
imp 965 18
all 966
imp 967 18
imp 968 18
all 969
imp 970 18
imp 384 955
all 972
all 973
all 974
imp 975 18
imp 379 976
imp 977 18
imp 978 18
imp 31 979
imp 980 18
imp 981 18
all 982
imp 983 18
imp 984 18
all 985
imp 986 18
+ 32 14
s 988
+ 989 12
+ 33 22
= 990 991
imp 992 18
all 993
imp 994 18
imp 987 995
imp 971 996
imp 865 997
imp 860 998
imp 855 999
imp 848 1000
imp 827 1001
imp 825 1002
imp 823 1003
all 1004
all 1005
all 1006
all 1007
all 1008
all 1009
all 1010
all 1011
all 1012
all 1013
all 1014
all 1015
all 1016
all 1017
all 1018
all 1019
v n16
* 133 1021
= 1022 0
* 821 821
* 380 380
+ 1024 1025
* 1021 830
* 133 842
+ 1027 1028
+ 1026 1029
+ 1030 0
* 380 821
+ 1032 822
* 133 830
* 1021 842
+ 1034 1035
+ 1033 1036
+ 1037 1
= 1031 1038
+ 1 821
s 1040
+ 1041 12
= 1042 1021
imp 1043 18
all 1044
imp 1045 18
s 496
+ 1047 12
= 1048 380
imp 1049 18
all 1050
imp 1051 18
* 38 38
* 22 22
+ 1053 1054
* 14 14
* 12 12
+ 1056 1057
* 125 1058
* 12 14
+ 1060 154
* 137 1061
+ 1059 1062
+ 1055 1063
+ 1064 0
* 22 38
+ 1066 123
* 137 1058
* 125 1061
+ 1068 1069
+ 1067 1070
+ 1071 1
= 1065 1072
+ 1 38
s 1074
+ 1075 12
= 1076 37
imp 1077 18
all 1078
imp 1079 18
+ 125 127
+ 1081 12
= 1082 39
imp 1083 18
all 1084
imp 1085 18
imp 1080 1086
imp 1073 1087
imp 155 1088
imp 124 1089
all 1090
all 1091
all 1092
all 1093
imp 1094 18
imp 1052 1095
imp 1096 18
imp 1097 18
imp 1046 1098
imp 1099 18
* 100 112
= 1101 0
= 271 0
* 667 14
s 1104
= 578 1105
imp 1106 18
all 1107
imp 1108 18
* 12 1105
+ 1110 576
= 22 1111
imp 1112 18
all 1113
imp 1114 18
imp 1115 18
imp 1109 1116
imp 1117 18
= 60 133
imp 1119 18
all 1120
imp 1121 18
* 101 888
* 32 390
+ 1123 1124
v n30
* 1126 906
v n29
* 1128 911
+ 1127 1129
+ 1125 1130
+ 1131 22
* 32 888
* 101 390
+ 1133 1134
* 1128 906
* 1126 911
+ 1136 1137
+ 1135 1138
+ 1139 38
= 1132 1140
* 33 888
* 37 390
+ 1142 1143
+ 887 1144
+ 1145 12
* 37 888
* 33 390
+ 1147 1148
+ 897 1149
+ 1150 14
= 1146 1151
imp 1152 18
imp 155 1153
imp 1154 18
imp 1155 18
imp 1141 1156
imp 1157 18
imp 1158 18
imp 124 1159
imp 1160 18
imp 1161 18
imp 122 1162
imp 1163 18
imp 1164 18
imp 111 1165
imp 1166 18
imp 1167 18
all 1168
imp 1169 18
imp 1170 18
all 1171
imp 1172 18
imp 1173 18
all 1174
imp 1175 18
imp 1176 18
all 1177
imp 1178 18
imp 1179 18
all 1180
imp 1181 18
imp 1182 18
all 1183
imp 1184 18
imp 1185 18
all 1186
imp 1187 18
imp 1188 18
all 1189
imp 1190 18
imp 99 1191
imp 81 1192
imp 1122 1193
all 1194
all 1195
all 1196
imp 1197 18
imp 1118 1198
imp 1199 18
imp 1200 18
imp 31 1201
imp 1202 18
imp 1203 18
all 1204
imp 1205 18
imp 1206 18
all 1207
imp 1208 18
imp 1103 1209
= 363 0
+ 1 12
= 1212 363
imp 1213 18
all 1214
imp 1215 18
s 133
* 1217 14
s 1218
= 46 1219
imp 1220 18
all 1221
imp 1222 18
* 12 1219
+ 1224 44
= 22 1225
imp 1226 18
all 1227
imp 1228 18
imp 1229 18
imp 1223 1230
imp 1231 18
= 60 125
imp 1233 18
all 1234
imp 1235 18
v n32
* 101 1237
v n31
* 32 1239
+ 1238 1240
v n34
* 33 1126
* 37 1128
+ 1243 1244
* 1242 1245
v n33
* 37 1126
* 33 1128
+ 1248 1249
* 1247 1250
+ 1246 1251
+ 1241 1252
+ 1253 22
* 32 1237
* 101 1239
+ 1255 1256
* 1247 1245
* 1242 1250
+ 1258 1259
+ 1257 1260
+ 1261 38
= 1254 1262
* 101 1126
* 32 1128
+ 1264 1265
* 33 1237
* 37 1239
+ 1267 1268
+ 1266 1269
+ 1270 12
* 32 1126
* 101 1128
+ 1272 1273
* 37 1237
* 33 1239
+ 1275 1276
+ 1274 1277
+ 1278 14
= 1271 1279
imp 1280 18
imp 155 1281
imp 1282 18
imp 1283 18
imp 1263 1284
imp 1285 18
imp 1286 18
imp 124 1287
imp 1288 18
imp 1289 18
imp 122 1290
imp 1291 18
imp 1292 18
imp 111 1293
imp 1294 18
imp 1295 18
all 1296
imp 1297 18
imp 1298 18
all 1299
imp 1300 18
imp 1301 18
all 1302
imp 1303 18
imp 1304 18
all 1305
imp 1306 18
imp 1307 18
all 1308
imp 1309 18
imp 1310 18
all 1311
imp 1312 18
imp 1313 18
all 1314
imp 1315 18
imp 1316 18
all 1317
imp 1318 18
imp 99 1319
imp 81 1320
imp 1236 1321
all 1322
all 1323
all 1324
imp 1325 18
imp 1232 1326
imp 1327 18
imp 1328 18
imp 31 1329
imp 1330 18
imp 1331 18
all 1332
imp 1333 18
imp 1334 18
all 1335
imp 1336 18
= 363 38
= 271 22
= 100 12
= 112 14
imp 1341 18
imp 1340 1342
imp 1343 18
imp 1344 18
imp 1339 1345
imp 1346 18
imp 1347 18
imp 1338 1348
imp 1349 18
imp 1337 1350
all 1351
all 1352
all 1353
all 1354
imp 1216 1355
imp 1211 1356
imp 1357 18
imp 1210 1358
imp 1359 18
= 112 0
= 46 868
imp 1362 18
all 1363
imp 1364 18
+ 873 44
= 22 1366
imp 1367 18
all 1368
imp 1369 18
imp 1370 18
imp 1365 1371
imp 1372 18
imp 885 1193
all 1374
all 1375
all 1376
imp 1377 18
imp 1373 1378
imp 1379 18
imp 1380 18
imp 31 1381
imp 1382 18
imp 1383 18
all 1384
imp 1385 18
imp 1386 18
all 1387
imp 1388 18
imp 1361 1389
= 100 0
= 1212 100
imp 1392 18
all 1393
imp 1394 18
s 821
* 1396 14
s 1397
= 46 1398
imp 1399 18
all 1400
imp 1401 18
* 12 1398
+ 1403 44
= 22 1404
imp 1405 18
all 1406
imp 1407 18
imp 1408 18
imp 1402 1409
imp 1410 18
= 60 131
imp 1412 18
all 1413
imp 1414 18
imp 1415 1321
all 1416
all 1417
all 1418
imp 1419 18
imp 1411 1420
imp 1421 18
imp 1422 18
imp 31 1423
imp 1424 18
imp 1425 18
all 1426
imp 1427 18
imp 1428 18
all 1429
imp 1430 18
= 33 12
= 37 14
imp 1433 18
imp 1432 1434
imp 1435 18
imp 1436 18
imp 760 1437
imp 1438 18
imp 1439 18
imp 759 1440
imp 1441 18
imp 1431 1442
all 1443
all 1444
all 1445
all 1446
imp 1395 1447
imp 1391 1448
imp 1449 18
imp 1390 1450
imp 1451 18
+ 488 100
s 1453
+ 1454 12
+ 363 271
= 1455 1456
imp 1457 18
all 1458
imp 1459 18
imp 1103 18
imp 1361 18
imp 1462 995
imp 1461 1463
imp 1460 1464
imp 1452 1465
imp 1360 1466
imp 1102 1467
imp 827 1468
imp 1100 1469
imp 1039 1470
imp 825 1471
imp 823 1472
imp 1023 1473
all 1474
all 1475
all 1476
all 1477
all 1478
all 1479
all 1480
all 1481
all 1482
all 1483
all 1484
all 1485
all 1486
all 1487
all 1488
all 1489
all 1490
all 1491
imp 1020 1492
imp 820 1493"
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
s 17
+ 108 1
= 109 6
imp 110 80
all 111
imp 112 80
imp 89 113
all 114
all 115
= 1 0
imp 117 80
s 1
= 5 119
imp 120 80
all 121
imp 122 80
imp 118 123
all 124
imp 89 80
= 8 17
imp 127 80
all 128
imp 129 80
imp 126 130
all 131
all 132
imp 85 80
= 109 5
imp 135 80
all 136
imp 137 80
imp 134 138
imp 89 139
all 140
all 141
= 8 0
imp 143 117
all 144
all 145
* 17 119
* 5 119
= 147 148
imp 149 37
imp 98 150
all 151
all 152
all 153
all 150
all 155
all 156
+ 51 5
s 158
+ 159 1
= 160 17
imp 161 80
all 162
imp 163 80
= 7 17
imp 165 80
all 166
imp 167 80
imp 164 168
all 169
all 170
= 56 0
= 5 0
imp 118 173
imp 172 174
all 175
all 176
+ 51 0
* 178 178
+ 179 51
+ 0 0
* 181 181
+ 182 0
+ 180 183
* 184 184
+ 185 180
s 186
+ 187 1
* 51 5
s 189
= 188 190
imp 191 80
all 192
imp 193 80
* 1 190
+ 195 186
= 17 196
imp 197 80
all 198
imp 199 80
imp 200 80
imp 194 201
imp 202 80
v n6
v n5
+ 204 205
* 206 206
+ 207 204
v n4
+ 209 93
* 210 210
+ 211 209
+ 208 212
* 213 213
+ 214 208
s 215
+ 216 1
= 217 190
imp 218 80
all 219
imp 220 80
+ 195 215
= 17 222
imp 223 80
all 224
imp 225 80
imp 226 80
imp 221 227
imp 228 80
s 93
+ 230 1
= 231 0
imp 232 80
all 233
imp 234 80
* 230 209
s 236
= 109 237
imp 238 80
all 239
imp 240 80
* 1 237
+ 242 17
= 205 243
imp 244 80
all 245
imp 246 80
imp 247 80
imp 241 248
imp 249 80
s 230
* 251 209
s 252
= 7 253
imp 254 80
all 255
imp 256 80
* 1 253
+ 258 5
= 205 259
imp 260 80
all 261
imp 262 80
imp 263 80
imp 257 264
imp 265 80
v n9
v n7
+ 268 204
* 269 269
+ 270 268
+ 205 209
* 272 272
+ 273 205
+ 271 274
* 275 275
+ 276 271
= 267 277
v n8
+ 93 17
* 280 280
+ 281 93
* 8 8
+ 283 5
+ 282 284
* 285 285
+ 286 282
= 279 287
* 93 17
= 289 0
v n20
* 268 291
v n19
* 204 293
+ 292 294
v n22
v n18
* 205 297
v n17
* 209 299
+ 298 300
* 296 301
v n21
* 209 297
* 205 299
+ 304 305
* 303 306
+ 302 307
+ 295 308
+ 309 17
* 204 291
* 268 293
+ 311 312
* 303 301
* 296 306
+ 314 315
+ 313 316
+ 317 93
= 310 318
* 268 297
* 204 299
+ 320 321
* 205 291
* 209 293
+ 323 324
+ 322 325
+ 326 1
* 204 297
* 268 299
+ 328 329
* 209 291
* 205 293
+ 331 332
+ 330 333
+ 334 5
= 327 335
imp 336 80
imp 172 337
imp 338 80
imp 339 80
imp 319 340
imp 341 80
imp 342 80
imp 290 343
imp 344 80
imp 345 80
imp 288 346
imp 347 80
imp 348 80
imp 278 349
imp 350 80
imp 351 80
all 352
imp 353 80
imp 354 80
all 355
imp 356 80
imp 357 80
all 358
imp 359 80
imp 360 80
all 361
imp 362 80
imp 363 80
all 364
imp 365 80
imp 366 80
all 367
imp 368 80
imp 369 80
all 370
imp 371 80
imp 372 80
all 373
imp 374 80
imp 266 375
imp 250 376
imp 235 377
all 378
all 379
all 380
imp 381 80
imp 229 382
imp 383 80
imp 384 80
imp 203 385
imp 386 80
imp 387 80
all 388
imp 389 80
imp 390 80
all 391
imp 392 80
= 51 93
= 0 17
= 0 5
= 0 1
imp 397 80
imp 396 398
imp 399 80
imp 400 80
imp 395 401
imp 402 80
imp 403 80
imp 394 404
imp 405 80
imp 393 406
all 407
all 408
all 409
all 410
all 411
all 412
all 413
all 414
all 415
all 416
s 268
s 418
* 419 5
s 420
= 217 421
imp 422 80
all 423
imp 424 80
* 1 421
+ 426 215
= 17 427
imp 428 80
all 429
imp 430 80
imp 431 80
imp 425 432
imp 433 80
v n10
s 435
= 231 436
imp 437 80
all 438
imp 439 80
* 268 303
+ 441 311
v n23
+ 332 304
* 443 444
+ 324 298
* 296 446
+ 445 447
+ 442 448
+ 449 17
* 204 303
+ 451 292
* 296 444
* 443 446
+ 453 454
+ 452 455
+ 456 93
= 450 457
+ 312 328
* 205 303
+ 460 331
+ 459 461
+ 462 1
+ 294 320
* 209 303
+ 465 323
+ 464 466
+ 467 5
= 463 468
imp 469 80
imp 172 470
imp 471 80
imp 472 80
imp 458 473
imp 474 80
imp 475 80
imp 290 476
imp 477 80
imp 478 80
imp 288 479
imp 480 80
imp 481 80
imp 278 482
imp 483 80
imp 484 80
all 485
imp 486 80
imp 487 80
all 488
imp 489 80
imp 490 80
all 491
imp 492 80
imp 493 80
all 494
imp 495 80
imp 496 80
all 497
imp 498 80
imp 499 80
all 500
imp 501 80
imp 502 80
all 503
imp 504 80
imp 505 80
all 506
imp 507 80
imp 266 508
imp 250 509
imp 440 510
all 511
all 512
all 513
imp 514 80
imp 434 515
imp 516 80
imp 517 80
imp 203 518
imp 519 80
imp 520 80
all 521
imp 522 80
imp 523 80
all 524
imp 525 80
v n11
s 527
* 528 5
s 529
= 217 530
imp 531 80
all 532
imp 533 80
* 1 530
+ 535 215
= 17 536
imp 537 80
all 538
imp 539 80
imp 540 80
imp 534 541
imp 542 80
v n14
= 231 544
imp 545 80
all 546
imp 547 80
v n25
* 268 549
v n24
* 204 551
+ 550 552
v n27
* 205 443
* 209 296
+ 555 556
* 554 557
v n26
* 209 443
* 205 296
+ 560 561
* 559 562
+ 558 563
+ 553 564
+ 565 17
* 204 549
* 268 551
+ 567 568
* 559 557
* 554 562
+ 570 571
+ 569 572
+ 573 93
= 566 574
* 268 443
* 204 296
+ 576 577
* 205 549
* 209 551
+ 579 580
+ 578 581
+ 582 1
* 204 443
* 268 296
+ 584 585
* 209 549
* 205 551
+ 587 588
+ 586 589
+ 590 5
= 583 591
imp 592 80
imp 172 593
imp 594 80
imp 595 80
imp 575 596
imp 597 80
imp 598 80
imp 290 599
imp 600 80
imp 601 80
imp 288 602
imp 603 80
imp 604 80
imp 278 605
imp 606 80
imp 607 80
all 608
imp 609 80
imp 610 80
all 611
imp 612 80
imp 613 80
all 614
imp 615 80
imp 616 80
all 617
imp 618 80
imp 619 80
all 620
imp 621 80
imp 622 80
all 623
imp 624 80
imp 625 80
all 626
imp 627 80
imp 628 80
all 629
imp 630 80
imp 266 631
imp 250 632
imp 548 633
all 634
all 635
all 636
imp 637 80
imp 543 638
imp 639 80
imp 640 80
imp 203 641
imp 642 80
imp 643 80
all 644
imp 645 80
imp 646 80
all 647
imp 648 80
* 268 204
= 650 0
v n12
* 93 652
* 17 527
+ 653 654
* 5 435
* 1 267
+ 656 657
* 544 658
v n13
* 1 435
* 5 267
+ 661 662
* 660 663
+ 659 664
+ 655 665
+ 666 204
* 17 652
* 93 527
+ 668 669
* 660 658
* 544 663
+ 671 672
+ 670 673
+ 674 268
= 667 675
* 205 209
= 677 0
* 93 435
* 17 267
+ 679 680
* 5 652
* 1 527
+ 682 683
+ 681 684
+ 685 209
* 17 435
* 93 267
+ 687 688
* 1 652
* 5 527
+ 690 691
+ 689 692
+ 693 205
= 686 694
imp 695 80
imp 678 696
imp 697 80
imp 698 80
imp 676 699
imp 700 80
imp 701 80
imp 651 702
imp 703 80
imp 704 80
imp 649 705
imp 706 80
imp 707 80
all 708
imp 709 80
imp 710 80
all 711
imp 712 80
imp 713 80
all 714
imp 715 80
imp 716 80
all 717
imp 718 80
imp 526 719
all 720
all 721
all 722
all 723
all 724
all 725
all 726
all 727
all 728
all 729
all 730
+ 435 267
* 732 732
+ 733 435
+ 279 268
* 735 735
+ 736 279
+ 734 737
* 738 738
+ 739 734
s 740
+ 741 1
= 742 530
imp 743 80
all 744
imp 745 80
+ 535 740
= 17 747
imp 748 80
all 749
imp 750 80
imp 751 80
imp 746 752
imp 753 80
imp 754 638
imp 755 80
imp 756 80
imp 203 757
imp 758 80
imp 759 80
all 760
imp 761 80
imp 762 80
all 763
imp 764 80
* 268 652
* 204 527
+ 766 767
* 205 435
* 209 267
+ 769 770
* 544 771
* 209 435
* 205 267
+ 773 774
* 660 775
+ 772 776
+ 768 777
+ 778 17
* 204 652
* 268 527
+ 780 781
* 660 771
* 544 775
+ 783 784
+ 782 785
+ 786 93
= 779 787
* 268 435
* 204 267
+ 789 790
* 205 652
* 209 527
+ 792 793
+ 791 794
+ 795 1
* 204 435
* 268 267
+ 797 798
* 209 652
* 205 527
+ 800 801
+ 799 802
+ 803 5
= 796 804
imp 805 80
imp 172 806
imp 807 80
imp 808 80
imp 788 809
imp 810 80
imp 811 80
imp 290 812
imp 813 80
s 528
* 815 5
s 816
= 217 817
imp 818 80
all 819
imp 820 80
* 1 817
+ 822 215
= 17 823
imp 824 80
all 825
imp 826 80
imp 827 80
imp 821 828
imp 829 80
s 544
= 231 831
imp 832 80
all 833
imp 834 80
imp 835 633
all 836
all 837
all 838
imp 839 80
imp 830 840
imp 841 80
imp 842 80
imp 203 843
imp 844 80
imp 845 80
all 846
imp 847 80
imp 848 80
all 849
imp 850 80
imp 814 851
imp 765 852
all 853
all 854
all 855
all 856
all 857
all 858
all 859
all 860
all 861
all 862
all 863
all 864
all 865
all 866
all 867
* 418 5
s 869
= 217 870
imp 871 80
all 872
imp 873 80
* 1 870
+ 875 215
= 17 876
imp 877 80
all 878
imp 879 80
imp 880 80
imp 874 881
imp 882 80
= 231 435
imp 884 80
all 885
imp 886 80
imp 887 510
all 888
all 889
all 890
imp 891 80
imp 883 892
imp 893 80
imp 894 80
imp 203 895
imp 896 80
imp 897 80
all 898
imp 899 80
imp 900 80
all 901
imp 902 80
imp 903 80
all 904
imp 905 80
imp 906 80
all 907
imp 908 80
imp 909 80
all 910
imp 911 80
imp 912 80
all 913
imp 914 80
all 915
all 916
all 917
all 918
all 919
all 920
all 921
= 268 93
= 204 17
= 205 5
= 209 1
imp 926 80
imp 925 927
imp 928 80
imp 929 80
imp 924 930
imp 931 80
imp 932 80
imp 923 933
imp 934 80
imp 649 935
imp 765 936
all 937
all 938
all 939
all 940
all 941
all 942
all 943
all 944
all 945
all 946
all 947
all 948
all 949
all 950
all 951
imp 851 814
imp 765 953
all 954
all 955
all 956
all 957
all 958
all 959
all 960
all 961
all 962
all 963
all 964
all 965
all 966
all 967
all 968
imp 969 80
imp 952 970
imp 971 80
imp 972 80
imp 922 973
imp 974 80
imp 975 80
imp 868 976
imp 977 80
imp 978 80
imp 731 979
imp 980 80
imp 981 80
imp 417 982
imp 983 80
imp 984 922
v n15
* 986 544
= 987 0
* 660 652
= 989 0
* 527 435
= 991 0
* 660 660
* 652 652
+ 993 994
* 527 527
* 435 435
+ 996 997
* 544 998
* 435 527
+ 1000 991
* 986 1001
+ 999 1002
+ 995 1003
+ 1004 0
* 652 660
+ 1006 989
* 986 998
* 544 1001
+ 1008 1009
+ 1007 1010
+ 1011 51
= 1005 1012
+ 51 660
s 1014
+ 1015 1
= 1016 544
imp 1017 80
all 1018
imp 1019 80
+ 528 1
= 1021 652
imp 1022 80
all 1023
imp 1024 80
+ 436 1
= 1026 267
imp 1027 80
all 1028
imp 1029 80
s 652
* 1031 5
s 1032
= 742 1033
imp 1034 80
all 1035
imp 1036 80
* 1 1033
+ 1038 740
= 17 1039
imp 1040 80
all 1041
imp 1042 80
imp 1043 80
imp 1037 1044
imp 1045 80
= 231 986
imp 1047 80
all 1048
imp 1049 80
* 268 559
+ 1051 567
v n28
+ 588 560
* 1053 1054
+ 580 555
* 554 1056
+ 1055 1057
+ 1052 1058
+ 1059 17
* 204 559
+ 1061 550
* 554 1054
* 1053 1056
+ 1063 1064
+ 1062 1065
+ 1066 93
= 1060 1067
+ 568 584
* 205 559
+ 1070 587
+ 1069 1071
+ 1072 1
+ 552 576
* 209 559
+ 1075 579
+ 1074 1076
+ 1077 5
= 1073 1078
imp 1079 80
imp 172 1080
imp 1081 80
imp 1082 80
imp 1068 1083
imp 1084 80
imp 1085 80
imp 290 1086
imp 1087 80
imp 1088 80
imp 288 1089
imp 1090 80
imp 1091 80
imp 278 1092
imp 1093 80
imp 1094 80
all 1095
imp 1096 80
imp 1097 80
all 1098
imp 1099 80
imp 1100 80
all 1101
imp 1102 80
imp 1103 80
all 1104
imp 1105 80
imp 1106 80
all 1107
imp 1108 80
imp 1109 80
all 1110
imp 1111 80
imp 1112 80
all 1113
imp 1114 80
imp 1115 80
all 1116
imp 1117 80
imp 266 1118
imp 250 1119
imp 1050 1120
all 1121
all 1122
all 1123
imp 1124 80
imp 1046 1125
imp 1126 80
imp 1127 80
imp 203 1128
imp 1129 80
imp 1130 80
all 1131
imp 1132 80
imp 1133 80
all 1134
imp 1135 80
imp 548 1120
all 1137
all 1138
all 1139
imp 1140 80
imp 543 1141
imp 1142 80
imp 1143 80
imp 203 1144
imp 1145 80
imp 1146 80
all 1147
imp 1148 80
imp 1149 80
all 1150
imp 1151 80
+ 204 5
s 1153
+ 1154 1
+ 205 17
= 1155 1156
imp 1157 80
all 1158
imp 1159 80
imp 1152 1160
imp 1136 1161
imp 1030 1162
imp 1025 1163
imp 1020 1164
imp 1013 1165
imp 992 1166
imp 990 1167
imp 988 1168
all 1169
all 1170
all 1171
all 1172
all 1173
all 1174
all 1175
all 1176
all 1177
all 1178
all 1179
all 1180
all 1181
all 1182
all 1183
all 1184
imp 1185 1185
+ 51 986
s 1187
+ 1188 1
v n16
= 1189 1190
imp 1191 80
all 1192
imp 1193 80
s 660
+ 1195 1
= 1196 544
imp 1197 80
all 1198
imp 1199 80
* 93 93
* 17 17
+ 1201 1202
* 5 5
* 1 1
+ 1204 1205
* 291 1206
+ 61 56
* 303 1208
+ 1207 1209
+ 1203 1210
+ 1211 0
* 17 93
+ 1213 289
* 303 1206
* 291 1208
+ 1215 1216
+ 1214 1217
+ 1218 51
= 1212 1219
+ 51 93
s 1221
+ 1222 1
= 1223 209
imp 1224 80
all 1225
imp 1226 80
+ 291 293
+ 1228 1
= 1229 210
imp 1230 80
all 1231
imp 1232 80
imp 1227 1233
imp 1220 1234
imp 172 1235
imp 290 1236
all 1237
all 1238
all 1239
all 1240
imp 1241 80
imp 1200 1242
imp 1243 80
imp 1244 80
imp 1194 1245
imp 1246 80
s 986
+ 1248 1
= 1249 1190
imp 1250 80
all 1251
imp 1252 80
= 527 0
= 267 0
+ 51 1
= 1256 527
imp 1257 80
all 1258
imp 1259 80
= 1256 267
imp 1261 80
all 1262
imp 1263 80
s 267
+ 1265 1
= 1266 527
imp 1267 80
all 1268
imp 1269 80
s 299
* 1271 5
s 1272
= 217 1273
imp 1274 80
all 1275
imp 1276 80
* 1 1273
+ 1278 215
= 17 1279
imp 1280 80
all 1281
imp 1282 80
imp 1283 80
imp 1277 1284
imp 1285 80
= 231 291
imp 1287 80
all 1288
imp 1289 80
v n32
* 268 1291
v n31
* 204 1293
+ 1292 1294
v n34
v n30
* 205 1297
v n29
* 209 1299
+ 1298 1300
* 1296 1301
v n33
* 209 1297
* 205 1299
+ 1304 1305
* 1303 1306
+ 1302 1307
+ 1295 1308
+ 1309 17
* 204 1291
* 268 1293
+ 1311 1312
* 1303 1301
* 1296 1306
+ 1314 1315
+ 1313 1316
+ 1317 93
= 1310 1318
* 268 1297
* 204 1299
+ 1320 1321
* 205 1291
* 209 1293
+ 1323 1324
+ 1322 1325
+ 1326 1
* 204 1297
* 268 1299
+ 1328 1329
* 209 1291
* 205 1293
+ 1331 1332
+ 1330 1333
+ 1334 5
= 1327 1335
imp 1336 80
imp 172 1337
imp 1338 80
imp 1339 80
imp 1319 1340
imp 1341 80
imp 1342 80
imp 290 1343
imp 1344 80
imp 1345 80
imp 288 1346
imp 1347 80
imp 1348 80
imp 278 1349
imp 1350 80
imp 1351 80
all 1352
imp 1353 80
imp 1354 80
all 1355
imp 1356 80
imp 1357 80
all 1358
imp 1359 80
imp 1360 80
all 1361
imp 1362 80
imp 1363 80
all 1364
imp 1365 80
imp 1366 80
all 1367
imp 1368 80
imp 1369 80
all 1370
imp 1371 80
imp 1372 80
all 1373
imp 1374 80
imp 266 1375
imp 250 1376
imp 1290 1377
all 1378
all 1379
all 1380
imp 1381 80
imp 1286 1382
imp 1383 80
imp 1384 80
imp 203 1385
imp 1386 80
imp 1387 80
all 1388
imp 1389 80
imp 1390 80
all 1391
imp 1392 80
imp 1393 80
all 1394
imp 1395 80
imp 1396 80
all 1397
imp 1398 80
imp 1399 80
all 1400
imp 1401 80
imp 1402 80
all 1403
* 268 1303
+ 1405 1311
v n35
+ 1332 1304
* 1407 1408
+ 1324 1298
* 1296 1410
+ 1409 1411
+ 1406 1412
+ 1413 17
* 204 1303
+ 1415 1292
* 1296 1408
* 1407 1410
+ 1417 1418
+ 1416 1419
+ 1420 93
= 1414 1421
+ 1312 1328
* 205 1303
+ 1424 1331
+ 1423 1425
+ 1426 1
+ 1294 1320
* 209 1303
+ 1429 1323
+ 1428 1430
+ 1431 5
= 1427 1432
imp 1433 80
imp 172 1434
imp 1435 80
imp 1436 80
imp 1422 1437
imp 1438 80
imp 1439 80
imp 290 1440
imp 1441 80
imp 1442 80
imp 288 1443
imp 1444 80
imp 1445 80
imp 278 1446
imp 1447 80
imp 1448 80
all 1449
imp 1450 80
imp 1451 80
all 1452
imp 1453 80
imp 1454 80
all 1455
imp 1456 80
imp 1457 80
all 1458
imp 1459 80
imp 1460 80
all 1461
imp 1462 80
imp 1463 80
all 1464
imp 1465 80
imp 1466 80
all 1467
imp 1468 80
imp 1469 80
all 1470
imp 1471 80
imp 266 1472
imp 250 1473
imp 887 1474
all 1475
all 1476
all 1477
imp 1478 80
imp 883 1479
imp 1480 80
imp 1481 80
imp 203 1482
imp 1483 80
imp 1484 80
all 1485
imp 1486 80
imp 1487 80
all 1488
imp 1489 80
imp 1490 80
all 1491
imp 1492 80
imp 1493 80
all 1494
imp 1495 80
imp 1496 80
all 1497
imp 1498 80
imp 1499 80
all 1500
imp 1501 80
* 268 1296
+ 1503 1415
v n36
+ 1323 304
* 1505 1506
+ 1331 298
* 1407 1508
+ 1507 1509
+ 1504 1510
+ 1511 17
* 204 1296
+ 1513 1405
* 1407 1506
* 1505 1508
+ 1515 1516
+ 1514 1517
+ 1518 93
= 1512 1519
+ 1292 328
* 205 1296
+ 1522 1429
+ 1521 1523
+ 1524 1
+ 1311 320
* 209 1296
+ 1527 1424
+ 1526 1528
+ 1529 5
= 1525 1530
imp 1531 80
imp 172 1532
imp 1533 80
imp 1534 80
imp 1520 1535
imp 1536 80
imp 1537 80
imp 290 1538
imp 1539 80
imp 1540 80
imp 288 1541
imp 1542 80
imp 1543 80
imp 278 1544
imp 1545 80
imp 1546 80
all 1547
imp 1548 80
imp 1549 80
all 1550
imp 1551 80
imp 1552 80
all 1553
imp 1554 80
imp 1555 80
all 1556
imp 1557 80
imp 1558 80
all 1559
imp 1560 80
imp 1561 80
all 1562
imp 1563 80
imp 1564 80
all 1565
imp 1566 80
imp 1567 80
all 1568
imp 1569 80
imp 266 1570
imp 250 1571
imp 887 1572
all 1573
all 1574
all 1575
imp 1576 80
imp 883 1577
imp 1578 80
imp 1579 80
imp 203 1580
imp 1581 80
imp 1582 80
all 1583
imp 1584 80
imp 1585 80
all 1586
imp 1587 80
imp 1588 80
all 1589
imp 1590 80
imp 1591 80
all 1592
imp 1593 80
imp 1594 80
all 1595
imp 1596 80
imp 1597 80
all 1598
imp 1599 80
all 1600
* 268 1407
+ 1602 1513
v n37
* 1604 444
* 1505 446
+ 1605 1606
+ 1603 1607
+ 1608 17
* 204 1407
+ 1610 1503
* 1505 444
* 1604 446
+ 1612 1613
+ 1611 1614
+ 1615 93
= 1609 1616
* 205 1407
+ 1618 1527
+ 459 1619
+ 1620 1
* 209 1407
+ 1622 1522
+ 464 1623
+ 1624 5
= 1621 1625
imp 1626 80
imp 172 1627
imp 1628 80
imp 1629 80
imp 1617 1630
imp 1631 80
imp 1632 80
imp 290 1633
imp 1634 80
imp 1635 80
imp 288 1636
imp 1637 80
imp 1638 80
imp 278 1639
imp 1640 80
imp 1641 80
all 1642
imp 1643 80
imp 1644 80
all 1645
imp 1646 80
imp 1647 80
all 1648
imp 1649 80
imp 1650 80
all 1651
imp 1652 80
imp 1653 80
all 1654
imp 1655 80
imp 1656 80
all 1657
imp 1658 80
imp 1659 80
all 1660
imp 1661 80
imp 1662 80
all 1663
imp 1664 80
imp 266 1665
imp 250 1666
imp 887 1667
all 1668
all 1669
all 1670
imp 1671 80
imp 883 1672
imp 1673 80
imp 1674 80
imp 203 1675
imp 1676 80
imp 1677 80
all 1678
imp 1679 80
imp 1680 80
all 1681
imp 1682 80
imp 1683 80
all 1684
imp 1685 80
imp 1686 80
all 1687
imp 1688 80
imp 1689 80
all 1690
imp 1691 80
imp 1692 80
all 1693
imp 1694 80
all 1695
all 1696
* 268 1505
+ 1698 311
v n38
* 1700 444
+ 1701 1613
+ 1699 1702
+ 1703 17
* 204 1505
+ 1705 292
* 1700 446
+ 1605 1707
+ 1706 1708
+ 1709 93
= 1704 1710
* 205 1505
+ 1712 331
+ 459 1713
+ 1714 1
* 209 1505
+ 1716 323
+ 464 1717
+ 1718 5
= 1715 1719
imp 1720 80
imp 172 1721
imp 1722 80
imp 1723 80
imp 1711 1724
imp 1725 80
imp 1726 80
imp 290 1727
imp 1728 80
imp 1729 80
imp 288 1730
imp 1731 80
imp 1732 80
imp 278 1733
imp 1734 80
imp 1735 80
all 1736
imp 1737 80
imp 1738 80
all 1739
imp 1740 80
imp 1741 80
all 1742
imp 1743 80
imp 1744 80
all 1745
imp 1746 80
imp 1747 80
all 1748
imp 1749 80
imp 1750 80
all 1751
imp 1752 80
imp 1753 80
all 1754
imp 1755 80
imp 1756 80
all 1757
imp 1758 80
imp 266 1759
imp 250 1760
imp 887 1761
all 1762
all 1763
all 1764
imp 1765 80
imp 883 1766
imp 1767 80
imp 1768 80
imp 203 1769
imp 1770 80
imp 1771 80
all 1772
imp 1773 80
imp 1774 80
all 1775
imp 1776 80
imp 1777 80
all 1778
imp 1779 80
imp 1780 80
all 1781
imp 1782 80
imp 1783 80
all 1784
imp 1785 80
imp 1786 80
all 1787
imp 1788 80
all 1789
all 1790
all 1791
v n39
* 1793 444
+ 1794 1707
+ 442 1795
+ 1796 17
* 1793 446
+ 1701 1798
+ 452 1799
+ 1800 93
= 1797 1801
imp 1802 473
imp 1803 80
imp 1804 80
imp 290 1805
imp 1806 80
imp 1807 80
imp 288 1808
imp 1809 80
imp 1810 80
imp 278 1811
imp 1812 80
imp 1813 80
all 1814
imp 1815 80
imp 1816 80
all 1817
imp 1818 80
imp 1819 80
all 1820
imp 1821 80
imp 1822 80
all 1823
imp 1824 80
imp 1825 80
all 1826
imp 1827 80
imp 1828 80
all 1829
imp 1830 80
imp 1831 80
all 1832
imp 1833 80
imp 1834 80
all 1835
imp 1836 80
imp 266 1837
imp 250 1838
imp 887 1839
all 1840
all 1841
all 1842
imp 1843 80
imp 883 1844
imp 1845 80
imp 1846 80
imp 203 1847
imp 1848 80
imp 1849 80
all 1850
imp 1851 80
imp 1852 80
all 1853
imp 1854 80
imp 1855 80
all 1856
imp 1857 80
imp 1858 80
all 1859
imp 1860 80
imp 1861 80
all 1862
imp 1863 80
imp 1864 80
all 1865
imp 1866 80
all 1867
all 1868
all 1869
all 1870
v n40
* 1872 444
+ 1873 447
+ 442 1874
+ 1875 17
* 1872 446
+ 453 1877
+ 452 1878
+ 1879 93
= 1876 1880
imp 1881 473
imp 1882 80
imp 1883 80
imp 290 1884
imp 1885 80
imp 1886 80
imp 288 1887
imp 1888 80
imp 1889 80
imp 278 1890
imp 1891 80
imp 1892 80
all 1893
imp 1894 80
imp 1895 80
all 1896
imp 1897 80
imp 1898 80
all 1899
imp 1900 80
imp 1901 80
all 1902
imp 1903 80
imp 1904 80
all 1905
imp 1906 80
imp 1907 80
all 1908
imp 1909 80
imp 1910 80
all 1911
imp 1912 80
imp 1913 80
all 1914
imp 1915 80
imp 266 1916
imp 250 1917
imp 887 1918
all 1919
all 1920
all 1921
imp 1922 80
imp 883 1923
imp 1924 80
imp 1925 80
imp 203 1926
imp 1927 80
imp 1928 80
all 1929
imp 1930 80
imp 1931 80
all 1932
imp 1933 80
imp 1934 80
all 1935
imp 1936 80
imp 1937 80
all 1938
imp 1939 80
imp 1940 80
all 1941
imp 1942 80
imp 1943 80
all 1944
imp 1945 80
all 1946
all 1947
all 1948
all 1949
all 1950
hyp
mp 984 1952 1952
spec 921 299 1953
spec 1951 1190 1954
spec 1871 986 1955
spec 1792 544 1956
spec 1697 660 1957
spec 1601 652 1958
spec 1502 435 1959
+ 268 17
s 1961
+ 1962 1
+ 204 93
= 1963 1964
imp 1965 80
all 1966
imp 1967 80
+ 279 93
s 1969
+ 1970 1
+ 268 209
= 1971 1972
imp 1973 80
all 1974
imp 1975 80
+ 267 209
s 1977
+ 1978 1
+ 279 205
= 1979 1980
imp 1981 80
all 1982
imp 1983 80
+ 435 205
s 1985
+ 1986 1
+ 267 204
= 1987 1988
imp 1989 80
all 1990
imp 1991 80
s 293
* 1993 5
s 1994
= 217 1995
imp 1996 80
all 1997
imp 1998 80
* 1 1995
+ 2000 215
= 17 2001
imp 2002 80
all 2003
imp 2004 80
imp 2005 80
imp 1999 2006
imp 2007 80
= 231 296
imp 2009 80
all 2010
imp 2011 80
+ 1698 1610
* 1700 1523
* 1604 1528
+ 2014 2015
+ 2013 2016
+ 2017 17
+ 1705 1602
* 1604 1523
* 1700 1528
+ 2020 2021
+ 2019 2022
+ 2023 93
= 2018 2024
+ 1712 1622
+ 1504 2026
+ 2027 1
+ 1716 1618
+ 1514 2029
+ 2030 5
= 2028 2031
imp 2032 80
imp 172 2033
imp 2034 80
imp 2035 80
imp 2025 2036
imp 2037 80
imp 2038 80
imp 290 2039
imp 2040 80
imp 2041 80
imp 288 2042
imp 2043 80
imp 2044 80
imp 278 2045
imp 2046 80
imp 2047 80
all 2048
imp 2049 80
imp 2050 80
all 2051
imp 2052 80
imp 2053 80
all 2054
imp 2055 80
imp 2056 80
all 2057
imp 2058 80
imp 2059 80
all 2060
imp 2061 80
imp 2062 80
all 2063
imp 2064 80
imp 2065 80
all 2066
imp 2067 80
imp 2068 80
all 2069
imp 2070 80
imp 266 2071
imp 250 2072
imp 2012 2073
all 2074
all 2075
all 2076
imp 2077 80
imp 2008 2078
imp 2079 80
imp 2080 80
imp 203 2081
imp 2082 80
imp 2083 80
all 2084
imp 2085 80
imp 2086 80
all 2087
imp 2088 80
imp 2089 80
all 2090
imp 2091 80
imp 2092 80
all 2093
imp 2094 80
imp 2095 80
all 2096
imp 2097 80
imp 2098 80
all 2099
* 268 1604
+ 2101 1705
* 1793 1619
* 1700 1623
+ 2103 2104
+ 2102 2105
+ 2106 17
* 204 1604
+ 2108 1698
* 1700 1619
* 1793 1623
+ 2110 2111
+ 2109 2112
+ 2113 93
= 2107 2114
* 205 1604
+ 2116 1716
+ 1603 2117
+ 2118 1
* 209 1604
+ 2120 1712
+ 1611 2121
+ 2122 5
= 2119 2123
imp 2124 80
imp 172 2125
imp 2126 80
imp 2127 80
imp 2115 2128
imp 2129 80
imp 2130 80
imp 290 2131
imp 2132 80
imp 2133 80
imp 288 2134
imp 2135 80
imp 2136 80
imp 278 2137
imp 2138 80
imp 2139 80
all 2140
imp 2141 80
imp 2142 80
all 2143
imp 2144 80
imp 2145 80
all 2146
imp 2147 80
imp 2148 80
all 2149
imp 2150 80
imp 2151 80
all 2152
imp 2153 80
imp 2154 80
all 2155
imp 2156 80
imp 2157 80
all 2158
imp 2159 80
imp 2160 80
all 2161
imp 2162 80
imp 266 2163
imp 250 2164
imp 887 2165
all 2166
all 2167
all 2168
imp 2169 80
imp 883 2170
imp 2171 80
imp 2172 80
imp 203 2173
imp 2174 80
imp 2175 80
all 2176
imp 2177 80
imp 2178 80
all 2179
imp 2180 80
imp 2181 80
all 2182
imp 2183 80
imp 2184 80
all 2185
imp 2186 80
imp 2187 80
all 2188
imp 2189 80
imp 2190 80
all 2191
imp 2192 80
* 268 1700
+ 2194 2108
+ 1712 304
* 1872 2196
+ 1716 298
* 1793 2198
+ 2197 2199
+ 2195 2200
+ 2201 17
* 204 1700
+ 2203 2101
* 1793 2196
* 1872 2198
+ 2205 2206
+ 2204 2207
+ 2208 93
= 2202 2209
+ 1698 328
* 205 1700
+ 2212 2120
+ 2211 2213
+ 2214 1
+ 1705 320
* 209 1700
+ 2217 2116
+ 2216 2218
+ 2219 5
= 2215 2220
imp 2221 80
imp 172 2222
imp 2223 80
imp 2224 80
imp 2210 2225
imp 2226 80
imp 2227 80
imp 290 2228
imp 2229 80
imp 2230 80
imp 288 2231
imp 2232 80
imp 2233 80
imp 278 2234
imp 2235 80
imp 2236 80
all 2237
imp 2238 80
imp 2239 80
all 2240
imp 2241 80
imp 2242 80
all 2243
imp 2244 80
imp 2245 80
all 2246
imp 2247 80
imp 2248 80
all 2249
imp 2250 80
imp 2251 80
all 2252
imp 2253 80
imp 2254 80
all 2255
imp 2256 80
imp 2257 80
all 2258
imp 2259 80
imp 266 2260
imp 250 2261
imp 887 2262
all 2263
all 2264
all 2265
imp 2266 80
imp 883 2267
imp 2268 80
imp 2269 80
imp 203 2270
imp 2271 80
imp 2272 80
all 2273
imp 2274 80
imp 2275 80
all 2276
imp 2277 80
imp 2278 80
all 2279
imp 2280 80
imp 2281 80
all 2282
imp 2283 80
imp 2284 80
all 2285
imp 2286 80
imp 2287 80
all 2288
imp 2289 80
all 2290
* 268 1793
+ 2292 2203
v n41
* 2294 444
+ 2295 1877
+ 2293 2296
+ 2297 17
* 204 1793
+ 2299 2194
* 2294 446
+ 1873 2301
+ 2300 2302
+ 2303 93
= 2298 2304
* 205 1793
+ 2306 2217
+ 459 2307
+ 2308 1
* 209 1793
+ 2310 2212
+ 464 2311
+ 2312 5
= 2309 2313
imp 2314 80
imp 172 2315
imp 2316 80
imp 2317 80
imp 2305 2318
imp 2319 80
imp 2320 80
imp 290 2321
imp 2322 80
imp 2323 80
imp 288 2324
imp 2325 80
imp 2326 80
imp 278 2327
imp 2328 80
imp 2329 80
all 2330
imp 2331 80
imp 2332 80
all 2333
imp 2334 80
imp 2335 80
all 2336
imp 2337 80
imp 2338 80
all 2339
imp 2340 80
imp 2341 80
all 2342
imp 2343 80
imp 2344 80
all 2345
imp 2346 80
imp 2347 80
all 2348
imp 2349 80
imp 2350 80
all 2351
imp 2352 80
imp 266 2353
imp 250 2354
imp 887 2355
all 2356
all 2357
all 2358
imp 2359 80
imp 883 2360
imp 2361 80
imp 2362 80
imp 203 2363
imp 2364 80
imp 2365 80
all 2366
imp 2367 80
imp 2368 80
all 2369
imp 2370 80
imp 2371 80
all 2372
imp 2373 80
imp 2374 80
all 2375
imp 2376 80
imp 2377 80
all 2378
imp 2379 80
imp 2380 80
all 2381
imp 2382 80
all 2383
all 2384
* 268 1872
+ 2386 311
v n42
* 2388 444
+ 2389 2301
+ 2387 2390
+ 2391 17
* 204 1872
+ 2393 292
* 2388 446
+ 2295 2395
+ 2394 2396
+ 2397 93
= 2392 2398
* 205 1872
+ 2400 331
+ 459 2401
+ 2402 1
* 209 1872
+ 2404 323
+ 464 2405
+ 2406 5
= 2403 2407
imp 2408 80
imp 172 2409
imp 2410 80
imp 2411 80
imp 2399 2412
imp 2413 80
imp 2414 80
imp 290 2415
imp 2416 80
imp 2417 80
imp 288 2418
imp 2419 80
imp 2420 80
imp 278 2421
imp 2422 80
imp 2423 80
all 2424
imp 2425 80
imp 2426 80
all 2427
imp 2428 80
imp 2429 80
all 2430
imp 2431 80
imp 2432 80
all 2433
imp 2434 80
imp 2435 80
all 2436
imp 2437 80
imp 2438 80
all 2439
imp 2440 80
imp 2441 80
all 2442
imp 2443 80
imp 2444 80
all 2445
imp 2446 80
imp 266 2447
imp 250 2448
imp 887 2449
all 2450
all 2451
all 2452
imp 2453 80
imp 883 2454
imp 2455 80
imp 2456 80
imp 203 2457
imp 2458 80
imp 2459 80
all 2460
imp 2461 80
imp 2462 80
all 2463
imp 2464 80
imp 2465 80
all 2466
imp 2467 80
imp 2468 80
all 2469
imp 2470 80
imp 2471 80
all 2472
imp 2473 80
imp 2474 80
all 2475
imp 2476 80
all 2477
all 2478
all 2479
v n43
* 2481 444
+ 2482 2395
+ 442 2483
+ 2484 17
* 2481 446
+ 2389 2486
+ 452 2487
+ 2488 93
= 2485 2489
imp 2490 473
imp 2491 80
imp 2492 80
imp 290 2493
imp 2494 80
imp 2495 80
imp 288 2496
imp 2497 80
imp 2498 80
imp 278 2499
imp 2500 80
imp 2501 80
all 2502
imp 2503 80
imp 2504 80
all 2505
imp 2506 80
imp 2507 80
all 2508
imp 2509 80
imp 2510 80
all 2511
imp 2512 80
imp 2513 80
all 2514
imp 2515 80
imp 2516 80
all 2517
imp 2518 80
imp 2519 80
all 2520
imp 2521 80
imp 2522 80
all 2523
imp 2524 80
imp 266 2525
imp 250 2526
imp 887 2527
all 2528
all 2529
all 2530
imp 2531 80
imp 883 2532
imp 2533 80
imp 2534 80
imp 203 2535
imp 2536 80
imp 2537 80
all 2538
imp 2539 80
imp 2540 80
all 2541
imp 2542 80
imp 2543 80
all 2544
imp 2545 80
imp 2546 80
all 2547
imp 2548 80
imp 2549 80
all 2550
imp 2551 80
imp 2552 80
all 2553
imp 2554 80
all 2555
all 2556
all 2557
all 2558
v n44
* 2560 444
+ 2561 447
+ 442 2562
+ 2563 17
* 2560 446
+ 453 2565
+ 452 2566
+ 2567 93
= 2564 2568
imp 2569 473
imp 2570 80
imp 2571 80
imp 290 2572
imp 2573 80
imp 2574 80
imp 288 2575
imp 2576 80
imp 2577 80
imp 278 2578
imp 2579 80
imp 2580 80
all 2581
imp 2582 80
imp 2583 80
all 2584
imp 2585 80
imp 2586 80
all 2587
imp 2588 80
imp 2589 80
all 2590
imp 2591 80
imp 2592 80
all 2593
imp 2594 80
imp 2595 80
all 2596
imp 2597 80
imp 2598 80
all 2599
imp 2600 80
imp 2601 80
all 2602
imp 2603 80
imp 266 2604
imp 250 2605
imp 887 2606
all 2607
all 2608
all 2609
imp 2610 80
imp 883 2611
imp 2612 80
imp 2613 80
imp 203 2614
imp 2615 80
imp 2616 80
all 2617
imp 2618 80
imp 2619 80
all 2620
imp 2621 80
imp 2622 80
all 2623
imp 2624 80
imp 2625 80
all 2626
imp 2627 80
imp 2628 80
all 2629
imp 2630 80
imp 2631 80
all 2632
imp 2633 80
all 2634
all 2635
all 2636
all 2637
all 2638
spec 921 303 1953
spec 2639 291 2640
spec 2559 293 2641
spec 2480 297 2642
spec 2385 299 2643
spec 2291 1190 2644
spec 2193 652 2645
+ 527 204
s 2647
+ 2648 1
+ 435 268
= 2649 2650
imp 2651 80
all 2652
imp 2653 80
+ 652 268
s 2655
+ 2656 1
+ 527 279
= 2657 2658
imp 2659 80
all 2660
imp 2661 80
+ 660 279
s 2663
+ 2664 1
+ 652 267
= 2665 2666
imp 2667 80
all 2668
imp 2669 80
+ 544 267
s 2671
+ 2672 1
+ 660 435
= 2673 2674
imp 2675 80
all 2676
imp 2677 80
= 986 268
= 544 204
= 660 209
= 652 205
imp 2682 80
imp 2681 2683
imp 2684 80
imp 2685 80
imp 2680 2686
imp 2687 80
imp 2688 80
imp 2679 2689
imp 2690 80
= 527 93
= 435 17
= 267 1
= 279 5
imp 2695 80
imp 2694 2696
imp 2697 80
imp 2698 80
imp 2693 2699
imp 2700 80
imp 2701 80
imp 2692 2702
imp 2703 80
+ 986 5
s 2705
+ 2706 1
+ 544 527
= 2707 2708
imp 2709 80
all 2710
imp 2711 80
= 1 267
refl 279
law 2714
subst 2713 279 5 1952 2715
+ 986 93
s 2717
+ 2718 1
+ 544 5
= 2719 2720
imp 2721 80
all 2722
imp 2723 80
= 1 435
refl 267
law 2726
subst 2725 267 1 1952 2727
+ 544 17
= 2719 2729
imp 2730 80
all 2731
imp 2732 80
= 1 527
refl 435
law 2735
subst 2734 435 17 1952 2736
= 1 652
refl 527
law 2739
subst 2738 527 93 1952 2740
+ 5 17
= 2719 2742
imp 2743 80
all 2744
imp 2745 80
= 1 660
refl 652
law 2748
subst 2747 652 205 1952 2749
+ 5 93
s 2751
+ 2752 1
= 2753 1961
imp 2754 80
all 2755
imp 2756 80
= 1 544
refl 660
law 2759
subst 2758 660 209 1952 2760
s 1964
+ 2762 1
= 2763 1961
imp 2764 80
all 2765
imp 2766 80
= 1 986
refl 544
law 2769
subst 2768 544 204 1952 2770
= 1 1190
refl 986
law 2773
subst 2772 986 268 1952 2774
+ 17 205
s 2776
+ 2777 1
= 2778 1153
imp 2779 80
all 2780
imp 2781 80
s 1156
+ 2783 1
= 2784 2777
imp 2785 80
all 2786
imp 2787 80
+ 93 204
s 2789
= 2763 2790
imp 2791 80
all 2792
imp 2793 80
+ 2790 1
= 2795 5
imp 2796 80
all 2797
imp 2798 80
= 2763 5
imp 2800 80
all 2801
imp 2802 80
imp 2799 2803
imp 2794 2804
+ 205 1
s 1972
+ 2807 1
= 2808 17
imp 2809 80
all 2810
imp 2811 80
= 2808 5
imp 2813 80
all 2814
imp 2815 80
imp 89 2816
imp 2812 2817
all 2818
+ 5 209
s 2820
+ 209 5
s 2822
spec 106 2823 1952
spec 2819 2821 2824
spec 2805 2806 2825
= 2823 2821
= 2783 1
imp 2828 2803
spec 91 2823 1952
spec 2829 2821 2830
+ 51 2820
= 1 2777
= 2777 1
+ 2820 51
+ 2776 51
= 2836 1
+ 51 209
+ 5 2838
+ 17 1256
+ 51 25
= 2840 2841
+ 93 8
+ 5 94
= 2843 2844
all 2845
spec 34 5 1952
spec 2846 51 2847
spec 2842 209 2848
+ 209 51
+ 5 2850
+ 205 51
+ 17 2852
= 2853 25
+ 1 205
= 2806 2855
spec 15 209 1952
spec 2856 51 2857
refl 2851
law 2859
subst 2854 2850 2838 2858 2860
+ 2776 1
+ 17 2806
= 2862 2863
+ 93 5
+ 2865 1
= 2866 2843
all 2867
spec 23 5 1952
spec 2868 209 2869
spec 2864 51 2870
subst 2837 2851 2839 2861 2871
subst 2837 2839 2832 2849 2872
= 1 2836
+ 2820 0
s 2875
+ 2776 0
s 2877
= 2878 119
add0 2820
law 2880
refl 2876
law 2882
subst 2879 2875 2820 2881 2883
addS 2820 0
law 2885
subst 2837 2876 2821 2884 2886
refl 2835
law 2888
subst 2874 2835 2821 2887 2889
subst 2834 2835 2832 2873 2890
refl 2821
law 2892
subst 2833 2821 2832 2891 2893
= 2783 119
spec 2856 5 2857
refl 2823
law 2897
subst 2895 2822 2820 2896 2898
subst 2828 2821 2835 2890 2899
subst 2828 2835 2832 2873 2900
subst 2828 2832 2821 2894 2901
mp 2827 2831 2902
mp 2788 2826 2903
+ 5 204
+ 2905 1
= 2906 1153
imp 2907 80
all 2908
imp 2909 80
= 2778 2905
imp 2911 80
all 2912
imp 2913 80
+ 17 268
= 2795 2915
imp 2916 80
all 2917
imp 2918 80
+ 2915 1
= 2920 5
imp 2921 80
all 2922
imp 2923 80
imp 2924 2799
imp 2919 2925
+ 209 268
s 2927
+ 2928 1
= 2929 17
imp 2930 80
all 2931
imp 2932 80
= 2929 5
imp 2934 80
all 2935
imp 2936 80
imp 89 2937
imp 2933 2938
all 2939
spec 106 2821 1952
spec 2940 2855 2941
spec 2926 2806 2942
s 303
* 2944 5
s 2945
= 742 2946
imp 2947 80
all 2948
imp 2949 80
* 1 2946
+ 2951 740
= 17 2952
imp 2953 80
all 2954
imp 2955 80
imp 2956 80
imp 2950 2957
imp 2958 80
= 231 551
imp 2960 80
all 2961
imp 2962 80
imp 2963 2073
all 2964
all 2965
all 2966
imp 2967 80
imp 2959 2968
imp 2969 80
imp 2970 80
imp 203 2971
imp 2972 80
imp 2973 80
all 2974
imp 2975 80
imp 2976 80
all 2977
imp 2978 80
+ 1271 1
= 2980 293
imp 2981 80
all 2982
imp 2983 80
+ 2944 1
= 2985 296
imp 2986 80
all 2987
imp 2988 80
+ 51 443
s 2990
+ 2991 1
= 2992 551
imp 2993 80
all 2994
imp 2995 80
* 443 443
* 296 296
+ 2997 2998
* 303 303
* 291 291
+ 3000 3001
* 551 3002
* 291 303
* 303 291
+ 3004 3005
* 549 3006
+ 3003 3007
+ 2999 3008
+ 3009 0
* 296 443
* 443 296
+ 3011 3012
* 549 3002
* 551 3006
+ 3014 3015
+ 3013 3016
+ 3017 51
= 3010 3018
= 3005 0
= 3012 0
* 549 551
= 3022 0
* 559 549
= 3024 0
* 551 443
= 3026 0
* 296 303
= 3028 0
* 551 551
+ 3030 2997
+ 2998 3000
* 549 3032
* 303 296
+ 3034 3028
* 559 3035
+ 3033 3036
+ 3031 3037
+ 3038 0
* 443 551
+ 3040 3026
* 559 3032
* 549 3035
+ 3042 3043
+ 3041 3044
+ 3045 51
= 3039 3046
+ 51 551
s 3048
+ 3049 1
= 3050 549
imp 3051 80
all 3052
imp 3053 80
s 296
+ 3055 1
= 3056 443
imp 3057 80
all 3058
imp 3059 80
s 297
+ 3061 1
= 3062 291
imp 3063 80
all 3064
imp 3065 80
s 277
+ 3067 1
s 291
* 3069 5
s 3070
= 3068 3071
imp 3072 80
all 3073
imp 3074 80
* 1 3071
+ 3076 277
= 17 3077
imp 3078 80
all 3079
imp 3080 80
imp 3081 80
imp 3075 3082
imp 3083 80
= 231 443
imp 3085 80
all 3086
imp 3087 80
imp 3088 2165
all 3089
all 3090
all 3091
imp 3092 80
imp 3084 3093
imp 3094 80
imp 3095 80
imp 203 3096
imp 3097 80
imp 3098 80
all 3099
imp 3100 80
imp 3101 80
all 3102
imp 3103 80
+ 527 435
* 3105 3105
+ 3106 527
+ 267 93
* 3108 3108
+ 3109 267
+ 3107 3110
* 3111 3111
+ 3112 3107
s 3113
+ 3114 1
* 3055 5
s 3116
= 3115 3117
imp 3118 80
all 3119
imp 3120 80
* 1 3117
+ 3122 3113
= 17 3123
imp 3124 80
all 3125
imp 3126 80
imp 3127 80
imp 3121 3128
imp 3129 80
= 231 549
imp 3131 80
all 3132
imp 3133 80
imp 3134 2165
all 3135
all 3136
all 3137
imp 3138 80
imp 3130 3139
imp 3140 80
imp 3141 80
imp 203 3142
imp 3143 80
imp 3144 80
all 3145
imp 3146 80
imp 3147 80
all 3148
imp 3149 80
s 2865
+ 3151 1
= 3152 2915
imp 3153 80
all 3154
imp 3155 80
imp 3150 3156
imp 3104 3157
imp 3066 3158
imp 3060 3159
imp 3054 3160
imp 3047 3161
imp 3029 3162
imp 3027 3163
imp 3025 3164
* 554 559
= 3166 0
* 549 549
+ 3168 3030
* 559 2999
* 554 3013
+ 3170 3171
+ 3169 3172
+ 3173 0
* 551 549
+ 3175 3022
* 554 2999
* 559 3013
+ 3177 3178
+ 3176 3179
+ 3180 51
= 3174 3181
+ 51 549
s 3183
+ 3184 1
= 3185 559
imp 3186 80
all 3187
imp 3188 80
s 443
+ 3190 1
= 3191 551
imp 3192 80
all 3193
imp 3194 80
+ 1993 1
= 3196 303
imp 3197 80
all 3198
imp 3199 80
+ 737 208
* 3201 3201
+ 3202 737
s 3203
+ 3204 1
= 3205 2946
imp 3206 80
all 3207
imp 3208 80
+ 2951 3203
= 17 3210
imp 3211 80
all 3212
imp 3213 80
imp 3214 80
imp 3209 3215
imp 3216 80
* 1872 2026
* 1793 2029
+ 3218 3219
+ 2195 3220
+ 3221 17
* 1793 2026
* 1872 2029
+ 3223 3224
+ 2204 3225
+ 3226 93
= 3222 3227
+ 2013 2213
+ 3229 1
+ 2019 2218
+ 3231 5
= 3230 3232
imp 3233 80
imp 172 3234
imp 3235 80
imp 3236 80
imp 3228 3237
imp 3238 80
imp 3239 80
imp 290 3240
imp 3241 80
imp 3242 80
imp 288 3243
imp 3244 80
imp 3245 80
imp 278 3246
imp 3247 80
imp 3248 80
all 3249
imp 3250 80
imp 3251 80
all 3252
imp 3253 80
imp 3254 80
all 3255
imp 3256 80
imp 3257 80
all 3258
imp 3259 80
imp 3260 80
all 3261
imp 3262 80
imp 3263 80
all 3264
imp 3265 80
imp 3266 80
all 3267
imp 3268 80
imp 3269 80
all 3270
imp 3271 80
imp 266 3272
imp 250 3273
imp 2963 3274
all 3275
all 3276
all 3277
imp 3278 80
imp 3217 3279
imp 3280 80
imp 3281 80
imp 203 3282
imp 3283 80
imp 3284 80
all 3285
imp 3286 80
imp 3287 80
all 3288
imp 3289 80
+ 652 527
* 3291 3291
+ 3292 652
+ 3293 212
* 3294 3294
+ 3295 3293
s 3296
+ 3297 1
* 3190 5
s 3299
= 3298 3300
imp 3301 80
all 3302
imp 3303 80
* 1 3300
+ 3305 3296
= 17 3306
imp 3307 80
all 3308
imp 3309 80
imp 3310 80
imp 3304 3311
imp 3312 80
= 231 559
imp 3314 80
all 3315
imp 3316 80
imp 3317 3274
all 3318
all 3319
all 3320
imp 3321 80
imp 3313 3322
imp 3323 80
imp 3324 80
imp 203 3325
imp 3326 80
imp 3327 80
all 3328
imp 3329 80
imp 3330 80
all 3331
imp 3332 80
+ 2823 1
= 3334 280
imp 3335 80
all 3336
imp 3337 80
imp 3333 3338
imp 3290 3339
imp 3200 3340
imp 3195 3341
imp 3189 3342
imp 3182 3343
imp 3021 3344
imp 3023 3345
imp 3167 3346
all 3347
* 1053 554
= 3349 0
* 559 559
+ 3351 3168
* 554 3031
* 1053 3041
+ 3353 3354
+ 3352 3355
+ 3356 0
* 549 559
+ 3358 3024
* 1053 3031
* 554 3041
+ 3360 3361
+ 3359 3362
+ 3363 51
= 3357 3364
+ 51 559
s 3366
+ 3367 1
= 3368 554
imp 3369 80
all 3370
imp 3371 80
s 551
+ 3373 1
= 3374 549
imp 3375 80
all 3376
imp 3377 80
+ 3069 1
= 3379 296
imp 3380 80
all 3381
imp 3382 80
+ 267 279
* 3384 3384
+ 3385 267
+ 3386 271
* 3387 3387
+ 3388 3386
s 3389
+ 3390 1
= 3391 3117
imp 3392 80
all 3393
imp 3394 80
+ 3122 3389
= 17 3396
imp 3397 80
all 3398
imp 3399 80
imp 3400 80
imp 3395 3401
imp 3402 80
* 2294 2117
* 1872 2121
+ 3404 3405
+ 2293 3406
+ 3407 17
* 1872 2117
* 2294 2121
+ 3409 3410
+ 2300 3411
+ 3412 93
= 3408 3413
+ 2102 2307
+ 3415 1
+ 2109 2311
+ 3417 5
= 3416 3418
imp 3419 80
imp 172 3420
imp 3421 80
imp 3422 80
imp 3414 3423
imp 3424 80
imp 3425 80
imp 290 3426
imp 3427 80
imp 3428 80
imp 288 3429
imp 3430 80
imp 3431 80
imp 278 3432
imp 3433 80
imp 3434 80
all 3435
imp 3436 80
imp 3437 80
all 3438
imp 3439 80
imp 3440 80
all 3441
imp 3442 80
imp 3443 80
all 3444
imp 3445 80
imp 3446 80
all 3447
imp 3448 80
imp 3449 80
all 3450
imp 3451 80
imp 3452 80
all 3453
imp 3454 80
imp 3455 80
all 3456
imp 3457 80
imp 266 3458
imp 250 3459
imp 3134 3460
all 3461
all 3462
all 3463
imp 3464 80
imp 3403 3465
imp 3466 80
imp 3467 80
imp 203 3468
imp 3469 80
imp 3470 80
all 3471
imp 3472 80
imp 3473 80
all 3474
imp 3475 80
+ 660 205
* 3477 3477
+ 3478 660
+ 3479 212
* 3480 3480
+ 3481 3479
s 3482
+ 3483 1
* 3373 5
s 3485
= 3484 3486
imp 3487 80
all 3488
imp 3489 80
* 1 3486
+ 3491 3482
= 17 3492
imp 3493 80
all 3494
imp 3495 80
imp 3496 80
imp 3490 3497
imp 3498 80
= 231 554
imp 3500 80
all 3501
imp 3502 80
imp 3503 3460
all 3504
all 3505
all 3506
imp 3507 80
imp 3499 3508
imp 3509 80
imp 3510 80
imp 203 3511
imp 3512 80
imp 3513 80
all 3514
imp 3515 80
imp 3516 80
all 3517
imp 3518 80
+ 205 5
s 3520
+ 3521 1
+ 209 17
= 3522 3523
imp 3524 80
all 3525
imp 3526 80
imp 3519 3527
imp 3476 3528
imp 3383 3529
imp 3378 3530
imp 3372 3531
imp 3365 3532
imp 3027 3533
imp 3025 3534
imp 3350 3535
all 3536
all 3537
* 1299 1053
= 3539 0
* 554 554
+ 3541 3351
* 1053 3169
* 1299 3176
+ 3543 3544
+ 3542 3545
+ 3546 0
* 559 554
+ 3548 3166
* 1299 3169
* 1053 3176
+ 3550 3551
+ 3549 3552
+ 3553 51
= 3547 3554
+ 51 554
s 3556
+ 3557 1
= 3558 1053
imp 3559 80
all 3560
imp 3561 80
s 549
+ 3563 1
= 3564 559
imp 3565 80
all 3566
imp 3567 80
= 2985 443
imp 3569 80
all 3570
imp 3571 80
= 742 3300
imp 3573 80
all 3574
imp 3575 80
+ 3305 740
= 17 3577
imp 3578 80
all 3579
imp 3580 80
imp 3581 80
imp 3576 3582
imp 3583 80
+ 2386 2299
* 2388 2213
* 2294 2218
+ 3586 3587
+ 3585 3588
+ 3589 17
+ 2393 2292
* 2294 2213
* 2388 2218
+ 3592 3593
+ 3591 3594
+ 3595 93
= 3590 3596
+ 2400 2310
+ 2195 3598
+ 3599 1
+ 2404 2306
+ 2204 3601
+ 3602 5
= 3600 3603
imp 3604 80
imp 172 3605
imp 3606 80
imp 3607 80
imp 3597 3608
imp 3609 80
imp 3610 80
imp 290 3611
imp 3612 80
imp 3613 80
imp 288 3614
imp 3615 80
imp 3616 80
imp 278 3617
imp 3618 80
imp 3619 80
all 3620
imp 3621 80
imp 3622 80
all 3623
imp 3624 80
imp 3625 80
all 3626
imp 3627 80
imp 3628 80
all 3629
imp 3630 80
imp 3631 80
all 3632
imp 3633 80
imp 3634 80
all 3635
imp 3636 80
imp 3637 80
all 3638
imp 3639 80
imp 3640 80
all 3641
imp 3642 80
imp 266 3643
imp 250 3644
imp 3317 3645
all 3646
all 3647
all 3648
imp 3649 80
imp 3584 3650
imp 3651 80
imp 3652 80
imp 203 3653
imp 3654 80
imp 3655 80
all 3656
imp 3657 80
imp 3658 80
all 3659
imp 3660 80
* 3563 5
s 3662
= 217 3663
imp 3664 80
all 3665
imp 3666 80
* 1 3663
+ 3668 215
= 17 3669
imp 3670 80
all 3671
imp 3672 80
imp 3673 80
imp 3667 3674
imp 3675 80
= 231 1053
imp 3677 80
all 3678
imp 3679 80
imp 3680 3645
all 3681
all 3682
all 3683
imp 3684 80
imp 3676 3685
imp 3686 80
imp 3687 80
imp 203 3688
imp 3689 80
imp 3690 80
all 3691
imp 3692 80
imp 3693 80
all 3694
imp 3695 80
imp 3696 1160
imp 3661 3697
imp 3572 3698
imp 3568 3699
imp 3562 3700
imp 3555 3701
imp 3023 3702
imp 3167 3703
imp 3540 3704
all 3705
all 3706
all 3707
* 1297 1299
= 3709 0
* 1053 1053
+ 3711 3541
* 1299 3352
* 1297 3359
+ 3713 3714
+ 3712 3715
+ 3716 0
* 554 1053
+ 3718 3349
* 1297 3352
* 1299 3359
+ 3720 3721
+ 3719 3722
+ 3723 51
= 3717 3724
+ 51 1053
s 3726
+ 3727 1
= 3728 1299
imp 3729 80
all 3730
imp 3731 80
s 559
+ 3733 1
= 3734 554
imp 3735 80
all 3736
imp 3737 80
= 3056 551
imp 3739 80
all 3740
imp 3741 80
+ 267 268
* 3743 3743
+ 3744 267
+ 3107 3745
* 3746 3746
+ 3747 3107
s 3748
+ 3749 1
= 3750 3486
imp 3751 80
all 3752
imp 3753 80
+ 3491 3748
= 17 3755
imp 3756 80
all 3757
imp 3758 80
imp 3759 80
imp 3754 3760
imp 3761 80
* 268 2294
+ 3763 2393
* 2481 2307
* 2388 2311
+ 3765 3766
+ 3764 3767
+ 3768 17
* 204 2294
+ 3770 2386
* 2388 2307
* 2481 2311
+ 3772 3773
+ 3771 3774
+ 3775 93
= 3769 3776
* 205 2294
+ 3778 2404
+ 2293 3779
+ 3780 1
* 209 2294
+ 3782 2400
+ 2300 3783
+ 3784 5
= 3781 3785
imp 3786 80
imp 172 3787
imp 3788 80
imp 3789 80
imp 3777 3790
imp 3791 80
imp 3792 80
imp 290 3793
imp 3794 80
imp 3795 80
imp 288 3796
imp 3797 80
imp 3798 80
imp 278 3799
imp 3800 80
imp 3801 80
all 3802
imp 3803 80
imp 3804 80
all 3805
imp 3806 80
imp 3807 80
all 3808
imp 3809 80
imp 3810 80
all 3811
imp 3812 80
imp 3813 80
all 3814
imp 3815 80
imp 3816 80
all 3817
imp 3818 80
imp 3819 80
all 3820
imp 3821 80
imp 3822 80
all 3823
imp 3824 80
imp 266 3825
imp 250 3826
imp 3503 3827
all 3828
all 3829
all 3830
imp 3831 80
imp 3762 3832
imp 3833 80
imp 3834 80
imp 203 3835
imp 3836 80
imp 3837 80
all 3838
imp 3839 80
imp 3840 80
all 3841
imp 3842 80
* 3733 5
s 3844
= 217 3845
imp 3846 80
all 3847
imp 3848 80
* 1 3845
+ 3850 215
= 17 3851
imp 3852 80
all 3853
imp 3854 80
imp 3855 80
imp 3849 3856
imp 3857 80
= 231 1299
imp 3859 80
all 3860
imp 3861 80
imp 3862 3827
all 3863
all 3864
all 3865
imp 3866 80
imp 3858 3867
imp 3868 80
imp 3869 80
imp 203 3870
imp 3871 80
imp 3872 80
all 3873
imp 3874 80
imp 3875 80
all 3876
imp 3877 80
+ 268 5
s 3879
+ 3880 1
= 3881 1156
imp 3882 80
all 3883
imp 3884 80
imp 3878 3885
imp 3843 3886
imp 3742 3887
imp 3738 3888
imp 3732 3889
imp 3725 3890
imp 3025 3891
imp 3350 3892
imp 3710 3893
all 3894
all 3895
all 3896
all 3897
* 1293 1297
= 3899 0
* 1299 1299
+ 3901 3711
* 1297 3542
* 1293 3549
+ 3903 3904
+ 3902 3905
+ 3906 0
* 1053 1299
+ 3908 3539
* 1293 3542
* 1297 3549
+ 3910 3911
+ 3909 3912
+ 3913 51
= 3907 3914
+ 51 1299
s 3916
+ 3917 1
= 3918 1297
imp 3919 80
all 3920
imp 3921 80
s 554
+ 3923 1
= 3924 1053
imp 3925 80
all 3926
imp 3927 80
= 3191 549
imp 3929 80
all 3930
imp 3931 80
+ 3293 737
* 3933 3933
+ 3934 3293
s 3935
+ 3936 1
= 3937 3663
imp 3938 80
all 3939
imp 3940 80
+ 3668 3935
= 17 3942
imp 3943 80
all 3944
imp 3945 80
imp 3946 80
imp 3941 3947
imp 3948 80
* 268 2388
+ 3950 3770
* 2560 3598
* 2481 3601
+ 3952 3953
+ 3951 3954
+ 3955 17
* 204 2388
+ 3957 3763
* 2481 3598
* 2560 3601
+ 3959 3960
+ 3958 3961
+ 3962 93
= 3956 3963
* 205 2388
+ 3965 3782
+ 3585 3966
+ 3967 1
* 209 2388
+ 3969 3778
+ 3591 3970
+ 3971 5
= 3968 3972
imp 3973 80
imp 172 3974
imp 3975 80
imp 3976 80
imp 3964 3977
imp 3978 80
imp 3979 80
imp 290 3980
imp 3981 80
imp 3982 80
imp 288 3983
imp 3984 80
imp 3985 80
imp 278 3986
imp 3987 80
imp 3988 80
all 3989
imp 3990 80
imp 3991 80
all 3992
imp 3993 80
imp 3994 80
all 3995
imp 3996 80
imp 3997 80
all 3998
imp 3999 80
imp 4000 80
all 4001
imp 4002 80
imp 4003 80
all 4004
imp 4005 80
imp 4006 80
all 4007
imp 4008 80
imp 4009 80
all 4010
imp 4011 80
imp 266 4012
imp 250 4013
imp 3680 4014
all 4015
all 4016
all 4017
imp 4018 80
imp 3949 4019
imp 4020 80
imp 4021 80
imp 203 4022
imp 4023 80
imp 4024 80
all 4025
imp 4026 80
imp 4027 80
all 4028
imp 4029 80
* 3923 5
s 4031
= 217 4032
imp 4033 80
all 4034
imp 4035 80
* 1 4032
+ 4037 215
= 17 4038
imp 4039 80
all 4040
imp 4041 80
imp 4042 80
imp 4036 4043
imp 4044 80
= 231 1297
imp 4046 80
all 4047
imp 4048 80
imp 4049 4014
all 4050
all 4051
all 4052
imp 4053 80
imp 4045 4054
imp 4055 80
imp 4056 80
imp 203 4057
imp 4058 80
imp 4059 80
all 4060
imp 4061 80
imp 4062 80
all 4063
imp 4064 80
imp 4065 1160
imp 4030 4066
imp 3932 4067
imp 3928 4068
imp 3922 4069
imp 3915 4070
imp 3167 4071
imp 3540 4072
imp 3900 4073
all 4074
all 4075
all 4076
all 4077
all 4078
* 1291 1293
= 4080 0
* 1297 1297
+ 4082 3901
* 1293 3712
* 1291 3719
+ 4084 4085
+ 4083 4086
+ 4087 0
* 1299 1297
+ 4089 3709
* 1291 3712
* 1293 3719
+ 4091 4092
+ 4090 4093
+ 4094 51
= 4088 4095
+ 51 1297
s 4097
+ 4098 1
= 4099 1293
imp 4100 80
all 4101
imp 4102 80
s 1053
+ 4104 1
= 4105 1299
imp 4106 80
all 4107
imp 4108 80
= 3374 559
imp 4110 80
all 4111
imp 4112 80
+ 660 267
* 4114 4114
+ 4115 660
+ 4116 737
* 4117 4117
+ 4118 4116
s 4119
+ 4120 1
= 4121 3845
imp 4122 80
all 4123
imp 4124 80
+ 3850 4119
= 17 4126
imp 4127 80
all 4128
imp 4129 80
imp 4130 80
imp 4125 4131
imp 4132 80
* 268 2481
+ 4134 3957
v n45
* 4136 3779
* 2560 3783
+ 4137 4138
+ 4135 4139
+ 4140 17
* 204 2481
+ 4142 3950
* 2560 3779
* 4136 3783
+ 4144 4145
+ 4143 4146
+ 4147 93
= 4141 4148
* 205 2481
+ 4150 3969
+ 3764 4151
+ 4152 1
* 209 2481
+ 4154 3965
+ 3771 4155
+ 4156 5
= 4153 4157
imp 4158 80
imp 172 4159
imp 4160 80
imp 4161 80
imp 4149 4162
imp 4163 80
imp 4164 80
imp 290 4165
imp 4166 80
imp 4167 80
imp 288 4168
imp 4169 80
imp 4170 80
imp 278 4171
imp 4172 80
imp 4173 80
all 4174
imp 4175 80
imp 4176 80
all 4177
imp 4178 80
imp 4179 80
all 4180
imp 4181 80
imp 4182 80
all 4183
imp 4184 80
imp 4185 80
all 4186
imp 4187 80
imp 4188 80
all 4189
imp 4190 80
imp 4191 80
all 4192
imp 4193 80
imp 4194 80
all 4195
imp 4196 80
imp 266 4197
imp 250 4198
imp 3862 4199
all 4200
all 4201
all 4202
imp 4203 80
imp 4133 4204
imp 4205 80
imp 4206 80
imp 203 4207
imp 4208 80
imp 4209 80
all 4210
imp 4211 80
imp 4212 80
all 4213
imp 4214 80
* 4104 5
s 4216
= 217 4217
imp 4218 80
all 4219
imp 4220 80
* 1 4217
+ 4222 215
= 17 4223
imp 4224 80
all 4225
imp 4226 80
imp 4227 80
imp 4221 4228
imp 4229 80
= 231 1293
imp 4231 80
all 4232
imp 4233 80
imp 4234 4199
all 4235
all 4236
all 4237
imp 4238 80
imp 4230 4239
imp 4240 80
imp 4241 80
imp 203 4242
imp 4243 80
imp 4244 80
all 4245
imp 4246 80
imp 4247 80
all 4248
imp 4249 80
imp 4250 1160
imp 4215 4251
imp 4113 4252
imp 4109 4253
imp 4103 4254
imp 4096 4255
imp 3350 4256
imp 3710 4257
imp 4081 4258
all 4259
all 4260
all 4261
all 4262
all 4263
all 4264
* 1303 1291
= 4266 0
* 1293 1293
+ 4268 4082
* 1291 3902
* 1303 3909
+ 4270 4271
+ 4269 4272
+ 4273 0
* 1297 1293
+ 4275 3899
* 1303 3902
* 1291 3909
+ 4277 4278
+ 4276 4279
+ 4280 51
= 4274 4281
+ 51 1293
s 4283
+ 4284 1
= 4285 1291
imp 4286 80
all 4287
imp 4288 80
s 1299
+ 4290 1
= 4291 1297
imp 4292 80
all 4293
imp 4294 80
= 3564 554
imp 4296 80
all 4297
imp 4298 80
= 742 4032
imp 4300 80
all 4301
imp 4302 80
+ 4037 740
= 17 4304
imp 4305 80
all 4306
imp 4307 80
imp 4308 80
imp 4303 4309
imp 4310 80
* 268 2560
+ 4312 4142
v n46
* 4314 3966
* 4136 3970
+ 4315 4316
+ 4313 4317
+ 4318 17
* 204 2560
+ 4320 4134
* 4136 3966
* 4314 3970
+ 4322 4323
+ 4321 4324
+ 4325 93
= 4319 4326
* 205 2560
+ 4328 4154
+ 3951 4329
+ 4330 1
* 209 2560
+ 4332 4150
+ 3958 4333
+ 4334 5
= 4331 4335
imp 4336 80
imp 172 4337
imp 4338 80
imp 4339 80
imp 4327 4340
imp 4341 80
imp 4342 80
imp 290 4343
imp 4344 80
imp 4345 80
imp 288 4346
imp 4347 80
imp 4348 80
imp 278 4349
imp 4350 80
imp 4351 80
all 4352
imp 4353 80
imp 4354 80
all 4355
imp 4356 80
imp 4357 80
all 4358
imp 4359 80
imp 4360 80
all 4361
imp 4362 80
imp 4363 80
all 4364
imp 4365 80
imp 4366 80
all 4367
imp 4368 80
imp 4369 80
all 4370
imp 4371 80
imp 4372 80
all 4373
imp 4374 80
imp 266 4375
imp 250 4376
imp 4049 4377
all 4378
all 4379
all 4380
imp 4381 80
imp 4311 4382
imp 4383 80
imp 4384 80
imp 203 4385
imp 4386 80
imp 4387 80
all 4388
imp 4389 80
imp 4390 80
all 4391
imp 4392 80
* 4290 5
s 4394
= 217 4395
imp 4396 80
all 4397
imp 4398 80
* 1 4395
+ 4400 215
= 17 4401
imp 4402 80
all 4403
imp 4404 80
imp 4405 80
imp 4399 4406
imp 4407 80
= 231 1291
imp 4409 80
all 4410
imp 4411 80
imp 4412 4377
all 4413
all 4414
all 4415
imp 4416 80
imp 4408 4417
imp 4418 80
imp 4419 80
imp 203 4420
imp 4421 80
imp 4422 80
all 4423
imp 4424 80
imp 4425 80
all 4426
imp 4427 80
imp 4428 1160
imp 4393 4429
imp 4299 4430
imp 4295 4431
imp 4289 4432
imp 4282 4433
imp 3540 4434
imp 3900 4435
imp 4267 4436
all 4437
all 4438
all 4439
all 4440
all 4441
all 4442
all 4443
* 1296 1303
= 4445 0
* 1291 1291
+ 4447 4268
* 1303 4083
* 1296 4090
+ 4449 4450
+ 4448 4451
+ 4452 0
* 1293 1291
+ 4454 4080
* 1296 4083
* 1303 4090
+ 4456 4457
+ 4455 4458
+ 4459 51
= 4453 4460
+ 51 1291
s 4462
+ 4463 1
= 4464 1303
imp 4465 80
all 4466
imp 4467 80
s 1297
+ 4469 1
= 4470 1293
imp 4471 80
all 4472
imp 4473 80
= 3734 267
imp 4475 80
all 4476
imp 4477 80
= 742 4217
imp 4479 80
all 4480
imp 4481 80
+ 4222 740
= 17 4483
imp 4484 80
all 4485
imp 4486 80
imp 4487 80
imp 4482 4488
imp 4489 80
* 268 4136
+ 4491 4320
v n47
* 4493 4151
* 4314 4155
+ 4494 4495
+ 4492 4496
+ 4497 17
* 204 4136
+ 4499 4312
* 4314 4151
* 4493 4155
+ 4501 4502
+ 4500 4503
+ 4504 93
= 4498 4505
* 205 4136
+ 4507 4332
+ 4135 4508
+ 4509 1
* 209 4136
+ 4511 4328
+ 4143 4512
+ 4513 5
= 4510 4514
imp 4515 80
imp 172 4516
imp 4517 80
imp 4518 80
imp 4506 4519
imp 4520 80
imp 4521 80
imp 290 4522
imp 4523 80
imp 4524 80
imp 288 4525
imp 4526 80
imp 4527 80
imp 278 4528
imp 4529 80
imp 4530 80
all 4531
imp 4532 80
imp 4533 80
all 4534
imp 4535 80
imp 4536 80
all 4537
imp 4538 80
imp 4539 80
all 4540
imp 4541 80
imp 4542 80
all 4543
imp 4544 80
imp 4545 80
all 4546
imp 4547 80
imp 4548 80
all 4549
imp 4550 80
imp 4551 80
all 4552
imp 4553 80
imp 266 4554
imp 250 4555
imp 4234 4556
all 4557
all 4558
all 4559
imp 4560 80
imp 4490 4561
imp 4562 80
imp 4563 80
imp 203 4564
imp 4565 80
imp 4566 80
all 4567
imp 4568 80
imp 4569 80
all 4570
imp 4571 80
imp 548 4556
all 4573
all 4574
all 4575
imp 4576 80
imp 543 4577
imp 4578 80
imp 4579 80
imp 203 4580
imp 4581 80
imp 4582 80
all 4583
imp 4584 80
imp 4585 80
all 4586
imp 4587 80
imp 4588 1160
imp 4572 4589
imp 4478 4590
imp 4474 4591
imp 4468 4592
imp 4461 4593
imp 3710 4594
imp 4081 4595
imp 4446 4596
all 4597
all 4598
all 4599
all 4600
all 4601
all 4602
all 4603
all 4604
* 1407 1296
= 4606 0
* 1303 1303
+ 4608 4447
* 1296 4269
* 1407 4276
+ 4610 4611
+ 4609 4612
+ 4613 0
* 1291 1303
+ 4615 4266
* 1407 4269
* 1296 4276
+ 4617 4618
+ 4616 4619
+ 4620 51
= 4614 4621
+ 51 1303
s 4623
+ 4624 1
= 4625 1296
imp 4626 80
all 4627
imp 4628 80
s 1293
+ 4630 1
= 4631 1291
imp 4632 80
all 4633
imp 4634 80
* 268 4314
+ 4636 4499
v n48
* 4638 4329
* 4493 4333
+ 4639 4640
+ 4637 4641
+ 4642 17
* 204 4314
+ 4644 4491
* 4493 4329
* 4638 4333
+ 4646 4647
+ 4645 4648
+ 4649 93
= 4643 4650
* 205 4314
+ 4652 4511
+ 4313 4653
+ 4654 1
* 209 4314
+ 4656 4507
+ 4321 4657
+ 4658 5
= 4655 4659
imp 4660 80
imp 172 4661
imp 4662 80
imp 4663 80
imp 4651 4664
imp 4665 80
imp 4666 80
imp 290 4667
imp 4668 80
imp 4669 80
imp 288 4670
imp 4671 80
imp 4672 80
imp 278 4673
imp 4674 80
imp 4675 80
all 4676
imp 4677 80
imp 4678 80
all 4679
imp 4680 80
imp 4681 80
all 4682
imp 4683 80
imp 4684 80
all 4685
imp 4686 80
imp 4687 80
all 4688
imp 4689 80
imp 4690 80
all 4691
imp 4692 80
imp 4693 80
all 4694
imp 4695 80
imp 4696 80
all 4697
imp 4698 80
imp 266 4699
imp 250 4700
imp 1050 4701
all 4702
all 4703
all 4704
imp 4705 80
imp 1046 4706
imp 4707 80
imp 4708 80
imp 203 4709
imp 4710 80
imp 4711 80
all 4712
imp 4713 80
imp 4714 80
all 4715
imp 4716 80
imp 548 4701
all 4718
all 4719
all 4720
imp 4721 80
imp 543 4722
imp 4723 80
imp 4724 80
imp 203 4725
imp 4726 80
imp 4727 80
all 4728
imp 4729 80
imp 4730 80
all 4731
imp 4732 80
imp 4733 1160
imp 4717 4734
imp 1030 4735
imp 4635 4736
imp 4629 4737
imp 4622 4738
imp 3900 4739
imp 4267 4740
imp 4607 4741
all 4742
all 4743
all 4744
all 4745
all 4746
all 4747
all 4748
all 4749
all 4750
* 1505 1407
= 4752 0
* 1291 435
= 4754 0
* 1296 1296
+ 4756 4608
+ 4447 997
* 1407 4758
* 435 1291
+ 4760 4754
* 1505 4761
+ 4759 4762
+ 4757 4763
+ 4764 0
* 1303 1296
+ 4766 4445
* 1505 4758
* 1407 4761
+ 4768 4769
+ 4767 4770
+ 4771 51
= 4765 4772
+ 51 1296
s 4774
+ 4775 1
= 4776 1407
imp 4777 80
all 4778
imp 4779 80
= 1021 1303
imp 4781 80
all 4782
imp 4783 80
* 268 4493
+ 4785 4644
v n49
+ 4507 560
* 4787 4788
+ 4511 555
* 4638 4790
+ 4789 4791
+ 4786 4792
+ 4793 17
* 204 4493
+ 4795 4636
* 4638 4788
* 4787 4790
+ 4797 4798
+ 4796 4799
+ 4800 93
= 4794 4801
+ 4491 584
* 205 4493
+ 4804 4656
+ 4803 4805
+ 4806 1
+ 4499 576
* 209 4493
+ 4809 4652
+ 4808 4810
+ 4811 5
= 4807 4812
imp 4813 80
imp 172 4814
imp 4815 80
imp 4816 80
imp 4802 4817
imp 4818 80
imp 4819 80
imp 290 4820
imp 4821 80
imp 4822 80
imp 288 4823
imp 4824 80
imp 4825 80
imp 278 4826
imp 4827 80
imp 4828 80
all 4829
imp 4830 80
imp 4831 80
all 4832
imp 4833 80
imp 4834 80
all 4835
imp 4836 80
imp 4837 80
all 4838
imp 4839 80
imp 4840 80
all 4841
imp 4842 80
imp 4843 80
all 4844
imp 4845 80
imp 4846 80
all 4847
imp 4848 80
imp 4849 80
all 4850
imp 4851 80
imp 266 4852
imp 250 4853
imp 1050 4854
all 4855
all 4856
all 4857
imp 4858 80
imp 1046 4859
imp 4860 80
imp 4861 80
imp 203 4862
imp 4863 80
imp 4864 80
all 4865
imp 4866 80
imp 4867 80
all 4868
imp 4869 80
imp 548 4854
all 4871
all 4872
all 4873
imp 4874 80
imp 543 4875
imp 4876 80
imp 4877 80
imp 203 4878
imp 4879 80
imp 4880 80
all 4881
imp 4882 80
imp 4883 80
all 4884
imp 4885 80
imp 4886 1160
imp 4870 4887
imp 1030 4888
imp 4784 4889
imp 4780 4890
imp 4773 4891
imp 4755 4892
imp 4446 4893
imp 4753 4894
all 4895
all 4896
all 4897
all 4898
all 4899
all 4900
all 4901
all 4902
all 4903
all 4904
* 1604 1505
= 4906 0
* 1407 1407
+ 4908 4756
* 1505 998
* 1604 1001
+ 4910 4911
+ 4909 4912
+ 4913 0
* 1296 1407
+ 4915 4606
* 1604 998
* 1505 1001
+ 4917 4918
+ 4916 4919
+ 4920 51
= 4914 4921
+ 51 1407
s 4923
+ 4924 1
= 4925 1505
imp 4926 80
all 4927
imp 4928 80
* 268 4638
+ 4930 4795
v n50
* 4932 1054
* 4787 1056
+ 4933 4934
+ 4931 4935
+ 4936 17
* 204 4638
+ 4938 4785
* 4787 1054
* 4932 1056
+ 4940 4941
+ 4939 4942
+ 4943 93
= 4937 4944
* 205 4638
+ 4946 4809
+ 1069 4947
+ 4948 1
* 209 4638
+ 4950 4804
+ 1074 4951
+ 4952 5
= 4949 4953
imp 4954 80
imp 172 4955
imp 4956 80
imp 4957 80
imp 4945 4958
imp 4959 80
imp 4960 80
imp 290 4961
imp 4962 80
imp 4963 80
imp 288 4964
imp 4965 80
imp 4966 80
imp 278 4967
imp 4968 80
imp 4969 80
all 4970
imp 4971 80
imp 4972 80
all 4973
imp 4974 80
imp 4975 80
all 4976
imp 4977 80
imp 4978 80
all 4979
imp 4980 80
imp 4981 80
all 4982
imp 4983 80
imp 4984 80
all 4985
imp 4986 80
imp 4987 80
all 4988
imp 4989 80
imp 4990 80
all 4991
imp 4992 80
imp 266 4993
imp 250 4994
imp 1050 4995
all 4996
all 4997
all 4998
imp 4999 80
imp 1046 5000
imp 5001 80
imp 5002 80
imp 203 5003
imp 5004 80
imp 5005 80
all 5006
imp 5007 80
imp 5008 80
all 5009
imp 5010 80
imp 548 4995
all 5012
all 5013
all 5014
imp 5015 80
imp 543 5016
imp 5017 80
imp 5018 80
imp 203 5019
imp 5020 80
imp 5021 80
all 5022
imp 5023 80
imp 5024 80
all 5025
imp 5026 80
imp 5027 1160
imp 5011 5028
imp 1030 5029
imp 1025 5030
imp 4929 5031
imp 4922 5032
imp 992 5033
imp 4607 5034
imp 4907 5035
all 5036
all 5037
all 5038
all 5039
all 5040
all 5041
all 5042
all 5043
all 5044
all 5045
all 5046
* 1700 1604
= 5048 0
* 1505 652
= 5050 0
* 1505 1505
+ 5052 994
* 1700 1001
+ 4917 5054
+ 5053 5055
+ 5056 0
* 652 1505
+ 5058 5050
* 1700 998
+ 5060 4911
+ 5059 5061
+ 5062 51
= 5057 5063
= 1016 1604
imp 5065 80
all 5066
imp 5067 80
* 268 4787
+ 5069 567
v n51
* 5071 1054
+ 5072 4941
+ 5070 5073
+ 5074 17
* 204 4787
+ 5076 550
* 5071 1056
+ 4933 5078
+ 5077 5079
+ 5080 93
= 5075 5081
* 205 4787
+ 5083 587
+ 1069 5084
+ 5085 1
* 209 4787
+ 5087 579
+ 1074 5088
+ 5089 5
= 5086 5090
imp 5091 80
imp 172 5092
imp 5093 80
imp 5094 80
imp 5082 5095
imp 5096 80
imp 5097 80
imp 290 5098
imp 5099 80
imp 5100 80
imp 288 5101
imp 5102 80
imp 5103 80
imp 278 5104
imp 5105 80
imp 5106 80
all 5107
imp 5108 80
imp 5109 80
all 5110
imp 5111 80
imp 5112 80
all 5113
imp 5114 80
imp 5115 80
all 5116
imp 5117 80
imp 5118 80
all 5119
imp 5120 80
imp 5121 80
all 5122
imp 5123 80
imp 5124 80
all 5125
imp 5126 80
imp 5127 80
all 5128
imp 5129 80
imp 266 5130
imp 250 5131
imp 1050 5132
all 5133
all 5134
all 5135
imp 5136 80
imp 1046 5137
imp 5138 80
imp 5139 80
imp 203 5140
imp 5141 80
imp 5142 80
all 5143
imp 5144 80
imp 5145 80
all 5146
imp 5147 80
imp 548 5132
all 5149
all 5150
all 5151
imp 5152 80
imp 543 5153
imp 5154 80
imp 5155 80
imp 203 5156
imp 5157 80
imp 5158 80
all 5159
imp 5160 80
imp 5161 80
all 5162
imp 5163 80
imp 5164 1160
imp 5148 5165
imp 1030 5166
imp 1025 5167
imp 5068 5168
imp 5064 5169
imp 992 5170
imp 5051 5171
imp 5049 5172
all 5173
all 5174
all 5175
all 5176
all 5177
all 5178
all 5179
all 5180
all 5181
all 5182
all 5183
all 5184
* 1793 1700
= 5186 0
* 1793 1001
+ 5060 5188
+ 995 5189
+ 5190 0
* 1793 998
+ 5192 5054
+ 1007 5193
+ 5194 51
= 5191 5195
v n52
* 5197 1054
+ 5198 5078
+ 1052 5199
+ 5200 17
* 5197 1056
+ 5072 5202
+ 1062 5203
+ 5204 93
= 5201 5205
imp 5206 1083
imp 5207 80
imp 5208 80
imp 290 5209
imp 5210 80
imp 5211 80
imp 288 5212
imp 5213 80
imp 5214 80
imp 278 5215
imp 5216 80
imp 5217 80
all 5218
imp 5219 80
imp 5220 80
all 5221
imp 5222 80
imp 5223 80
all 5224
imp 5225 80
imp 5226 80
all 5227
imp 5228 80
imp 5229 80
all 5230
imp 5231 80
imp 5232 80
all 5233
imp 5234 80
imp 5235 80
all 5236
imp 5237 80
imp 5238 80
all 5239
imp 5240 80
imp 266 5241
imp 250 5242
imp 1050 5243
all 5244
all 5245
all 5246
imp 5247 80
imp 1046 5248
imp 5249 80
imp 5250 80
imp 203 5251
imp 5252 80
imp 5253 80
all 5254
imp 5255 80
imp 5256 80
all 5257
imp 5258 80
imp 548 5243
all 5260
all 5261
all 5262
imp 5263 80
imp 543 5264
imp 5265 80
imp 5266 80
imp 203 5267
imp 5268 80
imp 5269 80
all 5270
imp 5271 80
imp 5272 80
all 5273
imp 5274 80
imp 5275 1160
imp 5259 5276
imp 1030 5277
imp 1025 5278
imp 1020 5279
imp 5196 5280
imp 992 5281
imp 990 5282
imp 5187 5283
all 5284
all 5285
all 5286
all 5287
all 5288
all 5289
all 5290
all 5291
all 5292
all 5293
all 5294
all 5295
all 5296
* 1872 544
= 5298 0
* 1872 1001
+ 999 5300
+ 995 5301
+ 5302 0
* 1872 998
+ 5304 1009
+ 1007 5305
+ 5306 51
= 5303 5307
v n53
* 5309 1054
+ 5310 1057
+ 1052 5311
+ 5312 17
* 5309 1056
+ 1063 5314
+ 1062 5315
+ 5316 93
= 5313 5317
imp 5318 1083
imp 5319 80
imp 5320 80
imp 290 5321
imp 5322 80
imp 5323 80
imp 288 5324
imp 5325 80
imp 5326 80
imp 278 5327
imp 5328 80
imp 5329 80
all 5330
imp 5331 80
imp 5332 80
all 5333
imp 5334 80
imp 5335 80
all 5336
imp 5337 80
imp 5338 80
all 5339
imp 5340 80
imp 5341 80
all 5342
imp 5343 80
imp 5344 80
all 5345
imp 5346 80
imp 5347 80
all 5348
imp 5349 80
imp 5350 80
all 5351
imp 5352 80
imp 266 5353
imp 250 5354
imp 1050 5355
all 5356
all 5357
all 5358
imp 5359 80
imp 1046 5360
imp 5361 80
imp 5362 80
imp 203 5363
imp 5364 80
imp 5365 80
all 5366
imp 5367 80
imp 5368 80
all 5369
imp 5370 80
imp 548 5355
all 5372
all 5373
all 5374
imp 5375 80
imp 543 5376
imp 5377 80
imp 5378 80
imp 203 5379
imp 5380 80
imp 5381 80
all 5382
imp 5383 80
imp 5384 80
all 5385
imp 5386 80
imp 5387 1160
imp 5371 5388
imp 1030 5389
imp 1025 5390
imp 1020 5391
imp 5308 5392
imp 992 5393
imp 990 5394
imp 5299 5395
all 5396
all 5397
all 5398
all 5399
all 5400
all 5401
all 5402
all 5403
all 5404
all 5405
all 5406
all 5407
all 5408
all 5409
mp 1185 1952 1952
spec 1184 549 5411
spec 5410 551 5412
spec 5297 443 5413
spec 5185 296 5414
spec 5047 303 5415
spec 4905 291 5416
spec 4751 1190 5417
spec 4605 297 5418
spec 4444 93 5419
spec 4265 17 5420
spec 4079 5 5421
spec 3898 1 5422
spec 3708 268 5423
spec 3538 204 5424
spec 3348 205 5425
spec 3165 209 5426
mp 3023 5427 1952
mp 3021 5428 1952
mp 3020 5429 1952
mp 3019 5430 1952
mp 2996 5431 1952
mp 2989 5432 1952
mp 2984 5433 1952
mp 2089 5434 1952
mp 2979 5435 1952
mp 2914 2943 5436
= 2855 2806
= 2905 1
imp 5439 2924
spec 91 2855 1952
spec 5440 2806 5441
= 1 1153
+ 204 1
+ 1 204
= 5444 5445
spec 15 205 1952
spec 5446 1 5447
refl 2806
law 5449
subst 5443 2806 2855 5448 5450
mp 5438 5442 5451
mp 2910 5437 5452
mp 2782 2904 5453
subst 2767 268 986 2775 5454
subst 2767 204 544 2771 5455
subst 2757 209 660 2761 5456
subst 2746 205 652 2750 5457
subst 2733 93 527 2741 5458
subst 2733 17 435 2737 5459
subst 2724 1 267 2728 5460
subst 2712 5 279 2716 5461
intro 5462
mp 2695 1952 1952
intro 5464
intro 5465
mp 2697 1952 5466
intro 5467
dne 5468
mp 2695 5463 5469
intro 5470
mp 2694 1952 1952
intro 5472
intro 5473
mp 2697 1952 5474
intro 5475
dne 5476
mp 2694 5471 5477
intro 5478
mp 2698 1952 1952
intro 5480
intro 5481
mp 2700 1952 5482
intro 5483
dne 5484
mp 2698 5479 5485
intro 5486
mp 2693 1952 1952
intro 5488
intro 5489
mp 2700 1952 5490
intro 5491
dne 5492
mp 2693 5487 5493
intro 5494
mp 2701 1952 1952
intro 5496
intro 5497
mp 2703 1952 5498
intro 5499
dne 5500
mp 2701 5495 5501
intro 5502
mp 2692 1952 1952
intro 5504
intro 5505
mp 2703 1952 5506
intro 5507
dne 5508
mp 2692 5503 5509
intro 5510
+ 205 93
* 5512 5512
+ 5513 205
+ 271 5514
* 5515 5515
+ 5516 271
s 5517
+ 5518 1
= 5519 3071
imp 5520 80
all 5521
imp 5522 80
+ 3076 5517
= 17 5524
imp 5525 80
all 5526
imp 5527 80
imp 5528 80
imp 5523 5529
imp 5530 80
imp 5531 3093
imp 5532 80
imp 5533 80
imp 203 5534
imp 5535 80
imp 5536 80
all 5537
imp 5538 80
imp 5539 80
all 5540
imp 5541 80
= 652 209
= 435 1
= 267 17
imp 5545 80
imp 5544 5546
imp 5547 80
imp 5548 80
imp 2692 5549
imp 5550 80
imp 5551 80
imp 5543 5552
imp 5553 80
imp 5542 5554
+ 737 212
* 5556 5556
+ 5557 737
s 5558
+ 5559 1
= 5560 2946
imp 5561 80
all 5562
imp 5563 80
+ 2951 5558
= 17 5565
imp 5566 80
all 5567
imp 5568 80
imp 5569 80
imp 5564 5570
imp 5571 80
imp 5572 3279
imp 5573 80
imp 5574 80
imp 203 5575
imp 5576 80
imp 5577 80
all 5578
imp 5579 80
imp 5580 80
all 5581
imp 5582 80
= 660 205
= 527 1
= 435 5
imp 5586 80
imp 5585 5587
imp 5588 80
imp 5589 80
imp 5543 5590
imp 5591 80
imp 5592 80
imp 5584 5593
imp 5594 80
imp 5583 5595
all 5596
+ 267 205
* 5598 5598
+ 5599 267
+ 5600 212
* 5601 5601
+ 5602 5600
s 5603
+ 5604 1
= 5605 3117
imp 5606 80
all 5607
imp 5608 80
+ 3122 5603
= 17 5610
imp 5611 80
all 5612
imp 5613 80
imp 5614 80
imp 5609 5615
imp 5616 80
imp 5617 3465
imp 5618 80
imp 5619 80
imp 203 5620
imp 5621 80
imp 5622 80
all 5623
imp 5624 80
imp 5625 80
all 5626
imp 5627 80
= 660 17
= 652 1
= 527 5
imp 5631 80
imp 5630 5632
imp 5633 80
imp 5634 80
imp 5629 5635
imp 5636 80
imp 5637 80
imp 2680 5638
imp 5639 80
imp 5628 5640
all 5641
all 5642
= 217 3300
imp 5644 80
all 5645
imp 5646 80
+ 3305 215
= 17 5648
imp 5649 80
all 5650
imp 5651 80
imp 5652 80
imp 5647 5653
imp 5654 80
imp 5655 3650
imp 5656 80
imp 5657 80
imp 203 5658
imp 5659 80
imp 5660 80
all 5661
imp 5662 80
imp 5663 80
all 5664
imp 5665 80
= 986 93
= 544 17
= 660 1
= 652 5
imp 5670 80
imp 5669 5671
imp 5672 80
imp 5673 80
imp 5668 5674
imp 5675 80
imp 5676 80
imp 5667 5677
imp 5678 80
imp 5666 5679
all 5680
all 5681
all 5682
= 1256 299
imp 5684 80
all 5685
imp 5686 80
= 299 0
= 1190 0
+ 544 660
* 5690 5690
+ 5691 544
+ 5692 3293
* 5693 5693
+ 5694 5692
s 5695
+ 5696 1
= 5697 3071
imp 5698 80
all 5699
imp 5700 80
+ 3076 5695
= 17 5702
imp 5703 80
all 5704
imp 5705 80
imp 5706 80
imp 5701 5707
imp 5708 80
imp 3088 2073
all 5710
all 5711
all 5712
imp 5713 80
imp 5709 5714
imp 5715 80
imp 5716 80
imp 203 5717
imp 5718 80
imp 5719 80
all 5720
imp 5721 80
imp 5722 80
all 5723
imp 5724 80
imp 5689 5725
all 5683
imp 5687 5727
imp 5688 5728
imp 5729 80
imp 5726 5730
mp 5729 1952 1952
intro 5732
intro 5733
mp 5731 1952 5734
intro 5735
dne 5736
mp 5688 5737 1952
mp 5687 5738 1952
spec 5683 93 5739
spec 5643 17 5740
spec 5597 5 5741
spec 5555 1 5742
mp 2089 5743 1952
mp 2704 5511 5744
intro 5745
mp 2682 1952 1952
intro 5747
intro 5748
mp 2684 1952 5749
intro 5750
dne 5751
mp 2682 5746 5752
intro 5753
mp 2681 1952 1952
intro 5755
intro 5756
mp 2684 1952 5757
intro 5758
dne 5759
mp 2681 5754 5760
intro 5761
mp 2685 1952 1952
intro 5763
intro 5764
mp 2687 1952 5765
intro 5766
dne 5767
mp 2685 5762 5768
intro 5769
mp 2680 1952 1952
intro 5771
intro 5772
mp 2687 1952 5773
intro 5774
dne 5775
mp 2680 5770 5776
intro 5777
mp 2688 1952 1952
intro 5779
intro 5780
mp 2690 1952 5781
intro 5782
dne 5783
mp 2688 5778 5784
intro 5785
mp 2679 1952 1952
intro 5787
intro 5788
mp 2690 1952 5789
intro 5790
dne 5791
mp 2679 5786 5792
intro 5793
= 1190 279
= 544 1
= 660 204
imp 5797 80
imp 5796 5798
imp 5799 80
imp 5800 80
imp 2679 5801
imp 5802 80
imp 5803 80
imp 5795 5804
imp 5805 80
imp 3150 5806
= 299 267
= 986 1
= 544 5
imp 5810 80
imp 5809 5811
imp 5812 80
imp 5813 80
imp 5795 5814
imp 5815 80
imp 5816 80
imp 5808 5817
imp 5818 80
imp 3333 5819
all 5820
= 297 435
= 299 17
= 1190 1
= 986 5
imp 5825 80
imp 5824 5826
imp 5827 80
imp 5828 80
imp 5823 5829
imp 5830 80
imp 5831 80
imp 5822 5832
imp 5833 80
imp 3519 5834
all 5835
all 5836
= 293 93
= 297 17
= 299 1
= 1190 5
imp 5841 80
imp 5840 5842
imp 5843 80
imp 5844 80
imp 5839 5845
imp 5846 80
imp 5847 80
imp 5838 5848
imp 5849 80
imp 3696 5850
all 5851
all 5852
all 5853
= 1256 293
imp 5855 80
all 5856
imp 5857 80
= 293 0
= 297 0
+ 297 299
* 5861 5861
+ 5862 297
+ 1190 986
* 5864 5864
+ 5865 1190
+ 5863 5866
* 5867 5867
+ 5868 5863
s 5869
+ 5870 1
= 5871 3117
imp 5872 80
all 5873
imp 5874 80
+ 3122 5869
= 17 5876
imp 5877 80
all 5878
imp 5879 80
imp 5880 80
imp 5875 5881
imp 5882 80
imp 3134 2073
all 5884
all 5885
all 5886
imp 5887 80
imp 5883 5888
imp 5889 80
imp 5890 80
imp 203 5891
imp 5892 80
imp 5893 80
all 5894
imp 5895 80
imp 5896 80
all 5897
imp 5898 80
imp 5860 5899
all 5854
imp 5858 5901
imp 5859 5902
imp 5903 80
imp 5900 5904
mp 5903 1952 1952
intro 5906
intro 5907
mp 5905 1952 5908
intro 5909
dne 5910
mp 5859 5911 1952
mp 5858 5912 1952
spec 5854 268 5913
spec 5837 204 5914
spec 5821 205 5915
spec 5807 209 5916
mp 2979 5917 1952
mp 2691 5794 5918
mp 2678 1952 5919
intro 5920
gen 5921
mp 2091 1952 5922
intro 5923
dne 5924
mp 2670 1952 5925
intro 5926
gen 5927
mp 2094 1952 5928
intro 5929
dne 5930
mp 2662 1952 5931
intro 5932
gen 5933
mp 2097 1952 5934
intro 5935
dne 5936
mp 2654 1952 5937
intro 5938
gen 5939
mp 2100 2646 5940
intro 5941
dne 5942
mp 1992 1952 5943
intro 5944
gen 5945
mp 1395 1952 5946
intro 5947
dne 5948
mp 1984 1952 5949
intro 5950
gen 5951
mp 1398 1952 5952
intro 5953
dne 5954
mp 1976 1952 5955
intro 5956
gen 5957
mp 1401 1952 5958
intro 5959
dne 5960
mp 1968 1952 5961
intro 5962
gen 5963
mp 1404 1960 5964
intro 5965
dne 5966
intro 5967
s 2666
+ 5969 1
= 5970 527
imp 5971 80
all 5972
imp 5973 80
= 1266 5969
imp 5975 80
all 5976
imp 5977 80
s 2674
= 1026 5979
imp 5980 80
all 5981
imp 5982 80
+ 5979 1
= 5984 5
imp 5985 80
all 5986
imp 5987 80
= 1026 5
imp 5989 80
all 5990
imp 5991 80
imp 5988 5992
imp 5983 5993
= 1021 17
imp 5995 80
all 5996
imp 5997 80
= 1021 5
imp 5999 80
all 6000
imp 6001 80
imp 89 6002
imp 5998 6003
all 6004
s 2658
s 279
spec 106 6007 1952
spec 6005 6006 6008
spec 5994 435 6009
= 6007 6006
= 1265 1
imp 6012 5992
spec 91 6007 1952
spec 6013 6006 6014
+ 1 267
s 6016
= 1265 6017
subst 2738 527 0 1952 2740
+ 51 279
+ 0 279
s 6021
+ 0 267
s 6023
= 1 6024
= 6024 1
+ 279 51
+ 267 1
= 6028 6016
spec 15 279 1952
spec 6029 51 6030
+ 267 51
= 1 6032
= 6032 1
+ 279 0
s 6035
+ 267 0
s 6037
= 6038 119
add0 279
law 6040
refl 6036
law 6042
subst 6039 6035 279 6041 6043
addS 279 0
law 6045
subst 6034 6036 6007 6044 6046
refl 6027
law 6048
subst 6033 6027 6007 6047 6049
= 6024 119
spec 3 279 1952
refl 6022
law 6053
subst 6051 6021 279 6052 6054
subst 6026 6007 6027 6050 6055
subst 6026 6027 6020 6031 6056
subst 6025 6022 6020 6057 6054
subst 6012 6027 6020 6031 6050
subst 6012 6020 6022 6058 6059
subst 6018 0 527 6019 6060
mp 6011 6015 6061
mp 5978 6010 6062
+ 3105 1
= 6064 527
imp 6065 80
all 6066
imp 6067 80
= 5970 3105
imp 6069 80
all 6070
imp 6071 80
= 5984 3291
imp 6073 80
all 6074
imp 6075 80
+ 3291 1
= 6077 5
imp 6078 80
all 6079
imp 6080 80
imp 6081 5988
imp 6076 6082
s 2708
+ 6084 1
= 6085 17
imp 6086 80
all 6087
imp 6088 80
= 6085 5
imp 6090 80
all 6091
imp 6092 80
imp 89 6093
imp 6089 6094
all 6095
spec 106 6006 1952
spec 6096 732 6097
spec 6083 435 6098
mp 6072 6099 1952
= 732 435
= 3105 1
imp 6102 6081
spec 91 732 1952
spec 6103 435 6104
+ 527 1
= 6106 527
subst 2725 267 0 1952 2727
add0 435
law 6109
subst 6107 0 267 6108 6110
mp 6101 6105 6111
mp 6068 6100 6112
mp 5974 6063 6113
mp 1270 5968 6114
intro 6115
= 0 279
imp 6117 80
= 2 267
imp 6119 80
all 6120
imp 6121 80
= 1256 5
imp 6123 80
all 6124
imp 6125 80
imp 398 6126
imp 83 6127
spec 141 0 1952
spec 6128 279 6129
spec 83 279 1952
mp 6122 6130 6131
= 279 0
refl 0
law 6134
subst 117 0 279 1952 6135
mp 6133 1952 6136
intro 6137
mp 6118 6132 6138
mp 1264 6116 6139
intro 6140
= 0 435
imp 6142 80
= 2 527
imp 6144 80
all 6145
imp 6146 80
spec 6128 435 6129
spec 83 435 1952
mp 6147 6148 6149
= 435 0
subst 117 0 435 1952 6135
mp 6151 1952 6152
intro 6153
mp 6143 6150 6154
mp 1260 6141 6155
intro 6156
imp 6133 80
* 267 279
= 6159 0
* 435 1
= 6161 0
imp 118 6151
imp 6162 6163
spec 176 267 1952
spec 6164 279 6165
mp 6160 6166 1952
mp 6158 6167 1952
mp 1255 6157 6168
intro 6169
imp 6151 80
* 652 1
= 6172 0
= 652 0
imp 118 6174
imp 6173 6175
spec 176 527 1952
spec 6176 435 6177
mp 992 6178 1952
mp 6171 6179 1952
mp 1254 6170 6180
intro 6181
= 160 299
imp 6183 80
all 6184
imp 6185 80
= 7 299
imp 6187 80
all 6188
imp 6189 80
imp 6186 6190
spec 170 986 1952
spec 6191 544 6192
mp 1194 6193 1952
mp 1253 6182 6194
intro 6195
mp 1241 1952 1952
intro 6197
intro 6198
mp 1243 1952 6199
intro 6200
dne 6201
mp 1241 6196 6202
intro 6203
mp 1200 1952 1952
intro 6205
intro 6206
mp 1243 1952 6207
intro 6208
dne 6209
mp 1200 6204 6210
intro 6211
mp 1244 1952 1952
intro 6213
intro 6214
mp 1246 1952 6215
intro 6216
dne 6217
mp 1244 6212 6218
intro 6219
mp 1194 1952 1952
intro 6221
intro 6222
mp 1246 1952 6223
intro 6224
dne 6225
mp 1194 6220 6226
intro 6227
mp 1247 6228 1952
intro 6229
intro 6230
intro 6231
intro 6232
intro 6233
intro 6234
intro 6235
intro 6236
intro 6237
intro 6238
intro 6239
intro 6240
gen 6241
gen 6242
gen 6243
gen 6244
gen 6245
gen 6246
gen 6247
gen 6248
gen 6249
gen 6250
gen 6251
gen 6252
gen 6253
gen 6254
gen 6255
gen 6256
gen 6257
gen 6258
intro 6259
intro 6260
intro 6261
intro 1952
mp 1186 6262 6263
intro 6264
mp 981 1952 1952
intro 6266
intro 6267
mp 983 1952 6268
intro 6269
dne 6270
mp 978 1952 1952
intro 6272
intro 6273
mp 980 6271 6274
intro 6275
dne 6276
mp 975 1952 1952
intro 6278
intro 6279
mp 977 6277 6280
intro 6281
dne 6282
mp 922 1952 1952
intro 6284
intro 6285
mp 974 6283 6286
intro 6287
dne 6288
intro 6289
mp 985 6265 6290
intro 6291
spec 124 1 1952
mp 118 6293 1952
= 17 0
* 0 119
= 147 6296
* 93 119
= 6298 6296
= 93 0
imp 6299 6300
* 209 119
= 6302 148
= 209 5
imp 6303 6304
all 6305
spec 156 17 1952
spec 6306 0 6307
spec 6301 1 6308
mp 6297 6309 1952
intro 6310
* 93 6
= 6312 1
= 289 1
* 0 6
= 1 6315
spec 49 119 1952
refl 6296
law 6318
subst 6316 6296 0 6317 6319
subst 6314 0 6296 6320 1952
* 93 1
= 6312 6322
= 1 17
refl 5
law 6325
subst 6324 5 119 1952 6326
refl 147
law 6328
subst 6323 119 5 6327 6329
subst 6313 66 6296 6321 6330
mp 6297 6311 6331
mp 6295 1952 6332
intro 6333
gen 6334
mp 122 6294 6335
intro 6336
dne 6337
intro 6338
intro 6339
gen 6340
gen 6341
mp 177 6292 6342
intro 6343
= 7 159
imp 6345 80
all 6346
imp 6347 80
+ 51 17
s 6349
= 109 6350
imp 6351 80
all 6352
imp 6353 80
+ 6350 1
= 6355 5
imp 6356 80
all 6357
imp 6358 80
imp 6359 138
imp 6354 6360
= 231 17
imp 6362 80
all 6363
imp 6364 80
= 231 5
imp 6366 80
all 6367
imp 6368 80
imp 89 6369
imp 6365 6370
all 6371
s 1256
spec 106 119 1952
spec 6372 6373 6374
spec 6361 5 6375
= 8 158
imp 6377 80
all 6378
imp 6379 80
spec 115 1 1952
spec 114 1256 6381
+ 1 51
= 6383 1256
spec 6378 51 1952
spec 15 1 1952
spec 14 51 6386
mp 6384 6385 6387
intro 6388
mp 6380 6382 6389
mp 6348 6376 6390
mp 164 6391 1952
intro 6392
gen 6393
gen 6394
mp 171 6344 6395
intro 6396
imp 98 80
= 148 147
= 25 93
imp 6400 80
all 6401
imp 6402 80
= 94 209
imp 6404 80
all 6405
imp 6406 80
= 147 6298
= 17 93
imp 6408 6409
imp 6407 6410
+ 209 1
= 6412 17
imp 6413 80
all 6414
imp 6415 80
= 6298 148
= 93 5
imp 6417 6418
imp 6416 6419
all 6420
spec 153 5 1952
spec 6421 17 6422
spec 6411 1 6423
= 6412 5
imp 6425 80
all 6426
imp 6427 80
imp 6428 80
= 8 209
imp 6430 80
all 6431
imp 6432 80
imp 6429 6433
spec 132 17 1952
spec 6434 5 6435
mp 6398 6436 1952
mp 6403 6424 6437
= 1 6312
subst 6439 147 148 1952 6329
mp 6399 6438 6440
subst 6324 5 17 6441 6326
mp 37 1952 6442
intro 6443
= 6412 93
imp 6445 80
all 6446
imp 6447 80
= 6298 147
= 93 17
imp 6449 6450
imp 6448 6451
= 2806 17
imp 6453 80
all 6454
imp 6455 80
imp 6456 6305
all 6457
spec 153 17 1952
spec 6458 5 6459
spec 6452 1 6460
mp 98 6461 1952
mp 149 6462 1952
mp 37 1952 6463
intro 6464
mp 6398 6444 6465
intro 6466
dne 6467
intro 6468
gen 6469
gen 6470
gen 6471
mp 157 6397 6472
intro 6473
* 1 6
= 6475 0
= 209 6412
= 1 5
refl 1
law 6479
subst 6478 1 0 1952 6480
+ 209 0
= 1 6482
+ 93 0
add0 93
law 6485
refl 6484
law 6487
subst 6483 6484 93 6486 6488
subst 6477 0 1 6481 6489
subst 926 94 17 1952 6490
intro 6491
+ 61 1
= 6493 0
* 5 17
+ 6495 1
= 6496 0
imp 6497 117
spec 145 61 1952
spec 6498 1 6499
+ 6495 5
= 6501 1
* 5 108
= 1 6503
mulS 1 5
law 6505
refl 6475
law 6507
subst 6504 6475 6493 6506 6508
subst 6502 6475 0 1952 6509
mp 6494 6500 6510
mp 117 6492 6511
intro 6512
+ 6312 6475
+ 6312 0
= 6514 6515
+ 1 6503
+ 1 0
= 6517 6518
= 6503 0
imp 6519 6520
* 17 230
+ 1 6522
= 6523 13
= 6522 5
imp 6524 6525
all 6526
spec 46 6475 1952
spec 6527 0 6528
spec 6521 6312 6529
* 209 108
+ 6531 6503
= 6532 1
* 94 6
* 2822 108
= 6535 1
* 17 6
* 93 108
= 6538 1
+ 6531 0
= 1 6540
add0 6312
law 6542
refl 6515
law 6544
subst 6541 6515 6312 6543 6545
= 1 6531
refl 6312
law 6548
subst 6547 6312 6537 1952 6549
subst 6539 6312 6515 6546 6550
* 1 108
= 6535 6552
refl 6534
law 6554
subst 6553 94 17 1952 6555
subst 6536 6537 6515 6551 6556
* 5 93
+ 6558 93
+ 61 6559
+ 1 6560
= 1 6535
+ 1 93
* 6563 158
* 2820 6349
= 6565 1
+ 1 61
+ 6567 6559
+ 5 6495
+ 6569 1
+ 5 6496
= 6570 6571
spec 23 1 1952
spec 22 61 6573
spec 6572 6559 6574
* 1 158
* 93 158
+ 6576 6577
* 5 6349
* 209 6349
+ 6579 6580
= 6581 1
+ 6567 6577
+ 6569 6580
= 6584 6570
= 6580 1
+ 93 6558
+ 1 209
= 6412 6588
spec 15 93 1952
spec 6589 6558 6590
* 93 51
* 93 5
+ 6592 6593
* 209 51
* 209 17
+ 6595 6596
= 6597 1
+ 93 6593
+ 209 6596
= 6600 6412
* 209 1
* 1 209
= 6602 6603
spec 63 93 1952
spec 6604 5 6605
refl 6599
law 6607
subst 6601 6593 6558 6606 6608
+ 1 6596
= 6597 6610
spec 53 93 1952
refl 6594
law 6613
subst 6611 6592 93 6612 6614
subst 6598 6599 6587 6609 6615
* 209 1256
+ 6595 6602
= 6617 6618
* 205 8
* 205 5
* 205 1
+ 6621 6622
= 6620 6623
all 6624
spec 71 93 1952
spec 6625 51 6626
spec 6619 5 6627
subst 6586 6594 6587 6616 6628
subst 6586 6587 6559 6591 6629
refl 6583
law 6631
subst 6585 6577 6559 6630 6632
+ 1 6580
= 6581 6634
= 6579 1
+ 52 61
* 5 51
+ 6638 6495
+ 1 6495
= 6639 6640
spec 53 1 1952
refl 6637
law 6643
subst 6641 52 1 6642 6644
* 5 1256
+ 6638 56
= 6646 6647
spec 71 1 1952
spec 70 51 6649
spec 6648 5 6650
subst 6636 6637 6567 6645 6651
refl 6578
law 6653
subst 6635 6576 6567 6652 6654
subst 6582 6583 6568 6633 6655
* 2820 1
+ 56 6602
= 6657 6658
spec 77 1 1952
spec 76 93 6660
spec 6659 158 6661
subst 6566 6578 6568 6656 6662
subst 6566 6568 6561 6575 6663
* 6563 6
* 2820 108
= 6666 6657
= 108 1
+ 5 51
= 25 42
spec 15 5 1952
spec 6670 51 6671
+ 17 51
= 1 6673
= 6673 1
+ 5 0
s 6676
+ 17 0
s 6678
= 6679 119
add0 5
law 6681
refl 6677
law 6683
subst 6680 6676 5 6682 6684
addS 5 0
law 6686
subst 6675 6677 6 6685 6687
refl 6669
law 6689
subst 6674 6669 6 6688 6690
subst 6668 6669 158 6672 6691
refl 6665
law 6693
subst 6667 6 158 6692 6694
spec 6589 1 6590
subst 6553 94 6563 6696 6555
subst 6536 6665 6564 6695 6697
subst 6536 6564 6561 6664 6698
subst 6562 6534 6561 6699 6555
+ 6559 6567
* 17 209
+ 6702 209
+ 6703 6569
= 6704 1
+ 61 93
+ 1 6706
+ 6558 6707
+ 6495 209
+ 5 6709
+ 6702 6710
= 6711 1
+ 6558 6706
+ 1 6713
+ 6702 6709
+ 5 6715
= 6716 8
+ 6702 6496
+ 6702 1
+ 6495 6719
= 6718 6720
* 93 205
+ 6722 8
+ 6722 1
+ 5 6724
= 6723 6725
all 6726
spec 34 6558 1952
spec 6727 61 6728
spec 6721 93 6729
refl 6714
law 6731
subst 6717 6713 6560 6730 6732
+ 6702 8
+ 5 6719
= 6734 6735
spec 6727 1 6728
spec 6736 6706 6737
subst 6712 6714 6561 6733 6738
+ 93 6567
+ 6558 6740
+ 209 6569
+ 6702 6742
= 6743 6719
= 6742 1
+ 93 61
+ 1 6746
+ 209 6495
+ 5 6748
= 6749 8
spec 6589 61 6590
refl 6747
law 6752
subst 6750 6746 6706 6751 6753
+ 209 8
+ 5 6412
= 6755 6756
+ 205 8
+ 5 2806
= 6758 6759
all 6760
spec 34 93 1952
spec 6761 1 6762
spec 6757 61 6763
subst 6745 6747 6707 6754 6764
refl 6741
law 6766
subst 6744 6740 6707 6765 6767
+ 6703 1
+ 6702 6412
= 6769 6770
+ 6722 5
+ 6772 1
= 6773 6723
all 6774
spec 23 6558 1952
spec 6775 93 6776
spec 6771 6567 6777
subst 6705 6741 6708 6768 6778
subst 6705 6708 6561 6739 6779
+ 6559 6475
+ 6703 6503
= 6782 6769
= 6503 1
= 6503 56
subst 6785 6 158 6692 6508
subst 6784 6576 6567 6652 6786
refl 6781
law 6788
subst 6783 6475 6567 6787 6789
= 6532 6517
= 6531 1
= 6531 6602
subst 6793 6 158 6692 6549
subst 6792 6577 6559 6630 6794
refl 6514
law 6796
subst 6791 6312 6559 6795 6797
subst 6533 6781 6701 6790 6798
subst 6533 6701 6561 6780 6799
subst 6533 6561 6534 6700 6800
subst 6533 6534 6515 6557 6801
mp 6516 6530 6802
mp 6476 6513 6803
mp 6450 1952 6804
intro 6805
gen 6806
mp 97 1952 6807
intro 6808
dne 6809
intro 6810
intro 6811
gen 6812
gen 6813
gen 6814
mp 154 6474 6815
intro 6816
+ 5 119
= 6818 0
= 119 0
imp 6819 6820
imp 144 6821
all 6822
= 6518 0
= 0 0
imp 6824 6825
ind 144
intro 6135
mp 6826 6827 6828
= 9 0
nz 8
law 6831
s 18
= 6833 1
+ 17 6
= 1 6835
addS 5 1
law 6837
refl 6818
law 6839
subst 6836 6818 9 6838 6840
subst 6834 6818 0 1952 6841
mp 6830 6832 6842
intro 6843
dne 6844
intro 6845
intro 6846
gen 6847
mp 6823 6829 6848
gen 6849
mp 146 6817 6850
intro 6851
s 209
+ 6853 1
= 6854 93
imp 6855 80
all 6856
imp 6857 80
spec 6856 1 1952
+ 6853 5
= 6860 1
= 1 93
= 1 3523
refl 2865
law 6864
subst 6863 2865 17 1952 6865
refl 17
law 6867
subst 6862 17 2865 6866 6868
= 6860 6412
+ 51 6563
+ 93 119
+ 209 6
= 1 6873
= 6873 1
+ 93 1256
+ 209 158
= 6877 1
+ 51 94
+ 51 2822
= 6880 1256
refl 6879
law 6882
subst 6881 94 6563 6696 6883
+ 209 1256
+ 51 6412
= 6885 6886
spec 6761 51 6762
spec 6887 1 6888
subst 6878 6879 6871 6884 6889
= 6873 6412
= 6 1
= 1 6669
= 6669 1
s 6518
= 6677 119
add0 1
law 6897
refl 6895
law 6899
subst 6896 6518 1 6898 6900
addS 1 0
law 6902
subst 6894 6895 119 6901 6903
refl 6383
law 6905
subst 6893 6383 119 6904 6906
subst 6892 6383 1256 6387 6907
refl 6872
law 6909
subst 6891 119 1256 6908 6910
subst 6875 6876 6871 6890 6911
subst 6874 6872 6871 6912 6910
+ 1221 1
+ 2838 5
= 6915 1
+ 2838 1
= 6917 6886
+ 158 1
+ 51 8
= 6919 6920
all 6921
spec 23 51 1952
spec 6922 93 6923
spec 6918 1 6924
subst 6916 6879 6871 6884 6925
= 6860 13
= 6853 1
+ 93 51
spec 6589 51 6590
= 1 2850
= 2850 1
s 6484
s 6482
= 6934 119
refl 6933
law 6936
subst 6935 6484 93 6486 6937
addS 93 0
law 6939
subst 6932 6933 230 6938 6940
refl 6929
law 6942
subst 6931 6929 230 6941 6943
subst 6928 6929 1221 6930 6944
refl 231
law 6946
subst 6927 230 1221 6945 6947
subst 6861 6914 6871 6926 6948
subst 6861 6871 6872 6913 6949
subst 6870 119 5 6327 6950
subst 6861 2865 17 6869 6951
mp 6362 6859 6952
intro 6953
mp 6858 1952 6954
intro 6955
gen 6956
mp 122 6294 6957
intro 6958
dne 6959
mp 6365 1952 6960
intro 6961
= 93 1
= 93 94
= 1 6484
add0 17
law 6966
refl 6678
law 6968
subst 6965 6678 17 6967 6969
subst 6964 0 1 6481 6970
subst 6963 25 5 1952 6971
mp 37 1952 6972
intro 6973
dne 6974
mp 6365 1952 6975
intro 6976
mp 118 6962 6977
intro 6978
dne 6979
mp 6365 1952 6980
intro 6981
gen 6982
mp 88 1952 6983
intro 6984
dne 6985
intro 6986
intro 6987
gen 6988
gen 6989
mp 142 6852 6990
intro 6991
imp 138 80
= 8 108
imp 6994 80
all 6995
imp 6996 80
imp 6993 6997
all 6998
imp 132 6999
all 7000
imp 83 80
imp 143 80
all 7003
imp 7004 80
imp 7002 7005
all 7006
ind 132
spec 83 1 1952
mp 83 1952 7009
intro 7010
dne 7011
intro 7012
gen 7013
mp 7007 7008 7014
= 25 230
imp 7016 80
all 7017
imp 7018 80
= 8 6853
imp 7020 80
all 7021
imp 7022 80
= 8 93
imp 7024 80
all 7025
imp 7026 80
spec 114 17 6381
imp 102 80
spec 6434 1 1952
= 6854 5
imp 7031 80
all 7032
imp 7033 80
= 6854 6
imp 7035 80
all 7036
imp 7037 80
imp 6428 7038
spec 115 17 1952
spec 7039 1 7040
mp 102 7041 1952
subst 7034 119 5 6327 7042
mp 6365 1952 7043
intro 7044
mp 7029 7030 7045
mp 7027 7028 7046
subst 7023 119 5 6327 7047
mp 7019 1952 7048
intro 7049
gen 7050
mp 122 6294 7051
intro 7052
dne 7053
mp 6997 1952 7054
intro 7055
= 8 230
imp 7057 80
all 7058
imp 7059 80
spec 83 6 1952
subst 7060 0 1 6481 7061
mp 6997 1952 7062
intro 7063
mp 118 7056 7064
intro 7065
dne 7066
intro 7067
gen 7068
intro 7069
gen 7070
mp 7001 7015 7071
mp 133 6992 7072
intro 7073
imp 6820 80
= 6 119
imp 7076 80
all 7077
imp 7078 80
imp 7075 7079
imp 124 7080
all 7081
imp 6825 80
= 0 119
imp 7084 80
all 7085
imp 7086 80
imp 7083 7087
ind 124
mp 6825 1952 6135
intro 7090
dne 7091
intro 7092
mp 7088 7089 7093
= 119 119
spec 7077 1 1952
refl 119
law 7097
mp 7095 7096 7098
intro 7099
intro 7100
intro 7101
gen 7102
mp 7082 7094 7103
mp 125 7074 7104
intro 7105
= 231 108
imp 7107 80
all 7108
imp 7109 80
spec 7108 1 1952
+ 230 5
= 7112 119
= 1 2865
refl 25
law 7115
subst 7114 25 5 1952 7116
subst 6324 5 25 7117 6326
= 7112 1
+ 51 42
s 25
= 1 3151
= 3151 1
+ 42 51
+ 2751 51
= 7125 1
+ 1 6349
+ 5 1256
= 7128 6920
spec 34 1 1952
spec 33 51 7130
spec 7129 17 7131
+ 1 6673
+ 5 6929
= 7134 8
= 94 6563
spec 15 17 1952
spec 7136 51 7137
refl 7133
law 7139
subst 7135 6673 6349 7138 7140
+ 2751 1
= 7142 2844
spec 22 17 6573
spec 7143 51 7144
subst 7126 7133 7127 7141 7145
subst 7126 7127 7120 7132 7146
s 42
= 1 7125
+ 42 0
s 7150
+ 2751 0
s 7152
= 7153 119
add0 42
law 7155
refl 7151
law 7157
subst 7154 7150 42 7156 7158
addS 42 0
law 7160
subst 7126 7151 7148 7159 7161
refl 7124
law 7163
subst 7149 7124 7148 7162 7164
= 3151 119
spec 7136 1 7137
refl 7121
law 7168
subst 7166 25 42 7167 7169
subst 7123 7148 7124 7165 7170
subst 7123 7124 7120 7147 7171
subst 7122 7121 7120 7172 7169
+ 6349 1
+ 1221 5
= 7175 1
+ 51 2865
= 7177 1256
refl 2841
law 7179
subst 7178 25 42 7167 7180
= 6914 6879
spec 6922 17 6923
spec 7182 1 7183
subst 7176 2841 7120 7181 7184
= 7112 13
= 230 1
= 1 6929
= 6929 1
= 6933 119
refl 6679
law 7191
subst 7190 6678 17 6967 7192
addS 17 0
law 7194
subst 7189 6679 108 7193 7195
refl 6673
law 7197
subst 7188 6673 108 7196 7198
subst 7187 6673 6349 7138 7199
refl 109
law 7201
subst 7186 108 6349 7200 7202
subst 7119 7174 7120 7185 7203
subst 7119 7120 7121 7173 7204
subst 7113 25 5 7118 7205
mp 110 7111 7206
intro 7207
mp 7110 1952 7208
intro 7209
gen 7210
mp 88 1952 7211
intro 7212
dne 7213
intro 7214
gen 7215
gen 7216
mp 116 7106 7217
intro 7218
= 2806 93
imp 7220 80
all 7221
imp 7222 80
= 6755 17
spec 7221 8 1952
+ 205 18
= 7226 1
= 1 2822
refl 94
law 7229
subst 7228 94 17 1952 7230
subst 6862 17 94 7231 6868
= 7226 13
= 1 209
= 1 1156
refl 2822
law 7236
subst 7235 2822 93 1952 7237
refl 93
law 7239
subst 7234 93 2822 7238 7240
+ 1 2820
+ 2822 1
+ 1156 5
= 1 7244
= 7244 1
+ 2820 1
+ 2776 5
= 7248 1
+ 5 6588
spec 2846 1 2847
spec 32 209 7251
+ 17 3520
= 7253 25
spec 2856 1 2857
refl 6756
law 7256
subst 7254 6412 6588 7255 7257
spec 2864 1 2870
subst 7249 6756 7250 7258 7259
subst 7249 7250 7242 7252 7260
= 7244 13
refl 7243
law 7263
subst 7262 2822 2820 2896 7264
subst 7246 7247 7242 7261 7265
subst 7245 7243 7242 7266 7264
+ 209 13
+ 205 2742
= 7269 1
+ 1 2822
+ 5 1156
= 7272 8
refl 7271
law 7274
subst 7273 2822 2820 2896 7275
+ 204 8
+ 5 5444
= 7277 7278
all 7279
spec 34 209 1952
spec 7280 1 7281
spec 6760 5 7282
subst 7270 7271 7242 7276 7283
= 7226 2806
spec 6670 1 6671
refl 6755
law 7287
subst 7285 8 13 7286 7288
subst 7227 7268 7242 7284 7289
subst 7227 7242 7243 7267 7290
subst 7233 2822 93 7241 7291
subst 7227 94 17 7232 7292
mp 7224 7225 7293
intro 7294
mp 7223 1952 7295
intro 7296
gen 7297
mp 97 1952 7298
intro 7299
dne 7300
mp 6416 1952 7301
intro 7302
gen 7303
mp 97 1952 7304
intro 7305
dne 7306
intro 7307
intro 7308
gen 7309
gen 7310
gen 7311
mp 107 7219 7312
intro 7313
= 6676 1
spec 87 0 1952
= 6678 1
subst 7317 5 1 1952 6682
mp 7315 7316 7318
intro 7319
intro 7320
gen 7321
gen 7322
mp 92 7314 7323
intro 7324
spec 81 1 1952
spec 3 1 1952
mp 3 7326 7327
intro 7328
gen 7329
mp 84 7325 7330
intro 7331
* 280 5
= 7333 1
* 1 18
* 5 280
= 7336 1
* 1 17
+ 7338 61
+ 6558 6495
= 7340 1
+ 67 61
+ 6593 6495
+ 6593 1
= 7343 7344
spec 63 1 1952
spec 62 5 7346
refl 7342
law 7348
subst 7345 61 56 7347 7349
= 7340 6640
spec 62 17 7346
refl 7339
law 7353
subst 7351 7338 67 7352 7354
subst 7341 7342 74 7350 7355
* 5 94
+ 6558 56
= 7357 7358
spec 70 17 6649
spec 7359 5 7360
subst 7337 7339 74 7356 7361
* 280 1
* 1 280
= 7363 7364
spec 63 18 1952
spec 7365 1 7366
subst 7334 7335 74 7362 7367
gen 7368
gen 7369
gen 7370
mp 78 7332 7371
intro 7372
* 17 6818
+ 66 147
= 7374 7375
imp 69 7376
all 7377
* 5 6518
* 5 0
+ 56 7380
= 7379 7381
ind 69
* 17 6676
= 7384 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 7388 7389
* 17 0
= 1 7391
mul0 5
law 7393
refl 7380
law 7395
subst 7392 7380 0 7394 7396
refl 7387
law 7398
subst 7390 0 7380 7397 7399
= 1 7388
add0 56
law 7402
subst 7401 7387 56 7403 7399
subst 7386 7387 7381 7400 7404
= 7384 67
refl 7379
law 7407
subst 7406 6518 1 6898 7408
subst 7385 56 7381 7405 7409
mp 7382 7383 7410
* 93 6835
= 7412 1
* 17 9
* 93 6833
= 7415 1
+ 65 17
* 93 18
+ 7418 93
= 7419 1
+ 68 17
+ 289 6593
+ 7422 93
= 7423 1
+ 67 17
+ 66 7425
+ 6593 93
+ 289 7427
+ 289 1
= 7428 7429
mulS 17 1
law 7431
subst 6439 147 7425 7432 6329
refl 7426
law 7434
subst 7430 7425 147 7433 7435
+ 7422 1
+ 289 7344
= 7437 7438
* 209 93
+ 7440 5
+ 7441 1
+ 7440 8
= 7442 7443
all 7444
spec 23 66 1952
spec 7445 67 7446
spec 7439 17 7447
subst 7424 7426 7375 7436 7448
= 7419 6563
refl 7417
law 7451
subst 7450 65 68 1952 7452
subst 7420 7421 7375 7449 7453
mulS 17 8
law 7455
subst 7416 7417 7375 7454 7456
= 7412 6322
refl 7374
law 7459
subst 7458 6818 9 6838 7460
subst 7413 7414 7375 7457 7461
intro 7462
gen 7463
mp 7378 7411 7464
gen 7465
gen 7466
mp 72 7373 7467
intro 7468
* 119 5
= 148 7470
imp 62 7471
all 7472
* 1 0
= 7474 48
ind 62
= 7380 1
* 0 5
= 1 7478
spec 49 1 1952
refl 48
law 7481
subst 7479 48 0 7480 7482
mul0 1
law 7484
subst 7477 0 48 7483 7485
mp 7475 7476 7486
= 6537 1
+ 56 5
+ 66 17
= 7490 1
+ 61 5
* 6 17
= 1 7493
spec 59 1 1952
spec 58 5 7495
refl 7470
law 7497
subst 7494 7470 7492 7496 7498
= 7490 42
refl 7489
law 7501
subst 7500 56 61 1952 7502
subst 7491 7492 7470 7499 7503
mulS 5 1
law 7505
subst 7488 7489 7470 7504 7506
intro 7507
gen 7508
mp 7473 7487 7509
gen 7510
mp 64 7469 7511
intro 7512
* 6 119
+ 148 119
= 7514 7515
imp 58 7516
all 7517
* 119 0
+ 7474 0
= 7519 7520
ind 58
* 6 0
= 7523 1
+ 7380 0
= 1 7525
add0 7474
law 7527
refl 7520
law 7529
subst 7526 7520 7474 7528 7530
= 1 7380
refl 7474
law 7533
subst 7532 7474 0 7485 7534
subst 397 7474 7520 7531 7535
mul0 119
law 7537
subst 7524 0 7520 7536 7538
mp 7521 7522 7539
* 108 6
= 7541 1
+ 55 6
* 108 5
+ 7544 108
= 7545 1
+ 57 6
+ 66 5
+ 7548 108
= 7549 1
+ 57 5
s 7551
+ 7548 17
s 7553
= 7554 1
+ 7489 1
s 7556
+ 7490 5
s 7558
= 7559 1
+ 7489 119
+ 7490 6
+ 1 6
= 7562 7563
= 1 6537
refl 148
law 7566
subst 7565 148 7489 7506 7567
refl 7561
law 7569
subst 7564 7489 148 7568 7570
= 1 7562
addS 7489 1
law 7573
subst 7572 7561 7557 7574 7570
subst 7560 7561 7515 7571 7575
= 7554 119
+ 7548 1
+ 7389 5
= 7578 7579
+ 289 5
+ 7581 1
+ 7429 5
= 7582 7583
all 7584
spec 29 56 1952
spec 7585 1 7586
spec 7580 5 7587
refl 7552
law 7589
subst 7577 7551 7556 7588 7590
subst 7555 7557 7515 7576 7591
addS 57 5
law 7593
subst 7550 7552 7515 7592 7594
+ 1 108
= 7545 7596
refl 7543
law 7598
subst 7597 55 57 1952 7599
subst 7546 7547 7515 7595 7600
mulS 6 1
law 7602
subst 7542 7543 7515 7601 7603
intro 7604
gen 7605
mp 7518 7540 7606
gen 7607
mp 60 7513 7608
intro 7609
= 6638 1
+ 7474 1
+ 7380 5
= 7613 1
= 7613 13
refl 7612
law 7616
subst 7615 7474 0 7485 7617
subst 7614 2 1 7327 7618
mulS 1 0
law 7620
subst 7611 7612 1 7619 7621
gen 7622
mp 54 7610 7623
intro 7624
= 6296 0
imp 49 7626
all 7627
* 0 0
= 7629 0
ind 49
mul0 0
law 7632
mp 7630 7631 7633
= 6315 1
+ 48 0
+ 7478 0
= 7637 1
add0 48
law 7639
subst 7638 48 0 1952 7640
mulS 0 1
law 7642
subst 7635 7636 0 7641 7643
intro 7644
gen 7645
mp 7628 7634 7646
mp 50 7625 7647
intro 7648
= 94 25
imp 7650 6450
= 6412 8
imp 7652 6304
all 7653
spec 40 17 1952
spec 7654 5 7655
spec 7651 1 7656
= 2865 1
= 2751 1
spec 14 5 6386
subst 7659 13 8 7660 1952
subst 7658 42 8 7661 7167
mp 36 7657 7662
intro 7663
gen 7664
gen 7665
gen 7666
mp 47 7649 7667
intro 7668
+ 17 119
= 7670 6818
imp 7671 37
imp 38 7672
all 7673
= 6676 6518
imp 7675 85
ind 38
= 17 1
subst 7317 6518 1 6898 1952
= 1 6678
refl 6676
law 7681
subst 7680 6676 5 6682 7682
subst 7678 6676 1 7679 7683
intro 7684
mp 7676 7677 7685
= 7121 9
inj 25 8
law 7688
+ 93 6
= 7690 1
subst 7691 6818 9 6838 1952
= 1 7690
addS 17 1
law 7694
refl 7670
law 7696
subst 7693 7670 7121 7695 7697
subst 7123 7670 9 7692 7698
mp 7687 7689 7699
mp 36 1952 7700
intro 7701
intro 7702
gen 7703
mp 7674 7686 7704
gen 7705
gen 7706
mp 41 7669 7707
intro 7708
+ 93 18
= 7710 1
+ 280 5
= 7712 1
+ 2742 1
+ 17 93
+ 7715 1
+ 17 94
= 7716 7717
spec 2868 17 2869
spec 7718 1 7719
= 7712 13
spec 7136 5 7137
refl 19
law 7723
subst 7721 18 2742 7722 7724
subst 7713 7714 31 7720 7725
= 1 7712
+ 280 1
+ 93 25
= 7728 7729
= 7243 6755
all 7731
spec 23 17 1952
spec 7732 5 7733
spec 7730 1 7734
subst 7727 19 20 7735 7724
subst 7711 19 31 7726 7736
gen 7737
gen 7738
gen 7739
mp 35 7709 7740
intro 7741
+ 17 13
+ 2865 17
= 1 7744
spec 7732 1 7733
spec 2867 5 7746
refl 26
law 7748
subst 7745 26 7743 7747 7749
= 7710 94
refl 20
law 7752
subst 7751 8 13 7286 7753
subst 7711 7743 26 7750 7754
subst 7713 20 26 7755 7735
gen 7756
gen 7757
gen 7758
mp 30 7742 7759
intro 7760
+ 18 119
+ 17 6818
= 7762 7763
imp 21 7764
all 7765
+ 8 0
+ 5 6518
= 7767 7768
ind 21
+ 18 0
= 7771 1
= 18 25
= 1 6676
refl 6518
law 7775
subst 7774 6518 1 6898 7776
refl 8
law 7778
subst 7773 1 6518 7777 7779
add0 8
law 7781
subst 7772 8 7768 7780 7782
mp 7769 7770 7783
+ 280 6
= 7785 1
s 19
s 7712
= 7788 1
s 20
s 7710
= 7791 1
+ 17 9
+ 93 6833
= 7794 94
refl 7793
law 7796
subst 7795 9 6818 6841 7797
= 1 7794
addS 17 8
law 7800
subst 7799 7793 7790 7801 7797
subst 7792 7793 7763 7798 7802
= 7788 119
refl 7787
law 7805
subst 7804 19 20 1952 7806
subst 7789 7790 7763 7803 7807
addS 18 1
law 7809
subst 7786 7787 7763 7808 7810
intro 7811
gen 7812
mp 7766 7784 7813
gen 7814
gen 7815
mp 24 7761 7816
intro 7817
+ 119 5
= 6818 7819
imp 14 7820
all 7821
= 6518 2
ind 14
+ 0 5
= 1 7825
refl 2
law 7827
subst 7826 2 1 7327 7828
subst 7315 1 2 7829 6898
mp 7823 7824 7830
= 6835 1
s 13
+ 6 17
= 1 7834
spec 11 1 1952
spec 10 5 7836
refl 7819
law 7838
subst 7835 7819 7833 7837 7839
= 6833 119
refl 9
law 7842
subst 7841 8 13 1952 7843
subst 6834 7833 7819 7840 7844
subst 7832 9 7819 7845 6838
intro 7846
gen 7847
mp 7822 7831 7848
gen 7849
mp 16 7818 7850
intro 7851
+ 6 119
s 6818
= 7853 7854
imp 10 7855
all 7856
+ 119 0
= 7858 6895
ind 10
+ 6 0
= 7861 1
subst 7076 1 6518 7777 7098
add0 119
law 7864
subst 7862 119 6895 7863 7865
mp 7859 7860 7866
+ 108 6
= 7868 1
s 7
+ 108 5
s 7871
= 7872 1
s 9
s 6833
= 7875 119
refl 7874
law 7877
subst 7876 9 6818 6841 7878
= 7872 119
refl 7870
law 7881
subst 7880 7 9 1952 7882
subst 7873 7874 7854 7879 7883
addS 6 1
law 7885
subst 7869 7870 7854 7884 7886
intro 7887
gen 7888
mp 7857 7867 7889
gen 7890
mp 12 7852 7891
intro 7892
+ 0 119
= 7894 119
imp 3 7895
all 7896
= 181 0
ind 3
add0 0
law 7900
mp 7898 7899 7901
+ 0 6
= 7903 1
s 2
s 7825
= 7906 119
refl 7905
law 7908
subst 7907 2 1 1952 7909
addS 0 1
law 7911
subst 7904 7905 119 7910 7912
intro 7913
gen 7914
mp 7897 7902 7915
mp 4 7893 7916"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6))) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6)))) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n12) + n15) = 0) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n14)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, ((((n13 = ((((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17)) * ((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17))) + (((n15 + n16) * (n15 + n16)) + n15))) → ((((n14 = ((((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21)) * ((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21))) + (((n19 + n20) * (n19 + n20)) + n19))) → (((((n19 * n20) = 0) → ((((((((n15 * n2) + (n16 * n3)) + ((n0 * ((n17 * n4) + (n18 * n5))) + (n1 * ((n18 * n4) + (n17 * n5))))) + n20) = ((((n16 * n2) + (n15 * n3)) + ((n1 * ((n17 * n4) + (n18 * n5))) + (n0 * ((n18 * n4) + (n17 * n5))))) + n19)) → (((((n21 * n22) = 0) → ((((((n15 * n4) + (n16 * n5)) + ((n17 * n2) + (n18 * n3))) + n22) = ((((n16 * n4) + (n15 * n5)) + ((n18 * n2) + (n17 * n3))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((Nat.succ 0) = n6) → ((((0 = n7) → ((((0 = n8) → ((0 = n9) → False)) → False) → False)) → False) → False)) → False)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ n6)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n7 * n8) = 0) → ((((((((n11 * n2) + (n12 * n3)) + ((n0 * ((n13 * n4) + (n14 * n5))) + (n1 * ((n14 * n4) + (n13 * n5))))) + n8) = ((((n12 * n2) + (n11 * n3)) + ((n1 * ((n13 * n4) + (n14 * n5))) + (n0 * ((n14 * n4) + (n13 * n5))))) + n7)) → (((((n9 * n10) = 0) → ((((((n11 * n4) + (n12 * n5)) + ((n13 * n2) + (n14 * n3))) + n10) = ((((n12 * n4) + (n11 * n5)) + ((n14 * n2) + (n13 * n3))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n11 * n12) = 0) → ((((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) → (((((n13 * n14) = 0) → ((((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13)) → False)) → False) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ n6)) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n6) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 = n11) → ((((n8 = n12) → ((((n9 = n13) → ((n10 = n14) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ n6)) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) = 0) → ((((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) → (((((n13 * n14) = 0) → ((((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13)) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∀ n16 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n16) = n2) → False)) → False) → (((∀ n16 : Nat, ((((Nat.succ n5) + n16) = n4) → False)) → False) → (((∀ n16 : Nat, ((((Nat.succ n6) + n16) = n7) → False)) → False) → (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8))) + n18) = (Nat.succ ((Nat.succ n6) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n6) * n17))) + ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8)))) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n18) + n21) = n6) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)) → False)) → False) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, ((((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) → ((((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) → (((((n25 * n26) = 0) → ((((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) → (((((n27 * n28) = 0) → ((((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12))) + n18) = (Nat.succ ((Nat.succ n7) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12)))) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n18) + n21) = n7) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)) → False)) → False) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, ((((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) → ((((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) → (((((n25 * n26) = 0) → ((((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) → (((((n27 * n28) = 0) → ((((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n16 : Nat, ((((Nat.succ (n10 + n15)) + n16) = (n11 + n14)) → False)) → False)))))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n18) = n2) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n5) + n18) = n4) → False)) → False) → ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((n18 * n19) = 0) → (((n20 * n21) = 0) → ((((((n18 * n18) + (n19 * n19)) + ((n1 * ((n20 * n20) + (n21 * n21))) + (n0 * ((n21 * n20) + (n20 * n21))))) + 0) = ((((n19 * n18) + (n18 * n19)) + ((n0 * ((n20 * n20) + (n21 * n21))) + (n1 * ((n21 * n20) + (n20 * n21))))) + (Nat.succ 0))) → (((∀ n22 : Nat, ((((Nat.succ ((Nat.succ 0) + n19)) + n22) = n18) → False)) → False) → ((∀ n22 : Nat, ((((n2 + n3) + n22) = (n18 + n19)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → (((((n7 = 0) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10))) + n20) = (Nat.succ ((Nat.succ n6) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n6) * n19))) + ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10)))) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n20) + n23) = n6) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)) → False)) → False) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, ((((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) → ((((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → (((((n27 * n28) = 0) → ((((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) → (((((n29 * n30) = 0) → ((((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n6 = 0) → (((∀ n18 : Nat, ((((Nat.succ 0) + n18) = n7) → False)) → False) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n24 : Nat, ((((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n7) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n7) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))) → False)) → False) → False)) → False) → ((∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n24) + n27) = n7) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)) → False)) → False) → False)) → False) → ((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((∀ n33 : Nat, (((∀ n34 : Nat, ((((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → ((((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) → (((((n31 * n32) = 0) → ((((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) → (((((n33 * n34) = 0) → ((((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n10 = n18) → ((((n11 = n19) → ((((n12 = n21) → ((n13 = n20) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → (((((n9 = 0) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14))) + n20) = (Nat.succ ((Nat.succ n8) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n8) * n19))) + ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14)))) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n20) + n23) = n8) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)) → False)) → False) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, ((((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) → ((((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → (((((n27 * n28) = 0) → ((((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) → (((((n29 * n30) = 0) → ((((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n8 = 0) → (((∀ n18 : Nat, ((((Nat.succ 0) + n18) = n9) → False)) → False) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n24 : Nat, ((((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n9) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n9) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))) → False)) → False) → False)) → False) → ((∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n24) + n27) = n9) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)) → False)) → False) → False)) → False) → ((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((∀ n33 : Nat, (((∀ n34 : Nat, ((((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → ((((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) → (((((n31 * n32) = 0) → ((((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) → (((((n33 * n34) = 0) → ((((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n14 = n18) → ((((n15 = n19) → ((((n16 = n21) → ((n17 = n20) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → (((∀ n18 : Nat, ((((Nat.succ (n6 + n9)) + n18) = (n7 + n8)) → False)) → False) → (((n7 = 0) → False) → (((n9 = 0) → False) → ((∀ n18 : Nat, ((((Nat.succ (n12 + n17)) + n18) = (n13 + n16)) → False)) → False))))))))))))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n12 : Nat, (((Nat.succ ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6))) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6)))))) ∧ (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n12) + n15) = 0)) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n14)))) → (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, ((n13 = ((((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17)) * ((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17))) + (((n15 + n16) * (n15 + n16)) + n15))) ∧ ((n14 = ((((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21)) * ((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21))) + (((n19 + n20) * (n19 + n20)) + n19))) ∧ (((n19 * n20) = 0) ∧ ((((((n15 * n2) + (n16 * n3)) + ((n0 * ((n17 * n4) + (n18 * n5))) + (n1 * ((n18 * n4) + (n17 * n5))))) + n20) = ((((n16 * n2) + (n15 * n3)) + ((n1 * ((n17 * n4) + (n18 * n5))) + (n0 * ((n18 * n4) + (n17 * n5))))) + n19)) ∧ (((n21 * n22) = 0) ∧ (((((n15 * n4) + (n16 * n5)) + ((n17 * n2) + (n18 * n3))) + n22) = ((((n16 * n4) + (n15 * n5)) + ((n18 * n2) + (n17 * n3))) + n21))))))))))))))))))))))))) → (((Nat.succ 0) = n6) ∧ ((0 = n7) ∧ ((0 = n8) ∧ (0 = n9))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ n6))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22))))))))))))))))))))))))) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) ∧ (((n7 * n8) = 0) ∧ ((((((n11 * n2) + (n12 * n3)) + ((n0 * ((n13 * n4) + (n14 * n5))) + (n1 * ((n14 * n4) + (n13 * n5))))) + n8) = ((((n12 * n2) + (n11 * n3)) + ((n1 * ((n13 * n4) + (n14 * n5))) + (n0 * ((n14 * n4) + (n13 * n5))))) + n7)) ∧ (((n9 * n10) = 0) ∧ (((((n11 * n4) + (n12 * n5)) + ((n13 * n2) + (n14 * n3))) + n10) = ((((n12 * n4) + (n11 * n5)) + ((n14 * n2) + (n13 * n3))) + n9)))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((((n11 * n12) = 0) ∧ ((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) ∧ (((n13 * n14) = 0) ∧ (((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13))))) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ n6))) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)))))))))))))))))))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n6)) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)))))))))))))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((n7 = n11) ∧ ((n8 = n12) ∧ ((n9 = n13) ∧ (n10 = n14))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ n6))) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → (((n11 * n12) = 0) ∧ ((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) ∧ (((n13 * n14) = 0) ∧ (((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13))))))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n16) = n2)) → ((∃ n16 : Nat, (((Nat.succ n5) + n16) = n4)) → ((∃ n16 : Nat, (((Nat.succ n6) + n16) = n7)) → ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n18 : Nat, (((Nat.succ ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8))) + n18) = (Nat.succ ((Nat.succ n6) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n6) * n17))) + ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8)))))) ∧ (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n18) + n21) = n6)) → (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)))) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, ((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) ∧ ((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) ∧ (((n25 * n26) = 0) ∧ ((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) ∧ (((n27 * n28) = 0) ∧ (((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27))))))))))))))))))))))))) → ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n18 : Nat, (((Nat.succ ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12))) + n18) = (Nat.succ ((Nat.succ n7) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12)))))) ∧ (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n18) + n21) = n7)) → (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)))) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, ((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) ∧ ((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) ∧ (((n25 * n26) = 0) ∧ ((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) ∧ (((n27 * n28) = 0) ∧ (((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27))))))))))))))))))))))))) → (∃ n16 : Nat, (((Nat.succ (n10 + n15)) + n16) = (n11 + n14)))))))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n18 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n18) = n2)) ∧ ((∃ n18 : Nat, (((Nat.succ n5) + n18) = n4)) ∧ (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((n18 * n19) = 0) → (((n20 * n21) = 0) → ((((((n18 * n18) + (n19 * n19)) + ((n1 * ((n20 * n20) + (n21 * n21))) + (n0 * ((n21 * n20) + (n20 * n21))))) + 0) = ((((n19 * n18) + (n18 * n19)) + ((n0 * ((n20 * n20) + (n21 * n21))) + (n1 * ((n21 * n20) + (n20 * n21))))) + (Nat.succ 0))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ 0) + n19)) + n22) = n18)) → (∃ n22 : Nat, (((n2 + n3) + n22) = (n18 + n19))))))))))))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((n7 = 0) → (∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n20 : Nat, (((Nat.succ ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10))) + n20) = (Nat.succ ((Nat.succ n6) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n6) * n19))) + ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10)))))) ∧ (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n20) + n23) = n6)) → (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)))) → (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, ((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) ∧ ((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ (((n27 * n28) = 0) ∧ ((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) ∧ (((n29 * n30) = 0) ∧ (((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)))))))))))))))))))))))))) ∧ ((n6 = 0) → ((∃ n18 : Nat, (((Nat.succ 0) + n18) = n7)) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n24 : Nat, (((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n7) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n7) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))))) ∧ (∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n24) + n27) = n7)) → (((∃ n27 : Nat, (((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)))) → (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (∃ n33 : Nat, (∃ n34 : Nat, ((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ ((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) ∧ (((n31 * n32) = 0) ∧ ((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) ∧ (((n33 * n34) = 0) ∧ (((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33))))))))))))))))))))))))) → ((n10 = n18) ∧ ((n11 = n19) ∧ ((n12 = n21) ∧ (n13 = n20)))))))))))) → ((((n9 = 0) → (∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n20 : Nat, (((Nat.succ ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14))) + n20) = (Nat.succ ((Nat.succ n8) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n8) * n19))) + ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14)))))) ∧ (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n20) + n23) = n8)) → (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)))) → (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, ((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) ∧ ((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ (((n27 * n28) = 0) ∧ ((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) ∧ (((n29 * n30) = 0) ∧ (((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)))))))))))))))))))))))))) ∧ ((n8 = 0) → ((∃ n18 : Nat, (((Nat.succ 0) + n18) = n9)) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n24 : Nat, (((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n9) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n9) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))))) ∧ (∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n24) + n27) = n9)) → (((∃ n27 : Nat, (((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)))) → (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (∃ n33 : Nat, (∃ n34 : Nat, ((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ ((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) ∧ (((n31 * n32) = 0) ∧ ((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) ∧ (((n33 * n34) = 0) ∧ (((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33))))))))))))))))))))))))) → ((n14 = n18) ∧ ((n15 = n19) ∧ ((n16 = n21) ∧ (n17 = n20)))))))))))) → ((∃ n18 : Nat, (((Nat.succ (n6 + n9)) + n18) = (n7 + n8))) → (((n7 = 0) → False) → (((n9 = 0) → False) → (∃ n18 : Nat, (((Nat.succ (n12 + n17)) + n18) = (n13 + n16))))))))))))))))))))))))))))))))))) :=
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
