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
  peanis_table% "v n11
v n10
* 0 1
z
= 2 3
v n9
v n8
* 5 6
= 7 3
v n7
v n6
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
v n5
v n4
* 35 36
= 37 3
= 36 3
+ 32 3
* 40 40
+ 41 32
+ 3 3
* 43 43
+ 44 3
+ 42 45
* 46 46
+ 47 42
s 48
v n0
+ 49 50
v n1
* 32 52
s 53
= 51 54
bot
imp 55 56
all 57
imp 58 56
v n2
* 50 54
+ 61 48
= 60 62
imp 63 56
all 64
imp 65 56
imp 66 56
imp 59 67
imp 68 56
+ 10 35
* 70 70
+ 71 10
v n3
+ 36 73
* 74 74
+ 75 36
+ 72 76
* 77 77
+ 78 72
s 79
+ 80 50
s 6
* 82 52
s 83
= 81 84
imp 85 56
all 86
imp 87 56
* 50 84
+ 89 79
= 60 90
imp 91 56
all 92
imp 93 56
imp 94 56
imp 88 95
imp 96 56
s 73
+ 98 50
= 99 0
imp 100 56
all 101
imp 102 56
s 60
+ 104 50
* 98 36
s 106
= 105 107
imp 108 56
all 109
imp 110 56
* 50 107
+ 112 60
= 35 113
imp 114 56
all 115
imp 116 56
imp 117 56
imp 111 118
imp 119 56
s 52
+ 121 50
s 98
* 123 36
s 124
= 122 125
imp 126 56
all 127
imp 128 56
* 50 125
+ 130 52
= 35 131
imp 132 56
all 133
imp 134 56
imp 135 56
imp 129 136
imp 137 56
+ 9 10
* 139 139
+ 140 9
+ 35 36
* 142 142
+ 143 35
+ 141 144
* 145 145
+ 146 141
= 5 147
+ 73 60
* 149 149
+ 150 73
+ 52 50
* 152 152
+ 153 52
+ 151 154
* 155 155
+ 156 151
= 6 157
* 73 60
= 159 3
v n22
* 9 161
v n21
* 10 163
+ 162 164
v n24
v n20
* 35 167
v n19
* 36 169
+ 168 170
* 166 171
v n23
* 36 167
* 35 169
+ 174 175
* 173 176
+ 172 177
+ 165 178
+ 179 60
* 10 161
* 9 163
+ 181 182
* 173 171
* 166 176
+ 184 185
+ 183 186
+ 187 73
= 180 188
* 52 50
= 190 3
* 9 167
* 10 169
+ 192 193
* 35 161
* 36 163
+ 195 196
+ 194 197
+ 198 50
* 10 167
* 9 169
+ 200 201
* 36 161
* 35 163
+ 203 204
+ 202 205
+ 206 52
= 199 207
imp 208 56
imp 191 209
imp 210 56
imp 211 56
imp 189 212
imp 213 56
imp 214 56
imp 160 215
imp 216 56
imp 217 56
imp 158 218
imp 219 56
imp 220 56
imp 148 221
imp 222 56
imp 223 56
all 224
imp 225 56
imp 226 56
all 227
imp 228 56
imp 229 56
all 230
imp 231 56
imp 232 56
all 233
imp 234 56
imp 235 56
all 236
imp 237 56
imp 238 56
all 239
imp 240 56
imp 241 56
all 242
imp 243 56
imp 244 56
all 245
imp 246 56
imp 138 247
imp 120 248
imp 103 249
all 250
all 251
all 252
imp 253 56
imp 97 254
imp 255 56
imp 256 56
imp 69 257
imp 258 56
imp 259 56
all 260
imp 261 56
imp 262 56
all 263
imp 264 56
imp 39 265
= 35 3
+ 32 50
= 268 35
imp 269 56
all 270
imp 271 56
s 0
* 273 52
s 274
= 81 275
imp 276 56
all 277
imp 278 56
* 50 275
+ 280 79
= 60 281
imp 282 56
all 283
imp 284 56
imp 285 56
imp 279 286
imp 287 56
v n14
= 99 289
imp 290 56
all 291
imp 292 56
v n26
* 9 294
v n25
* 10 296
+ 295 297
v n28
* 35 166
* 36 173
+ 300 301
* 299 302
v n27
* 36 166
* 35 173
+ 305 306
* 304 307
+ 303 308
+ 298 309
+ 310 60
* 10 294
* 9 296
+ 312 313
* 304 302
* 299 307
+ 315 316
+ 314 317
+ 318 73
= 311 319
* 9 166
* 10 173
+ 321 322
* 35 294
* 36 296
+ 324 325
+ 323 326
+ 327 50
* 10 166
* 9 173
+ 329 330
* 36 294
* 35 296
+ 332 333
+ 331 334
+ 335 52
= 328 336
imp 337 56
imp 191 338
imp 339 56
imp 340 56
imp 320 341
imp 342 56
imp 343 56
imp 160 344
imp 345 56
imp 346 56
imp 158 347
imp 348 56
imp 349 56
imp 148 350
imp 351 56
imp 352 56
all 353
imp 354 56
imp 355 56
all 356
imp 357 56
imp 358 56
all 359
imp 360 56
imp 361 56
all 362
imp 363 56
imp 364 56
all 365
imp 366 56
imp 367 56
all 368
imp 369 56
imp 370 56
all 371
imp 372 56
imp 373 56
all 374
imp 375 56
imp 138 376
imp 120 377
imp 293 378
all 379
all 380
all 381
imp 382 56
imp 288 383
imp 384 56
imp 385 56
imp 69 386
imp 387 56
imp 388 56
all 389
imp 390 56
imp 391 56
all 392
imp 393 56
= 9 73
= 10 60
= 35 50
= 36 52
imp 398 56
imp 397 399
imp 400 56
imp 401 56
imp 396 402
imp 403 56
imp 404 56
imp 395 405
imp 406 56
imp 394 407
all 408
all 409
all 410
all 411
imp 272 412
imp 267 413
imp 414 56
imp 266 415
imp 416 56
s 5
+ 418 50
= 419 1
imp 420 56
all 421
imp 422 56
s 9
+ 424 50
= 425 6
imp 426 56
all 427
imp 428 56
s 10
+ 430 50
= 431 35
imp 432 56
all 433
imp 434 56
= 105 52
imp 436 56
all 437
imp 438 56
imp 435 439
imp 429 440
imp 423 441
imp 417 442
imp 38 443
imp 34 444
imp 12 445
imp 8 446
imp 4 447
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
all 458
all 459
* 1 5
= 461 3
* 6 9
= 463 3
* 10 35
= 465 3
+ 14 16
* 35 35
+ 17 468
* 5 469
* 35 10
+ 471 465
* 1 472
+ 470 473
+ 467 474
+ 475 3
* 9 6
+ 477 463
* 1 469
* 5 472
+ 479 480
+ 478 481
+ 482 32
= 476 483
+ 32 6
s 485
+ 486 50
= 487 5
imp 488 56
all 489
imp 490 56
= 431 9
imp 492 56
all 493
imp 494 56
* 424 52
s 496
= 81 497
imp 498 56
all 499
imp 500 56
* 50 497
+ 502 79
= 60 503
imp 504 56
all 505
imp 506 56
imp 507 56
imp 501 508
imp 509 56
= 99 1
imp 511 56
all 512
imp 513 56
+ 182 200
v n18
* 36 516
+ 175 517
* 173 518
* 35 516
+ 170 520
* 161 521
+ 519 522
+ 515 523
+ 524 60
+ 164 192
* 161 518
* 173 521
+ 527 528
+ 526 529
+ 530 73
= 525 531
* 10 516
+ 201 533
+ 204 174
+ 534 535
+ 536 50
* 9 516
+ 193 538
+ 196 168
+ 539 540
+ 541 52
= 537 542
imp 543 56
imp 191 544
imp 545 56
imp 546 56
imp 532 547
imp 548 56
imp 549 56
imp 160 550
imp 551 56
imp 552 56
imp 158 553
imp 554 56
imp 555 56
imp 148 556
imp 557 56
imp 558 56
all 559
imp 560 56
imp 561 56
all 562
imp 563 56
imp 564 56
all 565
imp 566 56
imp 567 56
all 568
imp 569 56
imp 570 56
all 571
imp 572 56
imp 573 56
all 574
imp 575 56
imp 576 56
all 577
imp 578 56
imp 579 56
all 580
imp 581 56
imp 138 582
imp 120 583
imp 514 584
all 585
all 586
all 587
imp 588 56
imp 510 589
imp 590 56
imp 591 56
imp 69 592
imp 593 56
imp 594 56
all 595
imp 596 56
imp 597 56
all 598
imp 599 56
= 152 60
imp 601 56
all 602
imp 603 56
imp 600 604
imp 495 605
imp 491 606
imp 484 607
imp 466 608
imp 464 609
imp 462 610
all 611
all 612
all 613
all 614
all 615
all 616
all 617
all 618
all 619
all 620
all 621
v n17
v n16
* 623 624
= 625 3
v n15
* 627 289
= 628 3
v n13
v n12
* 630 631
= 632 3
* 627 627
* 289 289
+ 634 635
* 630 630
* 631 631
+ 637 638
* 624 639
* 631 630
+ 641 632
* 623 642
+ 640 643
+ 636 644
+ 645 3
* 289 627
+ 647 628
* 623 639
* 624 642
+ 649 650
+ 648 651
+ 652 32
= 646 653
+ 32 627
s 655
+ 656 50
= 657 624
imp 658 56
all 659
imp 660 56
s 630
+ 662 50
= 663 289
imp 664 56
all 665
imp 666 56
* 73 73
* 60 60
+ 668 669
* 52 52
* 50 50
+ 671 672
* 167 673
* 50 52
+ 675 190
* 163 676
+ 674 677
+ 670 678
+ 679 3
* 60 73
+ 681 159
* 163 673
* 167 676
+ 683 684
+ 682 685
+ 686 32
= 680 687
+ 32 73
s 689
+ 690 50
= 691 36
imp 692 56
all 693
imp 694 56
+ 167 169
+ 696 50
= 697 74
imp 698 56
all 699
imp 700 56
imp 695 701
imp 688 702
imp 191 703
imp 160 704
all 705
all 706
all 707
all 708
imp 709 56
imp 667 710
imp 711 56
imp 712 56
imp 661 713
imp 714 56
= 1 3
+ 1 5
* 717 717
+ 718 1
+ 6 9
* 720 720
+ 721 6
+ 719 722
* 723 723
+ 724 719
s 725
+ 726 50
s 289
* 728 52
s 729
= 727 730
imp 731 56
all 732
imp 733 56
* 50 730
+ 735 725
= 60 736
imp 737 56
all 738
imp 739 56
imp 740 56
imp 734 741
imp 742 56
= 99 623
imp 744 56
all 745
imp 746 56
* 9 299
* 10 304
+ 748 749
v n30
* 751 326
v n29
* 753 334
+ 752 754
+ 750 755
+ 756 60
* 10 299
* 9 304
+ 758 759
* 753 326
* 751 334
+ 761 762
+ 760 763
+ 764 73
= 757 765
* 35 299
* 36 304
+ 767 768
+ 298 769
+ 770 50
* 36 299
* 35 304
+ 772 773
+ 314 774
+ 775 52
= 771 776
imp 777 56
imp 191 778
imp 779 56
imp 780 56
imp 766 781
imp 782 56
imp 783 56
imp 160 784
imp 785 56
imp 786 56
imp 158 787
imp 788 56
imp 789 56
imp 148 790
imp 791 56
imp 792 56
all 793
imp 794 56
imp 795 56
all 796
imp 797 56
imp 798 56
all 799
imp 800 56
imp 801 56
all 802
imp 803 56
imp 804 56
all 805
imp 806 56
imp 807 56
all 808
imp 809 56
imp 810 56
all 811
imp 812 56
imp 813 56
all 814
imp 815 56
imp 138 816
imp 120 817
imp 747 818
all 819
all 820
all 821
imp 822 56
imp 743 823
imp 824 56
imp 825 56
imp 69 826
imp 827 56
imp 828 56
all 829
imp 830 56
imp 831 56
all 832
imp 833 56
imp 716 834
= 0 3
= 268 0
imp 837 56
all 838
imp 839 56
s 623
* 841 52
s 842
= 81 843
imp 844 56
all 845
imp 846 56
* 50 843
+ 848 79
= 60 849
imp 850 56
all 851
imp 852 56
imp 853 56
imp 847 854
imp 855 56
= 99 167
imp 857 56
all 858
imp 859 56
v n32
* 9 861
v n31
* 10 863
+ 862 864
v n34
* 35 751
* 36 753
+ 867 868
* 866 869
v n33
* 36 751
* 35 753
+ 872 873
* 871 874
+ 870 875
+ 865 876
+ 877 60
* 10 861
* 9 863
+ 879 880
* 871 869
* 866 874
+ 882 883
+ 881 884
+ 885 73
= 878 886
* 9 751
* 10 753
+ 888 889
* 35 861
* 36 863
+ 891 892
+ 890 893
+ 894 50
* 10 751
* 9 753
+ 896 897
* 36 861
* 35 863
+ 899 900
+ 898 901
+ 902 52
= 895 903
imp 904 56
imp 191 905
imp 906 56
imp 907 56
imp 887 908
imp 909 56
imp 910 56
imp 160 911
imp 912 56
imp 913 56
imp 158 914
imp 915 56
imp 916 56
imp 148 917
imp 918 56
imp 919 56
all 920
imp 921 56
imp 922 56
all 923
imp 924 56
imp 925 56
all 926
imp 927 56
imp 928 56
all 929
imp 930 56
imp 931 56
all 932
imp 933 56
imp 934 56
all 935
imp 936 56
imp 937 56
all 938
imp 939 56
imp 940 56
all 941
imp 942 56
imp 138 943
imp 120 944
imp 860 945
all 946
all 947
all 948
imp 949 56
imp 856 950
imp 951 56
imp 952 56
imp 69 953
imp 954 56
imp 955 56
all 956
imp 957 56
imp 958 56
all 959
imp 960 56
= 0 73
= 1 60
= 5 50
= 6 52
imp 965 56
imp 964 966
imp 967 56
imp 968 56
imp 963 969
imp 970 56
imp 971 56
imp 962 972
imp 973 56
imp 961 974
all 975
all 976
all 977
all 978
imp 840 979
imp 836 980
imp 981 56
imp 835 982
imp 983 56
= 6 3
s 631
* 986 52
s 987
= 81 988
imp 989 56
all 990
imp 991 56
* 50 988
+ 993 79
= 60 994
imp 995 56
all 996
imp 997 56
imp 998 56
imp 992 999
imp 1000 56
= 99 627
imp 1002 56
all 1003
imp 1004 56
imp 1005 818
all 1006
all 1007
all 1008
imp 1009 56
imp 1001 1010
imp 1011 56
imp 1012 56
imp 69 1013
imp 1014 56
imp 1015 56
all 1016
imp 1017 56
imp 1018 56
all 1019
imp 1020 56
imp 985 1021
= 5 3
= 268 5
imp 1024 56
all 1025
imp 1026 56
s 627
* 1028 52
s 1029
= 81 1030
imp 1031 56
all 1032
imp 1033 56
* 50 1030
+ 1035 79
= 60 1036
imp 1037 56
all 1038
imp 1039 56
imp 1040 56
imp 1034 1041
imp 1042 56
= 99 516
imp 1044 56
all 1045
imp 1046 56
imp 1047 945
all 1048
all 1049
all 1050
imp 1051 56
imp 1043 1052
imp 1053 56
imp 1054 56
imp 69 1055
imp 1056 56
imp 1057 56
all 1058
imp 1059 56
imp 1060 56
all 1061
imp 1062 56
imp 1063 407
all 1064
all 1065
all 1066
all 1067
imp 1027 1068
imp 1023 1069
imp 1070 56
imp 1022 1071
imp 1072 56
+ 631 5
s 1074
+ 1075 50
+ 0 1
= 1076 1077
imp 1078 56
all 1079
imp 1080 56
imp 716 56
+ 10 52
s 1083
+ 1084 50
+ 35 60
= 1085 1086
imp 1087 56
all 1088
imp 1089 56
imp 985 1090
imp 1082 1091
imp 1081 1092
imp 1073 1093
imp 984 1094
imp 8 1095
imp 4 1096
imp 715 1097
imp 654 1098
imp 633 1099
imp 629 1100
imp 626 1101
all 1102
all 1103
all 1104
all 1105
all 1106
all 1107
all 1108
all 1109
all 1110
all 1111
all 1112
all 1113
all 1114
all 1115
all 1116
all 1117
all 1118
all 1119
imp 622 1120
imp 460 1121"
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
v n4
+ 108 1
= 109 93
imp 110 80
all 111
imp 112 80
+ 108 17
+ 114 1
+ 93 5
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
s 17
+ 127 1
= 128 6
imp 129 80
all 130
imp 131 80
imp 89 132
all 133
all 134
= 1 0
imp 136 80
s 1
= 5 138
imp 139 80
all 140
imp 141 80
imp 137 142
all 143
imp 89 80
= 8 17
imp 146 80
all 147
imp 148 80
imp 145 149
all 150
all 151
imp 85 80
= 128 5
imp 154 80
all 155
imp 156 80
imp 153 157
imp 89 158
all 159
all 160
= 8 0
imp 162 136
all 163
all 164
* 17 138
* 5 138
= 166 167
imp 168 37
imp 98 169
all 170
all 171
all 172
all 169
all 174
all 175
+ 51 5
s 177
+ 178 1
= 179 17
imp 180 80
all 181
imp 182 80
= 7 17
imp 184 80
all 185
imp 186 80
imp 183 187
all 188
all 189
= 56 0
= 5 0
imp 137 192
imp 191 193
all 194
all 195
v n10
v n9
* 197 198
= 199 0
v n8
v n7
* 201 202
= 203 0
v n6
v n5
* 205 206
= 207 0
* 201 201
* 202 202
+ 209 210
* 205 205
* 206 206
+ 212 213
* 198 214
* 206 205
+ 216 207
* 197 217
+ 215 218
+ 211 219
+ 220 0
* 202 201
+ 222 203
* 197 214
* 198 217
+ 224 225
+ 223 226
+ 227 51
= 221 228
+ 51 201
s 230
+ 231 1
= 232 198
imp 233 80
all 234
imp 235 80
s 205
+ 237 1
= 238 202
imp 239 80
all 240
imp 241 80
+ 51 0
* 243 243
+ 244 51
+ 0 0
* 246 246
+ 247 0
+ 245 248
* 249 249
+ 250 245
s 251
+ 252 1
* 51 5
s 254
= 253 255
imp 256 80
all 257
imp 258 80
* 1 255
+ 260 251
= 17 261
imp 262 80
all 263
imp 264 80
imp 265 80
imp 259 266
imp 267 80
+ 205 206
* 269 269
+ 270 205
+ 108 93
* 272 272
+ 273 108
+ 271 274
* 275 275
+ 276 271
s 277
+ 278 1
s 202
* 280 5
s 281
= 279 282
imp 283 80
all 284
imp 285 80
* 1 282
+ 287 277
= 17 288
imp 289 80
all 290
imp 291 80
imp 292 80
imp 286 293
imp 294 80
s 93
+ 296 1
= 297 197
imp 298 80
all 299
imp 300 80
* 296 108
s 302
= 128 303
imp 304 80
all 305
imp 306 80
* 1 303
+ 308 17
= 206 309
imp 310 80
all 311
imp 312 80
imp 313 80
imp 307 314
imp 315 80
s 296
* 317 108
s 318
= 7 319
imp 320 80
all 321
imp 322 80
* 1 319
+ 324 5
= 206 325
imp 326 80
all 327
imp 328 80
imp 329 80
imp 323 330
imp 331 80
+ 202 205
* 333 333
+ 334 202
+ 206 108
* 336 336
+ 337 206
+ 335 338
* 339 339
+ 340 335
= 198 341
+ 93 17
* 343 343
+ 344 93
* 8 8
+ 346 5
+ 345 347
* 348 348
+ 349 345
= 201 350
* 93 17
= 352 0
v n21
* 202 354
v n20
* 205 356
+ 355 357
v n23
v n19
* 206 360
v n18
* 108 362
+ 361 363
* 359 364
v n22
* 108 360
* 206 362
+ 367 368
* 366 369
+ 365 370
+ 358 371
+ 372 17
* 205 354
* 202 356
+ 374 375
* 366 364
* 359 369
+ 377 378
+ 376 379
+ 380 93
= 373 381
* 202 360
* 205 362
+ 383 384
* 206 354
* 108 356
+ 386 387
+ 385 388
+ 389 1
* 205 360
* 202 362
+ 391 392
* 108 354
* 206 356
+ 394 395
+ 393 396
+ 397 5
= 390 398
imp 399 80
imp 191 400
imp 401 80
imp 402 80
imp 382 403
imp 404 80
imp 405 80
imp 353 406
imp 407 80
imp 408 80
imp 351 409
imp 410 80
imp 411 80
imp 342 412
imp 413 80
imp 414 80
all 415
imp 416 80
imp 417 80
all 418
imp 419 80
imp 420 80
all 421
imp 422 80
imp 423 80
all 424
imp 425 80
imp 426 80
all 427
imp 428 80
imp 429 80
all 430
imp 431 80
imp 432 80
all 433
imp 434 80
imp 435 80
all 436
imp 437 80
imp 332 438
imp 316 439
imp 301 440
all 441
all 442
all 443
imp 444 80
imp 295 445
imp 446 80
imp 447 80
imp 268 448
imp 449 80
imp 450 80
all 451
imp 452 80
imp 453 80
all 454
imp 455 80
imp 456 149
imp 242 457
imp 236 458
imp 229 459
imp 208 460
imp 204 461
imp 200 462
all 463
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
imp 474 474
s 108
+ 476 1
= 477 93
imp 478 80
all 479
imp 480 80
s 114
+ 482 1
= 483 116
imp 484 80
all 485
imp 486 80
imp 89 487
imp 481 488
all 489
all 490
all 491
all 492
v n11
* 494 197
= 495 0
* 198 201
= 497 0
* 202 205
= 499 0
* 198 198
+ 501 209
+ 210 212
* 197 503
* 205 202
+ 505 499
* 494 506
+ 504 507
+ 502 508
+ 509 0
* 201 198
+ 511 497
* 494 503
* 197 506
+ 513 514
+ 512 515
+ 516 51
= 510 517
* 206 108
= 519 0
= 108 0
s 201
* 522 5
s 523
= 279 524
imp 525 80
all 526
imp 527 80
* 1 524
+ 529 277
= 17 530
imp 531 80
all 532
imp 533 80
imp 534 80
imp 528 535
imp 536 80
= 297 494
imp 538 80
all 539
imp 540 80
* 202 366
+ 542 374
v n24
+ 395 367
* 544 545
+ 387 361
* 359 547
+ 546 548
+ 543 549
+ 550 17
* 205 366
+ 552 355
* 359 545
* 544 547
+ 554 555
+ 553 556
+ 557 93
= 551 558
+ 375 391
* 206 366
+ 561 394
+ 560 562
+ 563 1
+ 357 383
* 108 366
+ 566 386
+ 565 567
+ 568 5
= 564 569
imp 570 80
imp 191 571
imp 572 80
imp 573 80
imp 559 574
imp 575 80
imp 576 80
imp 353 577
imp 578 80
imp 579 80
imp 351 580
imp 581 80
imp 582 80
imp 342 583
imp 584 80
imp 585 80
all 586
imp 587 80
imp 588 80
all 589
imp 590 80
imp 591 80
all 592
imp 593 80
imp 594 80
all 595
imp 596 80
imp 597 80
all 598
imp 599 80
imp 600 80
all 601
imp 602 80
imp 603 80
all 604
imp 605 80
imp 606 80
all 607
imp 608 80
imp 332 609
imp 316 610
imp 541 611
all 612
all 613
all 614
imp 615 80
imp 537 616
imp 617 80
imp 618 80
imp 268 619
imp 620 80
imp 621 80
all 622
imp 623 80
imp 624 80
all 625
imp 626 80
imp 521 627
= 206 0
+ 51 1
= 630 206
imp 631 80
all 632
imp 633 80
s 494
* 635 5
s 636
= 279 637
imp 638 80
all 639
imp 640 80
* 1 637
+ 642 277
= 17 643
imp 644 80
all 645
imp 646 80
imp 647 80
imp 641 648
imp 649 80
v n14
= 297 651
imp 652 80
all 653
imp 654 80
v n26
* 202 656
v n25
* 205 658
+ 657 659
v n28
* 206 544
* 108 359
+ 662 663
* 661 664
v n27
* 108 544
* 206 359
+ 667 668
* 666 669
+ 665 670
+ 660 671
+ 672 17
* 205 656
* 202 658
+ 674 675
* 666 664
* 661 669
+ 677 678
+ 676 679
+ 680 93
= 673 681
* 202 544
* 205 359
+ 683 684
* 206 656
* 108 658
+ 686 687
+ 685 688
+ 689 1
* 205 544
* 202 359
+ 691 692
* 108 656
* 206 658
+ 694 695
+ 693 696
+ 697 5
= 690 698
imp 699 80
imp 191 700
imp 701 80
imp 702 80
imp 682 703
imp 704 80
imp 705 80
imp 353 706
imp 707 80
imp 708 80
imp 351 709
imp 710 80
imp 711 80
imp 342 712
imp 713 80
imp 714 80
all 715
imp 716 80
imp 717 80
all 718
imp 719 80
imp 720 80
all 721
imp 722 80
imp 723 80
all 724
imp 725 80
imp 726 80
all 727
imp 728 80
imp 729 80
all 730
imp 731 80
imp 732 80
all 733
imp 734 80
imp 735 80
all 736
imp 737 80
imp 332 738
imp 316 739
imp 655 740
all 741
all 742
all 743
imp 744 80
imp 650 745
imp 746 80
imp 747 80
imp 268 748
imp 749 80
imp 750 80
all 751
imp 752 80
imp 753 80
all 754
imp 755 80
= 202 93
= 205 17
= 206 1
= 108 5
imp 760 80
imp 759 761
imp 762 80
imp 763 80
imp 758 764
imp 765 80
imp 766 80
imp 757 767
imp 768 80
imp 756 769
all 770
all 771
all 772
all 773
imp 634 774
imp 629 775
imp 776 80
imp 628 777
imp 778 80
s 198
+ 780 1
= 781 197
imp 782 80
all 783
imp 784 80
+ 280 1
= 786 201
imp 787 80
all 788
imp 789 80
= 238 206
imp 791 80
all 792
imp 793 80
imp 794 157
imp 790 795
imp 785 796
imp 779 797
imp 520 798
imp 518 799
imp 500 800
imp 498 801
imp 496 802
all 803
all 804
all 805
all 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
all 814
imp 815 815
v n15
+ 51 817
s 818
+ 819 1
v n16
= 820 821
imp 822 80
all 823
imp 824 80
v n13
s 826
+ 827 1
= 828 651
imp 829 80
all 830
imp 831 80
* 93 93
* 17 17
+ 833 834
* 5 5
* 1 1
+ 836 837
* 356 838
+ 61 56
* 354 840
+ 839 841
+ 835 842
+ 843 0
* 17 93
+ 845 352
* 354 838
* 356 840
+ 847 848
+ 846 849
+ 850 51
= 844 851
+ 51 93
s 853
+ 854 1
= 855 108
imp 856 80
all 857
imp 858 80
+ 356 360
+ 860 1
= 861 272
imp 862 80
all 863
imp 864 80
imp 859 865
imp 852 866
imp 191 867
imp 353 868
all 869
all 870
all 871
all 872
imp 873 80
imp 832 874
imp 875 80
imp 876 80
imp 825 877
imp 878 80
s 817
+ 880 1
= 881 821
imp 882 80
all 883
imp 884 80
= 494 0
v n12
s 887
+ 888 1
= 889 494
imp 890 80
all 891
imp 892 80
* 888 5
s 894
= 279 895
imp 896 80
all 897
imp 898 80
* 1 895
+ 900 277
= 17 901
imp 902 80
all 903
imp 904 80
imp 905 80
imp 899 906
imp 907 80
= 297 817
imp 909 80
all 910
imp 911 80
* 202 661
* 205 666
+ 913 914
v n30
* 916 688
v n29
* 918 696
+ 917 919
+ 915 920
+ 921 17
* 205 661
* 202 666
+ 923 924
* 918 688
* 916 696
+ 926 927
+ 925 928
+ 929 93
= 922 930
* 206 661
* 108 666
+ 932 933
+ 660 934
+ 935 1
* 108 661
* 206 666
+ 937 938
+ 676 939
+ 940 5
= 936 941
imp 942 80
imp 191 943
imp 944 80
imp 945 80
imp 931 946
imp 947 80
imp 948 80
imp 353 949
imp 950 80
imp 951 80
imp 351 952
imp 953 80
imp 954 80
imp 342 955
imp 956 80
imp 957 80
all 958
imp 959 80
imp 960 80
all 961
imp 962 80
imp 963 80
all 964
imp 965 80
imp 966 80
all 967
imp 968 80
imp 969 80
all 970
imp 971 80
imp 972 80
all 973
imp 974 80
imp 975 80
all 976
imp 977 80
imp 978 80
all 979
imp 980 80
imp 332 981
imp 316 982
imp 912 983
all 984
all 985
all 986
imp 987 80
imp 908 988
imp 989 80
imp 990 80
imp 268 991
imp 992 80
imp 993 80
all 994
imp 995 80
imp 996 80
all 997
imp 998 80
= 786 205
imp 1000 80
all 1001
imp 1002 80
+ 202 17
s 1004
+ 1005 1
+ 205 5
= 1006 1007
imp 1008 80
all 1009
imp 1010 80
imp 89 1011
imp 1003 1012
+ 522 1
= 1014 202
imp 1015 80
all 1016
imp 1017 80
+ 201 17
s 1019
+ 1020 1
+ 202 5
= 1021 1022
imp 1023 80
all 1024
imp 1025 80
imp 89 1026
imp 1018 1027
all 1028
= 781 93
imp 1030 80
all 1031
imp 1032 80
+ 198 17
s 1034
+ 1035 1
= 1036 116
imp 1037 80
all 1038
imp 1039 80
imp 89 1040
imp 1033 1041
all 1042
all 1043
hyp
spec 492 206 1045
spec 1044 108 1046
spec 1029 1 1047
spec 1013 5 1048
= 197 0
+ 197 198
* 1051 1051
+ 1052 197
+ 201 202
* 1054 1054
+ 1055 201
+ 1053 1056
* 1057 1057
+ 1058 1053
s 1059
+ 1060 1
s 651
* 1062 5
s 1063
= 1061 1064
imp 1065 80
all 1066
imp 1067 80
* 1 1064
+ 1069 1059
= 17 1070
imp 1071 80
all 1072
imp 1073 80
imp 1074 80
imp 1068 1075
imp 1076 80
v n17
= 297 1078
imp 1079 80
all 1080
imp 1081 80
imp 1082 983
all 1083
all 1084
all 1085
imp 1086 80
imp 1077 1087
imp 1088 80
imp 1089 80
imp 268 1090
imp 1091 80
imp 1092 80
all 1093
imp 1094 80
imp 1095 80
all 1096
imp 1097 80
imp 1050 1098
= 630 494
imp 1100 80
all 1101
imp 1102 80
s 1078
* 1104 5
s 1105
= 279 1106
imp 1107 80
all 1108
imp 1109 80
* 1 1106
+ 1111 277
= 17 1112
imp 1113 80
all 1114
imp 1115 80
imp 1116 80
imp 1110 1117
imp 1118 80
= 297 356
imp 1120 80
all 1121
imp 1122 80
v n32
* 202 1124
v n31
* 205 1126
+ 1125 1127
v n34
* 206 916
* 108 918
+ 1130 1131
* 1129 1132
v n33
* 108 916
* 206 918
+ 1135 1136
* 1134 1137
+ 1133 1138
+ 1128 1139
+ 1140 17
* 205 1124
* 202 1126
+ 1142 1143
* 1134 1132
* 1129 1137
+ 1145 1146
+ 1144 1147
+ 1148 93
= 1141 1149
* 202 916
* 205 918
+ 1151 1152
* 206 1124
* 108 1126
+ 1154 1155
+ 1153 1156
+ 1157 1
* 205 916
* 202 918
+ 1159 1160
* 108 1124
* 206 1126
+ 1162 1163
+ 1161 1164
+ 1165 5
= 1158 1166
imp 1167 80
imp 191 1168
imp 1169 80
imp 1170 80
imp 1150 1171
imp 1172 80
imp 1173 80
imp 353 1174
imp 1175 80
imp 1176 80
imp 351 1177
imp 1178 80
imp 1179 80
imp 342 1180
imp 1181 80
imp 1182 80
all 1183
imp 1184 80
imp 1185 80
all 1186
imp 1187 80
imp 1188 80
all 1189
imp 1190 80
imp 1191 80
all 1192
imp 1193 80
imp 1194 80
all 1195
imp 1196 80
imp 1197 80
all 1198
imp 1199 80
imp 1200 80
all 1201
imp 1202 80
imp 1203 80
all 1204
imp 1205 80
imp 332 1206
imp 316 1207
imp 1123 1208
all 1209
all 1210
all 1211
imp 1212 80
imp 1119 1213
imp 1214 80
imp 1215 80
imp 268 1216
imp 1217 80
imp 1218 80
all 1219
imp 1220 80
imp 1221 80
all 1222
imp 1223 80
= 494 93
= 197 17
= 198 1
= 201 5
imp 1228 80
imp 1227 1229
imp 1230 80
imp 1231 80
imp 1226 1232
imp 1233 80
imp 1234 80
imp 1225 1235
imp 1236 80
imp 1224 1237
all 1238
all 1239
all 1240
all 1241
imp 1103 1242
imp 886 1243
imp 1244 80
imp 1099 1245
imp 1246 80
* 817 817
* 651 651
+ 1248 1249
* 826 826
* 887 887
+ 1251 1252
* 821 1253
* 887 826
* 826 887
+ 1255 1256
* 1078 1257
+ 1254 1258
+ 1250 1259
+ 1260 0
* 651 817
* 817 651
+ 1262 1263
* 1078 1253
* 821 1257
+ 1265 1266
+ 1264 1267
+ 1268 51
= 1261 1269
= 1256 0
= 1263 0
* 1078 821
= 1273 0
* 362 1078
= 1275 0
* 821 817
= 1277 0
* 651 826
= 1279 0
* 821 821
+ 1281 1248
+ 1249 1251
* 1078 1283
* 826 651
+ 1285 1279
* 362 1286
+ 1284 1287
+ 1282 1288
+ 1289 0
* 817 821
+ 1291 1277
* 362 1283
* 1078 1286
+ 1293 1294
+ 1292 1295
+ 1296 51
= 1290 1297
* 887 494
= 1299 0
+ 494 197
* 1301 1301
+ 1302 494
+ 198 93
* 1304 1304
+ 1305 198
+ 1303 1306
* 1307 1307
+ 1308 1303
s 1309
+ 1310 1
* 880 5
s 1312
= 1311 1313
imp 1314 80
all 1315
imp 1316 80
* 1 1313
+ 1318 1309
= 17 1319
imp 1320 80
all 1321
imp 1322 80
imp 1323 80
imp 1317 1324
imp 1325 80
= 297 362
imp 1327 80
all 1328
imp 1329 80
+ 1160 923
+ 938 694
* 1126 1332
+ 933 686
* 916 1334
+ 1333 1335
+ 1331 1336
+ 1337 17
+ 1152 913
* 916 1332
* 1126 1334
+ 1340 1341
+ 1339 1342
+ 1343 93
= 1338 1344
+ 924 674
+ 1136 937
+ 1346 1347
+ 1348 1
+ 914 657
+ 1131 932
+ 1350 1351
+ 1352 5
= 1349 1353
imp 1354 80
imp 191 1355
imp 1356 80
imp 1357 80
imp 1345 1358
imp 1359 80
imp 1360 80
imp 353 1361
imp 1362 80
imp 1363 80
imp 351 1364
imp 1365 80
imp 1366 80
imp 342 1367
imp 1368 80
imp 1369 80
all 1370
imp 1371 80
imp 1372 80
all 1373
imp 1374 80
imp 1375 80
all 1376
imp 1377 80
imp 1378 80
all 1379
imp 1380 80
imp 1381 80
all 1382
imp 1383 80
imp 1384 80
all 1385
imp 1386 80
imp 1387 80
all 1388
imp 1389 80
imp 1390 80
all 1391
imp 1392 80
imp 332 1393
imp 316 1394
imp 1330 1395
all 1396
all 1397
all 1398
imp 1399 80
imp 1326 1400
imp 1401 80
imp 1402 80
imp 268 1403
imp 1404 80
imp 1405 80
all 1406
imp 1407 80
imp 1408 80
all 1409
imp 1410 80
imp 886 1411
= 887 0
= 630 887
imp 1414 80
all 1415
imp 1416 80
s 362
* 1418 5
s 1419
= 279 1420
imp 1421 80
all 1422
imp 1423 80
* 1 1420
+ 1425 277
= 17 1426
imp 1427 80
all 1428
imp 1429 80
imp 1430 80
imp 1424 1431
imp 1432 80
= 297 354
imp 1434 80
all 1435
imp 1436 80
* 202 1134
+ 1438 1142
v n35
+ 1163 1135
* 1440 1441
+ 1155 1130
* 1129 1443
+ 1442 1444
+ 1439 1445
+ 1446 17
* 205 1134
+ 1448 1125
* 1129 1441
* 1440 1443
+ 1450 1451
+ 1449 1452
+ 1453 93
= 1447 1454
+ 1143 1159
* 206 1134
+ 1457 1162
+ 1456 1458
+ 1459 1
+ 1127 1151
* 108 1134
+ 1462 1154
+ 1461 1463
+ 1464 5
= 1460 1465
imp 1466 80
imp 191 1467
imp 1468 80
imp 1469 80
imp 1455 1470
imp 1471 80
imp 1472 80
imp 353 1473
imp 1474 80
imp 1475 80
imp 351 1476
imp 1477 80
imp 1478 80
imp 342 1479
imp 1480 80
imp 1481 80
all 1482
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
imp 1502 80
all 1503
imp 1504 80
imp 332 1505
imp 316 1506
imp 1437 1507
all 1508
all 1509
all 1510
imp 1511 80
imp 1433 1512
imp 1513 80
imp 1514 80
imp 268 1515
imp 1516 80
imp 1517 80
all 1518
imp 1519 80
imp 1520 80
all 1521
imp 1522 80
= 887 93
= 494 17
= 197 1
imp 1526 761
imp 1527 80
imp 1528 80
imp 1525 1529
imp 1530 80
imp 1531 80
imp 1524 1532
imp 1533 80
imp 1523 1534
all 1535
all 1536
all 1537
all 1538
imp 1417 1539
imp 1413 1540
imp 1541 80
imp 1412 1542
imp 1543 80
s 821
+ 1545 1
= 1546 1078
imp 1547 80
all 1548
imp 1549 80
+ 1062 1
= 1551 817
imp 1552 80
all 1553
imp 1554 80
= 828 887
imp 1556 80
all 1557
imp 1558 80
= 786 5
imp 1560 80
all 1561
imp 1562 80
imp 1559 1563
imp 1555 1564
imp 1550 1565
imp 1544 1566
imp 1300 1567
imp 1298 1568
imp 1280 1569
imp 1278 1570
imp 1276 1571
* 360 362
= 1573 0
* 1078 1078
+ 1575 1281
* 362 1250
* 360 1264
+ 1577 1578
+ 1576 1579
+ 1580 0
* 821 1078
+ 1582 1273
* 360 1250
* 362 1264
+ 1584 1585
+ 1583 1586
+ 1587 51
= 1581 1588
+ 887 494
* 1590 1590
+ 1591 887
+ 1592 274
* 1593 1593
+ 1594 1592
s 1595
+ 1596 1
* 1545 5
s 1598
= 1597 1599
imp 1600 80
all 1601
imp 1602 80
* 1 1599
+ 1604 1595
= 17 1605
imp 1606 80
all 1607
imp 1608 80
imp 1609 80
imp 1603 1610
imp 1611 80
= 297 360
imp 1613 80
all 1614
imp 1615 80
* 1124 934
* 1126 939
+ 1617 1618
+ 1153 1619
+ 1620 17
* 1126 934
* 1124 939
+ 1622 1623
+ 1161 1624
+ 1625 93
= 1621 1626
+ 915 1132
+ 1628 1
+ 925 1137
+ 1630 5
= 1629 1631
imp 1632 80
imp 191 1633
imp 1634 80
imp 1635 80
imp 1627 1636
imp 1637 80
imp 1638 80
imp 353 1639
imp 1640 80
imp 1641 80
imp 351 1642
imp 1643 80
imp 1644 80
imp 342 1645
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
imp 1665 80
all 1666
imp 1667 80
imp 1668 80
all 1669
imp 1670 80
imp 332 1671
imp 316 1672
imp 1616 1673
all 1674
all 1675
all 1676
imp 1677 80
imp 1612 1678
imp 1679 80
imp 1680 80
imp 268 1681
imp 1682 80
imp 1683 80
all 1684
imp 1685 80
imp 1686 80
all 1687
imp 1688 80
imp 1413 1689
= 826 0
= 630 826
imp 1692 80
all 1693
imp 1694 80
s 360
* 1696 5
s 1697
= 279 1698
imp 1699 80
all 1700
imp 1701 80
* 1 1698
+ 1703 277
= 17 1704
imp 1705 80
all 1706
imp 1707 80
imp 1708 80
imp 1702 1709
imp 1710 80
= 297 366
imp 1712 80
all 1713
imp 1714 80
* 202 1129
+ 1716 1448
v n36
* 1718 1156
* 1440 1164
+ 1719 1720
+ 1717 1721
+ 1722 17
* 205 1129
+ 1724 1438
* 1440 1156
* 1718 1164
+ 1726 1727
+ 1725 1728
+ 1729 93
= 1723 1730
* 206 1129
+ 1732 1462
+ 1128 1733
+ 1734 1
* 108 1129
+ 1736 1457
+ 1144 1737
+ 1738 5
= 1735 1739
imp 1740 80
imp 191 1741
imp 1742 80
imp 1743 80
imp 1731 1744
imp 1745 80
imp 1746 80
imp 353 1747
imp 1748 80
imp 1749 80
imp 351 1750
imp 1751 80
imp 1752 80
imp 342 1753
imp 1754 80
imp 1755 80
all 1756
imp 1757 80
imp 1758 80
all 1759
imp 1760 80
imp 1761 80
all 1762
imp 1763 80
imp 1764 80
all 1765
imp 1766 80
imp 1767 80
all 1768
imp 1769 80
imp 1770 80
all 1771
imp 1772 80
imp 1773 80
all 1774
imp 1775 80
imp 1776 80
all 1777
imp 1778 80
imp 332 1779
imp 316 1780
imp 1715 1781
all 1782
all 1783
all 1784
imp 1785 80
imp 1711 1786
imp 1787 80
imp 1788 80
imp 268 1789
imp 1790 80
imp 1791 80
all 1792
imp 1793 80
imp 1794 80
all 1795
imp 1796 80
= 826 93
= 887 17
imp 1799 764
imp 1800 80
imp 1801 80
imp 1798 1802
imp 1803 80
imp 1797 1804
all 1805
all 1806
all 1807
all 1808
imp 1695 1809
imp 1691 1810
imp 1811 80
imp 1690 1812
imp 1813 80
+ 1104 1
= 1815 362
imp 1816 80
all 1817
imp 1818 80
= 1551 826
imp 1820 80
all 1821
imp 1822 80
imp 1823 157
imp 885 1824
imp 1819 1825
imp 1814 1826
imp 1271 1827
imp 1589 1828
imp 1272 1829
imp 1274 1830
imp 1574 1831
all 1832
* 356 360
= 1834 0
* 362 362
+ 1836 1575
* 360 1282
* 356 1292
+ 1838 1839
+ 1837 1840
+ 1841 0
* 1078 362
+ 1843 1275
* 356 1282
* 360 1292
+ 1845 1846
+ 1844 1847
+ 1848 51
= 1842 1849
+ 826 206
* 1851 1851
+ 1852 826
+ 1853 274
* 1854 1854
+ 1855 1853
s 1856
+ 1857 1
= 1858 1106
imp 1859 80
all 1860
imp 1861 80
+ 1111 1856
= 17 1863
imp 1864 80
all 1865
imp 1866 80
imp 1867 80
imp 1862 1868
imp 1869 80
* 1134 1347
* 1124 1351
+ 1871 1872
+ 1456 1873
+ 1874 17
* 1124 1347
* 1134 1351
+ 1876 1877
+ 1461 1878
+ 1879 93
= 1875 1880
+ 1331 1441
+ 1882 1
+ 1339 1443
+ 1884 5
= 1883 1885
imp 1886 80
imp 191 1887
imp 1888 80
imp 1889 80
imp 1881 1890
imp 1891 80
imp 1892 80
imp 353 1893
imp 1894 80
imp 1895 80
imp 351 1896
imp 1897 80
imp 1898 80
imp 342 1899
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
imp 1916 80
all 1917
imp 1918 80
imp 1919 80
all 1920
imp 1921 80
imp 1922 80
all 1923
imp 1924 80
imp 332 1925
imp 316 1926
imp 1123 1927
all 1928
all 1929
all 1930
imp 1931 80
imp 1870 1932
imp 1933 80
imp 1934 80
imp 268 1935
imp 1936 80
imp 1937 80
all 1938
imp 1939 80
imp 1940 80
all 1941
imp 1942 80
imp 1691 1943
= 651 0
= 630 651
imp 1946 80
all 1947
imp 1948 80
s 356
* 1950 5
s 1951
= 279 1952
imp 1953 80
all 1954
imp 1955 80
* 1 1952
+ 1957 277
= 17 1958
imp 1959 80
all 1960
imp 1961 80
imp 1962 80
imp 1956 1963
imp 1964 80
= 297 359
imp 1966 80
all 1967
imp 1968 80
* 202 1440
+ 1970 1724
v n37
* 1972 1458
* 1718 1463
+ 1973 1974
+ 1971 1975
+ 1976 17
* 205 1440
+ 1978 1716
* 1718 1458
* 1972 1463
+ 1980 1981
+ 1979 1982
+ 1983 93
= 1977 1984
* 206 1440
+ 1986 1736
+ 1439 1987
+ 1988 1
* 108 1440
+ 1990 1732
+ 1449 1991
+ 1992 5
= 1989 1993
imp 1994 80
imp 191 1995
imp 1996 80
imp 1997 80
imp 1985 1998
imp 1999 80
imp 2000 80
imp 353 2001
imp 2002 80
imp 2003 80
imp 351 2004
imp 2005 80
imp 2006 80
imp 342 2007
imp 2008 80
imp 2009 80
all 2010
imp 2011 80
imp 2012 80
all 2013
imp 2014 80
imp 2015 80
all 2016
imp 2017 80
imp 2018 80
all 2019
imp 2020 80
imp 2021 80
all 2022
imp 2023 80
imp 2024 80
all 2025
imp 2026 80
imp 2027 80
all 2028
imp 2029 80
imp 2030 80
all 2031
imp 2032 80
imp 332 2033
imp 316 2034
imp 1969 2035
all 2036
all 2037
all 2038
imp 2039 80
imp 1965 2040
imp 2041 80
imp 2042 80
imp 268 2043
imp 2044 80
imp 2045 80
all 2046
imp 2047 80
imp 2048 80
all 2049
imp 2050 80
= 651 93
imp 2052 767
imp 2053 80
imp 2051 2054
all 2055
all 2056
all 2057
all 2058
imp 1949 2059
imp 1945 2060
imp 2061 80
imp 1944 2062
imp 2063 80
+ 1418 1
= 2065 360
imp 2066 80
all 2067
imp 2068 80
= 881 651
imp 2070 80
all 2071
imp 2072 80
imp 2073 157
imp 1550 2074
imp 2069 2075
imp 2064 2076
imp 1280 2077
imp 1850 2078
imp 1278 2079
imp 1276 2080
imp 1835 2081
all 2082
all 2083
* 354 356
= 2085 0
* 360 360
+ 2087 1836
* 356 1576
* 354 1583
+ 2089 2090
+ 2088 2091
+ 2092 0
* 362 360
+ 2094 1573
* 354 1576
* 356 1583
+ 2096 2097
+ 2095 2098
+ 2099 51
= 2093 2100
imp 1437 1208
all 2102
all 2103
all 2104
imp 2105 80
imp 1433 2106
imp 2107 80
imp 2108 80
imp 268 2109
imp 2110 80
imp 2111 80
all 2112
imp 2113 80
imp 2114 80
all 2115
imp 2116 80
imp 1945 2117
= 817 0
= 630 817
imp 2120 80
all 2121
imp 2122 80
s 354
* 2124 5
s 2125
= 279 2126
imp 2127 80
all 2128
imp 2129 80
* 1 2126
+ 2131 277
= 17 2132
imp 2133 80
all 2134
imp 2135 80
imp 2136 80
imp 2130 2137
imp 2138 80
= 297 544
imp 2140 80
all 2141
imp 2142 80
* 202 1718
+ 2144 1978
v n38
* 2146 1733
* 1972 1737
+ 2147 2148
+ 2145 2149
+ 2150 17
* 205 1718
+ 2152 1970
* 1972 1733
* 2146 1737
+ 2154 2155
+ 2153 2156
+ 2157 93
= 2151 2158
* 206 1718
+ 2160 1990
+ 1717 2161
+ 2162 1
* 108 1718
+ 2164 1986
+ 1725 2165
+ 2166 5
= 2163 2167
imp 2168 80
imp 191 2169
imp 2170 80
imp 2171 80
imp 2159 2172
imp 2173 80
imp 2174 80
imp 353 2175
imp 2176 80
imp 2177 80
imp 351 2178
imp 2179 80
imp 2180 80
imp 342 2181
imp 2182 80
imp 2183 80
all 2184
imp 2185 80
imp 2186 80
all 2187
imp 2188 80
imp 2189 80
all 2190
imp 2191 80
imp 2192 80
all 2193
imp 2194 80
imp 2195 80
all 2196
imp 2197 80
imp 2198 80
all 2199
imp 2200 80
imp 2201 80
all 2202
imp 2203 80
imp 2204 80
all 2205
imp 2206 80
imp 332 2207
imp 316 2208
imp 2143 2209
all 2210
all 2211
all 2212
imp 2213 80
imp 2139 2214
imp 2215 80
imp 2216 80
imp 268 2217
imp 2218 80
imp 2219 80
all 2220
imp 2221 80
imp 2222 80
all 2223
imp 2224 80
imp 2225 769
all 2226
all 2227
all 2228
all 2229
imp 2123 2230
imp 2119 2231
imp 2232 80
imp 2118 2233
imp 2234 80
+ 1696 1
= 2236 356
imp 2237 80
all 2238
imp 2239 80
= 1546 817
imp 2241 80
all 2242
imp 2243 80
imp 2244 157
imp 1819 2245
imp 2240 2246
imp 2235 2247
imp 1272 2248
imp 2101 2249
imp 1274 2250
imp 1574 2251
imp 2086 2252
all 2253
all 2254
all 2255
* 366 354
= 2257 0
* 356 356
+ 2259 2087
* 354 1837
* 366 1844
+ 2261 2262
+ 2260 2263
+ 2264 0
* 360 356
+ 2266 1834
* 366 1837
* 354 1844
+ 2268 2269
+ 2267 2270
+ 2271 51
= 2265 2272
* 821 108
= 2274 0
imp 1715 1507
all 2276
all 2277
all 2278
imp 2279 80
imp 1711 2280
imp 2281 80
imp 2282 80
imp 268 2283
imp 2284 80
imp 2285 80
all 2286
imp 2287 80
imp 2288 80
all 2289
imp 2290 80
imp 521 2291
= 821 0
* 202 1972
+ 2294 2152
v n39
* 2296 1987
* 2146 1991
+ 2297 2298
+ 2295 2299
+ 2300 17
* 205 1972
+ 2302 2144
* 2146 1987
* 2296 1991
+ 2304 2305
+ 2303 2306
+ 2307 93
= 2301 2308
* 206 1972
+ 2310 2164
+ 1971 2311
+ 2312 1
* 108 1972
+ 2314 2160
+ 1979 2315
+ 2316 5
= 2313 2317
imp 2318 80
imp 191 2319
imp 2320 80
imp 2321 80
imp 2309 2322
imp 2323 80
imp 2324 80
imp 353 2325
imp 2326 80
imp 2327 80
imp 351 2328
imp 2329 80
imp 2330 80
imp 342 2331
imp 2332 80
imp 2333 80
all 2334
imp 2335 80
imp 2336 80
all 2337
imp 2338 80
imp 2339 80
all 2340
imp 2341 80
imp 2342 80
all 2343
imp 2344 80
imp 2345 80
all 2346
imp 2347 80
imp 2348 80
all 2349
imp 2350 80
imp 2351 80
all 2352
imp 2353 80
imp 2354 80
all 2355
imp 2356 80
imp 332 2357
imp 316 2358
imp 655 2359
all 2360
all 2361
all 2362
imp 2363 80
imp 650 2364
imp 2365 80
imp 2366 80
imp 268 2367
imp 2368 80
imp 2369 80
all 2370
imp 2371 80
imp 2372 80
all 2373
imp 2374 80
imp 2375 769
all 2376
all 2377
all 2378
all 2379
imp 634 2380
imp 2293 2381
imp 2382 80
imp 2292 2383
imp 2384 80
+ 1950 1
= 2386 354
imp 2387 80
all 2388
imp 2389 80
= 1815 206
imp 2391 80
all 2392
imp 2393 80
imp 2394 157
imp 2069 2395
imp 2390 2396
imp 2385 2397
imp 2275 2398
imp 2273 2399
imp 1276 2400
imp 1835 2401
imp 2258 2402
all 2403
all 2404
all 2405
all 2406
* 359 366
= 2408 0
* 354 354
+ 2410 2259
* 366 2088
* 359 2095
+ 2412 2413
+ 2411 2414
+ 2415 0
* 356 354
+ 2417 2085
* 359 2088
* 366 2095
+ 2419 2420
+ 2418 2421
+ 2422 51
= 2416 2423
imp 541 1781
all 2425
all 2426
all 2427
imp 2428 80
imp 537 2429
imp 2430 80
imp 2431 80
imp 268 2432
imp 2433 80
imp 2434 80
all 2435
imp 2436 80
imp 2437 80
all 2438
imp 2439 80
imp 521 2440
* 202 2146
+ 2442 2302
v n40
* 2444 2161
* 2296 2165
+ 2445 2446
+ 2443 2447
+ 2448 17
* 205 2146
+ 2450 2294
* 2296 2161
* 2444 2165
+ 2452 2453
+ 2451 2454
+ 2455 93
= 2449 2456
* 206 2146
+ 2458 2314
+ 2145 2459
+ 2460 1
* 108 2146
+ 2462 2310
+ 2153 2463
+ 2464 5
= 2461 2465
imp 2466 80
imp 191 2467
imp 2468 80
imp 2469 80
imp 2457 2470
imp 2471 80
imp 2472 80
imp 353 2473
imp 2474 80
imp 2475 80
imp 351 2476
imp 2477 80
imp 2478 80
imp 342 2479
imp 2480 80
imp 2481 80
all 2482
imp 2483 80
imp 2484 80
all 2485
imp 2486 80
imp 2487 80
all 2488
imp 2489 80
imp 2490 80
all 2491
imp 2492 80
imp 2493 80
all 2494
imp 2495 80
imp 2496 80
all 2497
imp 2498 80
imp 2499 80
all 2500
imp 2501 80
imp 2502 80
all 2503
imp 2504 80
imp 332 2505
imp 316 2506
imp 655 2507
all 2508
all 2509
all 2510
imp 2511 80
imp 650 2512
imp 2513 80
imp 2514 80
imp 268 2515
imp 2516 80
imp 2517 80
all 2518
imp 2519 80
imp 2520 80
all 2521
imp 2522 80
imp 2523 769
all 2524
all 2525
all 2526
all 2527
imp 634 2528
imp 629 2529
imp 2530 80
imp 2441 2531
imp 2532 80
+ 2124 1
= 2534 366
imp 2535 80
all 2536
imp 2537 80
imp 2240 795
imp 2538 2539
imp 2533 2540
imp 520 2541
imp 2424 2542
imp 1574 2543
imp 2086 2544
imp 2409 2545
all 2546
all 2547
all 2548
all 2549
all 2550
* 544 359
= 2552 0
* 356 205
= 2554 0
* 366 366
+ 2556 2410
+ 2259 212
* 359 2558
+ 357 2554
* 544 2560
+ 2559 2561
+ 2557 2562
+ 2563 0
* 354 366
+ 2565 2257
* 544 2558
* 359 2560
+ 2567 2568
+ 2566 2569
+ 2570 51
= 2564 2571
+ 1457 367
* 1972 2573
+ 1462 361
* 1718 2575
+ 2574 2576
+ 1971 2577
+ 2578 17
* 1718 2573
* 1972 2575
+ 2580 2581
+ 1979 2582
+ 2583 93
= 2579 2584
+ 1438 391
+ 2586 1987
+ 2587 1
+ 1448 383
+ 2589 1991
+ 2590 5
= 2588 2591
imp 2592 80
imp 191 2593
imp 2594 80
imp 2595 80
imp 2585 2596
imp 2597 80
imp 2598 80
imp 353 2599
imp 2600 80
imp 2601 80
imp 351 2602
imp 2603 80
imp 2604 80
imp 342 2605
imp 2606 80
imp 2607 80
all 2608
imp 2609 80
imp 2610 80
all 2611
imp 2612 80
imp 2613 80
all 2614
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
imp 332 2631
imp 316 2632
imp 541 2633
all 2634
all 2635
all 2636
imp 2637 80
imp 537 2638
imp 2639 80
imp 2640 80
imp 268 2641
imp 2642 80
imp 2643 80
all 2644
imp 2645 80
imp 2646 80
all 2647
imp 2648 80
imp 521 2649
* 202 2296
+ 2651 2450
v n41
+ 2310 663
* 2653 2654
+ 2314 668
* 2444 2656
+ 2655 2657
+ 2652 2658
+ 2659 17
* 205 2296
+ 2661 2442
* 2444 2654
* 2653 2656
+ 2663 2664
+ 2662 2665
+ 2666 93
= 2660 2667
+ 2294 684
* 206 2296
+ 2670 2462
+ 2669 2671
+ 2672 1
+ 2302 692
* 108 2296
+ 2675 2458
+ 2674 2676
+ 2677 5
= 2673 2678
imp 2679 80
imp 191 2680
imp 2681 80
imp 2682 80
imp 2668 2683
imp 2684 80
imp 2685 80
imp 353 2686
imp 2687 80
imp 2688 80
imp 351 2689
imp 2690 80
imp 2691 80
imp 342 2692
imp 2693 80
imp 2694 80
all 2695
imp 2696 80
imp 2697 80
all 2698
imp 2699 80
imp 2700 80
all 2701
imp 2702 80
imp 2703 80
all 2704
imp 2705 80
imp 2706 80
all 2707
imp 2708 80
imp 2709 80
all 2710
imp 2711 80
imp 2712 80
all 2713
imp 2714 80
imp 2715 80
all 2716
imp 2717 80
imp 332 2718
imp 316 2719
imp 655 2720
all 2721
all 2722
all 2723
imp 2724 80
imp 650 2725
imp 2726 80
imp 2727 80
imp 268 2728
imp 2729 80
imp 2730 80
all 2731
imp 2732 80
imp 2733 80
all 2734
imp 2735 80
imp 2736 769
all 2737
all 2738
all 2739
all 2740
imp 634 2741
imp 629 2742
imp 2743 80
imp 2650 2744
imp 2745 80
s 366
+ 2747 1
= 2748 359
imp 2749 80
all 2750
imp 2751 80
= 786 354
imp 2753 80
all 2754
imp 2755 80
imp 2756 795
imp 2752 2757
imp 2746 2758
imp 520 2759
imp 2572 2760
imp 2555 2761
imp 2258 2762
imp 2553 2763
all 2764
all 2765
all 2766
all 2767
all 2768
all 2769
* 658 544
= 2771 0
* 359 359
+ 2773 2556
* 544 503
* 658 506
+ 2775 2776
+ 2774 2777
+ 2778 0
* 366 359
+ 2780 2408
* 658 503
* 544 506
+ 2782 2783
+ 2781 2784
+ 2785 51
= 2779 2786
* 2146 545
* 1972 547
+ 2788 2789
+ 2145 2790
+ 2791 17
* 1972 545
* 2146 547
+ 2793 2794
+ 2153 2795
+ 2796 93
= 2792 2797
+ 560 2161
+ 2799 1
+ 565 2165
+ 2801 5
= 2800 2802
imp 2803 80
imp 191 2804
imp 2805 80
imp 2806 80
imp 2798 2807
imp 2808 80
imp 2809 80
imp 353 2810
imp 2811 80
imp 2812 80
imp 351 2813
imp 2814 80
imp 2815 80
imp 342 2816
imp 2817 80
imp 2818 80
all 2819
imp 2820 80
imp 2821 80
all 2822
imp 2823 80
imp 2824 80
all 2825
imp 2826 80
imp 2827 80
all 2828
imp 2829 80
imp 2830 80
all 2831
imp 2832 80
imp 2833 80
all 2834
imp 2835 80
imp 2836 80
all 2837
imp 2838 80
imp 2839 80
all 2840
imp 2841 80
imp 332 2842
imp 316 2843
imp 541 2844
all 2845
all 2846
all 2847
imp 2848 80
imp 537 2849
imp 2850 80
imp 2851 80
imp 268 2852
imp 2853 80
imp 2854 80
all 2855
imp 2856 80
imp 2857 80
all 2858
imp 2859 80
imp 521 2860
* 202 2444
+ 2862 2661
v n42
* 2864 664
* 2653 669
+ 2865 2866
+ 2863 2867
+ 2868 17
* 205 2444
+ 2870 2651
* 2653 664
* 2864 669
+ 2872 2873
+ 2871 2874
+ 2875 93
= 2869 2876
* 206 2444
+ 2878 2675
+ 685 2879
+ 2880 1
* 108 2444
+ 2882 2670
+ 693 2883
+ 2884 5
= 2881 2885
imp 2886 80
imp 191 2887
imp 2888 80
imp 2889 80
imp 2877 2890
imp 2891 80
imp 2892 80
imp 353 2893
imp 2894 80
imp 2895 80
imp 351 2896
imp 2897 80
imp 2898 80
imp 342 2899
imp 2900 80
imp 2901 80
all 2902
imp 2903 80
imp 2904 80
all 2905
imp 2906 80
imp 2907 80
all 2908
imp 2909 80
imp 2910 80
all 2911
imp 2912 80
imp 2913 80
all 2914
imp 2915 80
imp 2916 80
all 2917
imp 2918 80
imp 2919 80
all 2920
imp 2921 80
imp 2922 80
all 2923
imp 2924 80
imp 332 2925
imp 316 2926
imp 655 2927
all 2928
all 2929
all 2930
imp 2931 80
imp 650 2932
imp 2933 80
imp 2934 80
imp 268 2935
imp 2936 80
imp 2937 80
all 2938
imp 2939 80
imp 2940 80
all 2941
imp 2942 80
imp 2943 769
all 2944
all 2945
all 2946
all 2947
imp 634 2948
imp 629 2949
imp 2950 80
imp 2861 2951
imp 2952 80
s 359
+ 2954 1
= 2955 544
imp 2956 80
all 2957
imp 2958 80
imp 2959 796
imp 2953 2960
imp 520 2961
imp 2787 2962
imp 500 2963
imp 2409 2964
imp 2772 2965
all 2966
all 2967
all 2968
all 2969
all 2970
all 2971
all 2972
* 656 658
= 2974 0
* 544 201
= 2976 0
* 544 544
+ 2978 209
* 656 506
+ 2782 2980
+ 2979 2981
+ 2982 0
* 201 544
+ 2984 2976
* 656 503
+ 2986 2776
+ 2985 2987
+ 2988 51
= 2983 2989
+ 2294 374
* 2296 545
+ 2992 2794
+ 2991 2993
+ 2994 17
+ 2302 355
* 2296 547
+ 2788 2997
+ 2996 2998
+ 2999 93
= 2995 3000
+ 2310 394
+ 560 3002
+ 3003 1
+ 2314 386
+ 565 3005
+ 3006 5
= 3004 3007
imp 3008 80
imp 191 3009
imp 3010 80
imp 3011 80
imp 3001 3012
imp 3013 80
imp 3014 80
imp 353 3015
imp 3016 80
imp 3017 80
imp 351 3018
imp 3019 80
imp 3020 80
imp 342 3021
imp 3022 80
imp 3023 80
all 3024
imp 3025 80
imp 3026 80
all 3027
imp 3028 80
imp 3029 80
all 3030
imp 3031 80
imp 3032 80
all 3033
imp 3034 80
imp 3035 80
all 3036
imp 3037 80
imp 3038 80
all 3039
imp 3040 80
imp 3041 80
all 3042
imp 3043 80
imp 3044 80
all 3045
imp 3046 80
imp 332 3047
imp 316 3048
imp 541 3049
all 3050
all 3051
all 3052
imp 3053 80
imp 537 3054
imp 3055 80
imp 3056 80
imp 268 3057
imp 3058 80
imp 3059 80
all 3060
imp 3061 80
imp 3062 80
all 3063
imp 3064 80
imp 521 3065
* 202 2653
+ 3067 659
v n43
* 3069 664
+ 3070 2873
+ 3068 3071
+ 3072 17
* 205 2653
+ 3074 675
* 3069 669
+ 2865 3076
+ 3075 3077
+ 3078 93
= 3073 3079
* 206 2653
+ 3081 687
+ 685 3082
+ 3083 1
* 108 2653
+ 3085 695
+ 693 3086
+ 3087 5
= 3084 3088
imp 3089 80
imp 191 3090
imp 3091 80
imp 3092 80
imp 3080 3093
imp 3094 80
imp 3095 80
imp 353 3096
imp 3097 80
imp 3098 80
imp 351 3099
imp 3100 80
imp 3101 80
imp 342 3102
imp 3103 80
imp 3104 80
all 3105
imp 3106 80
imp 3107 80
all 3108
imp 3109 80
imp 3110 80
all 3111
imp 3112 80
imp 3113 80
all 3114
imp 3115 80
imp 3116 80
all 3117
imp 3118 80
imp 3119 80
all 3120
imp 3121 80
imp 3122 80
all 3123
imp 3124 80
imp 3125 80
all 3126
imp 3127 80
imp 332 3128
imp 316 3129
imp 655 3130
all 3131
all 3132
all 3133
imp 3134 80
imp 650 3135
imp 3136 80
imp 3137 80
imp 268 3138
imp 3139 80
imp 3140 80
all 3141
imp 3142 80
imp 3143 80
all 3144
imp 3145 80
imp 3146 769
all 3147
all 3148
all 3149
all 3150
imp 634 3151
imp 629 3152
imp 3153 80
imp 3066 3154
imp 3155 80
= 781 658
imp 3157 80
all 3158
imp 3159 80
imp 3160 796
imp 3156 3161
imp 520 3162
imp 2990 3163
imp 500 3164
imp 2977 3165
imp 2975 3166
all 3167
all 3168
all 3169
all 3170
all 3171
all 3172
all 3173
all 3174
* 666 656
= 3176 0
* 666 506
+ 2986 3178
+ 502 3179
+ 3180 0
* 666 503
+ 3182 2980
+ 512 3183
+ 3184 51
= 3181 3185
* 2444 545
+ 3187 2997
+ 543 3188
+ 3189 17
* 2444 547
+ 2992 3191
+ 553 3192
+ 3193 93
= 3190 3194
imp 3195 574
imp 3196 80
imp 3197 80
imp 353 3198
imp 3199 80
imp 3200 80
imp 351 3201
imp 3202 80
imp 3203 80
imp 342 3204
imp 3205 80
imp 3206 80
all 3207
imp 3208 80
imp 3209 80
all 3210
imp 3211 80
imp 3212 80
all 3213
imp 3214 80
imp 3215 80
all 3216
imp 3217 80
imp 3218 80
all 3219
imp 3220 80
imp 3221 80
all 3222
imp 3223 80
imp 3224 80
all 3225
imp 3226 80
imp 3227 80
all 3228
imp 3229 80
imp 332 3230
imp 316 3231
imp 541 3232
all 3233
all 3234
all 3235
imp 3236 80
imp 537 3237
imp 3238 80
imp 3239 80
imp 268 3240
imp 3241 80
imp 3242 80
all 3243
imp 3244 80
imp 3245 80
all 3246
imp 3247 80
imp 521 3248
v n44
* 3250 664
+ 3251 3076
+ 660 3252
+ 3253 17
* 3250 669
+ 3070 3255
+ 676 3256
+ 3257 93
= 3254 3258
imp 3259 703
imp 3260 80
imp 3261 80
imp 353 3262
imp 3263 80
imp 3264 80
imp 351 3265
imp 3266 80
imp 3267 80
imp 342 3268
imp 3269 80
imp 3270 80
all 3271
imp 3272 80
imp 3273 80
all 3274
imp 3275 80
imp 3276 80
all 3277
imp 3278 80
imp 3279 80
all 3280
imp 3281 80
imp 3282 80
all 3283
imp 3284 80
imp 3285 80
all 3286
imp 3287 80
imp 3288 80
all 3289
imp 3290 80
imp 3291 80
all 3292
imp 3293 80
imp 332 3294
imp 316 3295
imp 655 3296
all 3297
all 3298
all 3299
imp 3300 80
imp 650 3301
imp 3302 80
imp 3303 80
imp 268 3304
imp 3305 80
imp 3306 80
all 3307
imp 3308 80
imp 3309 80
all 3310
imp 3311 80
imp 3312 769
all 3313
all 3314
all 3315
all 3316
imp 634 3317
imp 629 3318
imp 3319 80
imp 3249 3320
imp 3321 80
imp 3322 797
imp 520 3323
imp 3186 3324
imp 500 3325
imp 498 3326
imp 3177 3327
all 3328
all 3329
all 3330
all 3331
all 3332
all 3333
all 3334
all 3335
all 3336
* 661 197
= 3338 0
* 661 506
+ 504 3340
+ 502 3341
+ 3342 0
* 661 503
+ 3344 514
+ 512 3345
+ 3346 51
= 3343 3347
* 2653 545
+ 3349 548
+ 543 3350
+ 3351 17
* 2653 547
+ 554 3353
+ 553 3354
+ 3355 93
= 3352 3356
imp 3357 574
imp 3358 80
imp 3359 80
imp 353 3360
imp 3361 80
imp 3362 80
imp 351 3363
imp 3364 80
imp 3365 80
imp 342 3366
imp 3367 80
imp 3368 80
all 3369
imp 3370 80
imp 3371 80
all 3372
imp 3373 80
imp 3374 80
all 3375
imp 3376 80
imp 3377 80
all 3378
imp 3379 80
imp 3380 80
all 3381
imp 3382 80
imp 3383 80
all 3384
imp 3385 80
imp 3386 80
all 3387
imp 3388 80
imp 3389 80
all 3390
imp 3391 80
imp 332 3392
imp 316 3393
imp 541 3394
all 3395
all 3396
all 3397
imp 3398 80
imp 537 3399
imp 3400 80
imp 3401 80
imp 268 3402
imp 3403 80
imp 3404 80
all 3405
imp 3406 80
imp 3407 80
all 3408
imp 3409 80
imp 521 3410
v n45
* 3412 664
+ 3413 670
+ 660 3414
+ 3415 17
* 3412 669
+ 677 3417
+ 676 3418
+ 3419 93
= 3416 3420
imp 3421 703
imp 3422 80
imp 3423 80
imp 353 3424
imp 3425 80
imp 3426 80
imp 351 3427
imp 3428 80
imp 3429 80
imp 342 3430
imp 3431 80
imp 3432 80
all 3433
imp 3434 80
imp 3435 80
all 3436
imp 3437 80
imp 3438 80
all 3439
imp 3440 80
imp 3441 80
all 3442
imp 3443 80
imp 3444 80
all 3445
imp 3446 80
imp 3447 80
all 3448
imp 3449 80
imp 3450 80
all 3451
imp 3452 80
imp 3453 80
all 3454
imp 3455 80
imp 332 3456
imp 316 3457
imp 655 3458
all 3459
all 3460
all 3461
imp 3462 80
imp 650 3463
imp 3464 80
imp 3465 80
imp 268 3466
imp 3467 80
imp 3468 80
all 3469
imp 3470 80
imp 3471 80
all 3472
imp 3473 80
imp 3474 769
all 3475
all 3476
all 3477
all 3478
imp 634 3479
imp 629 3480
imp 3481 80
imp 3411 3482
imp 3483 80
imp 3484 797
imp 520 3485
imp 3348 3486
imp 500 3487
imp 498 3488
imp 3339 3489
all 3490
all 3491
all 3492
all 3493
all 3494
all 3495
all 3496
all 3497
all 3498
all 3499
mp 815 1045 1045
spec 814 1078 3501
spec 3500 821 3502
spec 3337 817 3503
spec 3175 651 3504
spec 2973 826 3505
spec 2770 887 3506
spec 2551 494 3507
spec 2407 197 3508
spec 2256 202 3509
spec 2084 205 3510
spec 1833 206 3511
spec 1572 108 3512
mp 1274 3513 1045
mp 1272 3514 1045
mp 1271 3515 1045
mp 1270 3516 1045
mp 496 3517 1045
mp 1247 3518 1045
mp 885 3519 1045
mp 832 3520 1045
mp 893 3521 1045
mp 794 1049 3522
mp 149 3523 1045
intro 3524
+ 51 821
s 3526
+ 3527 1
= 3528 1078
imp 3529 80
all 3530
imp 3531 80
+ 206 93
* 3533 3533
+ 3534 206
+ 335 3535
* 3536 3536
+ 3537 335
s 3538
+ 3539 1
* 827 5
s 3541
= 3540 3542
imp 3543 80
all 3544
imp 3545 80
* 1 3542
+ 3547 3538
= 17 3548
imp 3549 80
all 3550
imp 3551 80
imp 3552 80
imp 3546 3553
imp 3554 80
= 297 821
imp 3556 80
all 3557
imp 3558 80
imp 3559 1395
all 3560
all 3561
all 3562
imp 3563 80
imp 3555 3564
imp 3565 80
imp 3566 80
imp 268 3567
imp 3568 80
imp 3569 80
all 3570
imp 3571 80
imp 3572 80
all 3573
imp 3574 80
= 8 93
imp 3576 80
all 3577
imp 3578 80
imp 3575 3579
imp 1555 3580
imp 3532 3581
imp 1298 3582
imp 1280 3583
imp 1278 3584
imp 1276 3585
+ 51 1078
s 3587
+ 3588 1
= 3589 362
imp 3590 80
all 3591
imp 3592 80
+ 1056 274
* 3594 3594
+ 3595 1056
s 3596
+ 3597 1
= 3598 1064
imp 3599 80
all 3600
imp 3601 80
+ 1069 3596
= 17 3603
imp 3604 80
all 3605
imp 3606 80
imp 3607 80
imp 3602 3608
imp 3609 80
imp 1082 1673
all 3611
all 3612
all 3613
imp 3614 80
imp 3610 3615
imp 3616 80
imp 3617 80
imp 268 3618
imp 3619 80
imp 3620 80
all 3621
imp 3622 80
imp 3623 80
all 3624
imp 3625 80
imp 3626 149
imp 885 3627
imp 3593 3628
imp 1589 3629
imp 1272 3630
imp 1274 3631
imp 1574 3632
all 3633
+ 51 362
s 3635
+ 3636 1
= 3637 360
imp 3638 80
all 3639
imp 3640 80
+ 198 206
* 3642 3642
+ 3643 198
+ 3644 274
* 3645 3645
+ 3646 3644
s 3647
+ 3648 1
= 3649 1313
imp 3650 80
all 3651
imp 3652 80
+ 1318 3647
= 17 3654
imp 3655 80
all 3656
imp 3657 80
imp 3658 80
imp 3653 3659
imp 3660 80
imp 1330 1927
all 3662
all 3663
all 3664
imp 3665 80
imp 3661 3666
imp 3667 80
imp 3668 80
imp 268 3669
imp 3670 80
imp 3671 80
all 3672
imp 3673 80
imp 3674 80
all 3675
imp 3676 80
imp 3677 149
imp 1550 3678
imp 3641 3679
imp 1850 3680
imp 1278 3681
imp 1276 3682
imp 1835 3683
all 3684
all 3685
+ 51 360
s 3687
+ 3688 1
= 3689 356
imp 3690 80
all 3691
imp 3692 80
= 279 1599
imp 3694 80
all 3695
imp 3696 80
+ 1604 277
= 17 3698
imp 3699 80
all 3700
imp 3701 80
imp 3702 80
imp 3697 3703
imp 3704 80
imp 1616 1208
all 3706
all 3707
all 3708
imp 3709 80
imp 3705 3710
imp 3711 80
imp 3712 80
imp 268 3713
imp 3714 80
imp 3715 80
all 3716
imp 3717 80
imp 3718 80
all 3719
imp 3720 80
imp 3721 149
imp 1819 3722
imp 3693 3723
imp 2101 3724
imp 1274 3725
imp 1574 3726
imp 2086 3727
all 3728
all 3729
all 3730
+ 51 356
s 3732
+ 3733 1
= 3734 354
imp 3735 80
all 3736
imp 3737 80
imp 301 1507
all 3739
all 3740
all 3741
imp 3742 80
imp 295 3743
imp 3744 80
imp 3745 80
imp 268 3746
imp 3747 80
imp 3748 80
all 3749
imp 3750 80
imp 3751 80
all 3752
imp 3753 80
imp 3754 149
imp 2069 3755
imp 3738 3756
imp 2273 3757
imp 1276 3758
imp 1835 3759
imp 2258 3760
all 3761
all 3762
all 3763
all 3764
* 360 206
= 3766 0
+ 2087 213
* 366 3768
+ 361 3766
* 359 3770
+ 3769 3771
+ 2411 3772
+ 3773 0
* 359 3768
* 366 3770
+ 3775 3776
+ 2418 3777
+ 3778 51
= 3774 3779
+ 51 354
s 3781
+ 3782 1
= 3783 366
imp 3784 80
all 3785
imp 3786 80
= 238 356
imp 3788 80
all 3789
imp 3790 80
+ 1154 363
* 1718 3792
+ 1162 368
* 1440 3794
+ 3793 3795
+ 1717 3796
+ 3797 17
* 1440 3792
* 1718 3794
+ 3799 3800
+ 1725 3801
+ 3802 93
= 3798 3803
+ 1125 384
+ 3805 1733
+ 3806 1
+ 1142 392
+ 3808 1737
+ 3809 5
= 3807 3810
imp 3811 80
imp 191 3812
imp 3813 80
imp 3814 80
imp 3804 3815
imp 3816 80
imp 3817 80
imp 353 3818
imp 3819 80
imp 3820 80
imp 351 3821
imp 3822 80
imp 3823 80
imp 342 3824
imp 3825 80
imp 3826 80
all 3827
imp 3828 80
imp 3829 80
all 3830
imp 3831 80
imp 3832 80
all 3833
imp 3834 80
imp 3835 80
all 3836
imp 3837 80
imp 3838 80
all 3839
imp 3840 80
imp 3841 80
all 3842
imp 3843 80
imp 3844 80
all 3845
imp 3846 80
imp 3847 80
all 3848
imp 3849 80
imp 332 3850
imp 316 3851
imp 301 3852
all 3853
all 3854
all 3855
imp 3856 80
imp 295 3857
imp 3858 80
imp 3859 80
imp 268 3860
imp 3861 80
imp 3862 80
all 3863
imp 3864 80
imp 3865 80
all 3866
imp 3867 80
imp 3868 149
imp 3791 3869
imp 3787 3870
imp 3780 3871
imp 3767 3872
imp 2086 3873
imp 2409 3874
all 3875
all 3876
all 3877
all 3878
all 3879
* 359 214
* 544 217
+ 3881 3882
+ 2557 3883
+ 3884 0
* 544 214
* 359 217
+ 3886 3887
+ 2566 3888
+ 3889 51
= 3885 3890
+ 51 366
s 3892
+ 3893 1
= 3894 359
imp 3895 80
all 3896
imp 3897 80
* 1972 364
* 1718 369
+ 3899 3900
+ 1971 3901
+ 3902 17
* 1718 364
* 1972 369
+ 3904 3905
+ 1979 3906
+ 3907 93
= 3903 3908
+ 385 1987
+ 3910 1
+ 393 1991
+ 3912 5
= 3911 3913
imp 3914 80
imp 191 3915
imp 3916 80
imp 3917 80
imp 3909 3918
imp 3919 80
imp 3920 80
imp 353 3921
imp 3922 80
imp 3923 80
imp 351 3924
imp 3925 80
imp 3926 80
imp 342 3927
imp 3928 80
imp 3929 80
all 3930
imp 3931 80
imp 3932 80
all 3933
imp 3934 80
imp 3935 80
all 3936
imp 3937 80
imp 3938 80
all 3939
imp 3940 80
imp 3941 80
all 3942
imp 3943 80
imp 3944 80
all 3945
imp 3946 80
imp 3947 80
all 3948
imp 3949 80
imp 3950 80
all 3951
imp 3952 80
imp 332 3953
imp 316 3954
imp 301 3955
all 3956
all 3957
all 3958
imp 3959 80
imp 295 3960
imp 3961 80
imp 3962 80
imp 268 3963
imp 3964 80
imp 3965 80
all 3966
imp 3967 80
imp 3968 80
all 3969
imp 3970 80
imp 3971 149
imp 242 3972
imp 3898 3973
imp 3891 3974
imp 208 3975
imp 2258 3976
imp 2553 3977
all 3978
all 3979
all 3980
all 3981
all 3982
all 3983
* 359 202
= 3985 0
+ 2773 210
* 658 217
+ 3886 3988
+ 3987 3989
+ 3990 0
+ 692 3985
* 658 214
+ 3993 3882
+ 3992 3994
+ 3995 51
= 3991 3996
= 232 544
imp 3998 80
all 3999
imp 4000 80
+ 2144 357
* 2146 364
+ 4003 3905
+ 4002 4004
+ 4005 17
+ 2152 375
* 2146 369
+ 3899 4008
+ 4007 4009
+ 4010 93
= 4006 4011
+ 2160 387
+ 385 4013
+ 4014 1
+ 2164 395
+ 393 4016
+ 4017 5
= 4015 4018
imp 4019 80
imp 191 4020
imp 4021 80
imp 4022 80
imp 4012 4023
imp 4024 80
imp 4025 80
imp 353 4026
imp 4027 80
imp 4028 80
imp 351 4029
imp 4030 80
imp 4031 80
imp 342 4032
imp 4033 80
imp 4034 80
all 4035
imp 4036 80
imp 4037 80
all 4038
imp 4039 80
imp 4040 80
all 4041
imp 4042 80
imp 4043 80
all 4044
imp 4045 80
imp 4046 80
all 4047
imp 4048 80
imp 4049 80
all 4050
imp 4051 80
imp 4052 80
all 4053
imp 4054 80
imp 4055 80
all 4056
imp 4057 80
imp 332 4058
imp 316 4059
imp 301 4060
all 4061
all 4062
all 4063
imp 4064 80
imp 295 4065
imp 4066 80
imp 4067 80
imp 268 4068
imp 4069 80
imp 4070 80
all 4071
imp 4072 80
imp 4073 80
all 4074
imp 4075 80
imp 4076 149
imp 242 4077
imp 4001 4078
imp 3997 4079
imp 208 4080
imp 3986 4081
imp 2772 4082
all 4083
all 4084
all 4085
all 4086
all 4087
all 4088
all 4089
* 656 217
+ 3993 4091
+ 211 4092
+ 4093 0
* 656 214
+ 4095 3988
+ 223 4096
+ 4097 51
= 4094 4098
* 2296 364
+ 4100 4008
+ 358 4101
+ 4102 17
* 2296 369
+ 4003 4104
+ 376 4105
+ 4106 93
= 4103 4107
imp 4108 403
imp 4109 80
imp 4110 80
imp 353 4111
imp 4112 80
imp 4113 80
imp 351 4114
imp 4115 80
imp 4116 80
imp 342 4117
imp 4118 80
imp 4119 80
all 4120
imp 4121 80
imp 4122 80
all 4123
imp 4124 80
imp 4125 80
all 4126
imp 4127 80
imp 4128 80
all 4129
imp 4130 80
imp 4131 80
all 4132
imp 4133 80
imp 4134 80
all 4135
imp 4136 80
imp 4137 80
all 4138
imp 4139 80
imp 4140 80
all 4141
imp 4142 80
imp 332 4143
imp 316 4144
imp 301 4145
all 4146
all 4147
all 4148
imp 4149 80
imp 295 4150
imp 4151 80
imp 4152 80
imp 268 4153
imp 4154 80
imp 4155 80
all 4156
imp 4157 80
imp 4158 80
all 4159
imp 4160 80
imp 4161 149
imp 242 4162
imp 236 4163
imp 4099 4164
imp 208 4165
imp 204 4166
imp 2975 4167
all 4168
all 4169
all 4170
all 4171
all 4172
all 4173
all 4174
all 4175
* 666 198
= 4177 0
* 666 217
+ 215 4179
+ 211 4180
+ 4181 0
* 666 214
+ 4183 225
+ 223 4184
+ 4185 51
= 4182 4186
* 2444 364
+ 4188 370
+ 358 4189
+ 4190 17
* 2444 369
+ 377 4192
+ 376 4193
+ 4194 93
= 4191 4195
imp 4196 403
imp 4197 80
imp 4198 80
imp 353 4199
imp 4200 80
imp 4201 80
imp 351 4202
imp 4203 80
imp 4204 80
imp 342 4205
imp 4206 80
imp 4207 80
all 4208
imp 4209 80
imp 4210 80
all 4211
imp 4212 80
imp 4213 80
all 4214
imp 4215 80
imp 4216 80
all 4217
imp 4218 80
imp 4219 80
all 4220
imp 4221 80
imp 4222 80
all 4223
imp 4224 80
imp 4225 80
all 4226
imp 4227 80
imp 4228 80
all 4229
imp 4230 80
imp 332 4231
imp 316 4232
imp 301 4233
all 4234
all 4235
all 4236
imp 4237 80
imp 295 4238
imp 4239 80
imp 4240 80
imp 268 4241
imp 4242 80
imp 4243 80
all 4244
imp 4245 80
imp 4246 80
all 4247
imp 4248 80
imp 4249 149
imp 242 4250
imp 236 4251
imp 4187 4252
imp 208 4253
imp 204 4254
imp 4178 4255
all 4256
all 4257
all 4258
all 4259
all 4260
all 4261
all 4262
all 4263
all 4264
mp 474 1045 1045
spec 473 1078 4266
spec 4265 821 4267
spec 4176 817 4268
spec 4090 651 4269
spec 3984 826 4270
spec 3880 887 4271
spec 3765 198 4272
spec 3731 93 4273
spec 3686 17 4274
spec 3634 5 4275
spec 3586 1 4276
mp 1274 4277 1045
mp 1272 4278 1045
mp 1271 4279 1045
mp 1270 4280 1045
mp 825 4281 1045
mp 832 4282 1045
mp 999 4283 1045
mp 149 3525 4284
intro 4285
= 201 0
imp 4287 999
= 198 0
= 630 198
imp 4290 80
all 4291
imp 4292 80
= 279 1313
imp 4294 80
all 4295
imp 4296 80
+ 1318 277
= 17 4298
imp 4299 80
all 4300
imp 4301 80
imp 4302 80
imp 4297 4303
imp 4304 80
imp 1330 1208
all 4306
all 4307
all 4308
imp 4309 80
imp 4305 4310
imp 4311 80
imp 4312 80
imp 268 4313
imp 4314 80
imp 4315 80
all 4316
imp 4317 80
imp 4318 80
all 4319
imp 4320 80
imp 4321 769
all 4322
all 4323
all 4324
all 4325
imp 4293 4326
imp 4289 4327
imp 4328 80
imp 4288 4329
mp 4288 1045 1045
intro 4331
intro 4332
mp 4330 1045 4333
intro 4334
dne 4335
mp 4287 4336 1045
mp 999 4286 4337
intro 4338
= 889 51
imp 4340 80
all 4341
imp 4342 80
= 828 51
imp 4344 80
all 4345
imp 4346 80
= 630 5
imp 4348 80
all 4349
imp 4350 80
= 828 5
imp 4352 80
all 4353
imp 4354 80
imp 4351 4355
imp 4347 4356
= 1551 17
imp 4358 80
all 4359
imp 4360 80
= 1551 5
imp 4362 80
all 4363
imp 4364 80
imp 89 4365
imp 4361 4366
all 4367
spec 106 635 1045
spec 4368 51 4369
spec 4357 197 4370
= 635 51
= 888 1
imp 4373 4355
spec 91 635 1045
spec 4374 51 4375
= 138 51
= 1 887
refl 494
law 4379
subst 4378 494 0 1045 4380
refl 51
law 4382
subst 4377 0 494 4381 4383
mp 4372 4376 4384
mp 4343 4371 4385
+ 494 1
= 4387 494
imp 4388 80
all 4389
imp 4390 80
+ 887 1
= 4392 5
imp 4393 80
all 4394
imp 4395 80
imp 4396 4351
imp 1417 4397
= 630 17
imp 4399 80
all 4400
imp 4401 80
imp 89 4351
imp 4402 4403
all 4404
spec 106 51 1045
spec 4405 197 4406
spec 4398 197 4407
= 0 197
imp 4409 80
= 2 494
imp 4411 80
all 4412
imp 4413 80
= 0 1
imp 4415 80
imp 4416 4351
imp 83 4417
spec 160 0 1045
spec 4418 197 4419
spec 83 197 1045
mp 4414 4420 4421
refl 0
law 4423
subst 136 0 197 1045 4424
mp 1050 1045 4425
intro 4426
mp 4410 4422 4427
mp 1103 4408 4428
= 197 197
= 494 1
imp 4431 4396
spec 91 197 1045
spec 4432 197 4433
refl 197
law 4435
mp 4430 4434 4436
mp 4391 4429 4437
mp 1103 4386 4438
mp 893 4339 4439
intro 4440
imp 1050 80
* 887 1
= 4443 0
imp 137 1413
imp 4444 4445
spec 195 494 1045
spec 4446 197 4447
mp 496 4448 1045
mp 4442 4449 1045
mp 886 4441 4450
intro 4451
= 179 1078
imp 4453 80
all 4454
imp 4455 80
= 7 1078
imp 4457 80
all 4458
imp 4459 80
imp 4456 4460
spec 189 817 1045
spec 4461 651 4462
mp 825 4463 1045
mp 885 4452 4464
intro 4465
mp 873 1045 1045
intro 4467
intro 4468
mp 875 1045 4469
intro 4470
dne 4471
mp 873 4466 4472
intro 4473
mp 832 1045 1045
intro 4475
intro 4476
mp 875 1045 4477
intro 4478
dne 4479
mp 832 4474 4480
intro 4481
mp 876 1045 1045
intro 4483
intro 4484
mp 878 1045 4485
intro 4486
dne 4487
mp 876 4482 4488
intro 4489
mp 825 1045 1045
intro 4491
intro 4492
mp 878 1045 4493
intro 4494
dne 4495
mp 825 4490 4496
intro 4497
mp 879 4498 1045
intro 4499
intro 4500
intro 4501
intro 4502
intro 4503
intro 4504
intro 4505
intro 4506
intro 4507
intro 4508
intro 4509
intro 4510
gen 4511
gen 4512
gen 4513
gen 4514
gen 4515
gen 4516
gen 4517
gen 4518
gen 4519
gen 4520
gen 4521
gen 4522
gen 4523
gen 4524
gen 4525
gen 4526
gen 4527
gen 4528
intro 4529
intro 4530
intro 4531
intro 1045
mp 816 4532 4533
intro 4534
+ 476 17
+ 4536 1
= 4537 116
imp 4538 80
all 4539
imp 4540 80
= 483 4536
imp 4542 80
all 4543
imp 4544 80
s 3533
+ 4546 1
s 206
+ 4548 93
= 4547 4549
imp 4550 80
all 4551
imp 4552 80
+ 4549 1
= 4554 5
imp 4555 80
all 4556
imp 4557 80
= 4547 5
imp 4559 80
all 4560
imp 4561 80
imp 4558 4562
imp 4553 4563
+ 205 108
s 4565
+ 4566 1
= 4567 17
imp 4568 80
all 4569
imp 4570 80
= 4567 5
imp 4572 80
all 4573
imp 4574 80
imp 89 4575
imp 4571 4576
all 4577
+ 296 5
s 116
spec 106 4580 1045
spec 4578 4579 4581
spec 4564 25 4582
= 4580 4579
= 482 1
imp 4585 4562
spec 91 4580 1045
spec 4586 4579 4587
= 1 4536
s 109
= 477 4590
spec 11 93 1045
spec 4591 5 4592
refl 4579
law 4594
subst 4589 4579 4580 4593 4595
mp 4584 4588 4596
mp 4545 4583 4597
+ 4548 1
= 4599 108
imp 4600 80
all 4601
imp 4602 80
+ 108 5
= 4554 4604
imp 4605 80
all 4606
imp 4607 80
imp 102 4608
imp 4603 4609
+ 237 17
+ 4611 1
+ 206 5
= 4612 4613
imp 4614 80
all 4615
imp 4616 80
imp 89 4617
imp 794 4618
all 4619
= 786 93
imp 4621 80
all 4622
imp 4623 80
+ 280 17
+ 4625 1
= 4626 116
imp 4627 80
all 4628
imp 4629 80
imp 89 4630
imp 4624 4631
all 4632
all 4633
spec 125 296 1045
spec 4634 17 4635
spec 4620 5 4636
spec 4610 1 4637
mp 481 4638 1045
mp 89 4639 1045
mp 4541 4598 4640
intro 4641
intro 4642
gen 4643
gen 4644
gen 4645
gen 4646
mp 493 4535 4647
intro 4648
mp 475 4649 4533
intro 4650
spec 143 1 1045
mp 137 4652 1045
= 17 0
* 0 138
= 166 4655
* 93 138
= 4657 4655
= 93 0
imp 4658 4659
* 108 138
= 4661 167
imp 4662 760
all 4663
spec 175 17 1045
spec 4664 0 4665
spec 4660 1 4666
mp 4656 4667 1045
intro 4668
* 93 6
= 4670 1
= 352 1
* 0 6
= 1 4673
spec 49 138 1045
refl 4655
law 4676
subst 4674 4655 0 4675 4677
subst 4672 0 4655 4678 1045
* 93 1
= 4670 4680
= 1 17
refl 5
law 4683
subst 4682 5 138 1045 4684
refl 166
law 4686
subst 4681 138 5 4685 4687
subst 4671 66 4655 4679 4688
mp 4656 4669 4689
mp 4654 1045 4690
intro 4691
gen 4692
mp 141 4653 4693
intro 4694
dne 4695
intro 4696
intro 4697
gen 4698
gen 4699
mp 196 4651 4700
intro 4701
= 7 178
imp 4703 80
all 4704
imp 4705 80
+ 51 17
s 4707
= 128 4708
imp 4709 80
all 4710
imp 4711 80
+ 4708 1
= 4713 5
imp 4714 80
all 4715
imp 4716 80
imp 4717 157
imp 4712 4718
= 297 17
imp 4720 80
all 4721
imp 4722 80
= 297 5
imp 4724 80
all 4725
imp 4726 80
imp 89 4727
imp 4723 4728
all 4729
s 630
spec 106 138 1045
spec 4730 4731 4732
spec 4719 5 4733
= 8 177
imp 4735 80
all 4736
imp 4737 80
spec 134 1 1045
spec 133 630 4739
+ 1 51
= 4741 630
spec 4736 51 1045
spec 15 1 1045
spec 14 51 4744
mp 4742 4743 4745
intro 4746
mp 4738 4740 4747
mp 4706 4734 4748
mp 183 4749 1045
intro 4750
gen 4751
gen 4752
mp 190 4702 4753
intro 4754
imp 98 80
= 167 166
= 25 93
imp 4758 80
all 4759
imp 4760 80
= 94 108
imp 4762 80
all 4763
imp 4764 80
= 166 4657
= 17 93
imp 4766 4767
imp 4765 4768
= 109 17
imp 4770 80
all 4771
imp 4772 80
= 4657 167
= 93 5
imp 4774 4775
imp 4773 4776
all 4777
spec 172 5 1045
spec 4778 17 4779
spec 4769 1 4780
= 109 5
imp 4782 80
all 4783
imp 4784 80
imp 4785 80
= 8 108
imp 4787 80
all 4788
imp 4789 80
imp 4786 4790
spec 151 17 1045
spec 4791 5 4792
mp 4756 4793 1045
mp 4761 4781 4794
= 1 4670
subst 4796 166 167 1045 4687
mp 4757 4795 4797
subst 4682 5 17 4798 4684
mp 37 1045 4799
intro 4800
= 4657 166
= 93 17
imp 4802 4803
imp 113 4804
+ 206 1
= 4806 17
imp 4807 80
all 4808
imp 4809 80
imp 4810 4663
all 4811
spec 172 17 1045
spec 4812 5 4813
spec 4805 1 4814
mp 98 4815 1045
mp 168 4816 1045
mp 37 1045 4817
intro 4818
mp 4756 4801 4819
intro 4820
dne 4821
intro 4822
gen 4823
gen 4824
gen 4825
mp 176 4755 4826
intro 4827
* 1 6
= 4829 0
= 108 1
= 108 109
= 1 5
refl 1
law 4834
subst 4833 1 0 1045 4835
+ 108 0
= 1 4837
+ 93 0
add0 93
law 4840
refl 4839
law 4842
subst 4838 4839 93 4841 4843
subst 4832 0 1 4836 4844
subst 4831 94 17 1045 4845
intro 4846
+ 61 1
= 4848 0
* 5 17
+ 4850 1
= 4851 0
imp 4852 136
spec 164 61 1045
spec 4853 1 4854
+ 4850 5
= 4856 1
* 5 127
= 1 4858
mulS 1 5
law 4860
refl 4829
law 4862
subst 4859 4829 4848 4861 4863
subst 4857 4829 0 1045 4864
mp 4849 4855 4865
mp 136 4847 4866
intro 4867
+ 4670 4829
+ 4670 0
= 4869 4870
+ 1 4858
+ 1 0
= 4872 4873
= 4858 0
imp 4874 4875
* 17 296
+ 1 4877
= 4878 13
= 4877 5
imp 4879 4880
all 4881
spec 46 4829 1045
spec 4882 0 4883
spec 4876 4670 4884
* 108 127
+ 4886 4858
= 4887 1
* 94 6
* 4604 127
= 4890 1
* 17 6
* 93 127
= 4893 1
+ 4886 0
= 1 4895
add0 4670
law 4897
refl 4870
law 4899
subst 4896 4870 4670 4898 4900
= 1 4886
refl 4670
law 4903
subst 4902 4670 4892 1045 4904
subst 4894 4670 4870 4901 4905
* 1 127
= 4890 4907
refl 4889
law 4909
subst 4908 94 17 1045 4910
subst 4891 4892 4870 4906 4911
* 5 93
+ 4913 93
+ 61 4914
+ 1 4915
= 1 4890
+ 1 93
* 4918 177
+ 5 108
* 4920 4707
= 4921 1
+ 1 61
+ 4923 4914
+ 5 4850
+ 4925 1
+ 5 4851
= 4926 4927
spec 23 1 1045
spec 22 61 4929
spec 4928 4914 4930
* 1 177
* 93 177
+ 4932 4933
* 5 4707
* 108 4707
+ 4935 4936
= 4937 1
+ 4923 4933
+ 4925 4936
= 4940 4926
= 4936 1
+ 93 4913
+ 1 108
= 109 4944
spec 15 93 1045
spec 4945 4913 4946
* 93 51
* 93 5
+ 4948 4949
* 108 51
* 108 17
+ 4951 4952
= 4953 1
+ 93 4949
+ 108 4952
= 4956 109
* 108 1
* 1 108
= 4958 4959
spec 63 93 1045
spec 4960 5 4961
refl 4955
law 4963
subst 4957 4949 4913 4962 4964
+ 1 4952
= 4953 4966
spec 53 93 1045
refl 4950
law 4969
subst 4967 4948 93 4968 4970
subst 4954 4955 4943 4965 4971
* 108 630
+ 4951 4958
= 4973 4974
* 206 8
* 206 5
* 206 1
+ 4977 4978
= 4976 4979
all 4980
spec 71 93 1045
spec 4981 51 4982
spec 4975 5 4983
subst 4942 4950 4943 4972 4984
subst 4942 4943 4914 4947 4985
refl 4939
law 4987
subst 4941 4933 4914 4986 4988
+ 1 4936
= 4937 4990
= 4935 1
+ 52 61
* 5 51
+ 4994 4850
+ 1 4850
= 4995 4996
spec 53 1 1045
refl 4993
law 4999
subst 4997 52 1 4998 5000
* 5 630
+ 4994 56
= 5002 5003
spec 71 1 1045
spec 70 51 5005
spec 5004 5 5006
subst 4992 4993 4923 5001 5007
refl 4934
law 5009
subst 4991 4932 4923 5008 5010
subst 4938 4939 4924 4989 5011
* 4920 1
+ 56 4958
= 5013 5014
spec 77 1 1045
spec 76 93 5016
spec 5015 177 5017
subst 4922 4934 4924 5012 5018
subst 4922 4924 4916 4931 5019
* 4918 6
* 4920 127
= 5022 5013
= 127 1
+ 5 51
= 25 42
spec 15 5 1045
spec 5026 51 5027
+ 17 51
= 1 5029
= 5029 1
+ 5 0
s 5032
+ 17 0
s 5034
= 5035 138
add0 5
law 5037
refl 5033
law 5039
subst 5036 5032 5 5038 5040
addS 5 0
law 5042
subst 5031 5033 6 5041 5043
refl 5025
law 5045
subst 5030 5025 6 5044 5046
subst 5024 5025 177 5028 5047
refl 5021
law 5049
subst 5023 6 177 5048 5050
spec 4945 1 4946
subst 4908 94 4918 5052 4910
subst 4891 5021 4919 5051 5053
subst 4891 4919 4916 5020 5054
subst 4917 4889 4916 5055 4910
+ 4914 4923
* 17 108
+ 5058 108
+ 5059 4925
= 5060 1
+ 61 93
+ 1 5062
+ 4913 5063
+ 4850 108
+ 5 5065
+ 5058 5066
= 5067 1
+ 4913 5062
+ 1 5069
+ 5058 5065
+ 5 5071
= 5072 8
+ 5058 4851
+ 5058 1
+ 4850 5075
= 5074 5076
* 93 206
+ 5078 8
+ 5078 1
+ 5 5080
= 5079 5081
all 5082
spec 34 4913 1045
spec 5083 61 5084
spec 5077 93 5085
refl 5070
law 5087
subst 5073 5069 4915 5086 5088
+ 5058 8
+ 5 5075
= 5090 5091
spec 5083 1 5084
spec 5092 5062 5093
subst 5068 5070 4916 5089 5094
+ 93 4923
+ 4913 5096
+ 108 4925
+ 5058 5098
= 5099 5075
= 5098 1
+ 93 61
+ 1 5102
+ 108 4850
+ 5 5104
= 5105 8
spec 4945 61 4946
refl 5103
law 5108
subst 5106 5102 5062 5107 5109
+ 108 8
+ 5 109
= 5111 5112
+ 206 8
+ 5 4806
= 5114 5115
all 5116
spec 34 93 1045
spec 5117 1 5118
spec 5113 61 5119
subst 5101 5103 5063 5110 5120
refl 5097
law 5122
subst 5100 5096 5063 5121 5123
+ 5059 1
+ 5058 109
= 5125 5126
+ 5078 5
+ 5128 1
= 5129 5079
all 5130
spec 23 4913 1045
spec 5131 93 5132
spec 5127 4923 5133
subst 5061 5097 5064 5124 5134
subst 5061 5064 4916 5095 5135
+ 4914 4829
+ 5059 4858
= 5138 5125
= 4858 1
= 4858 56
subst 5141 6 177 5048 4863
subst 5140 4932 4923 5008 5142
refl 5137
law 5144
subst 5139 4829 4923 5143 5145
= 4887 4872
= 4886 1
= 4886 4958
subst 5149 6 177 5048 4904
subst 5148 4933 4914 4986 5150
refl 4869
law 5152
subst 5147 4670 4914 5151 5153
subst 4888 5137 5057 5146 5154
subst 4888 5057 4916 5136 5155
subst 4888 4916 4889 5056 5156
subst 4888 4889 4870 4912 5157
mp 4871 4885 5158
mp 4830 4868 5159
mp 4803 1045 5160
intro 5161
gen 5162
mp 97 1045 5163
intro 5164
dne 5165
intro 5166
intro 5167
gen 5168
gen 5169
gen 5170
mp 173 4828 5171
intro 5172
+ 5 138
= 5174 0
= 138 0
imp 5175 5176
imp 163 5177
all 5178
= 4873 0
= 0 0
imp 5180 5181
ind 163
intro 4424
mp 5182 5183 5184
= 9 0
nz 8
law 5187
s 18
= 5189 1
+ 17 6
= 1 5191
addS 5 1
law 5193
refl 5174
law 5195
subst 5192 5174 9 5194 5196
subst 5190 5174 0 1045 5197
mp 5186 5188 5198
intro 5199
dne 5200
intro 5201
intro 5202
gen 5203
mp 5179 5185 5204
gen 5205
mp 165 5173 5206
intro 5207
spec 479 1 1045
+ 476 5
= 5210 1
= 1 93
= 1 114
refl 116
law 5214
subst 5213 116 17 1045 5215
refl 17
law 5217
subst 5212 17 116 5216 5218
= 5210 109
+ 51 4918
+ 93 138
+ 108 6
= 1 5223
= 5223 1
+ 93 630
+ 108 177
= 5227 1
+ 51 94
+ 51 4604
= 5230 630
refl 5229
law 5232
subst 5231 94 4918 5052 5233
+ 108 630
+ 51 109
= 5235 5236
spec 5117 51 5118
spec 5237 1 5238
subst 5228 5229 5221 5234 5239
= 5223 109
= 6 1
= 1 5025
= 5025 1
s 4873
= 5033 138
add0 1
law 5247
refl 5245
law 5249
subst 5246 4873 1 5248 5250
addS 1 0
law 5252
subst 5244 5245 138 5251 5253
refl 4741
law 5255
subst 5243 4741 138 5254 5256
subst 5242 4741 630 4745 5257
refl 5222
law 5259
subst 5241 138 630 5258 5260
subst 5225 5226 5221 5240 5261
subst 5224 5222 5221 5262 5260
+ 853 1
+ 51 108
+ 5265 5
= 5266 1
+ 5265 1
= 5268 5236
+ 177 1
+ 51 8
= 5270 5271
all 5272
spec 23 51 1045
spec 5273 93 5274
spec 5269 1 5275
subst 5267 5229 5221 5234 5276
= 5210 13
= 476 1
+ 93 51
spec 4945 51 4946
+ 108 51
= 1 5282
= 5282 1
s 4839
s 4837
= 5286 138
refl 5285
law 5288
subst 5287 4839 93 4841 5289
addS 93 0
law 5291
subst 5284 5285 296 5290 5292
refl 5280
law 5294
subst 5283 5280 296 5293 5295
subst 5279 5280 853 5281 5296
refl 297
law 5298
subst 5278 296 853 5297 5299
subst 5211 5264 5221 5277 5300
subst 5211 5221 5222 5263 5301
subst 5220 138 5 4685 5302
subst 5211 116 17 5219 5303
mp 4720 5209 5304
intro 5305
mp 481 1045 5306
intro 5307
gen 5308
mp 141 4653 5309
intro 5310
dne 5311
mp 4723 1045 5312
intro 5313
= 93 1
= 93 94
= 1 4839
add0 17
law 5318
refl 5034
law 5320
subst 5317 5034 17 5319 5321
subst 5316 0 1 4836 5322
subst 5315 25 5 1045 5323
mp 37 1045 5324
intro 5325
dne 5326
mp 4723 1045 5327
intro 5328
mp 137 5314 5329
intro 5330
dne 5331
mp 4723 1045 5332
intro 5333
gen 5334
mp 88 1045 5335
intro 5336
dne 5337
intro 5338
intro 5339
gen 5340
gen 5341
mp 161 5208 5342
intro 5343
imp 157 80
= 8 127
imp 5346 80
all 5347
imp 5348 80
imp 5345 5349
all 5350
imp 151 5351
all 5352
imp 83 80
imp 162 80
all 5355
imp 5356 80
imp 5354 5357
all 5358
ind 151
spec 83 1 1045
mp 83 1045 5361
intro 5362
dne 5363
intro 5364
gen 5365
mp 5359 5360 5366
= 25 296
imp 5368 80
all 5369
imp 5370 80
= 8 476
imp 5372 80
all 5373
imp 5374 80
spec 133 17 4739
imp 102 80
spec 4791 1 1045
= 477 5
imp 5379 80
all 5380
imp 5381 80
= 477 6
imp 5383 80
all 5384
imp 5385 80
imp 4785 5386
spec 134 17 1045
spec 5387 1 5388
mp 102 5389 1045
subst 5382 138 5 4685 5390
mp 4723 1045 5391
intro 5392
mp 5377 5378 5393
mp 3579 5376 5394
subst 5375 138 5 4685 5395
mp 5371 1045 5396
intro 5397
gen 5398
mp 141 4653 5399
intro 5400
dne 5401
mp 5349 1045 5402
intro 5403
= 8 296
imp 5405 80
all 5406
imp 5407 80
spec 83 6 1045
subst 5408 0 1 4836 5409
mp 5349 1045 5410
intro 5411
mp 137 5404 5412
intro 5413
dne 5414
intro 5415
gen 5416
intro 5417
gen 5418
mp 5353 5367 5419
mp 152 5344 5420
intro 5421
imp 5176 80
= 6 138
imp 5424 80
all 5425
imp 5426 80
imp 5423 5427
imp 143 5428
all 5429
imp 5181 80
= 0 138
imp 5432 80
all 5433
imp 5434 80
imp 5431 5435
ind 143
mp 5181 1045 4424
intro 5438
dne 5439
intro 5440
mp 5436 5437 5441
= 138 138
spec 5425 1 1045
refl 138
law 5445
mp 5443 5444 5446
intro 5447
intro 5448
intro 5449
gen 5450
mp 5430 5442 5451
mp 144 5422 5452
intro 5453
= 297 127
imp 5455 80
all 5456
imp 5457 80
spec 5456 1 1045
= 4579 138
= 1 116
refl 25
law 5462
subst 5461 25 5 1045 5463
subst 4682 5 25 5464 4684
= 4579 1
+ 51 42
s 25
= 1 4580
= 4580 1
+ 42 51
+ 5 93
+ 5472 51
= 5473 1
+ 1 4707
+ 5 630
= 5476 5271
spec 34 1 1045
spec 33 51 5478
spec 5477 17 5479
+ 1 5029
+ 5 5280
= 5482 8
= 94 4918
spec 15 17 1045
spec 5484 51 5485
refl 5481
law 5487
subst 5483 5029 4707 5486 5488
+ 5472 1
+ 5 94
= 5490 5491
spec 22 17 4929
spec 5492 51 5493
subst 5474 5481 5475 5489 5494
subst 5474 5475 5467 5480 5495
s 42
= 1 5473
+ 42 0
s 5499
+ 5472 0
s 5501
= 5502 138
add0 42
law 5504
refl 5500
law 5506
subst 5503 5499 42 5505 5507
addS 42 0
law 5509
subst 5474 5500 5497 5508 5510
refl 5471
law 5512
subst 5498 5471 5497 5511 5513
= 4580 138
spec 5484 1 5485
refl 5468
law 5517
subst 5515 25 42 5516 5518
subst 5470 5497 5471 5514 5519
subst 5470 5471 5467 5496 5520
subst 5469 5468 5467 5521 5518
+ 4707 1
+ 853 5
= 5524 1
+ 51 25
+ 51 116
= 5527 630
refl 5526
law 5529
subst 5528 25 42 5516 5530
= 5264 5229
spec 5273 17 5274
spec 5532 1 5533
subst 5525 5526 5467 5531 5534
= 4579 13
= 296 1
= 1 5280
= 5280 1
= 5285 138
refl 5035
law 5541
subst 5540 5034 17 5319 5542
addS 17 0
law 5544
subst 5539 5035 127 5543 5545
refl 5029
law 5547
subst 5538 5029 127 5546 5548
subst 5537 5029 4707 5486 5549
refl 128
law 5551
subst 5536 127 4707 5550 5552
subst 5466 5523 5467 5535 5553
subst 5466 5467 5468 5522 5554
subst 5460 25 5 5465 5555
mp 129 5459 5556
intro 5557
mp 5458 1045 5558
intro 5559
gen 5560
mp 88 1045 5561
intro 5562
dne 5563
intro 5564
gen 5565
gen 5566
mp 135 5454 5567
intro 5568
+ 3533 1
= 5570 114
imp 5571 80
all 5572
imp 5573 80
+ 4565 1
= 5575 3533
imp 5576 80
all 5577
imp 5578 80
+ 3533 8
= 5580 114
spec 5577 8 1045
+ 4565 18
= 5583 4918
= 1 206
+ 205 17
= 1 5586
refl 4613
law 5588
subst 5587 4613 108 1045 5589
refl 108
law 5591
subst 5585 108 4613 5590 5592
+ 5586 1
= 5583 5594
= 1 4604
refl 94
law 5597
subst 5596 94 17 1045 5598
subst 5212 17 94 5599 5218
= 5583 1
+ 93 206
+ 5 5602
+ 1 5603
+ 4613 94
+ 5586 4604
= 1 5606
= 5606 1
+ 5 206
+ 5609 4918
+ 17 205
+ 5611 4920
= 5612 1
+ 1 5602
+ 5 5614
+ 93 8
= 5616 5491
all 5617
spec 34 5 1045
spec 5618 1 5619
spec 32 5602 5620
+ 206 4918
+ 5 5622
+ 205 4920
+ 17 5624
= 5625 25
= 5624 1
+ 1 3533
+ 5 4565
= 5629 8
+ 205 1
+ 1 205
= 5631 5632
spec 15 206 1045
spec 5633 93 5634
refl 5628
law 5636
subst 5630 3533 5602 5635 5637
+ 205 8
+ 5 5631
= 5639 5640
+ 202 8
+ 202 1
+ 5 5643
= 5642 5644
all 5645
spec 34 206 1045
spec 5646 1 5647
spec 5641 93 5648
subst 5627 5628 5614 5638 5649
refl 5623
law 5651
subst 5626 5622 5614 5650 5652
+ 5611 1
+ 17 5631
= 5654 5655
+ 116 1
= 5657 5616
all 5658
spec 23 5 1045
spec 5659 206 5660
spec 5656 4918 5661
subst 5613 5623 5615 5653 5662
subst 5613 5615 5604 5621 5663
+ 5609 94
+ 5611 4604
= 5666 5654
refl 5665
law 5668
subst 5667 94 4918 5052 5669
+ 1 4604
= 5606 5671
spec 5633 5 5634
refl 5605
law 5674
subst 5672 4613 5609 5673 5675
subst 5608 5665 5610 5670 5676
subst 5608 5610 5604 5664 5677
subst 5607 5605 5604 5678 5675
+ 5602 13
+ 108 205
+ 5 17
+ 5681 5682
= 5683 1
+ 1 5609
+ 93 5685
+ 5 5611
+ 108 5687
= 5688 1
+ 93 5609
+ 1 5690
+ 108 5611
+ 5 5692
= 5693 8
+ 108 25
+ 17 109
= 5695 5696
spec 5117 5 5118
spec 5697 206 5698
refl 5691
law 5700
subst 5694 5690 5603 5699 5701
spec 5113 5609 5119
subst 5689 5691 5604 5702 5703
+ 206 13
+ 93 5705
+ 205 5682
+ 108 5707
= 5708 109
= 5707 1
+ 1 4613
+ 5 5586
= 5712 8
refl 5711
law 5714
subst 5713 4613 5609 5673 5715
spec 5641 5 5648
subst 5710 5711 5685 5716 5717
refl 5706
law 5719
subst 5709 5705 5685 5718 5720
+ 5681 1
+ 108 5631
= 5722 5723
+ 4613 1
= 5725 5114
all 5726
spec 23 93 1045
spec 5727 206 5728
spec 5724 13 5729
subst 5684 5706 5686 5721 5730
subst 5684 5686 5604 5704 5731
+ 5602 8
+ 5681 18
= 5734 5722
spec 5026 1 5027
refl 5733
law 5737
subst 5735 8 13 5736 5738
+ 1 18
= 5583 5740
refl 5580
law 5742
subst 5741 3533 5602 5635 5743
subst 5601 5733 5680 5739 5744
subst 5601 5680 5604 5732 5745
subst 5601 5604 5605 5679 5746
subst 5595 94 17 5600 5747
subst 5584 4613 108 5593 5748
mp 5581 5582 5749
intro 5750
mp 5579 1045 5751
intro 5752
gen 5753
mp 97 1045 5754
intro 5755
dne 5756
mp 5574 1045 5757
intro 5758
gen 5759
mp 112 1045 5760
intro 5761
dne 5762
intro 5763
intro 5764
gen 5765
gen 5766
gen 5767
gen 5768
mp 126 5569 5769
intro 5770
= 4806 93
imp 5772 80
all 5773
imp 5774 80
= 5111 17
spec 5773 8 1045
+ 206 18
= 5778 1
= 5778 13
= 1 108
+ 206 17
= 1 5782
refl 4604
law 5784
subst 5783 4604 93 1045 5785
refl 93
law 5787
subst 5781 93 4604 5786 5788
+ 1 4920
+ 4604 1
+ 5782 5
= 1 5792
= 5792 1
+ 4920 1
+ 17 206
+ 5796 5
= 5797 1
+ 5 4944
spec 32 108 5620
+ 17 4613
= 5801 25
+ 1 206
= 4806 5803
spec 15 108 1045
spec 5804 1 5805
refl 5112
law 5807
subst 5802 109 4944 5806 5808
+ 5796 1
+ 17 4806
= 5810 5811
spec 5659 108 5660
spec 5812 1 5813
subst 5798 5112 5799 5809 5814
subst 5798 5799 5790 5800 5815
= 5792 13
spec 5804 5 5805
refl 5791
law 5819
subst 5817 4604 4920 5818 5820
subst 5794 5795 5790 5816 5821
subst 5793 5791 5790 5822 5820
+ 108 13
+ 206 5682
= 5825 1
+ 5 5782
= 5827 8
refl 5671
law 5829
subst 5828 4604 4920 5818 5830
all 5641
spec 34 108 1045
spec 5832 1 5833
spec 5116 5 5834
subst 5826 5671 5790 5831 5835
= 5778 4806
refl 5111
law 5838
subst 5837 8 13 5736 5839
subst 5779 5824 5790 5836 5840
subst 5779 5790 5791 5823 5841
subst 5780 4604 93 5789 5842
subst 5779 94 17 5600 5843
mp 5776 5777 5844
intro 5845
mp 5775 1045 5846
intro 5847
gen 5848
mp 97 1045 5849
intro 5850
dne 5851
mp 4773 1045 5852
intro 5853
gen 5854
mp 97 1045 5855
intro 5856
dne 5857
intro 5858
intro 5859
gen 5860
gen 5861
gen 5862
mp 107 5771 5863
intro 5864
= 5032 1
spec 87 0 1045
= 5034 1
subst 5868 5 1 1045 5038
mp 5866 5867 5869
intro 5870
intro 5871
gen 5872
gen 5873
mp 92 5865 5874
intro 5875
spec 81 1 1045
spec 3 1 1045
mp 3 5877 5878
intro 5879
gen 5880
mp 84 5876 5881
intro 5882
* 343 5
= 5884 1
* 1 18
* 5 343
= 5887 1
* 1 17
+ 5889 61
+ 4913 4850
= 5891 1
+ 67 61
+ 4949 4850
+ 4949 1
= 5894 5895
spec 63 1 1045
spec 62 5 5897
refl 5893
law 5899
subst 5896 61 56 5898 5900
= 5891 4996
spec 62 17 5897
refl 5890
law 5904
subst 5902 5889 67 5903 5905
subst 5892 5893 74 5901 5906
* 5 94
+ 4913 56
= 5908 5909
spec 70 17 5005
spec 5910 5 5911
subst 5888 5890 74 5907 5912
* 343 1
* 1 343
= 5914 5915
spec 63 18 1045
spec 5916 1 5917
subst 5885 5886 74 5913 5918
gen 5919
gen 5920
gen 5921
mp 78 5883 5922
intro 5923
* 17 5174
+ 66 166
= 5925 5926
imp 69 5927
all 5928
* 5 4873
* 5 0
+ 56 5931
= 5930 5932
ind 69
* 17 5032
= 5935 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 5939 5940
* 17 0
= 1 5942
mul0 5
law 5944
refl 5931
law 5946
subst 5943 5931 0 5945 5947
refl 5938
law 5949
subst 5941 0 5931 5948 5950
= 1 5939
add0 56
law 5953
subst 5952 5938 56 5954 5950
subst 5937 5938 5932 5951 5955
= 5935 67
refl 5930
law 5958
subst 5957 4873 1 5248 5959
subst 5936 56 5932 5956 5960
mp 5933 5934 5961
* 93 5191
= 5963 1
* 17 9
* 93 5189
= 5966 1
+ 65 17
* 93 18
+ 5969 93
= 5970 1
+ 68 17
+ 352 4949
+ 5973 93
= 5974 1
+ 67 17
+ 66 5976
+ 4949 93
+ 352 5978
+ 352 1
= 5979 5980
mulS 17 1
law 5982
subst 4796 166 5976 5983 4687
refl 5977
law 5985
subst 5981 5976 166 5984 5986
+ 5973 1
+ 352 5895
= 5988 5989
* 108 93
+ 5991 5
+ 5992 1
+ 5991 8
= 5993 5994
all 5995
spec 23 66 1045
spec 5996 67 5997
spec 5990 17 5998
subst 5975 5977 5926 5987 5999
= 5970 4918
refl 5968
law 6002
subst 6001 65 68 1045 6003
subst 5971 5972 5926 6000 6004
mulS 17 8
law 6006
subst 5967 5968 5926 6005 6007
= 5963 4680
refl 5925
law 6010
subst 6009 5174 9 5194 6011
subst 5964 5965 5926 6008 6012
intro 6013
gen 6014
mp 5929 5962 6015
gen 6016
gen 6017
mp 72 5924 6018
intro 6019
* 138 5
= 167 6021
imp 62 6022
all 6023
* 1 0
= 6025 48
ind 62
= 5931 1
* 0 5
= 1 6029
spec 49 1 1045
refl 48
law 6032
subst 6030 48 0 6031 6033
mul0 1
law 6035
subst 6028 0 48 6034 6036
mp 6026 6027 6037
= 4892 1
+ 56 5
+ 66 17
= 6041 1
+ 61 5
* 6 17
= 1 6044
spec 59 1 1045
spec 58 5 6046
refl 6021
law 6048
subst 6045 6021 6043 6047 6049
= 6041 42
refl 6040
law 6052
subst 6051 56 61 1045 6053
subst 6042 6043 6021 6050 6054
mulS 5 1
law 6056
subst 6039 6040 6021 6055 6057
intro 6058
gen 6059
mp 6024 6038 6060
gen 6061
mp 64 6020 6062
intro 6063
* 6 138
+ 167 138
= 6065 6066
imp 58 6067
all 6068
* 138 0
+ 6025 0
= 6070 6071
ind 58
* 6 0
= 6074 1
+ 5931 0
= 1 6076
add0 6025
law 6078
refl 6071
law 6080
subst 6077 6071 6025 6079 6081
= 1 5931
refl 6025
law 6084
subst 6083 6025 0 6036 6085
subst 4415 6025 6071 6082 6086
mul0 138
law 6088
subst 6075 0 6071 6087 6089
mp 6072 6073 6090
* 127 6
= 6092 1
+ 55 6
* 127 5
+ 6095 127
= 6096 1
+ 57 6
+ 66 5
+ 6099 127
= 6100 1
+ 57 5
s 6102
+ 6099 17
s 6104
= 6105 1
+ 6040 1
s 6107
+ 6041 5
s 6109
= 6110 1
+ 6040 138
+ 6041 6
+ 1 6
= 6113 6114
= 1 4892
refl 167
law 6117
subst 6116 167 6040 6057 6118
refl 6112
law 6120
subst 6115 6040 167 6119 6121
= 1 6113
addS 6040 1
law 6124
subst 6123 6112 6108 6125 6121
subst 6111 6112 6066 6122 6126
= 6105 138
+ 6099 1
+ 5940 5
= 6129 6130
+ 352 5
+ 6132 1
+ 5980 5
= 6133 6134
all 6135
spec 29 56 1045
spec 6136 1 6137
spec 6131 5 6138
refl 6103
law 6140
subst 6128 6102 6107 6139 6141
subst 6106 6108 6066 6127 6142
addS 57 5
law 6144
subst 6101 6103 6066 6143 6145
+ 1 127
= 6096 6147
refl 6094
law 6149
subst 6148 55 57 1045 6150
subst 6097 6098 6066 6146 6151
mulS 6 1
law 6153
subst 6093 6094 6066 6152 6154
intro 6155
gen 6156
mp 6069 6091 6157
gen 6158
mp 60 6064 6159
intro 6160
= 4994 1
+ 6025 1
+ 5931 5
= 6164 1
= 6164 13
refl 6163
law 6167
subst 6166 6025 0 6036 6168
subst 6165 2 1 5878 6169
mulS 1 0
law 6171
subst 6162 6163 1 6170 6172
gen 6173
mp 54 6161 6174
intro 6175
= 4655 0
imp 49 6177
all 6178
* 0 0
= 6180 0
ind 49
mul0 0
law 6183
mp 6181 6182 6184
= 4673 1
+ 48 0
+ 6029 0
= 6188 1
add0 48
law 6190
subst 6189 48 0 1045 6191
mulS 0 1
law 6193
subst 6186 6187 0 6192 6194
intro 6195
gen 6196
mp 6179 6185 6197
mp 50 6176 6198
intro 6199
= 94 25
imp 6201 4803
= 109 8
imp 6203 760
all 6204
spec 40 17 1045
spec 6205 5 6206
spec 6202 1 6207
= 116 1
= 5472 1
spec 14 5 4744
subst 6210 13 8 6211 1045
subst 6209 42 8 6212 5516
mp 36 6208 6213
intro 6214
gen 6215
gen 6216
gen 6217
mp 47 6200 6218
intro 6219
+ 17 138
= 6221 5174
imp 6222 37
imp 38 6223
all 6224
= 5032 4873
imp 6226 85
ind 38
= 17 1
subst 5868 4873 1 5248 1045
= 1 5034
refl 5032
law 6232
subst 6231 5032 5 5038 6233
subst 6229 5032 1 6230 6234
intro 6235
mp 6227 6228 6236
= 5468 9
inj 25 8
law 6239
+ 93 6
= 6241 1
subst 6242 5174 9 5194 1045
= 1 6241
addS 17 1
law 6245
refl 6221
law 6247
subst 6244 6221 5468 6246 6248
subst 5470 6221 9 6243 6249
mp 6238 6240 6250
mp 36 1045 6251
intro 6252
intro 6253
gen 6254
mp 6225 6237 6255
gen 6256
gen 6257
mp 41 6220 6258
intro 6259
+ 93 18
= 6261 1
+ 343 5
= 6263 1
+ 5682 1
+ 17 93
+ 6266 1
+ 17 94
= 6267 6268
spec 5659 17 5660
spec 6269 1 6270
= 6263 13
spec 5484 5 5485
refl 19
law 6274
subst 6272 18 5682 6273 6275
subst 6264 6265 31 6271 6276
= 1 6263
+ 343 1
+ 93 25
= 6279 6280
= 5791 5111
all 6282
spec 23 17 1045
spec 6283 5 6284
spec 6281 1 6285
subst 6278 19 20 6286 6275
subst 6262 19 31 6277 6287
gen 6288
gen 6289
gen 6290
mp 35 6260 6291
intro 6292
+ 17 13
+ 116 17
= 1 6295
spec 6283 1 6284
spec 5658 5 6297
refl 26
law 6299
subst 6296 26 6294 6298 6300
= 6261 94
refl 20
law 6303
subst 6302 8 13 5736 6304
subst 6262 6294 26 6301 6305
subst 6264 20 26 6306 6286
gen 6307
gen 6308
gen 6309
mp 30 6293 6310
intro 6311
+ 18 138
+ 17 5174
= 6313 6314
imp 21 6315
all 6316
+ 8 0
+ 5 4873
= 6318 6319
ind 21
+ 18 0
= 6322 1
= 18 25
= 1 5032
refl 4873
law 6326
subst 6325 4873 1 5248 6327
refl 8
law 6329
subst 6324 1 4873 6328 6330
add0 8
law 6332
subst 6323 8 6319 6331 6333
mp 6320 6321 6334
+ 343 6
= 6336 1
s 19
s 6263
= 6339 1
s 20
s 6261
= 6342 1
+ 17 9
+ 93 5189
= 6345 94
refl 6344
law 6347
subst 6346 9 5174 5197 6348
= 1 6345
addS 17 8
law 6351
subst 6350 6344 6341 6352 6348
subst 6343 6344 6314 6349 6353
= 6339 138
refl 6338
law 6356
subst 6355 19 20 1045 6357
subst 6340 6341 6314 6354 6358
addS 18 1
law 6360
subst 6337 6338 6314 6359 6361
intro 6362
gen 6363
mp 6317 6335 6364
gen 6365
gen 6366
mp 24 6312 6367
intro 6368
+ 138 5
= 5174 6370
imp 14 6371
all 6372
= 4873 2
ind 14
+ 0 5
= 1 6376
refl 2
law 6378
subst 6377 2 1 5878 6379
subst 5866 1 2 6380 5248
mp 6374 6375 6381
= 5191 1
s 13
+ 6 17
= 1 6385
spec 11 1 1045
spec 10 5 6387
refl 6370
law 6389
subst 6386 6370 6384 6388 6390
= 5189 138
refl 9
law 6393
subst 6392 8 13 1045 6394
subst 5190 6384 6370 6391 6395
subst 6383 9 6370 6396 5194
intro 6397
gen 6398
mp 6373 6382 6399
gen 6400
mp 16 6369 6401
intro 6402
+ 6 138
s 5174
= 6404 6405
imp 10 6406
all 6407
+ 138 0
= 6409 5245
ind 10
+ 6 0
= 6412 1
subst 5424 1 4873 6328 5446
add0 138
law 6415
subst 6413 138 5245 6414 6416
mp 6410 6411 6417
+ 127 6
= 6419 1
s 7
+ 127 5
s 6422
= 6423 1
s 9
s 5189
= 6426 138
refl 6425
law 6428
subst 6427 9 5174 5197 6429
= 6423 138
refl 6421
law 6432
subst 6431 7 9 1045 6433
subst 6424 6425 6405 6430 6434
addS 6 1
law 6436
subst 6420 6421 6405 6435 6437
intro 6438
gen 6439
mp 6408 6418 6440
gen 6441
mp 12 6403 6442
intro 6443
+ 0 138
= 6445 138
imp 3 6446
all 6447
= 246 0
ind 3
add0 0
law 6451
mp 6449 6450 6452
+ 0 6
= 6454 1
s 2
s 6376
= 6457 138
refl 6456
law 6459
subst 6458 2 1 1045 6460
addS 0 1
law 6462
subst 6455 6456 138 6461 6463
intro 6464
gen 6465
mp 6448 6453 6466
mp 4 6444 6467"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((n6 * n7) = 0) → (((((n7 = 0) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8))) + n14) = (Nat.succ ((Nat.succ n6) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n6) * n13))) + ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8)))) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n14) + n17) = n6) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + n16)) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, ((((n15 = ((((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19)) * ((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19))) + (((n17 + n18) * (n17 + n18)) + n17))) → ((((n16 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) → (((((n21 * n22) = 0) → ((((((((n17 * n2) + (n18 * n3)) + ((n0 * ((n19 * n4) + (n20 * n5))) + (n1 * ((n20 * n4) + (n19 * n5))))) + n22) = ((((n18 * n2) + (n17 * n3)) + ((n1 * ((n19 * n4) + (n20 * n5))) + (n0 * ((n20 * n4) + (n19 * n5))))) + n21)) → (((((n23 * n24) = 0) → ((((((n17 * n4) + (n18 * n5)) + ((n19 * n2) + (n20 * n3))) + n24) = ((((n18 * n4) + (n17 * n5)) + ((n20 * n2) + (n19 * n3))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n6 = 0) → (((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n7) → False)) → False) → (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12))) + n18) = (Nat.succ ((Nat.succ n7) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12)))) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n18) + n21) = n7) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)) → False)) → False) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, ((((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) → ((((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) → (((((n25 * n26) = 0) → ((((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) → (((((n27 * n28) = 0) → ((((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 = n12) → ((((n9 = n13) → ((((n10 = n15) → ((n11 = n14) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n3) + n12) = n2) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n5) + n12) = n4) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n6) + n12) = n7) → False)) → False) → ((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n11) → False)) → False)))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∀ n11 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n11) = n2) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ n5) + n11) = n4) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n6) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((n10 + n11) = n9) → False)) → False))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n18) = n2) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n5) + n18) = n4) → False)) → False) → ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((n18 * n19) = 0) → (((n20 * n21) = 0) → ((((((n18 * n18) + (n19 * n19)) + ((n1 * ((n20 * n20) + (n21 * n21))) + (n0 * ((n21 * n20) + (n20 * n21))))) + 0) = ((((n19 * n18) + (n18 * n19)) + ((n0 * ((n20 * n20) + (n21 * n21))) + (n1 * ((n21 * n20) + (n20 * n21))))) + (Nat.succ 0))) → (((∀ n22 : Nat, ((((Nat.succ ((Nat.succ 0) + n19)) + n22) = n18) → False)) → False) → ((∀ n22 : Nat, ((((n2 + n3) + n22) = (n18 + n19)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → (((((n7 = 0) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10))) + n20) = (Nat.succ ((Nat.succ n6) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n6) * n19))) + ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10)))) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n20) + n23) = n6) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)) → False)) → False) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, ((((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) → ((((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → (((((n27 * n28) = 0) → ((((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) → (((((n29 * n30) = 0) → ((((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n6 = 0) → (((∀ n18 : Nat, ((((Nat.succ 0) + n18) = n7) → False)) → False) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n24 : Nat, ((((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n7) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n7) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))) → False)) → False) → False)) → False) → ((∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n24) + n27) = n7) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)) → False)) → False) → False)) → False) → ((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((∀ n33 : Nat, (((∀ n34 : Nat, ((((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → ((((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) → (((((n31 * n32) = 0) → ((((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) → (((((n33 * n34) = 0) → ((((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n10 = n18) → ((((n11 = n19) → ((((n12 = n21) → ((n13 = n20) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → (((((n9 = 0) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14))) + n20) = (Nat.succ ((Nat.succ n8) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n8) * n19))) + ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14)))) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n20) + n23) = n8) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)) → False)) → False) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, ((((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) → ((((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → (((((n27 * n28) = 0) → ((((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) → (((((n29 * n30) = 0) → ((((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n8 = 0) → (((∀ n18 : Nat, ((((Nat.succ 0) + n18) = n9) → False)) → False) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n24 : Nat, ((((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n9) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n9) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))) → False)) → False) → False)) → False) → ((∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n24) + n27) = n9) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)) → False)) → False) → False)) → False) → ((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((∀ n33 : Nat, (((∀ n34 : Nat, ((((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → ((((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) → (((((n31 * n32) = 0) → ((((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) → (((((n33 * n34) = 0) → ((((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n14 = n18) → ((((n15 = n19) → ((((n16 = n21) → ((n17 = n20) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → (((∀ n18 : Nat, ((((Nat.succ (n6 + n9)) + n18) = (n7 + n8)) → False)) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((∀ n18 : Nat, ((((Nat.succ (n12 + n17)) + n18) = (n13 + n16)) → False)) → False))))))))))))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((n6 * n7) = 0) → ((((n7 = 0) → (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n14 : Nat, (((Nat.succ ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8))) + n14) = (Nat.succ ((Nat.succ n6) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n6) * n13))) + ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8)))))) ∧ (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n14) + n17) = n6)) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + n16)))) → (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, ((n15 = ((((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19)) * ((((n17 + n18) * (n17 + n18)) + n17) + (((n19 + n20) * (n19 + n20)) + n19))) + (((n17 + n18) * (n17 + n18)) + n17))) ∧ ((n16 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) ∧ (((n21 * n22) = 0) ∧ ((((((n17 * n2) + (n18 * n3)) + ((n0 * ((n19 * n4) + (n20 * n5))) + (n1 * ((n20 * n4) + (n19 * n5))))) + n22) = ((((n18 * n2) + (n17 * n3)) + ((n1 * ((n19 * n4) + (n20 * n5))) + (n0 * ((n20 * n4) + (n19 * n5))))) + n21)) ∧ (((n23 * n24) = 0) ∧ (((((n17 * n4) + (n18 * n5)) + ((n19 * n2) + (n20 * n3))) + n24) = ((((n18 * n4) + (n17 * n5)) + ((n20 * n2) + (n19 * n3))) + n23)))))))))))))))))))))))))) ∧ ((n6 = 0) → ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n7)) → (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n18 : Nat, (((Nat.succ ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12))) + n18) = (Nat.succ ((Nat.succ n7) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12)))))) ∧ (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n18) + n21) = n7)) → (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)))) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, ((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) ∧ ((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) ∧ (((n25 * n26) = 0) ∧ ((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) ∧ (((n27 * n28) = 0) ∧ (((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27))))))))))))))))))))))))) → ((n8 = n12) ∧ ((n9 = n13) ∧ ((n10 = n15) ∧ (n11 = n14)))))))))))) → ((∃ n12 : Nat, (((Nat.succ n3) + n12) = n2)) → ((∃ n12 : Nat, (((Nat.succ n5) + n12) = n4)) → ((∃ n12 : Nat, (((Nat.succ n6) + n12) = n7)) → (∃ n12 : Nat, (((Nat.succ n10) + n12) = n11))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n11) = n2)) → ((∃ n11 : Nat, (((Nat.succ n5) + n11) = n4)) → ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n6)) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22))))))))))))))))))))))))) → (∃ n11 : Nat, ((n10 + n11) = n9)))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n18 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n18) = n2)) ∧ ((∃ n18 : Nat, (((Nat.succ n5) + n18) = n4)) ∧ (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((n18 * n19) = 0) → (((n20 * n21) = 0) → ((((((n18 * n18) + (n19 * n19)) + ((n1 * ((n20 * n20) + (n21 * n21))) + (n0 * ((n21 * n20) + (n20 * n21))))) + 0) = ((((n19 * n18) + (n18 * n19)) + ((n0 * ((n20 * n20) + (n21 * n21))) + (n1 * ((n21 * n20) + (n20 * n21))))) + (Nat.succ 0))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ 0) + n19)) + n22) = n18)) → (∃ n22 : Nat, (((n2 + n3) + n22) = (n18 + n19))))))))))))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((n7 = 0) → (∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n20 : Nat, (((Nat.succ ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10))) + n20) = (Nat.succ ((Nat.succ n6) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n6) * n19))) + ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10)))))) ∧ (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n20) + n23) = n6)) → (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)))) → (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, ((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) ∧ ((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ (((n27 * n28) = 0) ∧ ((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) ∧ (((n29 * n30) = 0) ∧ (((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)))))))))))))))))))))))))) ∧ ((n6 = 0) → ((∃ n18 : Nat, (((Nat.succ 0) + n18) = n7)) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n24 : Nat, (((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n7) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n7) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))))) ∧ (∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n24) + n27) = n7)) → (((∃ n27 : Nat, (((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)))) → (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (∃ n33 : Nat, (∃ n34 : Nat, ((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ ((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) ∧ (((n31 * n32) = 0) ∧ ((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) ∧ (((n33 * n34) = 0) ∧ (((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33))))))))))))))))))))))))) → ((n10 = n18) ∧ ((n11 = n19) ∧ ((n12 = n21) ∧ (n13 = n20)))))))))))) → ((((n9 = 0) → (∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n20 : Nat, (((Nat.succ ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14))) + n20) = (Nat.succ ((Nat.succ n8) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n8) * n19))) + ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14)))))) ∧ (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n20) + n23) = n8)) → (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)))) → (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, ((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) ∧ ((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ (((n27 * n28) = 0) ∧ ((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) ∧ (((n29 * n30) = 0) ∧ (((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)))))))))))))))))))))))))) ∧ ((n8 = 0) → ((∃ n18 : Nat, (((Nat.succ 0) + n18) = n9)) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n24 : Nat, (((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n9) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n9) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))))) ∧ (∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n24) + n27) = n9)) → (((∃ n27 : Nat, (((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)))) → (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (∃ n33 : Nat, (∃ n34 : Nat, ((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ ((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) ∧ (((n31 * n32) = 0) ∧ ((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) ∧ (((n33 * n34) = 0) ∧ (((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33))))))))))))))))))))))))) → ((n14 = n18) ∧ ((n15 = n19) ∧ ((n16 = n21) ∧ (n17 = n20)))))))))))) → ((∃ n18 : Nat, (((Nat.succ (n6 + n9)) + n18) = (n7 + n8))) → (((n7 = 0) → False) → ((n9 = 0) → (∃ n18 : Nat, (((Nat.succ (n12 + n17)) + n18) = (n13 + n16))))))))))))))))))))))))))))))))))) :=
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
