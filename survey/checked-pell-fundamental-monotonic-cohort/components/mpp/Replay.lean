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
  peanis_table% "v n15
v n14
* 0 1
z
= 2 3
v n13
v n12
* 5 6
= 7 3
v n11
v n10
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
s 10
+ 50 37
v n9
= 51 52
imp 53 40
all 54
imp 55 40
+ 32 3
* 57 57
+ 58 32
+ 3 3
* 60 60
+ 61 3
+ 59 62
* 63 63
+ 64 59
s 65
+ 66 37
v n1
* 32 68
s 69
= 67 70
imp 71 40
all 72
imp 73 40
v n2
* 37 70
+ 76 65
= 75 77
imp 78 40
all 79
imp 80 40
imp 81 40
imp 74 82
imp 83 40
+ 10 52
* 85 85
+ 86 10
v n8
v n7
+ 88 89
* 90 90
+ 91 88
+ 87 92
* 93 93
+ 94 87
s 95
+ 96 37
s 6
* 98 68
s 99
= 97 100
imp 101 40
all 102
imp 103 40
* 37 100
+ 105 95
= 75 106
imp 107 40
all 108
imp 109 40
imp 110 40
imp 104 111
imp 112 40
v n3
s 114
+ 115 37
= 116 0
imp 117 40
all 118
imp 119 40
s 75
+ 121 37
v n4
* 115 123
s 124
= 122 125
imp 126 40
all 127
imp 128 40
v n5
* 37 125
+ 131 75
= 130 132
imp 133 40
all 134
imp 135 40
imp 136 40
imp 129 137
imp 138 40
s 68
+ 140 37
s 115
* 142 123
s 143
= 141 144
imp 145 40
all 146
imp 147 40
* 37 144
+ 149 68
= 130 150
imp 151 40
all 152
imp 153 40
imp 154 40
imp 148 155
imp 156 40
v n6
+ 89 158
* 159 159
+ 160 89
+ 130 123
* 162 162
+ 163 130
+ 161 164
* 165 165
+ 166 161
= 52 167
+ 114 75
* 169 169
+ 170 114
+ 68 37
* 172 172
+ 173 68
+ 171 174
* 175 175
+ 176 171
= 88 177
* 114 75
= 179 3
v n26
* 89 181
v n25
* 158 183
+ 182 184
v n28
v n24
* 130 187
v n23
* 123 189
+ 188 190
* 186 191
v n27
* 123 187
* 130 189
+ 194 195
* 193 196
+ 192 197
+ 185 198
+ 199 75
* 158 181
* 89 183
+ 201 202
* 193 191
* 186 196
+ 204 205
+ 203 206
+ 207 114
= 200 208
* 68 37
= 210 3
* 89 187
* 158 189
+ 212 213
* 130 181
* 123 183
+ 215 216
+ 214 217
+ 218 37
* 158 187
* 89 189
+ 220 221
* 123 181
* 130 183
+ 223 224
+ 222 225
+ 226 68
= 219 227
imp 228 40
imp 211 229
imp 230 40
imp 231 40
imp 209 232
imp 233 40
imp 234 40
imp 180 235
imp 236 40
imp 237 40
imp 178 238
imp 239 40
imp 240 40
imp 168 241
imp 242 40
imp 243 40
all 244
imp 245 40
imp 246 40
all 247
imp 248 40
imp 249 40
all 250
imp 251 40
imp 252 40
all 253
imp 254 40
imp 255 40
all 256
imp 257 40
imp 258 40
all 259
imp 260 40
imp 261 40
all 262
imp 263 40
imp 264 40
all 265
imp 266 40
imp 157 267
imp 139 268
imp 120 269
all 270
all 271
all 272
imp 273 40
imp 113 274
imp 275 40
imp 276 40
imp 84 277
imp 278 40
imp 279 40
all 280
imp 281 40
imp 282 40
all 283
imp 284 40
+ 158 130
* 286 286
+ 287 158
+ 123 114
* 289 289
+ 290 123
+ 288 291
* 292 292
+ 293 288
s 294
+ 295 37
* 44 68
s 297
= 296 298
imp 299 40
all 300
imp 301 40
* 37 298
+ 303 294
= 75 304
imp 305 40
all 306
imp 307 40
imp 308 40
imp 302 309
imp 310 40
= 116 1
imp 312 40
all 313
imp 314 40
imp 315 269
all 316
all 317
all 318
imp 319 40
imp 311 320
imp 321 40
imp 322 40
imp 84 323
imp 324 40
imp 325 40
all 326
imp 327 40
imp 328 40
all 329
imp 330 40
+ 158 68
s 332
+ 333 37
+ 130 75
= 334 335
imp 336 40
all 337
imp 338 40
imp 331 339
imp 285 340
imp 56 341
imp 49 342
imp 43 343
imp 34 344
imp 12 345
imp 8 346
imp 4 347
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
all 360
all 361
all 362
all 363
v n17
v n16
* 365 366
= 367 3
* 0 0
* 1 1
+ 369 370
* 366 15
* 365 27
+ 372 373
+ 371 374
+ 375 3
* 1 0
+ 377 2
* 365 15
* 366 27
+ 379 380
+ 378 381
+ 382 32
= 376 383
+ 32 0
s 385
+ 386 37
= 387 366
imp 388 40
all 389
imp 390 40
s 5
+ 392 37
= 393 1
imp 394 40
all 395
imp 396 40
* 114 114
* 75 75
+ 398 399
v n20
* 68 68
* 37 37
+ 402 403
* 401 404
v n21
* 37 68
+ 407 210
* 406 408
+ 405 409
+ 400 410
+ 411 3
* 75 114
+ 413 179
* 406 404
* 401 408
+ 415 416
+ 414 417
+ 418 32
= 412 419
+ 32 114
s 421
+ 422 37
= 423 123
imp 424 40
all 425
imp 426 40
v n19
+ 401 428
+ 429 37
= 430 289
imp 431 40
all 432
imp 433 40
imp 427 434
imp 420 435
imp 211 436
imp 180 437
all 438
all 439
all 440
all 441
imp 442 40
imp 397 443
imp 444 40
imp 445 40
imp 391 446
imp 447 40
* 52 88
= 449 3
= 10 3
s 1
* 452 68
s 453
= 97 454
imp 455 40
all 456
imp 457 40
* 37 454
+ 459 95
= 75 460
imp 461 40
all 462
imp 463 40
imp 464 40
imp 458 465
imp 466 40
= 116 365
imp 468 40
all 469
imp 470 40
* 89 186
* 158 193
+ 472 473
v n30
* 475 217
v n29
* 477 225
+ 476 478
+ 474 479
+ 480 75
* 158 186
* 89 193
+ 482 483
* 477 217
* 475 225
+ 485 486
+ 484 487
+ 488 114
= 481 489
* 130 186
* 123 193
+ 491 492
+ 185 493
+ 494 37
* 123 186
* 130 193
+ 496 497
+ 203 498
+ 499 68
= 495 500
imp 501 40
imp 211 502
imp 503 40
imp 504 40
imp 490 505
imp 506 40
imp 507 40
imp 180 508
imp 509 40
imp 510 40
imp 178 511
imp 512 40
imp 513 40
imp 168 514
imp 515 40
imp 516 40
all 517
imp 518 40
imp 519 40
all 520
imp 521 40
imp 522 40
all 523
imp 524 40
imp 525 40
all 526
imp 527 40
imp 528 40
all 529
imp 530 40
imp 531 40
all 532
imp 533 40
imp 534 40
all 535
imp 536 40
imp 537 40
all 538
imp 539 40
imp 157 540
imp 139 541
imp 471 542
all 543
all 544
all 545
imp 546 40
imp 467 547
imp 548 40
imp 549 40
imp 84 550
imp 551 40
imp 552 40
all 553
imp 554 40
imp 555 40
all 556
imp 557 40
imp 451 558
= 9 3
+ 32 37
= 561 9
imp 562 40
all 563
imp 564 40
s 365
* 566 68
s 567
= 296 568
imp 569 40
all 570
imp 571 40
* 37 568
+ 573 294
= 75 574
imp 575 40
all 576
imp 577 40
imp 578 40
imp 572 579
imp 580 40
= 116 401
imp 582 40
all 583
imp 584 40
v n32
* 89 586
v n31
* 158 588
+ 587 589
v n34
* 130 475
* 123 477
+ 592 593
* 591 594
v n33
* 123 475
* 130 477
+ 597 598
* 596 599
+ 595 600
+ 590 601
+ 602 75
* 158 586
* 89 588
+ 604 605
* 596 594
* 591 599
+ 607 608
+ 606 609
+ 610 114
= 603 611
* 89 475
* 158 477
+ 613 614
* 130 586
* 123 588
+ 616 617
+ 615 618
+ 619 37
* 158 475
* 89 477
+ 621 622
* 123 586
* 130 588
+ 624 625
+ 623 626
+ 627 68
= 620 628
imp 629 40
imp 211 630
imp 631 40
imp 632 40
imp 612 633
imp 634 40
imp 635 40
imp 180 636
imp 637 40
imp 638 40
imp 178 639
imp 640 40
imp 641 40
imp 168 642
imp 643 40
imp 644 40
all 645
imp 646 40
imp 647 40
all 648
imp 649 40
imp 650 40
all 651
imp 652 40
imp 653 40
all 654
imp 655 40
imp 656 40
all 657
imp 658 40
imp 659 40
all 660
imp 661 40
imp 662 40
all 663
imp 664 40
imp 665 40
all 666
imp 667 40
imp 157 668
imp 139 669
imp 585 670
all 671
all 672
all 673
imp 674 40
imp 581 675
imp 676 40
imp 677 40
imp 84 678
imp 679 40
imp 680 40
all 681
imp 682 40
imp 683 40
all 684
imp 685 40
= 9 114
= 10 75
= 52 37
= 88 68
imp 690 40
imp 689 691
imp 692 40
imp 693 40
imp 688 694
imp 695 40
imp 696 40
imp 687 697
imp 698 40
imp 686 699
all 700
all 701
all 702
all 703
imp 565 704
imp 560 705
imp 706 40
imp 559 707
imp 708 40
= 88 3
= 296 100
imp 711 40
all 712
imp 713 40
+ 105 294
= 75 715
imp 716 40
all 717
imp 718 40
imp 719 40
imp 714 720
imp 721 40
imp 120 542
all 723
all 724
all 725
imp 726 40
imp 722 727
imp 728 40
imp 729 40
imp 84 730
imp 731 40
imp 732 40
all 733
imp 734 40
imp 735 40
all 736
imp 737 40
imp 710 738
= 52 3
= 561 52
imp 741 40
all 742
imp 743 40
s 0
* 745 68
s 746
= 296 747
imp 748 40
all 749
imp 750 40
* 37 747
+ 752 294
= 75 753
imp 754 40
all 755
imp 756 40
imp 757 40
imp 751 758
imp 759 40
v n18
= 116 761
imp 762 40
all 763
imp 764 40
imp 765 670
all 766
all 767
all 768
imp 769 40
imp 760 770
imp 771 40
imp 772 40
imp 84 773
imp 774 40
imp 775 40
all 776
imp 777 40
imp 778 40
all 779
imp 780 40
= 89 114
= 158 75
= 130 37
= 123 68
imp 785 40
imp 784 786
imp 787 40
imp 788 40
imp 783 789
imp 790 40
imp 791 40
imp 782 792
imp 793 40
imp 781 794
all 795
all 796
all 797
all 798
imp 744 799
imp 740 800
imp 801 40
imp 739 802
imp 803 40
+ 6 52
s 805
+ 806 37
+ 9 10
= 807 808
imp 809 40
all 810
imp 811 40
imp 710 339
imp 451 813
imp 812 814
imp 804 815
imp 709 816
imp 450 817
imp 12 818
imp 448 819
imp 384 820
imp 8 821
imp 4 822
imp 368 823
all 824
all 825
all 826
all 827
all 828
all 829
all 830
all 831
all 832
all 833
all 834
all 835
all 836
all 837
all 838
all 839
all 840
all 841
imp 364 842"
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
+ 5 25
= 20 26
all 27
all 28
all 29
= 5 1
= 25 5
bot
imp 32 33
all 34
imp 35 33
imp 31 36
all 37
all 38
v n3
+ 40 1
= 41 17
imp 42 33
all 43
imp 44 33
= 41 5
imp 46 33
all 47
imp 48 33
imp 36 49
imp 45 50
all 51
all 52
all 53
s 17
+ 55 1
= 56 6
imp 57 33
all 58
imp 59 33
imp 36 60
all 61
all 62
s 0
+ 64 5
s 65
+ 66 1
= 67 17
imp 68 33
all 69
imp 70 33
= 7 17
imp 72 33
all 73
imp 74 33
imp 71 75
all 76
all 77
v n15
v n14
* 79 80
= 81 0
v n13
v n12
* 83 84
= 85 0
v n11
v n10
* 87 88
= 89 0
* 83 83
* 84 84
+ 91 92
* 87 87
* 88 88
+ 94 95
* 80 96
* 88 87
+ 98 89
* 79 99
+ 97 100
+ 93 101
+ 102 0
* 84 83
+ 104 85
* 79 96
* 80 99
+ 106 107
+ 105 108
+ 109 64
= 103 110
+ 64 83
s 112
+ 113 1
= 114 80
imp 115 33
all 116
imp 117 33
s 87
+ 119 1
= 120 84
imp 121 33
all 122
imp 123 33
s 88
+ 125 1
v n9
= 126 127
imp 128 33
all 129
imp 130 33
+ 64 0
* 132 132
+ 133 64
+ 0 0
* 135 135
+ 136 0
+ 134 137
* 138 138
+ 139 134
s 140
+ 141 1
* 64 5
s 143
= 142 144
imp 145 33
all 146
imp 147 33
* 1 144
+ 149 140
= 17 150
imp 151 33
all 152
imp 153 33
imp 154 33
imp 148 155
imp 156 33
+ 88 127
* 158 158
+ 159 88
v n8
v n7
+ 161 162
* 163 163
+ 164 161
+ 160 165
* 166 166
+ 167 160
s 168
+ 169 1
s 84
* 171 5
s 172
= 170 173
imp 174 33
all 175
imp 176 33
* 1 173
+ 178 168
= 17 179
imp 180 33
all 181
imp 182 33
imp 183 33
imp 177 184
imp 185 33
s 40
+ 187 1
= 188 79
imp 189 33
all 190
imp 191 33
v n4
* 187 193
s 194
= 56 195
imp 196 33
all 197
imp 198 33
v n5
* 1 195
+ 201 17
= 200 202
imp 203 33
all 204
imp 205 33
imp 206 33
imp 199 207
imp 208 33
s 187
* 210 193
s 211
= 7 212
imp 213 33
all 214
imp 215 33
* 1 212
+ 217 5
= 200 218
imp 219 33
all 220
imp 221 33
imp 222 33
imp 216 223
imp 224 33
v n6
+ 162 226
* 227 227
+ 228 162
+ 200 193
* 230 230
+ 231 200
+ 229 232
* 233 233
+ 234 229
= 127 235
+ 40 17
* 237 237
+ 238 40
* 8 8
+ 240 5
+ 239 241
* 242 242
+ 243 239
= 161 244
* 40 17
= 246 0
v n26
* 162 248
v n25
* 226 250
+ 249 251
v n28
v n24
* 200 254
v n23
* 193 256
+ 255 257
* 253 258
v n27
* 193 254
* 200 256
+ 261 262
* 260 263
+ 259 264
+ 252 265
+ 266 17
* 226 248
* 162 250
+ 268 269
* 260 258
* 253 263
+ 271 272
+ 270 273
+ 274 40
= 267 275
* 5 1
= 277 0
* 162 254
* 226 256
+ 279 280
* 200 248
* 193 250
+ 282 283
+ 281 284
+ 285 1
* 226 254
* 162 256
+ 287 288
* 193 248
* 200 250
+ 290 291
+ 289 292
+ 293 5
= 286 294
imp 295 33
imp 278 296
imp 297 33
imp 298 33
imp 276 299
imp 300 33
imp 301 33
imp 247 302
imp 303 33
imp 304 33
imp 245 305
imp 306 33
imp 307 33
imp 236 308
imp 309 33
imp 310 33
all 311
imp 312 33
imp 313 33
all 314
imp 315 33
imp 316 33
all 317
imp 318 33
imp 319 33
all 320
imp 321 33
imp 322 33
all 323
imp 324 33
imp 325 33
all 326
imp 327 33
imp 328 33
all 329
imp 330 33
imp 331 33
all 332
imp 333 33
imp 225 334
imp 209 335
imp 192 336
all 337
all 338
all 339
imp 340 33
imp 186 341
imp 342 33
imp 343 33
imp 157 344
imp 345 33
imp 346 33
all 347
imp 348 33
imp 349 33
all 350
imp 351 33
+ 226 200
* 353 353
+ 354 226
+ 193 40
* 356 356
+ 357 193
+ 355 358
* 359 359
+ 360 355
s 361
+ 362 1
* 119 5
s 364
= 363 365
imp 366 33
all 367
imp 368 33
* 1 365
+ 370 361
= 17 371
imp 372 33
all 373
imp 374 33
imp 375 33
imp 369 376
imp 377 33
= 188 80
imp 379 33
all 380
imp 381 33
imp 382 336
all 383
all 384
all 385
imp 386 33
imp 378 387
imp 388 33
imp 389 33
imp 157 390
imp 391 33
imp 392 33
all 393
imp 394 33
imp 395 33
all 396
imp 397 33
+ 226 5
s 399
+ 400 1
+ 200 17
= 401 402
imp 403 33
all 404
imp 405 33
imp 398 406
imp 352 407
imp 131 408
imp 124 409
imp 118 410
imp 111 411
imp 90 412
imp 86 413
imp 82 414
all 415
all 416
all 417
all 418
all 419
all 420
all 421
all 422
all 423
all 424
all 425
all 426
all 427
all 428
all 429
all 430
imp 431 431
+ 64 79
s 433
+ 434 1
v n16
= 435 436
imp 437 33
all 438
imp 439 33
s 83
+ 441 1
= 442 80
imp 443 33
all 444
imp 445 33
* 40 40
* 17 17
+ 447 448
v n20
* 5 5
* 1 1
+ 451 452
* 450 453
v n21
* 1 5
+ 456 277
* 455 457
+ 454 458
+ 449 459
+ 460 0
* 17 40
+ 462 246
* 455 453
* 450 457
+ 464 465
+ 463 466
+ 467 64
= 461 468
+ 64 40
s 470
+ 471 1
= 472 193
imp 473 33
all 474
imp 475 33
v n19
+ 450 477
+ 478 1
= 479 356
imp 480 33
all 481
imp 482 33
imp 476 483
imp 469 484
imp 278 485
imp 247 486
all 487
all 488
all 489
all 490
imp 491 33
imp 446 492
imp 493 33
imp 494 33
imp 440 495
imp 496 33
s 79
+ 498 1
= 499 436
imp 500 33
all 501
imp 502 33
+ 171 1
= 504 88
imp 505 33
all 506
imp 507 33
s 80
* 509 5
s 510
= 170 511
imp 512 33
all 513
imp 514 33
* 1 511
+ 516 168
= 17 517
imp 518 33
all 519
imp 520 33
imp 521 33
imp 515 522
imp 523 33
v n17
= 188 525
imp 526 33
all 527
imp 528 33
* 162 253
* 226 260
+ 530 531
v n30
* 533 284
v n29
* 535 292
+ 534 536
+ 532 537
+ 538 17
* 226 253
* 162 260
+ 540 541
* 535 284
* 533 292
+ 543 544
+ 542 545
+ 546 40
= 539 547
* 200 253
* 193 260
+ 549 550
+ 252 551
+ 552 1
* 193 253
* 200 260
+ 554 555
+ 270 556
+ 557 5
= 553 558
imp 559 33
imp 278 560
imp 561 33
imp 562 33
imp 548 563
imp 564 33
imp 565 33
imp 247 566
imp 567 33
imp 568 33
imp 245 569
imp 570 33
imp 571 33
imp 236 572
imp 573 33
imp 574 33
all 575
imp 576 33
imp 577 33
all 578
imp 579 33
imp 580 33
all 581
imp 582 33
imp 583 33
all 584
imp 585 33
imp 586 33
all 587
imp 588 33
imp 589 33
all 590
imp 591 33
imp 592 33
all 593
imp 594 33
imp 595 33
all 596
imp 597 33
imp 225 598
imp 209 599
imp 529 600
all 601
all 602
all 603
imp 604 33
imp 524 605
imp 606 33
imp 607 33
imp 157 608
imp 609 33
imp 610 33
all 611
imp 612 33
imp 613 33
all 614
imp 615 33
= 363 173
imp 617 33
all 618
imp 619 33
+ 178 361
= 17 621
imp 622 33
all 623
imp 624 33
imp 625 33
imp 620 626
imp 627 33
imp 192 600
all 629
all 630
all 631
imp 632 33
imp 628 633
imp 634 33
imp 635 33
imp 157 636
imp 637 33
imp 638 33
all 639
imp 640 33
imp 641 33
all 642
imp 643 33
* 79 79
* 80 80
+ 645 646
* 436 93
* 525 105
+ 648 649
+ 647 650
+ 651 0
* 80 79
+ 653 81
* 525 93
* 436 105
+ 655 656
+ 654 657
+ 658 64
= 652 659
* 525 436
= 661 0
v n18
* 663 525
= 664 0
* 436 79
= 666 0
* 80 83
= 668 0
* 436 436
+ 670 645
+ 646 91
* 525 672
* 83 80
+ 674 668
* 663 675
+ 673 676
+ 671 677
+ 678 0
* 79 436
+ 680 666
* 663 672
* 525 675
+ 682 683
+ 681 684
+ 685 64
= 679 686
+ 64 436
s 688
+ 689 1
= 690 525
imp 691 33
all 692
imp 693 33
+ 509 1
= 695 79
imp 696 33
all 697
imp 698 33
= 442 87
imp 700 33
all 701
imp 702 33
+ 87 88
* 704 704
+ 705 87
+ 127 161
* 707 707
+ 708 127
+ 706 709
* 710 710
+ 711 706
s 712
+ 713 1
* 498 5
s 715
= 714 716
imp 717 33
all 718
imp 719 33
* 1 716
+ 721 712
= 17 722
imp 723 33
all 724
imp 725 33
imp 726 33
imp 720 727
imp 728 33
= 188 663
imp 730 33
all 731
imp 732 33
* 162 535
+ 734 540
v n31
+ 555 290
* 736 737
+ 550 282
* 533 739
+ 738 740
+ 735 741
+ 742 17
* 226 535
+ 744 530
* 533 737
* 736 739
+ 746 747
+ 745 748
+ 749 40
= 743 750
+ 541 268
* 200 535
+ 753 554
+ 752 754
+ 755 1
+ 531 249
* 193 535
+ 758 549
+ 757 759
+ 760 5
= 756 761
imp 762 33
imp 278 763
imp 764 33
imp 765 33
imp 751 766
imp 767 33
imp 768 33
imp 247 769
imp 770 33
imp 771 33
imp 245 772
imp 773 33
imp 774 33
imp 236 775
imp 776 33
imp 777 33
all 778
imp 779 33
imp 780 33
all 781
imp 782 33
imp 783 33
all 784
imp 785 33
imp 786 33
all 787
imp 788 33
imp 789 33
all 790
imp 791 33
imp 792 33
all 793
imp 794 33
imp 795 33
all 796
imp 797 33
imp 798 33
all 799
imp 800 33
imp 225 801
imp 209 802
imp 733 803
all 804
all 805
all 806
imp 807 33
imp 729 808
imp 809 33
imp 810 33
imp 157 811
imp 812 33
imp 813 33
all 814
imp 815 33
imp 816 33
all 817
imp 818 33
+ 200 40
* 820 820
+ 821 200
+ 229 822
* 823 823
+ 824 229
s 825
+ 826 1
* 441 5
s 828
= 827 829
imp 830 33
all 831
imp 832 33
* 1 829
+ 834 825
= 17 835
imp 836 33
all 837
imp 838 33
imp 839 33
imp 833 840
imp 841 33
= 188 436
imp 843 33
all 844
imp 845 33
imp 846 803
all 847
all 848
all 849
imp 850 33
imp 842 851
imp 852 33
imp 853 33
imp 157 854
imp 855 33
imp 856 33
all 857
imp 858 33
imp 859 33
all 860
imp 861 33
+ 162 5
s 863
+ 864 1
+ 226 40
= 865 866
imp 867 33
all 868
imp 869 33
imp 862 870
imp 819 871
imp 703 872
imp 699 873
imp 694 874
imp 687 875
imp 669 876
imp 667 877
imp 665 878
* 477 663
= 880 0
* 525 525
+ 882 670
* 663 647
* 477 654
+ 884 885
+ 883 886
+ 887 0
* 436 525
+ 889 661
* 477 647
* 663 654
+ 891 892
+ 890 893
+ 894 64
= 888 895
+ 64 525
s 897
+ 898 1
= 899 663
imp 900 33
all 901
imp 902 33
= 695 84
imp 904 33
all 905
imp 906 33
+ 84 87
* 908 908
+ 909 84
+ 910 160
* 911 911
+ 912 910
s 913
+ 914 1
s 436
* 916 5
s 917
= 915 918
imp 919 33
all 920
imp 921 33
* 1 918
+ 923 913
= 17 924
imp 925 33
all 926
imp 927 33
imp 928 33
imp 922 929
imp 930 33
= 188 477
imp 932 33
all 933
imp 934 33
* 162 533
+ 936 744
v n32
* 938 551
* 736 556
+ 939 940
+ 937 941
+ 942 17
* 226 533
+ 944 734
* 736 551
* 938 556
+ 946 947
+ 945 948
+ 949 40
= 943 950
* 200 533
+ 952 758
+ 532 953
+ 954 1
* 193 533
+ 956 753
+ 542 957
+ 958 5
= 955 959
imp 960 33
imp 278 961
imp 962 33
imp 963 33
imp 951 964
imp 965 33
imp 966 33
imp 247 967
imp 968 33
imp 969 33
imp 245 970
imp 971 33
imp 972 33
imp 236 973
imp 974 33
imp 975 33
all 976
imp 977 33
imp 978 33
all 979
imp 980 33
imp 981 33
all 982
imp 983 33
imp 984 33
all 985
imp 986 33
imp 987 33
all 988
imp 989 33
imp 990 33
all 991
imp 992 33
imp 993 33
all 994
imp 995 33
imp 996 33
all 997
imp 998 33
imp 225 999
imp 209 1000
imp 935 1001
all 1002
all 1003
all 1004
imp 1005 33
imp 931 1006
imp 1007 33
imp 1008 33
imp 157 1009
imp 1010 33
imp 1011 33
all 1012
imp 1013 33
imp 1014 33
all 1015
imp 1016 33
+ 165 358
* 1018 1018
+ 1019 165
s 1020
+ 1021 1
= 1022 511
imp 1023 33
all 1024
imp 1025 33
+ 516 1020
= 17 1027
imp 1028 33
all 1029
imp 1030 33
imp 1031 33
imp 1026 1032
imp 1033 33
imp 529 1001
all 1035
all 1036
all 1037
imp 1038 33
imp 1034 1039
imp 1040 33
imp 1041 33
imp 157 1042
imp 1043 33
imp 1044 33
all 1045
imp 1046 33
imp 1047 33
all 1048
imp 1049 33
+ 161 5
s 1051
+ 1052 1
+ 162 17
= 1053 1054
imp 1055 33
all 1056
imp 1057 33
imp 1050 1058
imp 1017 1059
imp 907 1060
imp 503 1061
imp 903 1062
imp 896 1063
imp 82 1064
imp 662 1065
imp 881 1066
all 1067
* 450 477
= 1069 0
* 663 663
+ 1071 882
* 477 671
* 450 681
+ 1073 1074
+ 1072 1075
+ 1076 0
* 525 663
+ 1078 664
* 450 671
* 477 681
+ 1080 1081
+ 1079 1082
+ 1083 64
= 1077 1084
+ 64 663
s 1086
+ 1087 1
= 1088 477
imp 1089 33
all 1090
imp 1091 33
+ 916 1
= 1093 525
imp 1094 33
all 1095
imp 1096 33
= 499 83
imp 1098 33
all 1099
imp 1100 33
+ 83 84
* 1102 1102
+ 1103 83
+ 1104 706
* 1105 1105
+ 1106 1104
s 1107
+ 1108 1
s 525
* 1110 5
s 1111
= 1109 1112
imp 1113 33
all 1114
imp 1115 33
* 1 1112
+ 1117 1107
= 17 1118
imp 1119 33
all 1120
imp 1121 33
imp 1122 33
imp 1116 1123
imp 1124 33
= 188 450
imp 1126 33
all 1127
imp 1128 33
* 162 736
+ 1130 944
v n33
* 1132 754
* 938 759
+ 1133 1134
+ 1131 1135
+ 1136 17
* 226 736
+ 1138 936
* 938 754
* 1132 759
+ 1140 1141
+ 1139 1142
+ 1143 40
= 1137 1144
* 200 736
+ 1146 956
+ 735 1147
+ 1148 1
* 193 736
+ 1150 952
+ 745 1151
+ 1152 5
= 1149 1153
imp 1154 33
imp 278 1155
imp 1156 33
imp 1157 33
imp 1145 1158
imp 1159 33
imp 1160 33
imp 247 1161
imp 1162 33
imp 1163 33
imp 245 1164
imp 1165 33
imp 1166 33
imp 236 1167
imp 1168 33
imp 1169 33
all 1170
imp 1171 33
imp 1172 33
all 1173
imp 1174 33
imp 1175 33
all 1176
imp 1177 33
imp 1178 33
all 1179
imp 1180 33
imp 1181 33
all 1182
imp 1183 33
imp 1184 33
all 1185
imp 1186 33
imp 1187 33
all 1188
imp 1189 33
imp 1190 33
all 1191
imp 1192 33
imp 225 1193
imp 209 1194
imp 1129 1195
all 1196
all 1197
all 1198
imp 1199 33
imp 1125 1200
imp 1201 33
imp 1202 33
imp 157 1203
imp 1204 33
imp 1205 33
all 1206
imp 1207 33
imp 1208 33
all 1209
imp 1210 33
+ 127 200
* 1212 1212
+ 1213 127
+ 1214 358
* 1215 1215
+ 1216 1214
s 1217
+ 1218 1
= 1219 716
imp 1220 33
all 1221
imp 1222 33
+ 721 1217
= 17 1224
imp 1225 33
all 1226
imp 1227 33
imp 1228 33
imp 1223 1229
imp 1230 33
imp 733 1195
all 1232
all 1233
all 1234
imp 1235 33
imp 1231 1236
imp 1237 33
imp 1238 33
imp 157 1239
imp 1240 33
imp 1241 33
all 1242
imp 1243 33
imp 1244 33
all 1245
imp 1246 33
+ 127 5
s 1248
+ 1249 1
+ 161 17
= 1250 1251
imp 1252 33
all 1253
imp 1254 33
imp 1247 1255
imp 1211 1256
imp 1101 1257
imp 1097 1258
imp 1092 1259
imp 1085 1260
imp 667 1261
imp 665 1262
imp 1070 1263
all 1264
all 1265
* 455 450
= 1267 0
* 477 477
+ 1269 1071
* 450 883
* 455 890
+ 1271 1272
+ 1270 1273
+ 1274 0
* 663 477
+ 1276 880
* 455 883
* 450 890
+ 1278 1279
+ 1277 1280
+ 1281 64
= 1275 1282
+ 64 477
s 1284
+ 1285 1
= 1286 450
imp 1287 33
all 1288
imp 1289 33
+ 1110 1
= 1291 663
imp 1292 33
all 1293
imp 1294 33
= 1093 80
imp 1296 33
all 1297
imp 1298 33
+ 80 83
* 1300 1300
+ 1301 80
+ 1302 910
* 1303 1303
+ 1304 1302
s 1305
+ 1306 1
s 663
* 1308 5
s 1309
= 1307 1310
imp 1311 33
all 1312
imp 1313 33
* 1 1310
+ 1315 1305
= 17 1316
imp 1317 33
all 1318
imp 1319 33
imp 1320 33
imp 1314 1321
imp 1322 33
= 188 455
imp 1324 33
all 1325
imp 1326 33
* 162 938
+ 1328 1138
v n34
* 1330 953
* 1132 957
+ 1331 1332
+ 1329 1333
+ 1334 17
* 226 938
+ 1336 1130
* 1132 953
* 1330 957
+ 1338 1339
+ 1337 1340
+ 1341 40
= 1335 1342
* 200 938
+ 1344 1150
+ 937 1345
+ 1346 1
* 193 938
+ 1348 1146
+ 945 1349
+ 1350 5
= 1347 1351
imp 1352 33
imp 278 1353
imp 1354 33
imp 1355 33
imp 1343 1356
imp 1357 33
imp 1358 33
imp 247 1359
imp 1360 33
imp 1361 33
imp 245 1362
imp 1363 33
imp 1364 33
imp 236 1365
imp 1366 33
imp 1367 33
all 1368
imp 1369 33
imp 1370 33
all 1371
imp 1372 33
imp 1373 33
all 1374
imp 1375 33
imp 1376 33
all 1377
imp 1378 33
imp 1379 33
all 1380
imp 1381 33
imp 1382 33
all 1383
imp 1384 33
imp 1385 33
all 1386
imp 1387 33
imp 1388 33
all 1389
imp 1390 33
imp 225 1391
imp 209 1392
imp 1327 1393
all 1394
all 1395
all 1396
imp 1397 33
imp 1323 1398
imp 1399 33
imp 1400 33
imp 157 1401
imp 1402 33
imp 1403 33
all 1404
imp 1405 33
imp 1406 33
all 1407
imp 1408 33
= 363 918
imp 1410 33
all 1411
imp 1412 33
+ 923 361
= 17 1414
imp 1415 33
all 1416
imp 1417 33
imp 1418 33
imp 1413 1419
imp 1420 33
imp 935 1393
all 1422
all 1423
all 1424
imp 1425 33
imp 1421 1426
imp 1427 33
imp 1428 33
imp 157 1429
imp 1430 33
imp 1431 33
all 1432
imp 1433 33
imp 1434 33
all 1435
imp 1436 33
+ 88 5
s 1438
+ 1439 1
+ 127 17
= 1440 1441
imp 1442 33
all 1443
imp 1444 33
imp 1437 1445
imp 1409 1446
imp 1299 1447
imp 1295 1448
imp 1290 1449
imp 1283 1450
imp 662 1451
imp 881 1452
imp 1268 1453
all 1454
all 1455
all 1456
v n22
* 1458 455
= 1459 0
* 450 450
+ 1461 1269
* 455 1072
* 1458 1079
+ 1463 1464
+ 1462 1465
+ 1466 0
* 477 450
+ 1468 1069
* 1458 1072
* 455 1079
+ 1470 1471
+ 1469 1472
+ 1473 64
= 1467 1474
+ 64 450
s 1476
+ 1477 1
= 1478 455
imp 1479 33
all 1480
imp 1481 33
+ 1308 1
= 1483 477
imp 1484 33
all 1485
imp 1486 33
= 1291 79
imp 1488 33
all 1489
imp 1490 33
+ 79 80
* 1492 1492
+ 1493 79
+ 83 162
* 1495 1495
+ 1496 83
+ 1494 1497
* 1498 1498
+ 1499 1494
s 1500
+ 1501 1
s 477
* 1503 5
s 1504
= 1502 1505
imp 1506 33
all 1507
imp 1508 33
* 1 1505
+ 1510 1500
= 17 1511
imp 1512 33
all 1513
imp 1514 33
imp 1515 33
imp 1509 1516
imp 1517 33
= 188 1458
imp 1519 33
all 1520
imp 1521 33
* 162 1132
+ 1523 1336
v n35
* 1525 1147
* 1330 1151
+ 1526 1527
+ 1524 1528
+ 1529 17
* 226 1132
+ 1531 1328
* 1330 1147
* 1525 1151
+ 1533 1534
+ 1532 1535
+ 1536 40
= 1530 1537
* 200 1132
+ 1539 1348
+ 1131 1540
+ 1541 1
* 193 1132
+ 1543 1344
+ 1139 1544
+ 1545 5
= 1542 1546
imp 1547 33
imp 278 1548
imp 1549 33
imp 1550 33
imp 1538 1551
imp 1552 33
imp 1553 33
imp 247 1554
imp 1555 33
imp 1556 33
imp 245 1557
imp 1558 33
imp 1559 33
imp 236 1560
imp 1561 33
imp 1562 33
all 1563
imp 1564 33
imp 1565 33
all 1566
imp 1567 33
imp 1568 33
all 1569
imp 1570 33
imp 1571 33
all 1572
imp 1573 33
imp 1574 33
all 1575
imp 1576 33
imp 1577 33
all 1578
imp 1579 33
imp 1580 33
all 1581
imp 1582 33
imp 1583 33
all 1584
imp 1585 33
imp 225 1586
imp 209 1587
imp 1522 1588
all 1589
all 1590
all 1591
imp 1592 33
imp 1518 1593
imp 1594 33
imp 1595 33
imp 157 1596
imp 1597 33
imp 1598 33
all 1599
imp 1600 33
imp 1601 33
all 1602
imp 1603 33
= 363 1112
imp 1605 33
all 1606
imp 1607 33
+ 1117 361
= 17 1609
imp 1610 33
all 1611
imp 1612 33
imp 1613 33
imp 1608 1614
imp 1615 33
imp 1129 1588
all 1617
all 1618
all 1619
imp 1620 33
imp 1616 1621
imp 1622 33
imp 1623 33
imp 157 1624
imp 1625 33
imp 1626 33
all 1627
imp 1628 33
imp 1629 33
all 1630
imp 1631 33
+ 87 5
s 1633
+ 1634 1
= 1635 402
imp 1636 33
all 1637
imp 1638 33
imp 1632 1639
imp 1604 1640
imp 1491 1641
imp 1487 1642
imp 1482 1643
imp 1475 1644
imp 665 1645
imp 1070 1646
imp 1460 1647
all 1648
all 1649
all 1650
all 1651
* 256 1458
= 1653 0
* 455 455
+ 1655 1461
* 1458 1270
* 256 1277
+ 1657 1658
+ 1656 1659
+ 1660 0
* 450 455
+ 1662 1267
* 256 1270
* 1458 1277
+ 1664 1665
+ 1663 1666
+ 1667 64
= 1661 1668
+ 64 455
s 1670
+ 1671 1
= 1672 1458
imp 1673 33
all 1674
imp 1675 33
+ 1503 1
= 1677 450
imp 1678 33
all 1679
imp 1680 33
= 1483 436
imp 1682 33
all 1683
imp 1684 33
+ 436 79
* 1686 1686
+ 1687 436
+ 1688 165
* 1689 1689
+ 1690 1688
s 1691
+ 1692 1
s 450
* 1694 5
s 1695
= 1693 1696
imp 1697 33
all 1698
imp 1699 33
* 1 1696
+ 1701 1691
= 17 1702
imp 1703 33
all 1704
imp 1705 33
imp 1706 33
imp 1700 1707
imp 1708 33
= 188 256
imp 1710 33
all 1711
imp 1712 33
* 162 1330
+ 1714 1531
v n36
* 1716 1345
* 1525 1349
+ 1717 1718
+ 1715 1719
+ 1720 17
* 226 1330
+ 1722 1523
* 1525 1345
* 1716 1349
+ 1724 1725
+ 1723 1726
+ 1727 40
= 1721 1728
* 200 1330
+ 1730 1543
+ 1329 1731
+ 1732 1
* 193 1330
+ 1734 1539
+ 1337 1735
+ 1736 5
= 1733 1737
imp 1738 33
imp 278 1739
imp 1740 33
imp 1741 33
imp 1729 1742
imp 1743 33
imp 1744 33
imp 247 1745
imp 1746 33
imp 1747 33
imp 245 1748
imp 1749 33
imp 1750 33
imp 236 1751
imp 1752 33
imp 1753 33
all 1754
imp 1755 33
imp 1756 33
all 1757
imp 1758 33
imp 1759 33
all 1760
imp 1761 33
imp 1762 33
all 1763
imp 1764 33
imp 1765 33
all 1766
imp 1767 33
imp 1768 33
all 1769
imp 1770 33
imp 1771 33
all 1772
imp 1773 33
imp 1774 33
all 1775
imp 1776 33
imp 225 1777
imp 209 1778
imp 1713 1779
all 1780
all 1781
all 1782
imp 1783 33
imp 1709 1784
imp 1785 33
imp 1786 33
imp 157 1787
imp 1788 33
imp 1789 33
all 1790
imp 1791 33
imp 1792 33
all 1793
imp 1794 33
= 363 1310
imp 1796 33
all 1797
imp 1798 33
+ 1315 361
= 17 1800
imp 1801 33
all 1802
imp 1803 33
imp 1804 33
imp 1799 1805
imp 1806 33
imp 1327 1779
all 1808
all 1809
all 1810
imp 1811 33
imp 1807 1812
imp 1813 33
imp 1814 33
imp 157 1815
imp 1816 33
imp 1817 33
all 1818
imp 1819 33
imp 1820 33
all 1821
imp 1822 33
imp 1823 406
imp 1795 1824
imp 1685 1825
imp 1681 1826
imp 1676 1827
imp 1669 1828
imp 881 1829
imp 1268 1830
imp 1654 1831
all 1832
all 1833
all 1834
all 1835
all 1836
* 254 256
= 1838 0
* 1458 1458
+ 1840 1655
* 256 1462
* 254 1469
+ 1842 1843
+ 1841 1844
+ 1845 0
* 455 1458
+ 1847 1459
* 254 1462
* 256 1469
+ 1849 1850
+ 1848 1851
+ 1852 64
= 1846 1853
+ 64 1458
s 1855
+ 1856 1
= 1857 256
imp 1858 33
all 1859
imp 1860 33
+ 1694 1
= 1862 455
imp 1863 33
all 1864
imp 1865 33
= 1677 525
imp 1867 33
all 1868
imp 1869 33
+ 525 127
* 1871 1871
+ 1872 525
+ 1873 165
* 1874 1874
+ 1875 1873
s 1876
+ 1877 1
s 455
* 1879 5
s 1880
= 1878 1881
imp 1882 33
all 1883
imp 1884 33
* 1 1881
+ 1886 1876
= 17 1887
imp 1888 33
all 1889
imp 1890 33
imp 1891 33
imp 1885 1892
imp 1893 33
= 188 254
imp 1895 33
all 1896
imp 1897 33
* 162 1525
+ 1899 1722
v n37
* 1901 1540
* 1716 1544
+ 1902 1903
+ 1900 1904
+ 1905 17
* 226 1525
+ 1907 1714
* 1716 1540
* 1901 1544
+ 1909 1910
+ 1908 1911
+ 1912 40
= 1906 1913
* 200 1525
+ 1915 1734
+ 1524 1916
+ 1917 1
* 193 1525
+ 1919 1730
+ 1532 1920
+ 1921 5
= 1918 1922
imp 1923 33
imp 278 1924
imp 1925 33
imp 1926 33
imp 1914 1927
imp 1928 33
imp 1929 33
imp 247 1930
imp 1931 33
imp 1932 33
imp 245 1933
imp 1934 33
imp 1935 33
imp 236 1936
imp 1937 33
imp 1938 33
all 1939
imp 1940 33
imp 1941 33
all 1942
imp 1943 33
imp 1944 33
all 1945
imp 1946 33
imp 1947 33
all 1948
imp 1949 33
imp 1950 33
all 1951
imp 1952 33
imp 1953 33
all 1954
imp 1955 33
imp 1956 33
all 1957
imp 1958 33
imp 1959 33
all 1960
imp 1961 33
imp 225 1962
imp 209 1963
imp 1898 1964
all 1965
all 1966
all 1967
imp 1968 33
imp 1894 1969
imp 1970 33
imp 1971 33
imp 157 1972
imp 1973 33
imp 1974 33
all 1975
imp 1976 33
imp 1977 33
all 1978
imp 1979 33
= 363 1505
imp 1981 33
all 1982
imp 1983 33
+ 1510 361
= 17 1985
imp 1986 33
all 1987
imp 1988 33
imp 1989 33
imp 1984 1990
imp 1991 33
imp 1522 1964
all 1993
all 1994
all 1995
imp 1996 33
imp 1992 1997
imp 1998 33
imp 1999 33
imp 157 2000
imp 2001 33
imp 2002 33
all 2003
imp 2004 33
imp 2005 33
all 2006
imp 2007 33
imp 2008 406
imp 1980 2009
imp 1870 2010
imp 1866 2011
imp 1861 2012
imp 1854 2013
imp 1070 2014
imp 1460 2015
imp 1839 2016
all 2017
all 2018
all 2019
all 2020
all 2021
all 2022
* 250 254
= 2024 0
* 256 256
+ 2026 1840
* 254 1656
* 250 1663
+ 2028 2029
+ 2027 2030
+ 2031 0
* 1458 256
+ 2033 1653
* 250 1656
* 254 1663
+ 2035 2036
+ 2034 2037
+ 2038 64
= 2032 2039
+ 64 256
s 2041
+ 2042 1
= 2043 254
imp 2044 33
all 2045
imp 2046 33
+ 1879 1
= 2048 1458
imp 2049 33
all 2050
imp 2051 33
= 1862 663
imp 2053 33
all 2054
imp 2055 33
s 1458
* 2057 5
s 2058
= 170 2059
imp 2060 33
all 2061
imp 2062 33
* 1 2059
+ 2064 168
= 17 2065
imp 2066 33
all 2067
imp 2068 33
imp 2069 33
imp 2063 2070
imp 2071 33
= 188 250
imp 2073 33
all 2074
imp 2075 33
* 162 1716
+ 2077 1907
v n38
* 2079 1731
* 1901 1735
+ 2080 2081
+ 2078 2082
+ 2083 17
* 226 1716
+ 2085 1899
* 1901 1731
* 2079 1735
+ 2087 2088
+ 2086 2089
+ 2090 40
= 2084 2091
* 200 1716
+ 2093 1919
+ 1715 2094
+ 2095 1
* 193 1716
+ 2097 1915
+ 1723 2098
+ 2099 5
= 2096 2100
imp 2101 33
imp 278 2102
imp 2103 33
imp 2104 33
imp 2092 2105
imp 2106 33
imp 2107 33
imp 247 2108
imp 2109 33
imp 2110 33
imp 245 2111
imp 2112 33
imp 2113 33
imp 236 2114
imp 2115 33
imp 2116 33
all 2117
imp 2118 33
imp 2119 33
all 2120
imp 2121 33
imp 2122 33
all 2123
imp 2124 33
imp 2125 33
all 2126
imp 2127 33
imp 2128 33
all 2129
imp 2130 33
imp 2131 33
all 2132
imp 2133 33
imp 2134 33
all 2135
imp 2136 33
imp 2137 33
all 2138
imp 2139 33
imp 225 2140
imp 209 2141
imp 2076 2142
all 2143
all 2144
all 2145
imp 2146 33
imp 2072 2147
imp 2148 33
imp 2149 33
imp 157 2150
imp 2151 33
imp 2152 33
all 2153
imp 2154 33
imp 2155 33
all 2156
imp 2157 33
= 363 1696
imp 2159 33
all 2160
imp 2161 33
+ 1701 361
= 17 2163
imp 2164 33
all 2165
imp 2166 33
imp 2167 33
imp 2162 2168
imp 2169 33
imp 1713 2142
all 2171
all 2172
all 2173
imp 2174 33
imp 2170 2175
imp 2176 33
imp 2177 33
imp 157 2178
imp 2179 33
imp 2180 33
all 2181
imp 2182 33
imp 2183 33
all 2184
imp 2185 33
imp 2186 406
imp 2158 2187
imp 2056 2188
imp 2052 2189
imp 2047 2190
imp 2040 2191
imp 1268 2192
imp 1654 2193
imp 2025 2194
all 2195
all 2196
all 2197
all 2198
all 2199
all 2200
all 2201
* 248 250
= 2203 0
* 254 254
+ 2205 2026
* 250 1841
* 248 1848
+ 2207 2208
+ 2206 2209
+ 2210 0
* 256 254
+ 2212 1838
* 248 1841
* 250 1848
+ 2214 2215
+ 2213 2216
+ 2217 64
= 2211 2218
+ 64 254
s 2220
+ 2221 1
= 2222 250
imp 2223 33
all 2224
imp 2225 33
+ 2057 1
= 2227 256
imp 2228 33
all 2229
imp 2230 33
= 2048 127
imp 2232 33
all 2233
imp 2234 33
s 256
* 2236 5
s 2237
= 170 2238
imp 2239 33
all 2240
imp 2241 33
* 1 2238
+ 2243 168
= 17 2244
imp 2245 33
all 2246
imp 2247 33
imp 2248 33
imp 2242 2249
imp 2250 33
= 188 248
imp 2252 33
all 2253
imp 2254 33
* 162 1901
+ 2256 2085
v n39
* 2258 1916
* 2079 1920
+ 2259 2260
+ 2257 2261
+ 2262 17
* 226 1901
+ 2264 2077
* 2079 1916
* 2258 1920
+ 2266 2267
+ 2265 2268
+ 2269 40
= 2263 2270
* 200 1901
+ 2272 2097
+ 1900 2273
+ 2274 1
* 193 1901
+ 2276 2093
+ 1908 2277
+ 2278 5
= 2275 2279
imp 2280 33
imp 278 2281
imp 2282 33
imp 2283 33
imp 2271 2284
imp 2285 33
imp 2286 33
imp 247 2287
imp 2288 33
imp 2289 33
imp 245 2290
imp 2291 33
imp 2292 33
imp 236 2293
imp 2294 33
imp 2295 33
all 2296
imp 2297 33
imp 2298 33
all 2299
imp 2300 33
imp 2301 33
all 2302
imp 2303 33
imp 2304 33
all 2305
imp 2306 33
imp 2307 33
all 2308
imp 2309 33
imp 2310 33
all 2311
imp 2312 33
imp 2313 33
all 2314
imp 2315 33
imp 2316 33
all 2317
imp 2318 33
imp 225 2319
imp 209 2320
imp 2255 2321
all 2322
all 2323
all 2324
imp 2325 33
imp 2251 2326
imp 2327 33
imp 2328 33
imp 157 2329
imp 2330 33
imp 2331 33
all 2332
imp 2333 33
imp 2334 33
all 2335
imp 2336 33
imp 382 2321
all 2338
all 2339
all 2340
imp 2341 33
imp 378 2342
imp 2343 33
imp 2344 33
imp 157 2345
imp 2346 33
imp 2347 33
all 2348
imp 2349 33
imp 2350 33
all 2351
imp 2352 33
imp 2353 406
imp 2337 2354
imp 2235 2355
imp 2231 2356
imp 2226 2357
imp 2219 2358
imp 1460 2359
imp 1839 2360
imp 2204 2361
all 2362
all 2363
all 2364
all 2365
all 2366
all 2367
all 2368
all 2369
* 260 248
= 2371 0
* 250 250
+ 2373 2205
* 248 2027
* 260 2034
+ 2375 2376
+ 2374 2377
+ 2378 0
* 254 250
+ 2380 2024
* 260 2027
* 248 2034
+ 2382 2383
+ 2381 2384
+ 2385 64
= 2379 2386
+ 64 250
s 2388
+ 2389 1
= 2390 248
imp 2391 33
all 2392
imp 2393 33
+ 2236 1
= 2395 254
imp 2396 33
all 2397
imp 2398 33
* 162 2079
+ 2400 2264
v n40
* 2402 2094
* 2258 2098
+ 2403 2404
+ 2401 2405
+ 2406 17
* 226 2079
+ 2408 2256
* 2258 2094
* 2402 2098
+ 2410 2411
+ 2409 2412
+ 2413 40
= 2407 2414
* 200 2079
+ 2416 2276
+ 2078 2417
+ 2418 1
* 193 2079
+ 2420 2272
+ 2086 2421
+ 2422 5
= 2419 2423
imp 2424 33
imp 278 2425
imp 2426 33
imp 2427 33
imp 2415 2428
imp 2429 33
imp 2430 33
imp 247 2431
imp 2432 33
imp 2433 33
imp 245 2434
imp 2435 33
imp 2436 33
imp 236 2437
imp 2438 33
imp 2439 33
all 2440
imp 2441 33
imp 2442 33
all 2443
imp 2444 33
imp 2445 33
all 2446
imp 2447 33
imp 2448 33
all 2449
imp 2450 33
imp 2451 33
all 2452
imp 2453 33
imp 2454 33
all 2455
imp 2456 33
imp 2457 33
all 2458
imp 2459 33
imp 2460 33
all 2461
imp 2462 33
imp 225 2463
imp 209 2464
imp 192 2465
all 2466
all 2467
all 2468
imp 2469 33
imp 186 2470
imp 2471 33
imp 2472 33
imp 157 2473
imp 2474 33
imp 2475 33
all 2476
imp 2477 33
imp 2478 33
all 2479
imp 2480 33
imp 382 2465
all 2482
all 2483
all 2484
imp 2485 33
imp 378 2486
imp 2487 33
imp 2488 33
imp 157 2489
imp 2490 33
imp 2491 33
all 2492
imp 2493 33
imp 2494 33
all 2495
imp 2496 33
imp 2497 406
imp 2481 2498
imp 131 2499
imp 2399 2500
imp 2394 2501
imp 2387 2502
imp 1654 2503
imp 2025 2504
imp 2372 2505
all 2506
all 2507
all 2508
all 2509
all 2510
all 2511
all 2512
all 2513
all 2514
* 253 260
= 2516 0
* 254 88
= 2518 0
* 248 248
+ 2520 2373
+ 2205 95
* 260 2522
* 88 254
+ 2524 2518
* 253 2525
+ 2523 2526
+ 2521 2527
+ 2528 0
* 250 248
+ 2530 2203
* 253 2522
* 260 2525
+ 2532 2533
+ 2531 2534
+ 2535 64
= 2529 2536
+ 64 248
s 2538
+ 2539 1
= 2540 260
imp 2541 33
all 2542
imp 2543 33
= 120 250
imp 2545 33
all 2546
imp 2547 33
* 162 2258
+ 2549 2408
v n41
+ 2272 257
* 2551 2552
+ 2276 262
* 2402 2554
+ 2553 2555
+ 2550 2556
+ 2557 17
* 226 2258
+ 2559 2400
* 2402 2552
* 2551 2554
+ 2561 2562
+ 2560 2563
+ 2564 40
= 2558 2565
+ 2256 280
* 200 2258
+ 2568 2420
+ 2567 2569
+ 2570 1
+ 2264 288
* 193 2258
+ 2573 2416
+ 2572 2574
+ 2575 5
= 2571 2576
imp 2577 33
imp 278 2578
imp 2579 33
imp 2580 33
imp 2566 2581
imp 2582 33
imp 2583 33
imp 247 2584
imp 2585 33
imp 2586 33
imp 245 2587
imp 2588 33
imp 2589 33
imp 236 2590
imp 2591 33
imp 2592 33
all 2593
imp 2594 33
imp 2595 33
all 2596
imp 2597 33
imp 2598 33
all 2599
imp 2600 33
imp 2601 33
all 2602
imp 2603 33
imp 2604 33
all 2605
imp 2606 33
imp 2607 33
all 2608
imp 2609 33
imp 2610 33
all 2611
imp 2612 33
imp 2613 33
all 2614
imp 2615 33
imp 225 2616
imp 209 2617
imp 192 2618
all 2619
all 2620
all 2621
imp 2622 33
imp 186 2623
imp 2624 33
imp 2625 33
imp 157 2626
imp 2627 33
imp 2628 33
all 2629
imp 2630 33
imp 2631 33
all 2632
imp 2633 33
imp 382 2618
all 2635
all 2636
all 2637
imp 2638 33
imp 378 2639
imp 2640 33
imp 2641 33
imp 157 2642
imp 2643 33
imp 2644 33
all 2645
imp 2646 33
imp 2647 33
all 2648
imp 2649 33
imp 2650 406
imp 2634 2651
imp 131 2652
imp 2548 2653
imp 2544 2654
imp 2537 2655
imp 2519 2656
imp 2204 2657
imp 2517 2658
all 2659
all 2660
all 2661
all 2662
all 2663
all 2664
all 2665
all 2666
all 2667
all 2668
* 535 253
= 2670 0
* 260 260
+ 2672 2520
* 253 96
* 535 99
+ 2674 2675
+ 2673 2676
+ 2677 0
* 248 260
+ 2679 2371
* 535 96
* 253 99
+ 2681 2682
+ 2680 2683
+ 2684 64
= 2678 2685
+ 64 260
s 2687
+ 2688 1
= 2689 253
imp 2690 33
all 2691
imp 2692 33
* 162 2402
+ 2694 2559
v n42
* 2696 258
* 2551 263
+ 2697 2698
+ 2695 2699
+ 2700 17
* 226 2402
+ 2702 2549
* 2551 258
* 2696 263
+ 2704 2705
+ 2703 2706
+ 2707 40
= 2701 2708
* 200 2402
+ 2710 2573
+ 281 2711
+ 2712 1
* 193 2402
+ 2714 2568
+ 289 2715
+ 2716 5
= 2713 2717
imp 2718 33
imp 278 2719
imp 2720 33
imp 2721 33
imp 2709 2722
imp 2723 33
imp 2724 33
imp 247 2725
imp 2726 33
imp 2727 33
imp 245 2728
imp 2729 33
imp 2730 33
imp 236 2731
imp 2732 33
imp 2733 33
all 2734
imp 2735 33
imp 2736 33
all 2737
imp 2738 33
imp 2739 33
all 2740
imp 2741 33
imp 2742 33
all 2743
imp 2744 33
imp 2745 33
all 2746
imp 2747 33
imp 2748 33
all 2749
imp 2750 33
imp 2751 33
all 2752
imp 2753 33
imp 2754 33
all 2755
imp 2756 33
imp 225 2757
imp 209 2758
imp 192 2759
all 2760
all 2761
all 2762
imp 2763 33
imp 186 2764
imp 2765 33
imp 2766 33
imp 157 2767
imp 2768 33
imp 2769 33
all 2770
imp 2771 33
imp 2772 33
all 2773
imp 2774 33
imp 382 2759
all 2776
all 2777
all 2778
imp 2779 33
imp 378 2780
imp 2781 33
imp 2782 33
imp 157 2783
imp 2784 33
imp 2785 33
all 2786
imp 2787 33
imp 2788 33
all 2789
imp 2790 33
imp 2791 406
imp 2775 2792
imp 131 2793
imp 124 2794
imp 2693 2795
imp 2686 2796
imp 90 2797
imp 2372 2798
imp 2671 2799
all 2800
all 2801
all 2802
all 2803
all 2804
all 2805
all 2806
all 2807
all 2808
all 2809
all 2810
* 533 535
= 2812 0
* 253 84
= 2814 0
* 253 253
+ 2816 92
* 533 99
+ 2681 2818
+ 2817 2819
+ 2820 0
* 84 253
+ 2822 2814
* 533 96
+ 2824 2675
+ 2823 2825
+ 2826 64
= 2821 2827
= 114 535
imp 2829 33
all 2830
imp 2831 33
* 162 2551
+ 2833 251
v n43
* 2835 258
+ 2836 2705
+ 2834 2837
+ 2838 17
* 226 2551
+ 2840 269
* 2835 263
+ 2697 2842
+ 2841 2843
+ 2844 40
= 2839 2845
* 200 2551
+ 2847 283
+ 281 2848
+ 2849 1
* 193 2551
+ 2851 291
+ 289 2852
+ 2853 5
= 2850 2854
imp 2855 33
imp 278 2856
imp 2857 33
imp 2858 33
imp 2846 2859
imp 2860 33
imp 2861 33
imp 247 2862
imp 2863 33
imp 2864 33
imp 245 2865
imp 2866 33
imp 2867 33
imp 236 2868
imp 2869 33
imp 2870 33
all 2871
imp 2872 33
imp 2873 33
all 2874
imp 2875 33
imp 2876 33
all 2877
imp 2878 33
imp 2879 33
all 2880
imp 2881 33
imp 2882 33
all 2883
imp 2884 33
imp 2885 33
all 2886
imp 2887 33
imp 2888 33
all 2889
imp 2890 33
imp 2891 33
all 2892
imp 2893 33
imp 225 2894
imp 209 2895
imp 192 2896
all 2897
all 2898
all 2899
imp 2900 33
imp 186 2901
imp 2902 33
imp 2903 33
imp 157 2904
imp 2905 33
imp 2906 33
all 2907
imp 2908 33
imp 2909 33
all 2910
imp 2911 33
imp 382 2896
all 2913
all 2914
all 2915
imp 2916 33
imp 378 2917
imp 2918 33
imp 2919 33
imp 157 2920
imp 2921 33
imp 2922 33
all 2923
imp 2924 33
imp 2925 33
all 2926
imp 2927 33
imp 2928 406
imp 2912 2929
imp 131 2930
imp 124 2931
imp 2832 2932
imp 2828 2933
imp 90 2934
imp 2815 2935
imp 2813 2936
all 2937
all 2938
all 2939
all 2940
all 2941
all 2942
all 2943
all 2944
all 2945
all 2946
all 2947
all 2948
* 736 533
= 2950 0
* 736 99
+ 2824 2952
+ 93 2953
+ 2954 0
* 736 96
+ 2956 2818
+ 105 2957
+ 2958 64
= 2955 2959
v n44
* 2961 258
+ 2962 2842
+ 252 2963
+ 2964 17
* 2961 263
+ 2836 2966
+ 270 2967
+ 2968 40
= 2965 2969
imp 2970 299
imp 2971 33
imp 2972 33
imp 247 2973
imp 2974 33
imp 2975 33
imp 245 2976
imp 2977 33
imp 2978 33
imp 236 2979
imp 2980 33
imp 2981 33
all 2982
imp 2983 33
imp 2984 33
all 2985
imp 2986 33
imp 2987 33
all 2988
imp 2989 33
imp 2990 33
all 2991
imp 2992 33
imp 2993 33
all 2994
imp 2995 33
imp 2996 33
all 2997
imp 2998 33
imp 2999 33
all 3000
imp 3001 33
imp 3002 33
all 3003
imp 3004 33
imp 225 3005
imp 209 3006
imp 192 3007
all 3008
all 3009
all 3010
imp 3011 33
imp 186 3012
imp 3013 33
imp 3014 33
imp 157 3015
imp 3016 33
imp 3017 33
all 3018
imp 3019 33
imp 3020 33
all 3021
imp 3022 33
imp 382 3007
all 3024
all 3025
all 3026
imp 3027 33
imp 378 3028
imp 3029 33
imp 3030 33
imp 157 3031
imp 3032 33
imp 3033 33
all 3034
imp 3035 33
imp 3036 33
all 3037
imp 3038 33
imp 3039 406
imp 3023 3040
imp 131 3041
imp 124 3042
imp 118 3043
imp 2960 3044
imp 90 3045
imp 86 3046
imp 2951 3047
all 3048
all 3049
all 3050
all 3051
all 3052
all 3053
all 3054
all 3055
all 3056
all 3057
all 3058
all 3059
all 3060
* 938 80
= 3062 0
* 938 99
+ 97 3064
+ 93 3065
+ 3066 0
* 938 96
+ 3068 107
+ 105 3069
+ 3070 64
= 3067 3071
v n45
* 3073 258
+ 3074 264
+ 252 3075
+ 3076 17
* 3073 263
+ 271 3078
+ 270 3079
+ 3080 40
= 3077 3081
imp 3082 299
imp 3083 33
imp 3084 33
imp 247 3085
imp 3086 33
imp 3087 33
imp 245 3088
imp 3089 33
imp 3090 33
imp 236 3091
imp 3092 33
imp 3093 33
all 3094
imp 3095 33
imp 3096 33
all 3097
imp 3098 33
imp 3099 33
all 3100
imp 3101 33
imp 3102 33
all 3103
imp 3104 33
imp 3105 33
all 3106
imp 3107 33
imp 3108 33
all 3109
imp 3110 33
imp 3111 33
all 3112
imp 3113 33
imp 3114 33
all 3115
imp 3116 33
imp 225 3117
imp 209 3118
imp 192 3119
all 3120
all 3121
all 3122
imp 3123 33
imp 186 3124
imp 3125 33
imp 3126 33
imp 157 3127
imp 3128 33
imp 3129 33
all 3130
imp 3131 33
imp 3132 33
all 3133
imp 3134 33
imp 382 3119
all 3136
all 3137
all 3138
imp 3139 33
imp 378 3140
imp 3141 33
imp 3142 33
imp 157 3143
imp 3144 33
imp 3145 33
all 3146
imp 3147 33
imp 3148 33
all 3149
imp 3150 33
imp 3151 406
imp 3135 3152
imp 131 3153
imp 124 3154
imp 118 3155
imp 3072 3156
imp 90 3157
imp 86 3158
imp 3063 3159
all 3160
all 3161
all 3162
all 3163
all 3164
all 3165
all 3166
all 3167
all 3168
all 3169
all 3170
all 3171
all 3172
all 3173
hyp
mp 431 3175 3175
spec 430 525 3176
spec 3174 436 3177
spec 3061 79 3178
spec 2949 80 3179
spec 2811 83 3180
spec 2669 84 3181
spec 2515 87 3182
spec 2370 127 3183
spec 2202 162 3184
spec 2023 226 3185
spec 1837 200 3186
spec 1652 193 3187
spec 1457 40 3188
spec 1266 17 3189
spec 1068 5 3190
spec 879 1 3191
mp 662 3192 3175
mp 82 3193 3175
mp 86 3194 3175
mp 660 3195 3175
mp 440 3196 3175
mp 446 3197 3175
mp 508 3198 3175
mp 616 3199 3175
mp 644 3200 3175
intro 3201
= 161 0
imp 3203 644
= 127 0
+ 64 1
= 3206 127
imp 3207 33
all 3208
imp 3209 33
= 363 716
imp 3211 33
all 3212
imp 3213 33
+ 721 361
= 17 3215
imp 3216 33
all 3217
imp 3218 33
imp 3219 33
imp 3214 3220
imp 3221 33
imp 733 1393
all 3223
all 3224
all 3225
imp 3226 33
imp 3222 3227
imp 3228 33
imp 3229 33
imp 157 3230
imp 3231 33
imp 3232 33
all 3233
imp 3234 33
imp 3235 33
all 3236
imp 3237 33
= 162 40
= 226 17
= 200 1
= 193 5
imp 3242 33
imp 3241 3243
imp 3244 33
imp 3245 33
imp 3240 3246
imp 3247 33
imp 3248 33
imp 3239 3249
imp 3250 33
imp 3238 3251
all 3252
all 3253
all 3254
all 3255
imp 3210 3256
imp 3205 3257
imp 3258 33
imp 3204 3259
mp 3204 3175 3175
intro 3261
intro 3262
mp 3260 3175 3263
intro 3264
dne 3265
mp 3203 3266 3175
mp 644 3202 3267
intro 3268
= 88 0
imp 3270 616
= 87 0
= 3206 87
imp 3273 33
all 3274
imp 3275 33
imp 1129 1393
all 3277
all 3278
all 3279
imp 3280 33
imp 1616 3281
imp 3282 33
imp 3283 33
imp 157 3284
imp 3285 33
imp 3286 33
all 3287
imp 3288 33
imp 3289 33
all 3290
imp 3291 33
= 87 40
= 88 17
= 127 1
= 161 5
imp 3296 33
imp 3295 3297
imp 3298 33
imp 3299 33
imp 3294 3300
imp 3301 33
imp 3302 33
imp 3293 3303
imp 3304 33
imp 3292 3305
all 3306
all 3307
all 3308
all 3309
imp 3276 3310
imp 3272 3311
imp 3312 33
imp 3271 3313
mp 3271 3175 3175
intro 3315
intro 3316
mp 3314 3175 3317
intro 3318
dne 3319
mp 3270 3320 3175
mp 616 3269 3321
intro 3322
+ 84 127
s 3324
+ 3325 1
= 3326 88
imp 3327 33
all 3328
imp 3329 33
= 504 3325
imp 3331 33
all 3332
imp 3333 33
+ 83 88
s 3335
= 442 3336
imp 3337 33
all 3338
imp 3339 33
+ 3336 1
= 3341 5
imp 3342 33
all 3343
imp 3344 33
= 442 5
imp 3346 33
all 3347
imp 3348 33
imp 3345 3349
imp 3340 3350
= 695 17
imp 3352 33
all 3353
imp 3354 33
= 695 5
imp 3356 33
all 3357
imp 3358 33
imp 36 3359
imp 3355 3360
all 3361
+ 87 161
s 3363
spec 53 119 3175
spec 3362 3364 3365
spec 3351 127 3366
= 119 3364
= 171 1
imp 3369 3349
spec 38 119 3175
spec 3370 3364 3371
+ 84 1
s 3373
= 171 3374
= 1 127
refl 161
law 3377
subst 3376 161 0 3175 3378
+ 64 87
+ 87 0
s 3381
+ 84 0
s 3383
= 1 3384
= 3384 1
+ 87 64
+ 1 84
= 3373 3388
spec 15 87 3175
spec 3389 64 3390
+ 84 64
= 1 3392
= 3392 1
s 1
= 3384 3395
add0 87
law 3397
refl 3382
law 3399
subst 3396 3381 87 3398 3400
addS 87 0
law 3402
subst 3394 3382 119 3401 3403
refl 3387
law 3405
subst 3393 3387 119 3404 3406
subst 3386 119 3387 3407 3401
subst 3386 3387 3380 3391 3408
subst 3385 3382 3380 3409 3400
subst 3369 3387 3380 3391 3407
subst 3369 3380 3382 3410 3411
subst 3375 0 161 3379 3412
mp 3368 3372 3413
mp 3334 3367 3414
+ 704 1
= 3416 88
imp 3417 33
all 3418
imp 3419 33
= 3326 704
imp 3421 33
all 3422
imp 3423 33
= 3341 908
imp 3425 33
all 3426
imp 3427 33
+ 908 1
= 3429 5
imp 3430 33
all 3431
imp 3432 33
imp 3433 3345
imp 3428 3434
+ 80 87
s 3436
+ 3437 1
= 3438 17
imp 3439 33
all 3440
imp 3441 33
= 3438 5
imp 3443 33
all 3444
imp 3445 33
imp 36 3446
imp 3442 3447
all 3448
spec 53 3364 3175
spec 3449 158 3450
spec 3435 127 3451
mp 3424 3452 3175
= 158 127
= 704 1
imp 3455 3433
spec 38 158 3175
spec 3456 127 3457
+ 1 88
= 3459 88
= 1 87
refl 88
law 3462
subst 3461 88 0 3175 3463
spec 3 127 3175
subst 3460 0 88 3464 3465
mp 3454 3458 3466
mp 3420 3453 3467
mp 3330 3415 3468
mp 508 3323 3469
intro 3470
= 67 525
imp 3472 33
all 3473
imp 3474 33
= 7 525
imp 3476 33
all 3477
imp 3478 33
imp 3475 3479
spec 77 79 3175
spec 3480 80 3481
mp 440 3482 3175
mp 503 3471 3483
intro 3484
mp 491 3175 3175
intro 3486
intro 3487
mp 493 3175 3488
intro 3489
dne 3490
mp 491 3485 3491
intro 3492
mp 446 3175 3175
intro 3494
intro 3495
mp 493 3175 3496
intro 3497
dne 3498
mp 446 3493 3499
intro 3500
mp 494 3175 3175
intro 3502
intro 3503
mp 496 3175 3504
intro 3505
dne 3506
mp 494 3501 3507
intro 3508
mp 440 3175 3175
intro 3510
intro 3511
mp 496 3175 3512
intro 3513
dne 3514
mp 440 3509 3515
intro 3516
mp 497 3517 3175
intro 3518
intro 3519
intro 3520
intro 3521
intro 3522
intro 3523
intro 3524
intro 3525
intro 3526
intro 3527
intro 3528
intro 3529
gen 3530
gen 3531
gen 3532
gen 3533
gen 3534
gen 3535
gen 3536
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
intro 3548
intro 3549
intro 3175
mp 432 3550 3551
intro 3552
= 7 66
imp 3554 33
all 3555
imp 3556 33
+ 64 17
s 3558
= 56 3559
imp 3560 33
all 3561
imp 3562 33
+ 3559 1
= 3564 5
imp 3565 33
all 3566
imp 3567 33
= 56 5
imp 3569 33
all 3570
imp 3571 33
imp 3568 3572
imp 3563 3573
= 188 17
imp 3575 33
all 3576
imp 3577 33
= 188 5
imp 3579 33
all 3580
imp 3581 33
imp 36 3582
imp 3578 3583
all 3584
s 3206
spec 53 3395 3175
spec 3585 3586 3587
spec 3574 5 3588
= 8 65
imp 3590 33
all 3591
imp 3592 33
spec 62 1 3175
spec 61 3206 3594
+ 1 64
= 3596 3206
spec 3591 64 3175
spec 15 1 3175
spec 14 64 3599
mp 3597 3598 3600
intro 3601
mp 3593 3595 3602
mp 3557 3589 3603
mp 71 3604 3175
intro 3605
gen 3606
gen 3607
mp 78 3553 3608
intro 3609
= 188 55
imp 3611 33
all 3612
imp 3613 33
spec 3612 1 3175
+ 187 5
= 3616 3395
= 1 17
+ 40 5
= 1 3619
refl 25
law 3621
subst 3620 25 5 3175 3622
refl 5
law 3624
subst 3618 5 25 3623 3625
= 3616 1
+ 1 17
+ 64 3628
s 25
s 3619
= 1 3631
= 3631 1
+ 3628 64
+ 5 40
+ 3635 64
= 3636 1
+ 1 3558
+ 5 3206
+ 64 8
= 3639 3640
spec 29 1 3175
spec 28 64 3642
spec 3641 17 3643
+ 17 64
+ 1 3645
+ 40 64
+ 5 3647
= 3648 8
+ 1 40
= 41 3650
spec 15 17 3175
spec 3651 64 3652
refl 3646
law 3654
subst 3649 3645 3558 3653 3655
+ 3635 1
+ 5 41
= 3657 3658
spec 23 1 3175
spec 22 17 3660
spec 3659 64 3661
subst 3637 3646 3638 3656 3662
subst 3637 3638 3629 3644 3663
s 3628
= 1 3636
+ 3628 0
s 3667
+ 3635 0
s 3669
= 3670 3395
add0 3628
law 3672
refl 3668
law 3674
subst 3671 3667 3628 3673 3675
addS 3628 0
law 3677
subst 3637 3668 3665 3676 3678
refl 3634
law 3680
subst 3666 3634 3665 3679 3681
= 3631 3395
spec 3651 1 3652
refl 3630
law 3685
subst 3683 25 3628 3684 3686
subst 3633 3665 3634 3682 3687
subst 3633 3634 3629 3664 3688
subst 3632 3630 3629 3689 3686
+ 3558 1
+ 470 5
= 3692 1
+ 64 25
+ 64 3619
= 3695 3206
refl 3694
law 3697
subst 3696 25 3628 3684 3698
+ 470 1
+ 64 41
= 3700 3701
+ 65 1
= 3703 3640
all 3704
spec 23 64 3175
spec 3705 17 3706
spec 3702 1 3707
subst 3693 3694 3629 3699 3708
= 3616 13
= 187 1
= 1 3647
= 3647 1
+ 17 0
s 3714
+ 40 0
s 3716
= 3717 3395
add0 17
law 3719
refl 3715
law 3721
subst 3718 3714 17 3720 3722
addS 17 0
law 3724
subst 3713 3715 55 3723 3725
refl 3645
law 3727
subst 3712 3645 55 3726 3728
subst 3711 3645 3558 3653 3729
refl 56
law 3731
subst 3710 55 3558 3730 3732
subst 3627 3691 3629 3709 3733
subst 3627 3629 3630 3690 3734
subst 3617 25 5 3626 3735
mp 57 3615 3736
intro 3737
mp 3614 3175 3738
intro 3739
gen 3740
mp 35 3175 3741
intro 3742
dne 3743
intro 3744
gen 3745
gen 3746
mp 63 3610 3747
intro 3748
+ 193 1
= 3750 17
imp 3751 33
all 3752
imp 3753 33
+ 200 1
= 3755 40
imp 3756 33
all 3757
imp 3758 33
+ 193 8
= 3760 17
spec 3757 8 3175
+ 200 18
= 3763 1
= 1 40
+ 193 5
= 1 3766
refl 41
law 3768
subst 3767 41 17 3175 3769
refl 17
law 3771
subst 3765 17 41 3770 3772
= 3763 13
= 1 193
= 1 402
refl 3766
law 3777
subst 3776 3766 40 3175 3778
refl 40
law 3780
subst 3775 40 3766 3779 3781
+ 5 193
+ 1 3783
+ 3766 1
+ 402 5
= 1 3786
= 3786 1
+ 3783 1
+ 17 200
+ 3790 5
= 3791 1
+ 1 193
+ 5 3793
+ 40 8
= 3795 3658
all 3796
spec 29 5 3175
spec 3797 1 3798
spec 27 193 3799
+ 5 3750
+ 200 5
+ 17 3802
= 3803 25
+ 1 200
= 3755 3805
spec 15 193 3175
spec 3806 1 3807
refl 3801
law 3809
subst 3804 3750 3793 3808 3810
+ 3790 1
+ 17 3755
= 3812 3813
+ 3619 1
= 3815 3795
all 3816
spec 23 5 3175
spec 3817 193 3818
spec 3814 1 3819
subst 3792 3801 3794 3811 3820
subst 3792 3794 3784 3800 3821
= 3786 13
spec 3806 5 3807
refl 3785
law 3825
subst 3823 3766 3783 3824 3826
subst 3788 3789 3784 3822 3827
subst 3787 3785 3784 3828 3826
+ 193 13
+ 5 17
+ 200 3831
= 3832 1
+ 1 3766
+ 5 402
= 3835 8
refl 3834
law 3837
subst 3836 3766 3783 3824 3838
+ 200 8
+ 5 3755
= 3840 3841
+ 226 8
+ 226 1
+ 5 3844
= 3843 3845
all 3846
spec 29 193 3175
spec 3847 1 3848
spec 3842 5 3849
subst 3833 3834 3784 3839 3850
= 3763 3755
= 25 3628
spec 15 5 3175
spec 3853 1 3854
refl 3760
law 3856
subst 3852 8 13 3855 3857
subst 3764 3830 3784 3851 3858
subst 3764 3784 3785 3829 3859
subst 3774 3766 40 3782 3860
subst 3764 41 17 3773 3861
mp 3761 3762 3862
intro 3863
mp 3759 3175 3864
intro 3865
gen 3866
mp 44 3175 3867
intro 3868
dne 3869
mp 3754 3175 3870
intro 3871
gen 3872
mp 44 3175 3873
intro 3874
dne 3875
intro 3876
intro 3877
gen 3878
gen 3879
gen 3880
mp 54 3749 3881
intro 3882
+ 5 0
= 3884 1
spec 34 0 3175
= 3714 1
add0 5
law 3888
subst 3887 5 1 3175 3889
mp 3885 3886 3890
intro 3891
intro 3892
gen 3893
gen 3894
mp 39 3883 3895
intro 3896
+ 40 18
= 3898 1
+ 237 5
= 3900 1
+ 3831 1
+ 17 40
+ 3903 1
+ 17 41
= 3904 3905
spec 3817 17 3818
spec 3906 1 3907
= 3900 13
spec 3651 5 3652
refl 19
law 3911
subst 3909 18 3831 3910 3912
subst 3901 3902 26 3908 3913
= 1 3900
+ 237 1
+ 40 25
= 3916 3917
= 3785 3760
all 3919
spec 23 17 3175
spec 3920 5 3921
spec 3918 1 3922
subst 3915 19 20 3923 3912
subst 3899 19 26 3914 3924
gen 3925
gen 3926
gen 3927
mp 30 3897 3928
intro 3929
+ 18 3395
+ 5 3395
+ 17 3932
= 3931 3933
imp 21 3934
all 3935
+ 8 0
+ 1 0
+ 5 3938
= 3937 3939
ind 21
+ 18 0
= 3942 1
= 18 25
= 1 3884
add0 1
law 3946
refl 3938
law 3948
subst 3945 3938 1 3947 3949
refl 8
law 3951
subst 3944 1 3938 3950 3952
add0 8
law 3954
subst 3943 8 3939 3953 3955
mp 3940 3941 3956
+ 237 6
= 3958 1
s 19
s 3900
= 3961 1
s 20
s 3898
= 3964 1
+ 17 9
s 18
+ 40 3967
= 3968 41
+ 17 6
= 1 3970
addS 5 1
law 3972
refl 3932
law 3974
subst 3971 3932 9 3973 3975
refl 3966
law 3977
subst 3969 9 3932 3976 3978
= 1 3968
addS 17 8
law 3981
subst 3980 3966 3963 3982 3978
subst 3965 3966 3933 3979 3983
= 3961 3395
refl 3960
law 3986
subst 3985 19 20 3175 3987
subst 3962 3963 3933 3984 3988
addS 18 1
law 3990
subst 3959 3960 3933 3989 3991
intro 3992
gen 3993
mp 3936 3957 3994
gen 3995
gen 3996
mp 24 3930 3997
intro 3998
+ 3395 5
= 3932 4000
imp 14 4001
all 4002
= 3938 2
ind 14
+ 0 5
= 1 4006
spec 3 1 3175
refl 2
law 4009
subst 4007 2 1 4008 4010
subst 3885 1 2 4011 3947
mp 4004 4005 4012
= 3970 1
= 3967 1
s 13
+ 6 17
= 1 4017
spec 11 1 3175
spec 10 5 4019
refl 4000
law 4021
subst 4018 4000 4016 4020 4022
= 3967 3395
refl 9
law 4025
subst 4024 8 13 3175 4026
subst 4015 4016 4000 4023 4027
subst 4014 9 4000 4028 3973
intro 4029
gen 4030
mp 4003 4013 4031
gen 4032
mp 16 3999 4033
intro 4034
+ 6 3395
s 3932
= 4036 4037
imp 10 4038
all 4039
+ 3395 0
s 3938
= 4041 4042
ind 10
+ 6 0
= 4045 1
= 6 3395
refl 3395
law 4048
subst 4047 1 3938 3950 4049
add0 3395
law 4051
subst 4046 3395 4042 4050 4052
mp 4043 4044 4053
+ 55 6
= 4055 1
s 7
+ 55 5
s 4058
= 4059 1
s 9
s 3967
= 4062 3395
refl 4061
law 4064
subst 4063 9 3932 3976 4065
= 4059 3395
refl 4057
law 4068
subst 4067 7 9 3175 4069
subst 4060 4061 4037 4066 4070
addS 6 1
law 4072
subst 4056 4057 4037 4071 4073
intro 4074
gen 4075
mp 4040 4054 4076
gen 4077
mp 12 4035 4078
intro 4079
+ 0 3395
= 4081 3395
imp 3 4082
all 4083
= 135 0
ind 3
add0 0
law 4087
mp 4085 4086 4088
+ 0 6
= 4090 1
s 2
s 4006
= 4093 3395
refl 4092
law 4095
subst 4094 2 1 3175 4096
addS 0 1
law 4098
subst 4091 4092 3395 4097 4099
intro 4100
gen 4101
mp 4084 4089 4102
mp 4 4080 4103"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∀ n16 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n16) = n2) → False)) → False) → (((∀ n16 : Nat, ((((Nat.succ n5) + n16) = n4) → False)) → False) → (((∀ n16 : Nat, ((((Nat.succ n6) + n16) = n7) → False)) → False) → (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8))) + n18) = (Nat.succ ((Nat.succ n6) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n6) * n17))) + ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8)))) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n18) + n21) = n6) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)) → False)) → False) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, ((((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) → ((((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) → (((((n25 * n26) = 0) → ((((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) → (((((n27 * n28) = 0) → ((((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12))) + n18) = (Nat.succ ((Nat.succ n7) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12)))) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n18) + n21) = n7) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)) → False)) → False) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, ((((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) → ((((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) → (((((n25 * n26) = 0) → ((((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) → (((((n27 * n28) = 0) → ((((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n16 : Nat, ((((Nat.succ (n10 + n15)) + n16) = (n11 + n14)) → False)) → False)))))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n18) = n2) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n5) + n18) = n4) → False)) → False) → ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((n18 * n19) = 0) → (((n20 * n21) = 0) → ((((((n18 * n18) + (n19 * n19)) + ((n1 * ((n20 * n20) + (n21 * n21))) + (n0 * ((n21 * n20) + (n20 * n21))))) + 0) = ((((n19 * n18) + (n18 * n19)) + ((n0 * ((n20 * n20) + (n21 * n21))) + (n1 * ((n21 * n20) + (n20 * n21))))) + (Nat.succ 0))) → (((∀ n22 : Nat, ((((Nat.succ ((Nat.succ 0) + n19)) + n22) = n18) → False)) → False) → ((∀ n22 : Nat, ((((n2 + n3) + n22) = (n18 + n19)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → (((((n7 = 0) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10))) + n20) = (Nat.succ ((Nat.succ n6) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n6) * n19))) + ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10)))) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n20) + n23) = n6) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)) → False)) → False) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, ((((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) → ((((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → (((((n27 * n28) = 0) → ((((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) → (((((n29 * n30) = 0) → ((((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n6 = 0) → (((∀ n18 : Nat, ((((Nat.succ 0) + n18) = n7) → False)) → False) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n24 : Nat, ((((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n7) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n7) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))) → False)) → False) → False)) → False) → ((∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n24) + n27) = n7) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)) → False)) → False) → False)) → False) → ((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((∀ n33 : Nat, (((∀ n34 : Nat, ((((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → ((((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) → (((((n31 * n32) = 0) → ((((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) → (((((n33 * n34) = 0) → ((((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n10 = n18) → ((((n11 = n19) → ((((n12 = n21) → ((n13 = n20) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → (((((n9 = 0) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14))) + n20) = (Nat.succ ((Nat.succ n8) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n8) * n19))) + ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14)))) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n20) + n23) = n8) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)) → False)) → False) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, ((((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) → ((((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → (((((n27 * n28) = 0) → ((((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) → (((((n29 * n30) = 0) → ((((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n8 = 0) → (((∀ n18 : Nat, ((((Nat.succ 0) + n18) = n9) → False)) → False) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n24 : Nat, ((((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n9) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n9) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))) → False)) → False) → False)) → False) → ((∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n24) + n27) = n9) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)) → False)) → False) → False)) → False) → ((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((∀ n33 : Nat, (((∀ n34 : Nat, ((((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → ((((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) → (((((n31 * n32) = 0) → ((((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) → (((((n33 * n34) = 0) → ((((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n14 = n18) → ((((n15 = n19) → ((((n16 = n21) → ((n17 = n20) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → (((∀ n18 : Nat, ((((Nat.succ (n6 + n9)) + n18) = (n7 + n8)) → False)) → False) → ((n7 = 0) → ((n9 = 0) → ((∀ n18 : Nat, ((((Nat.succ (n12 + n17)) + n18) = (n13 + n16)) → False)) → False)))))))))))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n16) = n2)) → ((∃ n16 : Nat, (((Nat.succ n5) + n16) = n4)) → ((∃ n16 : Nat, (((Nat.succ n6) + n16) = n7)) → ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n18 : Nat, (((Nat.succ ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8))) + n18) = (Nat.succ ((Nat.succ n6) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n6) * n17))) + ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8)))))) ∧ (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n18) + n21) = n6)) → (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)))) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, ((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) ∧ ((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) ∧ (((n25 * n26) = 0) ∧ ((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) ∧ (((n27 * n28) = 0) ∧ (((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27))))))))))))))))))))))))) → ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n18 : Nat, (((Nat.succ ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12))) + n18) = (Nat.succ ((Nat.succ n7) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12)))))) ∧ (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n18) + n21) = n7)) → (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)))) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, ((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) ∧ ((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) ∧ (((n25 * n26) = 0) ∧ ((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) ∧ (((n27 * n28) = 0) ∧ (((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27))))))))))))))))))))))))) → (∃ n16 : Nat, (((Nat.succ (n10 + n15)) + n16) = (n11 + n14)))))))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n18 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n18) = n2)) ∧ ((∃ n18 : Nat, (((Nat.succ n5) + n18) = n4)) ∧ (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((n18 * n19) = 0) → (((n20 * n21) = 0) → ((((((n18 * n18) + (n19 * n19)) + ((n1 * ((n20 * n20) + (n21 * n21))) + (n0 * ((n21 * n20) + (n20 * n21))))) + 0) = ((((n19 * n18) + (n18 * n19)) + ((n0 * ((n20 * n20) + (n21 * n21))) + (n1 * ((n21 * n20) + (n20 * n21))))) + (Nat.succ 0))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ 0) + n19)) + n22) = n18)) → (∃ n22 : Nat, (((n2 + n3) + n22) = (n18 + n19))))))))))))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((n7 = 0) → (∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n20 : Nat, (((Nat.succ ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10))) + n20) = (Nat.succ ((Nat.succ n6) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n6) * n19))) + ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10)))))) ∧ (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n20) + n23) = n6)) → (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)))) → (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, ((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) ∧ ((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ (((n27 * n28) = 0) ∧ ((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) ∧ (((n29 * n30) = 0) ∧ (((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)))))))))))))))))))))))))) ∧ ((n6 = 0) → ((∃ n18 : Nat, (((Nat.succ 0) + n18) = n7)) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n24 : Nat, (((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n7) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n7) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))))) ∧ (∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n24) + n27) = n7)) → (((∃ n27 : Nat, (((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)))) → (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (∃ n33 : Nat, (∃ n34 : Nat, ((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ ((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) ∧ (((n31 * n32) = 0) ∧ ((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) ∧ (((n33 * n34) = 0) ∧ (((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33))))))))))))))))))))))))) → ((n10 = n18) ∧ ((n11 = n19) ∧ ((n12 = n21) ∧ (n13 = n20)))))))))))) → ((((n9 = 0) → (∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n20 : Nat, (((Nat.succ ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14))) + n20) = (Nat.succ ((Nat.succ n8) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n8) * n19))) + ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14)))))) ∧ (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n20) + n23) = n8)) → (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)))) → (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, ((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) ∧ ((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ (((n27 * n28) = 0) ∧ ((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) ∧ (((n29 * n30) = 0) ∧ (((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)))))))))))))))))))))))))) ∧ ((n8 = 0) → ((∃ n18 : Nat, (((Nat.succ 0) + n18) = n9)) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n24 : Nat, (((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n9) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n9) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))))) ∧ (∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n24) + n27) = n9)) → (((∃ n27 : Nat, (((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)))) → (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (∃ n33 : Nat, (∃ n34 : Nat, ((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ ((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) ∧ (((n31 * n32) = 0) ∧ ((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) ∧ (((n33 * n34) = 0) ∧ (((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33))))))))))))))))))))))))) → ((n14 = n18) ∧ ((n15 = n19) ∧ ((n16 = n21) ∧ (n17 = n20)))))))))))) → ((∃ n18 : Nat, (((Nat.succ (n6 + n9)) + n18) = (n7 + n8))) → ((n7 = 0) → ((n9 = 0) → (∃ n18 : Nat, (((Nat.succ (n12 + n17)) + n18) = (n13 + n16)))))))))))))))))))))))))))))))))) :=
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
