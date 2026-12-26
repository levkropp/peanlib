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
  peanis_table% "v n17
v n16
* 0 1
z
= 2 3
v n15
v n14
* 5 6
= 7 3
v n13
v n12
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
v n20
* 54 54
* 37 37
+ 61 62
* 60 63
v n21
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
v n19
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
v n11
v n10
* 110 111
= 112 3
v n9
v n8
* 114 115
= 116 3
= 111 3
+ 32 3
* 119 119
+ 120 32
+ 3 3
* 122 122
+ 123 3
+ 121 124
* 125 125
+ 126 121
s 127
+ 128 37
* 32 54
s 130
= 129 131
imp 132 40
all 133
imp 134 40
* 37 131
+ 136 127
= 51 137
imp 138 40
all 139
imp 140 40
imp 141 40
imp 135 142
imp 143 40
+ 111 114
* 145 145
+ 146 111
v n7
+ 115 148
* 149 149
+ 150 115
+ 147 151
* 152 152
+ 153 147
s 154
+ 155 37
s 6
* 157 54
s 158
= 156 159
imp 160 40
all 161
imp 162 40
* 37 159
+ 164 154
= 51 165
imp 166 40
all 167
imp 168 40
imp 169 40
imp 163 170
imp 171 40
s 50
+ 173 37
= 174 0
imp 175 40
all 176
imp 177 40
s 51
+ 179 37
* 173 83
s 181
= 180 182
imp 183 40
all 184
imp 185 40
v n5
* 37 182
+ 188 51
= 187 189
imp 190 40
all 191
imp 192 40
imp 193 40
imp 186 194
imp 195 40
s 54
+ 197 37
s 173
* 199 83
s 200
= 198 201
imp 202 40
all 203
imp 204 40
* 37 201
+ 206 54
= 187 207
imp 208 40
all 209
imp 210 40
imp 211 40
imp 205 212
imp 213 40
v n6
+ 148 215
* 216 216
+ 217 148
+ 187 83
* 219 219
+ 220 187
+ 218 221
* 222 222
+ 223 218
= 114 224
+ 50 51
* 226 226
+ 227 50
+ 54 37
* 229 229
+ 230 54
+ 228 231
* 232 232
+ 233 228
= 115 234
v n28
* 148 236
v n27
* 215 238
+ 237 239
v n30
v n26
* 187 242
v n25
* 83 244
+ 243 245
* 241 246
v n29
* 83 242
* 187 244
+ 249 250
* 248 251
+ 247 252
+ 240 253
+ 254 51
* 215 236
* 148 238
+ 256 257
* 248 246
* 241 251
+ 259 260
+ 258 261
+ 262 50
= 255 263
* 148 242
* 215 244
+ 265 266
* 187 236
* 83 238
+ 268 269
+ 267 270
+ 271 37
* 215 242
* 148 244
+ 273 274
* 83 236
* 187 238
+ 276 277
+ 275 278
+ 279 54
= 272 280
imp 281 40
imp 56 282
imp 283 40
imp 284 40
imp 264 285
imp 286 40
imp 287 40
imp 53 288
imp 289 40
imp 290 40
imp 235 291
imp 292 40
imp 293 40
imp 225 294
imp 295 40
imp 296 40
all 297
imp 298 40
imp 299 40
all 300
imp 301 40
imp 302 40
all 303
imp 304 40
imp 305 40
all 306
imp 307 40
imp 308 40
all 309
imp 310 40
imp 311 40
all 312
imp 313 40
imp 314 40
all 315
imp 316 40
imp 317 40
all 318
imp 319 40
imp 214 320
imp 196 321
imp 178 322
all 323
all 324
all 325
imp 326 40
imp 172 327
imp 328 40
imp 329 40
imp 144 330
imp 331 40
imp 332 40
all 333
imp 334 40
imp 335 40
all 336
imp 337 40
imp 118 338
= 110 3
+ 32 37
= 341 110
imp 342 40
all 343
imp 344 40
+ 215 187
* 346 346
+ 347 215
* 91 91
+ 349 83
+ 348 350
* 351 351
+ 352 348
s 353
+ 354 37
s 0
* 356 54
s 357
= 355 358
imp 359 40
all 360
imp 361 40
* 37 358
+ 363 353
= 51 364
imp 365 40
all 366
imp 367 40
imp 368 40
imp 362 369
imp 370 40
= 174 60
imp 372 40
all 373
imp 374 40
v n32
* 148 376
v n31
* 215 378
+ 377 379
v n34
* 187 241
* 83 248
+ 382 383
* 381 384
v n33
* 83 241
* 187 248
+ 387 388
* 386 389
+ 385 390
+ 380 391
+ 392 51
* 215 376
* 148 378
+ 394 395
* 386 384
* 381 389
+ 397 398
+ 396 399
+ 400 50
= 393 401
* 148 241
* 215 248
+ 403 404
* 187 376
* 83 378
+ 406 407
+ 405 408
+ 409 37
* 215 241
* 148 248
+ 411 412
* 83 376
* 187 378
+ 414 415
+ 413 416
+ 417 54
= 410 418
imp 419 40
imp 56 420
imp 421 40
imp 422 40
imp 402 423
imp 424 40
imp 425 40
imp 53 426
imp 427 40
imp 428 40
imp 235 429
imp 430 40
imp 431 40
imp 225 432
imp 433 40
imp 434 40
all 435
imp 436 40
imp 437 40
all 438
imp 439 40
imp 440 40
all 441
imp 442 40
imp 443 40
all 444
imp 445 40
imp 446 40
all 447
imp 448 40
imp 449 40
all 450
imp 451 40
imp 452 40
all 453
imp 454 40
imp 455 40
all 456
imp 457 40
imp 214 458
imp 196 459
imp 375 460
all 461
all 462
all 463
imp 464 40
imp 371 465
imp 466 40
imp 467 40
imp 144 468
imp 469 40
imp 470 40
all 471
imp 472 40
imp 473 40
all 474
imp 475 40
= 110 50
= 111 51
= 114 37
= 115 54
imp 480 40
imp 479 481
imp 482 40
imp 483 40
imp 478 484
imp 485 40
imp 486 40
imp 477 487
imp 488 40
imp 476 489
all 490
all 491
all 492
all 493
imp 345 494
imp 340 495
imp 496 40
imp 339 497
imp 498 40
= 115 3
s 10
* 501 54
s 502
= 355 503
imp 504 40
all 505
imp 506 40
* 37 503
+ 508 353
= 51 509
imp 510 40
all 511
imp 512 40
imp 513 40
imp 507 514
imp 515 40
= 174 5
imp 517 40
all 518
imp 519 40
imp 520 322
all 521
all 522
all 523
imp 524 40
imp 516 525
imp 526 40
imp 527 40
imp 144 528
imp 529 40
imp 530 40
all 531
imp 532 40
imp 533 40
all 534
imp 535 40
imp 500 536
= 114 3
= 341 114
imp 539 40
all 540
imp 541 40
s 5
* 543 54
s 544
= 355 545
imp 546 40
all 547
imp 548 40
* 37 545
+ 550 353
= 51 551
imp 552 40
all 553
imp 554 40
imp 555 40
imp 549 556
imp 557 40
v n18
= 174 559
imp 560 40
all 561
imp 562 40
imp 563 460
all 564
all 565
all 566
imp 567 40
imp 558 568
imp 569 40
imp 570 40
imp 144 571
imp 572 40
imp 573 40
all 574
imp 575 40
imp 576 40
all 577
imp 578 40
= 148 50
= 215 51
= 187 37
= 83 54
imp 583 40
imp 582 584
imp 585 40
imp 586 40
imp 581 587
imp 588 40
imp 589 40
imp 580 590
imp 591 40
imp 579 592
all 593
all 594
all 595
all 596
imp 542 597
imp 538 598
imp 599 40
imp 537 600
imp 601 40
+ 10 114
s 603
+ 604 37
+ 110 111
= 605 606
imp 607 40
all 608
imp 609 40
+ 215 54
s 611
+ 612 37
+ 187 51
= 613 614
imp 615 40
all 616
imp 617 40
imp 610 618
imp 602 619
imp 499 620
imp 117 621
imp 113 622
imp 109 623
imp 34 624
imp 12 625
imp 8 626
imp 4 627
all 628
all 629
all 630
all 631
all 632
all 633
all 634
all 635
all 636
all 637
all 638
all 639
all 640
all 641
all 642
all 643
all 644
all 645
+ 111 110
s 647
+ 648 37
+ 114 10
= 649 650
imp 651 40
all 652
imp 653 40
imp 618 40
imp 654 655
imp 602 656
imp 499 657
imp 117 658
imp 113 659
imp 109 660
imp 34 661
imp 12 662
imp 8 663
imp 4 664
all 665
all 666
all 667
all 668
all 669
all 670
all 671
all 672
all 673
all 674
all 675
all 676
all 677
all 678
all 679
all 680
all 681
all 682
imp 646 683"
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
= 25 8
= 17 5
imp 31 32
all 33
all 34
all 35
+ 1 17
= 37 13
imp 38 32
all 39
all 40
all 41
= 8 6
bot
imp 43 44
all 45
imp 46 44
all 47
= 5 1
= 25 5
imp 50 44
all 51
imp 52 44
imp 49 53
all 54
all 55
v n3
+ 57 1
= 58 17
imp 59 44
all 60
imp 61 44
= 58 5
imp 63 44
all 64
imp 65 44
imp 53 66
imp 62 67
all 68
all 69
all 70
= 7 5
imp 72 44
all 73
imp 74 44
imp 75 44
all 76
v n17
v n16
* 78 79
= 80 0
v n15
v n14
* 82 83
= 84 0
v n13
v n12
* 86 87
= 88 0
* 82 82
* 83 83
+ 90 91
* 86 86
* 87 87
+ 93 94
* 79 95
* 87 86
+ 97 88
* 78 98
+ 96 99
+ 92 100
+ 101 0
* 83 82
+ 103 84
* 78 95
* 79 98
+ 105 106
+ 104 107
s 0
+ 108 109
= 102 110
+ 109 82
s 112
+ 113 1
= 114 79
imp 115 44
all 116
imp 117 44
s 86
+ 119 1
= 120 83
imp 121 44
all 122
imp 123 44
* 57 17
= 125 0
* 5 1
= 127 0
* 57 57
* 17 17
+ 129 130
v n20
* 5 5
* 1 1
+ 133 134
* 132 135
v n21
* 1 5
+ 138 127
* 137 139
+ 136 140
+ 131 141
+ 142 0
* 17 57
+ 144 125
* 137 135
* 132 139
+ 146 147
+ 145 148
+ 149 109
= 143 150
+ 109 57
s 152
+ 153 1
v n4
= 154 155
imp 156 44
all 157
imp 158 44
v n19
+ 132 160
+ 161 1
+ 155 57
= 162 163
imp 164 44
all 165
imp 166 44
imp 159 167
imp 151 168
imp 128 169
imp 126 170
all 171
all 172
all 173
all 174
imp 175 44
imp 124 176
imp 177 44
imp 178 44
imp 118 179
imp 180 44
v n11
v n10
* 182 183
= 184 0
v n9
v n8
* 186 187
= 188 0
= 183 0
+ 109 0
* 191 191
+ 192 109
+ 0 0
* 194 194
+ 195 0
+ 193 196
* 197 197
+ 198 193
s 199
+ 200 1
* 109 5
s 202
= 201 203
imp 204 44
all 205
imp 206 44
* 1 203
+ 208 199
= 17 209
imp 210 44
all 211
imp 212 44
imp 213 44
imp 207 214
imp 215 44
+ 183 186
* 217 217
+ 218 183
v n7
+ 187 220
* 221 221
+ 222 187
+ 219 223
* 224 224
+ 225 219
s 226
+ 227 1
s 83
* 229 5
s 230
= 228 231
imp 232 44
all 233
imp 234 44
* 1 231
+ 236 226
= 17 237
imp 238 44
all 239
imp 240 44
imp 241 44
imp 235 242
imp 243 44
s 57
+ 245 1
= 246 78
imp 247 44
all 248
imp 249 44
s 17
+ 251 1
* 245 155
s 253
= 252 254
imp 255 44
all 256
imp 257 44
v n5
* 1 254
+ 260 17
= 259 261
imp 262 44
all 263
imp 264 44
imp 265 44
imp 258 266
imp 267 44
s 245
* 269 155
s 270
= 7 271
imp 272 44
all 273
imp 274 44
* 1 271
+ 276 5
= 259 277
imp 278 44
all 279
imp 280 44
imp 281 44
imp 275 282
imp 283 44
v n6
+ 220 285
* 286 286
+ 287 220
+ 259 155
* 289 289
+ 290 259
+ 288 291
* 292 292
+ 293 288
= 186 294
+ 57 17
* 296 296
+ 297 57
* 8 8
+ 299 5
+ 298 300
* 301 301
+ 302 298
= 187 303
v n28
* 220 305
v n27
* 285 307
+ 306 308
v n30
v n26
* 259 311
v n25
* 155 313
+ 312 314
* 310 315
v n29
* 155 311
* 259 313
+ 318 319
* 317 320
+ 316 321
+ 309 322
+ 323 17
* 285 305
* 220 307
+ 325 326
* 317 315
* 310 320
+ 328 329
+ 327 330
+ 331 57
= 324 332
* 220 311
* 285 313
+ 334 335
* 259 305
* 155 307
+ 337 338
+ 336 339
+ 340 1
* 285 311
* 220 313
+ 342 343
* 155 305
* 259 307
+ 345 346
+ 344 347
+ 348 5
= 341 349
imp 350 44
imp 128 351
imp 352 44
imp 353 44
imp 333 354
imp 355 44
imp 356 44
imp 126 357
imp 358 44
imp 359 44
imp 304 360
imp 361 44
imp 362 44
imp 295 363
imp 364 44
imp 365 44
all 366
imp 367 44
imp 368 44
all 369
imp 370 44
imp 371 44
all 372
imp 373 44
imp 374 44
all 375
imp 376 44
imp 377 44
all 378
imp 379 44
imp 380 44
all 381
imp 382 44
imp 383 44
all 384
imp 385 44
imp 386 44
all 387
imp 388 44
imp 284 389
imp 268 390
imp 250 391
all 392
all 393
all 394
imp 395 44
imp 244 396
imp 397 44
imp 398 44
imp 216 399
imp 400 44
imp 401 44
all 402
imp 403 44
imp 404 44
all 405
imp 406 44
imp 190 407
= 182 0
+ 109 1
= 410 182
imp 411 44
all 412
imp 413 44
+ 285 259
* 415 415
+ 416 285
* 163 163
+ 418 155
+ 417 419
* 420 420
+ 421 417
s 422
+ 423 1
s 78
* 425 5
s 426
= 424 427
imp 428 44
all 429
imp 430 44
* 1 427
+ 432 422
= 17 433
imp 434 44
all 435
imp 436 44
imp 437 44
imp 431 438
imp 439 44
= 246 132
imp 441 44
all 442
imp 443 44
v n32
* 220 445
v n31
* 285 447
+ 446 448
v n34
* 259 310
* 155 317
+ 451 452
* 450 453
v n33
* 155 310
* 259 317
+ 456 457
* 455 458
+ 454 459
+ 449 460
+ 461 17
* 285 445
* 220 447
+ 463 464
* 455 453
* 450 458
+ 466 467
+ 465 468
+ 469 57
= 462 470
* 220 310
* 285 317
+ 472 473
* 259 445
* 155 447
+ 475 476
+ 474 477
+ 478 1
* 285 310
* 220 317
+ 480 481
* 155 445
* 259 447
+ 483 484
+ 482 485
+ 486 5
= 479 487
imp 488 44
imp 128 489
imp 490 44
imp 491 44
imp 471 492
imp 493 44
imp 494 44
imp 126 495
imp 496 44
imp 497 44
imp 304 498
imp 499 44
imp 500 44
imp 295 501
imp 502 44
imp 503 44
all 504
imp 505 44
imp 506 44
all 507
imp 508 44
imp 509 44
all 510
imp 511 44
imp 512 44
all 513
imp 514 44
imp 515 44
all 516
imp 517 44
imp 518 44
all 519
imp 520 44
imp 521 44
all 522
imp 523 44
imp 524 44
all 525
imp 526 44
imp 284 527
imp 268 528
imp 444 529
all 530
all 531
all 532
imp 533 44
imp 440 534
imp 535 44
imp 536 44
imp 216 537
imp 538 44
imp 539 44
all 540
imp 541 44
imp 542 44
all 543
imp 544 44
= 182 57
= 183 17
= 186 1
= 187 5
imp 549 44
imp 548 550
imp 551 44
imp 552 44
imp 547 553
imp 554 44
imp 555 44
imp 546 556
imp 557 44
imp 545 558
all 559
all 560
all 561
all 562
imp 414 563
imp 409 564
imp 565 44
imp 408 566
imp 567 44
= 187 0
s 87
* 570 5
s 571
= 424 572
imp 573 44
all 574
imp 575 44
* 1 572
+ 577 422
= 17 578
imp 579 44
all 580
imp 581 44
imp 582 44
imp 576 583
imp 584 44
= 246 82
imp 586 44
all 587
imp 588 44
imp 589 391
all 590
all 591
all 592
imp 593 44
imp 585 594
imp 595 44
imp 596 44
imp 216 597
imp 598 44
imp 599 44
all 600
imp 601 44
imp 602 44
all 603
imp 604 44
imp 569 605
= 186 0
= 410 186
imp 608 44
all 609
imp 610 44
s 82
* 612 5
s 613
= 424 614
imp 615 44
all 616
imp 617 44
* 1 614
+ 619 422
= 17 620
imp 621 44
all 622
imp 623 44
imp 624 44
imp 618 625
imp 626 44
v n18
= 246 628
imp 629 44
all 630
imp 631 44
imp 632 529
all 633
all 634
all 635
imp 636 44
imp 627 637
imp 638 44
imp 639 44
imp 216 640
imp 641 44
imp 642 44
all 643
imp 644 44
imp 645 44
all 646
imp 647 44
= 220 57
= 285 17
= 259 1
= 155 5
imp 652 44
imp 651 653
imp 654 44
imp 655 44
imp 650 656
imp 657 44
imp 658 44
imp 649 659
imp 660 44
imp 648 661
all 662
all 663
all 664
all 665
imp 611 666
imp 607 667
imp 668 44
imp 606 669
imp 670 44
+ 87 186
s 672
+ 673 1
+ 182 183
= 674 675
imp 676 44
all 677
imp 678 44
+ 285 5
s 680
+ 681 1
+ 259 17
= 682 683
imp 684 44
all 685
imp 686 44
imp 679 687
imp 671 688
imp 568 689
imp 189 690
imp 185 691
imp 181 692
imp 111 693
imp 89 694
imp 85 695
imp 81 696
all 697
all 698
all 699
all 700
all 701
all 702
all 703
all 704
all 705
all 706
all 707
all 708
all 709
all 710
all 711
all 712
all 713
all 714
imp 715 715
= 682 680
imp 717 44
all 718
imp 719 44
+ 259 1
hyp
spec 76 721 722
+ 683 1
= 724 680
imp 725 44
all 726
imp 727 44
+ 220 17
s 729
+ 730 1
+ 285 57
= 731 732
imp 733 44
all 734
imp 735 44
+ 732 1
= 737 5
imp 738 44
all 739
imp 740 44
= 731 5
imp 742 44
all 743
imp 744 44
imp 741 745
imp 736 746
+ 187 57
s 748
+ 749 1
= 750 17
imp 751 44
all 752
imp 753 44
= 750 5
imp 755 44
all 756
imp 757 44
imp 53 758
imp 754 759
all 760
+ 155 5
s 721
spec 70 763 722
spec 761 762 764
spec 747 721 765
mp 687 766 722
+ 17 259
+ 768 1
= 769 680
imp 770 44
all 771
imp 772 44
= 724 768
imp 774 44
all 775
imp 776 44
+ 57 285
= 737 778
imp 779 44
all 780
imp 781 44
+ 778 1
= 783 5
imp 784 44
all 785
imp 786 44
imp 787 741
imp 782 788
+ 220 155
+ 790 1
= 791 17
imp 792 44
all 793
imp 794 44
= 791 5
imp 796 44
all 797
imp 798 44
imp 53 799
imp 795 800
all 801
+ 5 155
spec 70 762 722
spec 802 803 804
spec 789 721 805
= 762 803
= 683 1
imp 808 741
spec 55 762 722
spec 809 803 810
+ 1 259
= 721 812
spec 15 155 722
spec 813 5 814
mp 807 811 815
mp 777 806 816
+ 5 285
+ 818 1
= 819 680
imp 820 44
all 821
imp 822 44
= 769 818
imp 824 44
all 825
imp 826 44
+ 17 220
= 783 828
imp 829 44
all 830
imp 831 44
+ 828 1
= 833 5
imp 834 44
all 835
imp 836 44
imp 837 787
imp 832 838
+ 155 220
+ 840 1
= 841 17
imp 842 44
all 843
imp 844 44
= 841 5
imp 846 44
all 847
imp 848 44
imp 53 849
imp 845 850
all 851
spec 70 803 722
spec 852 812 853
spec 839 721 854
s 768
+ 856 1
= 857 818
imp 858 44
all 859
imp 860 44
= 769 856
imp 862 44
all 863
imp 864 44
s 778
= 783 866
imp 867 44
all 868
imp 869 44
+ 866 1
= 871 5
imp 872 44
all 873
imp 874 44
imp 875 787
imp 870 876
s 803
spec 852 878 853
spec 877 812 879
spec 47 803 722
mp 865 880 881
+ 183 182
s 883
+ 884 1
+ 186 87
= 885 886
imp 887 44
all 888
imp 889 44
* 628 78
= 891 0
* 79 82
= 893 0
* 83 86
= 895 0
* 79 79
+ 897 90
+ 91 93
* 78 899
* 86 83
+ 901 895
* 628 902
+ 900 903
+ 898 904
+ 905 0
* 82 79
+ 907 893
* 628 899
* 78 902
+ 909 910
+ 908 911
+ 912 109
= 906 913
+ 109 79
s 915
+ 916 1
= 917 78
imp 918 44
all 919
imp 920 44
+ 229 1
= 922 82
imp 923 44
all 924
imp 925 44
v n22
* 927 139
+ 146 928
+ 131 929
+ 930 0
* 927 135
+ 932 140
+ 145 933
+ 934 109
= 931 935
+ 137 132
+ 937 1
= 938 163
imp 939 44
all 940
imp 941 44
imp 159 942
imp 936 943
imp 128 944
imp 126 945
all 946
all 947
all 948
all 949
imp 950 44
imp 926 951
imp 952 44
imp 953 44
imp 921 954
imp 955 44
* 183 186
= 957 0
* 87 182
= 959 0
s 294
+ 961 1
* 119 5
s 963
= 962 964
imp 965 44
all 966
imp 967 44
* 1 964
+ 969 294
= 17 970
imp 971 44
all 972
imp 973 44
imp 974 44
imp 968 975
imp 976 44
= 246 79
imp 978 44
all 979
imp 980 44
+ 481 325
+ 346 318
* 447 983
+ 338 312
* 310 985
+ 984 986
+ 982 987
+ 988 17
+ 473 306
* 310 983
* 447 985
+ 991 992
+ 990 993
+ 994 57
= 989 995
+ 326 342
+ 457 345
+ 997 998
+ 999 1
+ 308 334
+ 452 337
+ 1001 1002
+ 1003 5
= 1000 1004
imp 1005 44
imp 128 1006
imp 1007 44
imp 1008 44
imp 996 1009
imp 1010 44
imp 1011 44
imp 126 1012
imp 1013 44
imp 1014 44
imp 304 1015
imp 1016 44
imp 1017 44
imp 295 1018
imp 1019 44
imp 1020 44
all 1021
imp 1022 44
imp 1023 44
all 1024
imp 1025 44
imp 1026 44
all 1027
imp 1028 44
imp 1029 44
all 1030
imp 1031 44
imp 1032 44
all 1033
imp 1034 44
imp 1035 44
all 1036
imp 1037 44
imp 1038 44
all 1039
imp 1040 44
imp 1041 44
all 1042
imp 1043 44
imp 284 1044
imp 268 1045
imp 981 1046
all 1047
all 1048
all 1049
imp 1050 44
imp 977 1051
imp 1052 44
imp 1053 44
imp 216 1054
imp 1055 44
imp 1056 44
all 1057
imp 1058 44
imp 1059 44
all 1060
imp 1061 44
imp 607 1062
= 410 183
imp 1064 44
all 1065
imp 1066 44
s 79
* 1068 5
s 1069
= 424 1070
imp 1071 44
all 1072
imp 1073 44
* 1 1070
+ 1075 422
= 17 1076
imp 1077 44
all 1078
imp 1079 44
imp 1080 44
imp 1074 1081
imp 1082 44
= 246 160
imp 1084 44
all 1085
imp 1086 44
* 220 455
+ 1088 463
v n35
+ 484 456
* 1090 1091
+ 476 451
* 450 1093
+ 1092 1094
+ 1089 1095
+ 1096 17
* 285 455
+ 1098 446
* 450 1091
* 1090 1093
+ 1100 1101
+ 1099 1102
+ 1103 57
= 1097 1104
+ 464 480
* 259 455
+ 1107 483
+ 1106 1108
+ 1109 1
+ 448 472
* 155 455
+ 1112 475
+ 1111 1113
+ 1114 5
= 1110 1115
imp 1116 44
imp 128 1117
imp 1118 44
imp 1119 44
imp 1105 1120
imp 1121 44
imp 1122 44
imp 126 1123
imp 1124 44
imp 1125 44
imp 304 1126
imp 1127 44
imp 1128 44
imp 295 1129
imp 1130 44
imp 1131 44
all 1132
imp 1133 44
imp 1134 44
all 1135
imp 1136 44
imp 1137 44
all 1138
imp 1139 44
imp 1140 44
all 1141
imp 1142 44
imp 1143 44
all 1144
imp 1145 44
imp 1146 44
all 1147
imp 1148 44
imp 1149 44
all 1150
imp 1151 44
imp 1152 44
all 1153
imp 1154 44
imp 284 1155
imp 268 1156
imp 1087 1157
all 1158
all 1159
all 1160
imp 1161 44
imp 1083 1162
imp 1163 44
imp 1164 44
imp 216 1165
imp 1166 44
imp 1167 44
all 1168
imp 1169 44
imp 1170 44
all 1171
imp 1172 44
= 187 57
= 220 17
= 285 1
= 259 5
imp 1177 44
imp 1176 1178
imp 1179 44
imp 1180 44
imp 1175 1181
imp 1182 44
imp 1183 44
imp 1174 1184
imp 1185 44
imp 1173 1186
all 1187
all 1188
all 1189
all 1190
imp 1067 1191
imp 190 1192
imp 1193 44
imp 1063 1194
imp 1195 44
* 675 675
+ 1197 182
+ 186 57
* 1199 1199
+ 1200 186
+ 1198 1201
* 1202 1202
+ 1203 1198
s 1204
+ 1205 1
= 1206 614
imp 1207 44
all 1208
imp 1209 44
+ 619 1204
= 17 1211
imp 1212 44
all 1213
imp 1214 44
imp 1215 44
imp 1210 1216
imp 1217 44
imp 632 1046
all 1219
all 1220
all 1221
imp 1222 44
imp 1218 1223
imp 1224 44
imp 1225 44
imp 216 1226
imp 1227 44
imp 1228 44
all 1229
imp 1230 44
imp 1231 44
all 1232
imp 1233 44
imp 409 1234
= 87 0
= 410 87
imp 1237 44
all 1238
imp 1239 44
s 628
* 1241 5
s 1242
= 424 1243
imp 1244 44
all 1245
imp 1246 44
* 1 1243
+ 1248 422
= 17 1249
imp 1250 44
all 1251
imp 1252 44
imp 1253 44
imp 1247 1254
imp 1255 44
= 246 137
imp 1257 44
all 1258
imp 1259 44
imp 1260 1157
all 1261
all 1262
all 1263
imp 1264 44
imp 1256 1265
imp 1266 44
imp 1267 44
imp 216 1268
imp 1269 44
imp 1270 44
all 1271
imp 1272 44
imp 1273 44
all 1274
imp 1275 44
= 87 57
= 182 17
= 183 1
imp 1279 653
imp 1280 44
imp 1281 44
imp 1278 1282
imp 1283 44
imp 1284 44
imp 1277 1285
imp 1286 44
imp 1276 1287
all 1288
all 1289
all 1290
all 1291
imp 1240 1292
imp 1236 1293
imp 1294 44
imp 1235 1295
imp 1296 44
+ 182 87
s 1298
+ 1299 1
+ 183 86
= 1300 1301
imp 1302 44
all 1303
imp 1304 44
+ 57 5
s 1306
+ 1307 1
= 1308 828
imp 1309 44
all 1310
imp 1311 44
imp 1305 1312
imp 1297 1313
imp 1196 1314
imp 960 1315
imp 958 1316
imp 956 1317
imp 914 1318
imp 896 1319
imp 894 1320
imp 892 1321
* 160 628
= 1323 0
* 78 78
+ 1325 897
* 628 92
* 160 104
+ 1327 1328
+ 1326 1329
+ 1330 0
* 79 78
+ 1332 80
* 160 92
* 628 104
+ 1334 1335
+ 1333 1336
+ 1337 109
= 1331 1338
+ 109 78
s 1340
+ 1341 1
= 1342 628
imp 1343 44
all 1344
imp 1345 44
+ 612 1
= 1347 79
imp 1348 44
all 1349
imp 1350 44
v n23
* 1352 139
+ 932 1353
+ 131 1354
+ 1355 0
* 1352 135
+ 1357 928
+ 145 1358
+ 1359 109
= 1356 1360
+ 927 137
+ 1362 1
= 1363 163
imp 1364 44
all 1365
imp 1366 44
imp 159 1367
imp 1361 1368
imp 128 1369
imp 126 1370
all 1371
all 1372
all 1373
all 1374
imp 1375 44
imp 1351 1376
imp 1377 44
imp 1378 44
imp 1346 1379
imp 1380 44
+ 223 417
* 1382 1382
+ 1383 223
s 1384
+ 1385 1
= 1386 231
imp 1387 44
all 1388
imp 1389 44
+ 236 1384
= 17 1391
imp 1392 44
all 1393
imp 1394 44
imp 1395 44
imp 1390 1396
imp 1397 44
* 445 339
* 447 347
+ 1399 1400
+ 474 1401
+ 1402 17
* 447 339
* 445 347
+ 1404 1405
+ 482 1406
+ 1407 57
= 1403 1408
+ 309 453
+ 1410 1
+ 327 458
+ 1412 5
= 1411 1413
imp 1414 44
imp 128 1415
imp 1416 44
imp 1417 44
imp 1409 1418
imp 1419 44
imp 1420 44
imp 126 1421
imp 1422 44
imp 1423 44
imp 304 1424
imp 1425 44
imp 1426 44
imp 295 1427
imp 1428 44
imp 1429 44
all 1430
imp 1431 44
imp 1432 44
all 1433
imp 1434 44
imp 1435 44
all 1436
imp 1437 44
imp 1438 44
all 1439
imp 1440 44
imp 1441 44
all 1442
imp 1443 44
imp 1444 44
all 1445
imp 1446 44
imp 1447 44
all 1448
imp 1449 44
imp 1450 44
all 1451
imp 1452 44
imp 284 1453
imp 268 1454
imp 250 1455
all 1456
all 1457
all 1458
imp 1459 44
imp 1398 1460
imp 1461 44
imp 1462 44
imp 216 1463
imp 1464 44
imp 1465 44
all 1466
imp 1467 44
imp 1468 44
all 1469
imp 1470 44
imp 190 1471
* 220 450
+ 1473 1098
v n36
* 1475 477
* 1090 485
+ 1476 1477
+ 1474 1478
+ 1479 17
* 285 450
+ 1481 1088
* 1090 477
* 1475 485
+ 1483 1484
+ 1482 1485
+ 1486 57
= 1480 1487
* 259 450
+ 1489 1112
+ 449 1490
+ 1491 1
* 155 450
+ 1493 1107
+ 465 1494
+ 1495 5
= 1492 1496
imp 1497 44
imp 128 1498
imp 1499 44
imp 1500 44
imp 1488 1501
imp 1502 44
imp 1503 44
imp 126 1504
imp 1505 44
imp 1506 44
imp 304 1507
imp 1508 44
imp 1509 44
imp 295 1510
imp 1511 44
imp 1512 44
all 1513
imp 1514 44
imp 1515 44
all 1516
imp 1517 44
imp 1518 44
all 1519
imp 1520 44
imp 1521 44
all 1522
imp 1523 44
imp 1524 44
all 1525
imp 1526 44
imp 1527 44
all 1528
imp 1529 44
imp 1530 44
all 1531
imp 1532 44
imp 1533 44
all 1534
imp 1535 44
imp 284 1536
imp 268 1537
imp 444 1538
all 1539
all 1540
all 1541
imp 1542 44
imp 440 1543
imp 1544 44
imp 1545 44
imp 216 1546
imp 1547 44
imp 1548 44
all 1549
imp 1550 44
imp 1551 44
all 1552
imp 1553 44
= 186 57
= 187 17
= 220 1
= 285 5
imp 1558 44
imp 1557 1559
imp 1560 44
imp 1561 44
imp 1556 1562
imp 1563 44
imp 1564 44
imp 1555 1565
imp 1566 44
imp 1554 1567
all 1568
all 1569
all 1570
all 1571
imp 414 1572
imp 409 1573
imp 1574 44
imp 1472 1575
imp 1576 44
+ 87 182
* 1578 1578
+ 1579 87
+ 1580 419
* 1581 1581
+ 1582 1580
s 1583
+ 1584 1
= 1585 1070
imp 1586 44
all 1587
imp 1588 44
+ 1075 1583
= 17 1590
imp 1591 44
all 1592
imp 1593 44
imp 1594 44
imp 1589 1595
imp 1596 44
imp 1087 1455
all 1598
all 1599
all 1600
imp 1601 44
imp 1597 1602
imp 1603 44
imp 1604 44
imp 216 1605
imp 1606 44
imp 1607 44
all 1608
imp 1609 44
imp 1610 44
all 1611
imp 1612 44
imp 1236 1613
= 86 0
= 410 86
imp 1616 44
all 1617
imp 1618 44
s 160
* 1620 5
s 1621
= 424 1622
imp 1623 44
all 1624
imp 1625 44
* 1 1622
+ 1627 422
= 17 1628
imp 1629 44
all 1630
imp 1631 44
imp 1632 44
imp 1626 1633
imp 1634 44
= 246 927
imp 1636 44
all 1637
imp 1638 44
imp 1639 1538
all 1640
all 1641
all 1642
imp 1643 44
imp 1635 1644
imp 1645 44
imp 1646 44
imp 216 1647
imp 1648 44
imp 1649 44
all 1650
imp 1651 44
imp 1652 44
all 1653
imp 1654 44
= 86 57
= 87 17
imp 1657 656
imp 1658 44
imp 1659 44
imp 1656 1660
imp 1661 44
imp 1655 1662
all 1663
all 1664
all 1665
all 1666
imp 1619 1667
imp 1615 1668
imp 1669 44
imp 1614 1670
imp 1671 44
+ 87 86
s 1673
+ 1674 1
+ 182 83
= 1675 1676
imp 1677 44
all 1678
imp 1679 44
s 762
+ 1681 1
= 1682 296
imp 1683 44
all 1684
imp 1685 44
imp 1680 1686
imp 1672 1687
imp 1577 1688
imp 89 1689
imp 185 1690
imp 1381 1691
imp 1339 1692
imp 85 1693
imp 81 1694
imp 1324 1695
all 1696
* 132 160
= 1698 0
* 628 628
+ 1700 1325
* 160 898
* 132 908
+ 1702 1703
+ 1701 1704
+ 1705 0
* 78 628
+ 1707 891
* 132 898
* 160 908
+ 1709 1710
+ 1708 1711
+ 1712 109
= 1706 1713
+ 109 628
s 1715
+ 1716 1
= 1717 160
imp 1718 44
all 1719
imp 1720 44
+ 1068 1
= 1722 78
imp 1723 44
all 1724
imp 1725 44
v n24
* 1727 139
+ 1357 1728
+ 131 1729
+ 1730 0
* 1727 135
+ 1732 1353
+ 145 1733
+ 1734 109
= 1731 1735
+ 1352 927
+ 1737 1
= 1738 163
imp 1739 44
all 1740
imp 1741 44
imp 159 1742
imp 1736 1743
imp 128 1744
imp 126 1745
all 1746
all 1747
all 1748
all 1749
imp 1750 44
imp 1726 1751
imp 1752 44
imp 1753 44
imp 1721 1754
imp 1755 44
+ 186 187
* 1757 1757
+ 1758 186
+ 1759 288
* 1760 1760
+ 1761 1759
s 1762
+ 1763 1
= 1764 614
imp 1765 44
all 1766
imp 1767 44
+ 619 1762
= 17 1769
imp 1770 44
all 1771
imp 1772 44
imp 1773 44
imp 1768 1774
imp 1775 44
* 455 998
* 445 1002
+ 1777 1778
+ 1106 1779
+ 1780 17
* 445 998
* 455 1002
+ 1782 1783
+ 1111 1784
+ 1785 57
= 1781 1786
+ 982 1091
+ 1788 1
+ 990 1093
+ 1790 5
= 1789 1791
imp 1792 44
imp 128 1793
imp 1794 44
imp 1795 44
imp 1787 1796
imp 1797 44
imp 1798 44
imp 126 1799
imp 1800 44
imp 1801 44
imp 304 1802
imp 1803 44
imp 1804 44
imp 295 1805
imp 1806 44
imp 1807 44
all 1808
imp 1809 44
imp 1810 44
all 1811
imp 1812 44
imp 1813 44
all 1814
imp 1815 44
imp 1816 44
all 1817
imp 1818 44
imp 1819 44
all 1820
imp 1821 44
imp 1822 44
all 1823
imp 1824 44
imp 1825 44
all 1826
imp 1827 44
imp 1828 44
all 1829
imp 1830 44
imp 284 1831
imp 268 1832
imp 632 1833
all 1834
all 1835
all 1836
imp 1837 44
imp 1776 1838
imp 1839 44
imp 1840 44
imp 216 1841
imp 1842 44
imp 1843 44
all 1844
imp 1845 44
imp 1846 44
all 1847
imp 1848 44
imp 409 1849
* 220 1090
+ 1851 1481
v n37
* 1853 1108
* 1475 1113
+ 1854 1855
+ 1852 1856
+ 1857 17
* 285 1090
+ 1859 1473
* 1475 1108
* 1853 1113
+ 1861 1862
+ 1860 1863
+ 1864 57
= 1858 1865
* 259 1090
+ 1867 1493
+ 1089 1868
+ 1869 1
* 155 1090
+ 1871 1489
+ 1099 1872
+ 1873 5
= 1870 1874
imp 1875 44
imp 128 1876
imp 1877 44
imp 1878 44
imp 1866 1879
imp 1880 44
imp 1881 44
imp 126 1882
imp 1883 44
imp 1884 44
imp 304 1885
imp 1886 44
imp 1887 44
imp 295 1888
imp 1889 44
imp 1890 44
all 1891
imp 1892 44
imp 1893 44
all 1894
imp 1895 44
imp 1896 44
all 1897
imp 1898 44
imp 1899 44
all 1900
imp 1901 44
imp 1902 44
all 1903
imp 1904 44
imp 1905 44
all 1906
imp 1907 44
imp 1908 44
all 1909
imp 1910 44
imp 1911 44
all 1912
imp 1913 44
imp 284 1914
imp 268 1915
imp 1260 1916
all 1917
all 1918
all 1919
imp 1920 44
imp 1256 1921
imp 1922 44
imp 1923 44
imp 216 1924
imp 1925 44
imp 1926 44
all 1927
imp 1928 44
imp 1929 44
all 1930
imp 1931 44
= 183 57
= 186 17
= 187 1
= 220 5
imp 1936 44
imp 1935 1937
imp 1938 44
imp 1939 44
imp 1934 1940
imp 1941 44
imp 1942 44
imp 1933 1943
imp 1944 44
imp 1932 1945
all 1946
all 1947
all 1948
all 1949
imp 1240 1950
imp 1236 1951
imp 1952 44
imp 1850 1953
imp 1954 44
+ 86 259
* 1956 1956
+ 1957 86
+ 1958 419
* 1959 1959
+ 1960 1958
s 1961
+ 1962 1
= 1963 427
imp 1964 44
all 1965
imp 1966 44
+ 432 1961
= 17 1968
imp 1969 44
all 1970
imp 1971 44
imp 1972 44
imp 1967 1973
imp 1974 44
imp 444 1833
all 1976
all 1977
all 1978
imp 1979 44
imp 1975 1980
imp 1981 44
imp 1982 44
imp 216 1983
imp 1984 44
imp 1985 44
all 1986
imp 1987 44
imp 1988 44
all 1989
imp 1990 44
imp 1615 1991
= 83 0
= 410 83
imp 1994 44
all 1995
imp 1996 44
s 132
* 1998 5
s 1999
= 424 2000
imp 2001 44
all 2002
imp 2003 44
* 1 2000
+ 2005 422
= 17 2006
imp 2007 44
all 2008
imp 2009 44
imp 2010 44
imp 2004 2011
imp 2012 44
= 246 1352
imp 2014 44
all 2015
imp 2016 44
imp 2017 1916
all 2018
all 2019
all 2020
imp 2021 44
imp 2013 2022
imp 2023 44
imp 2024 44
imp 216 2025
imp 2026 44
imp 2027 44
all 2028
imp 2029 44
imp 2030 44
all 2031
imp 2032 44
= 83 57
imp 2034 659
imp 2035 44
imp 2033 2036
all 2037
all 2038
all 2039
all 2040
imp 1997 2041
imp 1993 2042
imp 2043 44
imp 1992 2044
imp 2045 44
+ 86 83
s 2047
+ 2048 1
+ 87 82
= 2049 2050
imp 2051 44
all 2052
imp 2053 44
+ 259 5
s 2055
+ 2056 1
+ 155 17
= 2057 2058
imp 2059 44
all 2060
imp 2061 44
imp 2054 2062
imp 2046 2063
imp 1955 2064
imp 896 2065
imp 960 2066
imp 1756 2067
imp 1714 2068
imp 894 2069
imp 892 2070
imp 1699 2071
all 2072
all 2073
* 137 132
= 2075 0
* 160 160
+ 2077 1700
* 132 1326
* 137 1333
+ 2079 2080
+ 2078 2081
+ 2082 0
* 628 160
+ 2084 1323
* 137 1326
* 132 1333
+ 2086 2087
+ 2085 2088
+ 2089 109
= 2083 2090
+ 109 160
s 2092
+ 2093 1
= 2094 132
imp 2095 44
all 2096
imp 2097 44
+ 425 1
= 2099 628
imp 2100 44
all 2101
imp 2102 44
* 313 139
+ 1732 2104
+ 131 2105
+ 2106 0
* 313 135
+ 2108 1728
+ 145 2109
+ 2110 109
= 2107 2111
+ 1727 1352
+ 2113 1
= 2114 163
imp 2115 44
all 2116
imp 2117 44
imp 159 2118
imp 2112 2119
imp 128 2120
imp 126 2121
all 2122
all 2123
all 2124
all 2125
imp 2126 44
imp 2103 2127
imp 2128 44
imp 2129 44
imp 2098 2130
imp 2131 44
= 228 1070
imp 2133 44
all 2134
imp 2135 44
+ 1075 226
= 17 2137
imp 2138 44
all 2139
imp 2140 44
imp 2141 44
imp 2136 2142
imp 2143 44
imp 1087 529
all 2145
all 2146
all 2147
imp 2148 44
imp 2144 2149
imp 2150 44
imp 2151 44
imp 216 2152
imp 2153 44
imp 2154 44
all 2155
imp 2156 44
imp 2157 44
all 2158
imp 2159 44
imp 1236 2160
* 220 1475
+ 2162 1859
v n38
* 2164 1490
* 1853 1494
+ 2165 2166
+ 2163 2167
+ 2168 17
* 285 1475
+ 2170 1851
* 1853 1490
* 2164 1494
+ 2172 2173
+ 2171 2174
+ 2175 57
= 2169 2176
* 259 1475
+ 2178 1871
+ 1474 2179
+ 2180 1
* 155 1475
+ 2182 1867
+ 1482 2183
+ 2184 5
= 2181 2185
imp 2186 44
imp 128 2187
imp 2188 44
imp 2189 44
imp 2177 2190
imp 2191 44
imp 2192 44
imp 126 2193
imp 2194 44
imp 2195 44
imp 304 2196
imp 2197 44
imp 2198 44
imp 295 2199
imp 2200 44
imp 2201 44
all 2202
imp 2203 44
imp 2204 44
all 2205
imp 2206 44
imp 2207 44
all 2208
imp 2209 44
imp 2210 44
all 2211
imp 2212 44
imp 2213 44
all 2214
imp 2215 44
imp 2216 44
all 2217
imp 2218 44
imp 2219 44
all 2220
imp 2221 44
imp 2222 44
all 2223
imp 2224 44
imp 284 2225
imp 268 2226
imp 1639 2227
all 2228
all 2229
all 2230
imp 2231 44
imp 1635 2232
imp 2233 44
imp 2234 44
imp 216 2235
imp 2236 44
imp 2237 44
all 2238
imp 2239 44
imp 2240 44
all 2241
imp 2242 44
imp 2243 558
all 2244
all 2245
all 2246
all 2247
imp 1619 2248
imp 1615 2249
imp 2250 44
imp 2161 2251
imp 2252 44
imp 1260 529
all 2254
all 2255
all 2256
imp 2257 44
imp 1256 2258
imp 2259 44
imp 2260 44
imp 216 2261
imp 2262 44
imp 2263 44
all 2264
imp 2265 44
imp 2266 44
all 2267
imp 2268 44
imp 1993 2269
= 82 0
= 410 82
imp 2272 44
all 2273
imp 2274 44
s 137
* 2276 5
s 2277
= 424 2278
imp 2279 44
all 2280
imp 2281 44
* 1 2278
+ 2283 422
= 17 2284
imp 2285 44
all 2286
imp 2287 44
imp 2288 44
imp 2282 2289
imp 2290 44
= 246 1727
imp 2292 44
all 2293
imp 2294 44
imp 2295 2227
all 2296
all 2297
all 2298
imp 2299 44
imp 2291 2300
imp 2301 44
imp 2302 44
imp 216 2303
imp 2304 44
imp 2305 44
all 2306
imp 2307 44
imp 2308 44
all 2309
imp 2310 44
imp 2311 661
all 2312
all 2313
all 2314
all 2315
imp 2275 2316
imp 2271 2317
imp 2318 44
imp 2270 2319
imp 2320 44
+ 83 82
s 2322
+ 2323 1
+ 86 79
= 2324 2325
imp 2326 44
all 2327
imp 2328 44
imp 2329 687
imp 2321 2330
imp 2253 2331
imp 85 2332
imp 89 2333
imp 2132 2334
imp 2091 2335
imp 81 2336
imp 1324 2337
imp 2076 2338
all 2339
all 2340
all 2341
* 927 137
= 2343 0
* 132 132
+ 2345 2077
* 137 1701
* 927 1708
+ 2347 2348
+ 2346 2349
+ 2350 0
* 160 132
+ 2352 1698
* 927 1701
* 137 1708
+ 2354 2355
+ 2353 2356
+ 2357 109
= 2351 2358
+ 109 132
s 2360
+ 2361 1
= 2362 137
imp 2363 44
all 2364
imp 2365 44
+ 1241 1
= 2367 160
imp 2368 44
all 2369
imp 2370 44
* 311 139
+ 2108 2372
+ 131 2373
+ 2374 0
* 311 135
+ 2376 2104
+ 145 2377
+ 2378 109
= 2375 2379
+ 313 1727
+ 2381 1
= 2382 163
imp 2383 44
all 2384
imp 2385 44
imp 159 2386
imp 2380 2387
imp 128 2388
imp 126 2389
all 2390
all 2391
all 2392
all 2393
imp 2394 44
imp 2371 2395
imp 2396 44
imp 2397 44
imp 2366 2398
imp 2399 44
+ 186 220
* 2401 2401
+ 2402 186
+ 1198 2403
* 2404 2404
+ 2405 1198
s 2406
+ 2407 1
= 2408 427
imp 2409 44
all 2410
imp 2411 44
+ 432 2406
= 17 2413
imp 2414 44
all 2415
imp 2416 44
imp 2417 44
imp 2412 2418
imp 2419 44
imp 444 1157
all 2421
all 2422
all 2423
imp 2424 44
imp 2420 2425
imp 2426 44
imp 2427 44
imp 216 2428
imp 2429 44
imp 2430 44
all 2431
imp 2432 44
imp 2433 44
all 2434
imp 2435 44
imp 1615 2436
* 220 1853
+ 2438 2170
v n39
* 2440 1868
* 2164 1872
+ 2441 2442
+ 2439 2443
+ 2444 17
* 285 1853
+ 2446 2162
* 2164 1868
* 2440 1872
+ 2448 2449
+ 2447 2450
+ 2451 57
= 2445 2452
* 259 1853
+ 2454 2182
+ 1852 2455
+ 2456 1
* 155 1853
+ 2458 2178
+ 1860 2459
+ 2460 5
= 2457 2461
imp 2462 44
imp 128 2463
imp 2464 44
imp 2465 44
imp 2453 2466
imp 2467 44
imp 2468 44
imp 126 2469
imp 2470 44
imp 2471 44
imp 304 2472
imp 2473 44
imp 2474 44
imp 295 2475
imp 2476 44
imp 2477 44
all 2478
imp 2479 44
imp 2480 44
all 2481
imp 2482 44
imp 2483 44
all 2484
imp 2485 44
imp 2486 44
all 2487
imp 2488 44
imp 2489 44
all 2490
imp 2491 44
imp 2492 44
all 2493
imp 2494 44
imp 2495 44
all 2496
imp 2497 44
imp 2498 44
all 2499
imp 2500 44
imp 284 2501
imp 268 2502
imp 2017 2503
all 2504
all 2505
all 2506
imp 2507 44
imp 2013 2508
imp 2509 44
imp 2510 44
imp 216 2511
imp 2512 44
imp 2513 44
all 2514
imp 2515 44
imp 2516 44
all 2517
imp 2518 44
imp 1279 550
imp 2520 44
imp 2521 44
imp 1278 2522
imp 2523 44
imp 2524 44
imp 1277 2525
imp 2526 44
imp 2519 2527
all 2528
all 2529
all 2530
all 2531
imp 1997 2532
imp 1993 2533
imp 2534 44
imp 2437 2535
imp 2536 44
imp 1639 1157
all 2538
all 2539
all 2540
imp 2541 44
imp 1635 2542
imp 2543 44
imp 2544 44
imp 216 2545
imp 2546 44
imp 2547 44
all 2548
imp 2549 44
imp 2550 44
all 2551
imp 2552 44
imp 2271 2553
= 79 0
= 410 79
imp 2556 44
all 2557
imp 2558 44
s 927
* 2560 5
s 2561
= 424 2562
imp 2563 44
all 2564
imp 2565 44
* 1 2562
+ 2567 422
= 17 2568
imp 2569 44
all 2570
imp 2571 44
imp 2572 44
imp 2566 2573
imp 2574 44
= 246 313
imp 2576 44
all 2577
imp 2578 44
imp 2579 2503
all 2580
all 2581
all 2582
imp 2583 44
imp 2575 2584
imp 2585 44
imp 2586 44
imp 216 2587
imp 2588 44
imp 2589 44
all 2590
imp 2591 44
imp 2592 44
all 2593
imp 2594 44
imp 2595 661
all 2596
all 2597
all 2598
all 2599
imp 2559 2600
imp 2555 2601
imp 2602 44
imp 2554 2603
imp 2604 44
+ 82 79
s 2606
+ 2607 1
+ 83 78
= 2608 2609
imp 2610 44
all 2611
imp 2612 44
+ 220 5
s 2614
+ 2615 1
= 2616 683
imp 2617 44
all 2618
imp 2619 44
imp 2613 2620
imp 2605 2621
imp 2537 2622
imp 894 2623
imp 896 2624
imp 2400 2625
imp 2359 2626
imp 892 2627
imp 1699 2628
imp 2344 2629
all 2630
all 2631
all 2632
all 2633
* 1352 927
= 2635 0
* 137 137
+ 2637 2345
* 927 2078
* 1352 2085
+ 2639 2640
+ 2638 2641
+ 2642 0
* 132 137
+ 2644 2075
* 1352 2078
* 927 2085
+ 2646 2647
+ 2645 2648
+ 2649 109
= 2643 2650
+ 109 137
s 2652
+ 2653 1
= 2654 927
imp 2655 44
all 2656
imp 2657 44
+ 1620 1
= 2659 132
imp 2660 44
all 2661
imp 2662 44
* 307 139
+ 2376 2664
+ 131 2665
+ 2666 0
* 307 135
+ 2668 2372
+ 145 2669
+ 2670 109
= 2667 2671
+ 311 313
+ 2673 1
= 2674 163
imp 2675 44
all 2676
imp 2677 44
imp 159 2678
imp 2672 2679
imp 128 2680
imp 126 2681
all 2682
all 2683
all 2684
all 2685
imp 2686 44
imp 2663 2687
imp 2688 44
imp 2689 44
imp 2658 2690
imp 2691 44
+ 1580 223
* 2693 2693
+ 2694 1580
s 2695
+ 2696 1
= 2697 1243
imp 2698 44
all 2699
imp 2700 44
+ 1248 2695
= 17 2702
imp 2703 44
all 2704
imp 2705 44
imp 2706 44
imp 2701 2707
imp 2708 44
imp 1260 1538
all 2710
all 2711
all 2712
imp 2713 44
imp 2709 2714
imp 2715 44
imp 2716 44
imp 216 2717
imp 2718 44
imp 2719 44
all 2720
imp 2721 44
imp 2722 44
all 2723
imp 2724 44
imp 1993 2725
* 220 2164
+ 2727 2446
v n40
* 2729 2179
* 2440 2183
+ 2730 2731
+ 2728 2732
+ 2733 17
* 285 2164
+ 2735 2438
* 2440 2179
* 2729 2183
+ 2737 2738
+ 2736 2739
+ 2740 57
= 2734 2741
* 259 2164
+ 2743 2458
+ 2163 2744
+ 2745 1
* 155 2164
+ 2747 2454
+ 2171 2748
+ 2749 5
= 2746 2750
imp 2751 44
imp 128 2752
imp 2753 44
imp 2754 44
imp 2742 2755
imp 2756 44
imp 2757 44
imp 126 2758
imp 2759 44
imp 2760 44
imp 304 2761
imp 2762 44
imp 2763 44
imp 295 2764
imp 2765 44
imp 2766 44
all 2767
imp 2768 44
imp 2769 44
all 2770
imp 2771 44
imp 2772 44
all 2773
imp 2774 44
imp 2775 44
all 2776
imp 2777 44
imp 2778 44
all 2779
imp 2780 44
imp 2781 44
all 2782
imp 2783 44
imp 2784 44
all 2785
imp 2786 44
imp 2787 44
all 2788
imp 2789 44
imp 284 2790
imp 268 2791
imp 2295 2792
all 2793
all 2794
all 2795
imp 2796 44
imp 2291 2797
imp 2798 44
imp 2799 44
imp 216 2800
imp 2801 44
imp 2802 44
all 2803
imp 2804 44
imp 2805 44
all 2806
imp 2807 44
imp 1657 553
imp 2809 44
imp 2810 44
imp 1656 2811
imp 2812 44
imp 2808 2813
all 2814
all 2815
all 2816
all 2817
imp 2275 2818
imp 2271 2819
imp 2820 44
imp 2726 2821
imp 2822 44
imp 2017 1538
all 2824
all 2825
all 2826
imp 2827 44
imp 2013 2828
imp 2829 44
imp 2830 44
imp 216 2831
imp 2832 44
imp 2833 44
all 2834
imp 2835 44
imp 2836 44
all 2837
imp 2838 44
imp 2555 2839
= 78 0
= 410 78
imp 2842 44
all 2843
imp 2844 44
s 1352
* 2846 5
s 2847
= 424 2848
imp 2849 44
all 2850
imp 2851 44
* 1 2848
+ 2853 422
= 17 2854
imp 2855 44
all 2856
imp 2857 44
imp 2858 44
imp 2852 2859
imp 2860 44
= 246 311
imp 2862 44
all 2863
imp 2864 44
imp 2865 2792
all 2866
all 2867
all 2868
imp 2869 44
imp 2861 2870
imp 2871 44
imp 2872 44
imp 216 2873
imp 2874 44
imp 2875 44
all 2876
imp 2877 44
imp 2878 44
all 2879
imp 2880 44
imp 2881 661
all 2882
all 2883
all 2884
all 2885
imp 2845 2886
imp 2841 2887
imp 2888 44
imp 2840 2889
imp 2890 44
+ 79 78
s 2892
+ 2893 1
+ 82 628
= 2894 2895
imp 2896 44
all 2897
imp 2898 44
imp 2899 687
imp 2891 2900
imp 2823 2901
imp 81 2902
imp 85 2903
imp 2692 2904
imp 2651 2905
imp 1324 2906
imp 2076 2907
imp 2636 2908
all 2909
all 2910
all 2911
all 2912
all 2913
* 1727 1352
= 2915 0
* 927 927
+ 2917 2637
* 1352 2346
* 1727 2353
+ 2919 2920
+ 2918 2921
+ 2922 0
* 137 927
+ 2924 2343
* 1727 2346
* 1352 2353
+ 2926 2927
+ 2925 2928
+ 2929 109
= 2923 2930
+ 109 927
s 2932
+ 2933 1
= 2934 1352
imp 2935 44
all 2936
imp 2937 44
+ 1998 1
= 2939 137
imp 2940 44
all 2941
imp 2942 44
* 305 139
+ 2668 2944
+ 131 2945
+ 2946 0
* 305 135
+ 2948 2664
+ 145 2949
+ 2950 109
= 2947 2951
+ 307 311
+ 2953 1
= 2954 163
imp 2955 44
all 2956
imp 2957 44
imp 159 2958
imp 2952 2959
imp 128 2960
imp 126 2961
all 2962
all 2963
all 2964
all 2965
imp 2966 44
imp 2943 2967
imp 2968 44
imp 2969 44
imp 2938 2970
imp 2971 44
+ 86 186
* 2973 2973
+ 2974 86
+ 2975 223
* 2976 2976
+ 2977 2975
s 2978
+ 2979 1
= 2980 1622
imp 2981 44
all 2982
imp 2983 44
+ 1627 2978
= 17 2985
imp 2986 44
all 2987
imp 2988 44
imp 2989 44
imp 2984 2990
imp 2991 44
imp 1639 1916
all 2993
all 2994
all 2995
imp 2996 44
imp 2992 2997
imp 2998 44
imp 2999 44
imp 216 3000
imp 3001 44
imp 3002 44
all 3003
imp 3004 44
imp 3005 44
all 3006
imp 3007 44
imp 2271 3008
* 220 2440
+ 3010 2735
v n41
* 3012 2455
* 2729 2459
+ 3013 3014
+ 3011 3015
+ 3016 17
* 285 2440
+ 3018 2727
* 2729 2455
* 3012 2459
+ 3020 3021
+ 3019 3022
+ 3023 57
= 3017 3024
* 259 2440
+ 3026 2747
+ 2439 3027
+ 3028 1
* 155 2440
+ 3030 2743
+ 2447 3031
+ 3032 5
= 3029 3033
imp 3034 44
imp 128 3035
imp 3036 44
imp 3037 44
imp 3025 3038
imp 3039 44
imp 3040 44
imp 126 3041
imp 3042 44
imp 3043 44
imp 304 3044
imp 3045 44
imp 3046 44
imp 295 3047
imp 3048 44
imp 3049 44
all 3050
imp 3051 44
imp 3052 44
all 3053
imp 3054 44
imp 3055 44
all 3056
imp 3057 44
imp 3058 44
all 3059
imp 3060 44
imp 3061 44
all 3062
imp 3063 44
imp 3064 44
all 3065
imp 3066 44
imp 3067 44
all 3068
imp 3069 44
imp 3070 44
all 3071
imp 3072 44
imp 284 3073
imp 268 3074
imp 2579 3075
all 3076
all 3077
all 3078
imp 3079 44
imp 2575 3080
imp 3081 44
imp 3082 44
imp 216 3083
imp 3084 44
imp 3085 44
all 3086
imp 3087 44
imp 3088 44
all 3089
imp 3090 44
imp 2034 556
imp 3092 44
imp 3091 3093
all 3094
all 3095
all 3096
all 3097
imp 2559 3098
imp 2555 3099
imp 3100 44
imp 3009 3101
imp 3102 44
imp 2295 1916
all 3104
all 3105
all 3106
imp 3107 44
imp 2291 3108
imp 3109 44
imp 3110 44
imp 216 3111
imp 3112 44
imp 3113 44
all 3114
imp 3115 44
imp 3116 44
all 3117
imp 3118 44
imp 2841 3119
= 628 0
= 410 628
imp 3122 44
all 3123
imp 3124 44
s 1727
* 3126 5
s 3127
= 424 3128
imp 3129 44
all 3130
imp 3131 44
* 1 3128
+ 3133 422
= 17 3134
imp 3135 44
all 3136
imp 3137 44
imp 3138 44
imp 3132 3139
imp 3140 44
= 246 307
imp 3142 44
all 3143
imp 3144 44
imp 3145 3075
all 3146
all 3147
all 3148
imp 3149 44
imp 3141 3150
imp 3151 44
imp 3152 44
imp 216 3153
imp 3154 44
imp 3155 44
all 3156
imp 3157 44
imp 3158 44
all 3159
imp 3160 44
imp 3161 661
all 3162
all 3163
all 3164
all 3165
imp 3125 3166
imp 3121 3167
imp 3168 44
imp 3120 3169
imp 3170 44
+ 78 628
s 3172
+ 3173 1
+ 79 160
= 3174 3175
imp 3176 44
all 3177
imp 3178 44
imp 3179 687
imp 3171 3180
imp 3103 3181
imp 892 3182
imp 894 3183
imp 2972 3184
imp 2931 3185
imp 1699 3186
imp 2344 3187
imp 2916 3188
all 3189
all 3190
all 3191
all 3192
all 3193
all 3194
* 313 1727
= 3196 0
* 1352 1352
+ 3198 2917
* 1727 2638
* 313 2645
+ 3200 3201
+ 3199 3202
+ 3203 0
* 927 1352
+ 3205 2635
* 313 2638
* 1727 2645
+ 3207 3208
+ 3206 3209
+ 3210 109
= 3204 3211
+ 109 1352
s 3213
+ 3214 1
= 3215 1727
imp 3216 44
all 3217
imp 3218 44
+ 2276 1
= 3220 927
imp 3221 44
all 3222
imp 3223 44
* 317 139
+ 2948 3225
+ 131 3226
+ 3227 0
* 317 135
+ 3229 2944
+ 145 3230
+ 3231 109
= 3228 3232
+ 305 307
+ 3234 1
= 3235 163
imp 3236 44
all 3237
imp 3238 44
imp 159 3239
imp 3233 3240
imp 128 3241
imp 126 3242
all 3243
all 3244
all 3245
all 3246
imp 3247 44
imp 3224 3248
imp 3249 44
imp 3250 44
imp 3219 3251
imp 3252 44
= 228 2000
imp 3254 44
all 3255
imp 3256 44
+ 2005 226
= 17 3258
imp 3259 44
all 3260
imp 3261 44
imp 3262 44
imp 3257 3263
imp 3264 44
imp 2017 2227
all 3266
all 3267
all 3268
imp 3269 44
imp 3265 3270
imp 3271 44
imp 3272 44
imp 216 3273
imp 3274 44
imp 3275 44
all 3276
imp 3277 44
imp 3278 44
all 3279
imp 3280 44
imp 2555 3281
* 220 2729
+ 3283 3018
v n42
* 3285 2744
* 3012 2748
+ 3286 3287
+ 3284 3288
+ 3289 17
* 285 2729
+ 3291 3010
* 3012 2744
* 3285 2748
+ 3293 3294
+ 3292 3295
+ 3296 57
= 3290 3297
* 259 2729
+ 3299 3030
+ 2728 3300
+ 3301 1
* 155 2729
+ 3303 3026
+ 2736 3304
+ 3305 5
= 3302 3306
imp 3307 44
imp 128 3308
imp 3309 44
imp 3310 44
imp 3298 3311
imp 3312 44
imp 3313 44
imp 126 3314
imp 3315 44
imp 3316 44
imp 304 3317
imp 3318 44
imp 3319 44
imp 295 3320
imp 3321 44
imp 3322 44
all 3323
imp 3324 44
imp 3325 44
all 3326
imp 3327 44
imp 3328 44
all 3329
imp 3330 44
imp 3331 44
all 3332
imp 3333 44
imp 3334 44
all 3335
imp 3336 44
imp 3337 44
all 3338
imp 3339 44
imp 3340 44
all 3341
imp 3342 44
imp 3343 44
all 3344
imp 3345 44
imp 284 3346
imp 268 3347
imp 2865 3348
all 3349
all 3350
all 3351
imp 3352 44
imp 2861 3353
imp 3354 44
imp 3355 44
imp 216 3356
imp 3357 44
imp 3358 44
all 3359
imp 3360 44
imp 3361 44
all 3362
imp 3363 44
imp 3364 558
all 3365
all 3366
all 3367
all 3368
imp 2845 3369
imp 2841 3370
imp 3371 44
imp 3282 3372
imp 3373 44
imp 2579 2227
all 3375
all 3376
all 3377
imp 3378 44
imp 2575 3379
imp 3380 44
imp 3381 44
imp 216 3382
imp 3383 44
imp 3384 44
all 3385
imp 3386 44
imp 3387 44
all 3388
imp 3389 44
imp 3121 3390
= 160 0
= 410 160
imp 3393 44
all 3394
imp 3395 44
s 313
* 3397 5
s 3398
= 424 3399
imp 3400 44
all 3401
imp 3402 44
* 1 3399
+ 3404 422
= 17 3405
imp 3406 44
all 3407
imp 3408 44
imp 3409 44
imp 3403 3410
imp 3411 44
= 246 305
imp 3413 44
all 3414
imp 3415 44
imp 3416 3348
all 3417
all 3418
all 3419
imp 3420 44
imp 3412 3421
imp 3422 44
imp 3423 44
imp 216 3424
imp 3425 44
imp 3426 44
all 3427
imp 3428 44
imp 3429 44
all 3430
imp 3431 44
imp 3432 661
all 3433
all 3434
all 3435
all 3436
imp 3396 3437
imp 3392 3438
imp 3439 44
imp 3391 3440
imp 3441 44
+ 628 160
s 3443
+ 3444 1
+ 78 132
= 3445 3446
imp 3447 44
all 3448
imp 3449 44
imp 3450 687
imp 3442 3451
imp 3374 3452
imp 1324 3453
imp 81 3454
imp 3253 3455
imp 3212 3456
imp 2076 3457
imp 2636 3458
imp 3197 3459
all 3460
all 3461
all 3462
all 3463
all 3464
all 3465
all 3466
* 311 313
= 3468 0
* 1727 1727
+ 3470 3198
* 313 2918
* 311 2925
+ 3472 3473
+ 3471 3474
+ 3475 0
* 1352 1727
+ 3477 2915
* 311 2918
* 313 2925
+ 3479 3480
+ 3478 3481
+ 3482 109
= 3476 3483
+ 109 1727
s 3485
+ 3486 1
= 3487 313
imp 3488 44
all 3489
imp 3490 44
+ 2560 1
= 3492 1352
imp 3493 44
all 3494
imp 3495 44
* 310 139
+ 3229 3497
+ 131 3498
+ 3499 0
* 310 135
+ 3501 3225
+ 145 3502
+ 3503 109
= 3500 3504
+ 317 305
+ 3506 1
= 3507 163
imp 3508 44
all 3509
imp 3510 44
imp 159 3511
imp 3505 3512
imp 128 3513
imp 126 3514
all 3515
all 3516
all 3517
all 3518
imp 3519 44
imp 3496 3520
imp 3521 44
imp 3522 44
imp 3491 3523
imp 3524 44
* 132 187
= 3526 0
= 228 2278
imp 3528 44
all 3529
imp 3530 44
+ 2283 226
= 17 3532
imp 3533 44
all 3534
imp 3535 44
imp 3536 44
imp 3531 3537
imp 3538 44
imp 2295 2503
all 3540
all 3541
all 3542
imp 3543 44
imp 3539 3544
imp 3545 44
imp 3546 44
imp 216 3547
imp 3548 44
imp 3549 44
all 3550
imp 3551 44
imp 3552 44
all 3553
imp 3554 44
imp 2841 3555
* 220 3012
+ 3557 3291
v n43
* 3559 3027
* 3285 3031
+ 3560 3561
+ 3558 3562
+ 3563 17
* 285 3012
+ 3565 3283
* 3285 3027
* 3559 3031
+ 3567 3568
+ 3566 3569
+ 3570 57
= 3564 3571
* 259 3012
+ 3573 3303
+ 3011 3574
+ 3575 1
* 155 3012
+ 3577 3299
+ 3019 3578
+ 3579 5
= 3576 3580
imp 3581 44
imp 128 3582
imp 3583 44
imp 3584 44
imp 3572 3585
imp 3586 44
imp 3587 44
imp 126 3588
imp 3589 44
imp 3590 44
imp 304 3591
imp 3592 44
imp 3593 44
imp 295 3594
imp 3595 44
imp 3596 44
all 3597
imp 3598 44
imp 3599 44
all 3600
imp 3601 44
imp 3602 44
all 3603
imp 3604 44
imp 3605 44
all 3606
imp 3607 44
imp 3608 44
all 3609
imp 3610 44
imp 3611 44
all 3612
imp 3613 44
imp 3614 44
all 3615
imp 3616 44
imp 3617 44
all 3618
imp 3619 44
imp 284 3620
imp 268 3621
imp 3145 3622
all 3623
all 3624
all 3625
imp 3626 44
imp 3141 3627
imp 3628 44
imp 3629 44
imp 216 3630
imp 3631 44
imp 3632 44
all 3633
imp 3634 44
imp 3635 44
all 3636
imp 3637 44
imp 3638 558
all 3639
all 3640
all 3641
all 3642
imp 3125 3643
imp 3121 3644
imp 3645 44
imp 3556 3646
imp 3647 44
imp 2865 2503
all 3649
all 3650
all 3651
imp 3652 44
imp 2861 3653
imp 3654 44
imp 3655 44
imp 216 3656
imp 3657 44
imp 3658 44
all 3659
imp 3660 44
imp 3661 44
all 3662
imp 3663 44
imp 569 3664
= 132 0
imp 632 3622
all 3667
all 3668
all 3669
imp 3670 44
imp 627 3671
imp 3672 44
imp 3673 44
imp 216 3674
imp 3675 44
imp 3676 44
all 3677
imp 3678 44
imp 3679 44
all 3680
imp 3681 44
imp 3682 661
all 3683
all 3684
all 3685
all 3686
imp 611 3687
imp 3666 3688
imp 3689 44
imp 3665 3690
imp 3691 44
+ 160 186
s 3693
+ 3694 1
+ 628 137
= 3695 3696
imp 3697 44
all 3698
imp 3699 44
imp 3700 687
imp 3692 3701
imp 3648 3702
imp 3527 3703
imp 892 3704
imp 3525 3705
imp 3484 3706
imp 2344 3707
imp 2916 3708
imp 3469 3709
all 3710
all 3711
all 3712
all 3713
all 3714
all 3715
all 3716
all 3717
* 307 311
= 3719 0
* 313 313
+ 3721 3470
* 311 3199
* 307 3206
+ 3723 3724
+ 3722 3725
+ 3726 0
* 1727 313
+ 3728 3196
* 307 3199
* 311 3206
+ 3730 3731
+ 3729 3732
+ 3733 109
= 3727 3734
+ 109 313
s 3736
+ 3737 1
= 3738 311
imp 3739 44
all 3740
imp 3741 44
+ 2846 1
= 3743 1727
imp 3744 44
all 3745
imp 3746 44
* 447 139
+ 3501 3748
+ 131 3749
+ 3750 0
* 447 135
+ 3752 3497
+ 145 3753
+ 3754 109
= 3751 3755
+ 310 317
+ 3757 1
= 3758 163
imp 3759 44
all 3760
imp 3761 44
imp 159 3762
imp 3756 3763
imp 128 3764
imp 126 3765
all 3766
all 3767
all 3768
all 3769
imp 3770 44
imp 3747 3771
imp 3772 44
imp 3773 44
imp 3742 3774
imp 3775 44
= 228 2562
imp 3777 44
all 3778
imp 3779 44
+ 2567 226
= 17 3781
imp 3782 44
all 3783
imp 3784 44
imp 3785 44
imp 3780 3786
imp 3787 44
imp 2579 2792
all 3789
all 3790
all 3791
imp 3792 44
imp 3788 3793
imp 3794 44
imp 3795 44
imp 216 3796
imp 3797 44
imp 3798 44
all 3799
imp 3800 44
imp 3801 44
all 3802
imp 3803 44
imp 3121 3804
* 220 3285
+ 3806 3565
v n44
* 3808 3300
* 3559 3304
+ 3809 3810
+ 3807 3811
+ 3812 17
* 285 3285
+ 3814 3557
* 3559 3300
* 3808 3304
+ 3816 3817
+ 3815 3818
+ 3819 57
= 3813 3820
* 259 3285
+ 3822 3577
+ 3284 3823
+ 3824 1
* 155 3285
+ 3826 3573
+ 3292 3827
+ 3828 5
= 3825 3829
imp 3830 44
imp 128 3831
imp 3832 44
imp 3833 44
imp 3821 3834
imp 3835 44
imp 3836 44
imp 126 3837
imp 3838 44
imp 3839 44
imp 304 3840
imp 3841 44
imp 3842 44
imp 295 3843
imp 3844 44
imp 3845 44
all 3846
imp 3847 44
imp 3848 44
all 3849
imp 3850 44
imp 3851 44
all 3852
imp 3853 44
imp 3854 44
all 3855
imp 3856 44
imp 3857 44
all 3858
imp 3859 44
imp 3860 44
all 3861
imp 3862 44
imp 3863 44
all 3864
imp 3865 44
imp 3866 44
all 3867
imp 3868 44
imp 284 3869
imp 268 3870
imp 3416 3871
all 3872
all 3873
all 3874
imp 3875 44
imp 3412 3876
imp 3877 44
imp 3878 44
imp 216 3879
imp 3880 44
imp 3881 44
all 3882
imp 3883 44
imp 3884 44
all 3885
imp 3886 44
imp 3887 558
all 3888
all 3889
all 3890
all 3891
imp 3396 3892
imp 3392 3893
imp 3894 44
imp 3805 3895
imp 3896 44
imp 589 2792
all 3898
all 3899
all 3900
imp 3901 44
imp 585 3902
imp 3903 44
imp 3904 44
imp 216 3905
imp 3906 44
imp 3907 44
all 3908
imp 3909 44
imp 3910 44
all 3911
imp 3912 44
imp 569 3913
imp 632 3871
all 3915
all 3916
all 3917
imp 3918 44
imp 627 3919
imp 3920 44
imp 3921 44
imp 216 3922
imp 3923 44
imp 3924 44
all 3925
imp 3926 44
imp 3927 44
all 3928
imp 3929 44
imp 3930 661
all 3931
all 3932
all 3933
all 3934
imp 611 3935
imp 607 3936
imp 3937 44
imp 3914 3938
imp 3939 44
+ 132 186
s 3941
+ 3942 1
+ 160 183
= 3943 3944
imp 3945 44
all 3946
imp 3947 44
imp 3948 687
imp 3940 3949
imp 3897 3950
imp 189 3951
imp 1324 3952
imp 3776 3953
imp 3735 3954
imp 2636 3955
imp 3197 3956
imp 3720 3957
all 3958
all 3959
all 3960
all 3961
all 3962
all 3963
all 3964
all 3965
all 3966
* 305 307
= 3968 0
* 311 311
+ 3970 3721
* 307 3471
* 305 3478
+ 3972 3973
+ 3971 3974
+ 3975 0
* 313 311
+ 3977 3468
* 305 3471
* 307 3478
+ 3979 3980
+ 3978 3981
+ 3982 109
= 3976 3983
+ 109 311
s 3985
+ 3986 1
= 3987 307
imp 3988 44
all 3989
imp 3990 44
+ 3126 1
= 3992 313
imp 3993 44
all 3994
imp 3995 44
* 445 139
+ 3752 3997
+ 131 3998
+ 3999 0
* 445 135
+ 4001 3748
+ 145 4002
+ 4003 109
= 4000 4004
+ 447 310
+ 4006 1
= 4007 163
imp 4008 44
all 4009
imp 4010 44
imp 159 4011
imp 4005 4012
imp 128 4013
imp 126 4014
all 4015
all 4016
all 4017
all 4018
imp 4019 44
imp 3996 4020
imp 4021 44
imp 4022 44
imp 3991 4023
imp 4024 44
* 132 183
= 4026 0
= 228 2848
imp 4028 44
all 4029
imp 4030 44
+ 2853 226
= 17 4032
imp 4033 44
all 4034
imp 4035 44
imp 4036 44
imp 4031 4037
imp 4038 44
imp 2865 3075
all 4040
all 4041
all 4042
imp 4043 44
imp 4039 4044
imp 4045 44
imp 4046 44
imp 216 4047
imp 4048 44
imp 4049 44
all 4050
imp 4051 44
imp 4052 44
all 4053
imp 4054 44
imp 190 4055
* 220 3559
+ 4057 3814
v n45
* 4059 3574
* 3808 3578
+ 4060 4061
+ 4058 4062
+ 4063 17
* 285 3559
+ 4065 3806
* 3808 3574
* 4059 3578
+ 4067 4068
+ 4066 4069
+ 4070 57
= 4064 4071
* 259 3559
+ 4073 3826
+ 3558 4074
+ 4075 1
* 155 3559
+ 4077 3822
+ 3566 4078
+ 4079 5
= 4076 4080
imp 4081 44
imp 128 4082
imp 4083 44
imp 4084 44
imp 4072 4085
imp 4086 44
imp 4087 44
imp 126 4088
imp 4089 44
imp 4090 44
imp 304 4091
imp 4092 44
imp 4093 44
imp 295 4094
imp 4095 44
imp 4096 44
all 4097
imp 4098 44
imp 4099 44
all 4100
imp 4101 44
imp 4102 44
all 4103
imp 4104 44
imp 4105 44
all 4106
imp 4107 44
imp 4108 44
all 4109
imp 4110 44
imp 4111 44
all 4112
imp 4113 44
imp 4114 44
all 4115
imp 4116 44
imp 4117 44
all 4118
imp 4119 44
imp 284 4120
imp 268 4121
imp 444 4122
all 4123
all 4124
all 4125
imp 4126 44
imp 440 4127
imp 4128 44
imp 4129 44
imp 216 4130
imp 4131 44
imp 4132 44
all 4133
imp 4134 44
imp 4135 44
all 4136
imp 4137 44
imp 4138 558
all 4139
all 4140
all 4141
all 4142
imp 414 4143
imp 3666 4144
imp 4145 44
imp 4056 4146
imp 4147 44
imp 589 3075
all 4149
all 4150
all 4151
imp 4152 44
imp 585 4153
imp 4154 44
imp 4155 44
imp 216 4156
imp 4157 44
imp 4158 44
all 4159
imp 4160 44
imp 4161 44
all 4162
imp 4163 44
imp 569 4164
imp 632 4122
all 4166
all 4167
all 4168
imp 4169 44
imp 627 4170
imp 4171 44
imp 4172 44
imp 216 4173
imp 4174 44
imp 4175 44
all 4176
imp 4177 44
imp 4178 44
all 4179
imp 4180 44
imp 4181 661
all 4182
all 4183
all 4184
all 4185
imp 611 4186
imp 607 4187
imp 4188 44
imp 4165 4189
imp 4190 44
+ 137 186
s 4192
+ 4193 1
= 4194 675
imp 4195 44
all 4196
imp 4197 44
imp 4198 687
imp 4191 4199
imp 4148 4200
imp 189 4201
imp 4027 4202
imp 4025 4203
imp 3984 4204
imp 2916 4205
imp 3469 4206
imp 3969 4207
all 4208
all 4209
all 4210
all 4211
all 4212
all 4213
all 4214
all 4215
all 4216
all 4217
* 317 305
= 4219 0
* 307 307
+ 4221 3970
* 305 3722
* 317 3729
+ 4223 4224
+ 4222 4225
+ 4226 0
* 311 307
+ 4228 3719
* 317 3722
* 305 3729
+ 4230 4231
+ 4229 4232
+ 4233 109
= 4227 4234
+ 109 307
s 4236
+ 4237 1
= 4238 305
imp 4239 44
all 4240
imp 4241 44
+ 3397 1
= 4243 311
imp 4244 44
all 4245
imp 4246 44
* 455 139
+ 4001 4248
+ 131 4249
+ 4250 0
* 455 135
+ 4252 3997
+ 145 4253
+ 4254 109
= 4251 4255
+ 445 447
+ 4257 1
= 4258 163
imp 4259 44
all 4260
imp 4261 44
imp 159 4262
imp 4256 4263
imp 128 4264
imp 126 4265
all 4266
all 4267
all 4268
all 4269
imp 4270 44
imp 4247 4271
imp 4272 44
imp 4273 44
imp 4242 4274
imp 4275 44
imp 250 3348
all 4277
all 4278
all 4279
imp 4280 44
imp 244 4281
imp 4282 44
imp 4283 44
imp 216 4284
imp 4285 44
imp 4286 44
all 4287
imp 4288 44
imp 4289 44
all 4290
imp 4291 44
imp 190 4292
* 220 3808
+ 4294 4065
v n46
* 4296 3823
* 4059 3827
+ 4297 4298
+ 4295 4299
+ 4300 17
* 285 3808
+ 4302 4057
* 4059 3823
* 4296 3827
+ 4304 4305
+ 4303 4306
+ 4307 57
= 4301 4308
* 259 3808
+ 4310 4077
+ 3807 4311
+ 4312 1
* 155 3808
+ 4314 4073
+ 3815 4315
+ 4316 5
= 4313 4317
imp 4318 44
imp 128 4319
imp 4320 44
imp 4321 44
imp 4309 4322
imp 4323 44
imp 4324 44
imp 126 4325
imp 4326 44
imp 4327 44
imp 304 4328
imp 4329 44
imp 4330 44
imp 295 4331
imp 4332 44
imp 4333 44
all 4334
imp 4335 44
imp 4336 44
all 4337
imp 4338 44
imp 4339 44
all 4340
imp 4341 44
imp 4342 44
all 4343
imp 4344 44
imp 4345 44
all 4346
imp 4347 44
imp 4348 44
all 4349
imp 4350 44
imp 4351 44
all 4352
imp 4353 44
imp 4354 44
all 4355
imp 4356 44
imp 284 4357
imp 268 4358
imp 444 4359
all 4360
all 4361
all 4362
imp 4363 44
imp 440 4364
imp 4365 44
imp 4366 44
imp 216 4367
imp 4368 44
imp 4369 44
all 4370
imp 4371 44
imp 4372 44
all 4373
imp 4374 44
imp 4375 558
all 4376
all 4377
all 4378
all 4379
imp 414 4380
imp 409 4381
imp 4382 44
imp 4293 4383
imp 4384 44
imp 589 3348
all 4386
all 4387
all 4388
imp 4389 44
imp 585 4390
imp 4391 44
imp 4392 44
imp 216 4393
imp 4394 44
imp 4395 44
all 4396
imp 4397 44
imp 4398 44
all 4399
imp 4400 44
imp 569 4401
imp 632 4359
all 4403
all 4404
all 4405
imp 4406 44
imp 627 4407
imp 4408 44
imp 4409 44
imp 216 4410
imp 4411 44
imp 4412 44
all 4413
imp 4414 44
imp 4415 44
all 4416
imp 4417 44
imp 4418 661
all 4419
all 4420
all 4421
all 4422
imp 611 4423
imp 607 4424
imp 4425 44
imp 4402 4426
imp 4427 44
imp 4428 688
imp 4385 4429
imp 189 4430
imp 185 4431
imp 4276 4432
imp 4235 4433
imp 3197 4434
imp 3720 4435
imp 4220 4436
all 4437
all 4438
all 4439
all 4440
all 4441
all 4442
all 4443
all 4444
all 4445
all 4446
all 4447
* 310 317
= 4449 0
* 311 87
= 4451 0
* 305 305
+ 4453 4221
+ 3970 94
* 317 4455
* 87 311
+ 4457 4451
* 310 4458
+ 4456 4459
+ 4454 4460
+ 4461 0
* 307 305
+ 4463 3968
* 310 4455
* 317 4458
+ 4465 4466
+ 4464 4467
+ 4468 109
= 4462 4469
+ 109 305
s 4471
+ 4472 1
= 4473 317
imp 4474 44
all 4475
imp 4476 44
= 120 307
imp 4478 44
all 4479
imp 4480 44
* 450 139
+ 4252 4482
+ 131 4483
+ 4484 0
* 450 135
+ 4486 4248
+ 145 4487
+ 4488 109
= 4485 4489
+ 455 445
+ 4491 1
= 4492 163
imp 4493 44
all 4494
imp 4495 44
imp 159 4496
imp 4490 4497
imp 128 4498
imp 126 4499
all 4500
all 4501
all 4502
all 4503
imp 4504 44
imp 4481 4505
imp 4506 44
imp 4507 44
imp 4477 4508
imp 4509 44
+ 3026 314
* 3559 4511
+ 3030 319
* 3285 4513
+ 4512 4514
+ 3558 4515
+ 4516 17
* 3285 4511
* 3559 4513
+ 4518 4519
+ 3566 4520
+ 4521 57
= 4517 4522
+ 3010 335
+ 4524 3574
+ 4525 1
+ 3018 343
+ 4527 3578
+ 4528 5
= 4526 4529
imp 4530 44
imp 128 4531
imp 4532 44
imp 4533 44
imp 4523 4534
imp 4535 44
imp 4536 44
imp 126 4537
imp 4538 44
imp 4539 44
imp 304 4540
imp 4541 44
imp 4542 44
imp 295 4543
imp 4544 44
imp 4545 44
all 4546
imp 4547 44
imp 4548 44
all 4549
imp 4550 44
imp 4551 44
all 4552
imp 4553 44
imp 4554 44
all 4555
imp 4556 44
imp 4557 44
all 4558
imp 4559 44
imp 4560 44
all 4561
imp 4562 44
imp 4563 44
all 4564
imp 4565 44
imp 4566 44
all 4567
imp 4568 44
imp 284 4569
imp 268 4570
imp 250 4571
all 4572
all 4573
all 4574
imp 4575 44
imp 244 4576
imp 4577 44
imp 4578 44
imp 216 4579
imp 4580 44
imp 4581 44
all 4582
imp 4583 44
imp 4584 44
all 4585
imp 4586 44
imp 190 4587
* 220 4059
+ 4589 4302
v n47
+ 4073 452
* 4591 4592
+ 4077 457
* 4296 4594
+ 4593 4595
+ 4590 4596
+ 4597 17
* 285 4059
+ 4599 4294
* 4296 4592
* 4591 4594
+ 4601 4602
+ 4600 4603
+ 4604 57
= 4598 4605
+ 4057 473
* 259 4059
+ 4608 4314
+ 4607 4609
+ 4610 1
+ 4065 481
* 155 4059
+ 4613 4310
+ 4612 4614
+ 4615 5
= 4611 4616
imp 4617 44
imp 128 4618
imp 4619 44
imp 4620 44
imp 4606 4621
imp 4622 44
imp 4623 44
imp 126 4624
imp 4625 44
imp 4626 44
imp 304 4627
imp 4628 44
imp 4629 44
imp 295 4630
imp 4631 44
imp 4632 44
all 4633
imp 4634 44
imp 4635 44
all 4636
imp 4637 44
imp 4638 44
all 4639
imp 4640 44
imp 4641 44
all 4642
imp 4643 44
imp 4644 44
all 4645
imp 4646 44
imp 4647 44
all 4648
imp 4649 44
imp 4650 44
all 4651
imp 4652 44
imp 4653 44
all 4654
imp 4655 44
imp 284 4656
imp 268 4657
imp 444 4658
all 4659
all 4660
all 4661
imp 4662 44
imp 440 4663
imp 4664 44
imp 4665 44
imp 216 4666
imp 4667 44
imp 4668 44
all 4669
imp 4670 44
imp 4671 44
all 4672
imp 4673 44
imp 4674 558
all 4675
all 4676
all 4677
all 4678
imp 414 4679
imp 409 4680
imp 4681 44
imp 4588 4682
imp 4683 44
imp 589 4571
all 4685
all 4686
all 4687
imp 4688 44
imp 585 4689
imp 4690 44
imp 4691 44
imp 216 4692
imp 4693 44
imp 4694 44
all 4695
imp 4696 44
imp 4697 44
all 4698
imp 4699 44
imp 569 4700
imp 632 4658
all 4702
all 4703
all 4704
imp 4705 44
imp 627 4706
imp 4707 44
imp 4708 44
imp 216 4709
imp 4710 44
imp 4711 44
all 4712
imp 4713 44
imp 4714 44
all 4715
imp 4716 44
imp 4717 661
all 4718
all 4719
all 4720
all 4721
imp 611 4722
imp 607 4723
imp 4724 44
imp 4701 4725
imp 4726 44
imp 4727 688
imp 4684 4728
imp 189 4729
imp 185 4730
imp 4510 4731
imp 4470 4732
imp 4452 4733
imp 3969 4734
imp 4450 4735
all 4736
all 4737
all 4738
all 4739
all 4740
all 4741
all 4742
all 4743
all 4744
all 4745
all 4746
all 4747
* 447 310
= 4749 0
* 317 317
+ 4751 4453
* 310 95
* 447 98
+ 4753 4754
+ 4752 4755
+ 4756 0
* 305 317
+ 4758 4219
* 447 95
* 310 98
+ 4760 4761
+ 4759 4762
+ 4763 109
= 4757 4764
+ 109 317
s 4766
+ 4767 1
= 4768 310
imp 4769 44
all 4770
imp 4771 44
* 1090 139
+ 4486 4773
+ 131 4774
+ 4775 0
* 1090 135
+ 4777 4482
+ 145 4778
+ 4779 109
= 4776 4780
+ 450 455
+ 4782 1
= 4783 163
imp 4784 44
all 4785
imp 4786 44
imp 159 4787
imp 4781 4788
imp 128 4789
imp 126 4790
all 4791
all 4792
all 4793
all 4794
imp 4795 44
imp 124 4796
imp 4797 44
imp 4798 44
imp 4772 4799
imp 4800 44
* 3808 315
* 3559 320
+ 4802 4803
+ 3807 4804
+ 4805 17
* 3559 315
* 3808 320
+ 4807 4808
+ 3815 4809
+ 4810 57
= 4806 4811
+ 336 3823
+ 4813 1
+ 344 3827
+ 4815 5
= 4814 4816
imp 4817 44
imp 128 4818
imp 4819 44
imp 4820 44
imp 4812 4821
imp 4822 44
imp 4823 44
imp 126 4824
imp 4825 44
imp 4826 44
imp 304 4827
imp 4828 44
imp 4829 44
imp 295 4830
imp 4831 44
imp 4832 44
all 4833
imp 4834 44
imp 4835 44
all 4836
imp 4837 44
imp 4838 44
all 4839
imp 4840 44
imp 4841 44
all 4842
imp 4843 44
imp 4844 44
all 4845
imp 4846 44
imp 4847 44
all 4848
imp 4849 44
imp 4850 44
all 4851
imp 4852 44
imp 4853 44
all 4854
imp 4855 44
imp 284 4856
imp 268 4857
imp 250 4858
all 4859
all 4860
all 4861
imp 4862 44
imp 244 4863
imp 4864 44
imp 4865 44
imp 216 4866
imp 4867 44
imp 4868 44
all 4869
imp 4870 44
imp 4871 44
all 4872
imp 4873 44
imp 190 4874
* 220 4296
+ 4876 4599
v n48
* 4878 453
* 4591 458
+ 4879 4880
+ 4877 4881
+ 4882 17
* 285 4296
+ 4884 4589
* 4591 453
* 4878 458
+ 4886 4887
+ 4885 4888
+ 4889 57
= 4883 4890
* 259 4296
+ 4892 4613
+ 474 4893
+ 4894 1
* 155 4296
+ 4896 4608
+ 482 4897
+ 4898 5
= 4895 4899
imp 4900 44
imp 128 4901
imp 4902 44
imp 4903 44
imp 4891 4904
imp 4905 44
imp 4906 44
imp 126 4907
imp 4908 44
imp 4909 44
imp 304 4910
imp 4911 44
imp 4912 44
imp 295 4913
imp 4914 44
imp 4915 44
all 4916
imp 4917 44
imp 4918 44
all 4919
imp 4920 44
imp 4921 44
all 4922
imp 4923 44
imp 4924 44
all 4925
imp 4926 44
imp 4927 44
all 4928
imp 4929 44
imp 4930 44
all 4931
imp 4932 44
imp 4933 44
all 4934
imp 4935 44
imp 4936 44
all 4937
imp 4938 44
imp 284 4939
imp 268 4940
imp 444 4941
all 4942
all 4943
all 4944
imp 4945 44
imp 440 4946
imp 4947 44
imp 4948 44
imp 216 4949
imp 4950 44
imp 4951 44
all 4952
imp 4953 44
imp 4954 44
all 4955
imp 4956 44
imp 4957 558
all 4958
all 4959
all 4960
all 4961
imp 414 4962
imp 409 4963
imp 4964 44
imp 4875 4965
imp 4966 44
imp 589 4858
all 4968
all 4969
all 4970
imp 4971 44
imp 585 4972
imp 4973 44
imp 4974 44
imp 216 4975
imp 4976 44
imp 4977 44
all 4978
imp 4979 44
imp 4980 44
all 4981
imp 4982 44
imp 569 4983
imp 632 4941
all 4985
all 4986
all 4987
imp 4988 44
imp 627 4989
imp 4990 44
imp 4991 44
imp 216 4992
imp 4993 44
imp 4994 44
all 4995
imp 4996 44
imp 4997 44
all 4998
imp 4999 44
imp 5000 661
all 5001
all 5002
all 5003
all 5004
imp 611 5005
imp 607 5006
imp 5007 44
imp 4984 5008
imp 5009 44
imp 5010 688
imp 4967 5011
imp 189 5012
imp 185 5013
imp 4801 5014
imp 4765 5015
imp 89 5016
imp 4220 5017
imp 4750 5018
all 5019
all 5020
all 5021
all 5022
all 5023
all 5024
all 5025
all 5026
all 5027
all 5028
all 5029
all 5030
all 5031
* 445 447
= 5033 0
* 310 83
= 5035 0
* 310 310
+ 5037 91
* 445 98
+ 4760 5039
+ 5038 5040
+ 5041 0
* 83 310
+ 5043 5035
* 445 95
+ 5045 4754
+ 5044 5046
+ 5047 109
= 5042 5048
= 114 447
imp 5050 44
all 5051
imp 5052 44
* 1475 139
+ 4777 5054
+ 131 5055
+ 5056 0
* 1475 135
+ 5058 4773
+ 145 5059
+ 5060 109
= 5057 5061
+ 1090 160
+ 5063 1
= 5064 163
imp 5065 44
all 5066
imp 5067 44
imp 159 5068
imp 5062 5069
imp 128 5070
imp 126 5071
all 5072
all 5073
all 5074
all 5075
imp 5076 44
imp 124 5077
imp 5078 44
imp 5079 44
imp 5053 5080
imp 5081 44
+ 4057 308
* 4059 315
+ 5084 4808
+ 5083 5085
+ 5086 17
+ 4065 326
* 4059 320
+ 4802 5089
+ 5088 5090
+ 5091 57
= 5087 5092
+ 4073 338
+ 336 5094
+ 5095 1
+ 4077 346
+ 344 5097
+ 5098 5
= 5096 5099
imp 5100 44
imp 128 5101
imp 5102 44
imp 5103 44
imp 5093 5104
imp 5105 44
imp 5106 44
imp 126 5107
imp 5108 44
imp 5109 44
imp 304 5110
imp 5111 44
imp 5112 44
imp 295 5113
imp 5114 44
imp 5115 44
all 5116
imp 5117 44
imp 5118 44
all 5119
imp 5120 44
imp 5121 44
all 5122
imp 5123 44
imp 5124 44
all 5125
imp 5126 44
imp 5127 44
all 5128
imp 5129 44
imp 5130 44
all 5131
imp 5132 44
imp 5133 44
all 5134
imp 5135 44
imp 5136 44
all 5137
imp 5138 44
imp 284 5139
imp 268 5140
imp 250 5141
all 5142
all 5143
all 5144
imp 5145 44
imp 244 5146
imp 5147 44
imp 5148 44
imp 216 5149
imp 5150 44
imp 5151 44
all 5152
imp 5153 44
imp 5154 44
all 5155
imp 5156 44
imp 190 5157
* 220 4591
+ 5159 448
v n49
* 5161 453
+ 5162 4887
+ 5160 5163
+ 5164 17
* 285 4591
+ 5166 464
* 5161 458
+ 4879 5168
+ 5167 5169
+ 5170 57
= 5165 5171
* 259 4591
+ 5173 476
+ 474 5174
+ 5175 1
* 155 4591
+ 5177 484
+ 482 5178
+ 5179 5
= 5176 5180
imp 5181 44
imp 128 5182
imp 5183 44
imp 5184 44
imp 5172 5185
imp 5186 44
imp 5187 44
imp 126 5188
imp 5189 44
imp 5190 44
imp 304 5191
imp 5192 44
imp 5193 44
imp 295 5194
imp 5195 44
imp 5196 44
all 5197
imp 5198 44
imp 5199 44
all 5200
imp 5201 44
imp 5202 44
all 5203
imp 5204 44
imp 5205 44
all 5206
imp 5207 44
imp 5208 44
all 5209
imp 5210 44
imp 5211 44
all 5212
imp 5213 44
imp 5214 44
all 5215
imp 5216 44
imp 5217 44
all 5218
imp 5219 44
imp 284 5220
imp 268 5221
imp 444 5222
all 5223
all 5224
all 5225
imp 5226 44
imp 440 5227
imp 5228 44
imp 5229 44
imp 216 5230
imp 5231 44
imp 5232 44
all 5233
imp 5234 44
imp 5235 44
all 5236
imp 5237 44
imp 5238 558
all 5239
all 5240
all 5241
all 5242
imp 414 5243
imp 409 5244
imp 5245 44
imp 5158 5246
imp 5247 44
imp 589 5141
all 5249
all 5250
all 5251
imp 5252 44
imp 585 5253
imp 5254 44
imp 5255 44
imp 216 5256
imp 5257 44
imp 5258 44
all 5259
imp 5260 44
imp 5261 44
all 5262
imp 5263 44
imp 569 5264
imp 632 5222
all 5266
all 5267
all 5268
imp 5269 44
imp 627 5270
imp 5271 44
imp 5272 44
imp 216 5273
imp 5274 44
imp 5275 44
all 5276
imp 5277 44
imp 5278 44
all 5279
imp 5280 44
imp 5281 661
all 5282
all 5283
all 5284
all 5285
imp 611 5286
imp 607 5287
imp 5288 44
imp 5265 5289
imp 5290 44
imp 5291 688
imp 5248 5292
imp 189 5293
imp 185 5294
imp 5082 5295
imp 5049 5296
imp 89 5297
imp 5036 5298
imp 5034 5299
all 5300
all 5301
all 5302
all 5303
all 5304
all 5305
all 5306
all 5307
all 5308
all 5309
all 5310
all 5311
all 5312
all 5313
* 455 445
= 5315 0
* 455 98
+ 5045 5317
+ 92 5318
+ 5319 0
* 455 95
+ 5321 5039
+ 104 5322
+ 5323 109
= 5320 5324
* 1853 139
+ 5058 5326
+ 131 5327
+ 5328 0
* 1853 135
+ 5330 5054
+ 145 5331
+ 5332 109
= 5329 5333
imp 5334 168
imp 128 5335
imp 126 5336
all 5337
all 5338
all 5339
all 5340
imp 5341 44
imp 124 5342
imp 5343 44
imp 5344 44
imp 118 5345
imp 5346 44
* 4296 315
+ 5348 5089
+ 309 5349
+ 5350 17
* 4296 320
+ 5084 5352
+ 327 5353
+ 5354 57
= 5351 5355
imp 5356 354
imp 5357 44
imp 5358 44
imp 126 5359
imp 5360 44
imp 5361 44
imp 304 5362
imp 5363 44
imp 5364 44
imp 295 5365
imp 5366 44
imp 5367 44
all 5368
imp 5369 44
imp 5370 44
all 5371
imp 5372 44
imp 5373 44
all 5374
imp 5375 44
imp 5376 44
all 5377
imp 5378 44
imp 5379 44
all 5380
imp 5381 44
imp 5382 44
all 5383
imp 5384 44
imp 5385 44
all 5386
imp 5387 44
imp 5388 44
all 5389
imp 5390 44
imp 284 5391
imp 268 5392
imp 250 5393
all 5394
all 5395
all 5396
imp 5397 44
imp 244 5398
imp 5399 44
imp 5400 44
imp 216 5401
imp 5402 44
imp 5403 44
all 5404
imp 5405 44
imp 5406 44
all 5407
imp 5408 44
imp 190 5409
v n50
* 5411 453
+ 5412 5168
+ 449 5413
+ 5414 17
* 5411 458
+ 5162 5416
+ 465 5417
+ 5418 57
= 5415 5419
imp 5420 492
imp 5421 44
imp 5422 44
imp 126 5423
imp 5424 44
imp 5425 44
imp 304 5426
imp 5427 44
imp 5428 44
imp 295 5429
imp 5430 44
imp 5431 44
all 5432
imp 5433 44
imp 5434 44
all 5435
imp 5436 44
imp 5437 44
all 5438
imp 5439 44
imp 5440 44
all 5441
imp 5442 44
imp 5443 44
all 5444
imp 5445 44
imp 5446 44
all 5447
imp 5448 44
imp 5449 44
all 5450
imp 5451 44
imp 5452 44
all 5453
imp 5454 44
imp 284 5455
imp 268 5456
imp 444 5457
all 5458
all 5459
all 5460
imp 5461 44
imp 440 5462
imp 5463 44
imp 5464 44
imp 216 5465
imp 5466 44
imp 5467 44
all 5468
imp 5469 44
imp 5470 44
all 5471
imp 5472 44
imp 5473 558
all 5474
all 5475
all 5476
all 5477
imp 414 5478
imp 409 5479
imp 5480 44
imp 5410 5481
imp 5482 44
imp 589 5393
all 5484
all 5485
all 5486
imp 5487 44
imp 585 5488
imp 5489 44
imp 5490 44
imp 216 5491
imp 5492 44
imp 5493 44
all 5494
imp 5495 44
imp 5496 44
all 5497
imp 5498 44
imp 569 5499
imp 632 5457
all 5501
all 5502
all 5503
imp 5504 44
imp 627 5505
imp 5506 44
imp 5507 44
imp 216 5508
imp 5509 44
imp 5510 44
all 5511
imp 5512 44
imp 5513 44
all 5514
imp 5515 44
imp 5516 661
all 5517
all 5518
all 5519
all 5520
imp 611 5521
imp 607 5522
imp 5523 44
imp 5500 5524
imp 5525 44
imp 5526 688
imp 5483 5527
imp 189 5528
imp 185 5529
imp 5347 5530
imp 5325 5531
imp 89 5532
imp 85 5533
imp 5316 5534
all 5535
all 5536
all 5537
all 5538
all 5539
all 5540
all 5541
all 5542
all 5543
all 5544
all 5545
all 5546
all 5547
all 5548
all 5549
* 450 79
= 5551 0
* 450 98
+ 96 5553
+ 92 5554
+ 5555 0
* 450 95
+ 5557 106
+ 104 5558
+ 5559 109
= 5556 5560
* 2164 139
+ 136 5562
+ 131 5563
+ 5564 0
* 2164 135
+ 5566 147
+ 145 5567
+ 5568 109
= 5565 5569
imp 5570 168
imp 128 5571
imp 126 5572
all 5573
all 5574
all 5575
all 5576
imp 5577 44
imp 124 5578
imp 5579 44
imp 5580 44
imp 118 5581
imp 5582 44
* 4591 315
+ 5584 321
+ 309 5585
+ 5586 17
* 4591 320
+ 328 5588
+ 327 5589
+ 5590 57
= 5587 5591
imp 5592 354
imp 5593 44
imp 5594 44
imp 126 5595
imp 5596 44
imp 5597 44
imp 304 5598
imp 5599 44
imp 5600 44
imp 295 5601
imp 5602 44
imp 5603 44
all 5604
imp 5605 44
imp 5606 44
all 5607
imp 5608 44
imp 5609 44
all 5610
imp 5611 44
imp 5612 44
all 5613
imp 5614 44
imp 5615 44
all 5616
imp 5617 44
imp 5618 44
all 5619
imp 5620 44
imp 5621 44
all 5622
imp 5623 44
imp 5624 44
all 5625
imp 5626 44
imp 284 5627
imp 268 5628
imp 250 5629
all 5630
all 5631
all 5632
imp 5633 44
imp 244 5634
imp 5635 44
imp 5636 44
imp 216 5637
imp 5638 44
imp 5639 44
all 5640
imp 5641 44
imp 5642 44
all 5643
imp 5644 44
imp 190 5645
v n51
* 5647 453
+ 5648 459
+ 449 5649
+ 5650 17
* 5647 458
+ 466 5652
+ 465 5653
+ 5654 57
= 5651 5655
imp 5656 492
imp 5657 44
imp 5658 44
imp 126 5659
imp 5660 44
imp 5661 44
imp 304 5662
imp 5663 44
imp 5664 44
imp 295 5665
imp 5666 44
imp 5667 44
all 5668
imp 5669 44
imp 5670 44
all 5671
imp 5672 44
imp 5673 44
all 5674
imp 5675 44
imp 5676 44
all 5677
imp 5678 44
imp 5679 44
all 5680
imp 5681 44
imp 5682 44
all 5683
imp 5684 44
imp 5685 44
all 5686
imp 5687 44
imp 5688 44
all 5689
imp 5690 44
imp 284 5691
imp 268 5692
imp 444 5693
all 5694
all 5695
all 5696
imp 5697 44
imp 440 5698
imp 5699 44
imp 5700 44
imp 216 5701
imp 5702 44
imp 5703 44
all 5704
imp 5705 44
imp 5706 44
all 5707
imp 5708 44
imp 5709 558
all 5710
all 5711
all 5712
all 5713
imp 414 5714
imp 409 5715
imp 5716 44
imp 5646 5717
imp 5718 44
imp 589 5629
all 5720
all 5721
all 5722
imp 5723 44
imp 585 5724
imp 5725 44
imp 5726 44
imp 216 5727
imp 5728 44
imp 5729 44
all 5730
imp 5731 44
imp 5732 44
all 5733
imp 5734 44
imp 569 5735
imp 632 5693
all 5737
all 5738
all 5739
imp 5740 44
imp 627 5741
imp 5742 44
imp 5743 44
imp 216 5744
imp 5745 44
imp 5746 44
all 5747
imp 5748 44
imp 5749 44
all 5750
imp 5751 44
imp 5752 661
all 5753
all 5754
all 5755
all 5756
imp 611 5757
imp 607 5758
imp 5759 44
imp 5736 5760
imp 5761 44
imp 5762 688
imp 5719 5763
imp 189 5764
imp 185 5765
imp 5583 5766
imp 5561 5767
imp 89 5768
imp 85 5769
imp 5552 5770
all 5771
all 5772
all 5773
all 5774
all 5775
all 5776
all 5777
all 5778
all 5779
all 5780
all 5781
all 5782
all 5783
all 5784
all 5785
all 5786
mp 715 722 722
spec 714 78 5788
spec 5787 79 5789
spec 5550 82 5790
spec 5314 83 5791
spec 5032 86 5792
spec 4748 87 5793
spec 4448 186 5794
spec 4218 187 5795
spec 3967 182 5796
spec 3718 183 5797
spec 3467 57 5798
spec 3195 17 5799
spec 2914 5 5800
spec 2634 1 5801
spec 2342 220 5802
spec 2074 285 5803
spec 1697 259 5804
spec 1322 155 5805
mp 81 5806 722
mp 85 5807 722
mp 89 5808 722
mp 111 5809 722
mp 181 5810 722
mp 189 5811 722
mp 185 5812 722
mp 671 5813 722
mp 568 5814 722
mp 890 5815 722
mp 861 882 5816
mp 827 855 5817
= 812 721
= 818 1
imp 5820 837
spec 55 812 722
spec 5821 721 5822
= 1 680
+ 285 1
+ 1 285
= 5825 5826
spec 15 259 722
spec 5827 1 5828
refl 721
law 5830
subst 5824 721 812 5829 5831
mp 5819 5823 5832
mp 823 5818 5833
mp 773 817 5834
mp 728 767 5835
mp 720 723 5836
intro 5837
dne 5838
intro 5839
intro 5840
intro 5841
intro 5842
intro 5843
intro 5844
intro 5845
intro 5846
intro 5847
intro 5848
intro 5849
gen 5850
gen 5851
gen 5852
gen 5853
gen 5854
gen 5855
gen 5856
gen 5857
gen 5858
gen 5859
gen 5860
gen 5861
gen 5862
gen 5863
gen 5864
gen 5865
gen 5866
gen 5867
intro 5868
intro 5869
intro 722
mp 716 5870 5871
intro 5872
s 1
= 5874 0
nz 1
law 5876
+ 5 5874
+ 5 0
= 5878 5879
+ 1 6
+ 1 0
= 5881 5882
= 6 0
imp 5883 5884
+ 1 251
= 5886 13
= 251 5
imp 5887 5888
all 5889
spec 41 5874 722
spec 5890 0 5891
spec 5885 5 5892
+ 17 6
= 5894 1
+ 251 5
= 5896 1
+ 17 0
= 1 5898
add0 5
law 5900
refl 5879
law 5902
subst 5899 5879 5 5901 5903
subst 5897 5 5879 5904 722
+ 109 13
= 1 5896
+ 109 5
+ 5908 1
+ 109 17
+ 5910 5
= 5911 1
+ 109 8
+ 109 18
= 5914 410
= 25 37
spec 15 5 722
spec 5916 1 5917
refl 5913
law 5919
subst 5915 8 13 5918 5920
+ 5910 1
+ 109 25
= 5922 5923
= 5909 5913
all 5925
spec 23 109 722
spec 5926 5 5927
spec 5924 1 5928
subst 5912 5913 5906 5921 5929
= 5896 13
= 251 1
+ 5 109
spec 5916 109 5917
+ 17 109
= 1 5935
= 5935 1
s 5879
s 5898
= 5939 5874
refl 5938
law 5941
subst 5940 5879 5 5901 5942
addS 5 0
law 5944
subst 5937 5938 6 5943 5945
refl 5933
law 5947
subst 5936 5933 6 5946 5948
subst 5932 5933 5908 5934 5949
refl 7
law 5951
subst 5931 6 5908 5950 5952
subst 5897 5909 5906 5930 5953
subst 5907 7 5906 5954 5952
+ 5 410
+ 17 5908
= 5957 1
+ 17 410
= 5959 5923
+ 57 8
+ 5 58
= 5961 5962
all 5963
spec 29 5 722
spec 5964 109 5965
spec 5960 1 5966
subst 5958 5913 5906 5921 5967
= 5894 25
= 6 1
+ 1 109
spec 15 1 722
spec 14 109 5972
= 1 5933
= 5933 1
s 5882
= 5938 5874
add0 1
law 5978
refl 5976
law 5980
subst 5977 5882 1 5979 5981
addS 1 0
law 5983
subst 5975 5976 5874 5982 5984
refl 5971
law 5986
subst 5974 5971 5874 5985 5987
subst 5970 5971 410 5973 5988
refl 5878
law 5990
subst 5969 5874 410 5989 5991
subst 5895 5956 5906 5968 5992
subst 5895 5906 7 5955 5993
subst 5895 7 5879 5905 5994
mp 5880 5893 5995
mp 5875 5877 5996
mp 44 722 5997
intro 5998
gen 5999
mp 74 722 6000
intro 6001
dne 6002
intro 6003
gen 6004
mp 77 5873 6005
intro 6006
+ 155 1
= 6008 17
imp 6009 44
all 6010
imp 6011 44
= 721 57
imp 6013 44
all 6014
imp 6015 44
+ 155 8
= 6017 17
spec 6014 8 722
+ 259 18
= 6020 1
= 1 57
= 1 762
refl 58
law 6024
subst 6023 58 17 722 6025
refl 17
law 6027
subst 6022 17 58 6026 6028
= 6020 13
= 1 155
= 1 683
refl 762
law 6033
subst 6032 762 57 722 6034
refl 57
law 6036
subst 6031 57 762 6035 6037
+ 1 803
+ 762 1
+ 683 5
= 1 6041
= 6041 1
+ 803 1
+ 768 5
= 6045 1
+ 1 155
+ 5 6047
spec 5964 1 5965
spec 27 155 6049
+ 5 6008
+ 17 2055
= 6052 25
spec 813 1 814
refl 6051
law 6055
subst 6053 6008 6047 6054 6056
+ 17 721
= 769 6058
+ 1306 1
= 6060 5961
all 6061
spec 23 5 722
spec 6062 155 6063
spec 6059 1 6064
subst 6046 6051 6048 6057 6065
subst 6046 6048 6039 6050 6066
= 6041 13
refl 6040
law 6069
subst 6068 762 803 815 6070
subst 6043 6044 6039 6067 6071
subst 6042 6040 6039 6072 6070
+ 155 13
+ 5 17
+ 259 6075
= 6076 1
+ 1 762
+ 5 683
= 6079 8
refl 6078
law 6081
subst 6080 762 803 815 6082
+ 259 8
+ 5 721
= 6084 6085
+ 285 8
+ 5 5825
= 6087 6088
all 6089
spec 29 155 722
spec 6090 1 6091
spec 6086 5 6092
subst 6077 6078 6039 6083 6093
= 6020 721
refl 6017
law 6096
subst 6095 8 13 5918 6097
subst 6021 6074 6039 6094 6098
subst 6021 6039 6040 6073 6099
subst 6030 762 57 6038 6100
subst 6021 58 17 6029 6101
mp 6018 6019 6102
intro 6103
mp 6016 722 6104
intro 6105
gen 6106
mp 61 722 6107
intro 6108
dne 6109
mp 6012 722 6110
intro 6111
gen 6112
mp 61 722 6113
intro 6114
dne 6115
intro 6116
intro 6117
gen 6118
gen 6119
gen 6120
mp 71 6007 6121
intro 6122
= 5879 1
spec 51 0 722
= 5898 1
subst 6126 5 1 722 5901
mp 6124 6125 6127
intro 6128
intro 6129
gen 6130
gen 6131
mp 56 6123 6132
intro 6133
= 5971 5874
spec 45 109 722
= 1 6
refl 5874
law 6138
subst 6137 5874 410 5989 6139
subst 5975 410 5874 6140 5973
mp 6135 6136 6141
intro 6142
gen 6143
mp 48 6134 6144
intro 6145
= 58 25
= 57 17
imp 6147 6148
= 6008 8
imp 6150 652
all 6151
spec 35 17 722
spec 6152 5 6153
spec 6149 1 6154
= 1306 1
+ 5 57
= 6157 1
spec 14 5 5972
subst 6158 13 8 6159 722
+ 1 57
= 58 6161
spec 15 17 722
spec 6162 1 6163
subst 6156 37 8 6160 6164
mp 31 6155 6165
intro 6166
gen 6167
gen 6168
gen 6169
mp 42 6146 6170
intro 6171
+ 17 5874
= 6173 5878
imp 6174 32
imp 33 6175
all 6176
= 5879 5882
imp 6178 49
ind 33
= 17 1
subst 6126 5882 1 5979 722
subst 6181 5879 1 6182 5904
intro 6183
mp 6179 6180 6184
s 25
= 6186 9
inj 25 8
law 6188
= 1307 1
+ 57 6
= 6191 1
addS 5 1
law 6193
subst 6192 5878 9 6194 722
= 1 6191
addS 17 1
law 6197
refl 6173
law 6199
subst 6196 6173 6186 6198 6200
subst 6190 6173 9 6195 6201
mp 6187 6189 6202
mp 31 722 6203
intro 6204
intro 6205
gen 6206
mp 6177 6185 6207
gen 6208
gen 6209
mp 36 6172 6210
intro 6211
+ 57 18
= 6213 1
+ 296 5
= 6215 1
+ 6075 1
+ 17 57
+ 6218 1
+ 17 58
= 6219 6220
spec 6062 17 6063
spec 6221 1 6222
= 6215 13
spec 6162 5 6163
refl 19
law 6226
subst 6224 18 6075 6225 6227
subst 6216 6217 26 6223 6228
= 1 6215
+ 296 1
+ 57 25
= 6231 6232
= 6040 6017
all 6234
spec 23 17 722
spec 6235 5 6236
spec 6233 1 6237
subst 6230 19 20 6238 6227
subst 6214 19 26 6229 6239
gen 6240
gen 6241
gen 6242
mp 30 6212 6243
intro 6244
+ 18 5874
+ 17 5878
= 6246 6247
imp 21 6248
all 6249
+ 8 0
+ 5 5882
= 6251 6252
ind 21
+ 18 0
= 6255 1
= 18 25
= 1 5879
refl 5882
law 6259
subst 6258 5882 1 5979 6260
refl 8
law 6262
subst 6257 1 5882 6261 6263
add0 8
law 6265
subst 6256 8 6252 6264 6266
mp 6253 6254 6267
+ 296 6
= 6269 1
s 19
s 6215
= 6272 1
s 20
s 6213
= 6275 1
+ 17 9
s 18
+ 57 6278
= 6279 58
= 1 5894
subst 6281 5878 9 6194 5991
refl 6277
law 6283
subst 6280 9 5878 6282 6284
= 1 6279
addS 17 8
law 6287
subst 6286 6277 6274 6288 6284
subst 6276 6277 6247 6285 6289
= 6272 5874
refl 6271
law 6292
subst 6291 19 20 722 6293
subst 6273 6274 6247 6290 6294
addS 18 1
law 6296
subst 6270 6271 6247 6295 6297
intro 6298
gen 6299
mp 6250 6268 6300
gen 6301
gen 6302
mp 24 6245 6303
intro 6304
+ 5874 5
= 5878 6306
imp 14 6307
all 6308
= 5882 2
ind 14
+ 0 5
= 1 6312
spec 3 1 722
refl 2
law 6315
subst 6313 2 1 6314 6316
subst 6124 1 2 6317 5979
mp 6310 6311 6318
= 6278 1
s 13
+ 6 17
= 1 6322
spec 11 1 722
spec 10 5 6324
refl 6306
law 6326
subst 6323 6306 6321 6325 6327
= 6278 5874
refl 9
law 6330
subst 6329 8 13 722 6331
subst 6320 6321 6306 6328 6332
subst 5895 9 6306 6333 6194
intro 6334
gen 6335
mp 6309 6319 6336
gen 6337
mp 16 6305 6338
intro 6339
+ 6 5874
s 5878
= 6341 6342
imp 10 6343
all 6344
+ 5874 0
= 6346 5976
ind 10
+ 6 0
= 6349 1
= 6 5874
subst 6351 1 5882 6261 6139
add0 5874
law 6353
subst 6350 5874 5976 6352 6354
mp 6347 6348 6355
+ 251 6
= 6357 1
s 7
s 5896
= 6360 1
s 9
s 6278
= 6363 5874
refl 6362
law 6365
subst 6364 9 5878 6282 6366
= 6360 5874
refl 6359
law 6369
subst 6368 7 9 722 6370
subst 6361 6362 6342 6367 6371
addS 6 1
law 6373
subst 6358 6359 6342 6372 6374
intro 6375
gen 6376
mp 6345 6356 6377
gen 6378
mp 12 6340 6379
intro 6380
+ 0 5874
= 6382 5874
imp 3 6383
all 6384
= 194 0
ind 3
add0 0
law 6388
mp 6386 6387 6389
+ 0 6
= 6391 1
s 2
s 6312
= 6394 5874
refl 6393
law 6396
subst 6395 2 1 722 6397
addS 0 1
law 6399
subst 6392 6393 5874 6398 6400
intro 6401
gen 6402
mp 6385 6390 6403
mp 4 6381 6404"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n18) = n2) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n5) + n18) = n4) → False)) → False) → ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((n18 * n19) = 0) → (((n20 * n21) = 0) → ((((((n18 * n18) + (n19 * n19)) + ((n1 * ((n20 * n20) + (n21 * n21))) + (n0 * ((n21 * n20) + (n20 * n21))))) + 0) = ((((n19 * n18) + (n18 * n19)) + ((n0 * ((n20 * n20) + (n21 * n21))) + (n1 * ((n21 * n20) + (n20 * n21))))) + (Nat.succ 0))) → (((∀ n22 : Nat, ((((Nat.succ ((Nat.succ 0) + n19)) + n22) = n18) → False)) → False) → ((∀ n22 : Nat, ((((n2 + n3) + n22) = (n18 + n19)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → (((((n7 = 0) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10))) + n20) = (Nat.succ ((Nat.succ n6) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n6) * n19))) + ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10)))) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n20) + n23) = n6) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)) → False)) → False) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, ((((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) → ((((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → (((((n27 * n28) = 0) → ((((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) → (((((n29 * n30) = 0) → ((((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n6 = 0) → (((∀ n18 : Nat, ((((Nat.succ 0) + n18) = n7) → False)) → False) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n24 : Nat, ((((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n7) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n7) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))) → False)) → False) → False)) → False) → ((∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n24) + n27) = n7) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)) → False)) → False) → False)) → False) → ((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((∀ n33 : Nat, (((∀ n34 : Nat, ((((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → ((((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) → (((((n31 * n32) = 0) → ((((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) → (((((n33 * n34) = 0) → ((((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n10 = n18) → ((((n11 = n19) → ((((n12 = n21) → ((n13 = n20) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → (((((n9 = 0) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14))) + n20) = (Nat.succ ((Nat.succ n8) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n8) * n19))) + ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14)))) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n20) + n23) = n8) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)) → False)) → False) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, ((((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) → ((((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → (((((n27 * n28) = 0) → ((((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) → (((((n29 * n30) = 0) → ((((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n8 = 0) → (((∀ n18 : Nat, ((((Nat.succ 0) + n18) = n9) → False)) → False) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n24 : Nat, ((((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n9) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n9) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))) → False)) → False) → False)) → False) → ((∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n24) + n27) = n9) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)) → False)) → False) → False)) → False) → ((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((∀ n33 : Nat, (((∀ n34 : Nat, ((((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → ((((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) → (((((n31 * n32) = 0) → ((((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) → (((((n33 * n34) = 0) → ((((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n14 = n18) → ((((n15 = n19) → ((((n16 = n21) → ((n17 = n20) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → (((∀ n18 : Nat, ((((Nat.succ (n6 + n9)) + n18) = (n7 + n8)) → False)) → False) → ((∀ n18 : Nat, ((((Nat.succ (n12 + n17)) + n18) = (n13 + n16)) → False)) → False))))))))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n18) = n2) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n5) + n18) = n4) → False)) → False) → ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((n18 * n19) = 0) → (((n20 * n21) = 0) → ((((((n18 * n18) + (n19 * n19)) + ((n1 * ((n20 * n20) + (n21 * n21))) + (n0 * ((n21 * n20) + (n20 * n21))))) + 0) = ((((n19 * n18) + (n18 * n19)) + ((n0 * ((n20 * n20) + (n21 * n21))) + (n1 * ((n21 * n20) + (n20 * n21))))) + (Nat.succ 0))) → (((∀ n22 : Nat, ((((Nat.succ ((Nat.succ 0) + n19)) + n22) = n18) → False)) → False) → ((∀ n22 : Nat, ((((n2 + n3) + n22) = (n18 + n19)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → (((((n7 = 0) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10))) + n20) = (Nat.succ ((Nat.succ n6) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n6) * n19))) + ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10)))) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n20) + n23) = n6) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)) → False)) → False) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, ((((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) → ((((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → (((((n27 * n28) = 0) → ((((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) → (((((n29 * n30) = 0) → ((((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n6 = 0) → (((∀ n18 : Nat, ((((Nat.succ 0) + n18) = n7) → False)) → False) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n24 : Nat, ((((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n7) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n7) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))) → False)) → False) → False)) → False) → ((∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n24) + n27) = n7) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)) → False)) → False) → False)) → False) → ((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((∀ n33 : Nat, (((∀ n34 : Nat, ((((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → ((((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) → (((((n31 * n32) = 0) → ((((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) → (((((n33 * n34) = 0) → ((((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n10 = n18) → ((((n11 = n19) → ((((n12 = n21) → ((n13 = n20) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → (((((n9 = 0) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14))) + n20) = (Nat.succ ((Nat.succ n8) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n8) * n19))) + ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14)))) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n20) + n23) = n8) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)) → False)) → False) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, ((((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) → ((((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → (((((n27 * n28) = 0) → ((((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) → (((((n29 * n30) = 0) → ((((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n8 = 0) → (((∀ n18 : Nat, ((((Nat.succ 0) + n18) = n9) → False)) → False) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n24 : Nat, ((((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n9) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n9) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))) → False)) → False) → False)) → False) → ((∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n24) + n27) = n9) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)) → False)) → False) → False)) → False) → ((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((∀ n33 : Nat, (((∀ n34 : Nat, ((((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → ((((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) → (((((n31 * n32) = 0) → ((((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) → (((((n33 * n34) = 0) → ((((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n14 = n18) → ((((n15 = n19) → ((((n16 = n21) → ((n17 = n20) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → (((∀ n18 : Nat, ((((Nat.succ (n8 + n7)) + n18) = (n9 + n6)) → False)) → False) → (((∀ n18 : Nat, ((((Nat.succ (n12 + n17)) + n18) = (n13 + n16)) → False)) → False) → False)))))))))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n18 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n18) = n2)) ∧ ((∃ n18 : Nat, (((Nat.succ n5) + n18) = n4)) ∧ (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((n18 * n19) = 0) → (((n20 * n21) = 0) → ((((((n18 * n18) + (n19 * n19)) + ((n1 * ((n20 * n20) + (n21 * n21))) + (n0 * ((n21 * n20) + (n20 * n21))))) + 0) = ((((n19 * n18) + (n18 * n19)) + ((n0 * ((n20 * n20) + (n21 * n21))) + (n1 * ((n21 * n20) + (n20 * n21))))) + (Nat.succ 0))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ 0) + n19)) + n22) = n18)) → (∃ n22 : Nat, (((n2 + n3) + n22) = (n18 + n19))))))))))))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((n7 = 0) → (∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n20 : Nat, (((Nat.succ ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10))) + n20) = (Nat.succ ((Nat.succ n6) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n6) * n19))) + ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10)))))) ∧ (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n20) + n23) = n6)) → (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)))) → (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, ((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) ∧ ((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ (((n27 * n28) = 0) ∧ ((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) ∧ (((n29 * n30) = 0) ∧ (((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)))))))))))))))))))))))))) ∧ ((n6 = 0) → ((∃ n18 : Nat, (((Nat.succ 0) + n18) = n7)) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n24 : Nat, (((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n7) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n7) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))))) ∧ (∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n24) + n27) = n7)) → (((∃ n27 : Nat, (((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)))) → (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (∃ n33 : Nat, (∃ n34 : Nat, ((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ ((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) ∧ (((n31 * n32) = 0) ∧ ((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) ∧ (((n33 * n34) = 0) ∧ (((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33))))))))))))))))))))))))) → ((n10 = n18) ∧ ((n11 = n19) ∧ ((n12 = n21) ∧ (n13 = n20)))))))))))) → ((((n9 = 0) → (∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n20 : Nat, (((Nat.succ ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14))) + n20) = (Nat.succ ((Nat.succ n8) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n8) * n19))) + ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14)))))) ∧ (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n20) + n23) = n8)) → (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)))) → (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, ((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) ∧ ((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ (((n27 * n28) = 0) ∧ ((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) ∧ (((n29 * n30) = 0) ∧ (((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)))))))))))))))))))))))))) ∧ ((n8 = 0) → ((∃ n18 : Nat, (((Nat.succ 0) + n18) = n9)) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n24 : Nat, (((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n9) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n9) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))))) ∧ (∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n24) + n27) = n9)) → (((∃ n27 : Nat, (((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)))) → (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (∃ n33 : Nat, (∃ n34 : Nat, ((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ ((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) ∧ (((n31 * n32) = 0) ∧ ((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) ∧ (((n33 * n34) = 0) ∧ (((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33))))))))))))))))))))))))) → ((n14 = n18) ∧ ((n15 = n19) ∧ ((n16 = n21) ∧ (n17 = n20)))))))))))) → ((∃ n18 : Nat, (((Nat.succ (n6 + n9)) + n18) = (n7 + n8))) → (∃ n18 : Nat, (((Nat.succ (n12 + n17)) + n18) = (n13 + n16))))))))))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n18 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n18) = n2)) ∧ ((∃ n18 : Nat, (((Nat.succ n5) + n18) = n4)) ∧ (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((n18 * n19) = 0) → (((n20 * n21) = 0) → ((((((n18 * n18) + (n19 * n19)) + ((n1 * ((n20 * n20) + (n21 * n21))) + (n0 * ((n21 * n20) + (n20 * n21))))) + 0) = ((((n19 * n18) + (n18 * n19)) + ((n0 * ((n20 * n20) + (n21 * n21))) + (n1 * ((n21 * n20) + (n20 * n21))))) + (Nat.succ 0))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ 0) + n19)) + n22) = n18)) → (∃ n22 : Nat, (((n2 + n3) + n22) = (n18 + n19))))))))))))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((n7 = 0) → (∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n20 : Nat, (((Nat.succ ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10))) + n20) = (Nat.succ ((Nat.succ n6) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n6) * n19))) + ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10)))))) ∧ (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n20) + n23) = n6)) → (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)))) → (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, ((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) ∧ ((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ (((n27 * n28) = 0) ∧ ((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) ∧ (((n29 * n30) = 0) ∧ (((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)))))))))))))))))))))))))) ∧ ((n6 = 0) → ((∃ n18 : Nat, (((Nat.succ 0) + n18) = n7)) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n24 : Nat, (((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n7) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n7) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))))) ∧ (∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n24) + n27) = n7)) → (((∃ n27 : Nat, (((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)))) → (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (∃ n33 : Nat, (∃ n34 : Nat, ((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ ((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) ∧ (((n31 * n32) = 0) ∧ ((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) ∧ (((n33 * n34) = 0) ∧ (((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33))))))))))))))))))))))))) → ((n10 = n18) ∧ ((n11 = n19) ∧ ((n12 = n21) ∧ (n13 = n20)))))))))))) → ((((n9 = 0) → (∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n20 : Nat, (((Nat.succ ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14))) + n20) = (Nat.succ ((Nat.succ n8) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n8) * n19))) + ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14)))))) ∧ (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n20) + n23) = n8)) → (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)))) → (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, ((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) ∧ ((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ (((n27 * n28) = 0) ∧ ((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) ∧ (((n29 * n30) = 0) ∧ (((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)))))))))))))))))))))))))) ∧ ((n8 = 0) → ((∃ n18 : Nat, (((Nat.succ 0) + n18) = n9)) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n24 : Nat, (((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n9) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n9) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))))) ∧ (∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n24) + n27) = n9)) → (((∃ n27 : Nat, (((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)))) → (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (∃ n33 : Nat, (∃ n34 : Nat, ((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ ((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) ∧ (((n31 * n32) = 0) ∧ ((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) ∧ (((n33 * n34) = 0) ∧ (((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33))))))))))))))))))))))))) → ((n14 = n18) ∧ ((n15 = n19) ∧ ((n16 = n21) ∧ (n17 = n20)))))))))))) → ((∃ n18 : Nat, (((Nat.succ (n8 + n7)) + n18) = (n9 + n6))) → ((∃ n18 : Nat, (((Nat.succ (n12 + n17)) + n18) = (n13 + n16))) → False)))))))))))))))))))))))))))))) :=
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
