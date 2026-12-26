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
* 380 496
= 821 0
* 488 363
= 823 0
* 271 100
= 825 0
* 488 488
* 363 363
+ 827 828
* 271 271
* 100 100
+ 830 831
* 496 832
* 100 271
+ 834 825
* 380 835
+ 833 836
+ 829 837
+ 838 0
* 363 488
+ 840 823
* 380 832
* 496 835
+ 842 843
+ 841 844
+ 845 1
= 839 846
+ 1 488
s 848
+ 849 12
= 850 496
imp 851 18
all 852
imp 853 18
+ 272 12
= 855 363
imp 856 18
all 857
imp 858 18
s 34
+ 860 12
+ 22 14
= 861 862
imp 863 18
all 864
imp 865 18
imp 687 866
imp 601 867
imp 859 868
imp 854 869
imp 847 870
imp 826 871
imp 824 872
imp 822 873
all 874
all 875
all 876
all 877
all 878
all 879
all 880
all 881
all 882
all 883
all 884
all 885
all 886
all 887
all 888
* 38 38
* 22 22
+ 890 891
* 14 14
* 12 12
+ 893 894
* 37 895
* 12 14
+ 897 154
* 33 898
+ 896 899
+ 892 900
+ 901 0
* 22 38
+ 903 123
* 33 895
* 37 898
+ 905 906
+ 904 907
+ 908 1
= 902 909
+ 1 38
s 911
+ 912 12
= 913 37
imp 914 18
all 915
imp 916 18
= 83 22
imp 918 18
all 919
imp 920 18
s 100
+ 922 12
= 923 271
imp 924 18
all 925
imp 926 18
* 101 395
+ 928 403
v n28
+ 424 396
* 930 931
+ 416 391
* 390 933
+ 932 934
+ 929 935
+ 936 22
* 32 395
+ 938 386
* 390 931
* 930 933
+ 940 941
+ 939 942
+ 943 38
= 937 944
+ 404 420
* 33 395
+ 947 423
+ 946 948
+ 949 12
+ 388 412
* 37 395
+ 952 415
+ 951 953
+ 954 14
= 950 955
imp 956 18
imp 155 957
imp 958 18
imp 959 18
imp 945 960
imp 961 18
imp 962 18
imp 124 963
imp 964 18
imp 965 18
imp 122 966
imp 967 18
imp 968 18
imp 111 969
imp 970 18
imp 971 18
all 972
imp 973 18
imp 974 18
all 975
imp 976 18
imp 977 18
all 978
imp 979 18
imp 980 18
all 981
imp 982 18
imp 983 18
all 984
imp 985 18
imp 986 18
all 987
imp 988 18
imp 989 18
all 990
imp 991 18
imp 992 18
all 993
imp 994 18
imp 99 995
imp 81 996
imp 384 997
all 998
all 999
all 1000
imp 1001 18
imp 590 1002
imp 1003 18
imp 1004 18
imp 31 1005
imp 1006 18
imp 1007 18
all 1008
imp 1009 18
imp 1010 18
all 1011
imp 1012 18
s 488
* 1014 14
s 1015
= 46 1016
imp 1017 18
all 1018
imp 1019 18
* 12 1016
+ 1021 44
= 22 1022
imp 1023 18
all 1024
imp 1025 18
imp 1026 18
imp 1020 1027
imp 1028 18
v n15
= 60 1030
imp 1031 18
all 1032
imp 1033 18
imp 1034 997
all 1035
all 1036
all 1037
imp 1038 18
imp 1029 1039
imp 1040 18
imp 1041 18
imp 31 1042
imp 1043 18
imp 1044 18
all 1045
imp 1046 18
imp 1047 18
all 1048
imp 1049 18
imp 1050 866
imp 1013 1051
imp 927 1052
all 1053
all 1054
all 1055
all 1056
all 1057
all 1058
all 1059
all 1060
all 1061
all 1062
imp 921 1063
imp 917 1064
imp 910 1065
imp 155 1066
imp 124 1067
imp 514 1068
all 1069
all 1070
all 1071
all 1072
all 1073
all 1074
imp 889 1075
imp 820 1076"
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
= 2 5
bot
imp 43 44
all 45
imp 46 44
all 47
= 8 6
imp 49 44
all 50
imp 51 44
all 52
= 5 1
= 25 5
imp 55 44
all 56
imp 57 44
imp 54 58
all 59
all 60
v n3
+ 62 1
= 63 17
imp 64 44
all 65
imp 66 44
= 63 5
imp 68 44
all 69
imp 70 44
imp 58 71
imp 67 72
all 73
all 74
all 75
+ 62 5
+ 77 1
= 78 18
imp 79 44
all 80
imp 81 44
imp 82 67
all 83
all 84
all 85
= 7 5
imp 87 44
all 88
imp 89 44
imp 90 44
all 91
= 1 0
imp 93 44
s 1
= 5 95
imp 96 44
all 97
imp 98 44
imp 94 99
all 100
imp 54 44
s 17
+ 103 1
= 104 5
imp 105 44
all 106
imp 107 44
imp 102 108
imp 58 109
all 110
all 111
= 104 6
imp 113 44
all 114
imp 115 44
imp 116 58
all 117
all 118
s 0
+ 120 0
* 121 121
+ 122 120
+ 0 0
* 124 124
+ 125 0
+ 123 126
* 127 127
+ 128 123
s 129
+ 130 1
* 120 5
s 132
= 131 133
imp 134 44
all 135
imp 136 44
* 1 133
+ 138 129
= 17 139
imp 140 44
all 141
imp 142 44
imp 143 44
imp 137 144
imp 145 44
v n6
v n5
+ 147 148
* 149 149
+ 150 147
v n4
+ 152 62
* 153 153
+ 154 152
+ 151 155
* 156 156
+ 157 151
s 158
+ 159 1
= 160 133
imp 161 44
all 162
imp 163 44
+ 138 158
= 17 165
imp 166 44
all 167
imp 168 44
imp 169 44
imp 164 170
imp 171 44
s 62
+ 173 1
= 174 0
imp 175 44
all 176
imp 177 44
* 173 152
s 179
= 104 180
imp 181 44
all 182
imp 183 44
* 1 180
+ 185 17
= 148 186
imp 187 44
all 188
imp 189 44
imp 190 44
imp 184 191
imp 192 44
s 173
* 194 152
s 195
= 7 196
imp 197 44
all 198
imp 199 44
* 1 196
+ 201 5
= 148 202
imp 203 44
all 204
imp 205 44
imp 206 44
imp 200 207
imp 208 44
v n9
v n7
+ 211 147
* 212 212
+ 213 211
+ 148 152
* 215 215
+ 216 148
+ 214 217
* 218 218
+ 219 214
= 210 220
v n8
+ 62 17
* 223 223
+ 224 62
* 8 8
+ 226 5
+ 225 227
* 228 228
+ 229 225
= 222 230
* 62 17
= 232 0
v n20
* 211 234
v n19
* 147 236
+ 235 237
v n22
v n18
* 148 240
v n17
* 152 242
+ 241 243
* 239 244
v n21
* 152 240
* 148 242
+ 247 248
* 246 249
+ 245 250
+ 238 251
+ 252 17
* 147 234
* 211 236
+ 254 255
* 246 244
* 239 249
+ 257 258
+ 256 259
+ 260 62
= 253 261
* 5 1
= 263 0
* 211 240
* 147 242
+ 265 266
* 148 234
* 152 236
+ 268 269
+ 267 270
+ 271 1
* 147 240
* 211 242
+ 273 274
* 152 234
* 148 236
+ 276 277
+ 275 278
+ 279 5
= 272 280
imp 281 44
imp 264 282
imp 283 44
imp 284 44
imp 262 285
imp 286 44
imp 287 44
imp 233 288
imp 289 44
imp 290 44
imp 231 291
imp 292 44
imp 293 44
imp 221 294
imp 295 44
imp 296 44
all 297
imp 298 44
imp 299 44
all 300
imp 301 44
imp 302 44
all 303
imp 304 44
imp 305 44
all 306
imp 307 44
imp 308 44
all 309
imp 310 44
imp 311 44
all 312
imp 313 44
imp 314 44
all 315
imp 316 44
imp 317 44
all 318
imp 319 44
imp 209 320
imp 193 321
imp 178 322
all 323
all 324
all 325
imp 326 44
imp 172 327
imp 328 44
imp 329 44
imp 146 330
imp 331 44
imp 332 44
all 333
imp 334 44
imp 335 44
all 336
imp 337 44
= 120 62
= 0 17
= 0 5
= 0 1
imp 342 44
imp 341 343
imp 344 44
imp 345 44
imp 340 346
imp 347 44
imp 348 44
imp 339 349
imp 350 44
imp 338 351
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
s 211
s 363
* 364 5
s 365
= 160 366
imp 367 44
all 368
imp 369 44
* 1 366
+ 371 158
= 17 372
imp 373 44
all 374
imp 375 44
imp 376 44
imp 370 377
imp 378 44
v n10
s 380
= 174 381
imp 382 44
all 383
imp 384 44
* 211 246
+ 386 254
v n23
+ 277 247
* 388 389
+ 269 241
* 239 391
+ 390 392
+ 387 393
+ 394 17
* 147 246
+ 396 235
* 239 389
* 388 391
+ 398 399
+ 397 400
+ 401 62
= 395 402
+ 255 273
* 148 246
+ 405 276
+ 404 406
+ 407 1
+ 237 265
* 152 246
+ 410 268
+ 409 411
+ 412 5
= 408 413
imp 414 44
imp 264 415
imp 416 44
imp 417 44
imp 403 418
imp 419 44
imp 420 44
imp 233 421
imp 422 44
imp 423 44
imp 231 424
imp 425 44
imp 426 44
imp 221 427
imp 428 44
imp 429 44
all 430
imp 431 44
imp 432 44
all 433
imp 434 44
imp 435 44
all 436
imp 437 44
imp 438 44
all 439
imp 440 44
imp 441 44
all 442
imp 443 44
imp 444 44
all 445
imp 446 44
imp 447 44
all 448
imp 449 44
imp 450 44
all 451
imp 452 44
imp 209 453
imp 193 454
imp 385 455
all 456
all 457
all 458
imp 459 44
imp 379 460
imp 461 44
imp 462 44
imp 146 463
imp 464 44
imp 465 44
all 466
imp 467 44
imp 468 44
all 469
imp 470 44
v n11
s 472
* 473 5
s 474
= 160 475
imp 476 44
all 477
imp 478 44
* 1 475
+ 480 158
= 17 481
imp 482 44
all 483
imp 484 44
imp 485 44
imp 479 486
imp 487 44
v n14
= 174 489
imp 490 44
all 491
imp 492 44
v n25
* 211 494
v n24
* 147 496
+ 495 497
v n27
* 148 388
* 152 239
+ 500 501
* 499 502
v n26
* 152 388
* 148 239
+ 505 506
* 504 507
+ 503 508
+ 498 509
+ 510 17
* 147 494
* 211 496
+ 512 513
* 504 502
* 499 507
+ 515 516
+ 514 517
+ 518 62
= 511 519
* 211 388
* 147 239
+ 521 522
* 148 494
* 152 496
+ 524 525
+ 523 526
+ 527 1
* 147 388
* 211 239
+ 529 530
* 152 494
* 148 496
+ 532 533
+ 531 534
+ 535 5
= 528 536
imp 537 44
imp 264 538
imp 539 44
imp 540 44
imp 520 541
imp 542 44
imp 543 44
imp 233 544
imp 545 44
imp 546 44
imp 231 547
imp 548 44
imp 549 44
imp 221 550
imp 551 44
imp 552 44
all 553
imp 554 44
imp 555 44
all 556
imp 557 44
imp 558 44
all 559
imp 560 44
imp 561 44
all 562
imp 563 44
imp 564 44
all 565
imp 566 44
imp 567 44
all 568
imp 569 44
imp 570 44
all 571
imp 572 44
imp 573 44
all 574
imp 575 44
imp 209 576
imp 193 577
imp 493 578
all 579
all 580
all 581
imp 582 44
imp 488 583
imp 584 44
imp 585 44
imp 146 586
imp 587 44
imp 588 44
all 589
imp 590 44
imp 591 44
all 592
imp 593 44
* 211 147
= 595 0
v n12
* 62 597
* 17 472
+ 598 599
* 5 380
* 1 210
+ 601 602
* 489 603
v n13
* 1 380
* 5 210
+ 606 607
* 605 608
+ 604 609
+ 600 610
+ 611 147
* 17 597
* 62 472
+ 613 614
* 605 603
* 489 608
+ 616 617
+ 615 618
+ 619 211
= 612 620
* 148 152
= 622 0
* 62 380
* 17 210
+ 624 625
* 5 597
* 1 472
+ 627 628
+ 626 629
+ 630 152
* 17 380
* 62 210
+ 632 633
* 1 597
* 5 472
+ 635 636
+ 634 637
+ 638 148
= 631 639
imp 640 44
imp 623 641
imp 642 44
imp 643 44
imp 621 644
imp 645 44
imp 646 44
imp 596 647
imp 648 44
imp 649 44
imp 594 650
imp 651 44
imp 652 44
all 653
imp 654 44
imp 655 44
all 656
imp 657 44
imp 658 44
all 659
imp 660 44
imp 661 44
all 662
imp 663 44
imp 471 664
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
+ 380 210
* 677 677
+ 678 380
+ 222 211
* 680 680
+ 681 222
+ 679 682
* 683 683
+ 684 679
s 685
+ 686 1
= 687 475
imp 688 44
all 689
imp 690 44
+ 480 685
= 17 692
imp 693 44
all 694
imp 695 44
imp 696 44
imp 691 697
imp 698 44
imp 699 583
imp 700 44
imp 701 44
imp 146 702
imp 703 44
imp 704 44
all 705
imp 706 44
imp 707 44
all 708
imp 709 44
* 211 597
* 147 472
+ 711 712
* 148 380
* 152 210
+ 714 715
* 489 716
* 152 380
* 148 210
+ 718 719
* 605 720
+ 717 721
+ 713 722
+ 723 17
* 147 597
* 211 472
+ 725 726
* 605 716
* 489 720
+ 728 729
+ 727 730
+ 731 62
= 724 732
* 211 380
* 147 210
+ 734 735
* 148 597
* 152 472
+ 737 738
+ 736 739
+ 740 1
* 147 380
* 211 210
+ 742 743
* 152 597
* 148 472
+ 745 746
+ 744 747
+ 748 5
= 741 749
imp 750 44
imp 264 751
imp 752 44
imp 753 44
imp 733 754
imp 755 44
imp 756 44
imp 233 757
imp 758 44
s 473
* 760 5
s 761
= 160 762
imp 763 44
all 764
imp 765 44
* 1 762
+ 767 158
= 17 768
imp 769 44
all 770
imp 771 44
imp 772 44
imp 766 773
imp 774 44
s 489
= 174 776
imp 777 44
all 778
imp 779 44
imp 780 578
all 781
all 782
all 783
imp 784 44
imp 775 785
imp 786 44
imp 787 44
imp 146 788
imp 789 44
imp 790 44
all 791
imp 792 44
imp 793 44
all 794
imp 795 44
imp 759 796
imp 710 797
all 798
all 799
all 800
all 801
all 802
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
* 363 5
s 814
= 160 815
imp 816 44
all 817
imp 818 44
* 1 815
+ 820 158
= 17 821
imp 822 44
all 823
imp 824 44
imp 825 44
imp 819 826
imp 827 44
= 174 380
imp 829 44
all 830
imp 831 44
imp 832 455
all 833
all 834
all 835
imp 836 44
imp 828 837
imp 838 44
imp 839 44
imp 146 840
imp 841 44
imp 842 44
all 843
imp 844 44
imp 845 44
all 846
imp 847 44
imp 848 44
all 849
imp 850 44
imp 851 44
all 852
imp 853 44
imp 854 44
all 855
imp 856 44
imp 857 44
all 858
imp 859 44
all 860
all 861
all 862
all 863
all 864
all 865
all 866
= 211 62
= 147 17
= 148 5
= 152 1
imp 871 44
imp 870 872
imp 873 44
imp 874 44
imp 869 875
imp 876 44
imp 877 44
imp 868 878
imp 879 44
imp 594 880
imp 710 881
all 882
all 883
all 884
all 885
all 886
all 887
all 888
all 889
all 890
all 891
all 892
all 893
all 894
all 895
all 896
imp 796 759
imp 710 898
all 899
all 900
all 901
all 902
all 903
all 904
all 905
all 906
all 907
all 908
all 909
all 910
all 911
all 912
all 913
imp 914 44
imp 897 915
imp 916 44
imp 917 44
imp 867 918
imp 919 44
imp 920 44
imp 813 921
imp 922 44
imp 923 44
imp 676 924
imp 925 44
imp 926 44
imp 362 927
imp 928 44
imp 929 867
* 489 605
= 931 0
* 597 472
= 933 0
* 380 210
= 935 0
* 597 597
* 472 472
+ 937 938
* 380 380
* 210 210
+ 940 941
* 605 942
* 210 380
+ 944 935
* 489 945
+ 943 946
+ 939 947
+ 948 0
* 472 597
+ 950 933
* 489 942
* 605 945
+ 952 953
+ 951 954
+ 955 120
= 949 956
+ 120 597
s 958
+ 959 1
= 960 605
imp 961 44
all 962
imp 963 44
+ 381 1
= 965 472
imp 966 44
all 967
imp 968 44
s 149
+ 970 1
= 971 18
imp 972 44
all 973
imp 974 44
imp 796 975
imp 710 976
imp 969 977
imp 964 978
imp 957 979
imp 936 980
imp 934 981
imp 932 982
all 983
all 984
all 985
all 986
all 987
all 988
all 989
all 990
all 991
all 992
all 993
all 994
all 995
all 996
all 997
imp 998 998
s 210
+ 1000 1
= 1001 380
imp 1002 44
all 1003
imp 1004 44
* 211 504
+ 1006 512
v n28
+ 533 505
* 1008 1009
+ 525 500
* 499 1011
+ 1010 1012
+ 1007 1013
+ 1014 17
* 147 504
+ 1016 495
* 499 1009
* 1008 1011
+ 1018 1019
+ 1017 1020
+ 1021 62
= 1015 1022
+ 513 529
* 148 504
+ 1025 532
+ 1024 1026
+ 1027 1
+ 497 521
* 152 504
+ 1030 524
+ 1029 1031
+ 1032 5
= 1028 1033
imp 1034 44
imp 264 1035
imp 1036 44
imp 1037 44
imp 1023 1038
imp 1039 44
imp 1040 44
imp 233 1041
imp 1042 44
imp 1043 44
imp 231 1044
imp 1045 44
imp 1046 44
imp 221 1047
imp 1048 44
imp 1049 44
all 1050
imp 1051 44
imp 1052 44
all 1053
imp 1054 44
imp 1055 44
all 1056
imp 1057 44
imp 1058 44
all 1059
imp 1060 44
imp 1061 44
all 1062
imp 1063 44
imp 1064 44
all 1065
imp 1066 44
imp 1067 44
all 1068
imp 1069 44
imp 1070 44
all 1071
imp 1072 44
imp 209 1073
imp 193 1074
imp 493 1075
all 1076
all 1077
all 1078
imp 1079 44
imp 699 1080
imp 1081 44
imp 1082 44
imp 146 1083
imp 1084 44
imp 1085 44
all 1086
imp 1087 44
imp 1088 44
all 1089
imp 1090 44
s 597
* 1092 5
s 1093
= 160 1094
imp 1095 44
all 1096
imp 1097 44
* 1 1094
+ 1099 158
= 17 1100
imp 1101 44
all 1102
imp 1103 44
imp 1104 44
imp 1098 1105
imp 1106 44
v n15
= 174 1108
imp 1109 44
all 1110
imp 1111 44
imp 1112 1075
all 1113
all 1114
all 1115
imp 1116 44
imp 1107 1117
imp 1118 44
imp 1119 44
imp 146 1120
imp 1121 44
imp 1122 44
all 1123
imp 1124 44
imp 1125 44
all 1126
imp 1127 44
imp 1128 975
imp 1091 1129
imp 1005 1130
all 1131
all 1132
all 1133
all 1134
all 1135
all 1136
all 1137
all 1138
all 1139
= 1001 381
imp 1141 44
all 1142
imp 1143 44
s 1092
* 1145 5
s 1146
= 160 1147
imp 1148 44
all 1149
imp 1150 44
* 1 1147
+ 1152 158
= 17 1153
imp 1154 44
all 1155
imp 1156 44
imp 1157 44
imp 1151 1158
imp 1159 44
s 1108
= 174 1161
imp 1162 44
all 1163
imp 1164 44
imp 1165 1075
all 1166
all 1167
all 1168
imp 1169 44
imp 1160 1170
imp 1171 44
imp 1172 44
imp 146 1173
imp 1174 44
imp 1175 44
all 1176
imp 1177 44
imp 1178 44
all 1179
imp 1180 44
imp 1181 975
imp 1091 1182
imp 1144 1183
all 1184
all 1185
all 1186
all 1187
all 1188
all 1189
all 1190
all 1191
all 1192
imp 1140 1193
all 1194
= 1001 0
imp 1196 44
all 1197
imp 1198 44
imp 178 578
all 1200
all 1201
all 1202
imp 1203 44
imp 172 1204
imp 1205 44
imp 1206 44
imp 146 1207
imp 1208 44
imp 1209 44
all 1210
imp 1211 44
imp 1212 44
all 1213
imp 1214 44
imp 1215 975
imp 710 1216
imp 1199 1217
all 1218
all 1219
all 1220
all 1221
all 1222
all 1223
all 1224
all 1225
all 1226
ind 1140
= 1001 210
imp 1229 44
all 1230
imp 1231 44
hyp
spec 91 222 1233
= 2 210
imp 1235 44
all 1236
imp 1237 44
= 965 0
imp 1239 44
all 1240
imp 1241 44
= 965 5
imp 1243 44
all 1244
imp 1245 44
imp 47 1246
imp 1242 1247
+ 473 1
= 1249 17
imp 1250 44
all 1251
imp 1252 44
= 1249 5
imp 1254 44
all 1255
imp 1256 44
imp 58 1257
imp 1253 1258
all 1259
s 222
spec 75 1261 1233
spec 1260 0 1262
spec 1248 222 1263
mp 1199 1264 1233
spec 47 222 1233
mp 1238 1265 1266
mp 1232 1234 1267
intro 1268
dne 1269
intro 1270
intro 1271
intro 1272
gen 1273
gen 1274
gen 1275
gen 1276
gen 1277
gen 1278
gen 1279
gen 1280
gen 1281
mp 1227 1228 1282
= 222 210
imp 1284 44
v n16
s 1286
* 1287 5
s 1288
= 160 1289
imp 1290 44
all 1291
imp 1292 44
* 1 1289
+ 1294 158
= 17 1295
imp 1296 44
all 1297
imp 1298 44
imp 1299 44
imp 1293 1300
imp 1301 44
= 174 236
imp 1303 44
all 1304
imp 1305 44
v n30
* 211 1307
v n29
* 147 1309
+ 1308 1310
v n32
* 148 1008
* 152 499
+ 1313 1314
* 1312 1315
v n31
* 152 1008
* 148 499
+ 1318 1319
* 1317 1320
+ 1316 1321
+ 1311 1322
+ 1323 17
* 147 1307
* 211 1309
+ 1325 1326
* 1317 1315
* 1312 1320
+ 1328 1329
+ 1327 1330
+ 1331 62
= 1324 1332
* 211 1008
* 147 499
+ 1334 1335
* 148 1307
* 152 1309
+ 1337 1338
+ 1336 1339
+ 1340 1
* 147 1008
* 211 499
+ 1342 1343
* 152 1307
* 148 1309
+ 1345 1346
+ 1344 1347
+ 1348 5
= 1341 1349
imp 1350 44
imp 264 1351
imp 1352 44
imp 1353 44
imp 1333 1354
imp 1355 44
imp 1356 44
imp 233 1357
imp 1358 44
imp 1359 44
imp 231 1360
imp 1361 44
imp 1362 44
imp 221 1363
imp 1364 44
imp 1365 44
all 1366
imp 1367 44
imp 1368 44
all 1369
imp 1370 44
imp 1371 44
all 1372
imp 1373 44
imp 1374 44
all 1375
imp 1376 44
imp 1377 44
all 1378
imp 1379 44
imp 1380 44
all 1381
imp 1382 44
imp 1383 44
all 1384
imp 1385 44
imp 1386 44
all 1387
imp 1388 44
imp 209 1389
imp 193 1390
imp 1306 1391
all 1392
all 1393
all 1394
imp 1395 44
imp 1302 1396
imp 1397 44
imp 1398 44
imp 146 1399
imp 1400 44
imp 1401 44
all 1402
imp 1403 44
imp 1404 44
all 1405
imp 1406 44
imp 1407 44
all 1408
imp 1409 44
imp 1410 44
all 1411
imp 1412 44
imp 1413 44
all 1414
imp 1415 44
imp 1416 44
all 1417
* 211 1317
+ 1419 1325
v n33
+ 1346 1318
* 1421 1422
+ 1338 1313
* 1312 1424
+ 1423 1425
+ 1420 1426
+ 1427 17
* 147 1317
+ 1429 1308
* 1312 1422
* 1421 1424
+ 1431 1432
+ 1430 1433
+ 1434 62
= 1428 1435
+ 1326 1342
* 148 1317
+ 1438 1345
+ 1437 1439
+ 1440 1
+ 1310 1334
* 152 1317
+ 1443 1337
+ 1442 1444
+ 1445 5
= 1441 1446
imp 1447 44
imp 264 1448
imp 1449 44
imp 1450 44
imp 1436 1451
imp 1452 44
imp 1453 44
imp 233 1454
imp 1455 44
imp 1456 44
imp 231 1457
imp 1458 44
imp 1459 44
imp 221 1460
imp 1461 44
imp 1462 44
all 1463
imp 1464 44
imp 1465 44
all 1466
imp 1467 44
imp 1468 44
all 1469
imp 1470 44
imp 1471 44
all 1472
imp 1473 44
imp 1474 44
all 1475
imp 1476 44
imp 1477 44
all 1478
imp 1479 44
imp 1480 44
all 1481
imp 1482 44
imp 1483 44
all 1484
imp 1485 44
imp 209 1486
imp 193 1487
imp 832 1488
all 1489
all 1490
all 1491
imp 1492 44
imp 828 1493
imp 1494 44
imp 1495 44
imp 146 1496
imp 1497 44
imp 1498 44
all 1499
imp 1500 44
imp 1501 44
all 1502
imp 1503 44
imp 1504 44
all 1505
imp 1506 44
imp 1507 44
all 1508
imp 1509 44
imp 1510 44
all 1511
imp 1512 44
imp 1513 44
all 1514
imp 1515 44
* 211 1312
+ 1517 1429
v n34
+ 1337 247
* 1519 1520
+ 1345 241
* 1421 1522
+ 1521 1523
+ 1518 1524
+ 1525 17
* 147 1312
+ 1527 1419
* 1421 1520
* 1519 1522
+ 1529 1530
+ 1528 1531
+ 1532 62
= 1526 1533
+ 1308 273
* 148 1312
+ 1536 1443
+ 1535 1537
+ 1538 1
+ 1325 265
* 152 1312
+ 1541 1438
+ 1540 1542
+ 1543 5
= 1539 1544
imp 1545 44
imp 264 1546
imp 1547 44
imp 1548 44
imp 1534 1549
imp 1550 44
imp 1551 44
imp 233 1552
imp 1553 44
imp 1554 44
imp 231 1555
imp 1556 44
imp 1557 44
imp 221 1558
imp 1559 44
imp 1560 44
all 1561
imp 1562 44
imp 1563 44
all 1564
imp 1565 44
imp 1566 44
all 1567
imp 1568 44
imp 1569 44
all 1570
imp 1571 44
imp 1572 44
all 1573
imp 1574 44
imp 1575 44
all 1576
imp 1577 44
imp 1578 44
all 1579
imp 1580 44
imp 1581 44
all 1582
imp 1583 44
imp 209 1584
imp 193 1585
imp 832 1586
all 1587
all 1588
all 1589
imp 1590 44
imp 828 1591
imp 1592 44
imp 1593 44
imp 146 1594
imp 1595 44
imp 1596 44
all 1597
imp 1598 44
imp 1599 44
all 1600
imp 1601 44
imp 1602 44
all 1603
imp 1604 44
imp 1605 44
all 1606
imp 1607 44
imp 1608 44
all 1609
imp 1610 44
imp 1611 44
all 1612
imp 1613 44
all 1614
* 211 1421
+ 1616 1527
v n35
* 1618 389
* 1519 391
+ 1619 1620
+ 1617 1621
+ 1622 17
* 147 1421
+ 1624 1517
* 1519 389
* 1618 391
+ 1626 1627
+ 1625 1628
+ 1629 62
= 1623 1630
* 148 1421
+ 1632 1541
+ 404 1633
+ 1634 1
* 152 1421
+ 1636 1536
+ 409 1637
+ 1638 5
= 1635 1639
imp 1640 44
imp 264 1641
imp 1642 44
imp 1643 44
imp 1631 1644
imp 1645 44
imp 1646 44
imp 233 1647
imp 1648 44
imp 1649 44
imp 231 1650
imp 1651 44
imp 1652 44
imp 221 1653
imp 1654 44
imp 1655 44
all 1656
imp 1657 44
imp 1658 44
all 1659
imp 1660 44
imp 1661 44
all 1662
imp 1663 44
imp 1664 44
all 1665
imp 1666 44
imp 1667 44
all 1668
imp 1669 44
imp 1670 44
all 1671
imp 1672 44
imp 1673 44
all 1674
imp 1675 44
imp 1676 44
all 1677
imp 1678 44
imp 209 1679
imp 193 1680
imp 832 1681
all 1682
all 1683
all 1684
imp 1685 44
imp 828 1686
imp 1687 44
imp 1688 44
imp 146 1689
imp 1690 44
imp 1691 44
all 1692
imp 1693 44
imp 1694 44
all 1695
imp 1696 44
imp 1697 44
all 1698
imp 1699 44
imp 1700 44
all 1701
imp 1702 44
imp 1703 44
all 1704
imp 1705 44
imp 1706 44
all 1707
imp 1708 44
all 1709
all 1710
* 211 1519
+ 1712 254
v n36
* 1714 389
+ 1715 1627
+ 1713 1716
+ 1717 17
* 147 1519
+ 1719 235
* 1714 391
+ 1619 1721
+ 1720 1722
+ 1723 62
= 1718 1724
* 148 1519
+ 1726 276
+ 404 1727
+ 1728 1
* 152 1519
+ 1730 268
+ 409 1731
+ 1732 5
= 1729 1733
imp 1734 44
imp 264 1735
imp 1736 44
imp 1737 44
imp 1725 1738
imp 1739 44
imp 1740 44
imp 233 1741
imp 1742 44
imp 1743 44
imp 231 1744
imp 1745 44
imp 1746 44
imp 221 1747
imp 1748 44
imp 1749 44
all 1750
imp 1751 44
imp 1752 44
all 1753
imp 1754 44
imp 1755 44
all 1756
imp 1757 44
imp 1758 44
all 1759
imp 1760 44
imp 1761 44
all 1762
imp 1763 44
imp 1764 44
all 1765
imp 1766 44
imp 1767 44
all 1768
imp 1769 44
imp 1770 44
all 1771
imp 1772 44
imp 209 1773
imp 193 1774
imp 832 1775
all 1776
all 1777
all 1778
imp 1779 44
imp 828 1780
imp 1781 44
imp 1782 44
imp 146 1783
imp 1784 44
imp 1785 44
all 1786
imp 1787 44
imp 1788 44
all 1789
imp 1790 44
imp 1791 44
all 1792
imp 1793 44
imp 1794 44
all 1795
imp 1796 44
imp 1797 44
all 1798
imp 1799 44
imp 1800 44
all 1801
imp 1802 44
all 1803
all 1804
all 1805
v n37
* 1807 389
+ 1808 1721
+ 387 1809
+ 1810 17
* 1807 391
+ 1715 1812
+ 397 1813
+ 1814 62
= 1811 1815
imp 1816 418
imp 1817 44
imp 1818 44
imp 233 1819
imp 1820 44
imp 1821 44
imp 231 1822
imp 1823 44
imp 1824 44
imp 221 1825
imp 1826 44
imp 1827 44
all 1828
imp 1829 44
imp 1830 44
all 1831
imp 1832 44
imp 1833 44
all 1834
imp 1835 44
imp 1836 44
all 1837
imp 1838 44
imp 1839 44
all 1840
imp 1841 44
imp 1842 44
all 1843
imp 1844 44
imp 1845 44
all 1846
imp 1847 44
imp 1848 44
all 1849
imp 1850 44
imp 209 1851
imp 193 1852
imp 832 1853
all 1854
all 1855
all 1856
imp 1857 44
imp 828 1858
imp 1859 44
imp 1860 44
imp 146 1861
imp 1862 44
imp 1863 44
all 1864
imp 1865 44
imp 1866 44
all 1867
imp 1868 44
imp 1869 44
all 1870
imp 1871 44
imp 1872 44
all 1873
imp 1874 44
imp 1875 44
all 1876
imp 1877 44
imp 1878 44
all 1879
imp 1880 44
all 1881
all 1882
all 1883
all 1884
v n38
* 1886 389
+ 1887 392
+ 387 1888
+ 1889 17
* 1886 391
+ 398 1891
+ 397 1892
+ 1893 62
= 1890 1894
imp 1895 418
imp 1896 44
imp 1897 44
imp 233 1898
imp 1899 44
imp 1900 44
imp 231 1901
imp 1902 44
imp 1903 44
imp 221 1904
imp 1905 44
imp 1906 44
all 1907
imp 1908 44
imp 1909 44
all 1910
imp 1911 44
imp 1912 44
all 1913
imp 1914 44
imp 1915 44
all 1916
imp 1917 44
imp 1918 44
all 1919
imp 1920 44
imp 1921 44
all 1922
imp 1923 44
imp 1924 44
all 1925
imp 1926 44
imp 1927 44
all 1928
imp 1929 44
imp 209 1930
imp 193 1931
imp 832 1932
all 1933
all 1934
all 1935
imp 1936 44
imp 828 1937
imp 1938 44
imp 1939 44
imp 146 1940
imp 1941 44
imp 1942 44
all 1943
imp 1944 44
imp 1945 44
all 1946
imp 1947 44
imp 1948 44
all 1949
imp 1950 44
imp 1951 44
all 1952
imp 1953 44
imp 1954 44
all 1955
imp 1956 44
imp 1957 44
all 1958
imp 1959 44
all 1960
all 1961
all 1962
all 1963
all 1964
mp 929 1233 1233
spec 866 1108 1966
spec 1965 489 1967
spec 1885 605 1968
spec 1806 597 1969
spec 1711 472 1970
spec 1615 380 1971
spec 1516 210 1972
s 212
+ 1974 1
= 1975 223
imp 1976 44
all 1977
imp 1978 44
s 680
+ 1980 1
= 1981 153
imp 1982 44
all 1983
imp 1984 44
+ 210 222
s 1986
+ 1987 1
= 1988 215
imp 1989 44
all 1990
imp 1991 44
s 677
+ 1993 1
= 1994 149
imp 1995 44
all 1996
imp 1997 44
= 19 149
imp 1999 44
all 2000
imp 2001 44
= 1994 18
imp 2003 44
all 2004
imp 2005 44
+ 472 380
s 2007
+ 2008 1
= 2009 223
imp 2010 44
all 2011
imp 2012 44
+ 223 1
= 2014 5
imp 2015 44
all 2016
imp 2017 44
= 2009 5
imp 2019 44
all 2020
imp 2021 44
imp 2018 2022
imp 2013 2023
+ 597 472
s 2025
+ 2026 1
= 2027 17
imp 2028 44
all 2029
imp 2030 44
= 2027 5
imp 2032 44
all 2033
imp 2034 44
imp 58 2035
imp 2031 2036
all 2037
spec 75 1987 1233
spec 2038 8 2039
spec 2024 215 2040
+ 489 605
* 2042 2042
+ 2043 489
* 2025 2025
+ 2045 597
+ 2044 2046
* 2047 2047
+ 2048 2044
s 2049
+ 2050 1
* 1161 5
s 2052
= 2051 2053
imp 2054 44
all 2055
imp 2056 44
* 1 2053
+ 2058 2049
= 17 2059
imp 2060 44
all 2061
imp 2062 44
imp 2063 44
imp 2057 2064
imp 2065 44
= 174 240
imp 2067 44
all 2068
imp 2069 44
imp 2070 1391
all 2071
all 2072
all 2073
imp 2074 44
imp 2066 2075
imp 2076 44
imp 2077 44
imp 146 2078
imp 2079 44
imp 2080 44
all 2081
imp 2082 44
imp 2083 44
all 2084
imp 2085 44
s 605
+ 2087 1
= 2088 489
imp 2089 44
all 2090
imp 2091 44
+ 776 1
= 2093 1108
imp 2094 44
all 2095
imp 2096 44
+ 1108 489
* 2098 2098
+ 2099 1108
+ 605 597
* 2101 2101
+ 2102 605
+ 2100 2103
* 2104 2104
+ 2105 2100
s 2106
+ 2107 1
= 2108 1289
imp 2109 44
all 2110
imp 2111 44
+ 1294 2106
= 17 2113
imp 2114 44
all 2115
imp 2116 44
imp 2117 44
imp 2112 2118
imp 2119 44
imp 1306 1488
all 2121
all 2122
all 2123
imp 2124 44
imp 2120 2125
imp 2126 44
imp 2127 44
imp 146 2128
imp 2129 44
imp 2130 44
all 2131
imp 2132 44
imp 2133 44
all 2134
imp 2135 44
+ 148 62
* 2137 2137
+ 2138 148
+ 214 2139
* 2140 2140
+ 2141 214
s 2142
+ 2143 1
s 242
* 2145 5
s 2146
= 2144 2147
imp 2148 44
all 2149
imp 2150 44
* 1 2147
+ 2152 2142
= 17 2153
imp 2154 44
all 2155
imp 2156 44
imp 2157 44
imp 2151 2158
imp 2159 44
= 174 234
imp 2161 44
all 2162
imp 2163 44
imp 2164 1488
all 2165
all 2166
all 2167
imp 2168 44
imp 2160 2169
imp 2170 44
imp 2171 44
imp 146 2172
imp 2173 44
imp 2174 44
all 2175
imp 2176 44
imp 2177 44
all 2178
imp 2179 44
= 2009 77
imp 2181 44
all 2182
imp 2183 44
imp 2180 2184
imp 2136 2185
imp 2097 2186
+ 1161 1
= 2188 1286
imp 2189 44
all 2190
imp 2191 44
+ 1286 1108
* 2193 2193
+ 2194 1286
+ 2195 2044
* 2196 2196
+ 2197 2195
s 2198
+ 2199 1
= 2200 2147
imp 2201 44
all 2202
imp 2203 44
+ 2152 2198
= 17 2205
imp 2206 44
all 2207
imp 2208 44
imp 2209 44
imp 2204 2210
imp 2211 44
* 1519 1339
* 1421 1347
+ 2213 2214
+ 1518 2215
+ 2216 17
* 1421 1339
* 1519 1347
+ 2218 2219
+ 1528 2220
+ 2221 62
= 2217 2222
+ 1311 1537
+ 2224 1
+ 1327 1542
+ 2226 5
= 2225 2227
imp 2228 44
imp 264 2229
imp 2230 44
imp 2231 44
imp 2223 2232
imp 2233 44
imp 2234 44
imp 233 2235
imp 2236 44
imp 2237 44
imp 231 2238
imp 2239 44
imp 2240 44
imp 221 2241
imp 2242 44
imp 2243 44
all 2244
imp 2245 44
imp 2246 44
all 2247
imp 2248 44
imp 2249 44
all 2250
imp 2251 44
imp 2252 44
all 2253
imp 2254 44
imp 2255 44
all 2256
imp 2257 44
imp 2258 44
all 2259
imp 2260 44
imp 2261 44
all 2262
imp 2263 44
imp 2264 44
all 2265
imp 2266 44
imp 209 2267
imp 193 2268
imp 2164 2269
all 2270
all 2271
all 2272
imp 2273 44
imp 2212 2274
imp 2275 44
imp 2276 44
imp 146 2277
imp 2278 44
imp 2279 44
all 2280
imp 2281 44
imp 2282 44
all 2283
imp 2284 44
+ 682 155
* 2286 2286
+ 2287 682
s 2288
+ 2289 1
s 240
* 2291 5
s 2292
= 2290 2293
imp 2294 44
all 2295
imp 2296 44
* 1 2293
+ 2298 2288
= 17 2299
imp 2300 44
all 2301
imp 2302 44
imp 2303 44
imp 2297 2304
imp 2305 44
= 174 246
imp 2307 44
all 2308
imp 2309 44
imp 2310 2269
all 2311
all 2312
all 2313
imp 2314 44
imp 2306 2315
imp 2316 44
imp 2317 44
imp 146 2318
imp 2319 44
imp 2320 44
all 2321
imp 2322 44
imp 2323 44
all 2324
imp 2325 44
= 2027 18
imp 2327 44
all 2328
imp 2329 44
imp 2326 2330
imp 2285 2331
imp 2192 2332
all 2333
+ 1287 1
= 2335 242
imp 2336 44
all 2337
imp 2338 44
+ 242 1286
* 2340 2340
+ 2341 242
+ 2342 2100
* 2343 2343
+ 2344 2342
s 2345
+ 2346 1
= 2347 2293
imp 2348 44
all 2349
imp 2350 44
+ 2298 2345
= 17 2352
imp 2353 44
all 2354
imp 2355 44
imp 2356 44
imp 2351 2357
imp 2358 44
* 1618 1439
* 1519 1444
+ 2360 2361
+ 1617 2362
+ 2363 17
* 1519 1439
* 1618 1444
+ 2365 2366
+ 1625 2367
+ 2368 62
= 2364 2369
+ 1420 1633
+ 2371 1
+ 1430 1637
+ 2373 5
= 2372 2374
imp 2375 44
imp 264 2376
imp 2377 44
imp 2378 44
imp 2370 2379
imp 2380 44
imp 2381 44
imp 233 2382
imp 2383 44
imp 2384 44
imp 231 2385
imp 2386 44
imp 2387 44
imp 221 2388
imp 2389 44
imp 2390 44
all 2391
imp 2392 44
imp 2393 44
all 2394
imp 2395 44
imp 2396 44
all 2397
imp 2398 44
imp 2399 44
all 2400
imp 2401 44
imp 2402 44
all 2403
imp 2404 44
imp 2405 44
all 2406
imp 2407 44
imp 2408 44
all 2409
imp 2410 44
imp 2411 44
all 2412
imp 2413 44
imp 209 2414
imp 193 2415
imp 2310 2416
all 2417
all 2418
all 2419
imp 2420 44
imp 2359 2421
imp 2422 44
imp 2423 44
imp 146 2424
imp 2425 44
imp 2426 44
all 2427
imp 2428 44
imp 2429 44
all 2430
imp 2431 44
+ 210 148
* 2433 2433
+ 2434 210
+ 2435 155
* 2436 2436
+ 2437 2435
s 2438
+ 2439 1
s 236
* 2441 5
s 2442
= 2440 2443
imp 2444 44
all 2445
imp 2446 44
* 1 2443
+ 2448 2438
= 17 2449
imp 2450 44
all 2451
imp 2452 44
imp 2453 44
imp 2447 2454
imp 2455 44
= 174 239
imp 2457 44
all 2458
imp 2459 44
imp 2460 2416
all 2461
all 2462
all 2463
imp 2464 44
imp 2456 2465
imp 2466 44
imp 2467 44
imp 146 2468
imp 2469 44
imp 2470 44
all 2471
imp 2472 44
imp 2473 44
all 2474
imp 2475 44
s 2101
+ 2477 1
= 2478 18
imp 2479 44
all 2480
imp 2481 44
imp 2476 2482
imp 2432 2483
imp 2339 2484
all 2485
all 2486
+ 2145 1
= 2488 240
imp 2489 44
all 2490
imp 2491 44
+ 240 242
* 2493 2493
+ 2494 240
+ 2495 2195
* 2496 2496
+ 2497 2495
s 2498
+ 2499 1
= 2500 2443
imp 2501 44
all 2502
imp 2503 44
+ 2448 2498
= 17 2505
imp 2506 44
all 2507
imp 2508 44
imp 2509 44
imp 2504 2510
imp 2511 44
+ 1712 1624
* 1714 1537
* 1618 1542
+ 2514 2515
+ 2513 2516
+ 2517 17
+ 1719 1616
* 1618 1537
* 1714 1542
+ 2520 2521
+ 2519 2522
+ 2523 62
= 2518 2524
+ 1726 1636
+ 1518 2526
+ 2527 1
+ 1730 1632
+ 1528 2529
+ 2530 5
= 2528 2531
imp 2532 44
imp 264 2533
imp 2534 44
imp 2535 44
imp 2525 2536
imp 2537 44
imp 2538 44
imp 233 2539
imp 2540 44
imp 2541 44
imp 231 2542
imp 2543 44
imp 2544 44
imp 221 2545
imp 2546 44
imp 2547 44
all 2548
imp 2549 44
imp 2550 44
all 2551
imp 2552 44
imp 2553 44
all 2554
imp 2555 44
imp 2556 44
all 2557
imp 2558 44
imp 2559 44
all 2560
imp 2561 44
imp 2562 44
all 2563
imp 2564 44
imp 2565 44
all 2566
imp 2567 44
imp 2568 44
all 2569
imp 2570 44
imp 209 2571
imp 193 2572
imp 2460 2573
all 2574
all 2575
all 2576
imp 2577 44
imp 2512 2578
imp 2579 44
imp 2580 44
imp 146 2581
imp 2582 44
imp 2583 44
all 2584
imp 2585 44
imp 2586 44
all 2587
imp 2588 44
s 234
* 2590 5
s 2591
= 160 2592
imp 2593 44
all 2594
imp 2595 44
* 1 2592
+ 2597 158
= 17 2598
imp 2599 44
all 2600
imp 2601 44
imp 2602 44
imp 2596 2603
imp 2604 44
= 174 388
imp 2606 44
all 2607
imp 2608 44
imp 2609 2573
all 2610
all 2611
all 2612
imp 2613 44
imp 2605 2614
imp 2615 44
imp 2616 44
imp 146 2617
imp 2618 44
imp 2619 44
all 2620
imp 2621 44
imp 2622 44
all 2623
imp 2624 44
s 2042
+ 2626 1
= 2627 18
imp 2628 44
all 2629
imp 2630 44
imp 2625 2631
imp 2589 2632
imp 2492 2633
all 2634
all 2635
all 2636
+ 2291 1
= 2638 236
imp 2639 44
all 2640
imp 2641 44
+ 236 240
* 2643 2643
+ 2644 236
+ 242 211
* 2646 2646
+ 2647 242
+ 2645 2648
* 2649 2649
+ 2650 2645
s 2651
+ 2652 1
= 2653 2592
imp 2654 44
all 2655
imp 2656 44
+ 2597 2651
= 17 2658
imp 2659 44
all 2660
imp 2661 44
imp 2662 44
imp 2657 2663
imp 2664 44
* 211 1618
+ 2666 1719
* 1807 1633
* 1714 1637
+ 2668 2669
+ 2667 2670
+ 2671 17
* 147 1618
+ 2673 1712
* 1714 1633
* 1807 1637
+ 2675 2676
+ 2674 2677
+ 2678 62
= 2672 2679
* 148 1618
+ 2681 1730
+ 1617 2682
+ 2683 1
* 152 1618
+ 2685 1726
+ 1625 2686
+ 2687 5
= 2684 2688
imp 2689 44
imp 264 2690
imp 2691 44
imp 2692 44
imp 2680 2693
imp 2694 44
imp 2695 44
imp 233 2696
imp 2697 44
imp 2698 44
imp 231 2699
imp 2700 44
imp 2701 44
imp 221 2702
imp 2703 44
imp 2704 44
all 2705
imp 2706 44
imp 2707 44
all 2708
imp 2709 44
imp 2710 44
all 2711
imp 2712 44
imp 2713 44
all 2714
imp 2715 44
imp 2716 44
all 2717
imp 2718 44
imp 2719 44
all 2720
imp 2721 44
imp 2722 44
all 2723
imp 2724 44
imp 2725 44
all 2726
imp 2727 44
imp 209 2728
imp 193 2729
imp 2609 2730
all 2731
all 2732
all 2733
imp 2734 44
imp 2665 2735
imp 2736 44
imp 2737 44
imp 146 2738
imp 2739 44
imp 2740 44
all 2741
imp 2742 44
imp 2743 44
all 2744
imp 2745 44
s 246
* 2747 5
s 2748
= 160 2749
imp 2750 44
all 2751
imp 2752 44
* 1 2749
+ 2754 158
= 17 2755
imp 2756 44
all 2757
imp 2758 44
imp 2759 44
imp 2753 2760
imp 2761 44
= 174 496
imp 2763 44
all 2764
imp 2765 44
imp 2766 2730
all 2767
all 2768
all 2769
imp 2770 44
imp 2762 2771
imp 2772 44
imp 2773 44
imp 146 2774
imp 2775 44
imp 2776 44
all 2777
imp 2778 44
imp 2779 44
all 2780
imp 2781 44
+ 1108 148
s 2783
+ 2784 1
= 2785 18
imp 2786 44
all 2787
imp 2788 44
imp 2782 2789
imp 2746 2790
imp 2642 2791
all 2792
all 2793
all 2794
all 2795
+ 2441 1
= 2797 234
imp 2798 44
all 2799
imp 2800 44
+ 234 236
* 2802 2802
+ 2803 234
+ 2804 682
* 2805 2805
+ 2806 2804
s 2807
+ 2808 1
= 2809 2749
imp 2810 44
all 2811
imp 2812 44
+ 2754 2807
= 17 2814
imp 2815 44
all 2816
imp 2817 44
imp 2818 44
imp 2813 2819
imp 2820 44
* 211 1714
+ 2822 2673
* 1886 2526
* 1807 2529
+ 2824 2825
+ 2823 2826
+ 2827 17
* 147 1714
+ 2829 2666
* 1807 2526
* 1886 2529
+ 2831 2832
+ 2830 2833
+ 2834 62
= 2828 2835
* 148 1714
+ 2837 2685
+ 2513 2838
+ 2839 1
* 152 1714
+ 2841 2681
+ 2519 2842
+ 2843 5
= 2840 2844
imp 2845 44
imp 264 2846
imp 2847 44
imp 2848 44
imp 2836 2849
imp 2850 44
imp 2851 44
imp 233 2852
imp 2853 44
imp 2854 44
imp 231 2855
imp 2856 44
imp 2857 44
imp 221 2858
imp 2859 44
imp 2860 44
all 2861
imp 2862 44
imp 2863 44
all 2864
imp 2865 44
imp 2866 44
all 2867
imp 2868 44
imp 2869 44
all 2870
imp 2871 44
imp 2872 44
all 2873
imp 2874 44
imp 2875 44
all 2876
imp 2877 44
imp 2878 44
all 2879
imp 2880 44
imp 2881 44
all 2882
imp 2883 44
imp 209 2884
imp 193 2885
imp 2766 2886
all 2887
all 2888
all 2889
imp 2890 44
imp 2821 2891
imp 2892 44
imp 2893 44
imp 146 2894
imp 2895 44
imp 2896 44
all 2897
imp 2898 44
imp 2899 44
all 2900
imp 2901 44
s 239
* 2903 5
s 2904
= 160 2905
imp 2906 44
all 2907
imp 2908 44
* 1 2905
+ 2910 158
= 17 2911
imp 2912 44
all 2913
imp 2914 44
imp 2915 44
imp 2909 2916
imp 2917 44
= 174 494
imp 2919 44
all 2920
imp 2921 44
imp 2922 2886
all 2923
all 2924
all 2925
imp 2926 44
imp 2918 2927
imp 2928 44
imp 2929 44
imp 146 2930
imp 2931 44
imp 2932 44
all 2933
imp 2934 44
imp 2935 44
all 2936
imp 2937 44
imp 2938 975
imp 2902 2939
imp 2801 2940
all 2941
all 2942
all 2943
all 2944
all 2945
+ 2590 1
= 2947 246
imp 2948 44
all 2949
imp 2950 44
+ 246 210
* 2952 2952
+ 2953 246
+ 2954 682
* 2955 2955
+ 2956 2954
s 2957
+ 2958 1
= 2959 2905
imp 2960 44
all 2961
imp 2962 44
+ 2910 2957
= 17 2964
imp 2965 44
all 2966
imp 2967 44
imp 2968 44
imp 2963 2969
imp 2970 44
* 211 1807
+ 2972 2829
v n39
* 2974 2682
* 1886 2686
+ 2975 2976
+ 2973 2977
+ 2978 17
* 147 1807
+ 2980 2822
* 1886 2682
* 2974 2686
+ 2982 2983
+ 2981 2984
+ 2985 62
= 2979 2986
* 148 1807
+ 2988 2841
+ 2667 2989
+ 2990 1
* 152 1807
+ 2992 2837
+ 2674 2993
+ 2994 5
= 2991 2995
imp 2996 44
imp 264 2997
imp 2998 44
imp 2999 44
imp 2987 3000
imp 3001 44
imp 3002 44
imp 233 3003
imp 3004 44
imp 3005 44
imp 231 3006
imp 3007 44
imp 3008 44
imp 221 3009
imp 3010 44
imp 3011 44
all 3012
imp 3013 44
imp 3014 44
all 3015
imp 3016 44
imp 3017 44
all 3018
imp 3019 44
imp 3020 44
all 3021
imp 3022 44
imp 3023 44
all 3024
imp 3025 44
imp 3026 44
all 3027
imp 3028 44
imp 3029 44
all 3030
imp 3031 44
imp 3032 44
all 3033
imp 3034 44
imp 209 3035
imp 193 3036
imp 2922 3037
all 3038
all 3039
all 3040
imp 3041 44
imp 2971 3042
imp 3043 44
imp 3044 44
imp 146 3045
imp 3046 44
imp 3047 44
all 3048
imp 3049 44
imp 3050 44
all 3051
imp 3052 44
s 388
* 3054 5
s 3055
= 160 3056
imp 3057 44
all 3058
imp 3059 44
* 1 3056
+ 3061 158
= 17 3062
imp 3063 44
all 3064
imp 3065 44
imp 3066 44
imp 3060 3067
imp 3068 44
= 174 504
imp 3070 44
all 3071
imp 3072 44
imp 3073 3037
all 3074
all 3075
all 3076
imp 3077 44
imp 3069 3078
imp 3079 44
imp 3080 44
imp 146 3081
imp 3082 44
imp 3083 44
all 3084
imp 3085 44
imp 3086 44
all 3087
imp 3088 44
imp 3089 975
imp 3053 3090
imp 2951 3091
all 3092
all 3093
all 3094
all 3095
all 3096
all 3097
+ 2747 1
= 3099 239
imp 3100 44
all 3101
imp 3102 44
= 687 3056
imp 3104 44
all 3105
imp 3106 44
+ 3061 685
= 17 3108
imp 3109 44
all 3110
imp 3111 44
imp 3112 44
imp 3107 3113
imp 3114 44
* 211 1886
+ 3116 2980
v n40
* 3118 2838
* 2974 2842
+ 3119 3120
+ 3117 3121
+ 3122 17
* 147 1886
+ 3124 2972
* 2974 2838
* 3118 2842
+ 3126 3127
+ 3125 3128
+ 3129 62
= 3123 3130
* 148 1886
+ 3132 2992
+ 2823 3133
+ 3134 1
* 152 1886
+ 3136 2988
+ 2830 3137
+ 3138 5
= 3135 3139
imp 3140 44
imp 264 3141
imp 3142 44
imp 3143 44
imp 3131 3144
imp 3145 44
imp 3146 44
imp 233 3147
imp 3148 44
imp 3149 44
imp 231 3150
imp 3151 44
imp 3152 44
imp 221 3153
imp 3154 44
imp 3155 44
all 3156
imp 3157 44
imp 3158 44
all 3159
imp 3160 44
imp 3161 44
all 3162
imp 3163 44
imp 3164 44
all 3165
imp 3166 44
imp 3167 44
all 3168
imp 3169 44
imp 3170 44
all 3171
imp 3172 44
imp 3173 44
all 3174
imp 3175 44
imp 3176 44
all 3177
imp 3178 44
imp 209 3179
imp 193 3180
imp 3073 3181
all 3182
all 3183
all 3184
imp 3185 44
imp 3115 3186
imp 3187 44
imp 3188 44
imp 146 3189
imp 3190 44
imp 3191 44
all 3192
imp 3193 44
imp 3194 44
all 3195
imp 3196 44
s 496
* 3198 5
s 3199
= 160 3200
imp 3201 44
all 3202
imp 3203 44
* 1 3200
+ 3205 158
= 17 3206
imp 3207 44
all 3208
imp 3209 44
imp 3210 44
imp 3204 3211
imp 3212 44
= 174 499
imp 3214 44
all 3215
imp 3216 44
imp 3217 3181
all 3218
all 3219
all 3220
imp 3221 44
imp 3213 3222
imp 3223 44
imp 3224 44
imp 146 3225
imp 3226 44
imp 3227 44
all 3228
imp 3229 44
imp 3230 44
all 3231
imp 3232 44
imp 3233 975
imp 3197 3234
imp 3103 3235
all 3236
all 3237
all 3238
all 3239
all 3240
all 3241
all 3242
= 1001 388
imp 3244 44
all 3245
imp 3246 44
* 211 2974
+ 3248 3124
v n41
* 3250 2989
* 3118 2993
+ 3251 3252
+ 3249 3253
+ 3254 17
* 147 2974
+ 3256 3116
* 3118 2989
* 3250 2993
+ 3258 3259
+ 3257 3260
+ 3261 62
= 3255 3262
* 148 2974
+ 3264 3136
+ 2973 3265
+ 3266 1
* 152 2974
+ 3268 3132
+ 2981 3269
+ 3270 5
= 3267 3271
imp 3272 44
imp 264 3273
imp 3274 44
imp 3275 44
imp 3263 3276
imp 3277 44
imp 3278 44
imp 233 3279
imp 3280 44
imp 3281 44
imp 231 3282
imp 3283 44
imp 3284 44
imp 221 3285
imp 3286 44
imp 3287 44
all 3288
imp 3289 44
imp 3290 44
all 3291
imp 3292 44
imp 3293 44
all 3294
imp 3295 44
imp 3296 44
all 3297
imp 3298 44
imp 3299 44
all 3300
imp 3301 44
imp 3302 44
all 3303
imp 3304 44
imp 3305 44
all 3306
imp 3307 44
imp 3308 44
all 3309
imp 3310 44
imp 209 3311
imp 193 3312
imp 493 3313
all 3314
all 3315
all 3316
imp 3317 44
imp 699 3318
imp 3319 44
imp 3320 44
imp 146 3321
imp 3322 44
imp 3323 44
all 3324
imp 3325 44
imp 3326 44
all 3327
imp 3328 44
s 494
* 3330 5
s 3331
= 160 3332
imp 3333 44
all 3334
imp 3335 44
* 1 3332
+ 3337 158
= 17 3338
imp 3339 44
all 3340
imp 3341 44
imp 3342 44
imp 3336 3343
imp 3344 44
= 174 1008
imp 3346 44
all 3347
imp 3348 44
imp 3349 3313
all 3350
all 3351
all 3352
imp 3353 44
imp 3345 3354
imp 3355 44
imp 3356 44
imp 146 3357
imp 3358 44
imp 3359 44
all 3360
imp 3361 44
imp 3362 44
all 3363
imp 3364 44
imp 3365 975
imp 3329 3366
imp 3247 3367
all 3368
all 3369
all 3370
all 3371
all 3372
all 3373
all 3374
all 3375
spec 3376 597 1233
spec 3243 472 3377
spec 3098 380 3378
spec 2946 210 3379
spec 2796 222 3380
spec 2637 62 3381
spec 2487 17 3382
spec 2334 5 3383
spec 2187 1 3384
mp 2092 3385 1233
mp 2086 3386 1233
mp 1407 3387 1233
mp 2006 2041 3388
s 18
+ 3390 1
= 3391 149
imp 3392 44
all 3393
imp 3394 44
= 19 3390
imp 3396 44
all 3397
imp 3398 44
s 223
= 2014 3400
imp 3401 44
all 3402
imp 3403 44
+ 3400 1
= 3405 5
imp 3406 44
all 3407
imp 3408 44
imp 3409 2018
imp 3404 3410
+ 153 1
= 3412 17
imp 3413 44
all 3414
imp 3415 44
= 3412 5
imp 3417 44
all 3418
imp 3419 44
imp 58 3420
imp 3416 3421
all 3422
spec 75 8 1233
spec 3423 9 3424
spec 3411 215 3425
spec 52 8 1233
mp 3399 3426 3427
s 1287
* 3429 5
s 3430
= 687 3431
imp 3432 44
all 3433
imp 3434 44
* 1 3431
+ 3436 685
= 17 3437
imp 3438 44
all 3439
imp 3440 44
imp 3441 44
imp 3435 3442
imp 3443 44
= 174 2441
imp 3445 44
all 3446
imp 3447 44
imp 3448 1391
all 3449
all 3450
all 3451
imp 3452 44
imp 3444 3453
imp 3454 44
imp 3455 44
imp 146 3456
imp 3457 44
imp 3458 44
all 3459
imp 3460 44
imp 3461 44
all 3462
imp 3463 44
+ 120 242
s 3465
+ 3466 1
= 3467 240
imp 3468 44
all 3469
imp 3470 44
* 242 242
* 1286 1286
+ 3472 3473
* 1108 1108
* 489 489
+ 3475 3476
* 240 3477
* 489 1108
* 1108 489
+ 3479 3480
* 236 3481
+ 3478 3482
+ 3474 3483
+ 3484 0
* 1286 242
* 242 1286
+ 3486 3487
* 236 3477
* 240 3481
+ 3489 3490
+ 3488 3491
+ 3492 120
= 3485 3493
= 3480 0
= 3487 0
* 236 240
= 3497 0
* 234 236
= 3499 0
* 240 242
= 3501 0
* 1286 1108
= 3503 0
* 240 240
+ 3505 3472
+ 3473 3475
* 236 3507
* 1108 1286
+ 3509 3503
* 234 3510
+ 3508 3511
+ 3506 3512
+ 3513 0
* 242 240
+ 3515 3501
* 234 3507
* 236 3510
+ 3517 3518
+ 3516 3519
+ 3520 120
= 3514 3521
+ 120 240
s 3523
+ 3524 1
= 3525 236
imp 3526 44
all 3527
imp 3528 44
s 220
+ 3530 1
= 3531 2147
imp 3532 44
all 3533
imp 3534 44
+ 2152 220
= 17 3536
imp 3537 44
all 3538
imp 3539 44
imp 3540 44
imp 3535 3541
imp 3542 44
imp 3543 2169
imp 3544 44
imp 3545 44
imp 146 3546
imp 3547 44
imp 3548 44
all 3549
imp 3550 44
imp 3551 44
all 3552
imp 3553 44
* 2007 2007
+ 3555 472
+ 210 62
* 3557 3557
+ 3558 210
+ 3556 3559
* 3560 3560
+ 3561 3556
s 3562
+ 3563 1
s 2145
* 3565 5
s 3566
= 3564 3567
imp 3568 44
all 3569
imp 3570 44
* 1 3567
+ 3572 3562
= 17 3573
imp 3574 44
all 3575
imp 3576 44
imp 3577 44
imp 3571 3578
imp 3579 44
= 174 2590
imp 3581 44
all 3582
imp 3583 44
imp 3584 1488
all 3585
all 3586
all 3587
imp 3588 44
imp 3580 3589
imp 3590 44
imp 3591 44
imp 146 3592
imp 3593 44
imp 3594 44
all 3595
imp 3596 44
imp 3597 44
all 3598
imp 3599 44
+ 211 5
= 3405 3601
imp 3602 44
all 3603
imp 3604 44
imp 3600 3605
imp 3554 3606
imp 2339 3607
imp 3529 3608
imp 3522 3609
imp 3504 3610
imp 3502 3611
imp 3500 3612
* 246 234
= 3614 0
* 236 236
+ 3616 3505
* 234 3474
* 246 3488
+ 3618 3619
+ 3617 3620
+ 3621 0
* 240 236
+ 3623 3497
* 246 3474
* 234 3488
+ 3625 3626
+ 3624 3627
+ 3628 120
= 3622 3629
+ 120 236
s 3631
+ 3632 1
= 3633 234
imp 3634 44
all 3635
imp 3636 44
+ 682 151
* 3638 3638
+ 3639 682
s 3640
+ 3641 1
= 3642 2293
imp 3643 44
all 3644
imp 3645 44
+ 2298 3640
= 17 3647
imp 3648 44
all 3649
imp 3650 44
imp 3651 44
imp 3646 3652
imp 3653 44
imp 3654 2315
imp 3655 44
imp 3656 44
imp 146 3657
imp 3658 44
imp 3659 44
all 3660
imp 3661 44
imp 3662 44
all 3663
imp 3664 44
+ 2046 155
* 3666 3666
+ 3667 2046
s 3668
+ 3669 1
s 2291
* 3671 5
s 3672
= 3670 3673
imp 3674 44
all 3675
imp 3676 44
* 1 3673
+ 3678 3668
= 17 3679
imp 3680 44
all 3681
imp 3682 44
imp 3683 44
imp 3677 3684
imp 3685 44
= 174 2747
imp 3687 44
all 3688
imp 3689 44
imp 3690 2269
all 3691
all 3692
all 3693
imp 3694 44
imp 3686 3695
imp 3696 44
imp 3697 44
imp 146 3698
imp 3699 44
imp 3700 44
all 3701
imp 3702 44
imp 3703 44
all 3704
imp 3705 44
s 153
+ 3707 1
= 3708 18
imp 3709 44
all 3710
imp 3711 44
imp 3706 3712
imp 3665 3713
imp 2492 3714
imp 3637 3715
imp 3630 3716
imp 3496 3717
imp 3498 3718
imp 3615 3719
all 3720
* 239 246
= 3722 0
* 234 234
+ 3724 3616
* 246 3506
* 239 3516
+ 3726 3727
+ 3725 3728
+ 3729 0
* 236 234
+ 3731 3499
* 239 3506
* 246 3516
+ 3733 3734
+ 3732 3735
+ 3736 120
= 3730 3737
+ 120 234
s 3739
+ 3740 1
= 3741 246
imp 3742 44
all 3743
imp 3744 44
* 1986 1986
+ 3746 210
+ 3747 214
* 3748 3748
+ 3749 3747
s 3750
+ 3751 1
= 3752 2443
imp 3753 44
all 3754
imp 3755 44
+ 2448 3750
= 17 3757
imp 3758 44
all 3759
imp 3760 44
imp 3761 44
imp 3756 3762
imp 3763 44
imp 3764 2465
imp 3765 44
imp 3766 44
imp 146 3767
imp 3768 44
imp 3769 44
all 3770
imp 3771 44
imp 3772 44
all 3773
imp 3774 44
+ 605 148
* 3776 3776
+ 3777 605
+ 3778 155
* 3779 3779
+ 3780 3778
s 3781
+ 3782 1
s 2441
* 3784 5
s 3785
= 3783 3786
imp 3787 44
all 3788
imp 3789 44
* 1 3786
+ 3791 3781
= 17 3792
imp 3793 44
all 3794
imp 3795 44
imp 3796 44
imp 3790 3797
imp 3798 44
= 174 2903
imp 3800 44
all 3801
imp 3802 44
imp 3803 2416
all 3804
all 3805
all 3806
imp 3807 44
imp 3799 3808
imp 3809 44
imp 3810 44
imp 146 3811
imp 3812 44
imp 3813 44
all 3814
imp 3815 44
imp 3816 44
all 3817
imp 3818 44
s 215
+ 3820 1
= 3821 18
imp 3822 44
all 3823
imp 3824 44
imp 3819 3825
imp 3775 3826
imp 2642 3827
imp 3745 3828
imp 3738 3829
imp 3502 3830
imp 3500 3831
imp 3723 3832
all 3833
all 3834
* 388 239
= 3836 0
* 246 246
+ 3838 3724
* 239 3617
* 388 3624
+ 3840 3841
+ 3839 3842
+ 3843 0
* 234 246
+ 3845 3614
* 388 3617
* 239 3624
+ 3847 3848
+ 3846 3849
+ 3850 120
= 3844 3851
+ 120 246
s 3853
+ 3854 1
= 3855 239
imp 3856 44
all 3857
imp 3858 44
= 687 2592
imp 3860 44
all 3861
imp 3862 44
+ 2597 685
= 17 3864
imp 3865 44
all 3866
imp 3867 44
imp 3868 44
imp 3863 3869
imp 3870 44
imp 3871 2614
imp 3872 44
imp 3873 44
imp 146 3874
imp 3875 44
imp 3876 44
all 3877
imp 3878 44
imp 3879 44
all 3880
imp 3881 44
s 2590
* 3883 5
s 3884
= 160 3885
imp 3886 44
all 3887
imp 3888 44
* 1 3885
+ 3890 158
= 17 3891
imp 3892 44
all 3893
imp 3894 44
imp 3895 44
imp 3889 3896
imp 3897 44
= 174 3054
imp 3899 44
all 3900
imp 3901 44
imp 3902 2573
all 3903
all 3904
all 3905
imp 3906 44
imp 3898 3907
imp 3908 44
imp 3909 44
imp 146 3910
imp 3911 44
imp 3912 44
all 3913
imp 3914 44
imp 3915 44
all 3916
imp 3917 44
imp 3918 975
imp 3882 3919
imp 2801 3920
imp 3859 3921
imp 3852 3922
imp 3498 3923
imp 3615 3924
imp 3837 3925
all 3926
all 3927
all 3928
* 496 388
= 3930 0
* 239 239
+ 3932 3838
* 388 3725
* 496 3732
+ 3934 3935
+ 3933 3936
+ 3937 0
* 246 239
+ 3939 3722
* 496 3725
* 388 3732
+ 3941 3942
+ 3940 3943
+ 3944 120
= 3938 3945
+ 120 239
s 3947
+ 3948 1
= 3949 388
imp 3950 44
all 3951
imp 3952 44
+ 210 211
* 3954 3954
+ 3955 210
+ 3556 3956
* 3957 3957
+ 3958 3556
s 3959
+ 3960 1
= 3961 2749
imp 3962 44
all 3963
imp 3964 44
+ 2754 3959
= 17 3966
imp 3967 44
all 3968
imp 3969 44
imp 3970 44
imp 3965 3971
imp 3972 44
imp 3973 2771
imp 3974 44
imp 3975 44
imp 146 3976
imp 3977 44
imp 3978 44
all 3979
imp 3980 44
imp 3981 44
all 3982
imp 3983 44
s 2747
* 3985 5
s 3986
= 160 3987
imp 3988 44
all 3989
imp 3990 44
* 1 3987
+ 3992 158
= 17 3993
imp 3994 44
all 3995
imp 3996 44
imp 3997 44
imp 3991 3998
imp 3999 44
= 174 3198
imp 4001 44
all 4002
imp 4003 44
imp 4004 2730
all 4005
all 4006
all 4007
imp 4008 44
imp 4000 4009
imp 4010 44
imp 4011 44
imp 146 4012
imp 4013 44
imp 4014 44
all 4015
imp 4016 44
imp 4017 44
all 4018
imp 4019 44
+ 211 148
s 4021
+ 4022 1
= 4023 18
imp 4024 44
all 4025
imp 4026 44
imp 4020 4027
imp 3984 4028
imp 2951 4029
imp 3953 4030
imp 3946 4031
imp 3500 4032
imp 3723 4033
imp 3931 4034
all 4035
all 4036
all 4037
all 4038
* 494 496
= 4040 0
* 388 388
+ 4042 3932
* 496 3839
* 494 3846
+ 4044 4045
+ 4043 4046
+ 4047 0
* 239 388
+ 4049 3836
* 494 3839
* 496 3846
+ 4051 4052
+ 4050 4053
+ 4054 120
= 4048 4055
+ 120 388
s 4057
+ 4058 1
= 4059 496
imp 4060 44
all 4061
imp 4062 44
+ 2046 682
* 4064 4064
+ 4065 2046
s 4066
+ 4067 1
= 4068 2905
imp 4069 44
all 4070
imp 4071 44
+ 2910 4066
= 17 4073
imp 4074 44
all 4075
imp 4076 44
imp 4077 44
imp 4072 4078
imp 4079 44
imp 4080 2927
imp 4081 44
imp 4082 44
imp 146 4083
imp 4084 44
imp 4085 44
all 4086
imp 4087 44
imp 4088 44
all 4089
imp 4090 44
s 2903
* 4092 5
s 4093
= 160 4094
imp 4095 44
all 4096
imp 4097 44
* 1 4094
+ 4099 158
= 17 4100
imp 4101 44
all 4102
imp 4103 44
imp 4104 44
imp 4098 4105
imp 4106 44
= 174 3330
imp 4108 44
all 4109
imp 4110 44
imp 4111 2886
all 4112
all 4113
all 4114
imp 4115 44
imp 4107 4116
imp 4117 44
imp 4118 44
imp 146 4119
imp 4120 44
imp 4121 44
all 4122
imp 4123 44
imp 4124 44
all 4125
imp 4126 44
imp 4127 975
imp 4091 4128
imp 3103 4129
imp 4063 4130
imp 4056 4131
imp 3615 4132
imp 3837 4133
imp 4041 4134
all 4135
all 4136
all 4137
all 4138
all 4139
* 504 494
= 4141 0
* 496 496
+ 4143 4042
* 494 3933
* 504 3940
+ 4145 4146
+ 4144 4147
+ 4148 0
* 388 496
+ 4150 3930
* 504 3933
* 494 3940
+ 4152 4153
+ 4151 4154
+ 4155 120
= 4149 4156
+ 120 496
s 4158
+ 4159 1
= 4160 494
imp 4161 44
all 4162
imp 4163 44
+ 2903 1
= 4165 388
imp 4166 44
all 4167
imp 4168 44
+ 605 210
* 4170 4170
+ 4171 605
+ 4172 682
* 4173 4173
+ 4174 4172
s 4175
+ 4176 1
= 4177 3056
imp 4178 44
all 4179
imp 4180 44
+ 3061 4175
= 17 4182
imp 4183 44
all 4184
imp 4185 44
imp 4186 44
imp 4181 4187
imp 4188 44
imp 4189 3078
imp 4190 44
imp 4191 44
imp 146 4192
imp 4193 44
imp 4194 44
all 4195
imp 4196 44
imp 4197 44
all 4198
imp 4199 44
s 3054
* 4201 5
s 4202
= 160 4203
imp 4204 44
all 4205
imp 4206 44
* 1 4203
+ 4208 158
= 17 4209
imp 4210 44
all 4211
imp 4212 44
imp 4213 44
imp 4207 4214
imp 4215 44
s 504
= 174 4217
imp 4218 44
all 4219
imp 4220 44
imp 4221 3037
all 4222
all 4223
all 4224
imp 4225 44
imp 4216 4226
imp 4227 44
imp 4228 44
imp 146 4229
imp 4230 44
imp 4231 44
all 4232
imp 4233 44
imp 4234 44
all 4235
imp 4236 44
imp 4237 975
imp 4200 4238
imp 4169 4239
imp 4164 4240
imp 4157 4241
imp 3723 4242
imp 3931 4243
imp 4142 4244
all 4245
all 4246
all 4247
all 4248
all 4249
all 4250
* 499 504
= 4252 0
* 494 494
+ 4254 4143
* 504 4043
* 499 4050
+ 4256 4257
+ 4255 4258
+ 4259 0
* 496 494
+ 4261 4040
* 499 4043
* 504 4050
+ 4263 4264
+ 4262 4265
+ 4266 120
= 4260 4267
+ 120 494
s 4269
+ 4270 1
= 4271 504
imp 4272 44
all 4273
imp 4274 44
+ 3054 1
= 4276 496
imp 4277 44
all 4278
imp 4279 44
= 687 3200
imp 4281 44
all 4282
imp 4283 44
+ 3205 685
= 17 4285
imp 4286 44
all 4287
imp 4288 44
imp 4289 44
imp 4284 4290
imp 4291 44
imp 4292 3222
imp 4293 44
imp 4294 44
imp 146 4295
imp 4296 44
imp 4297 44
all 4298
imp 4299 44
imp 4300 44
all 4301
imp 4302 44
s 3198
* 4304 5
s 4305
= 160 4306
imp 4307 44
all 4308
imp 4309 44
* 1 4306
+ 4311 158
= 17 4312
imp 4313 44
all 4314
imp 4315 44
imp 4316 44
imp 4310 4317
imp 4318 44
s 499
= 174 4320
imp 4321 44
all 4322
imp 4323 44
imp 4324 3181
all 4325
all 4326
all 4327
imp 4328 44
imp 4319 4329
imp 4330 44
imp 4331 44
imp 146 4332
imp 4333 44
imp 4334 44
all 4335
imp 4336 44
imp 4337 44
all 4338
imp 4339 44
imp 4340 975
imp 4303 4341
imp 4280 4342
imp 4275 4343
imp 4268 4344
imp 3837 4345
imp 4041 4346
imp 4253 4347
all 4348
all 4349
all 4350
all 4351
all 4352
all 4353
all 4354
* 1008 499
= 4356 0
* 504 504
+ 4358 4254
* 499 4144
* 1008 4151
+ 4360 4361
+ 4359 4362
+ 4363 0
* 494 504
+ 4365 4141
* 1008 4144
* 499 4151
+ 4367 4368
+ 4366 4369
+ 4370 120
= 4364 4371
+ 120 504
s 4373
+ 4374 1
= 4375 499
imp 4376 44
all 4377
imp 4378 44
+ 3198 1
= 4380 494
imp 4381 44
all 4382
imp 4383 44
imp 780 3313
all 4385
all 4386
all 4387
imp 4388 44
imp 775 4389
imp 4390 44
imp 4391 44
imp 146 4392
imp 4393 44
imp 4394 44
all 4395
imp 4396 44
imp 4397 44
all 4398
imp 4399 44
imp 4400 975
imp 3329 4401
imp 4384 4402
imp 4379 4403
imp 4372 4404
imp 3931 4405
imp 4142 4406
imp 4357 4407
all 4408
all 4409
all 4410
all 4411
all 4412
all 4413
all 4414
all 4415
* 1309 1008
= 4417 0
* 494 210
= 4419 0
* 499 499
+ 4421 4358
+ 4254 941
* 1008 4423
* 210 494
+ 4425 4419
* 1309 4426
+ 4424 4427
+ 4422 4428
+ 4429 0
* 504 499
+ 4431 4252
* 1309 4423
* 1008 4426
+ 4433 4434
+ 4432 4435
+ 4436 120
= 4430 4437
+ 120 499
s 4439
+ 4440 1
= 4441 1008
imp 4442 44
all 4443
imp 4444 44
= 965 504
imp 4446 44
all 4447
imp 4448 44
* 211 3118
+ 4450 3256
v n42
+ 3132 501
* 4452 4453
+ 3136 506
* 3250 4455
+ 4454 4456
+ 4451 4457
+ 4458 17
* 147 3118
+ 4460 3248
* 3250 4453
* 4452 4455
+ 4462 4463
+ 4461 4464
+ 4465 62
= 4459 4466
+ 3116 522
* 148 3118
+ 4469 3268
+ 4468 4470
+ 4471 1
+ 3124 530
* 152 3118
+ 4474 3264
+ 4473 4475
+ 4476 5
= 4472 4477
imp 4478 44
imp 264 4479
imp 4480 44
imp 4481 44
imp 4467 4482
imp 4483 44
imp 4484 44
imp 233 4485
imp 4486 44
imp 4487 44
imp 231 4488
imp 4489 44
imp 4490 44
imp 221 4491
imp 4492 44
imp 4493 44
all 4494
imp 4495 44
imp 4496 44
all 4497
imp 4498 44
imp 4499 44
all 4500
imp 4501 44
imp 4502 44
all 4503
imp 4504 44
imp 4505 44
all 4506
imp 4507 44
imp 4508 44
all 4509
imp 4510 44
imp 4511 44
all 4512
imp 4513 44
imp 4514 44
all 4515
imp 4516 44
imp 209 4517
imp 193 4518
imp 493 4519
all 4520
all 4521
all 4522
imp 4523 44
imp 699 4524
imp 4525 44
imp 4526 44
imp 146 4527
imp 4528 44
imp 4529 44
all 4530
imp 4531 44
imp 4532 44
all 4533
imp 4534 44
imp 780 4519
all 4536
all 4537
all 4538
imp 4539 44
imp 775 4540
imp 4541 44
imp 4542 44
imp 146 4543
imp 4544 44
imp 4545 44
all 4546
imp 4547 44
imp 4548 44
all 4549
imp 4550 44
imp 4551 975
imp 4535 4552
imp 4449 4553
imp 4445 4554
imp 4438 4555
imp 4420 4556
imp 4253 4557
imp 4418 4558
all 4559
all 4560
all 4561
all 4562
all 4563
all 4564
all 4565
all 4566
all 4567
* 1307 1309
= 4569 0
* 1008 1008
+ 4571 4421
* 1309 942
* 1307 945
+ 4573 4574
+ 4572 4575
+ 4576 0
* 499 1008
+ 4578 4356
* 1307 942
* 1309 945
+ 4580 4581
+ 4579 4582
+ 4583 120
= 4577 4584
+ 120 1008
s 4586
+ 4587 1
= 4588 1309
imp 4589 44
all 4590
imp 4591 44
* 211 3250
+ 4593 4460
v n43
* 4595 502
* 4452 507
+ 4596 4597
+ 4594 4598
+ 4599 17
* 147 3250
+ 4601 4450
* 4452 502
* 4595 507
+ 4603 4604
+ 4602 4605
+ 4606 62
= 4600 4607
* 148 3250
+ 4609 4474
+ 523 4610
+ 4611 1
* 152 3250
+ 4613 4469
+ 531 4614
+ 4615 5
= 4612 4616
imp 4617 44
imp 264 4618
imp 4619 44
imp 4620 44
imp 4608 4621
imp 4622 44
imp 4623 44
imp 233 4624
imp 4625 44
imp 4626 44
imp 231 4627
imp 4628 44
imp 4629 44
imp 221 4630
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
imp 209 4656
imp 193 4657
imp 493 4658
all 4659
all 4660
all 4661
imp 4662 44
imp 699 4663
imp 4664 44
imp 4665 44
imp 146 4666
imp 4667 44
imp 4668 44
all 4669
imp 4670 44
imp 4671 44
all 4672
imp 4673 44
imp 780 4658
all 4675
all 4676
all 4677
imp 4678 44
imp 775 4679
imp 4680 44
imp 4681 44
imp 146 4682
imp 4683 44
imp 4684 44
all 4685
imp 4686 44
imp 4687 44
all 4688
imp 4689 44
imp 4690 975
imp 4674 4691
imp 969 4692
imp 4592 4693
imp 4585 4694
imp 936 4695
imp 4357 4696
imp 4570 4697
all 4698
all 4699
all 4700
all 4701
all 4702
all 4703
all 4704
all 4705
all 4706
all 4707
* 1317 1307
= 4709 0
* 1309 472
= 4711 0
* 1309 1309
+ 4713 938
* 1317 945
+ 4580 4715
+ 4714 4716
+ 4717 0
* 472 1309
+ 4719 4711
* 1317 942
+ 4721 4574
+ 4720 4722
+ 4723 120
= 4718 4724
= 960 1307
imp 4726 44
all 4727
imp 4728 44
* 211 4452
+ 4730 497
v n44
* 4732 502
+ 4733 4604
+ 4731 4734
+ 4735 17
* 147 4452
+ 4737 513
* 4732 507
+ 4596 4739
+ 4738 4740
+ 4741 62
= 4736 4742
* 148 4452
+ 4744 525
+ 523 4745
+ 4746 1
* 152 4452
+ 4748 533
+ 531 4749
+ 4750 5
= 4747 4751
imp 4752 44
imp 264 4753
imp 4754 44
imp 4755 44
imp 4743 4756
imp 4757 44
imp 4758 44
imp 233 4759
imp 4760 44
imp 4761 44
imp 231 4762
imp 4763 44
imp 4764 44
imp 221 4765
imp 4766 44
imp 4767 44
all 4768
imp 4769 44
imp 4770 44
all 4771
imp 4772 44
imp 4773 44
all 4774
imp 4775 44
imp 4776 44
all 4777
imp 4778 44
imp 4779 44
all 4780
imp 4781 44
imp 4782 44
all 4783
imp 4784 44
imp 4785 44
all 4786
imp 4787 44
imp 4788 44
all 4789
imp 4790 44
imp 209 4791
imp 193 4792
imp 493 4793
all 4794
all 4795
all 4796
imp 4797 44
imp 699 4798
imp 4799 44
imp 4800 44
imp 146 4801
imp 4802 44
imp 4803 44
all 4804
imp 4805 44
imp 4806 44
all 4807
imp 4808 44
imp 780 4793
all 4810
all 4811
all 4812
imp 4813 44
imp 775 4814
imp 4815 44
imp 4816 44
imp 146 4817
imp 4818 44
imp 4819 44
all 4820
imp 4821 44
imp 4822 44
all 4823
imp 4824 44
imp 4825 975
imp 4809 4826
imp 969 4827
imp 4729 4828
imp 4725 4829
imp 936 4830
imp 4712 4831
imp 4710 4832
all 4833
all 4834
all 4835
all 4836
all 4837
all 4838
all 4839
all 4840
all 4841
all 4842
all 4843
* 1312 1317
= 4845 0
* 1312 945
+ 4721 4847
+ 939 4848
+ 4849 0
* 1312 942
+ 4851 4715
+ 951 4852
+ 4853 120
= 4850 4854
v n45
* 4856 502
+ 4857 4739
+ 498 4858
+ 4859 17
* 4856 507
+ 4733 4861
+ 514 4862
+ 4863 62
= 4860 4864
imp 4865 541
imp 4866 44
imp 4867 44
imp 233 4868
imp 4869 44
imp 4870 44
imp 231 4871
imp 4872 44
imp 4873 44
imp 221 4874
imp 4875 44
imp 4876 44
all 4877
imp 4878 44
imp 4879 44
all 4880
imp 4881 44
imp 4882 44
all 4883
imp 4884 44
imp 4885 44
all 4886
imp 4887 44
imp 4888 44
all 4889
imp 4890 44
imp 4891 44
all 4892
imp 4893 44
imp 4894 44
all 4895
imp 4896 44
imp 4897 44
all 4898
imp 4899 44
imp 209 4900
imp 193 4901
imp 493 4902
all 4903
all 4904
all 4905
imp 4906 44
imp 699 4907
imp 4908 44
imp 4909 44
imp 146 4910
imp 4911 44
imp 4912 44
all 4913
imp 4914 44
imp 4915 44
all 4916
imp 4917 44
imp 780 4902
all 4919
all 4920
all 4921
imp 4922 44
imp 775 4923
imp 4924 44
imp 4925 44
imp 146 4926
imp 4927 44
imp 4928 44
all 4929
imp 4930 44
imp 4931 44
all 4932
imp 4933 44
imp 4934 975
imp 4918 4935
imp 969 4936
imp 964 4937
imp 4855 4938
imp 936 4939
imp 934 4940
imp 4846 4941
all 4942
all 4943
all 4944
all 4945
all 4946
all 4947
all 4948
all 4949
all 4950
all 4951
all 4952
all 4953
* 1421 605
= 4955 0
* 1421 945
+ 943 4957
+ 939 4958
+ 4959 0
* 1421 942
+ 4961 953
+ 951 4962
+ 4963 120
= 4960 4964
v n46
* 4966 502
+ 4967 508
+ 498 4968
+ 4969 17
* 4966 507
+ 515 4971
+ 514 4972
+ 4973 62
= 4970 4974
imp 4975 541
imp 4976 44
imp 4977 44
imp 233 4978
imp 4979 44
imp 4980 44
imp 231 4981
imp 4982 44
imp 4983 44
imp 221 4984
imp 4985 44
imp 4986 44
all 4987
imp 4988 44
imp 4989 44
all 4990
imp 4991 44
imp 4992 44
all 4993
imp 4994 44
imp 4995 44
all 4996
imp 4997 44
imp 4998 44
all 4999
imp 5000 44
imp 5001 44
all 5002
imp 5003 44
imp 5004 44
all 5005
imp 5006 44
imp 5007 44
all 5008
imp 5009 44
imp 209 5010
imp 193 5011
imp 493 5012
all 5013
all 5014
all 5015
imp 5016 44
imp 699 5017
imp 5018 44
imp 5019 44
imp 146 5020
imp 5021 44
imp 5022 44
all 5023
imp 5024 44
imp 5025 44
all 5026
imp 5027 44
imp 780 5012
all 5029
all 5030
all 5031
imp 5032 44
imp 775 5033
imp 5034 44
imp 5035 44
imp 146 5036
imp 5037 44
imp 5038 44
all 5039
imp 5040 44
imp 5041 44
all 5042
imp 5043 44
imp 5044 975
imp 5028 5045
imp 969 5046
imp 964 5047
imp 4965 5048
imp 936 5049
imp 934 5050
imp 4956 5051
all 5052
all 5053
all 5054
all 5055
all 5056
all 5057
all 5058
all 5059
all 5060
all 5061
all 5062
all 5063
all 5064
mp 998 1233 1233
spec 997 236 5066
spec 5065 240 5067
spec 4954 242 5068
spec 4844 1286 5069
spec 4708 1108 5070
spec 4568 489 5071
spec 4416 605 5072
spec 4355 62 5073
spec 4251 17 5074
spec 4140 5 5075
spec 4039 1 5076
spec 3929 211 5077
spec 3835 147 5078
spec 3721 148 5079
spec 3613 152 5080
mp 3498 5081 1233
mp 3496 5082 1233
mp 3495 5083 1233
mp 3494 5084 1233
mp 3471 5085 1233
mp 2192 5086 1233
mp 1407 5087 1233
mp 3464 5088 1233
mp 3395 3428 5089
mp 2002 3389 5090
mp 1998 1233 5091
intro 5092
gen 5093
mp 1409 1233 5094
intro 5095
dne 5096
mp 1992 1233 5097
intro 5098
gen 5099
mp 1412 1233 5100
intro 5101
dne 5102
mp 1985 1233 5103
intro 5104
gen 5105
mp 1415 1233 5106
intro 5107
dne 5108
mp 1979 1233 5109
intro 5110
gen 5111
mp 1418 1973 5112
intro 5113
dne 5114
intro 5115
+ 210 1
= 5117 380
imp 5118 44
all 5119
imp 5120 44
+ 380 1
= 5122 5
imp 5123 44
all 5124
imp 5125 44
= 210 1
imp 5127 44
imp 5128 1246
imp 5126 5129
spec 111 222 1233
spec 5130 210 5131
= 965 6
imp 5133 44
all 5134
imp 5135 44
imp 5136 5126
spec 118 222 1233
spec 5137 210 5138
mp 1144 5139 1233
mp 5121 5132 5140
mp 1285 5141 1233
mp 1005 5116 5142
mp 975 1233 5143
intro 5144
= 687 1094
imp 5146 44
all 5147
imp 5148 44
+ 1099 685
= 17 5150
imp 5151 44
all 5152
imp 5153 44
imp 5154 44
imp 5149 5155
imp 5156 44
imp 5157 1117
imp 5158 44
imp 5159 44
imp 146 5160
imp 5161 44
imp 5162 44
all 5163
imp 5164 44
imp 5165 44
all 5166
imp 5167 44
= 1249 597
imp 5169 44
all 5170
imp 5171 44
+ 120 605
s 5173
+ 5174 1
= 5175 489
imp 5176 44
all 5177
imp 5178 44
* 605 605
+ 5180 937
+ 938 940
* 489 5182
* 380 472
* 472 380
+ 5184 5185
* 1108 5186
+ 5183 5187
+ 5181 5188
+ 5189 0
* 597 605
* 605 597
+ 5191 5192
* 1108 5182
* 489 5186
+ 5194 5195
+ 5193 5196
+ 5197 120
= 5190 5198
= 5185 0
= 5192 0
+ 3476 5180
* 1108 939
* 1286 951
+ 5203 5204
+ 5202 5205
+ 5206 0
* 605 489
+ 5208 931
* 1286 939
* 1108 951
+ 5210 5211
+ 5209 5212
+ 5213 120
= 5207 5214
+ 120 489
s 5216
+ 5217 1
= 5218 1108
imp 5219 44
all 5220
imp 5221 44
+ 1092 1
= 5223 605
imp 5224 44
all 5225
imp 5226 44
+ 3556 3747
* 5228 5228
+ 5229 3556
s 5230
+ 5231 1
* 2087 5
s 5233
= 5232 5234
imp 5235 44
all 5236
imp 5237 44
* 1 5234
+ 5239 5230
= 17 5240
imp 5241 44
all 5242
imp 5243 44
imp 5244 44
imp 5238 5245
imp 5246 44
= 174 1286
imp 5248 44
all 5249
imp 5250 44
+ 1343 1016
* 1309 526
* 1008 534
+ 5253 5254
+ 5252 5255
+ 5256 17
+ 1335 1006
* 1008 526
* 1309 534
+ 5259 5260
+ 5258 5261
+ 5262 62
= 5257 5263
+ 1319 1030
+ 498 5265
+ 5266 1
+ 1314 1025
+ 514 5268
+ 5269 5
= 5267 5270
imp 5271 44
imp 264 5272
imp 5273 44
imp 5274 44
imp 5264 5275
imp 5276 44
imp 5277 44
imp 233 5278
imp 5279 44
imp 5280 44
imp 231 5281
imp 5282 44
imp 5283 44
imp 221 5284
imp 5285 44
imp 5286 44
all 5287
imp 5288 44
imp 5289 44
all 5290
imp 5291 44
imp 5292 44
all 5293
imp 5294 44
imp 5295 44
all 5296
imp 5297 44
imp 5298 44
all 5299
imp 5300 44
imp 5301 44
all 5302
imp 5303 44
imp 5304 44
all 5305
imp 5306 44
imp 5307 44
all 5308
imp 5309 44
imp 209 5310
imp 193 5311
imp 5251 5312
all 5313
all 5314
all 5315
imp 5316 44
imp 5247 5317
imp 5318 44
imp 5319 44
imp 146 5320
imp 5321 44
imp 5322 44
all 5323
imp 5324 44
imp 5325 44
all 5326
imp 5327 44
s 2087
* 5329 5
s 5330
= 2144 5331
imp 5332 44
all 5333
imp 5334 44
* 1 5331
+ 5336 2142
= 17 5337
imp 5338 44
all 5339
imp 5340 44
imp 5341 44
imp 5335 5342
imp 5343 44
= 174 1287
imp 5345 44
all 5346
imp 5347 44
imp 5348 5312
all 5349
all 5350
all 5351
imp 5352 44
imp 5344 5353
imp 5354 44
imp 5355 44
imp 146 5356
imp 5357 44
imp 5358 44
all 5359
imp 5360 44
imp 5361 44
all 5362
imp 5363 44
= 1975 77
imp 5365 44
all 5366
imp 5367 44
imp 5364 5368
imp 5328 5369
imp 5227 5370
imp 5222 5371
imp 5215 5372
imp 934 5373
imp 932 5374
imp 3504 5375
* 1286 5181
* 242 5193
+ 5377 5378
+ 3477 5379
+ 5380 0
* 242 5181
* 1286 5193
+ 5382 5383
+ 3481 5384
+ 5385 120
= 5381 5386
+ 120 1108
s 5388
+ 5389 1
= 5390 1286
imp 5391 44
all 5392
imp 5393 44
+ 2046 679
* 5395 5395
+ 5396 2046
s 5397
+ 5398 1
* 776 5
s 5400
= 5399 5401
imp 5402 44
all 5403
imp 5404 44
* 1 5401
+ 5406 5397
= 17 5407
imp 5408 44
all 5409
imp 5410 44
imp 5411 44
imp 5405 5412
imp 5413 44
= 174 242
imp 5415 44
all 5416
imp 5417 44
* 1307 1026
* 1309 1031
+ 5419 5420
+ 1336 5421
+ 5422 17
* 1309 1026
* 1307 1031
+ 5424 5425
+ 1344 5426
+ 5427 62
= 5423 5428
+ 1007 1315
+ 5430 1
+ 1017 1320
+ 5432 5
= 5431 5433
imp 5434 44
imp 264 5435
imp 5436 44
imp 5437 44
imp 5429 5438
imp 5439 44
imp 5440 44
imp 233 5441
imp 5442 44
imp 5443 44
imp 231 5444
imp 5445 44
imp 5446 44
imp 221 5447
imp 5448 44
imp 5449 44
all 5450
imp 5451 44
imp 5452 44
all 5453
imp 5454 44
imp 5455 44
all 5456
imp 5457 44
imp 5458 44
all 5459
imp 5460 44
imp 5461 44
all 5462
imp 5463 44
imp 5464 44
all 5465
imp 5466 44
imp 5467 44
all 5468
imp 5469 44
imp 5470 44
all 5471
imp 5472 44
imp 209 5473
imp 193 5474
imp 5418 5475
all 5476
all 5477
all 5478
imp 5479 44
imp 5414 5480
imp 5481 44
imp 5482 44
imp 146 5483
imp 5484 44
imp 5485 44
all 5486
imp 5487 44
imp 5488 44
all 5489
imp 5490 44
s 776
* 5492 5
s 5493
= 2290 5494
imp 5495 44
all 5496
imp 5497 44
* 1 5494
+ 5499 2288
= 17 5500
imp 5501 44
all 5502
imp 5503 44
imp 5504 44
imp 5498 5505
imp 5506 44
= 174 2145
imp 5508 44
all 5509
imp 5510 44
imp 5511 5475
all 5512
all 5513
all 5514
imp 5515 44
imp 5507 5516
imp 5517 44
imp 5518 44
imp 146 5519
imp 5520 44
imp 5521 44
all 5522
imp 5523 44
imp 5524 44
all 5525
imp 5526 44
= 1981 18
imp 5528 44
all 5529
imp 5530 44
imp 5527 5531
imp 5491 5532
imp 2092 5533
imp 5394 5534
imp 5387 5535
imp 5201 5536
imp 3495 5537
imp 3496 5538
all 5539
* 242 5202
* 240 5209
+ 5541 5542
+ 3507 5543
+ 5544 0
* 240 5202
* 242 5209
+ 5546 5547
+ 3510 5548
+ 5549 120
= 5545 5550
+ 120 1286
s 5552
+ 5553 1
= 5554 242
imp 5555 44
all 5556
imp 5557 44
+ 2103 3556
* 5559 5559
+ 5560 2103
s 5561
+ 5562 1
= 5563 2053
imp 5564 44
all 5565
imp 5566 44
+ 2058 5561
= 17 5568
imp 5569 44
all 5570
imp 5571 44
imp 5572 44
imp 5567 5573
imp 5574 44
* 1317 5265
* 1307 5268
+ 5576 5577
+ 1437 5578
+ 5579 17
* 1307 5265
* 1317 5268
+ 5581 5582
+ 1442 5583
+ 5584 62
= 5580 5585
+ 5252 1422
+ 5587 1
+ 5258 1424
+ 5589 5
= 5588 5590
imp 5591 44
imp 264 5592
imp 5593 44
imp 5594 44
imp 5586 5595
imp 5596 44
imp 5597 44
imp 233 5598
imp 5599 44
imp 5600 44
imp 231 5601
imp 5602 44
imp 5603 44
imp 221 5604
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
imp 5627 44
all 5628
imp 5629 44
imp 209 5630
imp 193 5631
imp 2070 5632
all 5633
all 5634
all 5635
imp 5636 44
imp 5575 5637
imp 5638 44
imp 5639 44
imp 146 5640
imp 5641 44
imp 5642 44
all 5643
imp 5644 44
imp 5645 44
all 5646
imp 5647 44
s 1161
* 5649 5
s 5650
= 2440 5651
imp 5652 44
all 5653
imp 5654 44
* 1 5651
+ 5656 2438
= 17 5657
imp 5658 44
all 5659
imp 5660 44
imp 5661 44
imp 5655 5662
imp 5663 44
= 174 2291
imp 5665 44
all 5666
imp 5667 44
imp 5668 5632
all 5669
all 5670
all 5671
imp 5672 44
imp 5664 5673
imp 5674 44
imp 5675 44
imp 146 5676
imp 5677 44
imp 5678 44
all 5679
imp 5680 44
imp 5681 44
all 5682
imp 5683 44
= 1988 18
imp 5685 44
all 5686
imp 5687 44
imp 5684 5688
imp 5648 5689
imp 2097 5690
imp 5558 5691
imp 5551 5692
imp 932 5693
imp 3504 5694
imp 3502 5695
all 5696
all 5697
= 2051 1289
imp 5699 44
all 5700
imp 5701 44
+ 1294 2049
= 17 5703
imp 5704 44
all 5705
imp 5706 44
imp 5707 44
imp 5702 5708
imp 5709 44
imp 5710 1396
imp 5711 44
imp 5712 44
imp 146 5713
imp 5714 44
imp 5715 44
all 5716
imp 5717 44
imp 5718 44
all 5719
imp 5720 44
= 160 3431
imp 5722 44
all 5723
imp 5724 44
+ 3436 158
= 17 5726
imp 5727 44
all 5728
imp 5729 44
imp 5730 44
imp 5725 5731
imp 5732 44
imp 5733 3453
imp 5734 44
imp 5735 44
imp 146 5736
imp 5737 44
imp 5738 44
all 5739
imp 5740 44
imp 5741 44
all 5742
imp 5743 44
imp 5744 2006
imp 5721 5745
imp 2192 5746
imp 3471 5747
imp 3494 5748
imp 3495 5749
imp 3496 5750
imp 3498 5751
all 5752
all 5753
all 5754
+ 605 211
* 5756 5756
+ 5757 605
+ 2100 5758
* 5759 5759
+ 5760 2100
s 5761
+ 5762 1
= 5763 2147
imp 5764 44
all 5765
imp 5766 44
+ 2152 5761
= 17 5768
imp 5769 44
all 5770
imp 5771 44
imp 5772 44
imp 5767 5773
imp 5774 44
imp 5775 2169
imp 5776 44
imp 5777 44
imp 146 5778
imp 5779 44
imp 5780 44
all 5781
imp 5782 44
imp 5783 44
all 5784
imp 5785 44
= 160 3567
imp 5787 44
all 5788
imp 5789 44
+ 3572 158
= 17 5791
imp 5792 44
all 5793
imp 5794 44
imp 5795 44
imp 5790 5796
imp 5797 44
imp 5798 3589
imp 5799 44
imp 5800 44
imp 146 5801
imp 5802 44
imp 5803 44
all 5804
imp 5805 44
imp 5806 44
all 5807
imp 5808 44
+ 472 148
s 5810
+ 5811 1
= 5812 18
imp 5813 44
all 5814
imp 5815 44
imp 5809 5816
imp 5786 5817
imp 2339 5818
imp 3529 5819
imp 3522 5820
imp 3504 5821
imp 3502 5822
imp 3500 5823
all 5824
all 5825
all 5826
all 5827
+ 2195 682
* 5829 5829
+ 5830 2195
s 5831
+ 5832 1
= 5833 2293
imp 5834 44
all 5835
imp 5836 44
+ 2298 5831
= 17 5838
imp 5839 44
all 5840
imp 5841 44
imp 5842 44
imp 5837 5843
imp 5844 44
imp 5845 2315
imp 5846 44
imp 5847 44
imp 146 5848
imp 5849 44
imp 5850 44
all 5851
imp 5852 44
imp 5853 44
all 5854
imp 5855 44
= 160 3673
imp 5857 44
all 5858
imp 5859 44
+ 3678 158
= 17 5861
imp 5862 44
all 5863
imp 5864 44
imp 5865 44
imp 5860 5866
imp 5867 44
imp 5868 3695
imp 5869 44
imp 5870 44
imp 146 5871
imp 5872 44
imp 5873 44
all 5874
imp 5875 44
imp 5876 44
all 5877
imp 5878 44
imp 5879 975
imp 5856 5880
imp 2492 5881
imp 3637 5882
imp 3630 5883
imp 3496 5884
imp 3498 5885
imp 3615 5886
all 5887
all 5888
all 5889
all 5890
all 5891
+ 242 210
* 5893 5893
+ 5894 242
+ 5895 682
* 5896 5896
+ 5897 5895
s 5898
+ 5899 1
= 5900 2443
imp 5901 44
all 5902
imp 5903 44
+ 2448 5898
= 17 5905
imp 5906 44
all 5907
imp 5908 44
imp 5909 44
imp 5904 5910
imp 5911 44
imp 5912 2465
imp 5913 44
imp 5914 44
imp 146 5915
imp 5916 44
imp 5917 44
all 5918
imp 5919 44
imp 5920 44
all 5921
imp 5922 44
= 160 3786
imp 5924 44
all 5925
imp 5926 44
+ 3791 158
= 17 5928
imp 5929 44
all 5930
imp 5931 44
imp 5932 44
imp 5927 5933
imp 5934 44
imp 5935 3808
imp 5936 44
imp 5937 44
imp 146 5938
imp 5939 44
imp 5940 44
all 5941
imp 5942 44
imp 5943 44
all 5944
imp 5945 44
imp 5946 975
imp 5923 5947
imp 2642 5948
imp 3745 5949
imp 3738 5950
imp 3502 5951
imp 3500 5952
imp 3723 5953
all 5954
all 5955
all 5956
all 5957
all 5958
all 5959
all 3929
all 5961
all 5962
all 5963
imp 493 2730
all 5965
all 5966
all 5967
imp 5968 44
imp 699 5969
imp 5970 44
imp 5971 44
imp 146 5972
imp 5973 44
imp 5974 44
all 5975
imp 5976 44
imp 5977 44
all 5978
imp 5979 44
imp 780 2730
all 5981
all 5982
all 5983
imp 5984 44
imp 775 5985
imp 5986 44
imp 5987 44
imp 146 5988
imp 5989 44
imp 5990 44
all 5991
imp 5992 44
imp 5993 44
all 5994
imp 5995 44
imp 5996 975
imp 5980 5997
imp 2951 5998
imp 3953 5999
imp 3946 6000
imp 3500 6001
imp 3723 6002
imp 3931 6003
all 6004
all 6005
all 6006
all 6007
all 6008
all 6009
all 6010
all 6011
* 246 210
= 6013 0
+ 3838 941
* 496 6015
* 210 246
+ 6017 6013
* 494 6018
+ 6016 6019
+ 4043 6020
+ 6021 0
* 494 6015
* 496 6018
+ 6023 6024
+ 4050 6025
+ 6026 120
= 6022 6027
= 965 239
imp 6029 44
all 6030
imp 6031 44
+ 1726 501
* 1886 6033
+ 1730 506
* 1807 6035
+ 6034 6036
+ 2823 6037
+ 6038 17
* 1807 6033
* 1886 6035
+ 6040 6041
+ 2830 6042
+ 6043 62
= 6039 6044
+ 1712 522
+ 6046 2838
+ 6047 1
+ 1719 530
+ 6049 2842
+ 6050 5
= 6048 6051
imp 6052 44
imp 264 6053
imp 6054 44
imp 6055 44
imp 6045 6056
imp 6057 44
imp 6058 44
imp 233 6059
imp 6060 44
imp 6061 44
imp 231 6062
imp 6063 44
imp 6064 44
imp 221 6065
imp 6066 44
imp 6067 44
all 6068
imp 6069 44
imp 6070 44
all 6071
imp 6072 44
imp 6073 44
all 6074
imp 6075 44
imp 6076 44
all 6077
imp 6078 44
imp 6079 44
all 6080
imp 6081 44
imp 6082 44
all 6083
imp 6084 44
imp 6085 44
all 6086
imp 6087 44
imp 6088 44
all 6089
imp 6090 44
imp 209 6091
imp 193 6092
imp 493 6093
all 6094
all 6095
all 6096
imp 6097 44
imp 699 6098
imp 6099 44
imp 6100 44
imp 146 6101
imp 6102 44
imp 6103 44
all 6104
imp 6105 44
imp 6106 44
all 6107
imp 6108 44
imp 780 6093
all 6110
all 6111
all 6112
imp 6113 44
imp 775 6114
imp 6115 44
imp 6116 44
imp 146 6117
imp 6118 44
imp 6119 44
all 6120
imp 6121 44
imp 6122 44
all 6123
imp 6124 44
imp 6125 975
imp 6109 6126
imp 6032 6127
imp 4063 6128
imp 6028 6129
imp 6014 6130
imp 3837 6131
imp 4041 6132
all 6133
all 6134
all 6135
all 6136
all 6137
all 6138
all 6139
all 6140
all 6141
* 494 942
* 504 945
+ 6143 6144
+ 4144 6145
+ 6146 0
* 504 942
* 494 945
+ 6148 6149
+ 4151 6150
+ 6151 120
= 6147 6152
* 2974 502
* 1886 507
+ 6154 6155
+ 2973 6156
+ 6157 17
* 1886 502
* 2974 507
+ 6159 6160
+ 2981 6161
+ 6162 62
= 6158 6163
+ 523 2989
+ 6165 1
+ 531 2993
+ 6167 5
= 6166 6168
imp 6169 44
imp 264 6170
imp 6171 44
imp 6172 44
imp 6164 6173
imp 6174 44
imp 6175 44
imp 233 6176
imp 6177 44
imp 6178 44
imp 231 6179
imp 6180 44
imp 6181 44
imp 221 6182
imp 6183 44
imp 6184 44
all 6185
imp 6186 44
imp 6187 44
all 6188
imp 6189 44
imp 6190 44
all 6191
imp 6192 44
imp 6193 44
all 6194
imp 6195 44
imp 6196 44
all 6197
imp 6198 44
imp 6199 44
all 6200
imp 6201 44
imp 6202 44
all 6203
imp 6204 44
imp 6205 44
all 6206
imp 6207 44
imp 209 6208
imp 193 6209
imp 493 6210
all 6211
all 6212
all 6213
imp 6214 44
imp 699 6215
imp 6216 44
imp 6217 44
imp 146 6218
imp 6219 44
imp 6220 44
all 6221
imp 6222 44
imp 6223 44
all 6224
imp 6225 44
imp 780 6210
all 6227
all 6228
all 6229
imp 6230 44
imp 775 6231
imp 6232 44
imp 6233 44
imp 146 6234
imp 6235 44
imp 6236 44
all 6237
imp 6238 44
imp 6239 44
all 6240
imp 6241 44
imp 6242 975
imp 6226 6243
imp 969 6244
imp 4164 6245
imp 6153 6246
imp 936 6247
imp 3931 6248
imp 4142 6249
all 6250
all 6251
all 6252
all 6253
all 6254
all 6255
all 6256
all 6257
all 6258
all 6259
* 494 472
= 6261 0
+ 4254 938
* 499 945
+ 6148 6264
+ 6263 6265
+ 6266 0
* 472 494
+ 6268 6261
* 499 942
+ 6270 6144
+ 6269 6271
+ 6272 120
= 6267 6273
= 960 504
imp 6275 44
all 6276
imp 6277 44
+ 3116 497
* 3118 502
+ 6280 6160
+ 6279 6281
+ 6282 17
+ 3124 513
* 3118 507
+ 6154 6285
+ 6284 6286
+ 6287 62
= 6283 6288
+ 3132 525
+ 523 6290
+ 6291 1
+ 3136 533
+ 531 6293
+ 6294 5
= 6292 6295
imp 6296 44
imp 264 6297
imp 6298 44
imp 6299 44
imp 6289 6300
imp 6301 44
imp 6302 44
imp 233 6303
imp 6304 44
imp 6305 44
imp 231 6306
imp 6307 44
imp 6308 44
imp 221 6309
imp 6310 44
imp 6311 44
all 6312
imp 6313 44
imp 6314 44
all 6315
imp 6316 44
imp 6317 44
all 6318
imp 6319 44
imp 6320 44
all 6321
imp 6322 44
imp 6323 44
all 6324
imp 6325 44
imp 6326 44
all 6327
imp 6328 44
imp 6329 44
all 6330
imp 6331 44
imp 6332 44
all 6333
imp 6334 44
imp 209 6335
imp 193 6336
imp 493 6337
all 6338
all 6339
all 6340
imp 6341 44
imp 699 6342
imp 6343 44
imp 6344 44
imp 146 6345
imp 6346 44
imp 6347 44
all 6348
imp 6349 44
imp 6350 44
all 6351
imp 6352 44
imp 780 6337
all 6354
all 6355
all 6356
imp 6357 44
imp 775 6358
imp 6359 44
imp 6360 44
imp 146 6361
imp 6362 44
imp 6363 44
all 6364
imp 6365 44
imp 6366 44
all 6367
imp 6368 44
imp 6369 975
imp 6353 6370
imp 969 6371
imp 6278 6372
imp 6274 6373
imp 936 6374
imp 6262 6375
imp 4253 6376
all 6377
all 6378
all 6379
all 6380
all 6381
all 6382
all 6383
all 6384
all 6385
all 6386
all 6387
* 1008 945
+ 6270 6389
+ 939 6390
+ 6391 0
* 1008 942
+ 6393 6264
+ 951 6394
+ 6395 120
= 6392 6396
* 3250 502
+ 6398 6285
+ 498 6399
+ 6400 17
* 3250 507
+ 6280 6402
+ 514 6403
+ 6404 62
= 6401 6405
imp 6406 541
imp 6407 44
imp 6408 44
imp 233 6409
imp 6410 44
imp 6411 44
imp 231 6412
imp 6413 44
imp 6414 44
imp 221 6415
imp 6416 44
imp 6417 44
all 6418
imp 6419 44
imp 6420 44
all 6421
imp 6422 44
imp 6423 44
all 6424
imp 6425 44
imp 6426 44
all 6427
imp 6428 44
imp 6429 44
all 6430
imp 6431 44
imp 6432 44
all 6433
imp 6434 44
imp 6435 44
all 6436
imp 6437 44
imp 6438 44
all 6439
imp 6440 44
imp 209 6441
imp 193 6442
imp 493 6443
all 6444
all 6445
all 6446
imp 6447 44
imp 699 6448
imp 6449 44
imp 6450 44
imp 146 6451
imp 6452 44
imp 6453 44
all 6454
imp 6455 44
imp 6456 44
all 6457
imp 6458 44
imp 780 6443
all 6460
all 6461
all 6462
imp 6463 44
imp 775 6464
imp 6465 44
imp 6466 44
imp 146 6467
imp 6468 44
imp 6469 44
all 6470
imp 6471 44
imp 6472 44
all 6473
imp 6474 44
imp 6475 975
imp 6459 6476
imp 969 6477
imp 964 6478
imp 6397 6479
imp 936 6480
imp 934 6481
imp 4357 6482
all 6483
all 6484
all 6485
all 6486
all 6487
all 6488
all 6489
all 6490
all 6491
all 6492
all 6493
all 6494
* 1309 605
= 6496 0
+ 943 4581
+ 939 6498
+ 6499 0
+ 4573 953
+ 951 6501
+ 6502 120
= 6500 6503
+ 4603 508
+ 498 6505
+ 6506 17
+ 515 4597
+ 514 6508
+ 6509 62
= 6507 6510
imp 6511 541
imp 6512 44
imp 6513 44
imp 233 6514
imp 6515 44
imp 6516 44
imp 231 6517
imp 6518 44
imp 6519 44
imp 221 6520
imp 6521 44
imp 6522 44
all 6523
imp 6524 44
imp 6525 44
all 6526
imp 6527 44
imp 6528 44
all 6529
imp 6530 44
imp 6531 44
all 6532
imp 6533 44
imp 6534 44
all 6535
imp 6536 44
imp 6537 44
all 6538
imp 6539 44
imp 6540 44
all 6541
imp 6542 44
imp 6543 44
all 6544
imp 6545 44
imp 209 6546
imp 193 6547
imp 493 6548
all 6549
all 6550
all 6551
imp 6552 44
imp 699 6553
imp 6554 44
imp 6555 44
imp 146 6556
imp 6557 44
imp 6558 44
all 6559
imp 6560 44
imp 6561 44
all 6562
imp 6563 44
imp 780 6548
all 6565
all 6566
all 6567
imp 6568 44
imp 775 6569
imp 6570 44
imp 6571 44
imp 146 6572
imp 6573 44
imp 6574 44
all 6575
imp 6576 44
imp 6577 44
all 6578
imp 6579 44
imp 6580 975
imp 6564 6581
imp 969 6582
imp 964 6583
imp 6504 6584
imp 936 6585
imp 934 6586
imp 6497 6587
all 6588
all 6589
all 6590
all 6591
all 6592
all 6593
all 6594
all 6595
all 6596
all 6597
all 6598
all 6599
all 6600
spec 997 1108 5066
spec 6601 489 6602
spec 6495 605 6603
spec 6388 597 6604
spec 6260 472 6605
spec 6142 380 6606
spec 6012 210 6607
spec 5964 211 6608
spec 5960 147 6609
spec 5892 148 6610
spec 5828 152 6611
spec 5755 62 6612
spec 5698 17 6613
spec 5540 5 6614
spec 5376 1 6615
mp 3495 6616 1233
mp 5201 6617 1233
mp 5200 6618 1233
mp 5199 6619 1233
mp 5179 6620 1233
mp 5172 6621 1233
* 173 5
s 6623
= 5232 6624
imp 6625 44
all 6626
imp 6627 44
* 1 6624
+ 6629 5230
= 17 6630
imp 6631 44
all 6632
imp 6633 44
imp 6634 44
imp 6628 6635
imp 6636 44
= 174 147
imp 6638 44
all 6639
imp 6640 44
imp 6641 5312
all 6642
all 6643
all 6644
imp 6645 44
imp 6637 6646
imp 6647 44
imp 6648 44
imp 146 6649
imp 6650 44
imp 6651 44
all 6652
imp 6653 44
imp 6654 44
all 6655
imp 6656 44
subst 6657 222 210 1233 1233
mp 5168 6622 6658
mp 1181 6659 1233
mp 975 1233 6660
intro 6661
mp 1285 5145 6662
intro 6663
dne 6664
intro 6665
intro 6666
intro 6667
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
gen 6678
mp 1195 1283 6679
intro 6680
intro 6681
intro 6682
intro 6683
intro 6684
intro 6685
gen 6686
gen 6687
gen 6688
gen 6689
gen 6690
gen 6691
intro 6692
intro 6693
intro 6694
intro 1233
mp 999 6695 6696
intro 6697
mp 926 1233 1233
intro 6699
intro 6700
mp 928 1233 6701
intro 6702
dne 6703
mp 923 1233 1233
intro 6705
intro 6706
mp 925 6704 6707
intro 6708
dne 6709
mp 920 1233 1233
intro 6711
intro 6712
mp 922 6710 6713
intro 6714
dne 6715
mp 867 1233 1233
intro 6717
intro 6718
mp 919 6716 6719
intro 6720
dne 6721
intro 6722
mp 930 6698 6723
intro 6724
+ 17 120
+ 6726 1
+ 5 120
= 6727 6728
imp 6729 44
all 6730
imp 6731 44
+ 152 5
+ 6733 1
= 6734 18
imp 6735 44
all 6736
imp 6737 44
+ 152 1
= 6739 17
imp 6740 44
all 6741
imp 6742 44
imp 6738 6743
all 6744
spec 85 5 1233
spec 6745 1 6746
spec 83 120 6747
= 104 6728
imp 6749 44
all 6750
imp 6751 44
= 6727 103
imp 6753 44
all 6754
imp 6755 44
+ 62 120
+ 6757 1
= 6758 173
imp 6759 44
all 6760
imp 6761 44
= 174 5
imp 6763 44
all 6764
imp 6765 44
= 6758 5
imp 6767 44
all 6768
imp 6769 44
imp 6766 6770
imp 6762 6771
+ 1 120
+ 152 120
+ 6774 1
= 6775 17
imp 6776 44
all 6777
imp 6778 44
= 6775 5
imp 6780 44
all 6781
imp 6782 44
imp 58 6783
imp 6779 6784
all 6785
spec 75 6728 1233
spec 6786 6 6787
spec 6772 6773 6788
= 6728 6
= 6726 1
imp 6791 6770
spec 60 6728 1233
spec 6792 6 6793
+ 120 5
= 1 103
= 103 1
= 25 37
spec 15 5 1233
spec 6798 120 6799
= 1 6726
+ 5 0
s 6802
+ 17 0
s 6804
= 6805 95
add0 5
law 6807
refl 6803
law 6809
subst 6806 6802 5 6808 6810
addS 5 0
law 6812
subst 6791 6803 6 6811 6813
refl 6728
law 6815
subst 6801 6728 6 6814 6816
subst 6797 6728 6795 6800 6817
refl 6
law 6819
subst 6796 6 6795 6818 6820
subst 6791 6795 6 6821 6800
mp 6790 6794 6822
mp 6756 6789 6823
= 7 6728
imp 6825 44
all 6826
imp 6827 44
= 174 103
imp 6829 44
all 6830
imp 6831 44
imp 108 6766
imp 6832 6833
s 152
+ 6835 1
= 6836 17
imp 6837 44
all 6838
imp 6839 44
= 6836 5
imp 6841 44
all 6842
imp 6843 44
imp 58 6844
imp 6840 6845
all 6846
spec 75 6 1233
spec 6847 95 6848
spec 6834 6773 6849
mp 116 6850 1233
= 95 6773
= 6 1
imp 6853 108
spec 60 95 1233
spec 6854 6773 6855
+ 120 1
= 1 6728
spec 15 1 1233
spec 14 120 6859
refl 6773
law 6861
subst 6858 6773 6857 6860 6862
= 6728 1
+ 1 0
s 6865
= 6803 95
add0 1
law 6868
refl 6866
law 6870
subst 6867 6865 1 6869 6871
addS 1 0
law 6873
subst 6864 6866 95 6872 6874
subst 6858 6773 95 6875 6862
subst 6853 6773 6857 6860 6876
subst 6853 6857 6773 6863 6877
mp 6852 6856 6878
mp 6828 6851 6879
mp 6752 6824 6880
mp 6732 6748 6881
intro 6882
gen 6883
gen 6884
mp 119 6725 6885
intro 6886
= 174 17
imp 6888 44
all 6889
imp 6890 44
spec 100 1 1233
mp 94 6892 1233
= 6836 62
imp 6894 44
all 6895
imp 6896 44
spec 6895 1 1233
+ 6835 5
= 6899 1
= 1 62
+ 152 17
= 1 6902
refl 77
law 6904
subst 6903 77 17 1233 6905
refl 17
law 6907
subst 6901 17 77 6906 6908
= 6899 6739
= 1 17
refl 5
law 6912
subst 6911 5 95 1233 6913
+ 1 62
+ 120 6915
+ 62 95
+ 152 6
= 1 6918
= 6918 1
+ 62 6857
+ 152 6795
= 6922 1
+ 120 63
+ 120 6733
= 6925 6857
+ 1 152
= 6739 6927
spec 15 62 1233
spec 6928 1 6929
refl 6924
law 6931
subst 6926 63 6915 6930 6932
+ 152 6857
+ 120 6739
= 6934 6935
+ 148 8
+ 148 1
+ 5 6938
= 6937 6939
all 6940
spec 29 62 1233
spec 6941 120 6942
spec 6936 1 6943
subst 6923 6924 6916 6933 6944
= 6918 6739
refl 6917
law 6947
subst 6946 95 6857 6877 6948
subst 6920 6921 6916 6945 6949
subst 6919 6917 6916 6950 6948
+ 120 62
+ 6952 1
+ 120 152
+ 6954 5
= 6955 1
+ 6954 1
= 6957 6935
+ 6795 1
+ 120 8
= 6959 6960
all 6961
spec 23 120 1233
spec 6962 62 6963
spec 6958 1 6964
subst 6956 6924 6916 6933 6965
= 6899 13
= 6835 1
spec 6928 120 6929
= 1 6774
= 6774 1
+ 62 0
s 6972
+ 152 0
s 6974
= 6975 95
add0 62
law 6977
refl 6973
law 6979
subst 6976 6972 62 6978 6980
addS 62 0
law 6982
subst 6971 6973 173 6981 6983
refl 6757
law 6985
subst 6970 6757 173 6984 6986
subst 6968 6757 6952 6969 6987
refl 174
law 6989
subst 6967 173 6952 6988 6990
subst 6900 6953 6916 6966 6991
subst 6900 6916 6917 6951 6992
subst 6910 95 5 6914 6993
subst 6900 77 17 6909 6994
mp 6888 6898 6995
intro 6996
mp 6897 1233 6997
intro 6998
gen 6999
mp 98 6893 7000
intro 7001
dne 7002
mp 6891 1233 7003
intro 7004
= 62 1
= 62 63
= 1 5
refl 1
law 7009
subst 7008 1 0 1233 7010
= 1 6972
add0 17
law 7013
refl 6804
law 7015
subst 7012 6804 17 7014 7016
subst 7007 0 1 7011 7017
subst 7006 25 5 1233 7018
mp 32 1233 7019
intro 7020
dne 7021
mp 6891 1233 7022
intro 7023
mp 94 7005 7024
intro 7025
dne 7026
mp 6891 1233 7027
intro 7028
gen 7029
mp 57 1233 7030
intro 7031
dne 7032
intro 7033
intro 7034
gen 7035
gen 7036
mp 112 6887 7037
intro 7038
= 95 0
imp 7040 44
= 6 95
imp 7042 44
all 7043
imp 7044 44
imp 7041 7045
imp 100 7046
all 7047
= 0 0
imp 7049 44
= 0 95
imp 7051 44
all 7052
imp 7053 44
imp 7050 7054
ind 100
refl 0
law 7057
mp 7049 1233 7058
intro 7059
dne 7060
intro 7061
mp 7055 7056 7062
= 95 95
spec 7043 1 1233
refl 95
law 7066
mp 7064 7065 7067
intro 7068
intro 7069
intro 7070
gen 7071
mp 7048 7063 7072
mp 101 7039 7073
intro 7074
nz 1
law 7076
+ 5 95
= 7078 6802
+ 1 6
= 7080 6865
= 6 0
imp 7081 7082
+ 1 103
= 7084 13
= 103 5
imp 7085 7086
all 7087
spec 41 95 1233
spec 7088 0 7089
spec 7083 5 7090
+ 17 6
= 7092 1
+ 103 5
= 7094 1
= 1 6804
refl 6802
law 7097
subst 7096 6802 5 6808 7098
subst 7095 5 6802 7099 1233
+ 120 13
= 1 7094
+ 120 17
+ 7103 5
= 7104 1
+ 120 18
= 7106 6857
spec 6798 1 6799
refl 6960
law 7109
subst 7107 8 13 7108 7110
+ 7103 1
+ 120 25
= 7112 7113
spec 6962 5 6963
spec 7114 1 7115
subst 7105 6960 7101 7111 7116
= 7094 13
refl 7
law 7119
subst 7118 6 6795 6818 7120
subst 7095 6959 7101 7117 7121
subst 7102 7 7101 7122 7120
+ 5 6857
+ 17 6795
= 7125 1
+ 17 6857
= 7127 7113
+ 62 8
+ 5 63
= 7129 7130
all 7131
spec 29 5 1233
spec 7132 120 7133
spec 7128 1 7134
subst 7126 6960 7101 7111 7135
= 7092 25
refl 7078
law 7138
subst 7137 95 6857 6877 7139
subst 7093 7124 7101 7136 7140
subst 7093 7101 7 7123 7141
subst 7093 7 6802 7100 7142
mp 7079 7091 7143
mp 7040 7077 7144
mp 44 1233 7145
intro 7146
gen 7147
mp 89 1233 7148
intro 7149
dne 7150
intro 7151
gen 7152
mp 92 7075 7153
intro 7154
= 6739 62
imp 7156 44
all 7157
imp 7158 44
spec 7157 1 1233
+ 63 5
= 7161 18
= 6734 63
= 6733 62
imp 7163 7164
+ 148 17
+ 7166 1
= 7167 8
= 7166 5
imp 7168 7169
all 7170
spec 35 63 1233
spec 7171 17 7172
spec 7165 5 7173
+ 6733 17
= 7175 1
+ 5 62
+ 1 7177
+ 6902 5
= 1 7179
= 7179 1
+ 7177 1
+ 17 152
+ 7183 5
= 7184 1
+ 5 6915
spec 7132 1 7133
spec 27 62 7187
+ 17 6733
= 7189 25
refl 7130
law 7191
subst 7190 63 6915 6930 7192
+ 7183 1
+ 17 6739
= 7194 7195
= 78 7129
all 7197
spec 23 5 1233
spec 7198 62 7199
spec 7196 1 7200
subst 7185 7130 7186 7193 7201
subst 7185 7186 7178 7188 7202
= 7179 13
spec 6928 5 6929
refl 78
law 7206
subst 7204 77 7177 7205 7207
subst 7181 7182 7178 7203 7208
subst 7180 78 7178 7209 7207
+ 6915 5
+ 5 152
+ 7212 17
= 7213 1
+ 1 77
+ 5 6902
= 7216 8
refl 7215
law 7218
subst 7217 77 7177 7205 7219
+ 7212 1
+ 5 6739
= 7221 7222
spec 23 1 1233
spec 22 62 7224
spec 7223 5 7225
subst 7214 7215 7178 7220 7226
= 7175 37
refl 7161
law 7229
subst 7228 63 6915 6930 7230
subst 7176 7211 7178 7227 7231
subst 7176 7178 78 7210 7232
subst 7176 78 18 1233 7233
mp 7162 7174 7234
mp 64 7160 7235
intro 7236
mp 7159 1233 7237
intro 7238
gen 7239
mp 81 1233 7240
intro 7241
dne 7242
intro 7243
gen 7244
gen 7245
gen 7246
mp 86 7155 7247
intro 7248
= 6938 62
imp 7250 44
all 7251
imp 7252 44
+ 152 8
= 7254 17
spec 7251 8 1233
+ 148 18
= 7257 1
= 1 6733
refl 63
law 7260
subst 7259 63 17 1233 7261
subst 6901 17 63 7262 6908
= 7257 13
= 1 152
= 1 7166
refl 6733
law 7267
subst 7266 6733 62 1233 7268
refl 62
law 7270
subst 7265 62 6733 7269 7271
+ 1 7212
+ 7166 5
= 1 7274
= 7274 1
+ 17 148
+ 7277 5
= 7278 1
+ 5 6927
spec 27 152 7187
+ 148 5
+ 17 7282
= 7283 25
+ 1 148
= 6938 7285
spec 15 152 1233
spec 7286 1 7287
refl 7222
law 7289
subst 7284 6739 6927 7288 7290
+ 7277 1
+ 17 6938
= 7292 7293
spec 7198 152 7199
spec 7294 1 7295
subst 7279 7222 7280 7291 7296
subst 7279 7280 7273 7281 7297
= 7274 13
spec 7286 5 7287
refl 6734
law 7301
subst 7299 6733 7212 7300 7302
subst 7276 7221 7273 7298 7303
subst 7275 6734 7273 7304 7302
+ 152 13
+ 5 17
+ 148 7307
= 7308 1
+ 1 6733
+ 5 7166
= 7311 8
refl 7310
law 7313
subst 7312 6733 7212 7300 7314
+ 147 8
+ 147 1
+ 5 7317
= 7316 7318
all 7319
spec 29 152 1233
spec 7320 1 7321
spec 6940 5 7322
subst 7309 7310 7273 7315 7323
= 7257 6938
refl 7254
law 7326
subst 7325 8 13 7108 7327
subst 7258 7306 7273 7324 7328
subst 7258 7273 6734 7305 7329
subst 7264 6733 62 7272 7330
subst 7258 63 17 7263 7331
mp 7255 7256 7332
intro 7333
mp 7253 1233 7334
intro 7335
gen 7336
mp 66 1233 7337
intro 7338
dne 7339
mp 6743 1233 7340
intro 7341
gen 7342
mp 66 1233 7343
intro 7344
dne 7345
intro 7346
intro 7347
gen 7348
gen 7349
gen 7350
mp 76 7249 7351
intro 7352
= 6802 1
spec 56 0 1233
= 6804 1
subst 7356 5 1 1233 6808
mp 7354 7355 7357
intro 7358
intro 7359
gen 7360
gen 7361
mp 61 7353 7362
intro 7363
= 6773 95
spec 50 120 1233
= 1 6
subst 7367 95 6857 6877 7067
subst 6864 6857 95 7368 6860
mp 7365 7366 7369
intro 7370
gen 7371
mp 53 7364 7372
intro 7373
spec 45 1 1233
spec 3 1 1233
mp 3 7375 7376
intro 7377
gen 7378
mp 48 7374 7379
intro 7380
= 63 25
= 62 17
imp 7382 7383
= 6739 8
= 152 5
imp 7385 7386
all 7387
spec 35 17 1233
spec 7388 5 7389
spec 7384 1 7390
= 77 1
= 7177 1
spec 14 5 6859
subst 7393 13 8 7394 1233
= 63 6915
spec 15 17 1233
spec 7396 1 7397
subst 7392 37 8 7395 7398
mp 31 7391 7399
intro 7400
gen 7401
gen 7402
gen 7403
mp 42 7381 7404
intro 7405
+ 17 95
= 7407 7078
imp 7408 32
imp 33 7409
all 7410
= 6802 6865
imp 7412 54
ind 33
= 17 1
subst 7356 6865 1 6869 1233
subst 7415 6802 1 7416 7099
intro 7417
mp 7413 7414 7418
s 25
= 7420 9
inj 25 8
law 7422
s 77
= 7424 1
+ 62 6
= 7426 1
addS 5 1
law 7428
subst 7427 7078 9 7429 1233
= 1 7426
addS 17 1
law 7432
refl 7407
law 7434
subst 7431 7407 7420 7433 7435
subst 7425 7407 9 7430 7436
mp 7421 7423 7437
mp 31 1233 7438
intro 7439
intro 7440
gen 7441
mp 7411 7419 7442
gen 7443
gen 7444
mp 36 7406 7445
intro 7446
+ 62 18
= 7448 1
+ 223 5
= 7450 1
+ 7307 1
+ 17 62
+ 7453 1
+ 17 63
= 7454 7455
spec 7198 17 7199
spec 7456 1 7457
= 7450 13
spec 7396 5 7397
refl 19
law 7461
subst 7459 18 7307 7460 7462
subst 7451 7452 26 7458 7463
= 1 7450
+ 62 25
= 2014 7466
= 6734 7254
all 7468
spec 23 17 1233
spec 7469 5 7470
spec 7467 1 7471
subst 7465 19 20 7472 7462
subst 7449 19 26 7464 7473
gen 7474
gen 7475
gen 7476
mp 30 7447 7477
intro 7478
+ 18 95
+ 17 7078
= 7480 7481
imp 21 7482
all 7483
+ 8 0
+ 5 6865
= 7485 7486
ind 21
+ 18 0
= 7489 1
= 18 25
= 1 6802
refl 6865
law 7493
subst 7492 6865 1 6869 7494
refl 8
law 7496
subst 7491 1 6865 7495 7497
add0 8
law 7499
subst 7490 8 7486 7498 7500
mp 7487 7488 7501
+ 223 6
= 7503 1
s 19
s 7450
= 7506 1
s 20
s 7448
= 7509 1
+ 17 9
+ 62 3390
= 7512 63
= 1 7092
subst 7514 7078 9 7429 7139
refl 7511
law 7516
subst 7513 9 7078 7515 7517
= 1 7512
addS 17 8
law 7520
subst 7519 7511 7508 7521 7517
subst 7510 7511 7481 7518 7522
= 7506 95
refl 7505
law 7525
subst 7524 19 20 1233 7526
subst 7507 7508 7481 7523 7527
addS 18 1
law 7529
subst 7504 7505 7481 7528 7530
intro 7531
gen 7532
mp 7484 7502 7533
gen 7534
gen 7535
mp 24 7479 7536
intro 7537
+ 95 5
= 7078 7539
imp 14 7540
all 7541
= 6865 2
ind 14
+ 0 5
= 1 7545
refl 2
law 7547
subst 7546 2 1 7376 7548
subst 7354 1 2 7549 6869
mp 7543 7544 7550
= 3390 1
s 13
+ 6 17
= 1 7554
spec 11 1 1233
spec 10 5 7556
refl 7539
law 7558
subst 7555 7539 7553 7557 7559
= 3390 95
refl 9
law 7562
subst 7561 8 13 1233 7563
subst 7552 7553 7539 7560 7564
subst 7093 9 7539 7565 7429
intro 7566
gen 7567
mp 7542 7551 7568
gen 7569
mp 16 7538 7570
intro 7571
+ 6 95
s 7078
= 7573 7574
imp 10 7575
all 7576
+ 95 0
= 7578 6866
ind 10
+ 6 0
= 7581 1
subst 7042 1 6865 7495 7067
add0 95
law 7584
subst 7582 95 6866 7583 7585
mp 7579 7580 7586
+ 103 6
= 7588 1
s 7
s 7094
= 7591 1
s 9
s 3390
= 7594 95
refl 7593
law 7596
subst 7595 9 7078 7515 7597
= 7591 95
refl 7590
law 7600
subst 7599 7 9 1233 7601
subst 7592 7593 7574 7598 7602
addS 6 1
law 7604
subst 7589 7590 7574 7603 7605
intro 7606
gen 7607
mp 7577 7587 7608
gen 7609
mp 12 7572 7610
intro 7611
+ 0 95
= 7613 95
imp 3 7614
all 7615
= 124 0
ind 3
add0 0
law 7619
mp 7617 7618 7620
+ 0 6
= 7622 1
s 2
s 7545
= 7625 95
refl 7624
law 7627
subst 7626 2 1 1233 7628
addS 0 1
law 7630
subst 7623 7624 95 7629 7631
intro 7632
gen 7633
mp 7616 7621 7634
mp 4 7612 7635"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6))) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6)))) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n12) + n15) = 0) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n14)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, ((((n13 = ((((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17)) * ((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17))) + (((n15 + n16) * (n15 + n16)) + n15))) → ((((n14 = ((((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21)) * ((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21))) + (((n19 + n20) * (n19 + n20)) + n19))) → (((((n19 * n20) = 0) → ((((((((n15 * n2) + (n16 * n3)) + ((n0 * ((n17 * n4) + (n18 * n5))) + (n1 * ((n18 * n4) + (n17 * n5))))) + n20) = ((((n16 * n2) + (n15 * n3)) + ((n1 * ((n17 * n4) + (n18 * n5))) + (n0 * ((n18 * n4) + (n17 * n5))))) + n19)) → (((((n21 * n22) = 0) → ((((((n15 * n4) + (n16 * n5)) + ((n17 * n2) + (n18 * n3))) + n22) = ((((n16 * n4) + (n15 * n5)) + ((n18 * n2) + (n17 * n3))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((Nat.succ 0) = n6) → ((((0 = n7) → ((((0 = n8) → ((0 = n9) → False)) → False) → False)) → False) → False)) → False)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ n6)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n7 * n8) = 0) → ((((((((n11 * n2) + (n12 * n3)) + ((n0 * ((n13 * n4) + (n14 * n5))) + (n1 * ((n14 * n4) + (n13 * n5))))) + n8) = ((((n12 * n2) + (n11 * n3)) + ((n1 * ((n13 * n4) + (n14 * n5))) + (n0 * ((n14 * n4) + (n13 * n5))))) + n7)) → (((((n9 * n10) = 0) → ((((((n11 * n4) + (n12 * n5)) + ((n13 * n2) + (n14 * n3))) + n10) = ((((n12 * n4) + (n11 * n5)) + ((n14 * n2) + (n13 * n3))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n11 * n12) = 0) → ((((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) → (((((n13 * n14) = 0) → ((((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13)) → False)) → False) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ n6)) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n6) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 = n11) → ((((n8 = n12) → ((((n9 = n13) → ((n10 = n14) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ n6)) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) = 0) → ((((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) → (((((n13 * n14) = 0) → ((((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13)) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∀ n15 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n15) = n2) → False)) → False) → (((∀ n15 : Nat, ((((Nat.succ n5) + n15) = n4) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ n6)) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, ((((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → ((((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) → (((((n24 * n25) = 0) → ((((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) → (((((n26 * n27) = 0) → ((((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n15 : Nat, ((((Nat.succ (n9 + n10)) + n15) = (n13 + n14)) → False)) → False)))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∀ n6 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n4) → False)) → False) → (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n7) + n16) = n6) → False)) → False) → (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8))) + n18) = (Nat.succ ((Nat.succ n7) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8)))) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n18) + n21) = n7) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)) → False)) → False) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, ((((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) → ((((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) → (((((n25 * n26) = 0) → ((((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) → (((((n27 * n28) = 0) → ((((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12))) + n18) = (Nat.succ ((Nat.succ n6) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n6) * n17))) + ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12)))) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n18) + n21) = n6) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)) → False)) → False) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, ((((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) → ((((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) → (((((n25 * n26) = 0) → ((((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) → (((((n27 * n28) = 0) → ((((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n16 : Nat, ((((Nat.succ (n10 + n11)) + n16) = (n14 + n15)) → False)) → False)))))))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n12 : Nat, (((Nat.succ ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6))) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6)))))) ∧ (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n12) + n15) = 0)) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n14)))) → (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, ((n13 = ((((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17)) * ((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17))) + (((n15 + n16) * (n15 + n16)) + n15))) ∧ ((n14 = ((((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21)) * ((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21))) + (((n19 + n20) * (n19 + n20)) + n19))) ∧ (((n19 * n20) = 0) ∧ ((((((n15 * n2) + (n16 * n3)) + ((n0 * ((n17 * n4) + (n18 * n5))) + (n1 * ((n18 * n4) + (n17 * n5))))) + n20) = ((((n16 * n2) + (n15 * n3)) + ((n1 * ((n17 * n4) + (n18 * n5))) + (n0 * ((n18 * n4) + (n17 * n5))))) + n19)) ∧ (((n21 * n22) = 0) ∧ (((((n15 * n4) + (n16 * n5)) + ((n17 * n2) + (n18 * n3))) + n22) = ((((n16 * n4) + (n15 * n5)) + ((n18 * n2) + (n17 * n3))) + n21))))))))))))))))))))))))) → (((Nat.succ 0) = n6) ∧ ((0 = n7) ∧ ((0 = n8) ∧ (0 = n9))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ n6))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22))))))))))))))))))))))))) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) ∧ (((n7 * n8) = 0) ∧ ((((((n11 * n2) + (n12 * n3)) + ((n0 * ((n13 * n4) + (n14 * n5))) + (n1 * ((n14 * n4) + (n13 * n5))))) + n8) = ((((n12 * n2) + (n11 * n3)) + ((n1 * ((n13 * n4) + (n14 * n5))) + (n0 * ((n14 * n4) + (n13 * n5))))) + n7)) ∧ (((n9 * n10) = 0) ∧ (((((n11 * n4) + (n12 * n5)) + ((n13 * n2) + (n14 * n3))) + n10) = ((((n12 * n4) + (n11 * n5)) + ((n14 * n2) + (n13 * n3))) + n9)))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((((n11 * n12) = 0) ∧ ((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) ∧ (((n13 * n14) = 0) ∧ (((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13))))) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ n6))) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26)))))))))))))))))))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n6)) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)))))))))))))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((n7 = n11) ∧ ((n8 = n12) ∧ ((n9 = n13) ∧ (n10 = n14))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ n6))) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → (((n11 * n12) = 0) ∧ ((((((n7 * n2) + (n8 * n3)) + ((n0 * ((n9 * n4) + (n10 * n5))) + (n1 * ((n10 * n4) + (n9 * n5))))) + n12) = ((((n8 * n2) + (n7 * n3)) + ((n1 * ((n9 * n4) + (n10 * n5))) + (n0 * ((n10 * n4) + (n9 * n5))))) + n11)) ∧ (((n13 * n14) = 0) ∧ (((((n7 * n4) + (n8 * n5)) + ((n9 * n2) + (n10 * n3))) + n14) = ((((n8 * n4) + (n7 * n5)) + ((n10 * n2) + (n9 * n3))) + n13))))))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n15) = n2)) → ((∃ n15 : Nat, (((Nat.succ n5) + n15) = n4)) → ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7))) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + ((((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9)) * ((((n7 + n8) * (n7 + n8)) + n7) + (((n9 + n10) * (n9 + n10)) + n9))) + (((n7 + n8) * (n7 + n8)) + n7)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n17 : Nat, (((Nat.succ ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + ((((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13)) * ((((n11 + n12) * (n11 + n12)) + n11) + (((n13 + n14) * (n13 + n14)) + n13))) + (((n11 + n12) * (n11 + n12)) + n11)))))) ∧ (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ n6))) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + n19)))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, ((n18 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ ((n19 = ((((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26)) * ((((n24 + n25) * (n24 + n25)) + n24) + (((n26 + n27) * (n26 + n27)) + n26))) + (((n24 + n25) * (n24 + n25)) + n24))) ∧ (((n24 * n25) = 0) ∧ ((((((n20 * n2) + (n21 * n3)) + ((n0 * ((n22 * n4) + (n23 * n5))) + (n1 * ((n23 * n4) + (n22 * n5))))) + n25) = ((((n21 * n2) + (n20 * n3)) + ((n1 * ((n22 * n4) + (n23 * n5))) + (n0 * ((n23 * n4) + (n22 * n5))))) + n24)) ∧ (((n26 * n27) = 0) ∧ (((((n20 * n4) + (n21 * n5)) + ((n22 * n2) + (n23 * n3))) + n27) = ((((n21 * n4) + (n20 * n5)) + ((n23 * n2) + (n22 * n3))) + n26))))))))))))))))))))))))) → (∃ n15 : Nat, (((Nat.succ (n9 + n10)) + n15) = (n13 + n14)))))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n6) = n2)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n4)) → (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n7) + n16) = n6)) → ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n18 : Nat, (((Nat.succ ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8))) + n18) = (Nat.succ ((Nat.succ n7) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8)))))) ∧ (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n18) + n21) = n7)) → (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)))) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, ((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) ∧ ((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) ∧ (((n25 * n26) = 0) ∧ ((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) ∧ (((n27 * n28) = 0) ∧ (((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27))))))))))))))))))))))))) → ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n18 : Nat, (((Nat.succ ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12))) + n18) = (Nat.succ ((Nat.succ n6) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n6) * n17))) + ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12)))))) ∧ (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n18) + n21) = n6)) → (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)))) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, ((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) ∧ ((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) ∧ (((n25 * n26) = 0) ∧ ((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) ∧ (((n27 * n28) = 0) ∧ (((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27))))))))))))))))))))))))) → (∃ n16 : Nat, (((Nat.succ (n10 + n11)) + n16) = (n14 + n15)))))))))))))))))))))))))))))) :=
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
