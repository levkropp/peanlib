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
* 254 14
s 255
= 46 256
imp 257 18
all 258
imp 259 18
* 12 256
+ 261 44
= 22 262
imp 263 18
all 264
imp 265 18
imp 266 18
imp 260 267
imp 268 18
v n10
= 60 270
imp 271 18
all 272
imp 273 18
* 101 137
+ 275 145
v n23
+ 168 138
* 277 278
+ 160 132
* 130 280
+ 279 281
+ 276 282
+ 283 22
* 32 137
+ 285 126
* 130 278
* 277 280
+ 287 288
+ 286 289
+ 290 38
= 284 291
+ 146 164
* 33 137
+ 294 167
+ 293 295
+ 296 12
+ 128 156
* 37 137
+ 299 159
+ 298 300
+ 301 14
= 297 302
imp 303 18
imp 155 304
imp 305 18
imp 306 18
imp 292 307
imp 308 18
imp 309 18
imp 124 310
imp 311 18
imp 312 18
imp 122 313
imp 314 18
imp 315 18
imp 111 316
imp 317 18
imp 318 18
all 319
imp 320 18
imp 321 18
all 322
imp 323 18
imp 324 18
all 325
imp 326 18
imp 327 18
all 328
imp 329 18
imp 330 18
all 331
imp 332 18
imp 333 18
all 334
imp 335 18
imp 336 18
all 337
imp 338 18
imp 339 18
all 340
imp 341 18
imp 99 342
imp 81 343
imp 274 344
all 345
all 346
all 347
imp 348 18
imp 269 349
imp 350 18
imp 351 18
imp 31 352
imp 353 18
imp 354 18
all 355
imp 356 18
imp 357 18
all 358
imp 359 18
imp 360 18
all 361
imp 362 18
imp 363 18
all 364
imp 365 18
imp 366 18
all 367
imp 368 18
imp 369 18
all 370
imp 371 18
all 372
all 373
all 374
all 375
all 376
all 377
all 378
+ 270 100
* 380 380
+ 381 270
+ 112 101
* 383 383
+ 384 112
+ 382 385
* 386 386
+ 387 382
s 388
+ 389 12
v n11
s 391
* 392 14
s 393
= 390 394
imp 395 18
all 396
imp 397 18
* 12 394
+ 399 388
= 22 400
imp 401 18
all 402
imp 403 18
imp 404 18
imp 398 405
imp 406 18
v n14
= 60 408
imp 409 18
all 410
imp 411 18
v n25
* 101 413
v n24
* 32 415
+ 414 416
v n27
* 33 277
* 37 130
+ 419 420
* 418 421
v n26
* 37 277
* 33 130
+ 424 425
* 423 426
+ 422 427
+ 417 428
+ 429 22
* 32 413
* 101 415
+ 431 432
* 423 421
* 418 426
+ 434 435
+ 433 436
+ 437 38
= 430 438
* 101 277
* 32 130
+ 440 441
* 33 413
* 37 415
+ 443 444
+ 442 445
+ 446 12
* 32 277
* 101 130
+ 448 449
* 37 413
* 33 415
+ 451 452
+ 450 453
+ 454 14
= 447 455
imp 456 18
imp 155 457
imp 458 18
imp 459 18
imp 439 460
imp 461 18
imp 462 18
imp 124 463
imp 464 18
imp 465 18
imp 122 466
imp 467 18
imp 468 18
imp 111 469
imp 470 18
imp 471 18
all 472
imp 473 18
imp 474 18
all 475
imp 476 18
imp 477 18
all 478
imp 479 18
imp 480 18
all 481
imp 482 18
imp 483 18
all 484
imp 485 18
imp 486 18
all 487
imp 488 18
imp 489 18
all 490
imp 491 18
imp 492 18
all 493
imp 494 18
imp 99 495
imp 81 496
imp 412 497
all 498
all 499
all 500
imp 501 18
imp 407 502
imp 503 18
imp 504 18
imp 31 505
imp 506 18
imp 507 18
all 508
imp 509 18
imp 510 18
all 511
imp 512 18
= 46 394
imp 514 18
all 515
imp 516 18
+ 399 44
= 22 518
imp 519 18
all 520
imp 521 18
imp 522 18
imp 517 523
imp 524 18
imp 525 502
imp 526 18
imp 527 18
imp 31 528
imp 529 18
imp 530 18
all 531
imp 532 18
imp 533 18
all 534
imp 535 18
= 101 38
= 32 22
= 33 14
= 37 12
imp 540 18
imp 539 541
imp 542 18
imp 543 18
imp 538 544
imp 545 18
imp 546 18
imp 537 547
imp 548 18
imp 536 549
imp 513 550
all 551
all 552
all 553
all 554
all 555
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
s 392
* 567 14
s 568
= 46 569
imp 570 18
all 571
imp 572 18
* 12 569
+ 574 44
= 22 575
imp 576 18
all 577
imp 578 18
imp 579 18
imp 573 580
imp 581 18
s 408
= 60 583
imp 584 18
all 585
imp 586 18
imp 587 497
all 588
all 589
all 590
imp 591 18
imp 582 592
imp 593 18
imp 594 18
imp 31 595
imp 596 18
imp 597 18
all 598
imp 599 18
imp 600 18
all 601
imp 602 18
v n12
* 101 604
* 32 391
+ 605 606
* 33 270
* 37 100
+ 608 609
* 408 610
v n13
* 37 270
* 33 100
+ 613 614
* 612 615
+ 611 616
+ 607 617
+ 618 22
* 32 604
* 101 391
+ 620 621
* 612 610
* 408 615
+ 623 624
+ 622 625
+ 626 38
= 619 627
* 101 270
* 32 100
+ 629 630
* 33 604
* 37 391
+ 632 633
+ 631 634
+ 635 12
* 32 270
* 101 100
+ 637 638
* 37 604
* 33 391
+ 640 641
+ 639 642
+ 643 14
= 636 644
imp 645 18
imp 155 646
imp 647 18
imp 648 18
imp 628 649
imp 650 18
imp 651 18
imp 124 652
imp 653 18
imp 603 654
imp 513 655
all 656
all 657
all 658
all 659
all 660
all 661
all 662
all 663
all 664
all 665
all 666
all 667
all 668
all 669
all 670
* 33 37
= 672 0
* 38 38
* 22 22
+ 674 675
* 14 14
* 12 12
+ 677 678
* 37 679
* 12 14
+ 681 154
* 33 682
+ 680 683
+ 676 684
+ 685 0
* 22 38
+ 687 123
* 33 679
* 37 682
+ 689 690
+ 688 691
+ 692 1
= 686 693
* 100 679
* 270 682
+ 695 696
+ 676 697
+ 698 0
* 270 679
* 100 682
+ 700 701
+ 688 702
+ 703 1
= 699 704
imp 705 18
imp 155 706
imp 707 18
imp 708 18
imp 124 709
imp 710 18
imp 360 711
all 712
all 713
all 714
all 715
all 716
imp 694 717
imp 155 718
imp 124 719
imp 673 720
all 721
all 722
all 723
all 724
all 725
all 726
= 60 37
imp 728 18
all 729
imp 730 18
imp 360 731
all 732
all 733
all 734
all 735
all 736
imp 731 737
imp 694 738
imp 155 739
imp 124 740
imp 673 741
all 742
all 743
all 744
all 745
all 746
all 747
= 83 22
imp 749 18
all 750
imp 751 18
s 254
* 753 14
s 754
= 46 755
imp 756 18
all 757
imp 758 18
* 12 755
+ 760 44
= 22 761
imp 762 18
all 763
imp 764 18
imp 765 18
imp 759 766
imp 767 18
s 270
= 60 769
imp 770 18
all 771
imp 772 18
imp 773 344
all 774
all 775
all 776
imp 777 18
imp 768 778
imp 779 18
imp 780 18
imp 31 781
imp 782 18
imp 783 18
all 784
imp 785 18
imp 786 18
all 787
imp 788 18
imp 789 752
all 790
all 791
all 792
all 793
all 794
imp 752 795
imp 731 796
imp 694 797
imp 155 798
imp 124 799
imp 673 800
all 801
all 802
all 803
all 804
all 805
all 806
imp 807 18
imp 748 808
imp 809 18
imp 810 18
imp 727 811
imp 812 18
imp 813 18
imp 671 814
imp 815 18
imp 816 18
imp 566 817
imp 818 18
imp 819 18
imp 379 820
imp 821 18
imp 822 18
imp 253 823
imp 824 18
v n16
* 133 826
= 827 0
v n15
* 829 408
= 830 0
* 612 604
= 832 0
* 829 829
* 408 408
+ 834 835
* 612 612
* 604 604
+ 837 838
* 826 839
* 604 612
+ 841 832
* 133 842
+ 840 843
+ 836 844
+ 845 0
* 408 829
+ 847 830
* 133 839
* 826 842
+ 849 850
+ 848 851
+ 852 1
= 846 853
+ 1 829
s 855
+ 856 12
= 857 826
imp 858 18
all 859
imp 860 18
s 612
+ 862 12
= 863 408
imp 864 18
all 865
imp 866 18
* 125 679
* 137 682
+ 868 869
+ 676 870
+ 871 0
* 137 679
* 125 682
+ 873 874
+ 688 875
+ 876 1
= 872 877
+ 1 38
s 879
+ 880 12
= 881 37
imp 882 18
all 883
imp 884 18
+ 125 127
+ 886 12
= 887 39
imp 888 18
all 889
imp 890 18
imp 885 891
imp 878 892
imp 155 893
imp 124 894
all 895
all 896
all 897
all 898
imp 899 18
imp 867 900
imp 901 18
imp 902 18
imp 861 903
imp 904 18
* 391 270
= 906 0
* 100 112
= 908 0
= 270 0
* 583 14
s 911
= 390 912
imp 913 18
all 914
imp 915 18
* 12 912
+ 917 388
= 22 918
imp 919 18
all 920
imp 921 18
imp 922 18
imp 916 923
imp 924 18
= 60 133
imp 926 18
all 927
imp 928 18
v n28
* 101 930
* 32 418
+ 931 932
v n30
* 33 423
+ 935 451
* 934 936
v n29
* 37 423
+ 939 443
* 938 940
+ 937 941
+ 933 942
+ 943 22
* 32 930
* 101 418
+ 945 946
* 938 936
* 934 940
+ 948 949
+ 947 950
+ 951 38
= 944 952
* 101 423
+ 954 431
* 33 930
* 37 418
+ 956 957
+ 955 958
+ 959 12
* 32 423
+ 961 414
* 37 930
* 33 418
+ 963 964
+ 962 965
+ 966 14
= 960 967
imp 968 18
imp 155 969
imp 970 18
imp 971 18
imp 953 972
imp 973 18
imp 974 18
imp 124 975
imp 976 18
imp 977 18
imp 122 978
imp 979 18
imp 980 18
imp 111 981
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
imp 995 18
all 996
imp 997 18
imp 998 18
all 999
imp 1000 18
imp 1001 18
all 1002
imp 1003 18
imp 1004 18
all 1005
imp 1006 18
imp 99 1007
imp 81 1008
imp 929 1009
all 1010
all 1011
all 1012
imp 1013 18
imp 925 1014
imp 1015 18
imp 1016 18
imp 31 1017
imp 1018 18
imp 1019 18
all 1020
imp 1021 18
imp 1022 18
all 1023
imp 1024 18
imp 910 1025
= 391 0
+ 1 12
= 1028 391
imp 1029 18
all 1030
imp 1031 18
s 133
* 1033 14
s 1034
= 46 1035
imp 1036 18
all 1037
imp 1038 18
* 12 1035
+ 1040 44
= 22 1041
imp 1042 18
all 1043
imp 1044 18
imp 1045 18
imp 1039 1046
imp 1047 18
= 60 125
imp 1049 18
all 1050
imp 1051 18
v n32
* 101 1053
v n31
* 32 1055
+ 1054 1056
v n34
* 33 934
* 37 938
+ 1059 1060
* 1058 1061
v n33
* 37 934
* 33 938
+ 1064 1065
* 1063 1066
+ 1062 1067
+ 1057 1068
+ 1069 22
* 32 1053
* 101 1055
+ 1071 1072
* 1063 1061
* 1058 1066
+ 1074 1075
+ 1073 1076
+ 1077 38
= 1070 1078
* 101 934
* 32 938
+ 1080 1081
* 33 1053
* 37 1055
+ 1083 1084
+ 1082 1085
+ 1086 12
* 32 934
* 101 938
+ 1088 1089
* 37 1053
* 33 1055
+ 1091 1092
+ 1090 1093
+ 1094 14
= 1087 1095
imp 1096 18
imp 155 1097
imp 1098 18
imp 1099 18
imp 1079 1100
imp 1101 18
imp 1102 18
imp 124 1103
imp 1104 18
imp 1105 18
imp 122 1106
imp 1107 18
imp 1108 18
imp 111 1109
imp 1110 18
imp 1111 18
all 1112
imp 1113 18
imp 1114 18
all 1115
imp 1116 18
imp 1117 18
all 1118
imp 1119 18
imp 1120 18
all 1121
imp 1122 18
imp 1123 18
all 1124
imp 1125 18
imp 1126 18
all 1127
imp 1128 18
imp 1129 18
all 1130
imp 1131 18
imp 1132 18
all 1133
imp 1134 18
imp 99 1135
imp 81 1136
imp 1052 1137
all 1138
all 1139
all 1140
imp 1141 18
imp 1048 1142
imp 1143 18
imp 1144 18
imp 31 1145
imp 1146 18
imp 1147 18
all 1148
imp 1149 18
imp 1150 18
all 1151
imp 1152 18
= 391 38
= 270 22
= 100 12
= 112 14
imp 1157 18
imp 1156 1158
imp 1159 18
imp 1160 18
imp 1155 1161
imp 1162 18
imp 1163 18
imp 1154 1164
imp 1165 18
imp 1153 1166
all 1167
all 1168
all 1169
all 1170
imp 1032 1171
imp 1027 1172
imp 1173 18
imp 1026 1174
imp 1175 18
= 112 0
s 604
* 1178 14
s 1179
= 46 1180
imp 1181 18
all 1182
imp 1183 18
* 12 1180
+ 1185 44
= 22 1186
imp 1187 18
all 1188
imp 1189 18
imp 1190 18
imp 1184 1191
imp 1192 18
= 60 829
imp 1194 18
all 1195
imp 1196 18
imp 1197 1009
all 1198
all 1199
all 1200
imp 1201 18
imp 1193 1202
imp 1203 18
imp 1204 18
imp 31 1205
imp 1206 18
imp 1207 18
all 1208
imp 1209 18
imp 1210 18
all 1211
imp 1212 18
imp 1177 1213
= 100 0
= 1028 100
imp 1216 18
all 1217
imp 1218 18
s 829
* 1220 14
s 1221
= 46 1222
imp 1223 18
all 1224
imp 1225 18
* 12 1222
+ 1227 44
= 22 1228
imp 1229 18
all 1230
imp 1231 18
imp 1232 18
imp 1226 1233
imp 1234 18
= 60 131
imp 1236 18
all 1237
imp 1238 18
imp 1239 1137
all 1240
all 1241
all 1242
imp 1243 18
imp 1235 1244
imp 1245 18
imp 1246 18
imp 31 1247
imp 1248 18
imp 1249 18
all 1250
imp 1251 18
imp 1252 18
all 1253
imp 1254 18
= 33 12
= 37 14
imp 1257 18
imp 1256 1258
imp 1259 18
imp 1260 18
imp 538 1261
imp 1262 18
imp 1263 18
imp 537 1264
imp 1265 18
imp 1255 1266
all 1267
all 1268
all 1269
all 1270
imp 1219 1271
imp 1215 1272
imp 1273 18
imp 1214 1274
imp 1275 18
+ 604 100
s 1277
+ 1278 12
+ 391 270
= 1279 1280
imp 1281 18
all 1282
imp 1283 18
+ 32 14
s 1285
+ 1286 12
+ 33 22
= 1287 1288
imp 1289 18
all 1290
imp 1291 18
imp 1284 1292
imp 1276 1293
imp 1176 1294
imp 909 1295
imp 907 1296
imp 905 1297
imp 854 1298
imp 833 1299
imp 831 1300
imp 828 1301
all 1302
all 1303
all 1304
all 1305
all 1306
all 1307
all 1308
all 1309
all 1310
all 1311
all 1312
all 1313
all 1314
all 1315
all 1316
all 1317
all 1318
all 1319
imp 1292 1284
imp 1293 18
imp 1321 1322
imp 1323 18
imp 1276 1324
imp 1176 1325
imp 909 1326
imp 907 1327
imp 905 1328
imp 854 1329
imp 833 1330
imp 831 1331
imp 828 1332
all 1333
all 1334
all 1335
all 1336
all 1337
all 1338
all 1339
all 1340
all 1341
all 1342
all 1343
all 1344
all 1345
all 1346
all 1347
all 1348
all 1349
all 1350
* 101 32
= 1352 0
* 100 100
* 112 112
+ 1354 1355
* 101 101
* 32 32
+ 1357 1358
* 270 1359
* 32 101
+ 1361 1352
* 391 1362
+ 1360 1363
+ 1356 1364
+ 1365 0
* 112 100
+ 1367 908
* 391 1359
* 270 1362
+ 1369 1370
+ 1368 1371
+ 1372 1
= 1366 1373
+ 1 100
s 1375
+ 1376 12
= 1377 270
imp 1378 18
all 1379
imp 1380 18
+ 254 12
= 1382 112
imp 1383 18
all 1384
imp 1385 18
* 408 679
* 829 682
+ 1387 1388
+ 676 1389
+ 1390 0
* 829 679
* 408 682
+ 1392 1393
+ 688 1394
+ 1395 1
= 1391 1396
+ 408 612
+ 1398 12
= 1399 39
imp 1400 18
all 1401
imp 1402 18
imp 885 1403
imp 1397 1404
imp 155 1405
imp 124 1406
all 1407
all 1408
all 1409
all 1410
imp 1411 18
imp 1386 1412
imp 1413 18
imp 1414 18
imp 1381 1415
imp 1416 18
= 37 0
s 112
* 1419 14
s 1420
= 46 1421
imp 1422 18
all 1423
imp 1424 18
* 12 1421
+ 1426 44
= 22 1427
imp 1428 18
all 1429
imp 1430 18
imp 1431 18
imp 1425 1432
imp 1433 18
= 60 391
imp 1435 18
all 1436
imp 1437 18
+ 449 285
* 415 161
* 277 169
+ 1440 1441
+ 1439 1442
+ 1443 22
+ 441 275
* 277 161
* 415 169
+ 1446 1447
+ 1445 1448
+ 1449 38
= 1444 1450
+ 425 299
+ 129 1452
+ 1453 12
+ 420 294
+ 147 1455
+ 1456 14
= 1454 1457
imp 1458 18
imp 155 1459
imp 1460 18
imp 1461 18
imp 1451 1462
imp 1463 18
imp 1464 18
imp 124 1465
imp 1466 18
imp 1467 18
imp 122 1468
imp 1469 18
imp 1470 18
imp 111 1471
imp 1472 18
imp 1473 18
all 1474
imp 1475 18
imp 1476 18
all 1477
imp 1478 18
imp 1479 18
all 1480
imp 1481 18
imp 1482 18
all 1483
imp 1484 18
imp 1485 18
all 1486
imp 1487 18
imp 1488 18
all 1489
imp 1490 18
imp 1491 18
all 1492
imp 1493 18
imp 1494 18
all 1495
imp 1496 18
imp 99 1497
imp 81 1498
imp 1438 1499
all 1500
all 1501
all 1502
imp 1503 18
imp 1434 1504
imp 1505 18
imp 1506 18
imp 31 1507
imp 1508 18
imp 1509 18
all 1510
imp 1511 18
imp 1512 18
all 1513
imp 1514 18
imp 1418 1515
= 33 0
= 1028 33
imp 1518 18
all 1519
imp 1520 18
+ 452 424
* 930 1522
+ 444 419
* 418 1524
+ 1523 1525
+ 955 1526
+ 1527 22
* 418 1522
* 930 1524
+ 1529 1530
+ 962 1531
+ 1532 38
= 1528 1533
+ 432 448
+ 1535 936
+ 1536 12
+ 416 440
+ 1538 940
+ 1539 14
= 1537 1540
imp 1541 18
imp 155 1542
imp 1543 18
imp 1544 18
imp 1534 1545
imp 1546 18
imp 1547 18
imp 124 1548
imp 1549 18
imp 1550 18
imp 122 1551
imp 1552 18
imp 1553 18
imp 111 1554
imp 1555 18
imp 1556 18
all 1557
imp 1558 18
imp 1559 18
all 1560
imp 1561 18
imp 1562 18
all 1563
imp 1564 18
imp 1565 18
all 1566
imp 1567 18
imp 1568 18
all 1569
imp 1570 18
imp 1571 18
all 1572
imp 1573 18
imp 1574 18
all 1575
imp 1576 18
imp 1577 18
all 1578
imp 1579 18
imp 99 1580
imp 81 1581
imp 412 1582
all 1583
all 1584
all 1585
imp 1586 18
imp 525 1587
imp 1588 18
imp 1589 18
imp 31 1590
imp 1591 18
imp 1592 18
all 1593
imp 1594 18
imp 1595 18
all 1596
imp 1597 18
imp 1598 1266
all 1599
all 1600
all 1601
all 1602
imp 1521 1603
imp 1517 1604
imp 1605 18
imp 1516 1606
imp 1607 18
= 38 1
= 22 0
= 14 0
= 12 0
imp 1612 18
imp 1611 1613
imp 1614 18
imp 1615 18
imp 1610 1616
imp 1617 18
imp 1618 18
imp 1609 1619
imp 1620 18
+ 33 0
+ 37 0
= 1622 1623
imp 1621 1624
imp 1624 1621
imp 1626 18
imp 1625 1627
imp 1628 18
imp 1608 1629
imp 673 1630
imp 1417 1631
imp 1374 1632
imp 1353 1633
imp 909 1634
imp 907 1635
all 1636
all 1637
all 1638
all 1639
all 1640
all 1641
all 1642
all 1643
all 1644
all 1645
all 1646
all 1647
= 101 22
= 32 38
imp 1650 1261
imp 1651 18
imp 1652 18
imp 1649 1653
imp 1654 18
imp 1655 18
imp 1276 1656
imp 1176 1657
imp 909 1658
imp 907 1659
imp 905 1660
imp 854 1661
imp 833 1662
imp 831 1663
imp 828 1664
all 1665
all 1666
all 1667
all 1668
all 1669
all 1670
all 1671
all 1672
all 1673
all 1674
all 1675
all 1676
all 1677
all 1678
all 1679
all 1680
all 1681
all 1682
imp 1683 18
imp 1648 1684
imp 1685 18
imp 1686 18
imp 1351 1687
imp 1688 18
imp 1689 18
imp 1320 1690
imp 1691 18
imp 1692 18
imp 825 1693
imp 1694 18
imp 1683 1695
imp 1648 1696
imp 1351 1697
imp 1320 1698
imp 825 1699"
noncomputable def certificate : Peanis.Proof :=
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
imp 618 610
imp 619 40
imp 647 648
imp 649 40
imp 602 650
imp 499 651
imp 117 652
imp 113 653
imp 109 654
imp 34 655
imp 12 656
imp 8 657
imp 4 658
all 659
all 660
all 661
all 662
all 663
all 664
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
* 148 215
= 678 3
* 114 114
* 115 115
+ 680 681
* 148 148
* 215 215
+ 683 684
* 111 685
* 215 148
+ 687 678
* 110 688
+ 686 689
+ 682 690
+ 691 3
* 115 114
+ 693 116
* 110 685
* 111 688
+ 695 696
+ 694 697
+ 698 32
= 692 699
+ 32 114
s 701
+ 702 37
= 703 111
imp 704 40
all 705
imp 706 40
s 148
+ 708 37
= 709 115
imp 710 40
all 711
imp 712 40
* 6 63
* 5 67
+ 714 715
+ 59 716
+ 717 3
* 5 63
* 6 67
+ 719 720
+ 73 721
+ 722 32
= 718 723
+ 6 9
+ 725 37
= 726 91
imp 727 40
all 728
imp 729 40
imp 87 730
imp 724 731
imp 56 732
imp 53 733
all 734
all 735
all 736
all 737
imp 738 40
imp 713 739
imp 740 40
imp 741 40
imp 707 742
imp 743 40
* 187 83
= 745 3
= 83 3
s 115
* 748 54
s 749
= 355 750
imp 751 40
all 752
imp 753 40
* 37 750
+ 755 353
= 51 756
imp 757 40
all 758
imp 759 40
imp 760 40
imp 754 761
imp 762 40
= 174 110
imp 764 40
all 765
imp 766 40
v n22
* 148 768
* 215 65
+ 769 770
v n24
* 187 60
* 83 88
+ 773 774
* 772 775
v n23
* 83 60
* 187 88
+ 778 779
* 777 780
+ 776 781
+ 771 782
+ 783 51
* 215 768
* 148 65
+ 785 786
* 777 775
* 772 780
+ 788 789
+ 787 790
+ 791 50
= 784 792
* 148 60
* 215 88
+ 794 795
* 187 768
* 83 65
+ 797 798
+ 796 799
+ 800 37
* 215 60
* 148 88
+ 802 803
* 83 768
* 187 65
+ 805 806
+ 804 807
+ 808 54
= 801 809
imp 810 40
imp 56 811
imp 812 40
imp 813 40
imp 793 814
imp 815 40
imp 816 40
imp 53 817
imp 818 40
imp 819 40
imp 235 820
imp 821 40
imp 822 40
imp 225 823
imp 824 40
imp 825 40
all 826
imp 827 40
imp 828 40
all 829
imp 830 40
imp 831 40
all 832
imp 833 40
imp 834 40
all 835
imp 836 40
imp 837 40
all 838
imp 839 40
imp 840 40
all 841
imp 842 40
imp 843 40
all 844
imp 845 40
imp 846 40
all 847
imp 848 40
imp 214 849
imp 196 850
imp 767 851
all 852
all 853
all 854
imp 855 40
imp 763 856
imp 857 40
imp 858 40
imp 144 859
imp 860 40
imp 861 40
all 862
imp 863 40
imp 864 40
all 865
imp 866 40
imp 747 867
= 187 3
= 341 187
imp 870 40
all 871
imp 872 40
s 110
* 874 54
s 875
= 355 876
imp 877 40
all 878
imp 879 40
* 37 876
+ 881 353
= 51 882
imp 883 40
all 884
imp 885 40
imp 886 40
imp 880 887
imp 888 40
= 174 6
imp 890 40
all 891
imp 892 40
* 187 772
* 83 777
+ 894 895
* 236 896
* 83 772
* 187 777
+ 898 899
* 238 900
+ 897 901
+ 267 902
+ 903 51
* 238 896
* 236 900
+ 905 906
+ 275 907
+ 908 50
= 904 909
* 148 772
* 215 777
+ 911 912
+ 913 246
+ 914 37
* 215 772
* 148 777
+ 916 917
+ 918 251
+ 919 54
= 915 920
imp 921 40
imp 56 922
imp 923 40
imp 924 40
imp 910 925
imp 926 40
imp 927 40
imp 53 928
imp 929 40
imp 930 40
imp 235 931
imp 932 40
imp 933 40
imp 225 934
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
imp 951 40
all 952
imp 953 40
imp 954 40
all 955
imp 956 40
imp 957 40
all 958
imp 959 40
imp 214 960
imp 196 961
imp 893 962
all 963
all 964
all 965
imp 966 40
imp 889 967
imp 968 40
imp 969 40
imp 144 970
imp 971 40
imp 972 40
all 973
imp 974 40
imp 975 40
all 976
imp 977 40
imp 978 592
all 979
all 980
all 981
all 982
imp 873 983
imp 869 984
imp 985 40
imp 868 986
imp 987 40
= 50 32
= 51 3
= 54 3
= 37 3
imp 992 40
imp 991 993
imp 994 40
imp 995 40
imp 990 996
imp 997 40
imp 998 40
imp 989 999
imp 1000 40
+ 187 3
+ 83 3
= 1002 1003
imp 1001 1004
imp 1004 1001
imp 1006 40
imp 1005 1007
imp 1008 40
imp 988 1009
imp 746 1010
imp 744 1011
imp 700 1012
imp 679 1013
imp 117 1014
imp 113 1015
all 1016
all 1017
all 1018
all 1019
all 1020
all 1021
all 1022
all 1023
all 1024
all 1025
all 1026
all 1027
= 148 51
= 215 50
imp 1030 587
imp 1031 40
imp 1032 40
imp 1029 1033
imp 1034 40
imp 1035 40
imp 602 1036
imp 499 1037
imp 117 1038
imp 113 1039
imp 109 1040
imp 34 1041
imp 12 1042
imp 8 1043
imp 4 1044
all 1045
all 1046
all 1047
all 1048
all 1049
all 1050
all 1051
all 1052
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
imp 1063 40
imp 1028 1064
imp 1065 40
imp 1066 40
imp 677 1067
imp 1068 40
imp 1069 40
imp 646 1070
imp 1071 40
= 355 131
imp 1073 40
all 1074
imp 1075 40
+ 136 353
= 51 1077
imp 1078 40
all 1079
imp 1080 40
imp 1081 40
imp 1076 1082
imp 1083 40
= 174 3
imp 1085 40
all 1086
imp 1087 40
* 187 559
* 83 0
+ 1089 1090
* 768 1091
* 83 559
* 187 0
+ 1093 1094
* 65 1095
+ 1092 1096
+ 796 1097
+ 1098 51
* 65 1091
* 768 1095
+ 1100 1101
+ 804 1102
+ 1103 50
= 1099 1104
* 148 559
* 215 0
+ 1106 1107
+ 1108 775
+ 1109 37
* 215 559
* 148 0
+ 1111 1112
+ 1113 780
+ 1114 54
= 1110 1115
imp 1116 40
imp 56 1117
imp 1118 40
imp 1119 40
imp 1105 1120
imp 1121 40
imp 1122 40
imp 53 1123
imp 1124 40
imp 1125 40
imp 235 1126
imp 1127 40
imp 1128 40
imp 225 1129
imp 1130 40
imp 1131 40
all 1132
imp 1133 40
imp 1134 40
all 1135
imp 1136 40
imp 1137 40
all 1138
imp 1139 40
imp 1140 40
all 1141
imp 1142 40
imp 1143 40
all 1144
imp 1145 40
imp 1146 40
all 1147
imp 1148 40
imp 1149 40
all 1150
imp 1151 40
imp 1152 40
all 1153
imp 1154 40
imp 214 1155
imp 196 1156
imp 1088 1157
all 1158
all 1159
all 1160
imp 1161 40
imp 1084 1162
imp 1163 40
imp 1164 40
imp 144 1165
imp 1166 40
imp 1167 40
all 1168
imp 1169 40
imp 1170 40
all 1171
imp 1172 40
= 32 50
= 3 51
= 3 54
= 3 37
imp 1177 40
imp 1176 1178
imp 1179 40
imp 1180 40
imp 1175 1181
imp 1182 40
imp 1183 40
imp 1174 1184
imp 1185 40
imp 1173 1186
all 1187
all 1188
all 1189
all 1190
all 1191
all 1192
all 1193
all 1194
all 1195
all 1196
* 708 54
s 1198
= 355 1199
imp 1200 40
all 1201
imp 1202 40
* 37 1199
+ 1204 353
= 51 1205
imp 1206 40
all 1207
imp 1208 40
imp 1209 40
imp 1203 1210
imp 1211 40
= 174 111
imp 1213 40
all 1214
imp 1215 40
+ 786 802
+ 779 1093
* 777 1218
+ 774 1089
* 768 1220
+ 1219 1221
+ 1217 1222
+ 1223 51
+ 770 794
* 768 1218
* 777 1220
+ 1226 1227
+ 1225 1228
+ 1229 50
= 1224 1230
+ 803 1111
+ 806 778
+ 1232 1233
+ 1234 37
+ 795 1106
+ 798 773
+ 1236 1237
+ 1238 54
= 1235 1239
imp 1240 40
imp 56 1241
imp 1242 40
imp 1243 40
imp 1231 1244
imp 1245 40
imp 1246 40
imp 53 1247
imp 1248 40
imp 1249 40
imp 235 1250
imp 1251 40
imp 1252 40
imp 225 1253
imp 1254 40
imp 1255 40
all 1256
imp 1257 40
imp 1258 40
all 1259
imp 1260 40
imp 1261 40
all 1262
imp 1263 40
imp 1264 40
all 1265
imp 1266 40
imp 1267 40
all 1268
imp 1269 40
imp 1270 40
all 1271
imp 1272 40
imp 1273 40
all 1274
imp 1275 40
imp 1276 40
all 1277
imp 1278 40
imp 214 1279
imp 196 1280
imp 1216 1281
all 1282
all 1283
all 1284
imp 1285 40
imp 1212 1286
imp 1287 40
imp 1288 40
imp 144 1289
imp 1290 40
imp 1291 40
all 1292
imp 1293 40
imp 1294 40
all 1295
imp 1296 40
imp 1297 40
all 1298
imp 1299 40
imp 1300 40
all 1301
imp 1302 40
imp 1303 40
all 1304
imp 1305 40
imp 1306 40
all 1307
imp 1308 40
all 1309
all 1310
all 1311
all 1312
all 1313
all 1314
all 1315
= 156 876
imp 1317 40
all 1318
imp 1319 40
+ 881 154
= 51 1321
imp 1322 40
all 1323
imp 1324 40
imp 1325 40
imp 1320 1326
imp 1327 40
+ 274 916
+ 899 805
* 238 1330
+ 895 797
* 242 1332
+ 1331 1333
+ 1329 1334
+ 1335 51
+ 266 911
* 242 1330
* 238 1332
+ 1338 1339
+ 1337 1340
+ 1341 50
= 1336 1342
+ 917 785
+ 250 898
+ 1344 1345
+ 1346 37
+ 912 769
+ 245 894
+ 1348 1349
+ 1350 54
= 1347 1351
imp 1352 40
imp 56 1353
imp 1354 40
imp 1355 40
imp 1343 1356
imp 1357 40
imp 1358 40
imp 53 1359
imp 1360 40
imp 1361 40
imp 235 1362
imp 1363 40
imp 1364 40
imp 225 1365
imp 1366 40
imp 1367 40
all 1368
imp 1369 40
imp 1370 40
all 1371
imp 1372 40
imp 1373 40
all 1374
imp 1375 40
imp 1376 40
all 1377
imp 1378 40
imp 1379 40
all 1380
imp 1381 40
imp 1382 40
all 1383
imp 1384 40
imp 1385 40
all 1386
imp 1387 40
imp 1388 40
all 1389
imp 1390 40
imp 214 1391
imp 196 1392
imp 893 1393
all 1394
all 1395
all 1396
imp 1397 40
imp 1328 1398
imp 1399 40
imp 1400 40
imp 144 1401
imp 1402 40
imp 1403 40
all 1404
imp 1405 40
imp 1406 40
all 1407
imp 1408 40
imp 889 1398
imp 1410 40
imp 1411 40
imp 144 1412
imp 1413 40
imp 1414 40
all 1415
imp 1416 40
imp 1417 40
all 1418
imp 1419 40
= 187 54
= 83 37
imp 1422 40
imp 1421 1423
imp 1424 40
imp 1425 40
imp 581 1426
imp 1427 40
imp 1428 40
imp 580 1429
imp 1430 40
imp 1420 1431
imp 1409 1432
all 1433
all 1434
all 1435
all 1436
all 1437
all 1438
all 1439
all 1440
all 1441
all 1442
all 1443
all 1444
all 1445
all 1446
all 1447
s 874
* 1449 54
s 1450
= 355 1451
imp 1452 40
all 1453
imp 1454 40
* 37 1451
+ 1456 353
= 51 1457
imp 1458 40
all 1459
imp 1460 40
imp 1461 40
imp 1455 1462
imp 1463 40
= 174 157
imp 1465 40
all 1466
imp 1467 40
imp 1468 1393
all 1469
all 1470
all 1471
imp 1472 40
imp 1464 1473
imp 1474 40
imp 1475 40
imp 144 1476
imp 1477 40
imp 1478 40
all 1479
imp 1480 40
imp 1481 40
all 1482
imp 1483 40
* 148 10
* 215 110
+ 1485 1486
* 187 111
* 83 114
+ 1488 1489
* 6 1490
* 83 111
* 187 114
+ 1492 1493
* 9 1494
+ 1491 1495
+ 1487 1496
+ 1497 51
* 215 10
* 148 110
+ 1499 1500
* 9 1490
* 6 1494
+ 1502 1503
+ 1501 1504
+ 1505 50
= 1498 1506
* 148 111
* 215 114
+ 1508 1509
* 187 10
* 83 110
+ 1511 1512
+ 1510 1513
+ 1514 37
* 215 111
* 148 114
+ 1516 1517
* 83 10
* 187 110
+ 1519 1520
+ 1518 1521
+ 1522 54
= 1515 1523
imp 1524 40
imp 56 1525
imp 1526 40
imp 1527 40
imp 1507 1528
imp 1529 40
imp 1530 40
imp 53 1531
imp 1532 40
imp 1484 1533
imp 1409 1534
all 1535
all 1536
all 1537
all 1538
all 1539
all 1540
all 1541
all 1542
all 1543
all 1544
all 1545
all 1546
all 1547
all 1548
all 1549
* 83 63
* 187 67
+ 1551 1552
+ 59 1553
+ 1554 3
* 187 63
* 83 67
+ 1556 1557
+ 73 1558
+ 1559 32
= 1555 1560
* 114 63
* 111 67
+ 1562 1563
+ 59 1564
+ 1565 3
* 111 63
* 114 67
+ 1567 1568
+ 73 1569
+ 1570 32
= 1566 1571
imp 1572 40
imp 56 1573
imp 1574 40
imp 1575 40
imp 53 1576
imp 1577 40
imp 1297 1578
all 1579
all 1580
all 1581
all 1582
all 1583
imp 1561 1584
imp 56 1585
imp 53 1586
imp 746 1587
all 1588
all 1589
all 1590
all 1591
all 1592
all 1593
= 174 83
imp 1595 40
all 1596
imp 1597 40
imp 1297 1598
all 1599
all 1600
all 1601
all 1602
all 1603
imp 1598 1604
imp 1561 1605
imp 56 1606
imp 53 1607
imp 746 1608
all 1609
all 1610
all 1611
all 1612
all 1613
all 1614
= 198 51
imp 1616 40
all 1617
imp 1618 40
s 708
* 1620 54
s 1621
= 355 1622
imp 1623 40
all 1624
imp 1625 40
* 37 1622
+ 1627 353
= 51 1628
imp 1629 40
all 1630
imp 1631 40
imp 1632 40
imp 1626 1633
imp 1634 40
s 111
= 174 1636
imp 1637 40
all 1638
imp 1639 40
imp 1640 1281
all 1641
all 1642
all 1643
imp 1644 40
imp 1635 1645
imp 1646 40
imp 1647 40
imp 144 1648
imp 1649 40
imp 1650 40
all 1651
imp 1652 40
imp 1653 40
all 1654
imp 1655 40
imp 1656 1619
all 1657
all 1658
all 1659
all 1660
all 1661
imp 1619 1662
imp 1598 1663
imp 1561 1664
imp 56 1665
imp 53 1666
imp 746 1667
all 1668
all 1669
all 1670
all 1671
all 1672
all 1673
imp 1674 40
imp 1615 1675
imp 1676 40
imp 1677 40
imp 1594 1678
imp 1679 40
imp 1680 40
imp 1550 1681
imp 1682 40
imp 1683 40
imp 1448 1684
imp 1685 40
imp 1686 40
imp 1316 1687
imp 1688 40
imp 1689 40
imp 1197 1690
imp 1691 40
hyp
mp 1692 1693 1693
mp 646 1693 1693
mp 677 1693 1693
mp 1028 1693 1693
mp 1063 1697 1693
intro 1698
mp 1066 1696 1699
intro 1700
mp 1069 1695 1701
intro 1702
mp 1072 1694 1703
intro 1704
intro 1705
intro 1706
intro 1707
intro 1708
intro 1709"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (Peanis.negative target).denote Peanis.emptyEnv :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (Peanis.translate target).denote Peanis.emptyEnv :=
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
