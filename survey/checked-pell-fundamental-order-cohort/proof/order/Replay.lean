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
+ 126 37
+ 51 54
= 127 128
imp 129 40
all 130
imp 131 40
imp 125 132
imp 86 133
imp 119 134
imp 56 135
imp 53 136
imp 108 137
imp 34 138
imp 12 139
imp 8 140
imp 4 141
all 142
all 143
all 144
all 145
all 146
all 147
all 148
all 149
all 150
all 151
+ 1 5
+ 153 37
= 154 90
imp 155 40
all 156
imp 157 40
imp 86 158
imp 79 159
imp 56 160
imp 53 161
all 162
all 163
all 164
all 165
imp 166 40
imp 125 167
imp 168 40
imp 169 40
imp 86 170
imp 171 40
+ 5 6
+ 50 51
= 173 174
+ 9 10
+ 54 37
= 176 177
imp 178 40
imp 175 179
imp 180 40
imp 172 181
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
imp 152 201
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
imp 191 367
all 455
all 456
imp 177 89
imp 458 195
all 459
all 460
s 133
+ 462 1
= 463 135
imp 464 89
all 465
imp 466 89
imp 108 467
imp 395 468
all 469
all 470
all 471
all 472
s 268
+ 474 1
* 6 6
= 475 476
imp 477 89
all 478
imp 479 89
all 480
= 396 222
imp 482 89
all 483
imp 484 89
* 127 326
+ 51 486
= 325 487
* 127 269
+ 51 489
= 268 490
= 128 17
imp 492 89
all 493
imp 494 89
imp 495 121
imp 491 496
imp 488 497
imp 485 498
all 499
all 500
all 501
all 502
all 503
v n9
v n8
* 505 506
= 507 0
* 238 240
= 509 0
* 238 238
* 240 240
+ 511 512
* 222 222
* 127 127
+ 514 515
* 506 516
* 127 222
+ 518 429
* 505 519
+ 517 520
+ 513 521
+ 522 0
* 240 238
+ 524 509
* 505 516
* 506 519
+ 526 527
+ 525 528
+ 529 51
= 523 530
+ 51 238
s 532
+ 533 1
= 534 506
imp 535 89
all 536
imp 537 89
v n12
* 539 270
v n13
* 541 272
+ 540 542
+ 327 543
+ 544 0
* 541 270
* 539 272
+ 546 547
+ 334 548
+ 549 51
= 545 550
v n11
+ 539 552
+ 553 1
= 554 224
imp 555 89
all 556
imp 557 89
imp 437 558
imp 551 559
imp 267 560
imp 324 561
all 562
all 563
all 564
all 565
imp 566 89
imp 443 567
imp 568 89
imp 569 89
imp 538 570
imp 571 89
* 506 270
* 505 272
+ 573 574
+ 327 575
+ 576 0
* 505 270
* 506 272
+ 578 579
+ 334 580
+ 581 51
= 577 582
+ 506 238
+ 584 1
= 585 224
imp 586 89
all 587
imp 588 89
imp 437 589
imp 583 590
imp 267 591
imp 324 592
imp 572 593
imp 531 594
imp 430 595
imp 510 596
imp 508 597
all 598
all 599
all 600
all 601
all 602
all 603
all 604
all 605
all 606
all 607
+ 241 1
= 609 18
imp 610 89
all 611
imp 612 89
imp 367 613
imp 437 614
imp 583 615
imp 267 616
imp 324 617
imp 572 618
imp 531 619
imp 430 620
imp 510 621
imp 508 622
all 623
all 624
all 625
all 626
all 627
all 628
all 629
all 630
all 631
all 632
imp 551 590
imp 267 634
imp 324 635
all 636
all 637
all 638
all 639
imp 640 89
imp 367 641
imp 642 89
imp 643 89
imp 437 644
imp 645 89
+ 238 240
= 647 341
+ 222 127
= 649 8
imp 650 89
imp 648 651
imp 652 89
imp 646 653
imp 583 654
imp 267 655
imp 324 656
imp 572 657
imp 531 658
imp 430 659
imp 510 660
imp 508 661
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
hyp
mp 633 673 673
mp 672 674 673
intro 675
intro 676
+ 224 1
= 678 584
imp 679 89
all 680
imp 681 89
+ 505 506
+ 683 1
= 684 5
imp 685 89
all 686
imp 687 89
= 8 683
imp 689 89
all 690
imp 691 89
= 584 1
imp 692 693
imp 688 694
spec 205 647 673
spec 695 341 696
v n10
* 698 505
= 699 0
* 506 238
= 701 0
* 240 222
= 703 0
* 506 506
+ 705 511
+ 512 514
* 505 707
* 222 240
+ 709 703
* 698 710
+ 708 711
+ 706 712
+ 713 0
* 238 506
+ 715 701
* 698 707
* 505 710
+ 717 718
+ 716 719
+ 720 51
= 714 721
+ 51 506
s 723
+ 724 1
= 725 505
imp 726 89
all 727
imp 728 89
s 240
+ 730 1
= 731 238
imp 732 89
all 733
imp 734 89
v n14
* 736 272
+ 546 737
+ 327 738
+ 739 0
* 736 270
+ 741 542
+ 334 742
+ 743 51
= 740 744
+ 541 539
+ 746 1
= 747 224
imp 748 89
all 749
imp 750 89
imp 437 751
imp 745 752
imp 267 753
imp 324 754
all 755
all 756
all 757
all 758
imp 759 89
imp 735 760
imp 761 89
imp 762 89
imp 729 763
imp 764 89
* 127 112
= 766 0
= 70 0
+ 515 325
+ 326 269
* 505 770
* 1 17
+ 772 70
* 698 773
+ 771 774
+ 769 775
+ 776 0
* 112 127
+ 778 766
* 698 770
* 505 773
+ 780 781
+ 779 782
+ 783 51
= 777 784
+ 51 127
s 786
+ 787 1
= 788 222
imp 789 89
all 790
imp 791 89
= 684 649
imp 793 89
all 794
imp 795 89
imp 792 796
imp 785 797
imp 768 798
imp 767 799
imp 765 800
imp 722 801
imp 704 802
imp 702 803
imp 700 804
* 552 698
= 806 0
* 505 505
+ 808 705
* 698 513
* 552 525
+ 810 811
+ 809 812
+ 813 0
* 506 505
+ 815 507
* 552 513
* 698 525
+ 817 818
+ 816 819
+ 820 51
= 814 821
+ 51 505
s 823
+ 824 1
= 825 698
imp 826 89
all 827
imp 828 89
s 238
+ 830 1
= 831 506
imp 832 89
all 833
imp 834 89
v n15
* 836 272
+ 741 837
+ 327 838
+ 839 0
* 836 270
+ 841 737
+ 334 842
+ 843 51
= 840 844
+ 736 541
+ 846 1
= 847 224
imp 848 89
all 849
imp 850 89
imp 437 851
imp 845 852
imp 267 853
imp 324 854
all 855
all 856
all 857
all 858
imp 859 89
imp 835 860
imp 861 89
imp 862 89
imp 829 863
imp 864 89
* 698 270
* 552 272
+ 866 867
+ 516 868
+ 869 0
* 552 270
* 698 272
+ 871 872
+ 519 873
+ 874 51
= 870 875
+ 51 222
s 877
+ 878 1
= 879 240
imp 880 89
all 881
imp 882 89
+ 698 505
+ 884 1
= 885 241
imp 886 89
all 887
imp 888 89
imp 883 889
imp 876 890
imp 267 891
imp 430 892
imp 865 893
imp 822 894
imp 510 895
imp 508 896
imp 807 897
all 898
* 539 552
= 900 0
* 698 698
+ 902 808
* 552 706
* 539 716
+ 904 905
+ 903 906
+ 907 0
* 505 698
+ 909 699
* 539 706
* 552 716
+ 911 912
+ 910 913
+ 914 51
= 908 915
+ 51 698
s 917
+ 918 1
= 919 552
imp 920 89
all 921
imp 922 89
s 506
+ 924 1
= 925 505
imp 926 89
all 927
imp 928 89
v n16
* 930 272
+ 841 931
+ 327 932
+ 933 0
* 930 270
+ 935 837
+ 334 936
+ 937 51
= 934 938
+ 836 736
+ 940 1
= 941 224
imp 942 89
all 943
imp 944 89
imp 437 945
imp 939 946
imp 267 947
imp 324 948
all 949
all 950
all 951
all 952
imp 953 89
imp 929 954
imp 955 89
imp 956 89
imp 923 957
imp 958 89
= 305 0
+ 512 326
+ 871 547
+ 961 962
+ 963 0
* 17 240
+ 965 305
+ 540 867
+ 966 967
+ 968 51
= 964 969
= 433 238
imp 971 89
all 972
imp 973 89
+ 552 698
+ 975 1
= 976 243
imp 977 89
all 978
imp 979 89
imp 974 980
imp 970 981
imp 267 982
imp 960 983
imp 959 984
imp 916 985
imp 702 986
imp 700 987
imp 901 988
all 989
all 990
* 541 539
= 992 0
* 552 552
+ 994 902
* 539 809
* 541 816
+ 996 997
+ 995 998
+ 999 0
* 698 552
+ 1001 806
* 541 809
* 539 816
+ 1003 1004
+ 1002 1005
+ 1006 51
= 1000 1007
+ 51 552
s 1009
+ 1010 1
= 1011 539
imp 1012 89
all 1013
imp 1014 89
s 505
+ 1016 1
= 1017 698
imp 1018 89
all 1019
imp 1020 89
v n17
* 1022 272
+ 935 1023
+ 327 1024
+ 1025 0
* 1022 270
+ 1027 931
+ 334 1028
+ 1029 51
= 1026 1030
+ 930 836
+ 1032 1
= 1033 224
imp 1034 89
all 1035
imp 1036 89
imp 437 1037
imp 1031 1038
imp 267 1039
imp 324 1040
all 1041
all 1042
all 1043
all 1044
imp 1045 89
imp 1021 1046
imp 1047 89
imp 1048 89
imp 1015 1049
imp 1050 89
imp 1051 562
imp 1008 1052
imp 508 1053
imp 807 1054
imp 993 1055
all 1056
all 1057
all 1058
* 736 541
= 1060 0
* 698 127
= 1062 0
* 539 539
+ 1064 994
+ 902 515
* 541 1066
* 127 698
+ 1068 1062
* 736 1069
+ 1067 1070
+ 1065 1071
+ 1072 0
* 552 539
+ 1074 900
* 736 1066
* 541 1069
+ 1076 1077
+ 1075 1078
+ 1079 51
= 1073 1080
+ 51 539
s 1082
+ 1083 1
= 1084 541
imp 1085 89
all 1086
imp 1087 89
= 439 552
imp 1089 89
all 1090
imp 1091 89
v n18
* 1093 272
+ 1027 1094
+ 327 1095
+ 1096 0
* 1093 270
+ 1098 1023
+ 334 1099
+ 1100 51
= 1097 1101
+ 1022 930
+ 1103 1
= 1104 224
imp 1105 89
all 1106
imp 1107 89
imp 437 1108
imp 1102 1109
imp 267 1110
imp 324 1111
all 1112
all 1113
all 1114
all 1115
imp 1116 89
imp 1092 1117
imp 1118 89
imp 1119 89
imp 1088 1120
imp 1121 89
imp 1122 755
imp 1081 1123
imp 1063 1124
imp 901 1125
imp 1061 1126
all 1127
all 1128
all 1129
all 1130
* 836 736
= 1132 0
* 541 541
+ 1134 1064
* 736 516
* 836 519
+ 1136 1137
+ 1135 1138
+ 1139 0
* 539 541
+ 1141 992
* 836 516
* 736 519
+ 1143 1144
+ 1142 1145
+ 1146 51
= 1140 1147
+ 51 541
s 1149
+ 1150 1
= 1151 736
imp 1152 89
all 1153
imp 1154 89
v n19
* 1156 272
+ 1098 1157
+ 327 1158
+ 1159 0
* 1156 270
+ 1161 1094
+ 334 1162
+ 1163 51
= 1160 1164
+ 1093 1022
+ 1166 1
= 1167 224
imp 1168 89
all 1169
imp 1170 89
imp 437 1171
imp 1165 1172
imp 267 1173
imp 324 1174
all 1175
all 1176
all 1177
all 1178
imp 1179 89
imp 443 1180
imp 1181 89
imp 1182 89
imp 1155 1183
imp 1184 89
imp 1185 855
imp 1148 1186
imp 430 1187
imp 993 1188
imp 1133 1189
all 1190
all 1191
all 1192
all 1193
all 1194
* 930 836
= 1196 0
* 736 240
= 1198 0
* 736 736
+ 1200 512
* 930 519
+ 1143 1202
+ 1201 1203
+ 1204 0
* 240 736
+ 1206 1198
* 930 516
+ 1208 1137
+ 1207 1209
+ 1210 51
= 1205 1211
= 534 836
imp 1213 89
all 1214
imp 1215 89
v n20
* 1217 272
+ 1161 1218
+ 327 1219
+ 1220 0
* 1217 270
+ 1222 1157
+ 334 1223
+ 1224 51
= 1221 1225
+ 1156 552
+ 1227 1
= 1228 224
imp 1229 89
all 1230
imp 1231 89
imp 437 1232
imp 1226 1233
imp 267 1234
imp 324 1235
all 1236
all 1237
all 1238
all 1239
imp 1240 89
imp 443 1241
imp 1242 89
imp 1243 89
imp 1216 1244
imp 1245 89
+ 836 238
+ 1247 1
= 1248 224
imp 1249 89
all 1250
imp 1251 89
imp 437 1252
imp 939 1253
imp 267 1254
imp 324 1255
imp 1246 1256
imp 1212 1257
imp 430 1258
imp 1199 1259
imp 1197 1260
all 1261
all 1262
all 1263
all 1264
all 1265
all 1266
* 1022 930
= 1268 0
* 1022 519
+ 1208 1270
+ 513 1271
+ 1272 0
* 1022 516
+ 1274 1202
+ 525 1275
+ 1276 51
= 1273 1277
v n21
* 1279 272
+ 1222 1280
+ 327 1281
+ 1282 0
* 1279 270
+ 1284 1218
+ 334 1285
+ 1286 51
= 1283 1287
imp 1288 559
imp 267 1289
imp 324 1290
all 1291
all 1292
all 1293
all 1294
imp 1295 89
imp 443 1296
imp 1297 89
imp 1298 89
imp 538 1299
imp 1300 89
imp 1031 590
imp 267 1302
imp 324 1303
imp 1301 1304
imp 1278 1305
imp 430 1306
imp 510 1307
imp 1269 1308
all 1309
all 1310
all 1311
all 1312
all 1313
all 1314
all 1315
* 1093 506
= 1317 0
* 1093 519
+ 517 1319
+ 513 1320
+ 1321 0
* 1093 516
+ 1323 527
+ 525 1324
+ 1325 51
= 1322 1326
v n22
* 1328 272
+ 540 1329
+ 327 1330
+ 1331 0
* 1328 270
+ 1333 547
+ 334 1334
+ 1335 51
= 1332 1336
imp 1337 559
imp 267 1338
imp 324 1339
all 1340
all 1341
all 1342
all 1343
imp 1344 89
imp 443 1345
imp 1346 89
imp 1347 89
imp 538 1348
imp 1349 89
+ 573 1094
+ 327 1351
+ 1352 0
+ 1098 579
+ 334 1354
+ 1355 51
= 1353 1356
imp 1357 590
imp 267 1358
imp 324 1359
imp 1350 1360
imp 1327 1361
imp 430 1362
imp 510 1363
imp 1318 1364
all 1365
all 1366
all 1367
all 1368
all 1369
all 1370
all 1371
all 1372
spec 607 505 673
spec 1373 506 1374
spec 1316 238 1375
spec 1267 240 1376
spec 1195 222 1377
spec 1131 127 1378
spec 1059 112 1379
spec 991 17 1380
spec 899 5 1381
spec 805 1 1382
mp 508 1383 673
mp 510 1384 673
mp 430 1385 673
mp 531 1386 673
mp 572 1387 673
mp 324 1388 673
mp 267 1389 673
mp 583 1390 673
mp 437 1391 673
mp 589 697 1392
= 69 0
+ 326 268
* 505 1395
* 5 17
+ 1397 69
* 698 1398
+ 1396 1399
+ 769 1400
+ 1401 0
* 698 1395
* 505 1398
+ 1403 1404
+ 779 1405
+ 1406 51
= 1402 1407
= 160 112
imp 1409 89
all 1410
imp 1411 89
= 684 224
imp 1413 89
all 1414
imp 1415 89
imp 437 1416
imp 745 1417
imp 267 1418
imp 324 1419
all 1420
all 1421
all 1422
all 1423
imp 1424 89
imp 1412 1425
imp 1426 89
imp 1427 89
imp 792 1428
imp 1429 89
* 240 1
= 1431 0
+ 512 269
* 505 1433
* 1 240
+ 1435 1431
* 698 1436
+ 1434 1437
+ 706 1438
+ 1439 0
* 698 1433
* 505 1436
+ 1441 1442
+ 716 1443
+ 1444 51
= 1440 1445
+ 649 1
= 1447 683
imp 1448 89
all 1449
imp 1450 89
imp 729 1451
imp 1446 1452
imp 1432 1453
imp 702 1454
imp 1430 1455
imp 1408 1456
imp 1394 1457
imp 767 1458
imp 700 1459
* 698 327
* 552 334
+ 1461 1462
+ 516 1463
+ 1464 0
* 552 327
* 698 334
+ 1466 1467
+ 519 1468
+ 1469 51
= 1465 1470
s 112
+ 1472 1
= 1473 127
imp 1474 89
all 1475
imp 1476 89
= 885 224
imp 1478 89
all 1479
imp 1480 89
imp 437 1481
imp 845 1482
imp 267 1483
imp 324 1484
all 1485
all 1486
all 1487
all 1488
imp 1489 89
imp 1477 1490
imp 1491 89
imp 1492 89
imp 883 1493
imp 1494 89
+ 809 868
+ 1496 0
+ 816 873
+ 1498 51
= 1497 1499
= 609 884
imp 1501 89
all 1502
imp 1503 89
imp 829 1504
imp 1500 1505
imp 267 1506
imp 508 1507
imp 1495 1508
imp 1471 1509
imp 324 1510
imp 430 1511
imp 807 1512
all 1513
* 552 769
* 539 779
+ 1515 1516
+ 707 1517
+ 1518 0
* 539 769
* 552 779
+ 1520 1521
+ 710 1522
+ 1523 51
= 1519 1524
+ 51 240
s 1526
+ 1527 1
= 1528 238
imp 1529 89
all 1530
imp 1531 89
= 391 222
imp 1533 89
all 1534
imp 1535 89
= 976 224
imp 1537 89
all 1538
imp 1539 89
imp 437 1540
imp 939 1541
imp 267 1542
imp 324 1543
all 1544
all 1545
all 1546
all 1547
imp 1548 89
imp 1536 1549
imp 1550 89
imp 1551 89
imp 1532 1552
imp 1553 89
* 698 17
= 1555 0
+ 902 326
+ 1557 962
+ 1558 0
* 17 698
+ 1560 1555
+ 1561 967
+ 1562 51
= 1559 1563
= 433 552
imp 1565 89
all 1566
imp 1567 89
+ 647 1
+ 552 112
= 1569 1570
imp 1571 89
all 1572
imp 1573 89
imp 1568 1574
imp 1564 1575
imp 267 1576
imp 1556 1577
imp 1554 1578
imp 1525 1579
imp 767 1580
imp 704 1581
imp 901 1582
all 1583
all 1584
* 539 516
* 541 519
+ 1586 1587
+ 513 1588
+ 1589 0
* 541 516
* 539 519
+ 1591 1592
+ 525 1593
+ 1594 51
= 1590 1595
imp 1031 559
imp 267 1597
imp 324 1598
all 1599
all 1600
all 1601
all 1602
imp 1603 89
imp 443 1604
imp 1605 89
imp 1606 89
imp 538 1607
imp 1608 89
imp 1609 636
imp 1596 1610
imp 430 1611
imp 510 1612
imp 993 1613
all 1614
all 1615
all 1616
* 240 127
= 1618 0
+ 512 515
* 541 1620
* 127 240
+ 1622 1618
* 736 1623
+ 1621 1624
+ 706 1625
+ 1626 0
* 736 1620
* 541 1623
+ 1628 1629
+ 716 1630
+ 1631 51
= 1627 1632
= 439 238
imp 1634 89
all 1635
imp 1636 89
imp 1102 752
imp 267 1638
imp 324 1639
all 1640
all 1641
all 1642
all 1643
imp 1644 89
imp 1637 1645
imp 1646 89
imp 1647 89
imp 729 1648
imp 1649 89
imp 1650 1420
imp 1633 1651
imp 1619 1652
imp 702 1653
imp 1061 1654
all 1655
all 1656
all 1657
all 1658
+ 809 1138
+ 1660 0
+ 816 1145
+ 1662 51
= 1661 1663
imp 1165 852
imp 267 1665
imp 324 1666
all 1667
all 1668
all 1669
all 1670
imp 1671 89
imp 443 1672
imp 1673 89
imp 1674 89
imp 829 1675
imp 1676 89
imp 1677 1485
imp 1664 1678
imp 430 1679
imp 508 1680
imp 1133 1681
all 1682
all 1683
all 1684
all 1685
all 1686
* 698 240
= 1688 0
+ 902 512
+ 1690 1203
+ 1691 0
* 240 698
+ 1693 1688
+ 1694 1209
+ 1695 51
= 1692 1696
= 534 552
imp 1698 89
all 1699
imp 1700 89
+ 836 552
+ 1702 1
= 1703 224
imp 1704 89
all 1705
imp 1706 89
imp 437 1707
imp 1226 1708
imp 267 1709
imp 324 1710
all 1711
all 1712
all 1713
all 1714
imp 1715 89
imp 443 1716
imp 1717 89
imp 1718 89
imp 1701 1719
imp 1720 89
+ 552 238
+ 1722 1
= 1723 224
imp 1724 89
all 1725
imp 1726 89
imp 437 1727
imp 939 1728
imp 267 1729
imp 324 1730
imp 1721 1731
imp 1697 1732
imp 430 1733
imp 1689 1734
imp 1197 1735
all 1736
all 1737
all 1738
all 1739
all 1740
all 1741
spec 1316 112 1375
spec 1742 17 1743
spec 1687 5 1744
spec 1659 1 1745
spec 1617 238 1746
spec 1585 240 1747
spec 1514 222 1748
spec 1460 127 1749
mp 508 1750 673
mp 324 1751 673
mp 267 1752 673
mp 583 1753 673
mp 646 1754 673
mp 510 1755 673
mp 430 1756 673
mp 531 1757 673
mp 538 1758 673
mp 682 1393 1759
mp 648 673 1760
= 19 241
imp 1762 89
all 1763
imp 1764 89
= 1569 5
imp 1766 89
all 1767
imp 1768 89
= 8 647
imp 1770 89
all 1771
imp 1772 89
= 241 1
imp 1773 1774
imp 1769 1775
spec 205 649 673
spec 1776 8 1777
= 7 112
imp 1779 89
all 1780
imp 1781 89
= 1569 135
imp 1783 89
all 1784
imp 1785 89
imp 1782 1786
imp 792 1787
imp 785 1788
imp 768 1789
imp 767 1790
imp 765 1791
imp 722 1792
imp 704 1793
imp 702 1794
imp 700 1795
= 585 18
imp 1797 89
all 1798
imp 1799 89
imp 367 1800
imp 883 1801
imp 876 1802
imp 267 1803
imp 430 1804
imp 865 1805
imp 822 1806
imp 510 1807
imp 508 1808
imp 807 1809
all 1810
= 684 18
imp 1812 89
all 1813
imp 1814 89
imp 367 1815
imp 974 1816
imp 970 1817
imp 267 1818
imp 960 1819
imp 959 1820
imp 916 1821
imp 702 1822
imp 700 1823
imp 901 1824
all 1825
all 1826
= 885 18
imp 1828 89
all 1829
imp 1830 89
imp 367 1831
imp 437 1832
imp 551 1833
imp 267 1834
imp 324 1835
imp 1051 1836
imp 1008 1837
imp 508 1838
imp 807 1839
imp 993 1840
all 1841
all 1842
all 1843
+ 552 222
+ 1845 1
= 1846 18
imp 1847 89
all 1848
imp 1849 89
imp 367 1850
imp 437 1851
imp 745 1852
imp 267 1853
imp 324 1854
imp 1122 1855
imp 1081 1856
imp 1063 1857
imp 901 1858
imp 1061 1859
all 1860
all 1861
all 1862
all 1863
imp 845 615
imp 267 1865
imp 324 1866
imp 1185 1867
imp 1148 1868
imp 430 1869
imp 993 1870
imp 1133 1871
all 1872
all 1873
all 1874
all 1875
all 1876
imp 939 615
imp 267 1878
imp 324 1879
imp 1246 1880
imp 1212 1881
imp 430 1882
imp 1199 1883
imp 1197 1884
all 1885
all 1886
all 1887
all 1888
all 1889
all 1890
imp 1031 615
imp 267 1892
imp 324 1893
imp 1301 1894
imp 1278 1895
imp 430 1896
imp 510 1897
imp 1269 1898
all 1899
all 1900
all 1901
all 1902
all 1903
all 1904
all 1905
imp 1357 615
imp 267 1907
imp 324 1908
imp 1350 1909
imp 1327 1910
imp 430 1911
imp 510 1912
imp 1318 1913
all 1914
all 1915
all 1916
all 1917
all 1918
all 1919
all 1920
all 1921
spec 632 505 673
spec 1922 506 1923
spec 1906 238 1924
spec 1891 240 1925
spec 1877 222 1926
spec 1864 127 1927
spec 1844 112 1928
spec 1827 17 1929
spec 1811 5 1930
spec 1796 1 1931
mp 508 1932 673
mp 510 1933 673
mp 430 1934 673
mp 531 1935 673
mp 572 1936 673
mp 324 1937 673
mp 267 1938 673
mp 583 1939 673
mp 437 1940 673
mp 367 1941 673
mp 613 1778 1942
= 7 238
imp 1944 89
all 1945
imp 1946 89
+ 341 1
+ 238 5
= 1948 1949
imp 1950 89
all 1951
imp 1952 89
imp 1947 1953
imp 729 1954
imp 1446 1955
imp 1432 1956
imp 702 1957
imp 1430 1958
imp 1408 1959
imp 1394 1960
imp 767 1961
imp 700 1962
= 678 18
imp 1964 89
all 1965
imp 1966 89
imp 367 1967
imp 829 1968
imp 1500 1969
imp 267 1970
imp 508 1971
imp 1495 1972
imp 1471 1973
imp 324 1974
imp 430 1975
imp 807 1976
all 1977
= 1447 18
imp 1979 89
all 1980
imp 1981 89
imp 367 1982
imp 1568 1983
imp 1564 1984
imp 267 1985
imp 1556 1986
imp 1554 1987
imp 1525 1988
imp 767 1989
imp 704 1990
imp 901 1991
all 1992
all 1993
imp 551 615
imp 267 1995
imp 324 1996
imp 1609 1997
imp 1596 1998
imp 430 1999
imp 510 2000
imp 993 2001
all 2002
all 2003
all 2004
+ 238 222
+ 2006 1
= 2007 18
imp 2008 89
all 2009
imp 2010 89
imp 367 2011
imp 437 2012
imp 745 2013
imp 267 2014
imp 324 2015
imp 1650 2016
imp 1633 2017
imp 1619 2018
imp 702 2019
imp 1061 2020
all 2021
all 2022
all 2023
all 2024
imp 1677 1867
imp 1664 2026
imp 430 2027
imp 508 2028
imp 1133 2029
all 2030
all 2031
all 2032
all 2033
all 2034
imp 1721 1880
imp 1697 2036
imp 430 2037
imp 1689 2038
imp 1197 2039
all 2040
all 2041
all 2042
all 2043
all 2044
all 2045
spec 1906 112 1924
spec 2046 17 2047
spec 2035 5 2048
spec 2025 1 2049
spec 2005 238 2050
spec 1994 240 2051
spec 1978 222 2052
spec 1963 127 2053
mp 508 2054 673
mp 324 2055 673
mp 267 2056 673
mp 583 2057 673
mp 646 2058 673
mp 510 2059 673
mp 430 2060 673
mp 531 2061 673
mp 538 2062 673
mp 443 2063 673
mp 1765 1943 2064
mp 650 1761 2065
intro 2066
intro 2067
mp 640 673 673
intro 2069
intro 2070
mp 642 673 2071
intro 2072
dne 2073
mp 640 2068 2074
intro 2075
mp 367 673 673
intro 2077
intro 2078
mp 642 673 2079
intro 2080
dne 2081
mp 367 2076 2082
intro 2083
mp 643 673 673
intro 2085
intro 2086
mp 645 673 2087
intro 2088
dne 2089
mp 643 2084 2090
intro 2091
mp 437 673 673
intro 2093
intro 2094
mp 645 673 2095
intro 2096
dne 2097
mp 437 2092 2098
intro 2099
mp 646 2100 673
intro 2101
mp 566 673 673
intro 2103
intro 2104
mp 568 673 2105
intro 2106
dne 2107
mp 566 2102 2108
intro 2109
mp 443 673 673
intro 2111
intro 2112
mp 568 673 2113
intro 2114
dne 2115
mp 443 2110 2116
intro 2117
mp 569 673 673
intro 2119
intro 2120
mp 571 673 2121
intro 2122
dne 2123
mp 569 2118 2124
intro 2125
mp 538 673 673
intro 2127
intro 2128
mp 571 673 2129
intro 2130
dne 2131
mp 538 2126 2132
intro 2133
mp 572 2134 673
intro 2135
intro 2136
intro 2137
intro 2138
intro 2139
intro 2140
intro 2141
intro 2142
intro 2143
gen 2144
gen 2145
gen 2146
gen 2147
gen 2148
gen 2149
gen 2150
gen 2151
gen 2152
gen 2153
mp 672 677 2154
intro 2155
* 647 647
* 649 649
* 506 2158
+ 2157 2159
* 505 2158
+ 51 2161
= 2160 2162
* 506 273
+ 342 2164
* 505 273
+ 51 2166
= 2165 2167
= 506 0
= 396 698
imp 2170 89
all 2171
imp 2172 89
= 2157 2162
= 342 2167
= 396 552
imp 2176 89
all 2177
imp 2178 89
* 584 584
* 241 241
* 698 2181
+ 51 2182
= 2180 2183
* 224 224
* 698 269
+ 51 2186
= 2185 2187
imp 796 1769
imp 2188 2189
imp 2184 2190
imp 2179 2191
= 396 539
imp 2193 89
all 2194
imp 2195 89
* 683 683
* 552 2157
+ 51 2198
= 2197 2199
* 552 269
+ 51 2201
= 268 2202
= 885 17
imp 2204 89
all 2205
imp 2206 89
= 585 5
imp 2208 89
all 2209
imp 2210 89
imp 2207 2211
imp 2203 2212
imp 2200 2213
imp 2196 2214
all 2215
= 396 541
imp 2217 89
all 2218
imp 2219 89
* 884 884
* 539 326
+ 51 2222
= 2221 2223
* 539 269
+ 51 2225
= 268 2226
= 976 17
imp 2228 89
all 2229
imp 2230 89
imp 2231 121
imp 2227 2232
imp 2224 2233
imp 2220 2234
all 2235
all 2236
= 396 736
imp 2238 89
all 2239
imp 2240 89
* 541 326
+ 51 2242
= 325 2243
* 541 269
+ 51 2245
= 268 2246
imp 2247 496
imp 2244 2248
imp 2241 2249
all 2250
all 2251
all 2252
spec 503 505 673
spec 2253 647 2254
spec 2237 649 2255
spec 2216 341 2256
spec 2192 8 2257
mp 2173 2258 673
mp 2174 2259 673
mp 2175 2260 673
mp 589 2261 1392
intro 2262
= 2185 1
* 18 18
* 1 2265
+ 2185 2266
= 2185 2267
= 1 505
refl 506
law 2270
subst 2269 506 0 673 2271
+ 333 325
+ 333 2273
+ 326 2274
* 0 273
+ 342 2276
* 0 2265
+ 2185 2278
= 1 2279
= 2279 1
+ 2275 0
add0 2275
law 2283
+ 2275 2276
+ 778 515
+ 778 2286
+ 325 2287
+ 2288 2278
+ 2288 1
= 2289 2290
= 2278 1
+ 64 268
+ 64 2293
+ 269 2294
* 0 2295
spec 49 2295 673
= 2278 48
= 2265 1
* 13 13
* 259 259
= 2301 1
+ 269 64
+ 2303 2293
+ 268 1397
+ 2305 1
+ 1397 1
+ 268 2307
= 2306 2308
+ 326 5
+ 2310 1
+ 326 8
= 2311 2312
all 2313
spec 23 269 673
spec 2314 64 2315
spec 2309 2293 2316
* 1 13
* 5 13
+ 2318 2319
* 5 259
* 17 259
+ 2321 2322
= 2323 1
+ 2303 2319
+ 2305 2322
= 2326 2306
= 2322 1
+ 59 268
+ 69 326
+ 1 326
= 2330 2331
= 70 772
spec 66 5 673
spec 2333 1 2334
refl 2329
law 2336
subst 2332 59 64 2335 2337
* 112 8
+ 148 288
= 2339 2340
all 2341
spec 74 5 673
spec 2342 1 2343
spec 72 5 2344
subst 2328 2329 2293 2338 2345
refl 2325
law 2347
subst 2327 2319 2293 2346 2348
+ 1 2322
= 2323 2350
* 5 8
+ 268 59
= 2352 2353
spec 74 1 673
spec 73 1 2355
spec 2354 5 2356
refl 2320
law 2358
subst 2351 2318 2303 2357 2359
subst 2324 2325 2304 2349 2360
* 259 1
+ 59 70
= 2362 2363
spec 80 1 673
spec 79 5 2365
spec 2364 13 2366
subst 2302 2320 2304 2361 2367
subst 2302 2304 2295 2317 2368
* 13 8
* 259 18
= 2371 2362
= 25 42
spec 15 5 673
spec 2373 1 2374
refl 2370
law 2376
subst 2372 8 13 2375 2377
* 1 18
= 2265 2379
refl 273
law 2381
subst 2380 8 13 2375 2382
subst 2299 2370 2300 2378 2383
subst 2299 2300 2295 2369 2384
refl 2276
law 2386
subst 2298 273 2295 2385 2387
subst 2292 2296 0 2297 2388
refl 2285
law 2390
subst 2291 2276 0 2389 2391
+ 1 2278
= 2279 2393
+ 17 112
* 2395 2395
+ 112 127
* 2397 2397
= 2398 1
+ 326 333
+ 2400 2273
+ 325 778
+ 2402 1
+ 778 1
+ 325 2404
= 2403 2405
+ 515 5
+ 2407 1
+ 515 8
= 2408 2409
all 2410
spec 23 326 673
spec 2411 333 2412
spec 2406 2273 2413
* 17 2395
* 112 2395
+ 2415 2416
* 112 2397
* 127 2397
+ 2418 2419
= 2420 1
+ 2400 2416
+ 2402 2419
= 2423 2403
= 2419 1
+ 323 325
+ 766 515
+ 1 515
= 2427 2428
* 1 127
= 286 2430
spec 66 112 673
spec 2431 17 2432
refl 2426
law 2434
subst 2429 323 333 2433 2435
* 127 113
+ 766 286
= 2437 2438
* 222 8
+ 285 292
= 2440 2441
all 2442
spec 74 112 673
spec 2443 17 2444
spec 2439 112 2445
subst 2425 2426 2273 2436 2446
refl 2422
law 2448
subst 2424 2416 2273 2447 2449
+ 1 2419
= 2420 2451
* 112 113
+ 325 288
= 2453 2454
* 127 8
+ 291 286
= 2456 2457
all 2458
spec 74 17 673
spec 2459 17 2460
spec 2455 112 2461
refl 2417
law 2463
subst 2452 2415 2400 2462 2464
subst 2421 2422 2401 2450 2465
* 2397 1
+ 288 286
= 2467 2468
* 228 1
+ 286 59
= 2470 2471
all 2472
spec 80 17 673
spec 2473 112 2474
spec 2469 2395 2475
subst 2399 2417 2401 2466 2476
subst 2399 2401 2275 2414 2477
* 2395 341
* 2397 224
= 2480 2467
+ 1 127
= 128 2482
spec 15 112 673
spec 2483 17 2484
refl 2479
law 2486
subst 2481 341 2395 2485 2487
* 1 224
= 2185 2489
refl 342
law 2491
subst 2490 341 2395 2485 2492
subst 2264 2479 2396 2488 2493
subst 2264 2396 2275 2478 2494
refl 2277
law 2496
subst 2394 342 2275 2495 2497
subst 2281 2285 2282 2392 2498
subst 2281 2282 2275 2284 2499
subst 2280 2277 2275 2500 2497
subst 2264 2275 2277 2501 2495
subst 2268 0 506 2272 2502
subst 2264 2165 2167 673 2503
mp 2175 2263 2504
intro 2505
= 2180 1
* 1 2181
+ 2180 2508
= 2180 2509
+ 524 511
+ 524 2511
+ 512 2512
* 0 2158
+ 2157 2514
* 0 2181
+ 2180 2516
= 1 2517
= 2517 1
+ 2513 0
add0 2513
law 2521
+ 2513 2514
+ 715 705
+ 715 2524
+ 511 2525
+ 2526 2516
+ 2526 1
= 2527 2528
= 2516 1
+ 518 514
+ 518 2531
+ 515 2532
* 0 2533
spec 49 2533 673
= 2516 48
= 2181 1
+ 127 222
* 2538 2538
+ 222 240
* 2540 2540
= 2541 1
+ 515 518
+ 2543 2531
+ 514 709
+ 2545 1
+ 709 1
+ 514 2547
= 2546 2548
+ 512 5
+ 2550 1
+ 512 8
= 2551 2552
all 2553
spec 23 515 673
spec 2554 518 2555
spec 2549 2531 2556
* 127 2538
* 222 2538
+ 2558 2559
* 222 2540
* 240 2540
+ 2561 2562
= 2563 1
+ 2543 2559
+ 2545 2562
= 2566 2546
= 2562 1
+ 429 514
+ 703 512
+ 1 512
= 2570 2571
= 1431 1435
spec 66 222 673
spec 2573 127 2574
refl 2569
law 2576
subst 2572 429 518 2575 2577
* 240 227
+ 703 1431
= 2579 2580
* 238 8
* 238 5
* 238 1
+ 2583 2584
= 2582 2585
all 2586
spec 74 222 673
spec 2587 127 2588
spec 2581 222 2589
subst 2568 2569 2531 2578 2590
refl 2565
law 2592
subst 2567 2559 2531 2591 2593
+ 1 2562
= 2563 2595
* 222 227
+ 514 292
= 2597 2598
* 240 8
* 240 5
+ 2601 1431
= 2600 2602
all 2603
spec 74 127 673
spec 2604 127 2605
spec 2599 222 2606
refl 2560
law 2608
subst 2596 2558 2543 2607 2609
subst 2564 2565 2544 2594 2610
* 2540 1
+ 292 1431
= 2612 2613
+ 240 5
* 2615 1
+ 1431 59
= 2616 2617
all 2618
spec 80 127 673
spec 2619 222 2620
spec 2614 2538 2621
subst 2542 2560 2544 2611 2622
subst 2542 2544 2533 2557 2623
* 2538 649
* 2540 241
= 2626 2612
+ 240 1
+ 1 240
= 2628 2629
spec 15 222 673
spec 2630 127 2631
refl 2625
law 2633
subst 2627 649 2538 2632 2634
* 1 241
= 2181 2636
refl 2158
law 2638
subst 2637 649 2538 2632 2639
subst 2537 2625 2539 2635 2640
subst 2537 2539 2533 2624 2641
refl 2514
law 2643
subst 2536 2158 2533 2642 2644
subst 2530 2534 0 2535 2645
refl 2523
law 2647
subst 2529 2514 0 2646 2648
+ 1 2516
= 2517 2650
+ 240 238
* 2652 2652
+ 238 506
* 2654 2654
= 2655 1
+ 512 524
+ 2657 2511
+ 511 715
+ 2659 1
+ 715 1
+ 511 2661
= 2660 2662
+ 705 5
+ 2664 1
+ 705 8
= 2665 2666
all 2667
spec 23 512 673
spec 2668 524 2669
spec 2663 2511 2670
* 240 2652
* 238 2652
+ 2672 2673
* 238 2654
* 506 2654
+ 2675 2676
= 2677 1
+ 2657 2673
+ 2659 2676
= 2680 2660
= 2676 1
+ 509 511
+ 701 705
+ 1 705
= 2684 2685
* 506 1
* 1 506
= 2687 2688
spec 66 238 673
spec 2689 240 2690
refl 2683
law 2692
subst 2686 509 524 2691 2693
+ 238 1
* 506 2695
+ 701 2687
= 2696 2697
* 505 8
* 505 5
* 505 1
+ 2700 2701
= 2699 2702
all 2703
spec 74 238 673
spec 2704 240 2705
spec 2698 238 2706
subst 2682 2683 2511 2694 2707
refl 2679
law 2709
subst 2681 2673 2511 2708 2710
+ 1 2676
= 2677 2712
* 238 2695
+ 511 2584
= 2714 2715
* 506 8
* 506 5
+ 2718 2687
= 2717 2719
all 2720
spec 74 240 673
spec 2721 240 2722
spec 2716 238 2723
refl 2674
law 2725
subst 2713 2672 2657 2724 2726
subst 2678 2679 2658 2711 2727
* 2654 1
+ 2584 2687
= 2729 2730
+ 506 5
* 2732 1
+ 2687 59
= 2733 2734
all 2735
spec 80 240 673
spec 2736 238 2737
spec 2731 2652 2738
subst 2656 2674 2658 2728 2739
subst 2656 2658 2513 2671 2740
* 2652 647
* 2654 584
= 2743 2729
+ 506 1
+ 1 506
= 2745 2746
spec 15 238 673
spec 2747 240 2748
refl 2742
law 2750
subst 2744 647 2652 2749 2751
* 1 584
= 2180 2753
refl 2157
law 2755
subst 2754 647 2652 2749 2756
subst 2507 2742 2653 2752 2757
subst 2507 2653 2513 2741 2758
refl 2515
law 2760
subst 2651 2157 2513 2759 2761
subst 2519 2523 2520 2649 2762
subst 2519 2520 2513 2522 2763
subst 2518 2515 2513 2764 2761
subst 2507 2513 2515 2765 2759
subst 2510 0 506 2272 2766
subst 2507 2160 2162 673 2767
mp 2174 2506 2768
intro 2769
= 396 1016
imp 2771 89
all 2772
imp 2773 89
s 698
= 396 2775
imp 2776 89
all 2777
imp 2778 89
+ 2775 1
= 2780 5
imp 2781 89
all 2782
imp 2783 89
= 396 5
imp 2785 89
all 2786
imp 2787 89
imp 2784 2788
imp 2779 2789
imp 108 2788
imp 400 2791
all 2792
spec 125 51 673
spec 2793 924 2794
spec 2790 505 2795
= 2 505
imp 2797 89
all 2798
imp 2799 89
imp 97 417
spec 166 0 673
spec 2801 506 2802
spec 97 506 673
mp 2800 2803 2804
mp 2774 2796 2805
mp 1021 2806 673
mp 2173 2770 2807
intro 2808
* 698 1
= 2810 0
= 7 552
imp 2812 89
all 2813
imp 2814 89
imp 2815 182
imp 2811 2816
spec 378 505 673
spec 2817 506 2818
mp 508 2819 673
mp 1021 2820 673
mp 2169 2809 2821
intro 2822
* 2628 2628
* 505 2824
+ 2180 2825
* 698 2824
+ 51 2827
= 2826 2828
= 2780 552
imp 2830 89
all 2831
imp 2832 89
imp 729 2833
imp 2829 2834
imp 1432 2835
imp 702 2836
imp 700 2837
* 698 273
+ 2197 2839
* 552 273
+ 51 2841
= 2840 2842
s 552
+ 2844 1
= 2845 539
imp 2846 89
all 2847
imp 2848 89
imp 829 2849
imp 2843 2850
imp 267 2851
imp 508 2852
imp 807 2853
all 2854
+ 698 17
* 2856 2856
+ 2857 2841
* 539 273
+ 51 2859
= 2858 2860
s 539
+ 2862 1
= 2863 541
imp 2864 89
all 2865
imp 2866 89
imp 1568 2867
imp 2861 2868
imp 267 2869
imp 1556 2870
imp 901 2871
all 2872
all 2873
+ 342 2859
* 541 273
+ 51 2876
= 2875 2877
s 541
+ 2879 1
= 2880 736
imp 2881 89
all 2882
imp 2883 89
imp 437 2884
imp 2878 2885
imp 267 2886
imp 324 2887
imp 993 2888
all 2889
all 2890
all 2891
* 736 127
= 2893 0
* 736 273
+ 51 2895
= 344 2896
= 439 836
imp 2898 89
all 2899
imp 2900 89
imp 437 2901
imp 2897 2902
imp 267 2903
imp 324 2904
imp 2894 2905
all 2906
all 2907
all 2908
all 2909
spec 453 505 673
spec 2910 506 2911
spec 2892 238 2912
spec 2874 240 2913
spec 2855 222 2914
spec 2838 127 2915
mp 508 2916 673
mp 510 2917 673
mp 430 2918 673
mp 2163 2919 673
mp 538 2920 673
mp 1021 2823 2921
intro 2922
* 25 25
* 505 2924
+ 2185 2925
* 698 2924
+ 51 2927
= 2926 2928
imp 785 2929
imp 768 2930
imp 767 2931
+ 2158 2839
= 2933 2842
imp 876 2934
imp 267 2935
imp 430 2936
all 2937
* 245 245
+ 2939 2841
= 2940 2860
imp 970 2941
imp 267 2942
imp 960 2943
all 2944
all 2945
imp 551 2878
imp 267 2947
imp 324 2948
all 2949
all 2950
all 2951
+ 328 737
+ 327 2953
+ 2954 0
+ 741 336
+ 334 2956
+ 2957 51
= 2955 2958
imp 2959 2897
imp 267 2960
imp 324 2961
all 2962
all 2963
all 2964
all 2965
spec 355 505 673
spec 2966 506 2967
spec 2952 112 2968
spec 2946 17 2969
spec 2938 5 2970
spec 2932 1 2971
mp 324 2972 673
mp 267 2973 673
mp 583 2974 673
mp 2168 2923 2975
intro 2976
imp 1446 2829
imp 1432 2978
imp 702 2979
imp 1500 2843
imp 267 2981
imp 508 2982
all 2983
imp 1564 2861
imp 267 2985
imp 1556 2986
all 2987
all 2988
spec 2952 238 2968
spec 2989 240 2990
spec 2984 222 2991
spec 2980 127 2992
mp 510 2993 673
mp 430 2994 673
mp 531 2995 673
mp 2163 2977 2996
intro 2997
mp 566 2998 2108
intro 2999
mp 443 3000 2116
intro 3001
mp 569 3002 2124
intro 3003
mp 538 3004 2132
intro 3005
mp 572 3006 673
intro 3007
intro 3008
intro 3009
intro 3010
intro 3011
intro 3012
intro 3013
intro 3014
intro 3015
intro 3016
gen 3017
gen 3018
gen 3019
gen 3020
gen 3021
gen 3022
gen 3023
gen 3024
gen 3025
gen 3026
mp 633 2156 3027
intro 3028
all 893
all 984
all 3031
spec 565 112 673
spec 3032 17 3033
spec 3030 5 3034
spec 800 1 3035
mp 324 3036 673
mp 267 3037 673
mp 583 3038 673
mp 437 3039 673
intro 3040
mp 566 3041 2108
intro 3042
mp 443 3043 2116
intro 3044
mp 569 3045 2124
intro 3046
mp 538 3047 2132
intro 3048
mp 572 3049 673
intro 3050
intro 3051
intro 3052
intro 3053
intro 3054
intro 3055
intro 3056
intro 3057
intro 3058
gen 3059
gen 3060
gen 3061
gen 3062
gen 3063
gen 3064
gen 3065
gen 3066
gen 3067
gen 3068
mp 608 3029 3069
intro 3070
imp 1782 89
spec 460 1 673
spec 459 17 3073
s 326
+ 3075 1
= 3076 515
imp 3077 89
all 3078
imp 3079 89
= 3076 326
imp 3081 89
all 3082
imp 3083 89
spec 172 268 673
+ 515 1
= 3086 326
imp 3087 89
all 3088
imp 3089 89
s 325
+ 3091 1
= 3092 514
imp 3093 89
all 3094
imp 3095 89
+ 514 1
= 3097 5
imp 3098 89
all 3099
imp 3100 89
= 3092 5
imp 3102 89
all 3103
imp 3104 89
imp 3101 3105
imp 3096 3106
s 515
+ 3108 1
= 3109 17
imp 3110 89
all 3111
imp 3112 89
= 3109 5
imp 3114 89
all 3115
imp 3116 89
imp 108 3117
imp 3113 3118
all 3119
spec 125 474 673
spec 3120 325 3121
spec 3107 268 3122
mp 3080 3123 673
= 227 112
imp 3125 89
all 3126
imp 3127 89
= 227 5
imp 3129 89
all 3130
imp 3131 89
= 3097 148
imp 3133 89
all 3134
imp 3135 89
imp 3132 3136
imp 3128 3137
= 2628 127
imp 3139 89
all 3140
imp 3141 89
+ 305 1
= 3143 291
imp 3144 89
all 3145
imp 3146 89
imp 108 3147
imp 3142 3148
all 3149
= 2695 112
imp 3151 89
all 3152
imp 3153 89
+ 309 1
= 3155 148
imp 3156 89
all 3157
imp 3158 89
imp 108 3159
imp 3154 3160
all 3161
all 3162
spec 157 112 673
spec 3163 5 3164
spec 3150 112 3165
spec 3138 5 3166
mp 495 3167 673
mp 495 3168 673
mp 3090 3124 3169
mp 3084 3085 3170
intro 3171
* 222 268
+ 51 3173
s 3174
+ 3175 1
= 3176 515
imp 3177 89
all 3178
imp 3179 89
= 3076 3175
imp 3181 89
all 3182
imp 3183 89
* 240 326
+ 51 3185
s 3186
= 3092 3187
imp 3188 89
all 3189
imp 3190 89
+ 3187 1
= 3192 5
imp 3193 89
all 3194
imp 3195 89
imp 3196 3105
imp 3191 3197
s 490
spec 3120 3199 3121
spec 3198 325 3200
= 474 3199
= 3075 1
imp 3203 3105
spec 110 474 673
spec 3204 3199 3205
= 184 3175
= 1 326
refl 268
law 3209
subst 3208 268 490 673 3210
refl 3199
law 3212
subst 3207 490 268 3211 3213
mp 3202 3206 3214
mp 3184 3201 3215
* 222 325
+ 51 3217
+ 3218 1
= 3219 515
imp 3220 89
all 3221
imp 3222 89
= 3176 3218
imp 3224 89
all 3225
imp 3226 89
* 240 515
+ 51 3228
= 3192 3229
imp 3230 89
all 3231
imp 3232 89
+ 3229 1
= 3234 5
imp 3235 89
all 3236
imp 3237 89
imp 3238 3196
imp 3233 3239
* 238 325
+ 51 3241
s 3242
+ 3243 1
= 3244 17
imp 3245 89
all 3246
imp 3247 89
= 3244 5
imp 3249 89
all 3250
imp 3251 89
imp 108 3252
imp 3248 3253
all 3254
spec 125 3199 673
spec 3255 487 3256
spec 3240 325 3257
+ 3173 51
s 3259
+ 3260 1
= 3261 3218
imp 3262 89
all 3263
imp 3264 89
= 3176 3260
imp 3266 89
all 3267
imp 3268 89
+ 3185 51
s 3270
= 3192 3271
imp 3272 89
all 3273
imp 3274 89
+ 3271 1
= 3276 5
imp 3277 89
all 3278
imp 3279 89
imp 3280 3196
imp 3275 3281
+ 489 51
s 3283
spec 3255 3284 3256
spec 3282 487 3285
= 3199 3284
= 3175 1
imp 3288 3196
spec 110 3199 673
spec 3289 3284 3290
* 1 2430
+ 51 3292
+ 51 3293
= 1 3260
= 3260 1
+ 3293 51
* 5 222
* 5 3298
+ 51 3299
+ 3300 51
= 3301 1
+ 3292 51
+ 51 3303
+ 3299 51
+ 51 3305
= 3306 396
+ 3299 1
+ 1 3299
= 3308 3309
spec 15 3292 673
spec 3310 51 3311
refl 3304
law 3313
subst 3307 3303 3293 3312 3314
+ 3300 1
+ 51 3308
= 3316 3317
+ 357 1
+ 51 8
= 3319 3320
all 3321
spec 23 51 673
spec 3322 3292 3323
spec 3318 51 3324
subst 3302 3304 3294 3315 3325
s 3293
= 1 3301
+ 3293 0
s 3329
+ 3300 0
s 3331
= 3332 184
add0 3293
law 3334
refl 3330
law 3336
subst 3333 3329 3293 3335 3337
addS 3293 0
law 3339
subst 3302 3330 3327 3338 3340
refl 3297
law 3342
subst 3328 3297 3327 3341 3343
= 3260 184
= 3259 1
+ 1 51
= 3259 3347
= 3173 1
* 1 286
* 5 285
= 3351 59
* 1 222
= 292 3353
spec 66 127 673
spec 3354 1 3355
refl 3350
law 3357
subst 3352 286 2430 3356 3358
* 2430 1
* 3298 1
* 5 292
= 3361 3362
spec 86 1 673
spec 85 127 3364
spec 3363 1 3365
* 286 1
* 285 5
= 3368 64
refl 3367
law 3370
subst 3369 286 2430 3356 3371
= 1 3368
* 285 1
* 222 59
= 3374 3375
* 2601 1
* 240 59
= 3377 3378
all 3379
spec 86 127 673
spec 3380 1 3381
spec 3376 1 3382
subst 3373 3367 489 3383 3371
subst 3349 3367 3360 3372 3384
subst 3349 3360 3350 3366 3385
subst 3349 3350 3292 3359 3386
refl 3283
law 3388
subst 3348 489 3292 3387 3389
subst 3346 3303 3293 3312 3390
refl 3284
law 3392
subst 3345 3283 3293 3391 3393
subst 3296 3327 3297 3344 3394
subst 3296 3297 3294 3326 3395
subst 3295 3284 3294 3396 3393
= 3175 184
= 3174 396
refl 490
law 3400
subst 3399 489 3292 3387 3401
subst 3398 490 3293 3402 3213
subst 3288 3327 3297 3344 3403
subst 3288 3297 3294 3326 3404
subst 3288 3294 3284 3397 3405
mp 3287 3291 3406
mp 3269 3286 3407
+ 3217 51
+ 3409 1
= 3410 3218
imp 3411 89
all 3412
imp 3413 89
= 3261 3409
imp 3415 89
all 3416
imp 3417 89
+ 3228 51
= 3276 3419
imp 3420 89
all 3421
imp 3422 89
+ 3419 1
= 3424 5
imp 3425 89
all 3426
imp 3427 89
imp 3428 3280
imp 3423 3429
+ 3241 51
s 3431
+ 3432 1
= 3433 17
imp 3434 89
all 3435
imp 3436 89
= 3433 5
imp 3438 89
all 3439
imp 3440 89
imp 108 3441
imp 3437 3442
all 3443
+ 486 51
spec 125 3284 673
spec 3444 3445 3446
spec 3430 487 3447
= 396 51
imp 3449 89
all 3450
imp 3451 89
s 3173
+ 3453 1
= 3454 3217
imp 3455 89
all 3456
imp 3457 89
s 3185
+ 3459 1
= 3460 3228
imp 3461 89
all 3462
imp 3463 89
+ 3228 5
= 3276 3465
imp 3466 89
all 3467
imp 3468 89
imp 2788 3469
imp 3464 3470
s 3241
+ 3472 1
* 238 514
= 3473 3474
imp 3475 89
all 3476
imp 3477 89
+ 3241 17
s 3479
+ 3480 1
+ 3474 5
= 3481 3482
imp 3483 89
all 3484
imp 3485 89
imp 108 3486
imp 3478 3487
all 3488
* 506 515
s 3490
+ 3491 1
= 3492 112
imp 3493 89
all 3494
imp 3495 89
+ 3490 17
s 3497
+ 3498 1
= 3499 135
imp 3500 89
all 3501
imp 3502 89
imp 108 3503
imp 3496 3504
all 3505
all 3506
spec 472 489 673
spec 3507 486 3508
spec 3489 51 3509
spec 3471 51 3510
* 268 222
s 3512
+ 3513 1
= 3514 3217
imp 3515 89
all 3516
imp 3517 89
= 3454 3513
imp 3519 89
all 3520
imp 3521 89
* 326 240
s 3523
= 3460 3524
imp 3525 89
all 3526
imp 3527 89
+ 3524 1
= 3529 5
imp 3530 89
all 3531
imp 3532 89
= 3460 5
imp 3534 89
all 3535
imp 3536 89
imp 3533 3537
imp 3528 3538
= 3473 17
imp 3540 89
all 3541
imp 3542 89
= 3473 5
imp 3544 89
all 3545
imp 3546 89
imp 108 3547
imp 3543 3548
all 3549
* 269 127
s 3551
s 489
spec 125 3553 673
spec 3550 3552 3554
spec 3539 486 3555
= 3553 3552
= 3453 1
imp 3558 3537
spec 110 3553 673
spec 3559 3552 3560
= 1 3513
= 3513 1
s 3292
= 1 3305
= 3305 1
+ 3292 0
s 3567
+ 3299 0
s 3569
= 3570 184
add0 3292
law 3572
refl 3568
law 3574
subst 3571 3567 3292 3573 3575
addS 3292 0
law 3577
subst 3566 3568 3564 3576 3578
refl 3303
law 3580
subst 3565 3303 3564 3579 3581
= 3513 184
* 268 1
* 5 59
= 3584 3585
spec 85 1 3364
spec 3586 127 3587
refl 3552
law 3589
subst 3583 3551 3292 3588 3590
subst 3563 3564 3303 3582 3591
subst 3563 3303 3293 3312 3592
subst 3562 3552 3293 3593 3590
= 3453 184
refl 3553
law 3596
subst 3595 489 3292 3387 3597
subst 3558 3564 3303 3582 3598
subst 3558 3303 3293 3312 3599
subst 3558 3293 3552 3594 3600
mp 3557 3561 3601
mp 3522 3556 3602
* 325 222
+ 3604 1
= 3605 3217
imp 3606 89
all 3607
imp 3608 89
= 3514 3604
imp 3610 89
all 3611
imp 3612 89
* 515 240
= 3529 3614
imp 3615 89
all 3616
imp 3617 89
+ 3614 1
= 3619 5
imp 3620 89
all 3621
imp 3622 89
imp 3623 3533
imp 3618 3624
* 325 238
s 3626
+ 3627 1
= 3628 17
imp 3629 89
all 3630
imp 3631 89
= 3628 5
imp 3633 89
all 3634
imp 3635 89
imp 108 3636
imp 3632 3637
all 3638
* 326 127
spec 125 3552 673
spec 3639 3640 3641
spec 3625 486 3642
= 227 222
imp 3644 89
all 3645
imp 3646 89
= 475 325
imp 3648 89
all 3649
imp 3650 89
= 396 240
imp 3652 89
all 3653
imp 3654 89
= 2628 5
imp 3656 89
all 3657
imp 3658 89
* 515 5
= 3529 3660
imp 3661 89
all 3662
imp 3663 89
imp 3659 3664
imp 3655 3665
imp 3080 3666
* 325 17
s 3668
+ 3669 1
* 514 5
= 3670 3671
imp 3672 89
all 3673
imp 3674 89
imp 108 3675
imp 400 3676
imp 3096 3677
all 3678
= 3109 112
imp 3680 89
all 3681
imp 3682 89
* 515 17
s 3684
+ 3685 1
= 3686 148
imp 3687 89
all 3688
imp 3689 89
imp 108 3690
imp 400 3691
imp 3683 3692
all 3693
all 3694
spec 412 269 673
spec 3695 326 3696
spec 3679 127 3697
spec 3667 127 3698
+ 476 1
= 3700 325
imp 3701 89
all 3702
imp 3703 89
* 159 159
= 3076 3705
imp 3706 89
all 3707
imp 3708 89
+ 3705 1
= 3710 5
imp 3711 89
all 3712
imp 3713 89
= 3076 5
imp 3715 89
all 3716
imp 3717 89
imp 3714 3718
imp 3709 3719
= 3092 17
imp 3721 89
all 3722
imp 3723 89
imp 108 3105
imp 3724 3725
all 3726
* 184 184
s 269
spec 125 3729 673
spec 3727 3728 3730
spec 3720 326 3731
spec 480 1 673
mp 480 3732 3733
= 160 127
imp 3735 89
all 3736
imp 3737 89
= 3710 291
imp 3739 89
all 3740
imp 3741 89
imp 177 3742
imp 3738 3743
= 1473 222
imp 3745 89
all 3746
imp 3747 89
* 1472 17
+ 3749 1
= 3750 285
imp 3751 89
all 3752
imp 3753 89
imp 108 3754
imp 3748 3755
all 3756
* 390 17
+ 3758 1
= 3759 148
imp 3760 89
all 3761
imp 3762 89
imp 108 3763
imp 395 3764
all 3765
all 3766
spec 157 184 673
spec 3767 17 3768
spec 3757 184 3769
spec 3744 17 3770
mp 1782 3771 673
mp 1782 3772 673
mp 3704 3734 3773
mp 3651 3699 3774
mp 485 3775 673
spec 92 127 673
mp 3647 3776 3777
mp 3613 3643 3778
= 3640 486
= 3604 1
imp 3781 3623
spec 110 3640 673
spec 3782 486 3783
* 17 127
* 17 3785
= 1 3217
= 3217 1
* 17 146
* 222 112
* 112 3790
= 3791 288
spec 3354 17 3355
refl 3789
law 3794
subst 3792 146 3785 3793 3795
* 3785 17
* 112 222
* 3798 1
* 112 292
= 3799 3800
* 291 1
* 127 59
= 3802 3803
all 3804
spec 86 17 673
spec 3805 127 3806
spec 3801 17 3807
* 146 17
* 3790 112
* 1 112
= 3810 3811
refl 3809
law 3813
subst 3812 146 3785 3793 3814
= 1 3810
* 3790 1
* 222 288
= 3817 3818
spec 3380 17 3381
spec 3819 17 3820
subst 3816 3809 486 3821 3814
subst 3788 3809 3797 3815 3822
subst 3788 3797 3789 3808 3823
subst 3788 3789 3786 3796 3824
refl 486
law 3826
subst 3787 486 3786 3825 3827
* 325 1
* 112 288
= 3829 3830
spec 3805 17 3806
spec 3831 127 3832
subst 3781 3786 486 3828 3833
mp 3780 3784 3834
mp 3609 3779 3835
mp 3518 3603 3836
mp 3458 3511 3837
spec 92 51 673
mp 3452 3838 3839
mp 3418 3448 3840
= 3445 487
= 3409 1
imp 3843 3428
spec 110 3445 673
spec 3844 487 3845
+ 51 3786
= 1 3218
= 3218 396
refl 487
law 3850
subst 3849 486 3786 3825 3851
subst 3848 487 3847 3852 3851
+ 3786 51
* 112 3798
+ 3855 1
+ 1 3855
= 3856 3857
spec 15 3786 673
spec 3858 51 3859
= 3409 3347
refl 3445
law 3862
subst 3861 486 3786 3825 3863
subst 3843 3854 3847 3860 3864
subst 3843 3847 487 3853 3865
mp 3842 3846 3866
mp 3414 3841 3867
mp 3265 3408 3868
mp 3227 3258 3869
= 487 325
= 3218 1
imp 3872 3238
spec 110 487 673
spec 3873 325 3874
= 1 515
refl 325
law 3877
subst 3876 325 487 673 3878
mp 3871 3875 3879
mp 3223 3870 3880
mp 3180 3216 3881
mp 3080 3172 3882
intro 3883
mp 3072 3074 3884
intro 3885
intro 3886
intro 3887
intro 3888
gen 3889
gen 3890
gen 3891
gen 3892
gen 3893
mp 504 3071 3894
intro 3895
+ 1 1
+ 3729 3897
= 3898 3728
spec 478 3897 673
+ 5 5
+ 474 3901
= 3902 1
+ 1 269
+ 1 3904
+ 51 3905
= 1 476
= 476 1
* 396 396
* 357 357
= 3910 1
+ 396 3904
spec 3322 1 3323
spec 3321 3904 3913
* 51 396
* 1 396
+ 3915 3916
* 51 357
* 5 357
+ 3918 3919
= 3920 1
+ 396 3916
+ 357 3919
= 3923 3319
= 3919 1
+ 52 269
* 5 51
+ 3927 268
+ 1 268
= 3928 3929
spec 53 1 673
refl 3926
law 3932
subst 3930 52 1 3931 3933
* 5 396
+ 3927 59
= 3935 3936
spec 73 51 2355
spec 3937 1 3938
subst 3925 3926 3904 3934 3939
refl 3922
law 3941
subst 3924 3916 3904 3940 3942
+ 1 3919
= 3920 3944
= 3918 1
* 51 51
+ 3947 55
* 51 5
+ 3947 3949
= 3950 1
+ 51 55
+ 51 3949
= 3953 396
spec 56 1 673
refl 3952
law 3956
subst 3954 55 1 3955 3957
+ 1 3949
= 3950 3959
spec 56 51 673
refl 3948
law 3962
subst 3960 3947 51 3961 3963
subst 3951 3952 396 3958 3964
= 3915 3948
* 51 8
+ 3949 55
= 3967 3968
all 3969
spec 74 51 673
spec 3970 51 3971
spec 3966 1 3972
subst 3946 3948 396 3965 3973
refl 3917
law 3975
subst 3945 3915 396 3974 3976
subst 3921 3922 3912 3943 3977
* 357 1
+ 55 59
= 3979 3980
all 3981
spec 80 51 673
spec 3982 1 3983
spec 3981 396 3984
subst 3911 3917 3912 3978 3985
subst 3911 3912 3906 3914 3986
* 396 184
* 357 6
= 3989 3979
= 6 1
spec 15 1 673
spec 14 51 3992
+ 5 51
= 1 3994
= 3994 1
+ 1 0
s 3997
+ 5 0
s 3999
= 4000 184
add0 1
law 4002
refl 3998
law 4004
subst 4001 3997 1 4003 4005
addS 1 0
law 4007
subst 3996 3998 184 4006 4008
refl 3347
law 4010
subst 3995 3347 184 4009 4011
subst 3991 3347 396 3993 4012
refl 3988
law 4014
subst 3990 184 396 4013 4015
* 1 6
= 476 4017
refl 3728
law 4019
subst 4018 184 396 4013 4020
subst 3908 3988 3909 4016 4021
subst 3908 3909 3906 3987 4022
subst 3907 3728 3906 4023 4020
+ 51 269
+ 4025 3897
+ 51 268
+ 4027 3901
= 4028 1
+ 269 3897
+ 51 4030
+ 268 3901
+ 51 4032
= 4033 396
= 4032 1
+ 269 1
+ 1 4036
+ 268 5
+ 5 4038
= 4039 8
+ 268 1
= 4041 3929
spec 15 269 673
spec 4042 1 4043
refl 4037
law 4045
subst 4040 4036 3904 4044 4046
+ 268 8
+ 5 4041
= 4048 4049
+ 326 1
+ 5 4051
= 2312 4052
all 4053
spec 34 269 673
spec 4054 1 4055
spec 4050 1 4056
subst 4035 4037 3905 4047 4057
refl 4031
law 4059
subst 4034 4030 3905 4058 4060
+ 4027 1
+ 51 4041
= 4062 4063
spec 3322 269 3323
spec 4064 3897 4065
subst 4029 4031 3906 4061 4066
+ 1 3901
= 3902 4068
= 474 1
+ 269 51
spec 4042 51 4043
+ 268 51
= 1 4073
= 4073 1
+ 269 0
s 4076
+ 268 0
s 4078
= 4079 184
add0 269
law 4081
refl 4077
law 4083
subst 4080 4076 269 4082 4084
addS 269 0
law 4086
subst 4075 4077 3729 4085 4087
refl 4071
law 4089
subst 4074 4071 3729 4088 4090
subst 4070 4071 4025 4072 4091
refl 3898
law 4093
subst 4069 3729 4025 4092 4094
subst 3903 4026 3906 4067 4095
subst 3903 3906 3728 4024 4096
mp 3899 3900 4097
intro 4098
gen 4099
mp 481 3896 4100
intro 4101
+ 390 17
+ 4103 1
= 4104 135
imp 4105 89
all 4106
imp 4107 89
= 463 4103
imp 4109 89
all 4110
imp 4111 89
+ 222 112
s 4113
+ 4114 1
+ 438 112
= 4115 4116
imp 4117 89
all 4118
imp 4119 89
+ 4116 1
= 4121 5
imp 4122 89
all 4123
imp 4124 89
= 4115 5
imp 4126 89
all 4127
imp 4128 89
imp 4125 4129
imp 4120 4130
+ 240 127
s 4132
+ 4133 1
= 4134 17
imp 4135 89
all 4136
imp 4137 89
= 4134 5
imp 4139 89
all 4140
imp 4141 89
imp 108 4142
imp 4138 4143
all 4144
+ 1472 5
s 135
spec 125 4147 673
spec 4145 4146 4148
spec 4131 25 4149
= 4147 4146
= 462 1
imp 4152 4129
spec 110 4147 673
spec 4153 4146 4154
= 1 4103
s 128
= 391 4157
spec 11 112 673
spec 4158 5 4159
refl 4146
law 4161
subst 4156 4146 4147 4160 4162
mp 4151 4155 4163
mp 4112 4150 4164
= 439 127
imp 4166 89
all 4167
imp 4168 89
= 4121 228
imp 4170 89
all 4171
imp 4172 89
imp 121 4173
imp 4169 4174
= 731 222
imp 4176 89
all 4177
imp 4178 89
+ 730 17
+ 4180 1
= 4181 246
imp 4182 89
all 4183
imp 4184 89
imp 108 4185
imp 4179 4186
all 4187
= 831 112
imp 4189 89
all 4190
imp 4191 89
+ 830 17
+ 4193 1
= 4194 135
imp 4195 89
all 4196
imp 4197 89
imp 108 4198
imp 4192 4199
all 4200
all 4201
spec 144 1472 673
spec 4202 17 4203
spec 4188 5 4204
spec 4175 1 4205
mp 395 4206 673
mp 108 4207 673
mp 4108 4165 4208
intro 4209
intro 4210
gen 4211
gen 4212
gen 4213
gen 4214
mp 473 4102 4215
intro 4216
imp 195 89
spec 456 1 673
spec 455 5 4219
mp 4218 4220 673
mp 177 673 4221
intro 4222
dne 4223
intro 4224
gen 4225
gen 4226
mp 461 4217 4227
intro 4228
= 1 5
imp 4230 89
spec 201 1 673
spec 200 5 4232
imp 121 89
= 8 112
imp 4235 89
all 4236
imp 4237 89
imp 4234 4238
spec 197 5 673
spec 4239 1 4240
mp 191 4241 673
mp 195 4233 4242
= 17 1
imp 4244 121
spec 110 5 673
spec 4245 1 4246
refl 1
law 4248
subst 4230 1 5 673 4249
mp 104 4247 4250
mp 108 673 4251
intro 4252
mp 4231 4243 4253
intro 4254
gen 4255
gen 4256
mp 457 4229 4257
intro 4258
= 381 224
imp 4260 89
all 4261
imp 4262 89
= 222 0
imp 4264 89
= 127 0
= 1 222
refl 127
law 4268
subst 4267 127 0 673 4269
= 0 222
imp 4271 89
= 2 240
imp 4273 89
all 4274
imp 4275 89
= 0 1
imp 4277 89
imp 4278 2788
imp 97 4279
spec 201 0 673
spec 4280 222 4281
spec 97 222 673
mp 4276 4282 4283
refl 0
law 4285
subst 182 0 222 673 4286
mp 4264 673 4287
intro 4288
mp 4272 4284 4289
subst 1947 0 127 4270 4290
intro 4291
= 518 0
= 292 0
imp 183 4264
imp 4294 4295
spec 374 127 673
spec 4296 222 4297
= 709 1
= 1 703
refl 429
law 4301
subst 4300 429 518 2575 4302
subst 4299 429 0 673 4303
mp 4293 4298 4304
mp 4265 4305 673
mp 4266 4292 4306
intro 4307
= 344 51
= 381 51
imp 4310 89
all 4311
imp 4312 89
spec 172 51 673
+ 2185 1
= 4315 51
imp 4316 89
all 4317
imp 4318 89
= 381 2185
imp 4320 89
all 4321
imp 4322 89
= 381 2158
imp 4324 89
all 4325
imp 4326 89
+ 2158 1
= 4328 5
imp 4329 89
all 4330
imp 4331 89
imp 4332 422
imp 4327 4333
= 381 17
imp 4335 89
all 4336
imp 4337 89
imp 108 422
imp 4338 4339
all 4340
spec 125 380 673
spec 4341 342 4342
spec 4334 51 4343
spec 427 341 673
mp 4263 4345 673
mp 4323 4344 4346
= 4315 2185
imp 4348 89
all 4349
imp 4350 89
= 4328 2158
imp 4352 89
all 4353
imp 4354 89
imp 4332 4332
imp 4355 4356
+ 2181 1
= 4358 17
imp 4359 89
all 4360
imp 4361 89
= 4358 5
imp 4363 89
all 4364
imp 4365 89
imp 108 4366
imp 4362 4367
all 4368
spec 125 342 673
spec 4369 342 4370
spec 4357 51 4371
= 342 342
imp 2264 4332
spec 110 342 673
spec 4374 342 4375
mp 4373 4376 2492
mp 4351 4372 4377
* 222 2265
+ 2185 4379
+ 4380 1
= 4381 51
imp 4382 89
all 4383
imp 4384 89
= 4315 4380
imp 4386 89
all 4387
imp 4388 89
* 240 342
+ 2158 4390
= 4328 4391
imp 4392 89
all 4393
imp 4394 89
+ 4391 1
= 4396 5
imp 4397 89
all 4398
imp 4399 89
imp 4400 4332
imp 4395 4401
spec 4369 344 4370
spec 4402 51 4403
= 344 344
spec 4387 343 673
refl 344
law 4407
mp 4405 4406 4408
intro 4409
mp 4389 4404 4410
= 4380 1
imp 4412 4400
spec 110 344 673
spec 4413 51 4414
mp 4309 4415 673
mp 4385 4411 4416
mp 4319 4378 4417
mp 4319 4347 4418
mp 4313 4314 4419
intro 4420
dne 4421
intro 4422
+ 51 2266
= 4424 51
= 1 240
refl 222
law 4427
subst 4426 222 0 673 4428
+ 51 2278
= 4430 1
+ 51 0
add0 51
law 4433
= 4430 396
+ 51 2276
refl 4436
law 4437
subst 4435 2276 0 2389 4438
subst 4431 4432 51 4434 4439
subst 4425 0 222 4429 4440
subst 4412 346 51 4441 673
mp 4309 4423 4442
intro 4443
mp 4265 4308 4444
intro 4445
= 286 0
= 359 222
imp 4448 89
all 4449
imp 4450 89
= 381 246
imp 4452 89
all 4453
imp 4454 89
imp 4451 4455
imp 4447 4456
spec 388 112 673
spec 4457 17 4458
mp 324 4459 673
mp 437 4460 673
mp 4263 4446 4461
intro 4462
intro 4463
intro 4464
intro 4465
intro 4466
gen 4467
gen 4468
gen 4469
gen 4470
gen 4471
gen 4472
mp 454 4259 4473
intro 4474
s 3947
+ 4476 1
= 4477 268
imp 4478 89
all 4479
imp 4480 89
= 381 4476
imp 4482 89
all 4483
imp 4484 89
= 4477 5
imp 4486 89
all 4487
imp 4488 89
imp 4489 422
imp 4485 4490
spec 4341 4476 4342
spec 4491 269 4492
= 380 4476
= 380 1
imp 4495 422
spec 110 380 673
spec 4496 4476 4497
+ 51 51
= 1 4476
= 4476 1
= 1 4499
= 4499 1
s 4432
= 4504 184
refl 4504
law 4506
subst 4505 4432 51 4434 4507
addS 51 0
law 4509
subst 4503 4504 380 4508 4510
refl 4499
law 4512
subst 4502 4499 380 4511 4513
= 4476 184
refl 4476
law 4516
subst 4515 3947 51 3961 4517
subst 4501 380 4499 4514 4518
subst 4500 4476 4499 4519 4517
subst 4495 4499 4476 4520 4514
mp 4494 4498 4521
mp 4485 4493 4522
= 4041 268
imp 4524 89
all 4525
imp 4526 89
= 4477 326
imp 4528 89
all 4529
imp 4530 89
= 4051 5
imp 4532 89
all 4533
imp 4534 89
imp 4535 4489
imp 4531 4536
= 4477 17
imp 4538 89
all 4539
imp 4540 89
imp 108 4489
imp 4541 4542
all 4543
spec 125 4476 673
spec 4544 269 4545
spec 4537 269 4546
= 4477 69
imp 4548 89
all 4549
imp 4550 89
imp 2788 4551
imp 3452 4552
imp 4338 4553
= 381 112
imp 4555 89
all 4556
imp 4557 89
* 51 17
s 4559
+ 4560 1
= 4561 148
imp 4562 89
all 4563
imp 4564 89
imp 108 4565
imp 400 4566
imp 4558 4567
all 4568
all 4569
spec 412 51 673
spec 4570 1 4571
spec 4569 51 4572
spec 4554 1 4573
mp 422 4574 673
spec 417 0 673
mp 3452 4575 4576
= 396 380
imp 4578 89
all 4579
imp 4580 89
imp 422 2788
imp 4581 4582
spec 2793 380 2794
spec 4583 1 4584
spec 102 51 673
mp 4581 4585 4586
mp 422 4587 673
mp 2788 4577 4588
mp 4481 4547 4589
= 269 269
= 268 1
imp 4592 4535
spec 110 269 673
spec 4593 269 4594
refl 269
law 4596
mp 4591 4595 4597
mp 4527 4590 4598
mp 4481 4523 4599
intro 4600
gen 4601
mp 428 4475 4602
intro 4603
spec 2801 1 2802
spec 97 1 673
mp 97 4605 4606
gen 4607
mp 418 4604 4608
intro 4609
= 402 3758
imp 4611 89
all 4612
imp 4613 89
s 3790
+ 4615 1
* 438 112
= 4616 4617
imp 4618 89
all 4619
imp 4620 89
+ 4617 1
= 4622 5
imp 4623 89
all 4624
imp 4625 89
= 4616 5
imp 4627 89
all 4628
imp 4629 89
imp 4626 4630
imp 4621 4631
s 1618
+ 4633 1
= 4634 17
imp 4635 89
all 4636
imp 4637 89
= 4634 5
imp 4639 89
all 4640
imp 4641 89
imp 108 4642
imp 4638 4643
all 4644
* 1472 5
s 148
spec 125 4647 673
spec 4645 4646 4648
spec 4632 70 4649
+ 146 51
+ 4651 1
= 4652 3758
imp 4653 89
all 4654
imp 4655 89
= 402 4651
imp 4657 89
all 4658
imp 4659 89
+ 3790 51
= 4616 4661
imp 4662 89
all 4663
imp 4664 89
+ 4661 1
= 4666 5
imp 4667 89
all 4668
imp 4669 89
imp 4670 4630
imp 4665 4671
+ 148 51
spec 4645 4673 4648
spec 4672 4646 4674
= 4647 4673
= 401 1
imp 4677 4630
spec 110 4647 673
spec 4678 4673 4679
* 5 112
+ 51 4681
= 1 4651
= 4651 1
+ 4681 51
+ 3785 1
+ 1 3785
= 4686 4687
spec 15 4681 673
spec 4688 51 4689
= 4651 3347
spec 2431 5 2432
refl 4673
law 4693
subst 4691 148 4681 4692 4694
subst 4684 4685 4682 4690 4695
subst 4683 4673 4682 4696 4694
s 4681
+ 3785 51
= 1 4699
= 4699 1
+ 4681 0
s 4702
+ 3785 0
s 4704
= 4705 184
add0 4681
law 4707
refl 4703
law 4709
subst 4706 4702 4681 4708 4710
addS 4681 0
law 4712
subst 4701 4703 4698 4711 4713
refl 4685
law 4715
subst 4700 4685 4698 4714 4716
= 401 184
refl 4647
law 4719
subst 4718 148 4681 4692 4720
subst 4677 4698 4685 4717 4721
subst 4677 4685 4682 4690 4722
subst 4677 4682 4673 4697 4723
mp 4676 4680 4724
mp 4660 4675 4725
+ 146 17
+ 4727 1
= 4728 3758
imp 4729 89
all 4730
imp 4731 89
= 4652 4727
imp 4733 89
all 4734
imp 4735 89
+ 3790 112
= 4666 4737
imp 4738 89
all 4739
imp 4740 89
+ 4737 1
= 4742 5
imp 4743 89
all 4744
imp 4745 89
imp 4746 4670
imp 4741 4747
+ 1618 51
+ 4749 1
= 4750 17
imp 4751 89
all 4752
imp 4753 89
= 4750 5
imp 4755 89
all 4756
imp 4757 89
imp 108 4758
imp 4754 4759
all 4760
+ 148 5
spec 125 4673 673
spec 4761 4762 4763
spec 4748 4646 4764
= 147 146
imp 4766 89
all 4767
imp 4768 89
+ 3790 1
= 4770 3790
imp 4771 89
all 4772
imp 4773 89
+ 3790 5
= 4666 4775
imp 4776 89
all 4777
imp 4778 89
imp 2788 4779
imp 4774 4780
+ 1618 1
= 4782 1618
imp 4783 89
all 4784
imp 4785 89
+ 1618 17
+ 4787 1
+ 1618 5
= 4788 4789
imp 4790 89
all 4791
imp 4792 89
imp 108 4793
imp 4786 4794
all 4795
* 238 222
+ 4797 1
= 4798 112
imp 4799 89
all 4800
imp 4801 89
+ 4797 17
+ 4803 1
= 4804 135
imp 4805 89
all 4806
imp 4807 89
imp 108 4808
imp 4802 4809
all 4810
all 4811
spec 144 148 673
spec 4812 148 4813
spec 4796 51 4814
spec 4781 5 4815
spec 92 148 673
mp 4769 4816 4817
mp 400 4818 673
mp 4736 4765 4819
= 4762 4646
= 4727 1
imp 4822 4746
spec 110 4762 673
spec 4823 4646 4824
+ 5 4681
= 1 3758
= 3758 1
* 431 5
* 786 17
= 4830 1
+ 3949 148
+ 4559 146
= 4833 1
+ 5 148
+ 17 146
= 4836 25
refl 4835
law 4838
subst 4837 148 4681 4692 4839
+ 1 146
= 4833 4841
spec 56 5 673
refl 4832
law 4844
subst 4842 3949 5 4843 4845
subst 4834 4835 4826 4840 4846
* 786 1
+ 55 286
= 4848 4849
spec 3982 112 3983
spec 4850 5 4851
subst 4831 4832 4826 4847 4852
= 3758 772
= 390 1
+ 112 51
spec 2483 51 2484
+ 127 51
= 1 4858
= 4858 1
+ 112 0
s 4861
+ 127 0
s 4863
= 4864 184
add0 112
law 4866
refl 4862
law 4868
subst 4865 4861 112 4867 4869
addS 112 0
law 4871
subst 4860 4862 1472 4870 4872
refl 4856
law 4874
subst 4859 4856 1472 4873 4875
subst 4855 4856 431 4857 4876
refl 4646
law 4878
subst 4854 1472 431 4877 4879
subst 4828 4829 4826 4853 4880
subst 4827 4646 4826 4881 4879
+ 4681 5
spec 4688 5 4689
= 4727 42
refl 4762
law 4886
subst 4885 148 4681 4692 4887
subst 4822 4883 4826 4884 4888
subst 4822 4826 4646 4882 4889
mp 4821 4825 4890
mp 4732 4820 4891
mp 4656 4726 4892
mp 4614 4650 4893
= 4622 291
imp 4895 89
all 4896
imp 4897 89
imp 121 4898
imp 4169 4899
* 730 17
+ 4901 1
= 4902 285
imp 4903 89
all 4904
imp 4905 89
imp 108 4906
imp 4179 4907
all 4908
* 830 17
+ 4910 1
= 4911 148
imp 4912 89
all 4913
imp 4914 89
imp 108 4915
imp 4192 4916
all 4917
all 4918
spec 157 1472 673
spec 4919 17 4920
spec 4909 5 4921
spec 4900 1 4922
mp 395 4923 673
mp 108 4924 673
mp 3763 4894 4925
intro 4926
intro 4927
intro 4928
gen 4929
gen 4930
gen 4931
gen 4932
mp 413 4610 4933
intro 4934
= 359 18
imp 4936 89
all 4937
imp 4938 89
= 381 358
imp 4940 89
all 4941
imp 4942 89
+ 51 17
s 4944
= 381 4945
imp 4946 89
all 4947
imp 4948 89
+ 4945 1
= 4950 5
imp 4951 89
all 4952
imp 4953 89
imp 4954 422
imp 4949 4955
s 396
spec 4341 4957 4342
spec 4956 8 4958
= 380 4957
spec 4496 4957 4497
subst 4230 1 0 673 4249
= 1 4504
= 4504 1
subst 4964 380 4499 4514 4508
subst 4963 4504 4499 4965 4507
subst 4495 4499 4504 4966 4514
subst 4960 0 1 4962 4967
mp 4960 4961 4968
mp 4943 4959 4969
= 25 18
imp 4971 89
all 4972
imp 4973 89
= 4950 112
imp 4975 89
all 4976
imp 4977 89
imp 121 4954
imp 4978 4979
= 433 17
imp 4981 89
all 4982
imp 4983 89
= 433 5
imp 4985 89
all 4986
imp 4987 89
imp 108 4988
imp 4984 4989
all 4990
spec 125 4957 673
spec 4991 5 4992
spec 4980 8 4993
mp 363 4994 673
= 5 8
spec 4245 8 4246
= 17 25
+ 17 0
= 1 4999
add0 5
law 5001
refl 3999
law 5003
subst 5000 3999 5 5002 5004
subst 4998 0 1 4962 5005
mp 4996 4997 5006
mp 4974 4995 5007
mp 4939 4970 5008
intro 5009
imp 1782 182
imp 768 5011
spec 378 5 673
spec 5012 1 5013
mp 267 5014 673
mp 367 5015 673
mp 182 5010 5016
intro 5017
= 359 112
imp 5019 89
all 5020
imp 5021 89
imp 5022 1782
spec 369 5 673
spec 5023 1 5024
mp 363 5025 673
mp 367 5018 5026
intro 5027
intro 5028
gen 5029
gen 5030
mp 389 4935 5031
intro 5032
imp 371 89
= 64 0
spec 374 1 673
spec 373 5 5036
= 1397 1
= 1 69
refl 59
law 5040
subst 5039 59 64 2335 5041
subst 5038 59 0 673 5042
mp 5035 5037 5043
= 0 5
imp 2788 4278
spec 180 0 673
spec 5046 5 5047
= 396 159
imp 5049 89
all 5050
imp 5051 89
imp 177 2788
imp 5052 5053
spec 2793 184 2794
spec 5054 5 5055
mp 417 5056 4607
mp 367 5057 673
mp 400 5048 5058
= 1 17
refl 5
law 5061
subst 5060 5 0 673 5062
mp 5045 5059 5063
intro 5064
mp 5034 5044 5065
intro 5066
intro 5067
gen 5068
gen 5069
mp 379 5033 5070
intro 5071
spec 189 1 673
mp 183 5073 673
= 17 0
* 0 184
= 211 5076
* 112 184
= 5078 5076
= 112 0
imp 5079 5080
* 127 184
= 5082 212
= 127 5
imp 5083 5084
all 5085
spec 220 17 673
spec 5086 0 5087
spec 5081 1 5088
mp 5077 5089 673
intro 5090
* 112 6
= 5092 1
= 323 1
* 0 6
= 1 5095
spec 49 184 673
refl 5076
law 5098
subst 5096 5076 0 5097 5099
subst 5094 0 5076 5100 673
= 5092 288
subst 5060 5 184 673 5062
refl 211
law 5104
subst 5102 184 5 5103 5105
subst 5093 69 5076 5101 5106
mp 5077 5091 5107
mp 5075 673 5108
intro 5109
gen 5110
mp 187 5074 5111
intro 5112
dne 5113
intro 5114
intro 5115
gen 5116
gen 5117
mp 375 5072 5118
intro 5119
= 7 358
imp 5121 89
all 5122
imp 5123 89
= 160 4945
imp 5125 89
all 5126
imp 5127 89
imp 4954 177
imp 5128 5129
= 1473 17
imp 5131 89
all 5132
imp 5133 89
= 1473 5
imp 5135 89
all 5136
imp 5137 89
imp 108 5138
imp 5134 5139
all 5140
spec 125 184 673
spec 5141 4957 5142
spec 5130 5 5143
= 8 357
imp 5145 89
all 5146
imp 5147 89
spec 166 1 673
spec 165 396 5149
= 3347 396
spec 5146 51 673
mp 5151 5152 3993
intro 5153
mp 5148 5150 5154
mp 5124 5144 5155
mp 363 5156 673
intro 5157
gen 5158
gen 5159
mp 370 5120 5160
intro 5161
* 222 0
+ 343 5163
+ 342 5164
+ 5165 0
* 240 0
+ 4379 5167
+ 2185 5168
+ 5169 0
= 5170 1
* 127 0
+ 345 5172
+ 0 5173
+ 5174 51
* 240 2265
+ 5176 5163
+ 0 5177
+ 5178 51
= 5179 1
* 1 3353
* 1 3298
+ 5182 3299
+ 5182 5183
+ 5181 5184
+ 51 5185
+ 51 5176
= 1 5187
= 5187 396
= 5176 1
* 222 2295
+ 1397 326
+ 1397 5192
+ 268 5193
* 240 5194
= 5195 1
* 222 269
* 222 2294
+ 5197 5198
* 240 268
* 240 5193
+ 5200 5201
= 5202 1
+ 5181 5198
* 5 240
* 5 5205
+ 5206 5201
+ 5206 1
= 5207 5208
= 5201 1
* 222 64
* 222 2293
+ 5211 5212
* 240 1397
* 240 5192
+ 5214 5215
= 5216 1
+ 5182 5212
* 5 965
+ 5219 5215
+ 5219 1
= 5220 5221
= 5215 1
+ 5211 3173
+ 5214 3185
= 5225 1
+ 5182 3173
+ 5219 3185
= 5228 5221
= 3185 1
* 17 305
= 5231 70
spec 2573 5 2574
refl 3351
law 5234
subst 5232 285 3298 5233 5235
* 3298 5
* 965 1
* 17 1431
= 5238 5239
* 148 1
* 112 59
= 5241 5242
all 5243
spec 86 5 673
spec 5244 222 5245
spec 5240 5 5246
* 305 17
= 5248 772
refl 3368
law 5250
subst 5249 285 3298 5233 5251
= 1 5248
* 305 1
* 240 70
= 5254 5255
* 2583 1
* 238 59
= 5257 5258
all 5259
spec 86 222 673
spec 5260 5 5261
spec 5256 5 5262
subst 5253 3368 3173 5263 5251
subst 5230 3368 5237 5252 5264
subst 5230 5237 3351 5247 5265
subst 5230 3351 3299 5236 5266
refl 5227
law 5268
subst 5229 3173 3299 5267 5269
+ 1 3185
= 5225 5271
= 5214 1
* 1 285
* 5 305
= 5275 59
refl 5274
law 5277
subst 5276 285 3298 5233 5278
* 3353 5
* 5205 1
* 5 1431
= 5281 5282
spec 85 222 3364
spec 5283 5 5284
* 292 5
* 2601 17
= 5287 772
spec 2573 1 2574
refl 5286
law 5290
subst 5288 292 3353 5289 5291
= 1 5287
spec 5260 1 5261
spec 3379 5 5294
subst 5293 5286 5211 5295 5291
subst 5273 5286 5280 5292 5296
subst 5273 5280 5274 5285 5297
subst 5273 5274 5182 5279 5298
refl 5224
law 5300
subst 5272 5211 5182 5299 5301
subst 5226 5227 5183 5270 5302
* 240 2307
+ 5214 1431
= 5304 5305
spec 2587 64 2588
spec 5306 268 5307
subst 5223 5224 5183 5303 5308
refl 5218
law 5310
subst 5222 5212 5183 5309 5311
+ 1 5215
= 5216 5313
refl 5213
law 5315
subst 5314 5211 5182 5299 5316
subst 5217 5218 5184 5312 5317
spec 5306 2293 5307
subst 5210 5213 5184 5318 5319
refl 5204
law 5321
subst 5209 5198 5184 5320 5322
+ 1 5201
= 5202 5324
= 5200 1
* 1 292
* 5 2601
= 5328 59
refl 5327
law 5330
subst 5329 292 3353 5289 5331
* 3353 1
spec 5283 1 5284
* 292 1
* 2601 5
= 5336 64
refl 5335
law 5338
subst 5337 292 3353 5289 5339
= 1 5336
spec 3379 1 5294
subst 5341 5335 5197 5342 5339
subst 5326 5335 5333 5340 5343
subst 5326 5333 5327 5334 5344
subst 5326 5327 5181 5332 5345
refl 5199
law 5347
subst 5325 5197 5181 5346 5348
subst 5203 5204 5185 5323 5349
* 240 4041
+ 5200 1431
= 5351 5352
spec 2587 269 2588
spec 5353 2294 5354
subst 5196 5199 5185 5350 5355
= 5176 1431
refl 345
law 5358
subst 5357 273 2295 2385 5359
subst 5190 5191 5185 5356 5360
refl 346
law 5362
subst 5189 345 5185 5361 5363
subst 5188 346 5186 5364 5363
+ 5185 51
* 17 965
+ 5219 5367
+ 5219 5368
+ 5206 5369
+ 5370 51
= 5371 1
+ 51 5184
+ 5181 5373
+ 5206 396
+ 51 5208
= 5375 5376
* 17 238
* 17 5378
+ 5379 8
+ 5379 1
+ 5 5381
= 5380 5382
all 5383
spec 34 5181 673
spec 5384 51 5385
spec 5377 5184 5386
+ 5184 51
+ 5181 5388
+ 5369 51
+ 5206 5390
= 5391 5208
= 5390 1
+ 51 5183
+ 5182 5394
+ 5219 396
+ 51 5221
= 5396 5397
* 112 238
* 17 5399
+ 5400 8
+ 5400 1
+ 5 5402
= 5401 5403
all 5404
spec 34 5182 673
spec 5405 51 5406
spec 5398 5183 5407
+ 5183 51
+ 5182 5409
+ 5368 51
+ 5219 5411
= 5412 5221
= 5411 1
+ 5182 3300
spec 5398 3299 5407
+ 5182 3305
+ 5367 51
+ 5219 5418
= 5419 5221
+ 5367 1
+ 1 5367
= 5421 5422
spec 15 3299 673
spec 5423 51 5424
refl 5417
law 5426
subst 5420 3305 3300 5425 5427
+ 5368 1
+ 5219 5421
= 5429 5430
+ 5400 5
+ 5432 1
= 5433 5401
all 5434
spec 23 5182 673
spec 5435 3299 5436
spec 5431 51 5437
subst 5414 5417 5415 5428 5438
subst 5414 5415 5394 5416 5439
refl 5410
law 5441
subst 5413 5409 5394 5440 5442
+ 5369 1
+ 5219 5429
= 5444 5445
spec 5435 5183 5436
spec 5446 51 5447
subst 5393 5410 5395 5443 5448
subst 5393 5395 5373 5408 5449
refl 5389
law 5451
subst 5392 5388 5373 5450 5452
+ 5370 1
+ 5206 5444
= 5454 5455
+ 5379 5
+ 5457 1
= 5458 5380
all 5459
spec 23 5181 673
spec 5460 5184 5461
spec 5456 51 5462
subst 5372 5389 5374 5453 5463
subst 5372 5374 5186 5387 5464
= 5179 3347
= 5178 1
+ 0 5185
spec 3 5185 673
= 5178 2
= 5177 1
+ 5185 0
add0 5185
law 5473
+ 5185 5172
+ 5370 5163
= 5476 5454
mul0 127
law 5478
refl 5475
law 5480
subst 5477 5172 0 5479 5481
+ 1 5163
= 5177 5483
refl 5173
law 5485
subst 5484 345 5185 5361 5486
subst 5471 5475 5472 5482 5487
subst 5471 5472 5185 5474 5488
refl 5174
law 5490
subst 5470 5173 5185 5489 5491
subst 5467 5468 5185 5469 5492
refl 5175
law 5494
subst 5466 5174 5185 5493 5495
subst 5180 5366 5186 5465 5496
subst 5180 5186 346 5365 5497
+ 5165 338
+ 5174 331
= 5499 5500
* 240 1395
* 222 1398
+ 5502 5503
+ 779 5504
+ 5169 5505
* 222 1395
* 240 1398
+ 5507 5508
+ 769 5509
+ 5178 5510
= 5506 5511
+ 5510 1
+ 5505 51
= 5513 5514
+ 5169 1
= 5516 5179
imp 5515 5517
imp 5512 5518
* 238 0
+ 4390 5520
+ 2158 5521
* 238 327
* 240 334
+ 5523 5524
+ 519 5525
+ 5522 5526
* 238 342
+ 5528 5167
+ 0 5529
* 240 327
* 238 334
+ 5531 5532
+ 516 5533
+ 5530 5534
= 5527 5535
+ 5534 1
+ 5526 5
= 5537 5538
+ 5522 1
+ 5530 5
= 5540 5541
imp 5539 5542
imp 5536 5543
all 5544
* 238 2185
* 506 0
+ 5546 5547
+ 2181 5548
+ 5549 17
* 506 2185
+ 5551 5520
+ 0 5552
* 238 769
* 506 779
+ 5554 5555
+ 707 5556
+ 5553 5557
= 5550 5558
+ 5557 1
= 5560 18
+ 5549 1
+ 5553 5
= 5562 5563
imp 5561 5564
imp 5559 5565
all 5566
all 5567
* 505 0
+ 2159 5569
+ 2157 5570
+ 5571 17
+ 2161 5547
+ 0 5573
+ 5574 112
= 5572 5575
+ 5571 1
+ 5574 5
= 5577 5578
imp 226 5579
imp 5576 5580
all 5581
all 5582
all 5583
* 505 2181
* 698 0
+ 5585 5586
+ 2180 5587
+ 5588 17
= 5589 224
+ 5588 1
= 5591 228
imp 226 5592
imp 5590 5593
all 5594
all 5595
all 5596
all 5597
spec 236 5165 673
spec 5598 5174 5599
spec 5584 331 5600
spec 5568 338 5601
spec 5545 51 5602
spec 5519 0 5603
+ 5164 337
+ 5173 330
= 5605 5606
+ 342 334
+ 0 327
= 5608 5609
+ 2185 779
+ 0 769
= 5611 5612
+ 5168 1
+ 5177 5509
= 5614 5615
+ 779 1
+ 5169 5617
= 5618 5511
imp 5616 5619
imp 5613 5620
+ 2158 519
+ 0 516
= 5622 5623
+ 5521 1
+ 5529 5
= 5625 5626
+ 519 1
+ 5522 5628
+ 516 5
+ 5530 5630
= 5629 5631
imp 5627 5632
imp 5624 5633
all 5634
+ 2181 710
+ 0 707
= 5636 5637
+ 5548 1
= 5639 18
+ 710 1
+ 5549 5641
+ 0 17
+ 707 5
+ 5643 5644
= 5642 5645
imp 5640 5646
imp 5638 5647
all 5648
all 5649
+ 2157 525
+ 0 513
= 5651 5652
+ 2157 112
+ 525 1
+ 5654 5655
+ 513 5
+ 5643 5657
= 5656 5658
imp 226 5659
imp 5653 5660
all 5661
all 5662
all 5663
+ 2180 127
+ 0 706
= 5665 5666
+ 2180 112
+ 5668 128
+ 706 5
+ 5643 5670
= 5669 5671
imp 226 5672
imp 5667 5673
all 5674
all 5675
all 5676
all 5677
+ 2197 127
+ 0 222
= 5679 5680
+ 2197 112
+ 5682 128
+ 5643 246
= 5683 5684
imp 226 5685
imp 5681 5686
all 5687
all 5688
all 5689
all 5690
all 5691
+ 2221 127
= 5693 241
+ 2221 112
+ 5695 128
= 5696 247
imp 226 5697
imp 5694 5698
all 5699
all 5700
all 5701
all 5702
all 5703
all 5704
spec 257 342 673
spec 5705 0 5706
spec 5692 327 5707
spec 5678 334 5708
spec 5664 5164 5709
spec 5650 5173 5710
spec 5635 330 5711
spec 5621 337 5712
+ 327 0
+ 334 342
= 5714 5715
+ 769 1
+ 779 2185
= 5717 5718
+ 1 769
= 5611 5720
imp 5719 5721
+ 516 1
+ 519 5
= 5723 5724
+ 5 519
+ 1 516
= 5726 5727
imp 5725 5728
all 5729
+ 707 1
= 5731 18
+ 1 707
= 259 5733
imp 5732 5734
all 5735
all 5736
spec 265 327 673
spec 5737 334 5738
spec 5730 342 5739
spec 5722 0 5740
+ 515 269
+ 5742 0
+ 2430 286
* 128 128
+ 5744 5745
= 5743 5746
imp 4447 5747
spec 277 112 673
spec 5748 17 5749
mp 324 5750 673
mp 5716 5741 5751
mp 5610 5713 5752
= 5606 5605
+ 5177 1
+ 5168 5504
= 5755 5756
= 5756 5755
imp 5757 5758
+ 5529 1
+ 5521 5
= 5760 5761
= 5761 5760
imp 5762 5763
all 5764
+ 5552 1
= 5766 18
= 18 5766
imp 5767 5768
all 5769
all 5770
spec 283 5173 673
spec 5771 5164 5772
spec 5765 337 5773
spec 5759 330 5774
+ 273 272
+ 0 270
= 5776 5777
= 649 2538
= 241 2540
+ 2265 1
+ 0 1395
= 5781 5782
+ 5507 1431
+ 5177 5784
+ 5502 292
+ 5168 5786
= 5785 5787
imp 5783 5788
imp 5780 5789
= 647 2652
+ 342 1
+ 0 5
= 5792 5793
+ 2601 2584
+ 5529 5795
+ 2583 1431
+ 5521 5797
= 5796 5798
imp 5794 5799
imp 5791 5800
all 5801
= 584 2654
= 4315 18
+ 5551 309
+ 2583 2687
+ 5805 5806
* 506 17
+ 5546 5808
+ 2718 2584
+ 5809 5810
= 5807 5811
imp 5804 5812
imp 5803 5813
all 5814
all 5815
+ 506 505
= 683 5817
* 505 112
+ 5819 5808
+ 2718 2701
+ 5820 5821
* 506 112
* 505 17
+ 5823 5824
+ 2700 2687
+ 5825 5826
= 5822 5827
imp 226 5828
imp 5818 5829
all 5830
all 5831
all 5832
+ 698 127
+ 505 698
= 5834 5835
* 698 112
+ 5837 5824
+ 291 2810
+ 5838 5839
+ 5819 1555
* 698 5
+ 5842 286
+ 5841 5843
= 5840 5844
imp 226 5845
imp 5836 5846
all 5847
all 5848
all 5849
all 5850
+ 552 127
+ 698 222
= 5852 5853
* 552 112
+ 5855 1555
+ 5856 293
* 552 17
+ 5837 5858
+ 5859 287
= 5857 5860
imp 226 5861
imp 5854 5862
all 5863
all 5864
all 5865
all 5866
all 5867
+ 539 127
= 5869 241
* 539 112
+ 5871 305
+ 5872 293
* 539 17
+ 308 5874
+ 5875 287
= 5873 5876
imp 226 5877
imp 5870 5878
all 5879
all 5880
all 5881
all 5882
all 5883
all 5884
spec 321 222 673
spec 5885 127 5886
spec 5868 222 5887
spec 5851 127 5888
spec 5833 273 5889
spec 5816 0 5890
spec 5802 270 5891
spec 5790 272 5892
mp 5779 5893 2632
+ 1395 1
+ 1398 2265
= 5895 5896
+ 2265 1398
+ 1 1395
= 5898 5899
imp 5897 5900
+ 327 1
+ 334 5
= 5902 5903
+ 5 334
+ 1 327
= 5905 5906
imp 5904 5907
all 5908
= 5717 18
= 259 5720
imp 5910 5911
all 5912
all 5913
spec 265 270 673
spec 5914 272 5915
spec 5909 273 5916
spec 5901 0 5917
+ 770 0
+ 773 2924
= 5919 5920
imp 768 5921
spec 277 5 673
spec 5922 1 5923
mp 267 5924 673
mp 275 5918 5925
mp 5778 5894 5926
mp 5754 5775 5927
mp 5607 5753 5928
mp 5501 5604 5929
mp 340 5930 673
subst 5171 5175 346 5498 5931
* 5 127
* 1 5933
* 5 5933
+ 5935 2275
+ 5934 5936
+ 5934 5937
+ 3292 5938
= 1 5170
+ 5939 0
add0 5939
law 5942
= 5170 3997
= 5169 1
+ 5934 5935
+ 5934 5946
+ 3292 5947
+ 2275 5948
* 17 222
* 5 5950
* 17 5950
+ 5951 5952
+ 5951 5953
+ 3299 5954
+ 2288 5955
= 5956 1
+ 5935 2274
+ 5934 5958
+ 5934 5959
+ 3292 5960
+ 326 5961
+ 5952 2287
+ 5951 5963
+ 5951 5964
+ 3299 5965
+ 325 5966
= 5967 1
+ 326 5960
+ 3292 5969
+ 325 5965
+ 3299 5971
= 5972 3308
= 5971 1
+ 326 5959
+ 5934 5975
+ 325 5964
+ 5951 5977
+ 5951 1
= 5978 5979
= 5977 1
+ 326 5958
+ 5934 5982
+ 325 5963
+ 5951 5984
= 5985 5979
+ 5952 1
+ 325 5987
+ 325 1
+ 5952 5989
= 5988 5990
+ 5 3086
= 2409 5992
all 5993
spec 34 326 673
spec 5994 5935 5995
spec 5991 2274 5996
refl 5983
law 5998
subst 5986 5982 5936 5997 5999
+ 325 5979
+ 5951 5989
= 6001 6002
spec 5994 5934 5995
spec 6003 5958 6004
subst 5981 5983 5937 6000 6005
refl 5976
law 6007
subst 5980 5975 5937 6006 6008
spec 6003 5959 6004
subst 5974 5976 5938 6009 6010
refl 5970
law 6012
subst 5973 5969 5938 6011 6013
+ 325 3308
+ 3299 5989
= 6015 6016
spec 5994 3292 5995
spec 6017 5960 6018
subst 5968 5970 5939 6014 6019
+ 2274 5948
+ 326 6021
+ 2287 5955
+ 325 6023
= 6024 5989
= 6023 1
+ 5935 2273
+ 5934 6027
+ 5934 6028
+ 3292 6029
+ 333 6030
+ 5952 2286
+ 5951 6032
+ 5951 6033
+ 3299 6034
+ 778 6035
= 6036 1
+ 333 6029
+ 3292 6038
+ 778 6034
+ 3299 6040
= 6041 3308
= 6040 1
+ 333 6028
+ 5934 6044
+ 778 6033
+ 5951 6046
= 6047 5979
= 6046 1
+ 333 6027
+ 5934 6050
+ 778 6032
+ 5951 6052
= 6053 5979
+ 778 5987
+ 5952 2404
= 6055 6056
+ 518 8
+ 518 1
+ 5 6059
= 6058 6060
all 6061
spec 34 333 673
spec 6062 5935 6063
spec 6057 2273 6064
refl 6051
law 6066
subst 6054 6050 5958 6065 6067
+ 778 5979
+ 5951 2404
= 6069 6070
spec 6062 5934 6063
spec 6071 6027 6072
subst 6049 6051 5959 6068 6073
refl 6045
law 6075
subst 6048 6044 5959 6074 6076
spec 6071 6028 6072
subst 6043 6045 5960 6077 6078
refl 6039
law 6080
subst 6042 6038 5960 6079 6081
+ 778 3308
+ 3299 2404
= 6083 6084
spec 6062 3292 6063
spec 6085 6029 6086
subst 6037 6039 5961 6082 6087
+ 2273 5948
+ 333 6089
+ 2286 5955
+ 778 6091
= 6092 2404
= 6091 1
+ 5935 325
+ 5934 6095
+ 5934 6096
+ 3292 6097
+ 333 6098
+ 5952 515
+ 5951 6100
+ 5951 6101
+ 3299 6102
+ 778 6103
= 6104 1
+ 333 6097
+ 3292 6106
+ 778 6102
+ 3299 6108
= 6109 3308
= 6108 1
+ 333 6096
+ 5934 6112
+ 778 6101
+ 5951 6114
= 6115 5979
= 6114 1
+ 333 6095
+ 5934 6118
+ 778 6100
+ 5951 6120
= 6121 5979
spec 6057 325 6064
refl 6119
law 6124
subst 6122 6118 6027 6123 6125
spec 6071 6095 6072
subst 6117 6119 6028 6126 6127
refl 6113
law 6129
subst 6116 6112 6028 6128 6130
spec 6071 6096 6072
subst 6111 6113 6029 6131 6132
refl 6107
law 6134
subst 6110 6106 6029 6133 6135
spec 6085 6097 6086
subst 6105 6107 6030 6136 6137
+ 325 5948
+ 333 6139
+ 515 5955
+ 778 6141
= 6142 2404
= 6141 1
+ 325 5947
+ 3292 6145
+ 515 5954
+ 3299 6147
= 6148 3308
= 6147 1
+ 325 5946
+ 5934 6151
+ 515 5953
+ 5951 6153
= 6154 5979
= 6153 1
+ 325 5935
+ 5934 6157
+ 515 5952
+ 5951 6159
= 6160 5979
= 3086 2428
spec 15 325 673
spec 6162 5935 6163
refl 6158
law 6165
subst 6161 6157 6095 6164 6166
+ 515 5979
+ 5951 3086
= 6168 6169
+ 514 8
+ 5 3097
= 6171 6172
all 6173
spec 34 325 673
spec 6174 5934 6175
spec 6170 5935 6176
subst 6156 6158 6096 6167 6177
refl 6152
law 6179
subst 6155 6151 6096 6178 6180
spec 6170 5946 6176
subst 6150 6152 6097 6181 6182
refl 6146
law 6184
subst 6149 6145 6097 6183 6185
+ 515 3308
+ 3299 3086
= 6187 6188
spec 6174 3292 6175
spec 6189 5947 6190
subst 6144 6146 6098 6186 6191
refl 6140
law 6193
subst 6143 6139 6098 6192 6194
+ 2286 1
+ 778 3086
= 6196 6197
+ 518 5
+ 6199 1
= 6200 6058
all 6201
spec 23 333 673
spec 6202 325 6203
spec 6198 5948 6204
subst 6094 6140 6099 6195 6205
subst 6094 6099 6030 6138 6206
refl 6090
law 6208
subst 6093 6089 6030 6207 6209
+ 2287 1
+ 778 6196
= 6211 6212
spec 6202 2273 6203
spec 6213 5948 6214
subst 6026 6090 6031 6210 6215
subst 6026 6031 5961 6088 6216
refl 6022
law 6218
subst 6025 6021 5961 6217 6219
+ 325 6211
= 2290 6221
spec 2411 2274 2412
spec 6222 5948 6223
subst 5957 6022 5962 6220 6224
subst 5957 5962 5939 6020 6225
+ 2275 5164
+ 2288 5168
= 6228 2290
= 5168 1
+ 5948 0
add0 5948
law 6232
+ 5948 5163
+ 5955 5167
+ 5955 1
= 6235 6236
mul0 222
law 6238
refl 6234
law 6240
subst 6237 5163 0 6239 6241
+ 1 5167
= 5168 6243
= 4379 1
* 127 2295
* 222 5194
= 6247 1
* 127 2294
+ 489 6249
* 222 5193
+ 3173 6251
= 6252 1
+ 3292 6249
+ 3299 6251
= 6255 3308
= 6251 1
* 127 64
* 127 2293
+ 6258 6259
* 222 1397
* 222 5192
+ 6261 6262
= 6263 1
+ 5934 6259
+ 5951 6262
= 6266 5979
= 6262 1
* 127 268
+ 6258 6269
* 222 326
+ 6261 6271
= 6272 1
+ 5934 6269
+ 5951 6271
= 6275 5979
= 6271 1
* 5 291
* 222 17
* 17 6279
= 6280 70
spec 3354 5 3355
refl 6278
law 6283
subst 6281 291 5933 6282 6284
* 5933 5
* 5950 1
* 17 292
= 6287 6288
spec 5244 127 5245
spec 6289 5 6290
* 291 5
* 6279 17
= 6293 772
refl 6292
law 6295
subst 6294 291 5933 6282 6296
= 1 6293
* 6279 1
* 222 70
= 6299 6300
spec 3380 5 3381
spec 6301 5 6302
subst 6298 6292 6269 6303 6296
subst 6277 6292 6286 6297 6304
subst 6277 6286 6278 6291 6305
subst 6277 6278 5935 6285 6306
refl 6274
law 6308
subst 6276 6269 5935 6307 6309
+ 1 6271
= 6272 6311
= 6261 1
* 1 291
* 5 6279
= 6315 59
refl 6314
law 6317
subst 6316 291 5933 6282 6318
* 2430 5
spec 3363 5 3365
* 286 5
* 285 17
= 6323 772
refl 6322
law 6325
subst 6324 286 2430 3356 6326
= 1 6323
spec 3376 5 3382
subst 6328 6322 6258 6329 6326
subst 6313 6322 6320 6327 6330
subst 6313 6320 6314 6321 6331
subst 6313 6314 5934 6319 6332
refl 6270
law 6334
subst 6312 6258 5934 6333 6335
subst 6273 6274 5946 6310 6336
* 222 2307
+ 6261 292
= 6338 6339
spec 2604 64 2605
spec 6340 268 6341
subst 6268 6270 5946 6337 6342
refl 6265
law 6344
subst 6267 6259 5946 6343 6345
+ 1 6262
= 6263 6347
refl 6260
law 6349
subst 6348 6258 5934 6333 6350
subst 6264 6265 5947 6346 6351
spec 6340 2293 6341
subst 6257 6260 5947 6352 6353
refl 6254
law 6355
subst 6256 6249 5947 6354 6356
+ 1 6251
= 6252 6358
refl 6250
law 6360
subst 6359 489 3292 3387 6361
subst 6253 6254 5948 6357 6362
* 222 4041
+ 3173 292
= 6364 6365
spec 2604 269 2605
spec 6366 2294 6367
subst 6248 6250 5948 6363 6368
= 4379 292
refl 343
law 6371
subst 6370 273 2295 2385 6372
subst 6245 6246 5948 6369 6373
refl 5164
law 6375
subst 6244 343 5948 6374 6376
subst 6230 6234 6231 6242 6377
subst 6230 6231 5948 6233 6378
refl 6227
law 6380
subst 6229 5164 5948 6379 6381
+ 1 5168
= 5169 6383
refl 5165
law 6385
subst 6384 342 2275 2495 6386
subst 5945 6227 5949 6382 6387
subst 5945 5949 5939 6226 6388
refl 5166
law 6390
subst 5944 5165 5939 6389 6391
subst 5171 5941 5939 5943 6392
subst 5940 5166 5939 6393 6391
+ 2275 343
+ 2288 4379
= 6396 2290
refl 6395
law 6398
subst 6397 343 5948 6374 6399
+ 1 4379
= 4380 6401
subst 6402 342 2275 2495 4408
subst 4412 6395 5949 6400 6403
subst 4412 5949 5939 6226 6404
subst 4412 5939 5166 6394 6405
subst 4412 5166 346 5932 6406
intro 6407
intro 6408
intro 6409
gen 6410
gen 6411
gen 6412
gen 6413
gen 6414
gen 6415
mp 356 5162 6416
intro 6417
+ 3790 146
+ 6419 293
+ 766 6279
+ 6421 287
= 6420 6422
+ 306 6421
+ 310 6419
= 6424 6425
* 506 127
+ 6427 304
+ 429 308
+ 6428 6429
* 238 127
+ 6431 5823
+ 1618 3790
+ 6432 6433
= 6430 6434
+ 6433 1
+ 305 285
+ 6429 6437
= 6436 6438
+ 6428 1
+ 6432 6437
= 6440 6441
imp 6439 6442
imp 6435 6443
* 505 222
+ 6445 6427
+ 703 6431
+ 6446 6447
* 506 222
* 505 127
+ 6449 6450
+ 4797 1618
+ 6451 6452
= 6448 6453
+ 6452 1
+ 6447 5
= 6455 6456
+ 6446 1
+ 6451 5
= 6458 6459
imp 6457 6460
imp 6454 6461
all 6462
+ 1688 6445
+ 6464 17
* 505 240
* 698 222
+ 6466 6467
* 506 240
+ 6469 4797
+ 6468 6470
= 6465 6471
+ 6470 1
= 6473 18
+ 6464 1
+ 6468 5
= 6475 6476
imp 6474 6477
imp 6472 6478
all 6479
all 6480
* 552 238
+ 6482 1688
+ 6483 17
* 698 238
* 552 240
+ 6485 6486
+ 6487 112
= 6484 6488
+ 6483 1
+ 6487 5
= 6490 6491
imp 226 6492
imp 6489 6493
all 6494
all 6495
all 6496
* 539 506
+ 6498 6482
+ 6499 17
= 6500 224
+ 6499 1
= 6502 228
imp 226 6503
imp 6501 6504
all 6505
all 6506
all 6507
all 6508
spec 236 306 673
spec 6509 310 6510
spec 6497 6419 6511
spec 6481 6421 6512
spec 6463 287 6513
spec 6444 293 6514
+ 506 222
= 6516 647
+ 6427 2584
+ 429 1431
+ 6518 6519
+ 6431 2687
+ 1618 292
+ 6521 6522
= 6520 6523
imp 6517 6524
+ 505 240
= 6526 584
+ 5826 5795
+ 5821 5797
= 6528 6529
imp 6527 6530
all 6531
= 2856 683
+ 5842 2701
+ 69 2687
+ 6534 6535
+ 2700 2810
+ 2718 70
+ 6537 6538
= 6536 6539
imp 6533 6540
all 6541
all 6542
+ 552 17
+ 698 112
= 6544 6545
* 552 5
+ 6547 2810
+ 6548 289
* 552 1
+ 5842 6550
+ 6551 294
= 6549 6552
imp 6546 6553
all 6554
all 6555
all 6556
+ 539 17
= 6558 224
* 539 5
+ 6560 286
+ 6561 289
* 539 1
+ 291 6563
+ 6564 294
= 6562 6565
imp 6559 6566
all 6567
all 6568
all 6569
all 6570
spec 302 238 673
spec 6571 240 6572
spec 6557 222 6573
spec 6543 127 6574
spec 6532 112 6575
spec 6525 17 6576
mp 242 6577 673
mp 6426 6515 6578
+ 3798 3785
+ 6580 293
+ 5950 778
+ 6582 287
= 6581 6583
+ 6419 6582
+ 6421 6580
= 6585 6586
* 112 240
+ 6588 518
+ 6433 6589
+ 1622 3798
+ 6429 6591
= 6590 6592
+ 6591 1
+ 6589 6437
= 6594 6595
imp 6596 6439
imp 6593 6597
* 127 238
+ 6599 709
+ 6452 6600
* 222 238
+ 6602 1622
+ 6447 6603
= 6601 6604
+ 6603 1
+ 6600 5
= 6606 6607
imp 6608 6457
imp 6605 6609
all 6610
+ 6470 17
+ 509 6449
* 240 506
+ 6614 6602
+ 6613 6615
= 6612 6616
+ 6615 1
= 6618 18
+ 6613 5
= 6473 6620
imp 6619 6621
imp 6617 6622
all 6623
all 6624
* 505 238
+ 6626 6469
+ 6627 17
+ 701 6466
+ 6629 112
= 6628 6630
+ 6627 1
+ 6629 5
= 6632 6633
imp 226 6634
imp 6631 6635
all 6636
all 6637
all 6638
* 698 506
+ 6640 6626
+ 6641 17
= 6642 224
+ 6641 1
= 6644 228
imp 226 6645
imp 6643 6646
all 6647
all 6648
all 6649
all 6650
spec 236 6419 673
spec 6651 6421 6652
spec 6639 6580 6653
spec 6625 6582 6654
spec 6611 287 6655
spec 6598 293 6656
= 6590 1
+ 778 3798
+ 5950 6659
+ 3785 6660
= 1 6592
= 6592 1
+ 3785 3798
+ 6582 6664
+ 3798 1622
+ 6589 6666
= 6667 1
+ 3785 6659
+ 5950 6669
+ 3798 1
+ 6588 6671
+ 6588 1
+ 3798 6673
= 6672 6674
+ 6599 8
+ 6599 1
+ 5 6677
= 6676 6678
all 6679
spec 34 5950 673
spec 6680 3785 6681
spec 6675 6659 6682
+ 778 6664
+ 5950 6684
+ 518 6666
+ 6588 6686
= 6687 6673
+ 518 6671
+ 3798 6059
= 6689 6690
+ 709 8
+ 5 2547
= 6692 6693
all 6694
spec 34 778 673
spec 6695 3785 6696
spec 6691 3798 6697
refl 6685
law 6699
subst 6688 6684 6669 6698 6700
+ 6589 1
+ 6588 6059
= 6702 6703
+ 6599 5
+ 6705 1
= 6706 6676
all 6707
spec 23 5950 673
spec 6708 778 6709
spec 6704 6664 6710
subst 6668 6685 6670 6701 6711
subst 6668 6670 6661 6683 6712
+ 6582 6580
+ 6589 6591
= 6715 6702
+ 1622 1
+ 1 1622
= 6717 6718
spec 15 3798 673
spec 6719 3785 6720
refl 6714
law 6722
subst 6716 6580 6664 6721 6723
+ 1 6591
= 6592 6725
= 6429 1
+ 778 5950
+ 1 518
= 6059 6729
spec 15 778 673
spec 6730 5950 6731
+ 778 6279
+ 518 308
= 6734 6059
spec 2573 17 2574
refl 6733
law 6737
subst 6735 6279 5950 6736 6738
+ 1 308
= 6429 6740
spec 3354 112 3355
refl 6421
law 6743
subst 6741 766 778 6742 6744
subst 6727 6733 6728 6739 6745
subst 6727 6728 6582 6732 6746
refl 6586
law 6748
subst 6726 6421 6582 6747 6749
subst 6663 6714 6665 6724 6750
subst 6663 6665 6661 6713 6751
subst 6662 6586 6661 6752 6749
+ 6664 6582
+ 6666 6589
= 6755 1
+ 3798 6582
+ 3785 6757
+ 1622 6589
+ 3798 6759
= 6760 6671
= 6759 1
+ 3798 778
+ 5950 6763
+ 1622 518
+ 6588 6765
= 6766 6673
spec 6719 778 6720
refl 6764
law 6769
subst 6767 6763 6659 6768 6770
+ 1622 6673
+ 6588 6717
= 6772 6773
+ 6602 8
+ 6602 1
+ 5 6776
= 6775 6777
all 6778
spec 34 3798 673
spec 6779 5950 6780
spec 6774 778 6781
subst 6762 6764 6660 6771 6782
refl 6758
law 6784
subst 6761 6757 6660 6783 6785
+ 6666 1
+ 3798 6717
= 6787 6788
+ 1622 5
+ 6790 1
+ 1622 8
= 6791 6792
all 6793
spec 23 3785 673
spec 6794 3798 6795
spec 6789 6582 6796
subst 6756 6758 6661 6786 6797
+ 1 6589
= 6590 6799
= 6433 1
+ 3798 146
+ 1622 3790
= 6803 6717
refl 6802
law 6805
subst 6804 146 3785 3793 6806
+ 1 3790
= 6433 6808
spec 2573 112 2574
refl 6419
law 6811
subst 6809 3790 3798 6810 6812
subst 6801 6802 6580 6807 6813
subst 6801 6580 6664 6721 6814
refl 6585
law 6816
subst 6800 6419 6664 6815 6817
subst 6658 6754 6661 6798 6818
subst 6658 6661 6586 6753 6819
mp 6587 6657 6820
+ 3298 2430
+ 6822 293
+ 3353 5933
+ 6824 287
= 6823 6825
+ 6580 6824
+ 6582 6822
= 6827 6828
+ 5205 5950
+ 6591 6830
+ 965 3298
+ 6589 6832
= 6831 6833
+ 6832 1
+ 6830 6437
= 6835 6836
imp 6837 6596
imp 6834 6838
+ 5378 6588
+ 6603 6840
+ 5399 965
+ 6600 6842
= 6841 6843
+ 6842 1
+ 6840 5
= 6845 6846
imp 6847 6608
imp 6844 6848
all 6849
+ 6615 17
* 222 506
+ 6852 524
* 127 506
+ 6854 5399
+ 6853 6855
= 6851 6856
+ 6855 1
= 6858 18
+ 6853 5
= 6618 6860
imp 6859 6861
imp 6857 6862
all 6863
all 6864
* 238 505
+ 6866 6614
+ 6867 17
* 240 505
+ 6869 715
+ 6870 112
= 6868 6871
+ 6867 1
+ 6870 5
= 6873 6874
imp 226 6875
imp 6872 6876
all 6877
all 6878
all 6879
* 506 698
+ 6881 6866
+ 6882 17
= 6883 224
+ 6882 1
= 6885 228
imp 226 6886
imp 6884 6887
all 6888
all 6889
all 6890
all 6891
spec 236 6580 673
spec 6892 6582 6893
spec 6880 6822 6894
spec 6865 6824 6895
spec 6850 287 6896
spec 6839 293 6897
= 228 341
+ 1622 288
+ 5205 70
+ 6900 6901
+ 6588 286
+ 965 59
+ 6903 6904
= 6902 6905
imp 6899 6906
= 245 649
+ 2601 292
+ 69 286
+ 6909 6910
+ 285 1431
+ 291 70
+ 6912 6913
= 6911 6914
imp 6908 6915
all 6916
all 6917
+ 238 17
+ 240 112
= 6919 6920
+ 5797 289
+ 5795 294
= 6922 6923
imp 6921 6924
all 6925
all 6926
all 6927
+ 506 17
= 6929 224
+ 2718 286
+ 6931 289
+ 291 2687
+ 6933 294
= 6932 6934
imp 6930 6935
all 6936
all 6937
all 6938
all 6939
spec 302 112 673
spec 6940 17 6941
spec 6928 5 6942
spec 6918 1 6943
spec 298 222 6944
spec 6907 127 6945
mp 226 6946 673
mp 6829 6898 6947
+ 6279 2601
+ 6832 6949
= 6950 1
+ 5933 3298
+ 3353 6952
+ 2430 6953
= 1 6836
= 6836 1
+ 2430 3298
+ 6824 6957
+ 3298 965
+ 6830 6959
= 6960 1
+ 2430 6952
+ 3353 6962
+ 3298 1
+ 5205 6964
+ 5205 1
+ 3298 6966
= 6965 6967
+ 5378 8
+ 5378 1
+ 5 6970
= 6969 6971
all 6972
spec 34 3353 673
spec 6973 2430 6974
spec 6968 6952 6975
+ 5933 6957
+ 3353 6977
+ 5950 6959
+ 5205 6979
= 6980 6966
+ 5950 6964
+ 5950 1
+ 3298 6983
= 6982 6984
+ 6588 8
+ 5 6673
= 6986 6987
all 6988
spec 34 5933 673
spec 6989 2430 6990
spec 6985 3298 6991
refl 6978
law 6993
subst 6981 6977 6962 6992 6994
+ 6830 1
+ 5205 6983
= 6996 6997
+ 5378 5
+ 6999 1
= 7000 6969
all 7001
spec 23 3353 673
spec 7002 5933 7003
spec 6998 6957 7004
subst 6961 6978 6963 6995 7005
subst 6961 6963 6954 6976 7006
= 6836 6996
= 6437 1
+ 965 1
+ 1 965
= 7010 7011
spec 15 3298 673
spec 7012 2430 7013
+ 3298 286
+ 965 285
= 7016 7010
refl 7015
law 7018
subst 7017 286 2430 3356 7019
+ 1 285
= 6437 7021
refl 287
law 7023
subst 7022 285 3298 5233 7024
subst 7009 7015 6822 7020 7025
subst 7009 6822 6957 7014 7026
refl 6825
law 7028
subst 7008 287 6957 7027 7029
subst 6956 6958 6954 7007 7030
subst 6955 6825 6954 7031 7029
+ 6957 6824
+ 6959 6830
= 7034 1
+ 3298 6824
+ 2430 7036
+ 965 6830
+ 3298 7038
= 7039 6964
= 7038 1
+ 3298 5933
+ 3353 7042
+ 965 5950
+ 5205 7044
= 7045 6966
spec 7012 5933 7013
refl 7043
law 7048
subst 7046 7042 6952 7047 7049
+ 965 6966
+ 5205 7010
= 7051 7052
+ 5399 8
+ 5399 1
+ 5 7055
= 7054 7056
all 7057
spec 34 3298 673
spec 7058 3353 7059
spec 7053 5933 7060
subst 7041 7043 6953 7050 7061
refl 7037
law 7063
subst 7040 7036 6953 7062 7064
+ 6959 1
+ 3298 7010
= 7066 7067
+ 965 5
+ 7069 1
+ 965 8
= 7070 7071
all 7072
spec 23 2430 673
spec 7073 3298 7074
spec 7068 6824 7075
subst 7035 7037 6954 7065 7076
+ 6957 293
+ 6959 6949
= 7079 7066
= 6949 1
+ 5933 3353
+ 1 5950
= 6983 7083
spec 15 5933 673
spec 7084 3353 7085
+ 5933 292
+ 5950 2601
= 7088 6983
refl 7087
law 7090
subst 7089 292 3353 5289 7091
+ 1 2601
= 6949 7093
refl 293
law 7095
subst 7094 291 5933 6282 7096
subst 7081 7087 7082 7092 7097
subst 7081 7082 6824 7086 7098
refl 7078
law 7100
subst 7080 293 6824 7099 7101
+ 1 6949
= 6950 7103
refl 6823
law 7105
subst 7104 6822 6957 7014 7106
subst 6951 7078 7033 7102 7107
subst 6951 7033 6954 7077 7108
subst 6951 6954 6825 7032 7109
mp 6826 6948 7110
mp 6584 6821 7111
mp 6423 6579 7112
intro 7113
intro 7114
gen 7115
gen 7116
gen 7117
gen 7118
gen 7119
gen 7120
gen 7121
gen 7122
mp 322 6418 7123
intro 7124
+ 323 291
+ 6437 7126
= 7127 1
* 223 5
* 224 1
+ 7129 7130
* 6920 17
* 649 5
+ 7132 7133
= 7134 1
* 224 5
+ 7136 7130
* 649 17
+ 7138 7133
= 7139 1
* 223 1
+ 7136 7141
* 6920 5
+ 7138 7143
= 7144 1
+ 4681 5933
+ 3353 7146
+ 772 7147
+ 146 148
+ 6949 7149
= 1 7150
= 7150 1
+ 772 4681
+ 6824 7153
+ 4681 3785
+ 6830 7155
= 7156 1
+ 772 7146
+ 3353 7158
+ 4681 1
+ 5205 7160
+ 4681 6966
= 7161 7162
spec 6973 772 6974
spec 7163 7146 7164
+ 5933 7153
+ 3353 7166
+ 5950 7155
+ 5205 7168
= 7169 6966
= 7168 1
+ 5933 4681
+ 772 7172
+ 5950 3785
+ 4681 7174
= 7175 7160
spec 7084 4681 7085
refl 7173
law 7178
subst 7176 7172 7146 7177 7179
+ 5950 7160
+ 4681 6983
= 7181 7182
spec 6989 772 6990
spec 7183 4681 7184
subst 7171 7173 7158 7180 7185
refl 7167
law 7187
subst 7170 7166 7158 7186 7188
spec 6998 7153 7004
subst 7157 7167 7159 7189 7190
subst 7157 7159 7148 7165 7191
+ 6824 294
+ 6830 7149
= 7194 6996
= 7149 1
+ 4681 772
spec 4688 772 4689
+ 4681 70
+ 3785 148
= 7200 4686
= 288 3811
spec 66 17 673
spec 7202 1 7203
refl 7199
law 7205
subst 7201 70 772 7204 7206
+ 1 148
= 7149 7208
refl 294
law 7210
subst 7209 148 4681 4692 7211
subst 7196 7199 7197 7207 7212
subst 7196 7197 7153 7198 7213
refl 7193
law 7215
subst 7195 294 7153 7214 7216
+ 1 7149
= 7150 7218
refl 295
law 7220
subst 7219 293 6824 7099 7221
subst 7152 7193 7154 7217 7222
subst 7152 7154 7148 7192 7223
subst 7151 295 7148 7224 7221
+ 772 3353
+ 7146 7226
+ 3785 5950
+ 4681 5205
+ 7228 7229
= 7230 1
+ 772 6824
+ 4681 7232
+ 4681 6830
+ 3785 7234
= 7235 1
+ 4681 6824
+ 772 7237
+ 3785 6830
+ 4681 7239
= 7240 7160
+ 3785 6966
+ 5205 4686
= 7242 7243
+ 3798 8
+ 5 6671
= 7245 7246
all 7247
spec 34 4681 673
spec 7248 3353 7249
spec 7244 5933 7250
refl 7238
law 7252
subst 7241 7237 7147 7251 7253
+ 3785 7160
+ 4681 4686
= 7255 7256
spec 7248 772 7249
spec 7257 6824 7258
subst 7236 7238 7148 7254 7259
+ 5933 7226
+ 4681 7261
+ 5950 7229
+ 3785 7263
= 7264 4686
= 7263 1
+ 772 7082
+ 5950 5205
+ 4681 7268
= 7269 7160
refl 7267
law 7271
subst 7270 7082 6824 7086 7272
spec 7183 3353 7184
subst 7266 7267 7232 7273 7274
refl 7262
law 7276
subst 7265 7261 7232 7275 7277
+ 7228 1
+ 3785 6983
= 7279 7280
+ 3798 5
+ 7282 1
= 7283 7245
all 7284
spec 23 4681 673
spec 7285 5933 7286
spec 7281 7226 7287
subst 7231 7262 7233 7278 7288
subst 7231 7233 7148 7260 7289
+ 7146 7141
+ 7228 7143
= 7292 7279
= 7143 1
+ 17 222
* 7295 1
+ 112 240
* 7297 5
= 7298 1
+ 70 292
+ 148 2601
= 7301 1
+ 772 292
+ 4681 2601
= 7304 7160
refl 7303
law 7306
subst 7305 292 3353 5289 7307
= 7301 7093
refl 7300
law 7310
subst 7309 70 772 7204 7311
subst 7302 7303 7226 7308 7312
* 7297 1
+ 288 1431
= 7314 7315
spec 2473 222 2474
spec 7316 1 7317
subst 7299 7300 7226 7313 7318
= 7143 64
spec 2630 17 2631
refl 7141
law 7322
subst 7320 223 7295 7321 7323
subst 7294 7296 7226 7319 7324
refl 7291
law 7326
subst 7293 7141 7226 7325 7327
+ 1 7143
= 7144 7329
= 7138 1
* 2397 5
* 2538 17
= 7333 1
+ 148 291
+ 146 6279
= 7336 1
+ 4681 291
+ 3785 6279
= 7339 4686
refl 7338
law 7341
subst 7340 291 5933 6282 7342
+ 1 6279
= 7336 7344
refl 7335
law 7346
subst 7345 148 4681 4692 7347
subst 7337 7338 7146 7343 7348
* 2538 1
+ 286 292
= 7350 7351
* 246 1
+ 292 59
= 7353 7354
all 7355
spec 80 112 673
spec 7356 127 7357
spec 7352 5 7358
subst 7334 7335 7146 7349 7359
= 7138 772
+ 1 222
= 227 7362
spec 15 127 673
spec 7363 112 7364
refl 7136
law 7366
subst 7361 224 2397 7365 7367
subst 7331 7332 7146 7360 7368
refl 7142
law 7370
subst 7330 7136 7146 7369 7371
subst 7145 7291 7227 7328 7372
subst 7145 7227 7148 7290 7373
subst 7145 7148 295 7225 7374
+ 7138 64
= 7139 7376
= 1 6920
refl 223
law 7379
subst 7378 223 224 673 7380
refl 7137
law 7382
subst 7377 224 223 7381 7383
subst 7140 7142 295 7375 7384
+ 772 7133
= 7134 7386
refl 7131
law 7388
subst 7387 223 224 673 7389
subst 7135 7137 295 7385 7390
+ 1397 3298
+ 2430 7392
+ 3811 7393
= 1 7134
+ 3811 2430
+ 7392 7396
+ 333 965
+ 7398 6952
= 7399 1
+ 3811 6957
+ 1397 7401
+ 5933 6959
+ 333 7403
= 7404 1
+ 1397 6957
+ 3811 7406
+ 333 6959
+ 5933 7408
+ 5933 1
= 7409 7410
+ 333 6964
+ 333 1
+ 3298 7413
= 7412 7414
+ 778 8
+ 5 2404
= 7416 7417
all 7418
spec 34 1397 673
spec 7419 2430 7420
spec 7415 3298 7421
refl 7407
law 7423
subst 7411 7406 7393 7422 7424
+ 333 7410
+ 5933 7413
= 7426 7427
spec 7419 3811 7420
spec 7428 6957 7429
subst 7405 7407 7394 7425 7430
+ 3298 7396
+ 1397 7432
+ 965 6952
+ 333 7434
= 7435 7413
= 7434 1
+ 3811 6822
+ 5933 6832
= 7439 7410
refl 7438
law 7441
subst 7440 6822 6957 7014 7442
+ 965 7410
+ 5933 7010
= 7444 7445
spec 7058 3811 7059
spec 7446 2430 7447
subst 7437 7438 7401 7443 7448
refl 7433
law 7450
subst 7436 7432 7401 7449 7451
+ 7398 1
+ 333 7010
= 7453 7454
+ 778 5
+ 7456 1
= 7457 7416
all 7458
spec 23 1397 673
spec 7459 3298 7460
spec 7455 7396 7461
subst 7400 7433 7402 7452 7462
subst 7400 7402 7394 7431 7463
+ 7392 7130
+ 7398 7133
= 7466 7453
= 7133 1
* 2538 5
= 7469 1
+ 291 285
= 7471 1
+ 3811 286
+ 5933 285
= 7474 7410
refl 7473
law 7476
subst 7475 286 2430 3356 7477
= 7471 7021
spec 2431 1 2432
refl 2468
law 7481
subst 7479 288 3811 7480 7482
subst 7472 7473 7396 7478 7483
spec 7352 1 7358
subst 7470 2468 7396 7484 7485
= 7133 64
refl 7130
law 7488
subst 7487 224 2397 7365 7489
subst 7468 2467 7396 7486 7490
refl 7465
law 7492
subst 7467 7130 7396 7491 7493
+ 1 7133
= 7134 7495
= 7132 1
* 7295 5
* 7297 17
= 7499 1
+ 69 285
+ 323 305
= 7502 1
+ 1397 285
+ 333 305
= 7505 7413
refl 7504
law 7507
subst 7506 285 3298 5233 7508
+ 1 305
= 7502 7510
spec 7202 5 7203
refl 7501
law 7513
subst 7511 69 1397 7512 7514
subst 7503 7504 7392 7509 7515
spec 7316 5 7317
subst 7500 7501 7392 7516 7517
= 7132 772
refl 7129
law 7520
subst 7519 223 7295 7321 7521
subst 7497 7498 7392 7518 7522
subst 7496 7129 7392 7523 7389
subst 7135 7465 7397 7494 7524
subst 7135 7397 7394 7464 7525
subst 7395 7131 7394 7526 7389
+ 3811 1397
+ 6957 7528
+ 5933 333
+ 6959 7530
= 7531 1
+ 3811 7392
+ 2430 7533
+ 3298 7410
+ 5933 6964
= 7535 7536
+ 5 7010
= 7071 7538
all 7539
spec 34 2430 673
spec 7540 3811 7541
spec 7537 7392 7542
+ 3298 7528
+ 2430 7544
+ 965 7530
+ 3298 7546
= 7547 6964
= 7546 1
+ 3298 1397
+ 3811 7550
+ 965 333
+ 5933 7552
= 7553 7410
spec 7012 1397 7013
refl 7551
law 7556
subst 7554 7550 7392 7555 7557
spec 7446 1397 7447
subst 7549 7551 7533 7558 7559
refl 7545
law 7561
subst 7548 7544 7533 7560 7562
spec 7068 7528 7075
subst 7532 7545 7534 7563 7564
subst 7532 7534 7394 7543 7565
+ 6957 289
+ 6959 7126
= 7568 7066
= 7126 1
+ 1397 3811
+ 1 333
= 7413 7572
spec 15 1397 673
spec 7573 3811 7574
+ 1397 288
+ 333 291
= 7577 7413
refl 7576
law 7579
subst 7578 288 3811 7480 7580
+ 1 291
= 7126 7582
refl 289
law 7584
subst 7583 69 1397 7512 7585
subst 7570 7576 7571 7581 7586
subst 7570 7571 7528 7575 7587
refl 7567
law 7589
subst 7569 289 7528 7588 7590
+ 1 7126
= 7127 7592
refl 290
law 7594
subst 7593 287 6957 7027 7595
subst 7128 7567 7529 7591 7596
subst 7128 7529 7394 7566 7597
subst 7128 7394 7131 7527 7598
subst 7128 7131 295 7391 7599
intro 7600
gen 7601
gen 7602
gen 7603
gen 7604
gen 7605
gen 7606
mp 303 7125 7607
intro 7608
= 341 1
refl 113
law 7611
= 1 228
subst 7613 113 18 673 7612
subst 7610 113 113 7612 7614
refl 18
law 7616
subst 7610 18 113 7615 7617
intro 7618
gen 7619
gen 7620
gen 7621
gen 7622
mp 284 7609 7623
intro 7624
+ 1395 0
= 7626 1
= 1395 1
s 380
s 7629
* 7630 59
+ 270 7631
* 7630 69
+ 1395 7633
= 7634 1
+ 64 2294
+ 64 7636
+ 269 7637
= 1 5896
= 5896 1
+ 64 64
+ 7641 2295
+ 1397 1397
+ 7643 5194
= 7644 1
+ 269 7636
+ 64 7646
+ 1397 4041
= 7648 2308
+ 333 8
+ 5 7413
= 7650 7651
all 7652
spec 34 64 673
spec 7653 269 7654
spec 7649 7636 7655
+ 64 2295
+ 64 7657
+ 1397 5194
+ 1397 7659
= 7660 2307
spec 7649 2294 7655
refl 7658
law 7663
subst 7661 7657 7646 7662 7664
+ 7643 1
+ 1397 2307
= 7666 7667
+ 333 5
+ 7669 1
= 7670 7650
all 7671
spec 23 64 673
spec 7672 64 7673
spec 7668 2295 7674
subst 7645 7658 7647 7665 7675
subst 7645 7647 7638 7656 7676
+ 7641 273
+ 7643 2265
= 7679 7666
refl 7678
law 7681
subst 7680 273 2295 2385 7682
+ 1 2265
= 5896 7684
= 1398 2307
refl 272
law 7687
subst 7686 59 64 2335 7688
refl 274
law 7690
subst 7685 272 7641 7689 7691
subst 7640 7678 7642 7683 7692
subst 7640 7642 7638 7677 7693
subst 7639 274 7638 7694 7691
+ 269 268
+ 64 7641
+ 64 7697
+ 7696 7698
+ 268 326
+ 1397 7643
+ 1397 7701
+ 7700 7702
= 7703 1
+ 268 7698
+ 269 7705
+ 326 7702
+ 268 7707
= 7708 4041
= 7707 1
+ 268 7697
+ 64 7711
+ 326 7701
+ 1397 7713
= 7714 2307
= 7713 1
+ 268 7641
+ 64 7717
+ 326 7643
+ 1397 7719
= 7720 2307
= 7719 1
+ 268 64
+ 64 7723
+ 326 1397
+ 1397 7725
= 7726 2307
= 4051 2331
spec 15 268 673
spec 7728 64 7729
refl 7724
law 7731
subst 7727 7723 2293 7730 7732
+ 326 2307
+ 1397 4051
= 7734 7735
+ 325 8
+ 5 5989
= 7737 7738
all 7739
spec 34 268 673
spec 7740 64 7741
spec 7736 64 7742
subst 7722 7724 2294 7733 7743
refl 7718
law 7745
subst 7721 7717 2294 7744 7746
spec 7736 7641 7742
subst 7716 7718 7636 7747 7748
refl 7712
law 7750
subst 7715 7711 7636 7749 7751
spec 7736 7697 7742
subst 7710 7712 7637 7752 7753
refl 7706
law 7755
subst 7709 7705 7637 7754 7756
+ 7700 1
+ 268 4051
= 7758 7759
spec 2314 268 2315
spec 7760 7698 7761
subst 7704 7706 7638 7757 7762
+ 7696 7631
+ 7700 7633
= 7765 7758
= 7633 1
+ 51 4499
+ 51 7768
* 7769 64
* 7769 1397
= 7771 1
* 51 64
* 7768 64
+ 7773 7774
* 51 1397
* 7768 1397
+ 7776 7777
= 7778 1
+ 64 7774
+ 1397 7777
= 7781 2307
= 7777 1
* 4499 64
+ 7773 7784
* 4499 1397
+ 7776 7786
= 7787 1
+ 64 7784
+ 1397 7786
= 7790 2307
= 7786 1
+ 7773 7773
+ 7776 7776
= 7794 1
+ 64 7773
+ 1397 7776
= 7797 2307
spec 56 64 673
refl 7796
law 7800
subst 7798 7773 64 7799 7801
+ 1 7776
= 7794 7803
refl 7793
law 7805
subst 7804 7773 64 7799 7806
subst 7795 7796 7641 7802 7807
* 4499 1
+ 55 55
= 7809 7810
spec 3982 51 3983
spec 7811 64 7812
subst 7792 7793 7641 7808 7813
refl 7789
law 7815
subst 7791 7784 7641 7814 7816
+ 1 7786
= 7787 7818
refl 7785
law 7820
subst 7819 7773 64 7799 7821
subst 7788 7789 7697 7817 7822
* 7768 1
+ 55 7809
= 7824 7825
spec 3982 4499 3983
spec 7826 64 7827
subst 7783 7785 7697 7823 7828
refl 7780
law 7830
subst 7782 7774 7697 7829 7831
+ 1 7777
= 7778 7833
refl 7775
law 7835
subst 7834 7773 64 7799 7836
subst 7779 7780 7698 7832 7837
* 7769 1
+ 55 7824
= 7839 7840
spec 3982 7768 3983
spec 7841 64 7842
subst 7772 7775 7698 7838 7843
* 7769 59
* 7769 69
= 7846 7839
refl 7845
law 7848
subst 7847 59 64 2335 7849
* 1 69
= 7633 7851
= 7630 1
+ 7768 51
= 7854 1
+ 4499 51
+ 51 7856
= 7857 396
+ 4499 1
+ 51 396
= 7859 7860
spec 3322 51 3323
spec 7861 51 7862
refl 7857
law 7864
subst 7858 7856 7768 7863 7865
+ 7768 1
+ 51 7859
= 7867 7868
spec 3322 4499 3323
spec 7869 51 7870
subst 7855 7857 7769 7866 7871
s 7768
= 1 7854
+ 7768 0
s 7875
= 7876 184
add0 7768
law 7878
refl 7876
law 7880
subst 7877 7875 7768 7879 7881
addS 7768 0
law 7883
subst 7855 7876 7873 7882 7884
refl 7854
law 7886
subst 7874 7854 7873 7885 7887
= 7630 184
= 7629 1
s 4499
= 1 7856
= 7856 1
+ 4499 0
s 7894
= 7895 184
add0 4499
law 7897
refl 7895
law 7899
subst 7896 7894 4499 7898 7900
addS 4499 0
law 7902
subst 7893 7895 7891 7901 7903
refl 7856
law 7905
subst 7892 7856 7891 7904 7906
= 7629 184
refl 7629
law 7909
subst 7908 380 4499 4514 7910
subst 7890 7891 7856 7907 7911
subst 7890 7856 7768 7863 7912
refl 7630
law 7914
subst 7889 7629 7768 7913 7915
subst 7853 7873 7854 7888 7916
subst 7853 7854 7769 7872 7917
refl 7631
law 7919
subst 7852 7630 7769 7918 7920
subst 7767 7845 7770 7850 7921
subst 7767 7770 7698 7844 7922
refl 7764
law 7924
subst 7766 7631 7698 7923 7925
+ 1 7633
= 7634 7927
spec 7728 269 7729
refl 7632
law 7930
subst 7928 270 7696 7929 7931
subst 7635 7764 7699 7926 7932
subst 7635 7699 7638 7763 7933
subst 7635 7638 274 7695 7934
* 7630 1
+ 1395 7936
= 1395 7937
subst 5039 59 0 673 5041
* 7630 0
+ 270 7940
+ 1395 7940
= 1 7942
= 7942 1
+ 7696 0
add0 7696
law 7946
+ 7696 7940
+ 7700 7940
= 7949 7758
= 7940 1
* 7769 0
mul0 7769
law 7953
* 1 0
= 7940 7955
refl 7940
law 7957
subst 7956 7630 7769 7918 7958
subst 7951 7952 0 7954 7959
refl 7948
law 7961
subst 7950 7940 0 7960 7962
+ 1 7940
= 7942 7964
refl 7941
law 7966
subst 7965 270 7696 7929 7967
subst 7944 7948 7945 7963 7968
subst 7944 7945 7696 7947 7969
subst 7943 7941 7696 7970 7967
subst 7628 7696 7941 7971 7929
subst 7938 0 59 7939 7972
subst 7628 7632 274 7935 7973
= 1 1395
refl 270
law 7976
subst 7975 270 7696 7929 7977
= 7626 3997
refl 271
law 7980
subst 7979 270 7696 7929 7981
subst 7627 7945 7696 7947 7982
subst 7627 7696 270 7978 7983
subst 7627 270 274 7974 7984
intro 7985
gen 7986
gen 7987
mp 278 7625 7988
intro 7989
= 2395 1
spec 2483 1 2484
subst 7610 113 260 7992 7614
= 1 341
= 113 260
spec 15 17 673
spec 7995 5 7996
subst 7994 18 259 7997 7617
subst 7991 18 260 7993 7998
intro 7999
gen 8000
gen 8001
gen 8002
gen 8003
mp 266 7990 8004
intro 8005
+ 506 127
+ 8007 246
= 8008 1
+ 239 113
+ 6516 228
= 8011 1
+ 241 113
+ 647 228
= 8014 1
+ 241 18
+ 647 341
= 8017 1
+ 17 2540
+ 5 8019
+ 243 245
= 1 8021
= 8021 1
+ 17 240
+ 5 222
+ 8024 8025
+ 112 238
+ 8027 8024
= 8028 1
+ 5 2540
+ 17 8030
+ 112 25
+ 17 113
= 8032 8033
+ 127 8
+ 5 128
= 8035 8036
all 8037
spec 34 17 673
spec 8038 5 8039
spec 8034 2540 8040
+ 240 8025
+ 17 8042
+ 238 8024
+ 112 8044
= 8045 113
= 8044 1
+ 5 241
+ 17 647
= 8049 25
+ 1 238
= 2695 8051
spec 15 240 673
spec 8052 222 8053
refl 8048
law 8055
subst 8050 241 2540 8054 8056
+ 238 25
+ 17 2695
= 8058 8059
+ 506 8
+ 5 2745
= 8061 8062
all 8063
spec 34 240 673
spec 8064 5 8065
spec 8060 222 8066
subst 8047 8048 8030 8057 8067
refl 8043
law 8069
subst 8046 8042 8030 8068 8070
+ 8027 1
+ 112 2695
= 8072 8073
+ 228 1
= 8075 8035
all 8076
spec 23 17 673
spec 8077 240 8078
spec 8074 8025 8079
subst 8029 8043 8031 8071 8080
subst 8029 8031 8020 8041 8081
+ 8024 246
+ 8027 245
= 8084 8072
spec 2630 5 2631
refl 8083
law 8087
subst 8085 246 8025 8086 8088
+ 1 245
= 8021 8090
spec 8052 17 8053
refl 247
law 8093
subst 8091 245 8024 8092 8094
subst 8023 8083 8026 8089 8095
subst 8023 8026 8020 8082 8096
subst 8022 247 8020 8097 8094
+ 2540 259
+ 2652 2395
= 8100 1
+ 5 8024
+ 222 8102
+ 17 8027
+ 240 8104
= 8105 1
+ 222 8024
+ 5 8107
+ 240 8027
+ 17 8109
= 8110 25
+ 240 113
+ 112 2628
= 8112 8113
+ 238 8
+ 5 2695
= 8115 8116
all 8117
spec 34 222 673
spec 8118 17 8119
spec 8114 240 8120
refl 8108
law 8122
subst 8111 8107 8019 8121 8123
+ 240 25
+ 17 2628
= 8125 8126
spec 8118 5 8119
spec 8127 8024 8128
subst 8106 8108 8020 8124 8129
+ 240 259
+ 222 8131
+ 238 2395
+ 240 8133
= 8134 2628
= 8133 1
+ 5 245
+ 17 243
= 8138 25
refl 8137
law 8140
subst 8139 245 8024 8092 8141
spec 8060 17 8066
subst 8136 8137 8102 8142 8143
refl 8132
law 8145
subst 8135 8131 8102 8144 8146
+ 2652 1
+ 240 2695
= 8148 8149
+ 1949 1
= 8151 8115
all 8152
spec 23 222 673
spec 8153 240 8154
spec 8150 259 8155
subst 8101 8132 8103 8147 8156
subst 8101 8103 8020 8130 8157
+ 2540 18
+ 2652 341
= 8160 8148
refl 8159
law 8162
subst 8161 18 259 7997 8163
+ 1 341
= 8017 8165
refl 8016
law 8167
subst 8166 241 2540 8054 8168
subst 8018 8159 8099 8164 8169
subst 8018 8099 8020 8158 8170
subst 8018 8020 247 8098 8171
= 1569 8017
subst 8173 18 113 7614 8168
subst 8015 8016 247 8172 8174
+ 1 228
= 8176 8014
= 1 6516
refl 239
law 8179
subst 8178 239 241 673 8180
refl 8013
law 8182
subst 8177 241 239 8181 8183
subst 8012 8013 247 8175 8184
+ 127 238
+ 112 8186
+ 1 8187
= 1 8011
+ 8186 260
+ 222 506
+ 5 127
+ 8191 8192
= 8193 1
+ 1 8027
+ 127 8195
+ 127 506
+ 5 8197
+ 222 8198
= 8199 1
+ 127 8027
+ 1 8201
+ 222 8197
+ 5 8203
= 8204 8
+ 222 128
+ 127 227
= 8206 8207
+ 240 8
+ 5 2628
= 8209 8210
all 8211
spec 34 127 673
spec 8212 112 8213
spec 8208 238 8214
refl 8202
law 8216
subst 8205 8201 8187 8215 8217
+ 222 8
+ 5 227
= 8219 8220
spec 8212 1 8213
spec 8221 8027 8222
subst 8200 8202 8188 8218 8223
+ 238 260
+ 127 8225
+ 506 8192
+ 222 8227
= 8228 227
= 8227 1
+ 1 243
+ 5 8007
= 8232 8
spec 2747 112 2748
refl 8231
law 8235
subst 8233 243 8027 8234 8236
+ 505 8
+ 505 1
+ 5 8239
= 8238 8240
all 8241
spec 34 238 673
spec 8242 1 8243
spec 8063 112 8244
subst 8230 8231 8195 8237 8245
refl 8226
law 8247
subst 8229 8225 8195 8246 8248
+ 8191 1
+ 222 2745
= 8250 8251
+ 2615 1
= 8253 8209
all 8254
spec 23 127 673
spec 8255 238 8256
spec 8252 260 8257
subst 8194 8226 8196 8249 8258
subst 8194 8196 8188 8224 8259
+ 8186 113
+ 8191 228
= 8262 8250
refl 8261
law 8264
subst 8263 113 260 7992 8265
= 8011 8176
spec 2747 127 2748
refl 8010
law 8269
subst 8267 239 8186 8268 8270
subst 8012 8261 8190 8266 8271
subst 8012 8190 8188 8260 8272
subst 8189 8010 8188 8273 8270
+ 8027 2482
+ 8197 8025
= 8276 1
+ 1 8186
+ 112 8278
all 8221
spec 34 112 673
spec 8280 1 8281
spec 8037 8186 8282
+ 238 2482
+ 112 8284
+ 506 8025
+ 127 8286
= 8287 128
= 8286 1
+ 1 239
+ 5 6516
= 8291 8
refl 8290
law 8293
subst 8292 239 8186 8268 8294
spec 8063 127 8244
subst 8289 8290 8278 8295 8296
refl 8285
law 8298
subst 8288 8284 8278 8297 8299
+ 8197 1
+ 127 2745
= 8301 8302
+ 246 1
= 8304 8219
all 8305
spec 23 112 673
spec 8306 238 8307
spec 8303 2482 8308
subst 8277 8285 8279 8300 8309
subst 8277 8279 8188 8283 8310
+ 8027 128
+ 8197 246
= 8313 8301
spec 7363 1 7364
refl 8312
law 8316
subst 8314 128 2482 8315 8317
+ 1 246
= 8008 8319
refl 244
law 8321
subst 8320 243 8027 8234 8322
subst 8009 8312 8275 8318 8323
subst 8009 8275 8188 8311 8324
subst 8009 8188 8010 8274 8325
subst 8009 8010 247 8185 8326
intro 8327
intro 8328
gen 8329
gen 8330
gen 8331
gen 8332
gen 8333
gen 8334
gen 8335
gen 8336
mp 258 8006 8337
intro 8338
+ 227 341
+ 228 341
= 8340 8341
+ 223 1
= 8253 8343
= 2615 223
imp 8344 8345
+ 6919 1
= 8347 8
= 6919 5
imp 8348 8349
all 8350
spec 40 227 673
spec 8351 228 8352
spec 8346 341 8353
mp 8342 8354 673
intro 8355
+ 2615 224
= 8357 1
+ 223 113
+ 6920 228
= 8360 1
+ 224 18
+ 649 341
= 8363 1
+ 17 2397
+ 5 8365
+ 223 224
= 1 8367
= 8367 1
+ 8192 2395
+ 7295 2397
= 8371 1
+ 127 2395
+ 5 8373
+ 222 2397
+ 17 8375
= 8376 25
= 8375 1
+ 17 224
+ 112 649
= 8380 113
refl 8379
law 8382
subst 8381 224 2397 7365 8383
+ 222 113
+ 112 227
= 8385 8386
spec 8212 17 8213
spec 8387 112 8388
subst 8378 8379 8365 8384 8389
refl 8374
law 8391
subst 8377 8373 8365 8390 8392
+ 7295 1
+ 17 227
= 8394 8395
+ 135 1
+ 112 8
= 8397 8398
all 8399
spec 23 5 673
spec 8400 127 8401
spec 8396 2395 8402
subst 8372 8374 8366 8393 8403
+ 8192 341
+ 7295 224
= 8406 8394
refl 8405
law 8408
subst 8407 341 2395 2485 8409
+ 1 224
= 8367 8411
spec 7363 5 7364
refl 8341
law 8414
subst 8412 228 8192 8413 8415
subst 8369 8405 8370 8410 8416
subst 8369 8370 8366 8404 8417
subst 8368 8341 8366 8418 8415
+ 2397 259
+ 2538 2395
= 8421 1
+ 17 127
+ 5 8423
+ 112 8424
+ 112 222
+ 17 8426
+ 127 8427
= 8428 1
+ 112 8423
+ 5 8430
+ 127 8426
+ 17 8432
= 8433 25
+ 127 113
+ 112 128
= 8435 8436
spec 8280 17 8281
spec 8437 127 8438
refl 8431
law 8440
subst 8434 8430 8365 8439 8441
+ 127 25
+ 17 128
= 8443 8444
spec 8280 5 8281
spec 8445 8423 8446
subst 8429 8431 8366 8442 8447
+ 127 259
+ 112 8449
+ 222 2395
+ 127 8451
= 8452 128
= 8451 1
+ 5 133
+ 17 4113
= 8456 25
spec 7363 17 7364
refl 8455
law 8459
subst 8457 133 8423 8458 8460
+ 222 25
= 8462 8395
spec 8212 5 8213
spec 8463 17 8464
subst 8454 8455 8424 8461 8465
refl 8450
law 8467
subst 8453 8449 8424 8466 8468
+ 2538 1
= 8470 8207
spec 8306 127 8307
spec 8471 259 8472
subst 8422 8450 8425 8469 8473
subst 8422 8425 8366 8448 8474
+ 2397 18
+ 2538 341
= 8477 8470
refl 8476
law 8479
subst 8478 18 259 7997 8480
= 8363 8165
refl 8362
law 8483
subst 8482 224 2397 7365 8484
subst 8364 8476 8420 8481 8485
subst 8364 8420 8366 8475 8486
subst 8364 8366 8341 8419 8487
= 8176 8363
= 1447 8363
subst 8490 18 113 7614 8484
subst 8489 224 223 7381 8491
subst 8361 8362 8341 8488 8492
+ 1 8427
= 1 8360
+ 7295 260
+ 7297 8192
= 8497 1
+ 1 8426
+ 17 8499
+ 5 113
= 8398 8501
spec 8038 1 8039
spec 8502 8426 8503
+ 222 260
+ 17 8505
+ 240 8192
+ 112 8507
= 8508 113
= 8507 1
+ 1 4113
+ 5 4132
= 8512 8
spec 2630 112 2631
refl 8511
law 8515
subst 8513 4113 8426 8514 8516
spec 8118 1 8119
spec 8211 112 8518
subst 8510 8511 8499 8517 8519
refl 8506
law 8521
subst 8509 8505 8499 8520 8522
+ 7297 1
= 8524 8113
spec 8077 222 8078
spec 8525 260 8526
subst 8498 8506 8500 8523 8527
subst 8498 8500 8494 8504 8528
+ 7295 113
+ 7297 228
= 8531 8524
refl 8530
law 8533
subst 8532 113 260 7992 8534
= 8360 8176
refl 8359
law 8537
subst 8536 223 7295 7321 8538
subst 8361 8530 8496 8535 8539
subst 8361 8496 8494 8529 8540
subst 8495 8359 8494 8541 8538
+ 7362 2395
+ 5 240
+ 8544 2397
= 8545 1
+ 1 8451
+ 240 2397
+ 5 8548
= 8549 8
= 8548 1
+ 112 4132
= 8552 113
refl 8456
law 8554
subst 8553 4113 8426 8514 8555
spec 8114 112 8120
subst 8551 8456 8427 8556 8557
refl 8547
law 8559
subst 8550 8451 8427 8558 8560
+ 8544 1
= 8562 8210
spec 23 1 673
spec 22 222 8564
spec 8563 2395 8565
subst 8546 8547 8494 8561 8566
+ 7362 341
+ 8544 224
= 8569 8562
refl 8568
law 8571
subst 8570 341 2395 2485 8572
= 8357 8411
spec 2630 1 2631
refl 8340
law 8576
subst 8574 227 7362 8575 8577
subst 8358 8568 8543 8573 8578
subst 8358 8543 8494 8567 8579
subst 8358 8494 8359 8542 8580
subst 8358 8359 8341 8493 8581
mp 8342 8356 8582
intro 8583
intro 8584
gen 8585
gen 8586
gen 8587
gen 8588
gen 8589
gen 8590
mp 237 8339 8591
intro 8592
imp 117 89
= 212 211
= 25 112
imp 8596 89
all 8597
imp 8598 89
= 113 127
imp 8600 89
all 8601
imp 8602 89
= 211 5078
= 17 112
imp 8604 8605
imp 8603 8606
= 5078 212
= 112 5
imp 8608 8609
imp 495 8610
all 8611
spec 217 5 673
spec 8612 17 8613
spec 8607 1 8614
= 128 5
imp 8616 89
all 8617
imp 8618 89
imp 8619 89
= 8 127
imp 8621 89
all 8622
imp 8623 89
imp 8620 8624
spec 197 17 673
spec 8625 5 8626
mp 8594 8627 673
mp 8599 8615 8628
= 1 5092
subst 8630 211 212 673 5105
mp 8595 8629 8631
subst 5060 5 17 8632 5062
mp 37 673 8633
intro 8634
= 5078 211
= 112 17
imp 8636 8637
imp 132 8638
= 227 17
imp 8640 89
all 8641
imp 8642 89
imp 8643 5085
all 8644
spec 217 17 673
spec 8645 5 8646
spec 8639 1 8647
mp 117 8648 673
mp 213 8649 673
mp 37 673 8650
intro 8651
mp 8594 8635 8652
intro 8653
dne 8654
intro 8655
gen 8656
gen 8657
gen 8658
mp 221 8593 8659
intro 8660
= 4017 0
= 127 1
= 127 128
= 1 4863
refl 4861
law 8666
subst 8665 4861 112 4867 8667
subst 8664 0 1 4962 8668
subst 8663 113 17 673 8669
intro 8670
+ 64 1
= 8672 0
= 2307 0
imp 8674 182
spec 209 64 673
spec 8675 1 8676
+ 1397 5
= 8678 1
* 5 159
= 1 8680
mulS 1 5
law 8682
refl 4017
law 8684
subst 8681 4017 8672 8683 8685
subst 8679 4017 0 673 8686
mp 8673 8677 8687
mp 182 8671 8688
intro 8689
+ 5092 4017
+ 5092 0
= 8691 8692
+ 1 8680
= 8694 3997
= 8680 0
imp 8695 8696
* 17 1472
+ 1 8698
= 8699 13
= 8698 5
imp 8700 8701
all 8702
spec 46 4017 673
spec 8703 0 8704
spec 8697 5092 8705
* 127 159
+ 8707 8680
= 8708 1
* 113 6
* 228 159
= 8711 1
* 17 6
* 112 159
= 8714 1
+ 8707 0
= 1 8716
add0 5092
law 8718
refl 8692
law 8720
subst 8717 8692 5092 8719 8721
= 1 8707
refl 5092
law 8724
subst 8723 5092 8713 673 8725
subst 8715 5092 8692 8722 8726
* 1 159
= 8711 8728
refl 8710
law 8730
subst 8729 113 17 673 8731
subst 8712 8713 8692 8727 8732
+ 4681 112
+ 64 8734
+ 1 8735
= 1 8711
* 260 357
* 8192 4944
= 8739 1
+ 1 64
+ 8741 8734
+ 5 1397
+ 8743 1
+ 5 2307
= 8744 8745
spec 22 64 8564
spec 8746 8734 8747
* 1 357
* 112 357
+ 8749 8750
* 5 4944
* 127 4944
+ 8752 8753
= 8754 1
+ 8741 8750
+ 8743 8753
= 8757 8744
= 8753 1
+ 112 4681
spec 2483 4681 2484
* 112 51
+ 8762 148
* 127 51
+ 8764 146
= 8765 1
+ 112 148
+ 127 146
= 8768 128
refl 8767
law 8770
subst 8769 148 4681 4692 8771
= 8765 4841
spec 53 112 673
refl 8763
law 8775
subst 8773 8762 112 8774 8776
subst 8766 8767 8760 8772 8777
* 127 396
+ 8764 286
= 8779 8780
spec 2443 51 2444
spec 8781 5 8782
subst 8759 8763 8760 8778 8783
subst 8759 8760 8734 8761 8784
refl 8756
law 8786
subst 8758 8750 8734 8785 8787
+ 1 8753
= 8754 8789
= 8752 1
+ 52 64
+ 3927 1397
+ 1 1397
= 8793 8794
refl 8792
law 8796
subst 8795 52 1 3931 8797
spec 3937 5 3938
subst 8791 8792 8741 8798 8799
refl 8751
law 8801
subst 8790 8749 8741 8800 8802
subst 8755 8756 8742 8788 8803
* 8192 1
+ 59 286
= 8805 8806
spec 79 112 2365
spec 8807 357 8808
subst 8740 8751 8742 8804 8809
subst 8740 8742 8736 8748 8810
* 260 6
* 8192 159
= 8813 8805
= 159 1
spec 2373 51 2374
+ 17 51
= 1 8817
= 8817 1
s 4999
= 8820 184
refl 4000
law 8822
subst 8821 3999 5 5002 8823
addS 5 0
law 8825
subst 8819 4000 6 8824 8826
refl 3994
law 8828
subst 8818 3994 6 8827 8829
subst 8815 3994 357 8816 8830
refl 8812
law 8832
subst 8814 6 357 8831 8833
subst 8729 113 260 7992 8731
subst 8712 8812 8738 8834 8835
subst 8712 8738 8736 8811 8836
subst 8737 8710 8736 8837 8731
+ 8734 8741
+ 3785 127
+ 8840 8743
= 8841 1
+ 64 112
+ 1 8843
+ 4681 8844
+ 1397 127
+ 5 8846
+ 3785 8847
= 8848 1
+ 4681 8843
+ 1 8850
+ 3785 8846
+ 5 8852
= 8853 8
+ 3785 2307
+ 1397 4686
= 8855 8856
spec 7248 64 7249
spec 8857 112 8858
refl 8851
law 8860
subst 8854 8850 8735 8859 8861
+ 3785 8
+ 5 4686
= 8863 8864
spec 7248 1 7249
spec 8865 8843 8866
subst 8849 8851 8736 8862 8867
+ 112 8741
+ 4681 8869
+ 127 8743
+ 3785 8871
= 8872 4686
= 8871 1
+ 112 64
+ 1 8875
+ 127 1397
+ 5 8877
= 8878 8
spec 2483 64 2484
refl 8876
law 8881
subst 8879 8875 8843 8880 8882
spec 8037 64 8282
subst 8874 8876 8844 8883 8884
refl 8870
law 8886
subst 8873 8869 8844 8885 8887
+ 8840 1
+ 3785 128
= 8889 8890
spec 7285 112 7286
spec 8891 8741 8892
subst 8842 8870 8845 8888 8893
subst 8842 8845 8736 8868 8894
+ 8734 4017
+ 8840 8680
= 8897 8889
= 8680 1
= 8680 59
subst 8900 6 357 8831 8685
subst 8899 8749 8741 8800 8901
refl 8896
law 8903
subst 8898 4017 8741 8902 8904
= 8708 8694
= 8707 1
= 8707 286
subst 8908 6 357 8831 8725
subst 8907 8750 8734 8785 8909
refl 8691
law 8911
subst 8906 5092 8734 8910 8912
subst 8709 8896 8839 8905 8913
subst 8709 8839 8736 8895 8914
subst 8709 8736 8710 8838 8915
subst 8709 8710 8692 8733 8916
mp 8693 8706 8917
mp 8662 8690 8918
mp 8637 673 8919
intro 8920
gen 8921
mp 116 673 8922
intro 8923
dne 8924
intro 8925
intro 8926
gen 8927
gen 8928
gen 8929
mp 218 8661 8930
intro 8931
+ 5 184
= 8933 0
= 184 0
imp 8934 8935
imp 208 8936
all 8937
= 3997 0
= 0 0
imp 8939 8940
ind 208
intro 4286
mp 8941 8942 8943
= 9 0
nz 8
law 8946
s 18
= 8948 1
+ 17 6
= 1 8950
addS 5 1
law 8952
refl 8933
law 8954
subst 8951 8933 9 8953 8955
subst 8949 8933 0 673 8956
mp 8945 8947 8957
intro 8958
dne 8959
intro 8960
intro 8961
gen 8962
mp 8938 8944 8963
gen 8964
mp 210 8932 8965
intro 8966
= 160 17
imp 8968 89
all 8969
imp 8970 89
spec 172 5 673
= 391 17
imp 8973 89
all 8974
imp 8975 89
= 391 5
imp 8977 89
all 8978
imp 8979 89
imp 108 8980
imp 8976 8981
all 8982
spec 125 6 673
spec 8983 1 8984
spec 5140 5 8985
imp 4244 89
imp 8987 5138
imp 121 8988
spec 201 5 673
spec 8989 1 8990
mp 108 8991 673
mp 178 8992 673
mp 177 8986 8993
mp 195 8994 673
mp 8971 8972 8995
intro 8996
dne 8997
intro 8998
intro 8999
gen 9000
gen 9001
mp 206 8967 9002
intro 9003
spec 393 1 673
+ 390 5
= 9006 1
= 1 112
= 1 133
refl 135
law 9010
subst 9009 135 17 673 9011
refl 17
law 9013
subst 9008 17 135 9012 9014
= 9006 128
+ 51 260
+ 112 184
+ 127 6
= 1 9019
= 9019 1
+ 112 396
+ 127 357
= 9023 1
+ 51 113
+ 51 228
= 9026 396
refl 9025
law 9028
subst 9027 113 260 7992 9029
+ 127 396
+ 51 128
= 9031 9032
spec 8280 51 8281
spec 9033 1 9034
subst 9024 9025 9017 9030 9035
= 9019 128
refl 9018
law 9038
subst 9037 184 396 4013 9039
subst 9021 9022 9017 9036 9040
subst 9020 9018 9017 9041 9039
+ 431 1
+ 786 5
= 9044 1
+ 786 1
= 9046 9032
spec 3322 112 3323
spec 9047 1 9048
subst 9045 9025 9017 9030 9049
= 9006 13
refl 1473
law 9052
subst 9051 1472 431 4877 9053
subst 9007 9043 9017 9050 9054
subst 9007 9017 9018 9042 9055
subst 9016 184 5 5103 9056
subst 9007 135 17 9015 9057
mp 5131 9005 9058
intro 9059
mp 395 673 9060
intro 9061
gen 9062
mp 187 5074 9063
intro 9064
dne 9065
mp 5134 673 9066
intro 9067
= 112 1
= 112 113
= 1 4861
add0 17
law 9072
refl 4999
law 9074
subst 9071 4999 17 9073 9075
subst 9070 0 1 4962 9076
subst 9069 25 5 673 9077
mp 37 673 9078
intro 9079
dne 9080
mp 5134 673 9081
intro 9082
mp 183 9068 9083
intro 9084
dne 9085
mp 5134 673 9086
intro 9087
gen 9088
mp 107 673 9089
intro 9090
dne 9091
intro 9092
intro 9093
gen 9094
gen 9095
mp 202 9004 9096
intro 9097
= 8 159
imp 9099 89
all 9100
imp 9101 89
imp 458 9102
all 9103
imp 197 9104
all 9105
imp 97 89
imp 207 89
all 9108
imp 9109 89
imp 9107 9110
all 9111
ind 197
mp 97 673 4606
intro 9114
dne 9115
intro 9116
gen 9117
mp 9112 9113 9118
= 25 1472
imp 9120 89
all 9121
imp 9122 89
= 8 390
imp 9124 89
all 9125
imp 9126 89
spec 165 17 5149
spec 8625 1 673
= 391 6
imp 9130 89
all 9131
imp 9132 89
imp 8619 9133
spec 166 17 673
spec 9134 1 9135
mp 121 9136 673
subst 8980 184 5 5103 9137
mp 5134 673 9138
intro 9139
mp 4234 9129 9140
mp 4238 9128 9141
subst 9127 184 5 5103 9142
mp 9123 673 9143
intro 9144
gen 9145
mp 187 5074 9146
intro 9147
dne 9148
mp 9102 673 9149
intro 9150
= 8 1472
imp 9152 89
all 9153
imp 9154 89
spec 97 6 673
subst 9155 0 1 4962 9156
mp 9102 673 9157
intro 9158
mp 183 9151 9159
intro 9160
dne 9161
intro 9162
gen 9163
intro 9164
gen 9165
mp 9106 9119 9166
mp 198 9098 9167
intro 9168
imp 8935 89
= 6 184
imp 9171 89
all 9172
imp 9173 89
imp 9170 9174
imp 189 9175
all 9176
imp 8940 89
= 0 184
imp 9179 89
all 9180
imp 9181 89
imp 9178 9182
ind 189
mp 8940 673 4286
intro 9185
dne 9186
intro 9187
mp 9183 9184 9188
= 184 184
spec 9172 1 673
refl 184
law 9192
mp 9190 9191 9193
intro 9194
intro 9195
intro 9196
gen 9197
mp 9177 9189 9198
mp 190 9169 9199
intro 9200
mp 177 8986 673
spec 110 1 673
spec 109 5 9203
subst 5060 5 1 673 5062
mp 4230 9204 9205
mp 195 9202 9206
mp 8971 8972 9207
intro 9208
intro 9209
gen 9210
gen 9211
mp 181 9201 9212
intro 9213
nz 1
law 9215
= 8933 3999
+ 1 6
= 9218 3997
= 6 0
imp 9219 9220
+ 1 159
= 9222 13
= 159 5
imp 9223 9224
all 9225
spec 46 184 673
spec 9226 0 9227
spec 9221 5 9228
= 8950 1
+ 159 5
= 9231 1
subst 9232 5 3999 5005 673
+ 51 13
= 1 9231
+ 4944 5
= 9236 1
+ 51 18
= 9238 396
refl 3320
law 9240
subst 9239 8 13 2375 9241
+ 4944 1
+ 51 25
= 9243 9244
spec 3322 5 3323
spec 9245 1 9246
subst 9237 3320 9234 9242 9247
= 9231 13
refl 7
law 9250
subst 9249 6 357 8831 9251
subst 9232 3319 9234 9248 9252
subst 9235 7 9234 9253 9251
+ 5 396
+ 17 357
= 9256 1
+ 17 396
= 9258 9244
all 8502
spec 34 5 673
spec 9260 51 9261
spec 9259 1 9262
subst 9257 3320 9234 9242 9263
= 8950 25
subst 9265 184 396 4013 8955
subst 9230 9255 9234 9264 9266
subst 9230 9234 7 9254 9267
subst 9230 7 3999 9233 9268
mp 9217 9229 9269
mp 8935 9216 9270
mp 89 673 9271
intro 9272
gen 9273
mp 170 673 9274
intro 9275
dne 9276
intro 9277
gen 9278
mp 173 9214 9279
intro 9280
= 1473 159
imp 9282 89
all 9283
imp 9284 89
spec 9283 1 673
= 4146 184
= 1 135
refl 25
law 9289
subst 9288 25 5 673 9290
subst 5060 5 25 9291 5062
= 4146 1
+ 51 42
s 25
= 1 4147
= 4147 1
+ 42 51
+ 5 112
+ 9299 51
= 9300 1
+ 1 4944
= 9255 3320
spec 34 1 673
spec 33 51 9304
spec 9303 17 9305
+ 1 8817
+ 5 4856
= 9308 8
spec 7995 51 7996
refl 9307
law 9311
subst 9309 8817 4944 9310 9312
+ 9299 1
= 9314 8501
spec 22 17 8564
spec 9315 51 9316
subst 9301 9307 9302 9313 9317
subst 9301 9302 9294 9306 9318
s 42
= 1 9300
+ 42 0
s 9322
+ 9299 0
s 9324
= 9325 184
add0 42
law 9327
refl 9323
law 9329
subst 9326 9322 42 9328 9330
addS 42 0
law 9332
subst 9301 9323 9320 9331 9333
refl 9298
law 9335
subst 9321 9298 9320 9334 9336
= 4147 184
spec 7995 1 7996
refl 9295
law 9340
subst 9338 25 42 9339 9341
subst 9297 9320 9298 9337 9342
subst 9297 9298 9294 9319 9343
subst 9296 9295 9294 9344 9341
+ 431 5
= 9346 1
+ 51 135
= 9348 396
refl 9244
law 9350
subst 9349 25 42 9339 9351
= 9043 9025
spec 3322 17 3323
spec 9353 1 9354
subst 9347 9244 9294 9352 9355
= 4146 13
= 1472 1
= 1 4856
= 4856 1
= 4862 184
refl 8820
law 9362
subst 9361 4999 17 9073 9363
addS 17 0
law 9365
subst 9360 8820 159 9364 9366
refl 8817
law 9368
subst 9359 8817 159 9367 9369
subst 9358 8817 4944 9310 9370
refl 160
law 9372
subst 9357 159 4944 9371 9373
subst 9293 9243 9294 9356 9374
subst 9293 9294 9295 9345 9375
subst 9287 25 5 9292 9376
mp 161 9286 9377
intro 9378
mp 9285 673 9379
intro 9380
gen 9381
mp 107 673 9382
intro 9383
dne 9384
intro 9385
gen 9386
gen 9387
mp 167 9281 9388
intro 9389
= 4770 146
imp 9391 89
all 9392
imp 9393 89
= 4782 3790
imp 9395 89
all 9396
imp 9397 89
+ 4681 286
+ 3790 9399
= 9400 146
spec 9396 9399 673
+ 3785 64
+ 1618 9403
= 9404 3811
= 1 245
refl 246
law 9407
subst 9406 246 127 673 9408
subst 4267 127 246 9409 4269
* 245 5
+ 3785 9411
+ 1618 9412
* 245 1
= 9413 9414
subst 7613 113 17 673 7612
subst 9008 17 113 9416 9014
= 9413 1
+ 4681 3798
+ 3353 9419
+ 64 9420
* 246 113
* 245 228
= 1 9423
= 9423 1
* 8025 260
* 8024 8192
= 9427 1
+ 64 4681
+ 3353 3798
+ 9429 9430
+ 1397 3785
+ 5205 1622
+ 9432 9433
= 9434 1
+ 4681 9430
+ 64 9436
+ 3785 9433
+ 1397 9438
= 9439 2307
spec 7244 3798 7250
refl 9437
law 9442
subst 9440 9436 9420 9441 9443
+ 9432 1
= 9445 8856
spec 7672 4681 7673
spec 9446 9430 9447
subst 9435 9437 9421 9444 9448
* 5 260
* 222 260
+ 9450 9451
* 17 8192
* 240 8192
+ 9453 9454
= 9455 1
+ 9429 9451
+ 9432 9454
= 9458 9445
= 9454 1
+ 292 3790
+ 2601 1618
= 9462 1
+ 3353 3790
+ 5205 1618
= 9465 6966
refl 9464
law 9467
subst 9466 3790 3798 6810 9468
+ 1 1618
= 9462 9470
refl 9461
law 9472
subst 9471 292 3353 5289 9473
subst 9463 9464 9430 9469 9474
spec 2587 1 2588
spec 2603 112 9476
subst 9460 9461 9430 9475 9477
refl 9457
law 9479
subst 9459 9451 9430 9478 9480
+ 1 9454
= 9455 9482
= 9453 1
+ 59 4681
+ 69 3785
= 9486 4687
refl 9485
law 9488
subst 9487 59 64 2335 9489
spec 72 112 2344
subst 9484 9485 9429 9490 9491
refl 9452
law 9493
subst 9483 9450 9429 9492 9494
subst 9456 9457 9431 9481 9495
* 8024 1
+ 70 1431
= 9497 9498
* 135 1
+ 288 59
= 9500 9501
all 9502
spec 80 5 673
spec 9503 222 9504
spec 9499 260 9505
subst 9428 9452 9431 9496 9506
subst 9428 9431 9421 9449 9507
* 8025 113
* 8024 228
= 9510 9497
refl 9509
law 9512
subst 9511 113 260 7992 9513
* 1 228
= 9423 9515
refl 9422
law 9517
subst 9516 246 8025 8086 9518
subst 9425 9509 9426 9514 9519
subst 9425 9426 9421 9508 9520
subst 9424 9422 9421 9521 9518
+ 3353 4681
+ 64 9523
+ 3798 9524
+ 5205 3785
+ 1397 9526
+ 1622 9527
= 9528 1
+ 3798 9523
+ 64 9530
+ 1622 9526
+ 1397 9532
= 9533 2307
= 9532 1
+ 3798 4681
+ 3353 9536
+ 1622 3785
+ 5205 9538
= 9539 6966
spec 6719 4681 6720
refl 9537
law 9542
subst 9540 9536 9419 9541 9543
+ 1622 6966
+ 5205 6717
= 9545 9546
spec 6779 3353 6780
spec 9547 4681 9548
subst 9535 9537 9420 9544 9549
refl 9531
law 9551
subst 9534 9530 9420 9550 9552
+ 1622 2307
+ 1397 6717
= 9554 9555
spec 6779 64 6780
spec 9556 9523 9557
subst 9529 9531 9421 9553 9558
+ 4681 7353
+ 3798 9560
+ 1622 9412
= 9562 6717
= 9412 1
+ 64 3353
+ 4681 9565
+ 1397 5205
+ 3785 9567
= 9568 1
+ 4681 3353
+ 64 9570
+ 3785 5205
+ 1397 9572
= 9573 2307
spec 4688 3353 4689
refl 9571
law 9576
subst 9574 9570 9523 9575 9577
spec 8857 3353 8858
subst 9569 9571 9524 9578 9579
= 9412 4686
= 9411 1
* 8025 1
* 8024 5
= 9584 1
+ 59 292
+ 69 2601
= 9587 1
+ 64 292
+ 1397 2601
= 9590 2307
refl 9589
law 9592
subst 9591 292 3353 5289 9593
= 9587 7093
refl 9586
law 9596
subst 9595 59 64 2335 9597
subst 9588 9589 9565 9594 9598
spec 9499 1 9505
subst 9585 9586 9565 9599 9600
= 9411 64
refl 7353
law 9603
subst 9602 246 8025 8086 9604
subst 9582 9583 9565 9601 9605
refl 9560
law 9607
subst 9581 7353 9565 9606 9608
subst 9564 9566 9524 9580 9609
refl 9561
law 9611
subst 9563 9560 9524 9610 9612
+ 1 9412
= 9413 9614
+ 3790 9560
refl 9616
law 9617
subst 9615 3790 3798 6810 9618
subst 9418 9561 9525 9613 9619
subst 9418 9525 9421 9559 9620
subst 9418 9421 9422 9522 9621
subst 9415 113 17 9417 9622
subst 9405 246 127 9410 9623
mp 9401 9402 9624
intro 9625
mp 9398 673 9626
intro 9627
gen 9628
mp 116 673 9629
intro 9630
dne 9631
mp 9394 673 9632
intro 9633
gen 9634
mp 131 673 9635
intro 9636
dne 9637
intro 9638
intro 9639
gen 9640
gen 9641
gen 9642
gen 9643
mp 158 9390 9644
intro 9645
+ 4113 1
= 9647 133
imp 9648 89
all 9649
imp 9650 89
+ 4132 1
= 9652 4113
imp 9653 89
all 9654
imp 9655 89
+ 4113 8
= 9657 133
spec 9654 8 673
+ 4132 18
= 9660 260
+ 245 1
= 9660 9662
= 9660 1
+ 5 8426
+ 1 9665
+ 246 113
+ 245 228
= 1 9668
= 9668 1
+ 8025 260
+ 8024 8192
= 9672 1
+ 5 8499
spec 9260 1 9261
spec 32 8426 9675
+ 5 8505
+ 17 8507
= 9678 25
refl 9677
law 9680
subst 9679 8505 8499 8520 9681
+ 8024 1
= 9683 8126
spec 8400 222 8401
spec 9684 260 9685
subst 9673 9677 9674 9682 9686
subst 9673 9674 9666 9676 9687
+ 8025 113
+ 8024 228
= 9690 9683
refl 9689
law 9692
subst 9691 113 260 7992 9693
= 9668 8176
refl 9667
law 9696
subst 9695 246 8025 8086 9697
subst 9670 9689 9671 9694 9698
subst 9670 9671 9666 9688 9699
subst 9669 9667 9666 9700 9697
+ 8426 13
+ 127 240
+ 9703 259
= 9704 1
+ 1 8025
+ 112 9706
+ 127 8102
= 9708 1
+ 112 8025
+ 1 9710
+ 127 8024
+ 5 9712
= 9713 8
spec 8445 222 8446
refl 9711
law 9716
subst 9714 9710 9665 9715 9717
spec 8037 8025 8282
subst 9709 9711 9666 9718 9719
+ 222 13
+ 112 9721
+ 127 8131
= 9723 128
= 8131 1
= 8137 8
refl 8319
law 9727
subst 9726 246 8025 8086 9728
spec 8211 5 8518
subst 9725 8319 9706 9729 9730
refl 9722
law 9732
subst 9724 9721 9706 9731 9733
+ 9703 1
+ 127 2628
= 9735 9736
spec 8306 222 8307
spec 9737 13 9738
subst 9705 9722 9707 9734 9739
subst 9705 9707 9666 9720 9740
+ 8426 8
+ 9703 18
= 9743 9735
refl 9742
law 9745
subst 9744 8 13 2375 9746
+ 1 18
= 9660 9748
refl 9657
law 9750
subst 9749 4113 8426 8514 9751
subst 9664 9742 9702 9747 9752
subst 9664 9702 9666 9741 9753
subst 9664 9666 9667 9701 9754
subst 9663 113 17 9417 9755
subst 9661 246 127 9410 9756
mp 9658 9659 9757
intro 9758
mp 9656 673 9759
intro 9760
gen 9761
mp 116 673 9762
intro 9763
dne 9764
mp 9651 673 9765
intro 9766
gen 9767
mp 131 673 9768
intro 9769
dne 9770
intro 9771
intro 9772
gen 9773
gen 9774
gen 9775
gen 9776
mp 145 9646 9777
intro 9778
= 8035 17
spec 3126 8 673
+ 222 18
= 9782 1
= 9782 13
= 1 127
= 1 223
refl 228
law 9787
subst 9786 228 112 673 9788
refl 112
law 9790
subst 9785 112 228 9789 9791
+ 1 8192
+ 223 5
= 1 9794
= 9794 1
+ 8192 1
+ 7295 5
= 9798 1
+ 5 2482
spec 32 127 9675
+ 17 246
= 9802 25
refl 8036
law 9804
subst 9803 128 2482 8315 9805
spec 8396 1 8402
subst 9799 8036 9800 9806 9807
subst 9799 9800 9793 9801 9808
= 9794 13
refl 8075
law 9811
subst 9810 228 8192 8413 9812
subst 9796 9797 9793 9809 9813
subst 9795 8075 9793 9814 9812
+ 127 13
+ 222 259
= 9817 1
+ 5 223
= 9819 8
refl 8176
law 9821
subst 9820 228 8192 8413 9822
spec 8221 5 8222
subst 9818 8176 9793 9823 9824
= 9782 227
refl 8035
law 9827
subst 9826 8 13 2375 9828
subst 9783 9816 9793 9825 9829
subst 9783 9793 8075 9815 9830
subst 9784 228 112 9792 9831
subst 9783 113 17 9417 9832
mp 9780 9781 9833
intro 9834
mp 3128 673 9835
intro 9836
gen 9837
mp 116 673 9838
intro 9839
dne 9840
mp 495 673 9841
intro 9842
gen 9843
mp 116 673 9844
intro 9845
dne 9846
intro 9847
intro 9848
gen 9849
gen 9850
gen 9851
mp 126 9779 9852
intro 9853
= 3999 1
spec 106 0 673
= 4999 1
subst 9857 5 1 673 5002
mp 9855 9856 9858
intro 9859
intro 9860
gen 9861
gen 9862
mp 111 9854 9863
intro 9864
= 3347 184
spec 100 51 673
= 1 6
subst 9868 184 396 4013 9193
subst 3996 396 184 9869 3993
mp 9866 9867 9870
intro 9871
gen 9872
mp 103 9865 9873
intro 9874
spec 95 1 673
spec 3 1 673
mp 3 9876 9877
intro 9878
gen 9879
mp 98 9875 9880
intro 9881
= 3997 1
spec 90 0 673
mp 9883 9884 4003
intro 9885
gen 9886
mp 93 9882 9887
intro 9888
* 69 184
* 17 212
= 9890 9891
imp 84 9892
all 9893
* 59 0
* 5 7955
= 9895 9896
ind 84
* 69 0
= 9899 1
* 5 0
* 17 0
= 9902 70
= 1 9901
mul0 1
law 9905
refl 7955
law 9907
subst 9904 7955 0 9906 9908
refl 9901
law 9910
subst 9903 0 7955 9909 9911
= 1 9902
mul0 5
law 9914
subst 9913 9901 0 9915 9911
subst 4277 9901 9896 9912 9916
mul0 59
law 9918
subst 9900 0 9896 9917 9919
mp 9897 9898 9920
* 323 6
= 9922 1
+ 82 69
* 323 5
+ 9925 323
= 9926 1
+ 83 69
* 112 69
+ 9929 323
= 9930 1
+ 59 5
* 17 9932
+ 69 17
* 112 9934
= 9935 288
= 1 8713
mulS 5 1
law 9938
refl 212
law 9940
subst 9937 212 9932 9939 9941
refl 9933
law 9943
subst 9936 9932 212 9942 9944
= 1 9935
+ 69 1
* 112 9947
+ 9929 288
= 9948 9949
spec 2459 59 2460
spec 9950 5 9951
subst 9946 9933 9928 9952 9944
subst 9931 9933 9891 9945 9953
+ 1 323
= 9926 9955
refl 9924
law 9957
subst 9956 82 83 673 9958
subst 9927 9928 9891 9954 9959
mulS 69 1
law 9961
subst 9923 9924 9891 9960 9962
intro 9963
gen 9964
mp 9894 9921 9965
gen 9966
gen 9967
mp 87 9889 9968
intro 9969
* 341 5
= 9971 1
* 5 341
= 9973 1
+ 772 64
+ 4681 1397
= 9976 1
+ 70 64
+ 148 1397
+ 148 1
= 9979 9980
spec 66 1 673
spec 65 5 9982
refl 9978
law 9984
subst 9981 64 59 9983 9985
= 9976 8794
spec 65 17 9982
refl 9975
law 9989
subst 9987 772 70 9988 9990
subst 9977 9978 77 9986 9991
* 5 113
+ 4681 59
= 9993 9994
spec 73 17 2355
spec 9995 5 9996
subst 9974 9975 77 9992 9997
* 341 1
* 1 341
= 9999 10000
spec 66 18 673
spec 10001 1 10002
subst 9972 2379 77 9998 10003
gen 10004
gen 10005
gen 10006
mp 81 9970 10007
intro 10008
* 17 8933
+ 69 211
= 10010 10011
imp 72 10012
all 10013
* 5 3997
+ 59 9901
= 10015 10016
ind 72
* 17 3999
= 10019 1
= 69 1
+ 59 0
+ 69 0
= 10023 9947
refl 10022
law 10025
subst 10024 0 9901 9916 10026
= 1 10023
add0 59
law 10029
subst 10028 10022 59 10030 10026
subst 10021 10022 10016 10027 10031
= 10019 70
refl 10015
law 10034
subst 10033 3997 1 4003 10035
subst 10020 59 10016 10032 10036
mp 10017 10018 10037
* 112 8950
= 10039 1
* 17 9
* 112 8948
= 10042 1
+ 68 17
* 112 18
+ 10045 112
= 10046 1
+ 71 17
+ 323 148
+ 10049 112
= 10050 1
+ 70 17
+ 69 10052
+ 148 112
+ 323 10054
+ 323 1
= 10055 10056
mulS 17 1
law 10058
subst 8630 211 10052 10059 5105
refl 10053
law 10061
subst 10057 10052 211 10060 10062
+ 10049 1
+ 323 9980
= 10064 10065
+ 766 5
+ 10067 1
+ 766 8
= 10068 10069
all 10070
spec 23 69 673
spec 10071 70 10072
spec 10066 17 10073
subst 10051 10053 10011 10063 10074
= 10046 260
refl 10044
law 10077
subst 10076 68 71 673 10078
subst 10047 10048 10011 10075 10079
mulS 17 8
law 10081
subst 10043 10044 10011 10080 10082
= 10039 288
refl 10010
law 10085
subst 10084 8933 9 8953 10086
subst 10040 10041 10011 10083 10087
intro 10088
gen 10089
mp 10014 10038 10090
gen 10091
gen 10092
mp 75 10009 10093
intro 10094
* 184 5
= 212 10096
imp 65 10097
all 10098
= 7955 48
ind 65
= 9901 1
* 0 5
= 1 10103
spec 49 1 673
refl 48
law 10106
subst 10104 48 0 10105 10107
subst 10102 0 48 10108 9906
mp 10100 10101 10109
= 8713 1
= 9934 1
+ 64 5
* 6 17
= 1 10114
spec 62 1 673
spec 61 5 10116
refl 10096
law 10118
subst 10115 10096 10113 10117 10119
= 9934 42
refl 9932
law 10122
subst 10121 59 64 673 10123
subst 10112 10113 10096 10120 10124
subst 10111 9932 10096 10125 9939
intro 10126
gen 10127
mp 10099 10110 10128
gen 10129
mp 67 10095 10130
intro 10131
* 6 184
+ 212 184
= 10133 10134
imp 61 10135
all 10136
* 184 0
+ 7955 0
= 10138 10139
ind 61
* 6 0
= 10142 1
+ 9901 0
= 1 10144
add0 7955
law 10146
refl 10139
law 10148
subst 10145 10139 7955 10147 10149
subst 4277 7955 10139 10150 9909
mul0 184
law 10152
subst 10143 0 10139 10151 10153
mp 10140 10141 10154
* 159 6
= 10156 1
+ 58 6
* 159 5
+ 10159 159
= 10160 1
+ 60 6
+ 69 5
+ 10163 159
= 10164 1
+ 60 5
s 10166
+ 10163 17
s 10168
= 10169 1
+ 9932 1
s 10171
+ 9934 5
s 10173
= 10174 1
+ 9932 184
+ 9934 6
= 10177 9218
refl 10176
law 10179
subst 10178 9932 212 9942 10180
= 1 10177
addS 9932 1
law 10183
subst 10182 10176 10172 10184 10180
subst 10175 10176 10134 10181 10185
= 10169 184
+ 10163 1
+ 9947 5
= 10188 10189
+ 323 5
+ 10191 1
+ 10056 5
= 10192 10193
all 10194
spec 29 59 673
spec 10195 1 10196
spec 10190 5 10197
refl 10167
law 10199
subst 10187 10166 10171 10198 10200
subst 10170 10172 10134 10186 10201
addS 60 5
law 10203
subst 10165 10167 10134 10202 10204
= 10160 9222
refl 10158
law 10207
subst 10206 58 60 673 10208
subst 10161 10162 10134 10205 10209
mulS 6 1
law 10211
subst 10157 10158 10134 10210 10212
intro 10213
gen 10214
mp 10137 10155 10215
gen 10216
mp 63 10132 10217
intro 10218
* 51 184
= 10220 184
imp 56 10221
all 10222
* 51 0
= 10224 0
ind 56
mul0 51
law 10227
mp 10225 10226 10228
* 51 6
= 10230 1
+ 55 51
+ 3949 51
= 10233 1
+ 55 0
s 10235
+ 3949 0
s 10237
= 10238 1
s 55
s 3949
= 10241 184
refl 10240
law 10243
subst 10242 55 1 673 10244
= 10238 184
add0 55
law 10247
refl 10236
law 10249
subst 10246 10235 55 10248 10250
subst 10239 10240 184 10245 10251
addS 55 0
law 10253
subst 10234 10236 184 10252 10254
mulS 51 1
law 10256
subst 10231 10232 184 10255 10257
intro 10258
gen 10259
mp 10223 10229 10260
mp 57 10219 10261
intro 10262
= 3927 1
+ 7955 1
+ 9901 5
= 10266 1
= 10266 13
refl 10265
law 10269
subst 10268 7955 0 9906 10270
subst 10267 2 1 9877 10271
mulS 1 0
law 10273
subst 10264 10265 1 10272 10274
gen 10275
mp 54 10263 10276
intro 10277
= 5076 0
imp 49 10279
all 10280
* 0 0
= 10282 0
ind 49
mul0 0
law 10285
mp 10283 10284 10286
= 5095 1
+ 48 0
+ 10103 0
= 10290 1
add0 48
law 10292
subst 10291 48 0 673 10293
mulS 0 1
law 10295
subst 10288 10289 0 10294 10296
intro 10297
gen 10298
mp 10281 10287 10299
mp 50 10278 10300
intro 10301
= 113 25
imp 10303 8637
= 128 8
imp 10305 5084
all 10306
spec 40 17 673
spec 10307 5 10308
spec 10304 1 10309
= 135 1
= 9299 1
spec 14 5 3992
subst 10312 13 8 10313 673
subst 10311 42 8 10314 9339
mp 36 10310 10315
intro 10316
gen 10317
gen 10318
gen 10319
mp 47 10302 10320
intro 10321
+ 17 184
= 10323 8933
imp 10324 37
imp 38 10325
all 10326
= 3999 3997
imp 10328 104
ind 38
subst 9857 3997 1 4003 673
subst 4244 3999 1 10331 5005
intro 10332
mp 10329 10330 10333
= 9295 9
inj 25 8
law 10336
+ 112 6
= 10338 1
subst 10339 8933 9 8953 673
= 1 10338
addS 17 1
law 10342
refl 10323
law 10344
subst 10341 10323 9295 10343 10345
subst 9297 10323 9 10340 10346
mp 10335 10337 10347
mp 36 673 10348
intro 10349
intro 10350
gen 10351
mp 10327 10334 10352
gen 10353
gen 10354
mp 41 10322 10355
intro 10356
+ 112 18
= 10358 1
+ 341 5
= 10360 1
+ 259 1
+ 2395 1
= 10363 8033
spec 8400 17 8401
spec 10364 1 10365
= 10360 13
refl 19
law 10368
subst 10367 18 259 7997 10369
subst 10361 10362 31 10366 10370
= 1 10360
= 1948 8032
spec 8077 5 8078
spec 10373 1 10374
subst 10372 19 20 10375 10369
subst 10359 19 31 10371 10376
gen 10377
gen 10378
gen 10379
mp 35 10357 10380
intro 10381
+ 17 13
+ 135 17
= 1 10384
spec 8077 1 8078
spec 8399 5 10386
refl 26
law 10388
subst 10385 26 10383 10387 10389
= 10358 113
refl 20
law 10392
subst 10391 8 13 2375 10393
subst 10359 10383 26 10390 10394
subst 10361 20 26 10395 10375
gen 10396
gen 10397
gen 10398
mp 30 10382 10399
intro 10400
+ 18 184
+ 17 8933
= 10402 10403
imp 21 10404
all 10405
+ 8 0
+ 5 3997
= 10407 10408
ind 21
+ 18 0
= 10411 1
= 18 25
= 1 3999
refl 3997
law 10415
subst 10414 3997 1 4003 10416
refl 8
law 10418
subst 10413 1 3997 10417 10419
add0 8
law 10421
subst 10412 8 10408 10420 10422
mp 10409 10410 10423
+ 341 6
= 10425 1
s 19
s 10360
= 10428 1
s 20
s 10358
= 10431 1
+ 17 9
+ 112 8948
= 10434 113
refl 10433
law 10436
subst 10435 9 8933 8956 10437
= 1 10434
addS 17 8
law 10440
subst 10439 10433 10430 10441 10437
subst 10432 10433 10403 10438 10442
= 10428 184
refl 10427
law 10445
subst 10444 19 20 673 10446
subst 10429 10430 10403 10443 10447
addS 18 1
law 10449
subst 10426 10427 10403 10448 10450
intro 10451
gen 10452
mp 10406 10424 10453
gen 10454
gen 10455
mp 24 10401 10456
intro 10457
+ 184 5
= 8933 10459
imp 14 10460
all 10461
= 3997 2
ind 14
= 1 5793
refl 2
law 10466
subst 10465 2 1 9877 10467
subst 9855 1 2 10468 4003
mp 10463 10464 10469
s 13
+ 6 17
= 1 10472
spec 11 1 673
spec 10 5 10474
refl 10459
law 10476
subst 10473 10459 10471 10475 10477
= 8948 184
refl 9
law 10480
subst 10479 8 13 673 10481
subst 8949 10471 10459 10478 10482
subst 9230 9 10459 10483 8953
intro 10484
gen 10485
mp 10462 10470 10486
gen 10487
mp 16 10458 10488
intro 10489
+ 6 184
s 8933
= 10491 10492
imp 10 10493
all 10494
+ 184 0
= 10496 3998
ind 10
+ 6 0
= 10499 1
subst 9171 1 3997 10417 9193
add0 184
law 10502
subst 10500 184 3998 10501 10503
mp 10497 10498 10504
+ 159 6
= 10506 1
s 7
s 9231
= 10509 1
s 9
s 8948
= 10512 184
refl 10511
law 10514
subst 10513 9 8933 8956 10515
= 10509 184
refl 10508
law 10518
subst 10517 7 9 673 10519
subst 10510 10511 10492 10516 10520
addS 6 1
law 10522
subst 10507 10508 10492 10521 10523
intro 10524
gen 10525
mp 10495 10505 10526
gen 10527
mp 12 10490 10528
intro 10529
+ 0 184
= 10531 184
imp 3 10532
all 10533
+ 0 0
= 10535 0
ind 3
add0 0
law 10538
mp 10536 10537 10539
+ 0 6
= 10541 1
s 2
s 5793
= 10544 184
refl 10543
law 10546
subst 10545 2 1 673 10547
addS 0 1
law 10549
subst 10542 10543 184 10548 10550
intro 10551
gen 10552
mp 10534 10540 10553
mp 4 10530 10554"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → (((∀ n14 : Nat, ((((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10) → False)) → False) → ((∀ n14 : Nat, ((((n2 + n3) + n14) = (n10 + n11)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n8) → False)) → False) → ((∀ n10 : Nat, ((((n4 + n5) + n10) = (n8 + n9)) → False)) → False))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → (((∀ n14 : Nat, ((((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10) → False)) → False) → ((∀ n14 : Nat, ((((n2 + n3) + n14) = (n10 + n11)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n8) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → (((∀ n14 : Nat, ((((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10) → False)) → False) → ((∀ n14 : Nat, ((((n6 + n7) + n14) = (n10 + n11)) → False)) → False))))))))) → False)) → False) → False)) → False) → ((((n2 + n3) = (n6 + n7)) → (((n4 + n5) = (n8 + n9)) → False)) → False)))))))))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2)) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = n4)) ∧ (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10)) → (∃ n14 : Nat, (((n2 + n3) + n14) = (n10 + n11))))))))))))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6)) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n8)) → (∃ n10 : Nat, (((n4 + n5) + n10) = (n8 + n9))))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2)) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = n4)) ∧ (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10)) → (∃ n14 : Nat, (((n2 + n3) + n14) = (n10 + n11))))))))))))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n7)) + n10) = n6)) ∧ ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n8)) ∧ (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10)) → (∃ n14 : Nat, (((n6 + n7) + n14) = (n10 + n11))))))))))))) → (((n2 + n3) = (n6 + n7)) ∧ ((n4 + n5) = (n8 + n9))))))))))))))))))))))) :=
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
