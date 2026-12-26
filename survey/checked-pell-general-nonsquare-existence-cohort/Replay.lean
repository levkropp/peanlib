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
  peanis_table% "v n2
s 0
v n0
+ 1 2
v n4
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
s 10
+ 11 2
v n5
* 1 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
v n6
* 2 15
+ 21 10
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 19 27
imp 28 6
v n3
= 12 30
imp 31 6
all 32
imp 33 6
imp 29 34
imp 9 35
all 36
all 37
= 12 0
imp 39 6
all 40
imp 41 6
s 30
+ 43 2
= 44 0
imp 45 6
all 46
imp 47 6
= 3 13
imp 49 6
all 50
imp 51 6
* 43 20
s 53
= 12 54
imp 55 6
all 56
imp 57 6
v n7
* 2 54
+ 60 10
= 59 61
imp 62 6
all 63
imp 64 6
imp 65 6
imp 58 66
imp 67 6
* 1 20
s 69
= 12 70
imp 71 6
all 72
imp 73 6
* 2 70
+ 75 10
= 59 76
imp 77 6
all 78
imp 79 6
imp 80 6
imp 74 81
imp 82 6
imp 83 6
imp 68 84
imp 85 6
imp 86 6
imp 52 87
imp 88 6
imp 89 6
imp 48 90
imp 91 6
imp 92 6
all 93
imp 94 6
imp 95 6
all 96
imp 97 6
imp 98 6
all 99
imp 100 6
imp 42 101
imp 38 102
all 103
all 104
all 105
all 106"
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
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
+ 51 1
= 223 6
imp 224 89
all 225
imp 226 89
all 227
s 112
= 7 229
imp 230 89
all 231
imp 232 89
* 229 1
+ 234 5
= 235 17
imp 236 89
all 237
imp 238 89
imp 239 89
imp 233 240
imp 241 89
imp 242 89
all 243
imp 244 89
all 245
all 246
* 168 112
s 248
= 7 249
imp 250 89
all 251
imp 252 89
* 249 1
+ 254 5
= 255 127
imp 256 89
all 257
imp 258 89
imp 259 89
imp 253 260
imp 261 89
* 1 249
+ 263 5
= 127 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 253 269
imp 270 89
imp 262 271
all 272
all 273
all 274
all 275
imp 271 89
all 277
imp 278 89
all 279
all 280
all 281
= 223 17
imp 283 89
all 284
imp 285 89
= 223 5
imp 287 89
all 288
imp 289 89
= 223 69
imp 291 89
all 292
imp 293 89
imp 290 294
imp 286 295
all 296
all 297
* 112 1
= 299 17
imp 300 89
all 301
imp 302 89
= 299 69
imp 304 89
all 305
imp 306 89
imp 303 307
all 308
all 309
all 310
imp 173 108
all 312
all 313
= 25 69
imp 315 89
all 316
imp 317 89
imp 290 318
all 319
all 320
= 8 112
imp 322 89
all 323
imp 324 89
= 59 17
imp 326 89
all 327
imp 328 89
imp 325 329
imp 290 330
all 331
imp 121 89
imp 332 333
imp 334 89
imp 335 89
imp 290 336
imp 337 89
imp 338 89
all 339
imp 340 89
all 341
all 342
imp 290 197
all 344
* 5 5
* 5 346
s 347
= 58 348
imp 349 89
all 350
imp 351 89
imp 290 352
all 353
* 112 17
* 355 59
* 148 70
= 356 357
all 358
all 359
all 360
all 361
= 223 127
imp 363 89
all 364
imp 365 89
= 8 127
imp 367 89
all 368
imp 369 89
v n5
= 59 371
imp 372 89
all 373
imp 374 89
imp 370 375
imp 290 376
all 377
= 25 112
imp 379 89
all 380
imp 381 89
* 168 371
s 383
* 384 5
* 229 371
s 386
* 387 1
s 388
= 385 389
imp 390 89
all 391
imp 392 89
imp 393 89
all 394
imp 395 89
imp 219 396
imp 382 397
imp 378 398
imp 366 399
all 400
all 401
all 402
all 403
s 70
* 5 405
+ 406 1
* 17 407
s 408
s 69
* 410 405
= 409 411
all 412
all 413
all 414
= 59 112
imp 416 89
all 417
imp 418 89
imp 204 419
imp 290 420
all 421
= 7 112
imp 423 89
all 424
imp 425 89
* 6 127
s 427
* 428 1
* 229 127
s 430
* 431 17
s 432
= 429 433
imp 434 89
all 435
imp 436 89
imp 426 437
all 438
imp 439 89
all 440
imp 441 89
imp 422 442
imp 286 443
all 444
all 445
s 234
+ 355 5
* 447 448
+ 17 449
* 1 448
+ 451 17
* 452 229
+ 453 5
= 450 454
all 455
all 456
all 457
all 458
= 169 431
imp 460 89
all 461
imp 462 89
* 1 431
+ 464 17
= 371 465
imp 466 89
all 467
imp 468 89
imp 469 89
imp 463 470
imp 471 89
* 431 1
= 473 5
imp 474 89
all 475
imp 476 89
+ 371 5
= 478 465
imp 479 89
all 480
imp 481 89
imp 482 89
imp 463 483
imp 484 89
imp 477 485
imp 472 486
all 487
all 488
all 489
all 490
all 491
= 223 112
imp 493 89
all 494
imp 495 89
= 59 127
imp 497 89
all 498
imp 499 89
imp 325 500
imp 290 501
all 502
= 5 465
imp 504 89
all 505
imp 506 89
imp 507 89
imp 463 508
imp 509 89
= 169 371
imp 511 89
all 512
imp 513 89
v n6
* 168 515
s 516
= 7 517
imp 518 89
all 519
imp 520 89
v n7
* 1 517
+ 523 5
= 522 524
imp 525 89
all 526
imp 527 89
imp 528 89
imp 521 529
imp 530 89
= 112 524
imp 532 89
all 533
imp 534 89
imp 535 89
imp 521 536
imp 537 89
imp 531 538
imp 514 539
all 540
all 541
imp 542 89
imp 510 543
imp 544 89
imp 545 89
all 546
imp 547 89
imp 325 548
imp 503 549
imp 496 550
all 551
all 552
all 553
all 554
imp 271 370
all 556
all 557
all 558
all 559
s 127
+ 561 1
s 371
= 562 563
imp 564 89
all 565
imp 566 89
* 561 5
+ 568 112
= 569 371
* 561 1
+ 571 17
= 572 371
imp 573 204
imp 570 574
imp 567 575
all 576
all 577
all 578
all 579
all 580
all 581
= 169 229
imp 583 89
all 584
imp 585 89
+ 234 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 235 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 233 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 271 262
all 608
all 609
all 610
all 611
= 7 431
imp 613 89
all 614
imp 615 89
+ 464 5
= 371 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
imp 624 104
imp 472 625
all 626
all 627
all 628
all 629
all 630
= 128 5
imp 632 89
all 633
imp 634 89
* 168 127
s 636
= 7 637
imp 638 89
all 639
imp 640 89
* 1 637
+ 642 5
= 112 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 641 648
imp 649 89
imp 531 650
imp 514 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 332 658
imp 290 659
all 660
all 661
all 662
all 663
+ 229 1
s 568
= 665 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 112
= 17 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
= 169 515
imp 680 89
all 681
imp 682 89
* 168 522
s 684
= 7 685
imp 686 89
all 687
imp 688 89
v n8
* 1 685
+ 691 5
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 689 697
imp 698 89
imp 699 271
imp 683 700
all 701
all 702
imp 703 89
imp 679 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
all 712
all 713
all 714
all 715
* 168 690
s 717
= 7 718
imp 719 89
all 720
imp 721 89
v n9
* 1 718
+ 724 5
= 723 725
imp 726 89
all 727
imp 728 89
imp 729 89
imp 722 730
imp 731 89
imp 732 531
imp 514 733
all 734
all 735
= 169 112
imp 737 89
all 738
imp 739 89
= 371 643
imp 741 89
all 742
imp 743 89
imp 744 89
imp 641 745
imp 746 89
imp 747 531
imp 740 748
imp 736 749
all 750
all 751
all 752
all 753
all 754
all 755
all 756
* 229 522
s 758
= 7 759
imp 760 89
all 761
imp 762 89
* 1 759
+ 764 5
= 690 765
imp 766 89
all 767
imp 768 89
imp 769 89
imp 763 770
imp 771 89
= 1 371
= 5 127
imp 773 774
imp 773 89
imp 776 104
imp 777 89
imp 775 778
imp 779 89
imp 780 89
imp 772 781
imp 782 89
imp 783 89
all 784
imp 785 89
imp 786 89
all 787
imp 788 89
imp 219 789
all 790
* 229 723
s 792
= 7 793
imp 794 89
all 795
imp 796 89
v n10
* 1 793
+ 799 5
= 798 800
imp 801 89
all 802
imp 803 89
imp 804 89
imp 797 805
imp 806 89
= 1 522
= 5 515
imp 808 809
imp 808 89
imp 811 104
imp 812 89
imp 810 813
imp 814 89
imp 815 89
imp 807 816
imp 817 89
imp 818 89
all 819
imp 820 89
imp 271 821
imp 514 822
all 823
all 824
imp 825 89
all 826
imp 827 89
imp 828 89
all 829
imp 830 89
imp 791 831
all 832
all 833
all 834
all 835
all 836
= 127 112
= 1 17
imp 838 839
imp 838 89
= 1 5
imp 841 842
imp 843 89
imp 840 844
imp 845 89
imp 846 89
all 847
imp 848 89
all 849
all 850
all 851
all 852
all 831
all 854
all 855
all 856
all 857
= 113 127
imp 859 89
all 860
imp 861 89
= 25 127
imp 863 89
all 864
imp 865 89
= 5 17
imp 867 89
= 5 112
imp 869 839
imp 869 89
imp 871 842
imp 872 89
imp 870 873
imp 874 89
= 7 127
imp 876 89
all 877
imp 878 89
imp 875 879
imp 868 880
imp 866 881
imp 862 882
all 883
all 884
all 885
all 886
= 17 112
imp 888 89
= 17 127
= 1 112
imp 890 891
imp 890 89
imp 893 839
imp 894 89
imp 892 895
imp 896 89
imp 774 891
imp 774 89
imp 899 842
imp 900 89
imp 898 901
imp 902 89
imp 903 37
imp 897 904
imp 871 905
imp 889 906
all 907
all 908
all 909
all 910
all 911
= 169 563
imp 913 89
all 914
imp 915 89
= 7 561
imp 917 89
all 918
imp 919 89
imp 732 920
imp 916 921
all 922
all 923
s 515
= 665 925
imp 926 89
all 927
imp 928 89
= 169 925
imp 930 89
all 931
imp 932 89
* 168 723
s 934
= 7 935
imp 936 89
all 937
imp 938 89
* 1 935
+ 940 5
= 798 941
imp 942 89
all 943
imp 944 89
imp 945 89
imp 939 946
imp 947 89
imp 948 37
imp 807 949
imp 933 950
imp 929 951
all 952
all 953
all 954
* 229 515
s 956
= 7 957
imp 958 89
all 959
imp 960 89
* 1 957
+ 962 5
= 522 963
imp 964 89
all 965
imp 966 89
imp 967 89
imp 961 968
imp 969 89
= 1 127
imp 971 869
imp 971 89
imp 973 104
imp 974 89
imp 972 975
imp 976 89
imp 977 89
imp 807 978
imp 979 89
imp 980 89
all 981
imp 982 89
imp 531 983
imp 514 984
all 985
all 986
imp 531 879
imp 514 988
all 989
all 990
= 665 515
imp 992 89
all 993
imp 994 89
imp 699 37
imp 772 996
imp 683 997
imp 995 998
all 999
all 1000
all 1001
imp 1002 89
imp 991 1003
imp 1004 89
imp 987 1005
imp 970 1006
imp 955 1007
imp 924 1008
all 1009
all 1010
all 1011
all 1012
all 1013
all 1014
all 1015
= 7 723
imp 1017 89
all 1018
imp 1019 89
imp 271 1020
imp 514 1021
all 1022
all 1023
imp 747 37
imp 624 1025
imp 683 1026
imp 995 1027
all 1028
all 1029
all 1030
= 113 522
imp 1032 89
all 1033
imp 1034 89
imp 1031 1035
imp 1024 1036
all 1037
all 1038
all 1039
= 7 925
imp 1041 89
all 1042
imp 1043 89
imp 271 1044
imp 916 1045
all 1046
all 1047
imp 933 1026
imp 929 1049
all 1050
all 1051
all 1052
= 665 561
imp 1054 89
all 1055
imp 1056 89
imp 1053 1057
imp 1048 1058
imp 1040 1059
all 1060
all 1061
all 1062
all 1063
= 7 515
imp 1065 89
all 1066
imp 1067 89
imp 271 1068
imp 514 1069
all 1070
all 1071
imp 1031 862
imp 1072 1073
all 1074
all 1075
all 1076
all 1077
= 665 371
imp 1079 89
all 1080
imp 1081 89
imp 531 37
imp 970 1083
imp 514 1084
imp 1082 1085
all 1086
all 1087
all 1088
hyp
spec 181 1 1090
imp 121 186
imp 740 1092
= 665 17
imp 1094 89
all 1095
imp 1096 89
= 665 5
imp 1098 89
all 1099
imp 1100 89
imp 108 1101
imp 1097 1102
all 1103
spec 125 193 1090
spec 1104 5 1105
spec 1093 1 1106
mp 219 1107 1090
= 169 127
imp 1109 89
all 1110
imp 1111 89
= 7 384
imp 1113 89
all 1114
imp 1115 89
* 1 384
+ 1117 5
= 515 1118
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
imp 1116 1123
imp 1124 89
imp 1125 426
imp 1112 1126
all 1127
all 1128
= 522 264
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
imp 253 1134
imp 1135 89
imp 1136 879
imp 514 1137
all 1138
all 1139
= 690 617
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
imp 616 1145
imp 1146 89
= 690 643
imp 1148 89
all 1149
imp 1150 89
imp 1151 89
imp 641 1152
imp 1153 89
imp 1154 37
imp 1147 1155
imp 683 1156
imp 995 1157
all 1158
all 1159
all 1160
imp 1161 117
imp 1140 1162
= 7 371
imp 1164 89
all 1165
imp 1166 89
imp 271 1167
imp 683 1168
all 1169
all 1170
= 665 522
imp 1172 89
all 1173
imp 1174 89
= 169 522
imp 1176 89
all 1177
imp 1178 89
imp 1179 1026
imp 1175 1180
all 1181
all 1182
all 1183
imp 1184 132
imp 1171 1185
all 1186
spec 1077 1 1090
spec 1076 5 1188
spec 1187 112 1189
spec 1163 17 1190
mp 1129 1191 1090
mp 1089 1192 1090
mp 108 1108 1193
mp 180 1091 1194
intro 1195
dne 1196
intro 1197
imp 37 89
imp 117 89
= 169 690
imp 1201 89
all 1202
imp 1203 89
imp 948 89
imp 807 1205
imp 1206 89
imp 1207 89
imp 1204 1208
imp 1209 89
imp 1210 89
imp 1097 1211
imp 1212 89
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
all 1217
imp 1218 89
imp 1219 89
all 1220
imp 1221 89
= 562 17
imp 1223 89
all 1224
imp 1225 89
* 561 690
s 1227
= 7 1228
imp 1229 89
all 1230
imp 1231 89
* 1 1228
+ 1233 5
= 723 1234
imp 1235 89
all 1236
imp 1237 89
imp 1238 89
imp 1232 1239
imp 1240 89
imp 732 89
imp 1241 1242
imp 1243 89
imp 1244 89
imp 1179 1245
imp 1246 89
imp 1247 89
imp 1226 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
all 1254
imp 1255 89
spec 1220 5 1090
= 665 127
imp 1258 89
all 1259
imp 1260 89
= 562 515
imp 1262 89
all 1263
imp 1264 89
* 561 522
s 1266
= 7 1267
imp 1268 89
all 1269
imp 1270 89
* 1 1267
+ 1272 5
= 690 1273
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
imp 1271 1278
imp 1279 89
imp 1280 89
imp 772 1281
imp 1282 89
imp 1283 89
imp 1265 1284
imp 1285 89
imp 1286 89
imp 1261 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
spec 1254 17 1090
imp 970 89
imp 531 1294
imp 1295 89
imp 1296 89
imp 1082 1297
imp 1298 89
imp 1299 89
imp 740 1300
imp 1301 89
spec 1290 1 1090
imp 635 89
imp 1304 879
spec 221 17 1090
spec 1305 5 1306
mp 1200 1307 1090
mp 740 1090 1308
mp 1082 1090 1090
mp 531 1090 1090
mp 970 1311 1090
intro 1312
mp 1296 1310 1313
intro 1314
mp 1299 1309 1315
intro 1316
mp 1302 1303 1317
intro 1318
mp 1292 1293 1319
intro 1320
mp 1256 1257 1321
intro 1322
mp 1222 1090 1323
intro 1324
dne 1325
mp 37 1090 1326
intro 1327
+ 563 1
= 1329 17
imp 1330 89
all 1331
imp 1332 89
* 563 690
s 1334
= 7 1335
imp 1336 89
all 1337
imp 1338 89
* 1 1335
+ 1340 5
= 723 1341
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
imp 1339 1346
imp 1347 89
imp 1348 1242
imp 1349 89
imp 1350 89
imp 1179 1351
imp 1352 89
imp 1353 89
imp 1333 1354
imp 1355 89
imp 1356 89
all 1357
imp 1358 89
imp 1359 89
all 1360
imp 1361 89
spec 1220 17 1090
= 562 112
imp 1364 89
all 1365
imp 1366 89
imp 772 89
imp 1280 1368
imp 1369 89
imp 1370 89
imp 995 1371
imp 1372 89
imp 1373 89
imp 1367 1374
imp 1375 89
imp 1376 89
all 1377
imp 1378 89
spec 1360 5 1090
imp 531 89
imp 970 1381
imp 1382 89
imp 1383 89
imp 514 1384
imp 1385 89
imp 1386 89
imp 1097 1387
imp 1388 89
spec 1377 1 1090
= 112 1
imp 1391 89
= 562 5
imp 1393 89
all 1394
imp 1395 89
imp 1392 1396
imp 635 1397
spec 210 17 1090
spec 1398 5 1399
mp 117 1400 1090
mp 1199 1401 1090
mp 1097 1090 1402
mp 514 1090 1090
mp 970 1090 1090
mp 531 1405 1090
intro 1406
mp 1383 1404 1407
intro 1408
mp 1386 1403 1409
intro 1410
mp 1389 1390 1411
intro 1412
mp 1379 1380 1413
intro 1414
mp 1362 1363 1415
intro 1416
mp 1222 1090 1417
intro 1418
dne 1419
mp 37 1090 1420
intro 1421
mp 1200 1328 1422
intro 1423
dne 1424
mp 37 1090 1425
intro 1426
mp 37 1090 1090
intro 1428
mp 1199 1427 1429
intro 1430
dne 1431
intro 1432
intro 1433
intro 1434
intro 1435
gen 1436
gen 1437
gen 1438
mp 1089 1198 1439
intro 1440
dne 1441
intro 1442
intro 1443
gen 1444
gen 1445
gen 1446
gen 1447
intro 1448
imp 514 1045
all 1450
all 1451
= 113 561
imp 1453 89
all 1454
imp 1455 89
imp 1031 1456
imp 1452 1457
all 1458
all 1459
all 1460
imp 1077 1461
all 1462
= 7 0
imp 1464 89
all 1465
imp 1466 89
imp 271 1467
imp 514 1468
all 1469
all 1470
= 113 0
imp 1472 89
all 1473
imp 1474 89
imp 1031 1475
imp 1471 1476
all 1477
all 1478
all 1479
ind 1077
= 17 0
imp 1482 89
* 51 17
s 1484
= 7 1485
imp 1486 89
all 1487
imp 1488 89
* 1 1485
+ 1490 5
= 112 1491
imp 1492 89
all 1493
imp 1494 89
imp 1495 89
imp 1489 1496
imp 1497 89
imp 1498 89
all 1499
= 371 264
imp 1501 89
all 1502
imp 1503 89
imp 1504 89
imp 253 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
all 1510
spec 281 5 1090
spec 1511 1 1512
spec 279 0 1513
= 128 0
imp 1515 89
all 1516
imp 1517 89
= 169 0
imp 1519 89
all 1520
imp 1521 89
imp 97 186
imp 1522 1523
spec 1104 0 1105
spec 1524 1 1525
= 223 371
imp 1527 89
all 1528
imp 1529 89
* 51 112
s 1531
= 7 1532
imp 1533 89
all 1534
imp 1535 89
* 1 1532
+ 1537 5
= 127 1538
imp 1539 89
all 1540
imp 1541 89
imp 1542 89
imp 1536 1543
imp 1544 89
imp 1545 1467
imp 1530 1546
imp 747 1467
imp 683 1548
all 1549
spec 1550 0 1090
spec 1547 1 1551
= 0 112
imp 1553 89
= 2 127
imp 1555 89
all 1556
imp 1557 89
= 0 1
imp 1559 89
imp 1560 290
imp 97 1561
spec 210 0 1090
spec 1562 112 1563
spec 97 112 1090
mp 1558 1564 1565
= 112 0
refl 0
law 1568
subst 191 0 112 1090 1569
mp 1567 1090 1570
intro 1571
mp 1554 1566 1572
mp 366 1552 1573
mp 1498 1574 1090
mp 1467 1526 1575
spec 97 1 1090
mp 97 1576 1577
mp 180 1091 1578
intro 1579
dne 1580
mp 1518 1090 1581
intro 1582
gen 1583
mp 1500 1514 1584
intro 1585
dne 1586
mp 1475 1090 1587
intro 1588
= 8 0
imp 1590 89
all 1591
imp 1592 89
refl 17
law 1594
subst 891 17 0 1090 1595
spec 97 0 1090
subst 1593 0 17 1596 1597
mp 1475 1090 1598
intro 1599
mp 1483 1589 1600
intro 1601
dne 1602
intro 1603
intro 1604
gen 1605
gen 1606
gen 1607
mp 1480 1481 1608
= 112 193
imp 1610 89
all 1611
spec 198 17 1090
mp 1483 1613 1090
= 128 563
imp 1615 89
all 1616
imp 1617 89
= 8 925
imp 1619 89
all 1620
imp 1621 89
refl 112
law 1623
subst 971 112 193 1090 1624
= 169 561
imp 1626 89
all 1627
imp 1628 89
= 7 387
imp 1630 89
all 1631
imp 1632 89
* 1 387
+ 1634 5
= 515 1635
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
imp 1633 1640
imp 1641 89
imp 1125 37
imp 1642 1643
imp 1629 1644
imp 1057 1645
all 1646
all 1647
all 1648
s 522
= 7 1650
imp 1651 89
all 1652
imp 1653 89
imp 747 1654
imp 586 1655
all 1656
all 1657
= 7 798
imp 1659 89
all 1660
imp 1661 89
imp 271 1662
imp 514 1663
all 1664
all 1665
= 113 690
imp 1667 89
all 1668
imp 1669 89
imp 1031 1670
imp 1666 1671
all 1672
all 1673
all 1674
v n11
= 7 1676
imp 1677 89
all 1678
imp 1679 89
imp 271 1680
imp 514 1681
all 1682
all 1683
= 113 723
imp 1685 89
all 1686
imp 1687 89
imp 1031 1688
imp 1684 1689
all 1690
all 1691
all 1692
= 515 264
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
imp 253 1698
imp 1699 89
s 690
= 7 1701
imp 1702 89
all 1703
imp 1704 89
imp 1700 1705
imp 1629 1706
all 1707
all 1708
= 665 563
imp 1710 89
all 1711
imp 1712 89
= 522 617
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
imp 616 1718
imp 1719 89
= 522 643
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
imp 641 1725
imp 1726 89
imp 1727 37
imp 1720 1728
imp 916 1729
imp 1713 1730
all 1731
all 1732
all 1733
imp 1734 933
imp 1709 1735
imp 1693 1736
v n12
= 7 1738
imp 1739 89
all 1740
imp 1741 89
imp 271 1742
imp 514 1743
all 1744
all 1745
= 113 798
imp 1747 89
all 1748
imp 1749 89
imp 1031 1750
imp 1746 1751
all 1752
all 1753
all 1754
s 723
= 7 1756
imp 1757 89
all 1758
imp 1759 89
imp 271 1760
imp 916 1761
all 1762
all 1763
= 665 1650
imp 1765 89
all 1766
imp 1767 89
imp 1053 1768
imp 1764 1769
imp 1755 1770
all 1771
v n13
= 7 1773
imp 1774 89
all 1775
imp 1776 89
imp 271 1777
imp 514 1778
all 1779
all 1780
= 113 1676
imp 1782 89
all 1783
imp 1784 89
imp 1031 1785
imp 1781 1786
all 1787
all 1788
all 1789
s 798
= 7 1791
imp 1792 89
all 1793
imp 1794 89
imp 271 1795
imp 916 1796
all 1797
all 1798
= 665 1701
imp 1800 89
all 1801
imp 1802 89
imp 1053 1803
imp 1799 1804
imp 1790 1805
all 1806
all 1807
spec 1063 127 1090
spec 1808 1 1809
spec 1772 17 1810
spec 1737 5 1811
mp 1675 1812 1090
imp 1125 1705
imp 740 1814
all 1815
all 1816
subst 1817 112 193 1090 1090
mp 1658 1813 1818
imp 1112 1084
imp 1261 1820
all 1821
all 1822
all 1823
subst 1824 112 193 1090 1090
mp 1649 1819 1825
subst 1622 193 112 1625 1826
mp 1618 1090 1827
intro 1828
gen 1829
mp 1612 1614 1830
intro 1831
dne 1832
mp 1456 1090 1833
intro 1834
= 8 563
imp 1836 89
all 1837
imp 1838 89
spec 97 229 1090
subst 1839 0 17 1596 1840
mp 1456 1090 1841
intro 1842
mp 1483 1835 1843
intro 1844
dne 1845
intro 1846
intro 1847
gen 1848
gen 1849
gen 1850
intro 1851
gen 1852
mp 1463 1609 1853
mp 1078 1449 1854
intro 1855
* 561 17
s 1857
= 7 1858
imp 1859 89
all 1860
imp 1861 89
* 1 1858
+ 1863 5
= 112 1864
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
imp 1862 1869
imp 1870 89
imp 1871 89
all 1872
spec 279 17 1513
= 1 723
= 5 371
imp 1875 1876
imp 1875 89
imp 1878 104
imp 1879 89
imp 1877 1880
imp 1881 89
imp 1882 89
imp 772 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
imp 271 1888
imp 1204 1889
all 1890
all 1891
imp 1892 89
all 1893
imp 1894 89
imp 1895 89
all 1896
* 229 690
s 1898
= 7 1899
imp 1900 89
all 1901
imp 1902 89
* 1 1899
+ 1904 5
= 723 1905
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
imp 1903 1910
imp 1911 89
= 1 798
imp 1913 809
imp 1913 89
imp 1915 104
imp 1916 89
imp 1914 1917
imp 1918 89
imp 1919 89
imp 1912 1920
imp 1921 89
imp 1922 89
all 1923
imp 1924 89
imp 271 1925
imp 514 1926
all 1927
all 1928
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
all 1933
imp 1934 89
= 1 1676
imp 1936 809
imp 1936 89
imp 1938 104
imp 1939 89
imp 1937 1940
imp 1941 89
imp 1942 89
imp 807 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 271 1948
imp 514 1949
all 1950
all 1951
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
all 1958
* 229 798
s 1960
= 7 1961
imp 1962 89
all 1963
imp 1964 89
* 1 1961
+ 1966 5
= 1676 1967
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
imp 1965 1972
imp 1973 89
imp 1974 816
imp 1975 89
imp 1976 89
all 1977
imp 1978 89
imp 271 1979
imp 514 1980
all 1981
all 1982
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
all 1987
imp 1988 89
all 1989
all 1990
= 1738 800
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
imp 797 1996
imp 1997 89
imp 1998 816
imp 1999 89
imp 2000 89
all 2001
imp 2002 89
imp 271 2003
imp 514 2004
all 2005
all 2006
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
all 2011
imp 2012 89
all 2013
all 2014
all 2015
spec 857 17 1090
spec 2016 5 2017
spec 1991 127 2018
spec 1959 1 2019
spec 1935 112 2020
= 1329 925
imp 2022 89
all 2023
imp 2024 89
+ 925 1
= 2026 1650
imp 2027 89
all 2028
imp 2029 89
imp 1204 1021
all 2031
all 2032
= 665 723
imp 2034 89
all 2035
imp 2036 89
= 169 723
imp 2038 89
all 2039
imp 2040 89
imp 2041 1026
imp 2037 2042
all 2043
all 2044
all 2045
imp 2046 89
imp 2033 2047
imp 2048 89
+ 515 1
= 2050 522
imp 2051 89
all 2052
imp 2053 89
+ 522 1
= 2055 5
imp 2056 89
all 2057
imp 2058 89
+ 1650 1
= 2060 6
imp 2061 89
all 2062
imp 2063 89
imp 2059 2064
spec 175 371 1090
spec 2065 515 2066
imp 1507 1662
imp 2041 2068
all 2069
all 2070
= 665 798
imp 2072 89
all 2073
imp 2074 89
= 169 798
imp 2076 89
all 2077
imp 2078 89
= 515 617
imp 2080 89
all 2081
imp 2082 89
imp 2083 89
imp 616 2084
imp 2085 89
= 515 643
imp 2087 89
all 2088
imp 2089 89
imp 2090 89
imp 641 2091
imp 2092 89
imp 2093 37
imp 2086 2094
imp 2079 2095
imp 2075 2096
all 2097
all 2098
all 2099
= 2055 690
imp 2101 89
all 2102
imp 2103 89
imp 2100 2104
imp 2071 2105
imp 2079 1681
all 2107
all 2108
= 665 1676
imp 2110 89
all 2111
imp 2112 89
= 169 1676
imp 2114 89
all 2115
imp 2116 89
imp 2117 1026
imp 2113 2118
all 2119
all 2120
all 2121
+ 690 1
= 2123 723
imp 2124 89
all 2125
imp 2126 89
imp 2122 2127
imp 2109 2128
all 2129
spec 1754 371 1090
spec 2130 5 2131
spec 2106 1 2132
mp 2033 2133 1090
mp 2046 2134 1090
mp 2054 2067 2135
intro 2136
mp 2046 1090 1090
intro 2138
intro 2139
mp 2048 1090 2140
intro 2141
dne 2142
mp 2046 2137 2143
intro 2144
mp 2033 1090 1090
intro 2146
intro 2147
mp 2048 1090 2148
intro 2149
dne 2150
mp 2033 2145 2151
intro 2152
* 925 127
s 2154
= 665 2155
imp 2156 89
all 2157
imp 2158 89
* 1 2155
+ 2160 112
= 371 2161
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
imp 2159 2166
imp 2167 89
= 665 1756
imp 2169 89
all 2170
imp 2171 89
= 169 1756
imp 2173 89
all 2174
imp 2175 89
imp 2176 997
imp 2172 2177
all 2178
all 2179
all 2180
= 169 1701
imp 2182 89
all 2183
imp 2184 89
imp 531 1760
imp 2185 2186
all 2187
all 2188
imp 699 1795
imp 2176 2190
all 2191
all 2192
= 665 1791
imp 2194 89
all 2195
imp 2196 89
= 169 1791
imp 2198 89
all 2199
imp 2200 89
imp 732 37
imp 1912 2202
imp 2201 2203
imp 2197 2204
all 2205
all 2206
all 2207
* 1650 371
s 2209
= 7 2210
imp 2211 89
all 2212
imp 2213 89
* 1 2210
+ 2215 5
= 515 2216
imp 2217 89
all 2218
imp 2219 89
imp 2220 89
imp 2214 2221
imp 2222 89
imp 1913 869
imp 2224 1917
imp 2225 89
imp 2226 89
imp 1912 2227
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
imp 747 2232
imp 2041 2233
all 2234
all 2235
imp 747 1662
imp 2041 2237
all 2238
all 2239
imp 2079 1644
imp 2075 2241
all 2242
all 2243
all 2244
imp 2245 89
imp 2240 2246
imp 2247 89
imp 2236 2248
imp 2223 2249
imp 2208 2250
imp 2193 2251
imp 2201 921
all 2253
all 2254
s 1676
= 665 2256
imp 2257 89
all 2258
imp 2259 89
= 169 2256
imp 2261 89
all 2262
imp 2263 89
imp 2264 950
imp 2260 2265
all 2266
all 2267
all 2268
* 1701 515
s 2270
= 7 2271
imp 2272 89
all 2273
imp 2274 89
* 1 2271
+ 2276 5
= 522 2277
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
imp 2275 2282
imp 2283 89
imp 1125 983
imp 2079 2285
all 2286
all 2287
imp 1125 879
imp 2079 2289
all 2290
all 2291
imp 2117 1084
imp 2113 2293
all 2294
all 2295
all 2296
imp 2297 89
imp 2292 2298
imp 2299 89
imp 2288 2300
imp 2284 2301
imp 2269 2302
imp 2255 2303
all 2304
imp 948 920
imp 916 2306
all 2307
all 2308
* 168 798
s 2310
= 7 2311
imp 2312 89
all 2313
imp 2314 89
* 1 2311
+ 2316 5
= 1676 2317
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
imp 2315 2322
imp 2323 89
imp 2324 37
imp 1974 2325
imp 933 2326
imp 929 2327
all 2328
all 2329
all 2330
imp 1974 978
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
imp 531 2336
imp 514 2337
all 2338
all 2339
imp 2340 1005
imp 772 2341
imp 2331 2342
imp 2309 2343
all 2344
all 2345
imp 2324 920
imp 916 2347
all 2348
all 2349
* 229 1676
s 2351
= 7 2352
imp 2353 89
all 2354
imp 2355 89
* 1 2352
+ 2357 5
= 1738 2358
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
imp 2356 2363
imp 2364 89
* 168 1676
s 2366
= 7 2367
imp 2368 89
all 2369
imp 2370 89
* 1 2367
+ 2372 5
= 1738 2373
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
imp 2371 2378
imp 2379 89
imp 2380 37
imp 2365 2381
imp 933 2382
imp 929 2383
all 2384
all 2385
all 2386
= 690 524
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
imp 521 2392
imp 2393 89
imp 2365 978
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
imp 2394 2399
imp 514 2400
all 2401
all 2402
imp 2394 879
imp 514 2404
all 2405
all 2406
= 723 765
imp 2408 89
all 2409
imp 2410 89
imp 2411 89
imp 763 2412
imp 2413 89
= 723 692
imp 2415 89
all 2416
imp 2417 89
imp 2418 89
imp 689 2419
imp 2420 89
imp 2421 37
imp 2414 2422
imp 683 2423
imp 995 2424
all 2425
all 2426
all 2427
imp 2428 89
imp 2407 2429
imp 2430 89
imp 2403 2431
imp 1912 2432
imp 2387 2433
imp 2350 2434
all 2435
all 2436
all 2437
imp 2380 920
imp 916 2439
all 2440
all 2441
* 229 1738
s 2443
= 7 2444
imp 2445 89
all 2446
imp 2447 89
* 1 2444
+ 2449 5
= 1773 2450
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
imp 2448 2455
imp 2456 89
* 168 1738
s 2458
= 7 2459
imp 2460 89
all 2461
imp 2462 89
* 1 2459
+ 2464 5
= 1773 2465
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
imp 2463 2470
imp 2471 89
imp 2472 37
imp 2457 2473
imp 933 2474
imp 929 2475
all 2476
all 2477
all 2478
imp 2457 978
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
imp 531 2484
imp 514 2485
all 2486
all 2487
imp 2488 1005
imp 807 2489
imp 2479 2490
imp 2442 2491
all 2492
all 2493
all 2494
all 2495
= 1773 725
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
imp 722 2501
imp 2502 89
imp 2503 920
imp 916 2504
all 2505
all 2506
v n14
= 2508 800
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
imp 797 2513
imp 2514 89
= 2508 941
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
imp 939 2520
imp 2521 89
imp 2522 37
imp 2515 2523
imp 933 2524
imp 929 2525
all 2526
all 2527
all 2528
= 1676 963
imp 2530 89
all 2531
imp 2532 89
imp 2533 89
imp 961 2534
imp 2535 89
imp 2515 978
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
imp 531 2541
imp 514 2542
all 2543
all 2544
imp 2545 1005
imp 2536 2546
imp 2529 2547
imp 2507 2548
all 2549
all 2550
all 2551
all 2552
all 2553
spec 1015 127 1090
spec 2554 112 2555
spec 2496 5 2556
spec 2438 1 2557
spec 2346 371 2558
spec 2305 515 2559
spec 2252 17 2560
mp 2189 2561 1090
mp 2181 2562 1090
mp 2168 2563 1090
mp 1892 2564 1090
mp 2049 2153 2565
mp 2030 1090 2566
intro 2567
gen 2568
mp 1894 1090 2569
intro 2570
dne 2571
mp 2025 1090 2572
intro 2573
gen 2574
mp 1897 2021 2575
intro 2576
dne 2577
mp 567 1090 2578
intro 2579
gen 2580
mp 1873 1874 2581
intro 2582
dne 2583
intro 2584
intro 2585
intro 2586
gen 2587
gen 2588
gen 2589
gen 2590
mp 1064 1856 2591
intro 2592
* 561 798
s 2594
= 7 2595
imp 2596 89
all 2597
imp 2598 89
* 1 2595
+ 2600 5
= 1676 2601
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
imp 2599 2606
imp 2607 89
imp 2608 781
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
imp 772 2613
imp 995 2614
= 1 515
imp 2616 1876
imp 2616 89
imp 2618 104
imp 2619 89
imp 2617 2620
imp 2621 89
imp 2622 89
imp 2365 2623
imp 2624 89
imp 2625 89
all 2626
imp 2627 89
imp 732 2628
imp 1179 2629
all 2630
spec 2631 5 1090
spec 2615 1 2632
mp 514 2633 1090
mp 531 2634 1090
imp 891 89
= 8 371
imp 2637 89
all 2638
imp 2639 89
= 128 371
imp 2641 89
all 2642
imp 2643 89
+ 371 1
= 2645 515
imp 2646 89
all 2647
imp 2648 89
= 25 515
imp 2650 89
all 2651
imp 2652 89
imp 1876 971
imp 1876 89
imp 2655 842
imp 2656 89
imp 2654 2657
imp 2658 89
imp 2659 1068
imp 899 2660
imp 2653 2661
imp 2649 2662
= 25 522
imp 2664 89
all 2665
imp 2666 89
imp 809 773
imp 809 89
imp 2669 842
imp 2670 89
imp 2668 2671
imp 2672 89
= 7 522
imp 2674 89
all 2675
imp 2676 89
imp 2673 2677
imp 2655 2678
imp 2667 2679
imp 2054 2680
all 2681
= 25 690
imp 2683 89
all 2684
imp 2685 89
= 5 522
imp 2687 839
imp 2687 89
imp 2689 842
imp 2690 89
imp 2688 2691
imp 2692 89
= 7 690
imp 2694 89
all 2695
imp 2696 89
imp 2693 2697
imp 868 2698
imp 2686 2699
imp 1670 2700
all 2701
all 2702
spec 886 127 1090
spec 2703 112 2704
spec 2682 1 2705
spec 2663 5 2706
= 1329 6
imp 2708 89
all 2709
imp 2710 89
= 2645 5
imp 2712 89
all 2713
imp 2714 89
imp 2711 2715
spec 313 112 1090
spec 2716 127 2717
* 925 723
s 2719
= 562 2720
imp 2721 89
all 2722
imp 2723 89
* 1 2720
+ 2725 127
= 798 2726
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
imp 2724 2731
imp 2732 89
= 2026 925
imp 2734 89
all 2735
imp 2736 89
= 2060 1650
imp 2738 89
all 2739
imp 2740 89
* 1650 798
s 2742
= 7 2743
imp 2744 89
all 2745
imp 2746 89
* 1 2743
+ 2748 5
= 1676 2749
imp 2750 89
all 2751
imp 2752 89
imp 2753 89
imp 2747 2754
imp 2755 89
imp 2756 1044
imp 2741 2757
imp 2380 1654
imp 2185 2759
all 2760
spec 2761 371 1090
spec 2758 112 2762
spec 92 563 1090
mp 2737 2763 2764
mp 2733 2765 1090
mp 567 2718 2766
mp 2644 2707 2767
= 7 563
imp 2769 89
all 2770
imp 2771 89
spec 313 1 1090
spec 312 127 2773
= 562 1650
imp 2775 89
all 2776
imp 2777 89
imp 2608 1044
imp 2778 2779
spec 2761 17 1090
spec 2780 1 2781
= 2050 925
imp 2783 89
all 2784
imp 2785 89
= 562 522
imp 2787 89
all 2788
imp 2789 89
imp 2059 1396
imp 2790 2791
= 1329 5
imp 2793 89
all 2794
imp 2795 89
imp 108 2796
imp 1333 2797
all 2798
spec 125 168 1090
spec 2799 371 2800
spec 2792 563 2801
mp 995 2802 1090
spec 102 371 1090
mp 2786 2803 2804
mp 929 2782 2805
mp 807 2806 1090
mp 2772 2774 2807
mp 2640 2768 2808
= 17 371
imp 1396 1392
spec 189 17 1090
spec 2811 371 2812
mp 995 2813 1090
= 562 793
imp 2815 89
all 2816
imp 2817 89
+ 799 127
= 798 2819
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
imp 2818 2824
imp 2825 89
= 112 515
imp 2756 2827
imp 2608 2828
imp 2741 2829
imp 2778 2830
= 1329 1701
imp 2832 89
all 2833
imp 2834 89
* 563 1676
s 2836
= 7 2837
imp 2838 89
all 2839
imp 2840 89
* 1 2837
+ 2842 5
= 1738 2843
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
imp 2841 2848
imp 2849 89
= 127 5
imp 2380 2851
imp 2850 2852
imp 2185 2853
imp 2835 2854
all 2855
imp 2176 2474
imp 2172 2857
all 2858
all 2859
spec 2860 17 1090
spec 2856 371 2861
spec 2831 112 2862
mp 929 2863 2805
mp 2737 2864 2764
subst 2608 1 112 1090 1090
mp 2826 2865 2866
mp 2733 2867 1090
mp 2810 2814 2868
intro 2869
mp 2636 2809 2870
mp 977 2871 1090
intro 2872
mp 977 1090 1090
intro 2874
intro 2875
mp 979 1090 2876
intro 2877
dne 2878
mp 977 2873 2879
intro 2880
mp 807 1090 1090
intro 2882
intro 2883
mp 979 1090 2884
intro 2885
dne 2886
mp 807 2881 2887
intro 2888
mp 980 2889 1090
mp 514 1090 2890
intro 2891
gen 2892
mp 982 2635 2893
intro 2894
dne 2895
intro 2896
intro 2897
gen 2898
gen 2899
mp 991 1090 2900
imp 2850 2623
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 1241 2906
imp 2790 2907
imp 2457 816
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
imp 948 2913
imp 1204 2914
all 2915
spec 2916 17 1090
spec 2908 1 2917
mp 995 2918 1090
mp 772 2919 1090
= 112 17
* 561 1676
s 2922
= 7 2923
imp 2924 89
all 2925
imp 2926 89
* 1 2923
+ 2928 5
= 1738 2929
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
imp 2927 2934
imp 2935 89
imp 2616 2810
= 17 1
imp 2618 2938
imp 2939 89
imp 2937 2940
imp 2941 89
imp 2942 89
imp 2936 2943
imp 2944 89
imp 2945 89
all 2946
= 169 1899
imp 2948 89
all 2949
imp 2950 89
+ 1904 17
= 723 2952
imp 2953 89
all 2954
imp 2955 89
imp 2956 89
imp 2951 2957
imp 2958 89
= 562 690
imp 2960 89
all 2961
imp 2962 89
* 561 723
s 2964
= 7 2965
imp 2966 89
all 2967
imp 2968 89
* 1 2965
+ 2970 5
= 798 2971
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
imp 2969 2976
imp 2977 89
* 563 1738
s 2979
= 7 2980
imp 2981 89
all 2982
imp 2983 89
* 1 2980
+ 2985 5
= 1773 2986
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
imp 2984 2991
imp 2992 89
imp 2993 816
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
imp 2978 2998
imp 2963 2999
* 229 1773
s 3001
= 7 3002
imp 3003 89
all 3004
imp 3005 89
* 1 3002
+ 3007 5
= 2508 3008
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
imp 3006 3013
imp 3014 89
= 1 690
imp 3016 2687
imp 3016 89
imp 3018 104
imp 3019 89
imp 3017 3020
imp 3021 89
imp 3022 89
imp 3015 3023
imp 3024 89
imp 3025 89
all 3026
imp 3027 89
imp 2324 3028
imp 2041 3029
all 3030
spec 3031 17 1090
spec 3000 5 3032
mp 1175 3033 1090
mp 2959 3034 1090
= 562 1701
imp 3036 89
all 3037
imp 3038 89
= 2026 1756
imp 3040 89
all 3041
imp 3042 89
= 1329 1756
imp 3044 89
all 3045
imp 3046 89
* 925 1738
s 3048
= 7 3049
imp 3050 89
all 3051
imp 3052 89
* 1 3049
+ 3054 5
= 1773 3055
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
imp 3053 3060
imp 3061 89
= 371 127
imp 2993 3063
imp 3062 3064
imp 3047 3065
imp 3043 3066
= 2060 1791
imp 3068 89
all 3069
imp 3070 89
* 1650 1773
s 3072
= 7 3073
imp 3074 89
all 3075
imp 3076 89
* 1 3073
+ 3078 5
= 2508 3079
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
imp 3077 3084
imp 3085 89
* 168 1773
s 3087
= 7 3088
imp 3089 89
all 3090
imp 3091 89
* 1 3088
+ 3093 5
= 2508 3094
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
imp 3092 3099
imp 3100 89
= 515 5
imp 3101 3102
imp 3086 3103
imp 2201 3104
imp 3071 3105
all 3106
* 229 2508
s 3108
= 7 3109
imp 3110 89
all 3111
imp 3112 89
v n15
* 1 3109
+ 3115 5
= 3114 3116
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
imp 3113 3121
imp 3122 89
* 168 2508
s 3124
= 7 3125
imp 3126 89
all 3127
imp 3128 89
* 1 3125
+ 3130 5
= 3114 3131
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
imp 3129 3136
imp 3137 89
imp 3138 37
imp 3123 3139
imp 2264 3140
imp 2260 3141
all 3142
all 3143
spec 3144 127 1090
spec 3107 112 3145
spec 3067 1 3146
= 2123 1701
imp 3148 89
all 3149
imp 3150 89
= 1329 690
imp 3152 89
all 3153
imp 3154 89
= 2026 723
imp 3156 89
all 3157
imp 3158 89
+ 723 1
= 3160 5
imp 3161 89
all 3162
imp 3163 89
= 2026 5
imp 3165 89
all 3166
imp 3167 89
imp 3164 3168
imp 3159 3169
= 2060 17
imp 3171 89
all 3172
imp 3173 89
= 2060 5
imp 3175 89
all 3176
imp 3177 89
imp 108 3178
imp 3174 3179
all 3180
spec 125 561 1090
spec 3181 522 3182
spec 3170 1650 3183
mp 3155 3184 1090
spec 102 522 1090
mp 3151 3185 3186
mp 2835 3147 3187
= 1329 723
imp 3189 89
all 3190
imp 3191 89
imp 3164 2796
imp 3192 3193
= 2026 17
imp 3195 89
all 3196
imp 3197 89
imp 108 3168
imp 3198 3199
all 3200
spec 125 229 1090
spec 3201 522 3202
spec 3194 1650 3203
mp 2963 3204 1090
mp 3151 3205 3186
mp 3039 3188 3206
imp 809 2810
imp 2669 37
imp 3209 89
imp 3208 3210
imp 3211 89
= 17 515
imp 3213 89
= 17 522
imp 3215 2616
imp 3215 89
imp 3217 839
imp 3218 89
imp 3216 3219
imp 3220 89
imp 2687 2616
imp 3222 2691
imp 3223 89
imp 3224 37
imp 3221 3225
imp 2669 3226
imp 3214 3227
= 112 522
imp 3229 89
= 112 690
imp 3231 808
imp 3231 89
imp 3233 891
imp 3234 89
imp 3232 3235
imp 3236 89
= 5 690
imp 3238 808
imp 3238 89
imp 3240 842
imp 3241 89
imp 3239 3242
imp 3243 89
= 112 5
imp 3244 3245
imp 3237 3246
imp 2689 3247
imp 3230 3248
all 3249
= 17 690
imp 3251 89
= 17 723
imp 3253 3016
imp 3253 89
imp 3255 839
imp 3256 89
imp 3254 3257
imp 3258 89
= 5 723
imp 3260 3016
imp 3260 89
imp 3262 842
imp 3263 89
imp 3261 3264
imp 3265 89
imp 3266 37
imp 3259 3267
imp 3240 3268
imp 3252 3269
all 3270
all 3271
= 17 798
imp 3273 891
imp 3273 89
imp 3275 839
imp 3276 89
imp 3274 3277
imp 3278 89
= 5 798
imp 3280 891
imp 3280 89
imp 3282 842
imp 3283 89
imp 3281 3284
imp 3285 89
imp 3286 37
imp 3279 3287
imp 871 3288
imp 889 3289
all 3290
all 3291
all 3292
spec 911 515 1090
spec 3293 371 3294
spec 3272 5 3295
spec 3250 1 3296
spec 3228 17 3297
= 127 522
= 371 1
imp 3300 89
imp 3168 3301
spec 189 127 1090
spec 3302 522 3303
mp 3155 3304 1090
* 1701 1676
s 3306
= 2026 3307
imp 3308 89
all 3309
imp 3310 89
* 1 3307
+ 3312 515
= 1738 3313
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
imp 3311 3318
imp 3319 89
= 2026 2837
imp 3321 89
all 3322
imp 3323 89
+ 2842 515
= 1738 3325
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
imp 3324 3330
imp 3331 89
+ 1701 1
= 3333 1701
imp 3334 89
all 3335
imp 3336 89
+ 1756 1
= 3338 1756
imp 3339 89
all 3340
imp 3341 89
* 1756 1738
s 3343
= 7 3344
imp 3345 89
all 3346
imp 3347 89
* 1 3344
+ 3349 5
= 1773 3350
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
imp 3348 3355
imp 3356 89
= 371 690
imp 3357 3358
imp 3062 3359
imp 3342 3360
imp 3043 3361
spec 3107 522 3145
spec 3362 371 3363
mp 2835 3364 3187
spec 92 1650 1090
mp 3337 3365 3366
subst 3062 5 371 1090 1090
mp 3332 3367 3368
mp 3320 3369 1090
mp 3299 3305 3370
intro 3371
mp 2655 3298 3372
= 127 1
imp 3374 89
imp 2796 3375
spec 189 112 1090
spec 3376 522 3377
mp 2963 3378 1090
= 2026 2923
imp 3380 89
all 3381
imp 3382 89
+ 2928 515
= 1738 3384
imp 3385 89
all 3386
imp 3387 89
imp 3388 89
imp 3383 3389
imp 3390 89
= 127 690
imp 3357 3392
imp 2993 3393
imp 3342 3394
imp 3047 3395
= 2026 1791
imp 3397 89
all 3398
imp 3399 89
* 925 1773
s 3401
= 7 3402
imp 3403 89
all 3404
imp 3405 89
* 1 3402
+ 3407 5
= 2508 3408
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
imp 3406 3413
imp 3414 89
= 371 5
imp 3101 3416
imp 3415 3417
imp 2201 3418
imp 3400 3419
all 3420
spec 3144 112 1090
spec 3421 522 3422
spec 3396 371 3423
mp 3039 3424 3206
mp 3337 3425 3366
subst 2993 1 371 1090 1090
mp 3391 3426 3427
mp 3320 3428 1090
mp 3229 3379 3429
intro 3430
mp 776 3373 3431
mp 3212 3432 1090
mp 2942 3433 1090
subst 3062 5 1 3434 1090
mp 2850 3207 3435
mp 2936 3436 1090
intro 3437
mp 2942 1090 1090
intro 3439
intro 3440
mp 2944 1090 3441
intro 3442
dne 3443
mp 2942 3438 3444
intro 3445
mp 2936 1090 1090
intro 3447
intro 3448
mp 2944 1090 3449
intro 3450
dne 3451
mp 2936 3446 3452
intro 3453
mp 2945 3454 1090
mp 838 1090 3455
intro 3456
gen 3457
mp 2947 3035 3458
intro 3459
dne 3460
intro 3461
mp 780 1090 1090
intro 3463
intro 3464
mp 2609 1090 3465
intro 3466
dne 3467
mp 780 3462 3468
intro 3469
mp 2608 1090 1090
intro 3471
intro 3472
mp 2609 1090 3473
intro 3474
dne 3475
mp 2608 3470 3476
intro 3477
mp 2610 3478 1090
mp 2921 1090 3479
intro 3480
gen 3481
mp 2612 2920 3482
intro 3483
dne 3484
intro 3485
intro 3486
intro 3487
intro 3488
gen 3489
gen 3490
gen 3491
mp 1002 2901 3492
intro 3493
intro 3494
intro 3495
intro 3496
intro 3497
gen 3498
gen 3499
gen 3500
gen 3501
gen 3502
gen 3503
gen 3504
mp 1016 2593 3505
intro 3506
mp 900 1090 1090
intro 3508
intro 3509
mp 902 1090 3510
intro 3511
dne 3512
mp 899 3513 1090
mp 894 1090 1090
intro 3515
intro 3516
mp 896 1090 3517
intro 3518
dne 3519
mp 893 3520 1090
refl 1
law 3522
subst 842 1 17 3521 3523
subst 1391 1 5 3514 3524
mp 37 1090 3525
intro 3526
mp 898 1090 1090
intro 3528
intro 3529
mp 902 1090 3530
intro 3531
dne 3532
mp 774 3533 1090
subst 1391 1 112 3534 3524
mp 888 1090 3535
intro 3536
dne 3537
mp 37 1090 3538
intro 3539
mp 899 3527 3540
intro 3541
dne 3542
mp 37 1090 3543
intro 3544
mp 892 1090 1090
intro 3546
intro 3547
mp 896 1090 3548
intro 3549
dne 3550
mp 890 3551 1090
subst 842 1 5 3514 3523
subst 2938 1 112 3552 3553
mp 869 1090 3554
intro 3555
dne 3556
mp 37 1090 3557
intro 3558
refl 5
law 3560
subst 839 5 127 1090 3561
subst 1391 127 5 3562 1090
mp 37 1090 3563
intro 3564
mp 899 3559 3565
intro 3566
dne 3567
mp 37 1090 3568
intro 3569
mp 893 3545 3570
intro 3571
dne 3572
intro 3573
intro 3574
intro 3575
intro 3576
gen 3577
gen 3578
gen 3579
gen 3580
gen 3581
mp 912 3507 3582
intro 3583
mp 872 1090 1090
intro 3585
intro 3586
mp 874 1090 3587
intro 3588
dne 3589
mp 871 3590 1090
subst 842 1 5 3591 3523
imp 2938 89
imp 3593 1101
imp 121 3594
spec 210 5 1090
spec 3595 112 3596
mp 866 3597 1090
mp 871 3598 1090
subst 1167 5 1 3592 3599
mp 879 1090 3600
intro 3601
mp 870 1090 1090
intro 3603
intro 3604
mp 874 1090 3605
intro 3606
dne 3607
mp 869 3608 1090
subst 842 1 17 3609 3523
spec 1398 112 1399
mp 862 3611 1090
subst 891 17 112 1090 1595
subst 2938 112 17 3613 1090
mp 867 1090 3614
intro 3615
mp 889 3612 3616
subst 1167 17 1 3610 3617
mp 879 1090 3618
intro 3619
mp 871 3602 3620
intro 3621
dne 3622
intro 3623
intro 3624
intro 3625
intro 3626
gen 3627
gen 3628
gen 3629
gen 3630
mp 887 3584 3631
intro 3632
imp 1912 2623
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
imp 3638 89
all 3639
imp 3640 89
imp 219 3641
all 3642
imp 1974 3023
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 271 3648
imp 514 3649
all 3650
all 3651
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
all 3656
imp 3657 89
imp 3643 3658
imp 808 774
imp 3660 813
imp 3661 89
imp 3662 89
imp 807 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
imp 219 3671
all 3672
imp 1875 809
imp 3674 1880
imp 3675 89
imp 3676 89
imp 2365 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
imp 271 3682
imp 514 3683
all 3684
all 3685
imp 3686 89
all 3687
imp 3688 89
imp 3689 89
all 3690
imp 3691 89
imp 3673 3692
all 3693
imp 1974 781
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
imp 219 3702
all 3703
imp 271 2913
imp 514 3705
all 3706
all 3707
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
imp 3704 3714
all 3715
all 3716
= 1738 765
imp 3718 89
all 3719
imp 3720 89
imp 3721 89
imp 763 3722
imp 3723 89
imp 3724 781
imp 3725 89
imp 3726 89
all 3727
imp 3728 89
imp 3729 89
all 3730
imp 3731 89
imp 219 3732
all 3733
imp 2515 816
imp 3735 89
imp 3736 89
all 3737
imp 3738 89
imp 271 3739
imp 514 3740
all 3741
all 3742
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
imp 3734 3749
all 3750
all 3751
all 3752
spec 836 127 1090
spec 3753 112 3754
spec 3717 17 3755
spec 3694 5 3756
spec 3659 1 3757
all 1381
imp 699 89
all 3760
imp 3761 89
= 723 264
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
imp 253 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
all 3772
spec 281 371 1090
spec 3773 127 3774
spec 3762 1 3775
imp 1241 2623
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 2659 89
all 3785
imp 3213 773
imp 3214 842
imp 3788 89
imp 3787 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 3229 839
imp 3230 842
imp 3796 89
imp 3795 3797
imp 3798 89
imp 3799 89
all 3800
imp 3801 89
all 3802
spec 852 1 1090
spec 851 127 3804
spec 3803 112 3805
spec 3794 1 3806
* 563 723
s 3808
= 7 3809
imp 3810 89
all 3811
imp 3812 89
* 1 3809
+ 3814 5
= 798 3815
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
imp 3813 3820
imp 3821 89
imp 3822 816
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
spec 3828 1 1090
= 169 759
imp 3832 89
all 3833
imp 3834 89
+ 764 17
= 690 3836
imp 3837 89
all 3838
imp 3839 89
imp 3840 89
imp 3835 3841
imp 3842 89
imp 3843 3785
imp 3844 89
spec 3779 5 1090
mp 3843 1090 1090
mp 2659 3847 1090
intro 3848
mp 3845 3846 3849
intro 3850
mp 3781 3831 3851
intro 3852
mp 3830 1090 3853
intro 3854
gen 3855
mp 3786 3807 3856
intro 3857
dne 3858
mp 3784 1090 3859
intro 3860
gen 3861
mp 3759 3776 3862
intro 3863
dne 3864
intro 3865
gen 3866
mp 791 3758 3867
gen 3868
gen 3869
gen 3870
gen 3871
gen 3872
mp 858 3633 3873
intro 3874
imp 2921 89
imp 2921 842
= 1 1
imp 3876 3878
imp 3879 89
imp 3877 3880
imp 3881 89
spec 847 1 1090
mp 2921 1090 1090
intro 3884
dne 3885
intro 3886
mp 3877 1090 3887
intro 3523
mp 3879 3888 3889
intro 3890
mp 3882 3883 3891
intro 3892
mp 849 1090 3893
intro 3894
= 5 5
imp 2921 3896
imp 3876 104
imp 3898 89
imp 3897 3899
imp 3900 89
spec 847 5 1090
intro 3561
mp 3897 1090 3903
mp 3898 3904 3887
intro 3905
mp 3901 3902 3906
intro 3907
mp 849 1090 3908
intro 3909
mp 3876 3895 3910
intro 3911
dne 3912
gen 3913
gen 3914
gen 3915
gen 3916
mp 853 3875 3917
intro 3918
= 7 168
imp 3920 89
all 3921
imp 3922 89
imp 3923 789
all 3924
imp 916 822
all 3926
all 3927
imp 3928 89
all 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 3925 3934
imp 832 3935
all 3936
imp 970 978
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
imp 1467 3945
all 3946
imp 271 3638
imp 1522 3948
all 3949
all 3950
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
imp 3947 3957
ind 832
= 0 264
imp 3960 89
all 3961
imp 3962 89
imp 3963 89
imp 253 3964
imp 3965 89
imp 3966 786
imp 1522 3967
all 3968
all 3969
imp 3970 89
all 3971
imp 3972 89
spec 3955 0 1090
* 168 0
s 3975
= 7 3976
imp 3977 89
all 3978
imp 3979 89
* 1 3976
+ 3981 5
= 0 3982
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
imp 3980 3987
imp 3988 89
imp 3989 3942
imp 1522 3990
all 3991
all 3992
spec 3971 0 1090
= 169 17
imp 3995 89
all 3996
imp 3997 89
spec 181 5 1090
= 2 17
imp 4000 89
all 4001
imp 4002 89
= 665 0
imp 4004 89
all 4005
imp 4006 89
imp 97 1101
imp 4007 4008
imp 108 1396
imp 1226 4010
all 4011
spec 125 6 1090
spec 4012 0 4013
spec 4009 5 4014
mp 1522 4015 1090
spec 97 5 1090
mp 4003 4016 4017
mp 3998 3999 4018
intro 4019
dne 4020
intro 4021
intro 4022
gen 4023
gen 4024
mp 3993 3994 4025
intro 4026
mp 3973 3974 4027
intro 4028
intro 4029
mp 3958 3959 4030
imp 233 3641
spec 4032 1 1090
= 25 168
imp 4034 89
all 4035
imp 4036 89
spec 1093 6 1106
mp 219 4038 1090
spec 102 5 1090
mp 4037 4039 4040
mp 3923 4033 4041
intro 4042
gen 4043
mp 791 1090 4044
imp 933 3649
all 4046
all 4047
imp 4048 89
all 4049
imp 4050 89
imp 4051 89
all 4052
imp 4053 89
= 169 1650
imp 4055 89
all 4056
imp 4057 89
imp 1875 3238
imp 4059 1880
imp 4060 89
imp 4061 89
imp 2365 4062
imp 4063 89
imp 4064 89
all 4065
imp 4066 89
imp 271 4067
imp 4058 4068
all 4069
all 4070
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
imp 1348 2623
imp 4078 89
imp 4079 89
all 4080
imp 4081 89
imp 4082 89
all 4083
= 665 229
imp 4085 89
all 4086
imp 4087 89
imp 821 89
all 4089
imp 4090 89
imp 920 4091
spec 4092 17 1090
spec 92 168 1090
mp 4088 4093 4094
imp 1913 3260
imp 4096 1917
imp 4097 89
imp 4098 89
imp 2457 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
imp 271 4104
imp 2185 4105
all 4106
all 4107
imp 4108 89
all 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
* 925 5
s 4115
= 665 4116
imp 4117 89
all 4118
imp 4119 89
* 1 4116
+ 4121 112
= 17 4122
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
imp 4120 4127
imp 4128 89
imp 531 271
imp 1204 4130
all 4131
all 4132
imp 4133 89
imp 4129 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
all 4140
* 1650 5
s 4142
= 665 4143
imp 4144 89
all 4145
imp 4146 89
* 1 4143
+ 4148 112
= 17 4149
imp 4150 89
all 4151
imp 4152 89
imp 4153 89
imp 4147 4154
imp 4155 89
imp 2041 700
all 4157
all 4158
imp 4159 89
imp 4156 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
imp 732 271
imp 683 4169
all 4170
all 4171
imp 4172 89
imp 679 4173
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
all 4181
= 798 692
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
imp 689 4187
imp 4188 89
imp 4189 271
imp 683 4190
all 4191
all 4192
imp 4193 89
imp 679 4194
imp 4195 89
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
all 4200
imp 4201 89
all 4202
all 4203
spec 715 17 1090
spec 4204 5 4205
spec 4182 112 4206
spec 4168 1 4207
imp 1936 3280
imp 4209 1940
imp 4210 89
imp 4211 89
imp 3015 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
imp 271 4217
imp 2176 4218
all 4219
all 4220
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
= 1 1738
= 5 1676
imp 4228 4229
imp 4228 89
imp 4231 104
imp 4232 89
imp 4230 4233
imp 4234 89
imp 4235 89
imp 3123 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
imp 271 4241
imp 2201 4242
all 4243
all 4244
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
all 4249
imp 4250 89
imp 1507 4217
imp 2176 4252
all 4253
all 4254
imp 4255 89
all 4256
imp 4257 89
spec 4249 5 1090
spec 4256 1 1090
* 561 1773
s 4261
= 7 4262
imp 4263 89
all 4264
imp 4265 89
* 1 4262
+ 4267 5
= 2508 4268
imp 4269 89
all 4270
imp 4271 89
imp 4272 89
imp 4266 4273
imp 4274 89
imp 4275 4212
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
imp 772 4280
imp 2037 4281
imp 732 4241
imp 2079 4283
all 4284
spec 4285 5 1090
spec 4282 1 4286
mp 1204 4287 1090
imp 732 1125
imp 2079 4289
all 4290
all 4291
imp 948 531
imp 2117 4293
all 4294
all 4295
imp 624 772
imp 2037 4297
imp 4296 4298
= 169 1738
imp 4300 89
all 4301
imp 4302 89
imp 2324 699
imp 4303 4304
all 4305
all 4306
imp 1125 732
imp 2079 4308
imp 4307 4309
all 4310
imp 2380 732
imp 514 4312
all 4313
all 4314
imp 531 948
imp 740 4316
imp 4315 4317
all 4318
all 4319
= 798 524
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
imp 521 4325
imp 4326 89
imp 2472 4327
imp 514 4328
all 4329
all 4330
imp 1154 2324
imp 740 4332
imp 4331 4333
all 4334
all 4335
all 4336
imp 3101 531
imp 514 4338
all 4339
all 4340
imp 747 2380
imp 740 4342
imp 4341 4343
all 4344
all 4345
all 4346
all 4347
= 3114 725
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
imp 722 4353
imp 4354 89
imp 4355 531
imp 514 4356
all 4357
all 4358
= 1773 524
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
imp 521 4364
imp 4365 89
imp 747 4366
imp 740 4367
imp 4359 4368
all 4369
all 4370
all 4371
all 4372
all 4373
spec 756 515 1090
spec 4374 371 4375
spec 4348 112 4376
spec 4337 17 4377
spec 4320 522 4378
spec 4311 5 4379
spec 4299 1 4380
mp 4292 4381 1090
mp 1204 4382 1090
mp 271 4383 1090
mp 531 4288 4384
intro 4385
spec 3595 522 3596
= 665 6
imp 4388 89
all 4389
imp 4390 89
imp 4391 121
spec 313 5 1090
spec 4392 522 4393
mp 2185 4394 1090
mp 2686 4387 4395
mp 2689 4396 1090
mp 1204 4386 4397
mp 4104 1090 4398
intro 4399
imp 1936 3273
imp 1938 2938
imp 4402 89
imp 4401 4403
imp 4404 89
imp 4405 89
imp 3101 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
subst 839 5 522 1090 3561
* 1791 1773
s 4413
= 7 4414
imp 4415 89
all 4416
imp 4417 89
* 1 4414
+ 4419 5
= 2508 4420
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
imp 4418 4425
imp 4426 89
imp 4427 4212
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
* 1701 112
s 4433
= 7 4434
imp 4435 89
all 4436
imp 4437 89
* 1 4434
+ 4439 5
= 127 4440
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
imp 4438 4445
imp 4446 89
= 1329 4434
imp 4448 89
all 4449
imp 4450 89
+ 4439 371
= 127 4452
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
imp 4451 4457
imp 4458 89
* 1756 127
s 4460
= 2026 4461
imp 4462 89
all 4463
imp 4464 89
* 1 4461
+ 4466 515
= 371 4467
imp 4468 89
all 4469
imp 4470 89
imp 4471 89
imp 4465 4472
imp 4473 89
= 7 4461
imp 4475 89
all 4476
imp 4477 89
+ 4466 5
= 371 4479
imp 4480 89
all 4481
imp 4482 89
imp 4483 89
imp 4478 4484
imp 4485 89
imp 4486 3300
imp 4474 4487
* 1791 371
s 4489
= 169 4490
imp 4491 89
all 4492
imp 4493 89
* 1 4490
+ 4495 17
= 515 4496
imp 4497 89
all 4498
imp 4499 89
imp 4500 89
imp 4494 4501
imp 4502 89
= 7 4490
imp 4504 89
all 4505
imp 4506 89
+ 4495 5
= 515 4508
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
imp 4507 4513
imp 4514 89
imp 4515 104
imp 4503 4516
all 4517
= 169 957
imp 4519 89
all 4520
imp 4521 89
+ 962 17
= 522 4523
imp 4524 89
all 4525
imp 4526 89
imp 4527 89
imp 4522 4528
imp 4529 89
imp 970 104
imp 4530 4531
all 4532
all 4533
= 690 465
imp 4535 89
all 4536
imp 4537 89
imp 4538 89
imp 463 4539
imp 4540 89
imp 1147 104
imp 4541 4542
all 4543
all 4544
all 4545
spec 630 112 1090
spec 4546 17 4547
spec 4534 522 4548
spec 4518 127 4549
spec 4488 1 4550
mp 4459 4551 1090
= 169 428
imp 4553 89
all 4554
imp 4555 89
* 1 428
+ 4557 17
= 371 4558
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
imp 4556 4563
imp 4564 89
subst 4565 5 522 1090 1090
mp 4447 4552 4566
subst 4432 127 1 4567 1090
subst 4411 522 5 4412 4568
mp 4104 1090 4569
intro 4570
mp 2689 4400 4571
intro 4572
dne 4573
intro 4574
intro 4575
gen 4576
gen 4577
mp 4108 4260 4578
intro 4579
mp 4258 4259 4580
intro 4581
intro 4582
mp 4133 1090 1090
intro 4584
intro 4585
mp 4135 1090 4586
intro 4587
dne 4588
mp 4133 4583 4589
intro 4590
mp 4129 1090 1090
intro 4592
intro 4593
mp 4135 1090 4594
intro 4595
dne 4596
mp 4129 4591 4597
intro 4598
mp 4136 4599 1090
mp 4251 1090 4600
intro 4601
gen 4602
mp 4138 1090 4603
intro 4604
dne 4605
mp 4227 1090 4606
intro 4607
gen 4608
mp 4141 4208 4609
intro 4610
dne 4611
mp 4114 1090 4612
intro 4613
gen 4614
mp 4084 4095 4615
intro 4616
dne 4617
mp 4077 1090 4618
intro 4619
gen 4620
mp 827 1090 4621
intro 4622
dne 4623
mp 4054 1090 4624
intro 4625
gen 4626
mp 830 4045 4627
intro 4628
dne 4629
intro 4630
intro 4631
gen 4632
mp 3937 4031 4633
gen 4634
gen 4635
gen 4636
gen 4637
mp 837 3919 4638
intro 4639
all 1368
all 1242
imp 4642 89
= 798 264
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
imp 253 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
all 4653
spec 281 515 1090
spec 4654 371 4655
spec 4643 5 4656
= 169 387
imp 4658 89
all 4659
imp 4660 89
+ 1634 17
= 515 4662
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
imp 4661 4667
imp 4668 89
* 561 515
s 4670
= 169 4671
imp 4672 89
all 4673
imp 4674 89
* 1 4671
+ 4676 17
= 522 4677
imp 4678 89
all 4679
imp 4680 89
imp 4681 89
imp 4675 4682
imp 4683 89
= 7 4671
imp 4685 89
all 4686
imp 4687 89
+ 4676 5
= 522 4689
imp 4690 89
all 4691
imp 4692 89
imp 4693 89
imp 4688 4694
imp 4695 89
imp 4696 104
imp 4684 4697
* 563 522
s 4699
= 169 4700
imp 4701 89
all 4702
imp 4703 89
* 1 4700
+ 4705 17
= 690 4706
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
imp 4704 4711
imp 4712 89
= 7 4700
imp 4714 89
all 4715
imp 4716 89
+ 4705 5
= 690 4718
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
imp 4717 4723
imp 4724 89
imp 4725 104
imp 4713 4726
all 4727
imp 1912 104
imp 2959 4729
all 4730
all 4731
= 798 465
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
imp 463 4737
imp 4738 89
= 798 617
imp 4740 89
all 4741
imp 4742 89
imp 4743 89
imp 616 4744
imp 4745 89
imp 4746 104
imp 4739 4747
all 4748
all 4749
all 4750
spec 630 371 1090
spec 4751 127 4752
spec 4732 17 4753
spec 4728 1 4754
spec 4698 5 4755
= 562 371
imp 4757 89
all 4758
imp 4759 89
imp 1241 4696
imp 4760 4761
imp 948 699
imp 683 4763
all 4764
spec 4765 17 1090
spec 4762 1 4766
mp 1261 4767 1090
mp 772 4768 1090
mp 1642 4756 4769
mp 4669 4770 1090
subst 1241 1 5 4771 1090
mp 3843 1090 4772
intro 4773
gen 4774
mp 4641 4657 4775
intro 4776
dne 4777
intro 4778
intro 4779
intro 4780
gen 4781
gen 4782
gen 4783
gen 4784
gen 4785
gen 4786
gen 4787
mp 757 4640 4788
intro 4789
imp 370 329
imp 290 4791
all 4792
+ 371 17
+ 4794 1
= 4795 5
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
imp 4793 4800
imp 4801 89
imp 4802 89
imp 290 4803
imp 4804 89
imp 4805 89
all 4806
+ 515 112
+ 4808 1
= 4809 5
imp 4810 89
all 4811
imp 4812 89
imp 4813 89
imp 332 4814
imp 4815 89
imp 4816 89
imp 290 4817
imp 4818 89
imp 4819 89
all 4820
imp 4821 89
spec 342 113 1090
spec 4822 5 4823
* 563 5
s 4825
= 562 4826
imp 4827 89
all 4828
imp 4829 89
* 1 4826
+ 4831 127
= 17 4832
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
imp 4830 4837
imp 4838 89
imp 1179 4169
all 4840
all 4841
imp 4842 89
imp 4839 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
imp 699 650
imp 683 4852
all 4853
all 4854
imp 4855 89
all 4856
imp 2640 329
imp 290 4858
all 4859
= 2050 5
imp 4861 89
all 4862
imp 4863 89
imp 732 650
imp 1179 4865
all 4866
all 4867
imp 4868 89
all 4869
imp 4870 89
imp 4864 4871
imp 4860 4872
imp 290 4873
imp 948 650
imp 514 4875
all 4876
all 4877
imp 4878 89
all 4879
imp 4880 89
imp 2059 4881
imp 332 4882
imp 290 4883
all 4884
= 2123 5
imp 4886 89
all 4887
imp 4888 89
= 1676 524
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
imp 521 4894
imp 4895 89
imp 4896 650
imp 514 4897
all 4898
all 4899
imp 4900 89
all 4901
imp 4902 89
imp 4889 4903
imp 332 4904
imp 290 4905
all 4906
all 4907
spec 663 127 1090
spec 4908 112 4909
spec 4885 17 4910
spec 4874 1 4911
mp 290 4912 1090
mp 4793 4913 1090
= 2645 4794
imp 4915 89
all 4916
imp 4917 89
= 2050 4808
imp 4919 89
all 4920
imp 4921 89
imp 4813 4864
imp 4922 4923
= 2055 17
imp 4925 89
all 4926
imp 4927 89
imp 108 2059
imp 4928 4929
all 4930
+ 127 5
spec 125 127 1090
spec 4931 4932 4933
spec 4924 1 4934
= 4932 4932
spec 4916 5 1090
refl 4932
law 4938
mp 4936 4937 4939
intro 4940
mp 4918 4935 4941
mp 4799 4942 1090
mp 2715 4914 4943
= 1329 4116
imp 4945 89
all 4946
imp 4947 89
+ 4121 371
= 17 4949
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
imp 4948 4954
imp 4955 89
imp 948 271
imp 1204 4957
all 4958
all 4959
imp 4960 89
imp 4956 4961
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
* 563 112
s 4970
= 562 4971
imp 4972 89
all 4973
imp 4974 89
* 1 4971
+ 4976 127
= 5 4977
imp 4978 89
all 4979
imp 4980 89
imp 4981 89
imp 4975 4982
imp 4983 89
= 127 1118
imp 4985 89
all 4986
imp 4987 89
imp 4988 89
imp 1116 4989
imp 4990 89
= 112 1118
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
imp 1116 4996
imp 4997 89
imp 4991 4998
imp 1179 4999
all 5000
all 5001
imp 5002 89
imp 4984 5003
imp 5004 89
imp 5005 89
all 5006
imp 2640 419
imp 290 5008
all 5009
= 8 515
imp 5011 89
all 5012
imp 5013 89
imp 5014 500
imp 290 5015
all 5016
= 169 2155
imp 5018 89
all 5019
imp 5020 89
+ 2160 17
= 5 5022
imp 5023 89
all 5024
imp 5025 89
imp 5026 89
imp 5021 5027
imp 5028 89
= 371 524
imp 5030 89
all 5031
imp 5032 89
imp 5033 89
imp 521 5034
imp 5035 89
imp 5036 538
imp 1204 5037
all 5038
all 5039
imp 5040 89
imp 5029 5041
imp 5042 89
imp 5043 89
all 5044
imp 5045 89
imp 325 5046
imp 5017 5047
imp 496 5048
imp 325 375
imp 290 5050
all 5051
= 5 4662
imp 5053 89
all 5054
imp 5055 89
imp 5056 89
imp 4661 5057
imp 5058 89
= 515 692
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
imp 689 5064
imp 5065 89
= 112 692
imp 5067 89
all 5068
imp 5069 89
imp 5070 89
imp 689 5071
imp 5072 89
imp 5066 5073
imp 514 5074
all 5075
all 5076
imp 5077 89
imp 5059 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
imp 370 5083
imp 5052 5084
imp 366 5085
all 5086
spec 554 1 1090
spec 553 5 5088
spec 5087 112 5089
spec 5049 17 5090
mp 286 5091 1090
mp 5010 5092 1090
= 4809 17
imp 5094 89
all 5095
imp 5096 89
= 113 4808
imp 5098 89
all 5099
imp 5100 89
+ 522 127
= 128 5102
imp 5103 89
all 5104
imp 5105 89
+ 5102 1
= 5107 5
imp 5108 89
all 5109
imp 5110 89
imp 5111 635
imp 5106 5112
= 2645 17
imp 5114 89
all 5115
imp 5116 89
imp 108 2715
imp 5117 5118
all 5119
spec 125 17 1090
spec 5120 4794 5121
spec 5113 5 5122
+ 17 371
= 5124 4794
spec 5099 371 1090
+ 1 112
= 113 5127
spec 15 17 1090
spec 5128 371 5129
mp 5125 5126 5130
intro 5131
mp 5101 5123 5132
mp 5097 5133 1090
mp 117 5093 5134
= 2026 4143
imp 5136 89
all 5137
imp 5138 89
+ 4148 515
= 17 5140
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
imp 5139 5145
imp 5146 89
imp 2324 271
imp 2041 5148
all 5149
all 5150
imp 5151 89
imp 5147 5152
imp 5153 89
imp 5154 89
all 5155
imp 5156 89
imp 5157 89
all 5158
imp 5159 89
spec 5158 1 1090
imp 732 4998
imp 1179 5162
all 5163
all 5164
imp 5165 89
imp 4984 5166
imp 5167 89
spec 4964 17 1090
mp 4984 1090 1090
= 665 690
imp 5171 89
all 5172
imp 5173 89
= 371 963
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
imp 961 5179
imp 5180 89
= 127 963
imp 5182 89
all 5183
imp 5184 89
imp 5185 89
imp 961 5186
imp 5187 89
imp 5181 5188
imp 5174 5189
= 371 692
imp 5191 89
all 5192
imp 5193 89
imp 5194 89
imp 689 5195
imp 5196 89
imp 5066 5197
imp 2041 5198
all 5199
spec 5200 5 1090
spec 5190 1 5201
mp 1179 5202 1090
imp 807 5181
imp 5174 5204
imp 2324 5066
imp 2041 5206
all 5207
spec 5208 5 1090
spec 5205 1 5209
mp 1179 5210 1090
mp 732 5211 1090
mp 4991 5203 5212
intro 5213
intro 5214
gen 5215
gen 5216
mp 5165 5170 5217
intro 5218
mp 5168 5169 5219
intro 5220
mp 4966 5161 5221
intro 5222
intro 5223
mp 5002 1090 1090
intro 5225
intro 5226
mp 5004 1090 5227
intro 5228
dne 5229
mp 5002 5224 5230
intro 5231
intro 5170
intro 5233
mp 5004 1090 5234
intro 5235
dne 5236
mp 4984 5232 5237
intro 5238
mp 5005 5239 1090
mp 5160 1090 5240
intro 5241
gen 5242
mp 5007 5135 5243
intro 5244
dne 5245
mp 4969 1090 5246
intro 5247
gen 5248
mp 4857 4944 5249
intro 5250
dne 5251
intro 5252
mp 4799 1090 1090
intro 5254
intro 5255
mp 4801 1090 5256
intro 5257
dne 5258
mp 4799 5253 5259
intro 5260
mp 4793 1090 1090
intro 5262
intro 5263
mp 4801 1090 5264
intro 5265
dne 5266
mp 4793 5261 5267
intro 5268
mp 4802 1090 1090
intro 5270
intro 5271
mp 4804 1090 5272
intro 5273
dne 5274
mp 4802 5269 5275
intro 5276
mp 290 1090 1090
intro 5278
intro 5279
mp 4804 1090 5280
intro 5281
dne 5282
mp 290 5277 5283
intro 5284
mp 4805 5285 1090
mp 4851 1090 5286
intro 5287
gen 5288
mp 4807 4824 5289
intro 5290
dne 5291
gen 5292
gen 5293
gen 5294
gen 5295
mp 716 4790 5296
intro 5297
imp 699 4998
imp 1112 5299
all 5300
all 5301
imp 5302 89
all 5303
imp 5304 89
imp 325 5305
all 5306
= 25 17
imp 5308 89
all 5309
imp 5310 89
spec 5306 5 1090
spec 92 5 1090
mp 5311 5312 5313
intro 5314
imp 1629 5299
all 5316
all 5317
imp 5318 89
all 5319
imp 5320 89
imp 426 5321
imp 5306 5322
all 5323
imp 1522 651
all 5325
all 5326
imp 5327 89
all 5328
imp 5329 89
imp 4003 5330
ind 5306
imp 1125 3966
imp 1522 5333
all 5334
all 5335
spec 5328 0 1090
mp 5336 5337 4025
intro 5338
intro 5339
mp 5331 5332 5340
mp 325 1090 1090
imp 732 538
imp 916 5343
all 5344
all 5345
imp 5346 89
all 5347
imp 5348 89
all 1294
spec 3762 5 3775
imp 948 5073
imp 933 5352
all 5353
all 5354
imp 5355 89
all 5356
imp 5357 89
* 561 371
s 5359
= 169 5360
imp 5361 89
all 5362
imp 5363 89
* 1 5360
+ 5365 17
= 5 5366
imp 5367 89
all 5368
imp 5369 89
imp 5370 89
imp 5364 5371
imp 5372 89
imp 5197 5073
imp 683 5374
all 5375
all 5376
imp 5377 89
imp 5373 5378
imp 5379 89
imp 5380 89
all 5381
= 59 515
imp 5383 89
all 5384
imp 5385 89
imp 2640 5386
imp 290 5387
all 5388
* 563 515
s 5390
= 169 5391
imp 5392 89
all 5393
imp 5394 89
* 1 5391
+ 5396 17
= 5 5397
imp 5398 89
all 5399
imp 5400 89
imp 5401 89
imp 5395 5402
imp 5403 89
= 515 725
imp 5405 89
all 5406
imp 5407 89
imp 5408 89
imp 722 5409
imp 5410 89
= 112 725
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
imp 722 5416
imp 5417 89
imp 5411 5418
imp 1179 5419
all 5420
all 5421
imp 5422 89
imp 5404 5423
imp 5424 89
imp 5425 89
all 5426
imp 5427 89
imp 2640 5428
imp 5389 5429
imp 1530 5430
= 223 515
imp 5432 89
all 5433
imp 5434 89
= 59 522
imp 5436 89
all 5437
imp 5438 89
imp 325 5439
imp 290 5440
all 5441
= 5 3836
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
imp 3835 5447
imp 5448 89
= 522 941
imp 5450 89
all 5451
imp 5452 89
imp 5453 89
imp 939 5454
imp 5455 89
= 112 941
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
imp 939 5461
imp 5462 89
imp 5456 5463
imp 514 5464
all 5465
all 5466
imp 5467 89
imp 5449 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
imp 5014 5473
imp 5442 5474
imp 5435 5475
all 5476
imp 2394 538
imp 514 5478
all 5479
all 5480
imp 5481 89
imp 510 5482
imp 5483 89
imp 5484 89
all 5485
imp 5486 89
imp 325 5487
imp 503 5488
imp 496 5489
all 5490
all 5491
spec 554 5 1090
spec 5492 112 5493
spec 5477 17 5494
spec 5431 1 5495
mp 366 5496 1090
= 8 522
imp 5498 89
all 5499
imp 5500 89
imp 5501 5386
imp 290 5502
spec 5503 1 1090
mp 290 5504 1090
= 128 515
imp 5506 89
all 5507
imp 5508 89
= 25 371
imp 5510 89
all 5511
imp 5512 89
imp 2715 108
imp 5513 5514
spec 125 1 1090
spec 124 112 5516
spec 5515 371 5517
mp 370 5518 1090
mp 5509 5519 1090
mp 5014 5505 5520
intro 5521
intro 5522
gen 5523
mp 378 5497 5524
= 2055 127
imp 5526 89
all 5527
imp 5528 89
imp 4889 108
imp 2686 5530
spec 124 515 5516
spec 5531 112 5532
= 8 690
imp 5534 89
all 5535
imp 5536 89
imp 1280 5537
= 8 723
imp 5539 89
all 5540
imp 5541 89
imp 732 5542
all 5543
= 8 798
imp 5545 89
all 5546
imp 5547 89
imp 4650 5548
all 5549
all 5550
spec 559 515 1090
spec 5551 371 5552
spec 5544 17 5553
spec 5538 1 5554
mp 970 5555 1090
mp 5501 5533 5556
mp 5529 5557 1090
mp 370 5525 5558
imp 2324 5418
imp 4058 5560
all 5561
all 5562
imp 5563 89
all 5564
imp 5565 89
spec 5564 1 1090
= 515 1905
imp 5568 89
all 5569
imp 5570 89
imp 5571 89
imp 1903 5572
imp 5573 89
= 127 1905
imp 5575 89
all 5576
imp 5577 89
imp 5578 89
imp 1903 5579
imp 5580 89
imp 5574 5581
imp 1175 5582
= 371 941
imp 5584 89
all 5585
imp 5586 89
imp 5587 89
imp 939 5588
imp 5589 89
imp 5456 5590
imp 1204 5591
all 5592
spec 5593 5 1090
spec 5583 1 5594
mp 683 5595 1090
imp 1974 5574
imp 1175 5597
imp 2380 5456
imp 1204 5599
all 5600
spec 5601 5 1090
spec 5598 1 5602
mp 683 5603 1090
mp 948 5604 1090
mp 5197 5596 5605
intro 5606
spec 3595 371 3596
spec 4392 371 4393
mp 933 5609 1090
mp 2653 5608 5610
mp 2655 5611 1090
mp 683 5607 5612
mp 5073 1090 5613
intro 5614
* 6 690
s 5616
= 169 5617
imp 5618 89
all 5619
imp 5620 89
* 1 5617
+ 5622 17
= 127 5623
imp 5624 89
all 5625
imp 5626 89
imp 5627 89
imp 5621 5628
imp 5629 89
subst 839 5 371 1090 3561
= 7 2720
imp 5632 89
all 5633
imp 5634 89
+ 2725 5
= 798 5636
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
imp 5635 5641
imp 5642 89
* 1650 690
s 5644
= 7 5645
imp 5646 89
all 5647
imp 5648 89
* 1 5645
+ 5650 5
= 127 5651
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
imp 5649 5656
imp 5657 89
= 1329 2743
imp 5659 89
all 5660
imp 5661 89
+ 2748 371
= 1676 5663
imp 5664 89
all 5665
imp 5666 89
imp 5667 89
imp 5662 5668
imp 5669 89
imp 2756 3374
imp 5670 5671
= 169 3307
imp 5673 89
all 5674
imp 5675 89
+ 3312 17
= 1738 5677
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
imp 5676 5682
imp 5683 89
= 7 3307
imp 5685 89
all 5686
imp 5687 89
+ 3312 5
= 1738 5689
imp 5690 89
all 5691
imp 5692 89
imp 5693 89
imp 5688 5694
imp 5695 89
imp 5696 104
imp 5684 5697
all 5698
= 169 2444
imp 5700 89
all 5701
imp 5702 89
+ 2449 17
= 1773 5704
imp 5705 89
all 5706
imp 5707 89
imp 5708 89
imp 5703 5709
imp 5710 89
imp 2457 104
imp 5711 5712
all 5713
all 5714
= 2508 465
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
imp 463 5720
imp 5721 89
= 2508 617
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
imp 616 5727
imp 5728 89
imp 5729 104
imp 5722 5730
all 5731
all 5732
all 5733
spec 630 723 1090
spec 5734 690 5735
spec 5715 371 5736
spec 5699 112 5737
spec 5672 1 5738
mp 2733 5739 1090
mp 5643 5740 1090
subst 5658 112 1 5741 1090
intro 5742
* 6 798
s 5744
= 169 5745
imp 5746 89
all 5747
imp 5748 89
* 1 5745
+ 5750 17
= 1676 5751
imp 5752 89
all 5753
imp 5754 89
imp 5755 89
imp 5749 5756
imp 5757 89
refl 371
law 5759
subst 2616 371 5 5631 5760
subst 5758 5 371 5761 1090
mp 5643 5743 5762
subst 5630 371 5 5631 5763
mp 5073 1090 5764
intro 5765
mp 2655 5615 5766
intro 5767
dne 5768
intro 5769
intro 5770
gen 5771
gen 5772
mp 5355 5567 5773
intro 5774
intro 5775
mp 5377 1090 1090
intro 5777
intro 5778
mp 5379 1090 5779
intro 5780
dne 5781
mp 5377 5776 5782
intro 5783
mp 5373 1090 1090
intro 5785
intro 5786
mp 5379 1090 5787
intro 5788
dne 5789
mp 5373 5784 5790
intro 5791
mp 5380 5792 1090
mp 5566 1090 5793
intro 5794
gen 5795
mp 5382 5559 5796
intro 5797
dne 5798
mp 5358 1090 5799
intro 5800
gen 5801
mp 5350 5351 5802
intro 5803
dne 5804
mp 5349 1090 5805
intro 5806
gen 5807
mp 5304 5342 5808
intro 5809
dne 5810
intro 5811
imp 186 108
imp 4037 5813
spec 124 193 5516
spec 5814 17 5815
spec 102 1 1090
mp 102 5816 5817
mp 426 5818 1090
mp 325 5812 5819
intro 5820
intro 5821
gen 5822
mp 5324 5341 5823
mp 5307 5315 5824
intro 5825
intro 5826
intro 5827
gen 5828
gen 5829
gen 5830
gen 5831
mp 664 5298 5832
intro 5833
+ 473 5
= 5835 371
imp 5836 89
all 5837
imp 5838 89
imp 5839 89
imp 616 5840
imp 5841 89
+ 473 17
= 5843 371
imp 5844 89
all 5845
imp 5846 89
imp 5847 89
imp 463 5848
imp 5849 89
= 665 5360
imp 5851 89
all 5852
imp 5853 89
* 5360 1
+ 5855 112
= 5856 515
imp 5857 89
all 5858
imp 5859 89
imp 5860 89
imp 5854 5861
imp 5862 89
= 7 5360
imp 5864 89
all 5865
imp 5866 89
+ 5855 5
= 5868 515
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
imp 5867 5873
imp 5874 89
imp 5875 2938
imp 5863 5876
* 5391 1
+ 5878 17
= 5879 522
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
imp 5395 5884
imp 5885 89
= 7 5391
imp 5887 89
all 5888
imp 5889 89
+ 5878 5
= 5891 522
imp 5892 89
all 5893
imp 5894 89
imp 5895 89
imp 5890 5896
imp 5897 89
imp 5898 104
imp 5886 5899
all 5900
= 587 690
imp 5902 89
all 5903
imp 5904 89
imp 5905 89
imp 586 5906
imp 5907 89
= 235 690
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
imp 233 5913
imp 5914 89
imp 5915 104
imp 5908 5916
all 5917
all 5918
spec 606 127 1090
spec 5919 248 5920
spec 5901 5 5921
spec 5877 1 5922
+ 5365 5
= 515 5924
imp 5925 89
all 5926
imp 5927 89
imp 5928 89
imp 5867 5929
imp 5930 89
imp 5931 5875
* 517 1
+ 5933 5
= 5934 522
imp 5935 89
all 5936
imp 5937 89
imp 5938 89
imp 521 5939
imp 5940 89
imp 531 5941
all 5942
= 690 264
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
imp 253 5948
imp 5949 89
= 255 690
imp 5951 89
all 5952
imp 5953 89
imp 5954 89
imp 253 5955
imp 5956 89
imp 5950 5957
all 5958
all 5959
spec 611 127 1090
spec 5960 112 5961
spec 5943 17 5962
spec 5932 5 5963
mp 472 5964 1090
mp 5850 5923 5965
spec 5932 1 5963
mp 624 5967 1090
mp 5842 5966 5968
intro 5969
intro 5970
gen 5971
gen 5972
gen 5973
gen 5974
gen 5975
mp 631 5834 5976
intro 5977
mp 253 1090 1090
intro 5979
intro 5980
mp 270 1090 5981
intro 5982
dne 5983
mp 253 1090 5984
mp 268 1090 1090
intro 5986
intro 5987
mp 270 1090 5988
intro 5989
dne 5990
spec 5845 1 1090
* 431 5
+ 5993 17
= 5994 1
refl 127
law 5996
subst 773 127 264 1090 5997
= 5994 42
= 473 464
spec 66 249 1090
spec 6000 1 6001
refl 255
law 6003
subst 5999 254 263 6002 6004
subst 5995 264 127 5998 6005
mp 256 5992 6006
intro 6007
mp 5847 1090 6008
intro 6009
gen 6010
mp 267 5991 6011
intro 6012
dne 6013
mp 259 5985 6014
intro 6015
intro 6016
gen 6017
gen 6018
gen 6019
gen 6020
mp 612 5978 6021
intro 6022
imp 573 89
all 6024
+ 568 17
= 569 6026
+ 1 127
= 6028 5127
imp 6029 838
+ 1 371
= 6031 13
imp 6032 3416
all 6033
spec 46 112 1090
spec 6034 17 6035
spec 6030 568 6036
* 563 17
+ 6038 127
= 6039 1
= 515 1
* 563 1
+ 6042 112
+ 6038 112
= 6043 6044
imp 325 2938
imp 121 6046
spec 214 5 1090
spec 6047 1 6048
= 562 925
imp 6050 89
all 6051
imp 6052 89
+ 4825 112
= 6054 515
+ 6042 127
= 6056 515
imp 6057 204
imp 6055 6058
imp 6053 6059
= 1329 1650
imp 6061 89
all 6062
imp 6063 89
+ 4115 127
= 6065 522
* 925 1
+ 6067 371
= 6068 522
imp 6069 204
imp 6066 6070
imp 6064 6071
all 6072
= 2026 1701
imp 6074 89
all 6075
imp 6076 89
+ 4142 371
= 6078 690
* 1650 1
+ 6080 17
= 6081 690
imp 6082 204
imp 6079 6083
imp 6077 6084
all 6085
all 6086
= 562 1756
imp 6088 89
all 6089
imp 6090 89
* 1701 5
+ 6092 112
= 6093 723
* 1701 1
+ 6095 17
= 6096 723
imp 6097 204
imp 6094 6098
imp 6091 6099
all 6100
all 6101
all 6102
= 569 798
= 572 798
imp 6105 204
imp 6104 6106
imp 567 6107
all 6108
all 6109
all 6110
all 6111
spec 581 371 1090
spec 6112 127 6113
spec 6103 17 6114
spec 6087 112 6115
spec 6073 1 6116
spec 6060 5 6117
mp 1713 6118 1090
mp 573 6119 1090
mp 570 6120 1090
mp 108 6049 6121
= 6039 515
= 6043 515
imp 6124 325
imp 6123 6125
imp 2025 6126
+ 4115 371
= 6128 522
+ 6067 127
= 6130 522
imp 6131 204
imp 6129 6132
imp 2030 6133
all 6134
= 2060 1701
imp 6136 89
all 6137
imp 6138 89
+ 4142 515
= 6140 690
imp 6141 6083
imp 6139 6142
all 6143
all 6144
spec 6103 112 6114
spec 6145 17 6146
spec 6135 5 6147
spec 6127 1 6148
mp 567 6149 1090
mp 570 6150 1090
mp 573 6151 1090
mp 204 6122 6152
subst 839 5 1 6153 3561
subst 842 1 5 6154 3523
refl 6026
law 6156
subst 6045 5 1 6155 6157
= 1 6054
refl 572
law 6160
subst 6159 572 371 1090 6161
subst 6041 572 6026 6158 6162
subst 6040 371 6026 6163 1090
mp 6027 6037 6164
mp 2921 1090 6165
intro 6166
gen 6167
mp 6025 1090 6168
intro 6169
dne 6170
mp 37 1090 6171
intro 6172
gen 6173
mp 590 1090 6174
intro 6175
dne 6176
intro 6177
mp 598 1090 1090
intro 6179
intro 6180
mp 600 1090 6181
intro 6182
dne 6183
mp 598 6178 6184
intro 6185
mp 233 1090 1090
intro 6187
intro 6188
mp 600 1090 6189
intro 6190
dne 6191
mp 233 6186 6192
intro 6193
mp 601 6194 1090
intro 6195
mp 591 1090 1090
intro 6197
intro 6198
mp 593 1090 6199
intro 6200
dne 6201
mp 591 6196 6202
intro 6203
mp 586 1090 1090
intro 6205
intro 6206
mp 593 1090 6207
intro 6208
dne 6209
mp 586 6204 6210
intro 6211
mp 594 6212 1090
intro 6213
intro 6214
gen 6215
gen 6216
gen 6217
gen 6218
mp 607 6023 6219
intro 6220
s 6039
+ 6222 1
= 6223 6039
imp 6224 89
all 6225
imp 6226 89
spec 181 569 1090
+ 6054 1
= 6229 6039
imp 6230 89
all 6231
imp 6232 89
= 6223 6054
imp 6234 89
all 6235
imp 6236 89
* 925 112
+ 6238 371
s 6239
+ 6240 1
* 925 17
+ 6242 127
= 6241 6243
imp 6244 89
all 6245
imp 6246 89
+ 6243 1
= 6248 5
imp 6249 89
all 6250
imp 6251 89
= 6241 5
imp 6253 89
all 6254
imp 6255 89
imp 6252 6256
imp 6247 6257
* 1650 127
+ 6259 515
s 6260
+ 6261 1
= 6262 17
imp 6263 89
all 6264
imp 6265 89
= 6262 5
imp 6267 89
all 6268
imp 6269 89
imp 108 6270
imp 6266 6271
all 6272
s 569
spec 125 6274 1090
spec 6273 572 6275
spec 6258 569 6276
+ 6038 563
+ 6278 1
= 6279 6054
imp 6280 89
all 6281
imp 6282 89
= 6223 6278
imp 6284 89
all 6285
imp 6286 89
+ 6238 925
= 6241 6288
imp 6289 89
all 6290
imp 6291 89
+ 6288 1
= 6293 5
imp 6294 89
all 6295
imp 6296 89
imp 6297 6256
imp 6292 6298
+ 568 561
spec 6273 6300 6275
spec 6299 572 6301
+ 6038 561
+ 6303 1
= 6304 6278
imp 6305 89
all 6306
imp 6307 89
= 6223 6303
imp 6309 89
all 6310
imp 6311 89
+ 6238 563
= 6241 6313
imp 6314 89
all 6315
imp 6316 89
+ 6313 1
= 6318 5
imp 6319 89
all 6320
imp 6321 89
imp 6322 6256
imp 6317 6323
+ 568 229
spec 6273 6325 6275
spec 6324 6300 6326
= 6274 6325
= 6222 1
imp 6329 6256
spec 110 6274 1090
spec 6330 6325 6331
= 1 6303
addS 568 112
law 6334
refl 6325
law 6336
subst 6333 6325 6274 6335 6337
mp 6328 6332 6338
mp 6312 6327 6339
+ 6038 1
= 6341 6038
imp 6342 89
all 6343
imp 6344 89
+ 6238 1
= 6346 6238
imp 6347 89
all 6348
imp 6349 89
+ 6238 5
= 6318 6351
imp 6352 89
all 6353
imp 6354 89
imp 2796 6355
imp 6350 6356
+ 6259 1
= 6358 6259
imp 6359 89
all 6360
imp 6361 89
+ 6259 17
+ 6363 1
+ 6259 5
= 6364 6365
imp 6366 89
all 6367
imp 6368 89
imp 108 6369
imp 6362 6370
all 6371
* 1701 371
+ 6373 1
= 6374 112
imp 6375 89
all 6376
imp 6377 89
+ 6373 17
+ 6379 1
= 6380 135
imp 6381 89
all 6382
imp 6383 89
imp 108 6384
imp 6378 6385
all 6386
all 6387
spec 144 568 1090
spec 6388 568 6389
spec 6372 229 6390
spec 6357 561 6391
spec 92 568 1090
mp 6345 6392 6393
mp 567 6394 1090
mp 6308 6340 6395
mp 6287 6302 6396
+ 4825 1
= 6398 6054
imp 6399 89
all 6400
imp 6401 89
= 6279 4825
imp 6403 89
all 6404
imp 6405 89
= 6293 6242
imp 6407 89
all 6408
imp 6409 89
+ 6242 1
= 6411 5
imp 6412 89
all 6413
imp 6414 89
imp 6415 6297
imp 6410 6416
+ 6259 1650
+ 6418 1
= 6419 17
imp 6420 89
all 6421
imp 6422 89
= 6419 5
imp 6424 89
all 6425
imp 6426 89
imp 108 6427
imp 6423 6428
all 6429
spec 125 6300 1090
spec 6430 571 6431
spec 6417 572 6432
* 563 168
+ 6434 1
= 6435 4825
imp 6436 89
all 6437
imp 6438 89
= 6279 6434
imp 6440 89
all 6441
imp 6442 89
* 925 229
= 6293 6444
imp 6445 89
all 6446
imp 6447 89
+ 6444 1
= 6449 5
imp 6450 89
all 6451
imp 6452 89
imp 6453 6297
imp 6448 6454
* 561 6
spec 6430 6456 6431
spec 6455 571 6457
= 6300 6456
= 6278 1
imp 6460 6297
spec 110 6300 1090
spec 6461 6456 6462
= 1 6434
mulS 561 5
law 6465
refl 6456
law 6467
subst 6464 6456 6300 6466 6468
mp 6459 6463 6469
mp 6443 6458 6470
= 1329 563
imp 6472 89
all 6473
imp 6474 89
= 6449 4115
imp 6476 89
all 6477
imp 6478 89
imp 1101 6479
imp 2737 6480
* 1650 17
+ 6482 1
= 6483 4142
imp 6484 89
all 6485
imp 6486 89
imp 108 6487
imp 2741 6488
all 6489
= 3333 112
imp 6491 89
all 6492
imp 6493 89
* 1701 17
+ 6495 1
= 6496 148
imp 6497 89
all 6498
imp 6499 89
imp 108 6500
imp 6494 6501
all 6502
all 6503
spec 157 561 1090
spec 6504 561 6505
spec 6490 6 6506
spec 6481 1 6507
spec 92 561 1090
mp 6475 6508 6509
mp 186 6510 1090
mp 6439 6471 6511
mp 6406 6433 6512
= 572 572
spec 6400 17 1090
mp 6514 6515 6161
intro 6516
mp 6402 6513 6517
mp 6283 6397 6518
mp 6237 6277 6519
= 572 569
= 6054 1
imp 6522 6252
spec 110 572 1090
spec 6523 569 6524
= 1 6039
refl 569
law 6527
subst 6526 569 371 1090 6528
subst 6522 371 569 6529 1090
mp 6521 6525 6530
mp 6233 6520 6531
mp 6227 6228 6532
intro 6533
imp 204 89
spec 221 1 1090
spec 220 5 6536
mp 6535 6537 1090
mp 186 6534 6538
intro 6539
dne 6540
intro 6541
intro 6542
intro 6543
gen 6544
gen 6545
gen 6546
gen 6547
gen 6548
gen 6549
mp 582 6221 6550
intro 6551
+ 5 263
= 6553 127
spec 5511 263 1090
* 5 431
+ 17 6556
= 6557 1
= 25 42
spec 15 5 1090
spec 6559 263 6560
subst 6558 264 127 5998 6561
mp 6554 6555 6562
intro 6563
mp 5513 1090 6564
intro 6565
gen 6566
mp 267 5991 6567
intro 6568
dne 6569
intro 6570
gen 6571
gen 6572
gen 6573
gen 6574
mp 560 6552 6575
intro 6576
* 6 371
s 6578
* 6579 1
* 5360 17
s 6581
= 6580 6582
imp 6583 89
all 6584
imp 6585 89
imp 879 6586
all 6587
imp 6588 89
all 6589
imp 204 375
imp 290 6591
all 6592
* 6 515
s 6594
* 6595 1
* 957 17
s 6597
= 6596 6598
imp 6599 89
all 6600
imp 6601 89
imp 426 6602
all 6603
imp 6604 89
all 6605
imp 6606 89
imp 6593 6607
imp 366 6608
spec 445 17 1090
spec 6609 5 6610
mp 496 6611 1090
mp 503 6612 1090
+ 5365 112
= 5 6614
imp 6615 89
all 6616
imp 6617 89
imp 6618 89
imp 5854 6619
imp 6620 89
imp 699 5073
imp 683 6622
all 6623
all 6624
imp 6625 89
imp 6621 6626
imp 6627 89
imp 6628 89
all 6629
imp 6630 89
s 5993
* 430 371
+ 6633 17
* 6632 6634
+ 371 6635
= 6636 465
imp 6637 89
all 6638
imp 6639 89
imp 6640 89
imp 463 6641
imp 6642 89
* 5391 112
s 6644
* 5390 522
+ 6646 127
* 6645 6647
+ 522 6648
= 6649 524
imp 6650 89
all 6651
imp 6652 89
imp 6653 89
imp 521 6654
imp 6655 89
imp 531 6656
imp 514 6657
all 6658
all 6659
imp 6660 89
imp 6643 6661
imp 6662 89
s 254
* 248 127
+ 6665 5
* 6664 6666
+ 127 6667
spec 6629 6668 1090
= 25 430
imp 6670 89
all 6671
imp 6672 89
imp 121 4391
spec 175 5 1090
spec 6674 248 6675
= 128 430
imp 6677 89
all 6678
imp 6679 89
= 113 371
imp 6681 89
all 6682
imp 6683 89
imp 2715 121
imp 6684 6685
= 128 17
imp 6687 89
all 6688
imp 6689 89
imp 108 635
imp 6690 6691
all 6692
spec 125 5 1090
spec 6693 112 6694
spec 6686 248 6695
mp 866 6696 1090
* 51 127
+ 6698 1
= 6699 430
imp 6700 89
all 6701
imp 6702 89
= 128 6698
imp 6704 89
all 6705
imp 6706 89
* 51 371
= 2645 6708
imp 6709 89
all 6710
imp 6711 89
+ 6708 1
= 6713 5
imp 6714 89
all 6715
imp 6716 89
imp 6717 2715
imp 6712 6718
= 2050 17
imp 6720 89
all 6721
imp 6722 89
imp 108 4864
imp 6723 6724
all 6725
spec 125 112 1090
spec 6726 1531 6727
spec 6719 248 6728
= 112 1531
imp 3374 2715
spec 110 112 1090
spec 6731 1531 6732
= 1 6698
spec 56 112 1090
refl 1531
law 6736
subst 6734 1531 112 6735 6737
mp 6730 6733 6738
mp 6707 6729 6739
= 128 127
imp 6741 89
all 6742
imp 6743 89
= 223 229
imp 6745 89
all 6746
imp 6747 89
= 223 561
imp 6749 89
all 6750
imp 6751 89
= 6713 568
imp 6753 89
all 6754
imp 6755 89
imp 2715 6756
imp 6752 6757
= 223 563
imp 6759 89
all 6760
imp 6761 89
+ 1484 1
= 6763 4825
imp 6764 89
all 6765
imp 6766 89
imp 108 6767
imp 6762 6768
all 6769
= 6763 148
imp 6771 89
all 6772
imp 6773 89
imp 108 6774
imp 496 6775
all 6776
all 6777
spec 157 51 1090
spec 6778 168 6779
spec 6770 112 6780
spec 6758 112 6781
spec 227 17 1090
mp 6748 6782 6783
spec 92 112 1090
mp 6744 6784 6785
mp 6703 6740 6786
mp 6680 6697 6787
mp 6673 6676 6788
mp 463 1090 6789
* 1 6666
+ 6791 127
* 6792 249
+ 6793 5
= 6668 6794
spec 6638 6792 1090
s 473
* 6797 6634
+ 371 6798
* 1 6634
+ 6800 371
* 6801 431
+ 6802 17
= 6799 6803
s 5855
* 5359 515
+ 6806 5
* 6805 6807
+ 515 6808
* 1 6807
+ 6810 515
* 6811 5360
+ 6812 5
= 6809 6813
all 6814
s 5878
* 5390 17
+ 6817 5
* 6816 6818
+ 17 6819
* 1 6818
+ 6821 17
* 6822 5391
+ 6823 5
= 6820 6824
all 6825
all 6826
spec 458 248 1090
spec 6827 127 6828
spec 6815 5 6829
spec 6804 1 6830
mp 6795 6796 6831
intro 6832
mp 6640 6790 6833
intro 6834
mp 6643 1090 6835
= 5933 6648
imp 6837 89
all 6838
imp 6839 89
* 759 1
= 6841 5
imp 6842 89
all 6843
imp 6844 89
+ 690 5
= 6846 3836
imp 6847 89
all 6848
imp 6849 89
imp 6850 89
imp 3835 6851
imp 6852 89
imp 6845 6853
imp 3843 6854
+ 6806 112
* 6582 6856
= 169 1228
imp 6858 89
all 6859
imp 6860 89
+ 1233 17
= 723 6862
imp 6863 89
all 6864
imp 6865 89
imp 6866 89
imp 6861 6867
imp 6868 89
* 1228 1
= 6870 5
imp 6871 89
all 6872
imp 6873 89
+ 723 5
= 6875 6862
imp 6876 89
all 6877
imp 6878 89
imp 6879 89
imp 6861 6880
imp 6881 89
imp 6874 6882
imp 6869 6883
all 6884
= 169 793
imp 6886 89
all 6887
imp 6888 89
+ 799 17
= 798 6890
imp 6891 89
all 6892
imp 6893 89
imp 6894 89
imp 6889 6895
imp 6896 89
* 793 1
= 6898 5
imp 6899 89
all 6900
imp 6901 89
+ 798 5
= 6903 6890
imp 6904 89
all 6905
imp 6906 89
imp 6907 89
imp 6889 6908
imp 6909 89
imp 6902 6910
imp 6897 6911
all 6912
all 6913
= 1676 465
imp 6915 89
all 6916
imp 6917 89
imp 6918 89
imp 463 6919
imp 6920 89
+ 1676 5
= 6922 465
imp 6923 89
all 6924
imp 6925 89
imp 6926 89
imp 463 6927
imp 6928 89
imp 477 6929
imp 6921 6930
all 6931
all 6932
all 6933
spec 491 515 1090
spec 6934 371 6935
spec 6914 5 6936
spec 6885 1 6937
spec 6855 6857 6938
mp 531 6939 1090
= 5933 6645
imp 6941 89
all 6942
imp 6943 89
* 925 522
s 6945
* 6946 127
s 6947
= 6841 6948
imp 6949 89
all 6950
imp 6951 89
* 6948 5
= 6841 6953
imp 6954 89
all 6955
imp 6956 89
imp 6952 6957
= 6870 17
imp 6959 89
all 6960
imp 6961 89
= 6870 69
imp 6963 89
all 6964
imp 6965 89
imp 6962 6966
all 6967
spec 310 6579 1090
spec 6968 6582 6969
spec 6958 6856 6970
* 6 522
s 6972
* 6973 1
= 6974 6948
imp 6975 89
all 6976
imp 6977 89
imp 1068 6978
spec 6979 5 1090
mp 514 6980 1090
mp 6944 6971 6981
mp 6840 6940 6982
intro 6983
intro 6984
gen 6985
gen 6986
mp 6660 6836 6987
intro 6988
mp 6663 6669 6989
intro 6990
mp 6631 1090 6991
intro 6992
gen 6993
mp 6590 6613 6994
intro 6995
dne 6996
intro 6997
intro 6998
intro 6999
gen 7000
gen 7001
gen 7002
gen 7003
mp 555 6577 7004
intro 7005
mp 463 1090 1090
intro 7007
intro 7008
mp 471 1090 7009
intro 7010
dne 7011
mp 463 1090 7012
mp 469 1090 1090
intro 7014
intro 7015
mp 471 1090 7016
intro 7017
dne 7018
+ 515 17
= 7020 6614
imp 7021 89
all 7022
imp 7023 89
= 5855 17
imp 7025 89
all 7026
+ 522 112
+ 5396 127
= 7028 7029
imp 7030 89
all 7031
imp 7032 89
* 8 5360
+ 7034 112
= 7020 7035
spec 7031 8 1090
* 18 5391
+ 7038 127
= 5127 7039
* 5 5360
+ 7041 112
refl 515
law 7043
subst 808 515 7042 1090 7044
* 17 5391
+ 7046 127
+ 7047 1
= 7048 7039
* 5391 5
= 1 7050
refl 5855
law 7052
subst 7051 5855 17 1090 7053
subst 891 17 5855 7054 1595
+ 7047 7050
= 7056 1
* 127 371
* 1 7058
* 1 371
* 5 7058
* 5 371
+ 7062 112
+ 7061 7063
+ 5 7064
+ 7060 7065
+ 7059 7066
+ 1 7067
= 1 7039
= 7039 1
+ 7061 7062
+ 5 7071
+ 7060 7072
+ 7059 7073
+ 1 7074
+ 7075 112
* 371 515
* 5 7077
* 5 515
* 17 7077
* 17 515
+ 7080 7081
+ 17 7082
+ 7079 7083
+ 7078 7084
+ 5 7085
+ 7086 127
= 7087 1
+ 7074 112
+ 1 7089
+ 7085 127
+ 5 7091
= 7092 8
= 7091 1
+ 7073 112
+ 7059 7095
+ 7084 127
+ 7078 7097
+ 7078 1
= 7098 7099
= 7097 1
+ 7072 112
+ 7060 7102
+ 7083 127
+ 7079 7104
+ 7079 1
= 7105 7106
= 7104 1
+ 7071 112
+ 5 7109
+ 7082 127
+ 17 7111
= 7112 25
+ 7082 1
+ 7081 1
+ 7080 7115
= 7114 7116
* 515 522
* 112 7118
+ 7119 5
+ 7120 1
+ 7119 8
= 7121 7122
all 7123
spec 23 7061 1090
spec 7124 7062 7125
spec 7117 112 7126
refl 7110
law 7128
subst 7113 7109 7064 7127 7129
+ 7083 1
+ 17 7114
= 7131 7132
+ 112 8
= 159 7134
all 7135
spec 23 5 1090
spec 7136 7071 7137
spec 7133 112 7138
subst 7108 7110 7065 7130 7139
refl 7103
law 7141
subst 7107 7102 7065 7140 7142
+ 7084 1
+ 7079 7131
= 7144 7145
* 17 522
+ 7147 5
+ 7148 1
+ 7147 8
= 7149 7150
all 7151
spec 23 7060 1090
spec 7152 7072 7153
spec 7146 112 7154
subst 7101 7103 7066 7143 7155
refl 7096
law 7157
subst 7100 7095 7066 7156 7158
+ 7085 1
+ 7078 7144
= 7160 7161
* 17 7118
+ 7163 5
+ 7164 1
+ 7163 8
= 7165 7166
all 7167
spec 23 7059 1090
spec 7168 7073 7169
spec 7162 112 7170
subst 7094 7096 7067 7159 7171
refl 7090
law 7173
subst 7093 7089 7067 7172 7174
+ 7086 1
+ 5 7160
= 7176 7177
spec 23 1 1090
spec 22 7074 7179
spec 7178 112 7180
subst 7088 7090 7068 7175 7181
= 7039 6028
= 7038 1
+ 7058 371
+ 51 7185
* 13 7186
+ 5 17
+ 7077 515
+ 51 7189
* 7188 7190
= 7191 1
+ 7059 7060
+ 1 7193
+ 7194 7072
+ 7078 7079
+ 5 7196
+ 7197 7083
= 7198 1
+ 7193 7072
+ 1 7200
+ 7196 7083
+ 5 7202
= 7203 8
+ 7196 1
+ 7078 7106
= 7205 7206
spec 7168 7060 7169
spec 7207 7072 7208
refl 7201
law 7210
subst 7204 7200 7074 7209 7211
+ 7197 1
+ 5 7205
= 7213 7214
spec 22 7193 7179
spec 7215 7072 7216
subst 7199 7201 7075 7212 7217
* 1 7186
* 5 7186
+ 7219 7220
* 5 7190
* 17 7190
+ 7222 7223
= 7224 1
+ 7194 7220
+ 7197 7223
= 7227 7213
= 7223 1
* 5 51
* 5 7185
+ 7230 7231
* 17 51
* 17 7189
+ 7233 7234
= 7235 1
+ 5 7231
+ 17 7234
= 7238 25
+ 7077 1
* 17 7240
+ 7080 70
= 7241 7242
* 112 8
+ 148 299
= 7244 7245
all 7246
spec 74 5 1090
spec 7247 7058 7248
spec 7243 371 7249
refl 7237
law 7251
subst 7239 7231 7071 7250 7252
+ 1 7234
= 7235 7254
spec 53 5 1090
refl 7232
law 7257
subst 7255 7230 5 7256 7258
subst 7236 7237 7072 7253 7259
* 17 223
+ 7233 70
= 7261 7262
spec 7247 51 7248
spec 7263 7185 7264
subst 7229 7232 7072 7260 7265
refl 7226
law 7267
subst 7228 7220 7072 7266 7268
+ 1 7223
= 7224 7270
= 7222 1
* 1 7185
+ 52 7273
* 5 7189
+ 7230 7275
= 7276 1
+ 1 7273
+ 5 7275
= 7279 8
* 5 7240
+ 7078 59
= 7281 7282
spec 74 1 1090
spec 73 7058 7284
spec 7283 371 7285
refl 7278
law 7287
subst 7280 7273 7193 7286 7288
+ 1 7275
= 7276 7290
spec 53 1 1090
refl 7274
law 7293
subst 7291 52 1 7292 7294
subst 7277 7278 7194 7289 7295
* 5 223
+ 7230 59
= 7297 7298
spec 73 51 7284
spec 7299 7185 7300
subst 7272 7274 7194 7296 7301
refl 7221
law 7303
subst 7271 7219 7194 7302 7304
subst 7225 7226 7195 7269 7305
* 7188 1
+ 59 70
= 7307 7308
spec 80 1 1090
spec 79 5 7310
spec 7309 7186 7311
subst 7192 7221 7195 7306 7312
subst 7192 7195 7075 7218 7313
* 13 5360
* 7188 5391
= 7316 7307
= 5391 1
+ 7185 51
+ 7189 51
= 7320 1
+ 51 371
+ 7058 7322
+ 7077 223
+ 51 7240
= 7324 7325
+ 7118 8
+ 7118 1
+ 5 7328
= 7327 7329
all 7330
spec 34 7058 1090
spec 7331 51 7332
spec 7326 371 7333
+ 371 51
+ 7058 7335
+ 515 51
+ 7077 7337
= 7338 7240
+ 1 515
= 2050 7340
spec 15 371 1090
spec 7341 51 7342
refl 7336
law 7344
subst 7339 7335 7322 7343 7345
+ 7189 1
+ 7077 2050
= 7347 7348
+ 7118 5
+ 7350 1
= 7351 7327
all 7352
spec 23 7058 1090
spec 7353 371 7354
spec 7349 51 7355
subst 7321 7336 7323 7346 7356
subst 7321 7323 7186 7334 7357
s 7185
= 1 7320
+ 7185 0
s 7361
+ 7189 0
s 7363
= 7364 193
add0 7185
law 7366
refl 7362
law 7368
subst 7365 7361 7185 7367 7369
addS 7185 0
law 7371
subst 7321 7362 7359 7370 7372
refl 7319
law 7374
subst 7360 7319 7359 7373 7375
= 5391 193
= 5390 1
+ 51 127
* 7379 371
* 7322 515
= 7381 1
+ 371 7058
spec 7341 7058 7342
+ 6708 7058
* 51 515
+ 7386 7077
+ 1 7077
= 7387 7388
spec 56 371 1090
refl 7385
law 7391
subst 7389 6708 371 7390 7392
* 7322 1
* 371 1
+ 55 7395
= 7394 7396
+ 51 5
* 7398 1
+ 55 59
= 7399 7400
all 7401
spec 80 51 1090
spec 7402 127 7403
spec 7397 371 7404
subst 7382 7385 7383 7393 7405
subst 7382 7383 7185 7384 7406
* 1 515
= 5390 7408
= 563 1
+ 127 51
= 2645 6031
spec 15 127 1090
spec 7412 51 7413
= 1 7335
= 7335 1
+ 127 0
s 7417
+ 371 0
s 7419
= 7420 193
add0 127
law 7422
refl 7418
law 7424
subst 7421 7417 127 7423 7425
addS 127 0
law 7427
subst 7416 7418 561 7426 7428
refl 7411
law 7430
subst 7415 7411 561 7429 7431
subst 7410 7411 7379 7414 7432
refl 5359
law 7434
subst 7409 561 7379 7433 7435
subst 7378 7380 7185 7407 7436
refl 5360
law 7438
subst 7377 5359 7185 7437 7439
subst 7318 7359 7319 7376 7440
subst 7318 7319 7186 7358 7441
refl 7315
law 7443
subst 7317 5360 7186 7442 7444
= 7038 5396
spec 6559 1 6560
refl 7034
law 7448
subst 7446 8 13 7447 7449
subst 7184 7315 7187 7445 7450
subst 7184 7187 7075 7314 7451
refl 7035
law 7453
subst 7183 7034 7075 7452 7454
subst 7070 7076 7068 7182 7455
subst 7069 7035 7068 7456 7454
+ 7065 7194
+ 7081 127
+ 7080 7459
+ 17 7460
+ 7461 7197
= 7462 1
+ 7060 7064
+ 7059 7464
+ 1 7465
+ 5 7466
+ 7079 7460
+ 7078 7468
+ 5 7469
+ 17 7470
= 7471 1
+ 5 7465
+ 1 7473
+ 17 7469
+ 5 7475
= 7476 8
= 7475 1
+ 5 7464
+ 7059 7479
+ 17 7468
+ 7078 7481
= 7482 7099
+ 17 7106
+ 7079 25
= 7484 7485
+ 5 113
= 7134 7487
all 7488
spec 34 5 1090
spec 7489 7060 7490
spec 7486 7064 7491
refl 7480
law 7493
subst 7483 7479 7066 7492 7494
+ 17 7099
+ 7078 25
= 7496 7497
spec 7489 7059 7490
spec 7498 7464 7499
subst 7478 7480 7067 7495 7500
refl 7474
law 7502
subst 7477 7473 7067 7501 7503
spec 7489 1 7490
spec 32 7465 7505
subst 7472 7474 7068 7504 7506
+ 7064 7194
+ 5 7508
+ 7460 7197
+ 17 7510
= 7511 25
= 7510 1
+ 7060 7063
+ 7059 7514
+ 1 7515
+ 7061 7516
+ 7079 7459
+ 7078 7518
+ 5 7519
+ 7080 7520
= 7521 1
+ 7061 7515
+ 1 7523
+ 7080 7519
+ 5 7525
= 7526 8
= 7525 1
+ 7061 7514
+ 7059 7529
+ 7080 7518
+ 7078 7531
= 7532 7099
+ 7080 7106
+ 7080 1
+ 7079 7535
= 7534 7536
+ 7119 1
+ 5 7538
= 7122 7539
all 7540
spec 34 7061 1090
spec 7541 7060 7542
spec 7537 7063 7543
refl 7530
law 7545
subst 7533 7529 7464 7544 7546
+ 7080 7099
+ 7078 7535
= 7548 7549
spec 7541 7059 7542
spec 7550 7514 7551
subst 7528 7530 7465 7547 7552
refl 7524
law 7554
subst 7527 7523 7465 7553 7555
+ 7080 8
+ 5 7535
= 7557 7558
spec 7541 1 7542
spec 7559 7515 7560
subst 7522 7524 7466 7556 7561
+ 7063 7194
+ 7061 7563
+ 7459 7197
+ 7080 7565
= 7566 7535
= 7565 1
+ 7060 112
+ 7059 7569
+ 1 7570
+ 7062 7571
+ 7079 127
+ 7078 7573
+ 5 7574
+ 7081 7575
= 7576 1
+ 7062 7570
+ 1 7578
+ 7081 7574
+ 5 7580
= 7581 8
= 7580 1
+ 7062 7569
+ 7059 7584
+ 7081 7573
+ 7078 7586
= 7587 7099
+ 7081 7106
+ 7079 7115
= 7589 7590
* 112 522
+ 7592 8
+ 7592 1
+ 5 7594
= 7593 7595
all 7596
spec 34 7062 1090
spec 7597 7060 7598
spec 7591 112 7599
refl 7585
law 7601
subst 7588 7584 7514 7600 7602
+ 7081 7099
+ 7078 7115
= 7604 7605
spec 7597 7059 7598
spec 7606 7569 7607
subst 7583 7585 7515 7603 7608
refl 7579
law 7610
subst 7582 7578 7515 7609 7611
+ 7081 8
+ 5 7115
= 7613 7614
spec 7597 1 7598
spec 7615 7570 7616
subst 7577 7579 7516 7612 7617
+ 112 7194
+ 7062 7619
+ 127 7197
+ 7081 7621
= 7622 7115
= 7621 1
+ 112 7193
+ 1 7625
+ 127 7196
+ 5 7627
= 7628 8
= 7627 1
+ 112 7060
+ 7059 7631
+ 127 7079
+ 7078 7633
= 7634 7099
= 128 6028
spec 15 112 1090
spec 7636 7060 7637
refl 7632
law 7639
subst 7635 7631 7569 7638 7640
+ 127 7099
+ 7078 128
= 7642 7643
+ 371 8
+ 5 2645
= 7645 7646
all 7647
spec 34 112 1090
spec 7648 7059 7649
spec 7644 7060 7650
subst 7630 7632 7570 7641 7651
refl 7626
law 7653
subst 7629 7625 7570 7652 7654
+ 127 8
+ 5 128
= 7656 7657
spec 7648 1 7649
spec 7658 7193 7659
subst 7624 7626 7571 7655 7660
refl 7620
law 7662
subst 7623 7619 7571 7661 7663
+ 7459 1
+ 7081 128
= 7665 7666
+ 7592 5
+ 7668 1
= 7669 7593
all 7670
spec 23 7062 1090
spec 7671 112 7672
spec 7667 7194 7673
subst 7568 7620 7572 7664 7674
subst 7568 7572 7516 7618 7675
refl 7564
law 7677
subst 7567 7563 7516 7676 7678
+ 7460 1
+ 7080 7665
= 7680 7681
spec 7124 7063 7125
spec 7682 7194 7683
subst 7513 7564 7517 7679 7684
subst 7513 7517 7466 7562 7685
refl 7509
law 7687
subst 7512 7508 7466 7686 7688
+ 7461 1
+ 17 7680
= 7690 7691
spec 7136 7064 7137
spec 7692 7194 7693
subst 7463 7509 7467 7689 7694
subst 7463 7467 7068 7507 7695
+ 7065 5855
+ 7461 7050
= 7698 7690
= 7050 1
* 7186 1
* 7190 5
= 7702 1
* 7185 1
+ 55 7704
* 51 5
* 7189 5
+ 7706 7707
= 7708 1
+ 1 7704
+ 5 7707
= 7711 8
= 7707 1
* 7058 1
+ 7714 7395
* 7077 5
* 515 5
+ 7716 7717
= 7718 1
+ 7059 7395
+ 7078 7717
= 7721 7099
* 515 1
= 7723 7408
spec 66 371 1090
spec 7724 1 7725
refl 7720
law 7727
subst 7722 7395 7060 7726 7728
+ 1 7717
= 7718 7730
= 7716 1
* 127 7060
* 371 7079
= 7734 1
* 1 127
* 7736 371
* 7062 1
* 5 7395
= 7738 7739
spec 86 1 1090
spec 85 127 7741
spec 7740 371 7742
* 127 1
* 7744 371
* 371 5
* 7746 515
= 7747 7408
= 7395 7060
spec 66 127 1090
spec 7749 1 7750
refl 7745
law 7752
subst 7748 7744 7736 7751 7753
= 1 7747
* 7746 1
* 371 59
= 7756 7757
* 7717 1
* 515 59
= 7759 7760
all 7761
spec 86 127 1090
spec 7762 1 7763
spec 7758 371 7764
subst 7755 7745 7733 7765 7753
subst 7735 7745 7737 7754 7766
subst 7735 7737 7059 7743 7767
* 127 7395
* 371 7717
= 7770 7395
refl 7769
law 7772
subst 7771 7395 7060 7726 7773
* 7077 1
* 371 7723
= 7775 7776
spec 7762 371 7763
spec 7777 1 7778
subst 7732 7769 7733 7774 7779
subst 7732 7733 7059 7768 7780
refl 7715
law 7782
subst 7731 7714 7059 7781 7783
subst 7719 7720 7193 7729 7784
* 7189 1
+ 7775 7723
= 7786 7787
* 7350 1
* 7118 1
+ 7790 59
= 7789 7791
all 7792
spec 80 7058 1090
spec 7793 371 7794
spec 7788 1 7795
subst 7713 7715 7193 7785 7796
refl 7710
law 7798
subst 7712 7704 7193 7797 7799
+ 1 7707
= 7708 7801
spec 56 1 1090
refl 7705
law 7804
subst 7802 55 1 7803 7805
subst 7709 7710 7194 7800 7806
* 7190 1
+ 55 7786
= 7808 7809
spec 7402 7185 7403
spec 7810 1 7811
subst 7703 7705 7194 7807 7812
= 7050 64
subst 7814 5360 7186 7442 7053
subst 7700 7701 7194 7813 7815
refl 7697
law 7817
subst 7699 5855 7194 7816 7818
+ 1 7050
= 7056 7820
= 7047 1
= 7047 6028
= 7046 1
= 7046 70
refl 7041
law 7826
subst 7825 5360 7186 7442 7827
subst 7824 7220 7072 7266 7828
refl 7042
law 7830
subst 7823 7041 7072 7829 7831
subst 7822 7102 7065 7140 7832
+ 7042 5855
refl 7834
law 7835
subst 7821 7042 7065 7833 7836
subst 7057 7697 7458 7819 7837
subst 7057 7458 7068 7696 7838
subst 7057 7068 7035 7457 7839
subst 7049 5855 17 7055 7840
subst 7040 7042 515 7045 7841
mp 7036 7037 7842
intro 7843
mp 7033 1090 7844
intro 7845
gen 7846
mp 7027 1090 7847
intro 7848
dne 7849
mp 7024 1090 7850
intro 7851
gen 7852
mp 468 7019 7853
intro 7854
dne 7855
mp 482 7013 7856
intro 7857
intro 7858
intro 7859
gen 7860
gen 7861
gen 7862
gen 7863
gen 7864
mp 492 7006 7865
intro 7866
* 127 112
+ 7868 17
* 666 7869
+ 112 7870
= 7871 1
* 5 112
* 1 7873
* 17 112
* 1 7875
* 112 112
* 17 7877
* 1 7878
+ 17 7875
+ 5 7880
+ 7879 7881
+ 7876 7882
+ 7874 7883
+ 64 7884
* 5 7869
+ 7886 112
* 7887 561
+ 7888 17
= 1 7889
= 7889 1
+ 7879 7880
+ 7876 7892
+ 7874 7893
+ 64 7894
+ 7895 5
* 5 17
* 17 127
* 5 7898
* 112 127
* 5 7900
* 127 127
* 112 7902
* 5 7903
+ 112 7900
+ 7904 7905
+ 7901 7906
+ 7899 7907
+ 7897 7908
+ 7909 17
= 7910 1
+ 7894 5
+ 64 7912
+ 7908 17
+ 7897 7914
+ 7897 1
= 7915 7916
= 7914 1
+ 7893 5
+ 7874 7919
+ 7907 17
+ 7899 7921
+ 7899 1
= 7922 7923
= 7921 1
+ 7892 5
+ 7876 7926
+ 7906 17
+ 7901 7928
+ 7901 1
= 7929 7930
= 7928 1
+ 7880 5
+ 7879 7933
+ 7905 17
+ 7904 7935
+ 7904 1
= 7936 7937
= 7935 1
+ 5 7875
+ 17 7940
+ 112 25
+ 17 113
= 7942 7943
all 7658
spec 34 17 1090
spec 7945 5 7946
spec 7944 7875 7947
+ 7875 5
+ 17 7949
+ 7900 17
+ 112 7951
= 7952 113
+ 7900 1
+ 1 7900
= 7954 7955
spec 15 7875 1090
spec 7956 5 7957
refl 7950
law 7959
subst 7953 7949 7940 7958 7960
+ 7905 1
+ 112 7954
= 7962 7963
+ 4932 1
= 7965 7656
all 7966
spec 23 17 1090
spec 7967 7875 7968
spec 7964 5 7969
subst 7939 7950 7941 7961 7970
subst 7939 7941 7881 7948 7971
refl 7934
law 7973
subst 7938 7933 7881 7972 7974
+ 7906 1
+ 7904 7962
= 7976 7977
* 371 371
* 127 7979
* 17 7980
+ 7981 5
+ 7982 1
+ 7981 8
= 7983 7984
all 7985
spec 23 7879 1090
spec 7986 7880 7987
spec 7978 5 7988
subst 7932 7934 7882 7975 7989
refl 7927
law 7991
subst 7931 7926 7882 7990 7992
+ 7907 1
+ 7901 7976
= 7994 7995
* 17 7058
+ 7997 5
+ 7998 1
+ 7997 8
= 7999 8000
all 8001
spec 23 7876 1090
spec 8002 7892 8003
spec 7996 5 8004
subst 7925 7927 7883 7993 8005
refl 7920
law 8007
subst 7924 7919 7883 8006 8008
+ 7908 1
+ 7899 7994
= 8010 8011
* 112 371
* 17 8013
+ 8014 5
+ 8015 1
+ 8014 8
= 8016 8017
all 8018
spec 23 7874 1090
spec 8019 7893 8020
spec 8012 5 8021
subst 7918 7920 7884 8009 8022
refl 7913
law 8024
subst 7917 7912 7884 8023 8025
+ 7909 1
+ 7897 8010
= 8027 8028
+ 7949 1
+ 7875 8
= 8030 8031
all 8032
spec 23 64 1090
spec 8033 7894 8034
spec 8029 5 8035
subst 7911 7913 7885 8026 8036
= 7889 42
= 7888 1
+ 7876 17
+ 64 8040
+ 51 112
* 8041 8042
+ 7901 112
+ 7897 8044
* 8045 7379
= 8046 1
+ 64 7874
+ 8048 7893
+ 7897 7899
+ 8050 1
+ 7897 7923
= 8051 8052
spec 8033 7874 8034
spec 8053 7893 8054
* 64 8042
* 8040 8042
+ 8056 8057
* 7897 7379
* 8044 7379
+ 8059 8060
= 8061 1
+ 8048 8057
+ 8050 8060
= 8064 8051
= 8060 1
+ 7876 7879
+ 8067 7880
+ 7901 7904
+ 8069 1
+ 7901 7937
= 8070 8071
spec 8002 7879 8003
spec 8072 7880 8073
* 7876 8042
* 17 8042
+ 8075 8076
* 7901 7379
* 112 7379
+ 8078 8079
= 8080 1
+ 8067 8076
+ 8069 8079
= 8083 8070
= 8079 1
+ 7233 7875
* 112 51
+ 8087 7900
= 8088 7955
spec 53 17 1090
refl 8086
law 8091
subst 8089 7233 17 8090 8092
* 112 223
+ 8087 299
= 8094 8095
* 127 8
* 127 5
+ 8098 7744
= 8097 8099
all 8100
spec 74 17 1090
spec 8101 51 8102
spec 8096 112 8103
subst 8085 8086 7880 8093 8104
refl 8082
law 8106
subst 8084 8076 7880 8105 8107
+ 1 8079
= 8080 8109
= 8078 1
* 7876 51
* 7876 112
+ 8112 8113
* 7901 51
* 7901 127
+ 8115 8116
= 8117 1
+ 7876 8113
+ 7901 8116
= 8120 7930
= 8116 1
* 7875 112
* 1 8123
* 7900 127
* 5 8125
= 8126 59
* 7900 1
* 112 7744
= 8128 8129
* 8098 1
* 127 59
= 8131 8132
all 8133
spec 86 17 1090
spec 8134 112 8135
spec 8130 112 8136
refl 8124
law 8138
subst 8127 8123 7878 8137 8139
* 7901 1
* 5 8128
= 8141 8142
spec 85 7875 7741
spec 8143 112 8144
subst 8122 8124 7879 8140 8145
refl 8119
law 8147
subst 8121 8113 7879 8146 8148
+ 1 8116
= 8117 8150
spec 53 7876 1090
refl 8114
law 8153
subst 8151 8112 7876 8152 8154
subst 8118 8119 8067 8149 8155
* 7901 223
+ 8115 8141
= 8157 8158
* 7997 8
* 7997 5
* 7997 1
+ 8161 8162
= 8160 8163
all 8164
spec 74 7876 1090
spec 8165 51 8166
spec 8159 112 8167
subst 8111 8114 8067 8156 8168
refl 8077
law 8170
subst 8110 8075 8067 8169 8171
subst 8081 8082 8068 8108 8172
* 8044 1
+ 8141 299
= 8174 8175
* 7998 1
+ 8162 59
= 8177 8178
all 8179
spec 80 7876 1090
spec 8180 17 8181
spec 8176 8042 8182
subst 8066 8077 8068 8173 8183
subst 8066 8068 7893 8074 8184
refl 8063
law 8186
subst 8065 8057 7893 8185 8187
+ 1 8060
= 8061 8189
= 8059 1
* 64 51
* 64 112
+ 8192 8193
* 7897 51
* 7897 127
+ 8195 8196
= 8197 1
+ 64 8193
+ 7897 8196
= 8200 7916
* 7897 1
* 5 70
= 8202 8203
spec 85 5 7741
spec 8204 112 8205
refl 8199
law 8207
subst 8201 8193 7874 8206 8208
+ 1 8196
= 8197 8210
spec 53 64 1090
refl 8194
law 8213
subst 8211 8192 64 8212 8214
subst 8198 8199 8048 8209 8215
* 7897 223
+ 8195 8202
= 8217 8218
* 7875 8
* 7875 5
* 7875 1
+ 8221 8222
= 8220 8223
all 8224
spec 74 64 1090
spec 8225 51 8226
spec 8219 112 8227
subst 8191 8194 8048 8216 8228
refl 8058
law 8230
subst 8190 8056 8048 8229 8231
subst 8062 8063 8049 8188 8232
* 8045 1
+ 8202 8174
= 8234 8235
* 7949 1
+ 8222 59
= 8237 8238
all 8239
spec 80 64 1090
spec 8240 8040 8241
spec 8236 8042 8242
subst 8047 8058 8049 8233 8243
subst 8047 8049 7895 8055 8244
* 8041 229
* 8045 561
= 8247 8234
= 561 1
+ 112 51
spec 7636 51 7637
= 1 7411
= 7411 1
+ 112 0
s 8254
= 7418 193
add0 112
law 8257
refl 8255
law 8259
subst 8256 8254 112 8258 8260
addS 112 0
law 8262
subst 8253 8255 229 8261 8263
refl 8250
law 8265
subst 8252 8250 229 8264 8266
subst 8249 8250 8042 8251 8267
refl 8246
law 8269
subst 8248 229 8042 8268 8270
* 1 561
= 7888 8272
= 7887 1
+ 64 7876
+ 8275 17
+ 7897 7901
+ 8277 1
+ 7897 7930
= 8278 8279
spec 8033 7876 8034
spec 8280 17 8281
= 7887 5127
= 7886 1
* 1 7940
* 5 25
+ 7897 59
= 8286 8287
spec 73 5 7284
spec 8288 7875 8289
= 7886 59
= 7869 1
= 7869 42
= 7744 7736
spec 66 112 1090
spec 8294 17 8295
refl 448
law 8297
subst 8293 355 7875 8296 8298
subst 8292 7949 7940 7958 8299
refl 451
law 8301
subst 8291 448 7940 8300 8302
subst 8284 8285 8275 8290 8303
refl 452
law 8305
subst 8283 451 8275 8304 8306
subst 8274 8276 8041 8282 8307
refl 453
law 8309
subst 8273 452 8041 8308 8310
subst 8039 8246 8043 8271 8311
subst 8039 8043 7895 8245 8312
refl 454
law 8314
subst 8038 453 7895 8313 8315
subst 7891 7896 7885 8037 8316
subst 7890 454 7885 8317 8315
+ 7879 7940
+ 7876 8319
+ 7874 8320
+ 64 8321
+ 17 8322
+ 17 7900
+ 7904 8324
+ 7901 8325
+ 7899 8326
+ 7897 8327
+ 112 8328
= 8329 1
+ 17 8321
+ 64 8331
+ 112 8327
+ 7897 8333
= 8334 7916
= 8333 1
+ 17 8320
+ 7874 8337
+ 112 8326
+ 7899 8339
= 8340 7923
= 8339 1
+ 17 8319
+ 7876 8343
+ 112 8325
+ 7901 8345
= 8346 7930
= 8345 1
+ 7879 7941
+ 112 8324
+ 7904 8350
= 8351 7937
refl 8349
law 8353
subst 8352 7941 7881 7948 8354
+ 112 7937
+ 7904 113
= 8356 8357
spec 7945 7879 7946
spec 8358 7940 8359
subst 8348 8349 7882 8355 8360
refl 8344
law 8362
subst 8347 8343 7882 8361 8363
+ 112 7930
+ 7901 113
= 8365 8366
spec 7945 7876 7946
spec 8367 8319 8368
subst 8342 8344 7883 8364 8369
refl 8338
law 8371
subst 8341 8337 7883 8370 8372
+ 112 7923
+ 7899 113
= 8374 8375
spec 7945 7874 7946
spec 8376 8320 8377
subst 8336 8338 7884 8373 8378
refl 8332
law 8380
subst 8335 8331 7884 8379 8381
+ 112 7916
+ 7897 113
= 8383 8384
spec 7945 64 7946
spec 8385 8321 8386
subst 8330 8332 7885 8382 8387
= 7871 113
= 7870 1
* 1 112
+ 1 8391
+ 51 8392
* 8393 7940
* 5 127
+ 5 8395
+ 51 8396
* 8397 8324
= 8398 1
+ 7874 8067
+ 64 8400
+ 7940 8401
+ 7899 8069
+ 7897 8403
+ 8324 8404
= 8405 1
+ 7879 7875
+ 7876 8407
+ 7874 8408
+ 64 8409
+ 5 8410
+ 7904 7900
+ 7901 8412
+ 7899 8413
+ 7897 8414
+ 17 8415
= 8416 1
+ 5 8409
+ 64 8418
+ 17 8414
+ 7897 8420
= 8421 7916
= 8420 1
+ 5 8408
+ 7874 8424
+ 17 8413
+ 7899 8426
= 8427 7923
= 8426 1
+ 5 8407
+ 7876 8430
+ 17 8412
+ 7901 8432
= 8433 7930
+ 17 7937
+ 7904 25
= 8435 8436
spec 7489 7879 7490
spec 8437 7875 8438
refl 8431
law 8440
subst 8434 8430 8319 8439 8441
+ 17 7930
+ 7901 25
= 8443 8444
spec 7489 7876 7490
spec 8445 8407 8446
subst 8429 8431 8320 8442 8447
refl 8425
law 8449
subst 8428 8424 8320 8448 8450
+ 17 7923
+ 7899 25
= 8452 8453
spec 7489 7874 7490
spec 8454 8408 8455
subst 8423 8425 8321 8451 8456
refl 8419
law 8458
subst 8422 8418 8321 8457 8459
+ 17 7916
+ 7897 25
= 8461 8462
spec 7489 64 7490
spec 8463 8409 8464
subst 8417 8419 8322 8460 8465
+ 7875 8401
+ 5 8467
+ 7900 8404
+ 17 8469
= 8470 25
= 8469 1
+ 7875 8400
+ 64 8473
+ 7900 8403
+ 7897 8475
= 8476 7916
= 8475 1
+ 7875 8067
+ 7874 8479
+ 7900 8069
+ 7899 8481
= 8482 7923
= 8481 1
+ 7875 7879
+ 7876 8485
+ 7900 7904
+ 7901 8487
= 8488 7930
spec 7956 7879 7957
refl 8486
law 8491
subst 8489 8485 8407 8490 8492
+ 7900 7930
+ 7901 7954
= 8494 8495
+ 7058 8
+ 7058 1
+ 5 8498
= 8497 8499
all 8500
spec 34 7875 1090
spec 8501 7876 8502
spec 8496 7879 8503
subst 8484 8486 8408 8493 8504
refl 8480
law 8506
subst 8483 8479 8408 8505 8507
+ 7900 7923
+ 7899 7954
= 8509 8510
spec 8501 7874 8502
spec 8511 8067 8512
subst 8478 8480 8409 8508 8513
refl 8474
law 8515
subst 8477 8473 8409 8514 8516
+ 7900 7916
+ 7897 7954
= 8518 8519
spec 8501 64 8502
spec 8520 8400 8521
subst 8472 8474 8410 8517 8522
refl 8468
law 8524
subst 8471 8467 8410 8523 8525
+ 8324 1
+ 17 7954
= 8527 8528
spec 7136 7875 7137
spec 8529 8401 8530
subst 8406 8468 8411 8526 8531
subst 8406 8411 8322 8466 8532
* 51 7940
* 8392 7940
+ 8534 8535
* 51 8324
* 8396 8324
+ 8537 8538
= 8539 1
+ 7940 8535
+ 8324 8538
= 8542 8527
= 8538 1
+ 7874 7879
+ 8275 8545
+ 7899 7904
+ 8277 8547
= 8548 1
+ 7876 8545
+ 64 8550
+ 7901 8547
+ 7897 8552
= 8553 7916
+ 7901 7923
+ 7899 7930
= 8555 8556
+ 7997 1
+ 5 8558
= 8000 8559
all 8560
spec 34 7876 1090
spec 8561 7874 8562
spec 8557 7879 8563
refl 8551
law 8565
subst 8554 8550 8400 8564 8566
spec 8280 8545 8281
subst 8549 8551 8401 8567 8568
* 8391 7940
+ 8285 8570
* 5 8324
* 8395 8324
+ 8572 8573
= 8574 1
+ 8275 8570
+ 8277 8573
= 8577 8278
= 8573 1
* 8391 5
* 8391 7875
+ 8580 8581
* 8395 17
* 8395 7900
+ 8583 8584
= 8585 1
+ 7874 8581
+ 7899 8584
= 8588 7923
= 8584 1
* 112 7875
* 1 8591
* 127 7900
* 5 8593
= 8594 59
= 8593 1
* 355 112
* 7868 127
= 8598 7736
refl 8597
law 8600
subst 8599 355 7875 8296 8601
= 1 8598
* 7868 1
* 127 299
= 8604 8605
all 7758
spec 86 112 1090
spec 8607 17 8608
spec 8606 112 8609
subst 8603 8597 8591 8610 8601
subst 8596 8597 8123 8602 8611
subst 8596 8123 7878 8137 8612
refl 8592
law 8614
subst 8595 8591 7878 8613 8615
* 8395 1
* 5 7744
= 8617 8618
spec 85 112 7741
spec 8619 7875 8620
subst 8590 8592 7879 8616 8621
refl 8587
law 8623
subst 8589 8581 7879 8622 8624
+ 1 8584
= 8585 8626
= 8583 1
* 1 148
* 5 146
= 8630 59
spec 8294 5 8295
refl 8629
law 8633
subst 8631 148 7873 8632 8634
spec 8619 5 8620
subst 8628 8629 7874 8635 8636
refl 8582
law 8638
subst 8627 8580 7874 8637 8639
subst 8586 8587 8545 8625 8640
* 8395 25
+ 8583 8617
= 8642 8643
* 17 371
* 8645 8
* 8645 5
* 8645 1
+ 8647 8648
= 8646 8649
all 8650
spec 74 8391 1090
spec 8651 5 8652
spec 8644 7875 8653
subst 8579 8582 8545 8641 8654
refl 8576
law 8656
subst 8578 8570 8545 8655 8657
+ 1 8573
= 8574 8659
refl 8571
law 8661
subst 8660 8285 8275 8290 8662
subst 8575 8576 8546 8658 8663
* 8396 1
+ 59 8617
= 8665 8666
spec 79 8391 7310
spec 8667 7940 8668
subst 8544 8571 8546 8664 8669
subst 8544 8546 8401 8569 8670
refl 8541
law 8672
subst 8543 8535 8401 8671 8673
+ 1 8538
= 8539 8675
= 8537 1
* 51 7875
+ 7706 8678
* 51 7900
+ 1484 8680
= 8681 1
+ 5 8678
+ 17 8680
= 8684 25
spec 56 7875 1090
refl 8683
law 8687
subst 8685 8678 7875 8686 8688
+ 1 8680
= 8681 8690
spec 56 5 1090
refl 8679
law 8693
subst 8691 7706 5 8692 8694
subst 8682 8683 7940 8689 8695
* 51 25
+ 1484 55
= 8697 8698
* 51 8
+ 7706 55
= 8700 8701
all 8702
spec 74 51 1090
spec 8703 5 8704
spec 8699 7875 8705
subst 8677 8679 7940 8696 8706
refl 8536
law 8708
subst 8676 8534 7940 8707 8709
subst 8540 8541 8402 8674 8710
* 8397 1
+ 55 8665
= 8712 8713
spec 7402 8392 7403
spec 8714 7940 8715
subst 8399 8536 8402 8711 8716
subst 8399 8402 8322 8533 8717
* 8393 448
* 8397 7869
= 8720 8712
refl 8719
law 8722
subst 8721 448 7940 8300 8723
* 1 7869
= 7870 8725
= 666 1
+ 8392 51
+ 8396 51
= 8729 1
+ 51 8391
+ 1 8731
+ 5 223
+ 51 8
= 8733 8734
spec 34 1 1090
spec 33 51 8736
spec 8735 8391 8737
+ 8391 51
+ 1 8739
+ 8395 51
+ 5 8741
= 8742 8
+ 8395 1
+ 1 8395
= 8744 8745
spec 15 8391 1090
spec 8746 51 8747
refl 8740
law 8749
subst 8743 8739 8731 8748 8750
+ 8396 1
+ 5 8744
= 8752 8753
spec 22 8391 7179
spec 8754 51 8755
subst 8730 8740 8732 8751 8756
subst 8730 8732 8393 8738 8757
s 8392
= 1 8729
+ 8392 0
s 8761
+ 8396 0
s 8763
= 8764 193
add0 8392
law 8766
refl 8762
law 8768
subst 8765 8761 8392 8767 8769
addS 8392 0
law 8771
subst 8730 8762 8759 8770 8772
refl 8728
law 8774
subst 8760 8728 8759 8773 8775
= 666 193
= 568 1
* 8042 1
* 7379 5
= 8780 1
+ 55 299
+ 7706 8098
= 8783 1
+ 1 299
+ 5 8098
= 8786 8
spec 8294 1 8295
refl 8785
law 8789
subst 8787 299 8391 8788 8790
+ 1 8098
= 8783 8792
refl 8782
law 8794
subst 8793 55 1 7803 8795
subst 8784 8785 8392 8791 8796
* 7379 1
+ 55 7744
= 8798 8799
spec 7402 112 7403
spec 8800 1 8801
subst 8781 8782 8392 8797 8802
= 568 64
refl 234
law 8805
subst 8804 229 8042 8268 8806
subst 8778 8779 8392 8803 8807
refl 447
law 8809
subst 8777 234 8392 8808 8810
subst 8727 8759 8728 8776 8811
subst 8727 8728 8393 8758 8812
refl 449
law 8814
subst 8726 447 8393 8813 8815
subst 8390 8719 8394 8724 8816
subst 8390 8394 8322 8718 8817
refl 450
law 8819
subst 8389 449 8322 8818 8820
subst 7872 8323 7885 8388 8821
subst 7872 7885 454 8318 8822
gen 8823
gen 8824
gen 8825
gen 8826
mp 459 7867 8827
intro 8828
imp 426 6586
all 8830
imp 8831 89
all 8832
imp 8833 89
imp 204 8834
all 8835
spec 8835 1 1090
spec 92 1 1090
mp 92 8837 8838
intro 8839
imp 233 6586
all 8841
imp 8842 89
all 8843
imp 8844 89
imp 219 8845
imp 8835 8846
all 8847
imp 1467 437
all 8849
imp 8850 89
all 8851
imp 8852 89
imp 97 8853
ind 8835
* 6 112
s 8856
* 8857 1
* 249 0
s 8859
= 8858 8860
imp 8861 89
all 8862
imp 8863 89
imp 1467 8864
all 8865
spec 8851 0 1090
mp 1467 1526 1090
mp 97 8868 1577
mp 180 1091 8869
intro 8870
dne 8871
intro 8872
gen 8873
mp 8866 8867 8874
intro 8875
intro 8876
mp 8854 8855 8877
spec 5814 5 5815
mp 102 8879 5817
mp 219 8880 1090
mp 204 1090 8881
* 5391 17
s 8883
= 6596 8884
imp 8885 89
all 8886
imp 8887 89
imp 920 8888
all 8889
imp 8890 89
all 8891
imp 8892 89
* 387 5
= 8894 6805
imp 8895 89
all 8896
imp 8897 89
imp 8898 89
all 8899
= 113 112
imp 8901 89
all 8902
imp 8903 89
* 517 5
= 8905 6816
imp 8906 89
all 8907
imp 8908 89
imp 8909 89
all 8910
imp 8911 89
imp 879 8912
imp 6744 8913
imp 5389 8914
imp 1530 8915
imp 5014 5439
imp 290 8917
all 8918
* 685 5
s 6841
= 8920 8921
imp 8922 89
all 8923
imp 8924 89
imp 8925 89
all 8926
imp 8927 89
imp 219 8928
imp 5513 8929
imp 8919 8930
imp 5435 8931
all 8932
= 223 522
imp 8934 89
all 8935
imp 8936 89
= 59 690
imp 8938 89
all 8939
imp 8940 89
imp 370 8941
imp 290 8942
all 8943
* 718 5
* 1899 1
s 8946
= 8945 8947
imp 8948 89
all 8949
imp 8950 89
imp 8951 89
all 8952
imp 8953 89
imp 219 8954
imp 382 8955
imp 8944 8956
imp 8937 8957
all 8958
all 8959
spec 403 112 1090
spec 8960 17 8961
spec 8933 17 8962
spec 8916 5 8963
mp 366 8964 1090
mp 378 8965 1090
spec 92 17 1090
mp 8904 8966 8967
mp 740 8968 1090
* 6946 17
s 8970
= 6974 8971
imp 8972 89
all 8973
imp 8974 89
imp 2772 8975
all 8976
imp 8977 89
all 8978
imp 8979 89
* 5617 1
* 5645 17
s 8982
= 8981 8983
imp 8984 89
all 8985
imp 8986 89
imp 1044 8987
all 8988
imp 8989 89
all 8990
imp 8991 89
* 127 8971
+ 8993 17
* 6946 8994
s 8995
= 6974 8996
imp 8997 89
all 8998
imp 8999 89
imp 2772 9000
all 9001
* 17 6805
+ 9003 1
spec 8990 9004 1090
* 718 1
= 9006 5
imp 9007 89
all 9008
imp 9009 89
s 7050
* 6645 9011
* 112 9011
+ 9013 5
* 5391 9014
s 9015
= 1 8996
* 6946 1
s 9018
* 127 9019
+ 9020 1
* 6946 9021
s 9022
* 6948 9019
= 9023 9024
* 5645 1
s 9026
* 5 9027
+ 9028 1
* 5645 9029
s 9030
* 5645 5
s 9032
* 9033 9027
= 9031 9034
all 9035
spec 414 5391 1090
spec 9036 112 9037
spec 9025 5 9038
refl 9016
law 9040
subst 9017 9016 9012 9039 9041
* 6948 8971
= 6974 9043
imp 9044 89
all 9045
imp 9046 89
* 5645 371
s 9048
= 9006 9049
imp 9050 89
all 9051
imp 9052 89
* 9049 5
= 9006 9054
imp 9055 89
all 9056
imp 9057 89
imp 9053 9058
= 6898 17
imp 9060 89
all 9061
imp 9062 89
= 6898 69
imp 9064 89
all 9065
imp 9066 89
imp 9063 9067
all 9068
* 193 515
s 9070
spec 310 9071 1090
spec 9069 6645 9072
spec 9059 9011 9073
= 8981 9049
imp 9075 89
all 9076
imp 9077 89
imp 1068 9078
spec 9079 1 1090
spec 210 1 1090
spec 209 127 9081
mp 2772 2774 1090
mp 2640 9082 9083
mp 973 9084 1090
mp 1167 9080 9085
mp 6978 9074 9086
mp 9047 1090 9087
intro 9088
* 5645 112
s 9090
* 9049 9091
= 8981 9092
imp 9093 89
all 9094
imp 9095 89
subst 842 1 127 1090 3523
* 925 690
s 9098
* 9099 1
= 9100 5
imp 9101 89
all 9102
imp 9103 89
* 9011 6645
= 1 9043
* 6948 1
* 1 6948
= 9107 9108
spec 66 6645 1090
spec 9109 9011 9110
refl 9012
law 9112
subst 9106 9012 9105 9111 9113
* 4700 1
= 9115 8971
imp 9116 89
all 9117
imp 9118 89
= 9100 9091
imp 9120 89
all 9121
imp 9122 89
* 9091 5
= 9100 9124
imp 9125 89
all 9126
imp 9127 89
imp 9123 9128
* 1650 723
s 9130
* 9131 1
= 9132 17
imp 9133 89
all 9134
imp 9135 89
= 9132 69
imp 9137 89
all 9138
imp 9139 89
imp 9136 9140
all 9141
spec 310 4671 1090
spec 9142 9011 9143
spec 9129 6645 9144
* 4671 17
= 9146 9011
spec 9117 17 1090
mp 9147 9148 1090
intro 9149
mp 9119 9145 9150
subst 9104 9105 9012 9114 9151
subst 9096 127 1 9097 9152
mp 9047 1090 9153
intro 9154
mp 973 9089 9155
intro 9156
dne 9157
subst 9010 9012 9016 9042 9158
intro 9159
gen 9160
mp 9002 9005 9161
intro 9162
mp 8992 1090 9163
intro 9164
gen 9165
mp 8897 1090 9166
intro 9167
dne 9168
mp 8980 1090 9169
intro 9170
gen 9171
mp 8900 8969 9172
intro 9173
dne 9174
mp 8893 1090 9175
intro 9176
gen 9177
mp 8833 8882 9178
intro 9179
dne 9180
intro 9181
intro 9182
gen 9183
mp 8848 8878 9184
mp 8836 8840 9185
intro 9186
intro 9187
gen 9188
gen 9189
mp 446 8829 9190
intro 9191
s 148
* 17 9193
+ 9194 5
* 112 9195
s 9196
= 9197 1
* 17 17
* 5 9199
* 1 9200
* 1 17
+ 9202 7897
+ 9201 9203
+ 51 9204
s 355
* 9206 9193
= 1 9207
= 9207 1
+ 51 7897
+ 51 9202
* 9210 9211
+ 51 7875
+ 51 7873
* 9213 9214
= 9215 1
+ 9201 7897
+ 9211 9217
* 5 7878
+ 9219 7875
+ 9214 9220
= 9221 1
+ 9202 9217
+ 51 9223
+ 7873 9220
+ 51 9225
= 9226 223
+ 9219 1
+ 7873 9228
+ 7873 1
+ 9219 9230
= 9229 9231
+ 7898 8
+ 7898 1
+ 5 9234
= 9233 9235
all 9236
spec 34 9202 1090
spec 9237 9201 9238
spec 9232 7897 9239
refl 9224
law 9241
subst 9227 9223 9204 9240 9242
+ 9214 1
+ 51 9230
= 9244 9245
+ 7398 1
= 9247 8734
all 9248
spec 23 51 1090
spec 9249 9202 9250
spec 9246 9217 9251
subst 9222 9224 9205 9243 9252
* 51 9211
* 7897 9211
+ 9254 9255
* 51 9214
* 7875 9214
+ 9257 9258
= 9259 1
+ 9211 9255
+ 9214 9258
= 9262 9244
= 9258 1
+ 7897 9201
+ 7875 1
+ 1 7875
= 9266 9267
spec 15 7897 1090
spec 9268 9201 9269
* 7897 9202
+ 8195 9271
* 7875 51
* 7875 7873
+ 9273 9274
= 9275 1
+ 7897 9271
+ 7875 9274
= 9278 9266
= 9274 1
* 1 9199
* 5 9281
* 5 7877
* 17 9283
= 9284 1
* 64 9199
spec 8204 9199 8205
* 59 9199
* 69 7877
* 1 7877
= 9289 9290
= 70 9202
spec 66 5 1090
spec 9292 1 9293
refl 9288
law 9295
subst 9291 59 64 9294 9296
= 1 9289
* 148 1
* 112 59
= 9299 9300
all 9301
spec 86 5 1090
spec 9302 1 9303
spec 84 9199 9304
subst 9298 9288 9282 9305 9296
subst 9285 9288 9286 9297 9306
subst 9285 9286 9201 9287 9307
* 17 9202
* 5 9309
* 112 7873
* 17 9311
= 9312 70
= 9311 1
* 9202 17
* 7873 1
* 5 299
= 9316 9317
spec 85 17 7741
spec 9318 17 9319
* 70 17
* 148 112
= 9322 8391
= 299 8391
spec 66 17 1090
spec 9324 1 9325
refl 9321
law 9327
subst 9323 70 9202 9326 9328
= 1 9322
spec 8134 1 8135
spec 9301 17 9331
subst 9330 9321 9309 9332 9328
subst 9314 9321 9315 9329 9333
subst 9314 9315 9281 9320 9334
refl 9310
law 9336
subst 9313 9309 9281 9335 9337
* 17 299
= 8222 9339
spec 9302 17 9303
spec 9340 9202 9341
subst 9280 9310 9282 9338 9342
subst 9280 9282 9201 9308 9343
refl 9277
law 9345
subst 9279 9271 9201 9344 9346
+ 1 9274
= 9275 9348
spec 53 7897 1090
refl 9272
law 9351
subst 9349 8195 7897 9350 9352
subst 9276 9277 9265 9347 9353
* 7875 223
+ 9273 8222
= 9355 9356
* 7900 8
* 7900 5
+ 9359 8128
= 9358 9360
all 9361
spec 74 7897 1090
spec 9362 51 9363
spec 9357 9202 9364
subst 9264 9272 9265 9354 9365
subst 9264 9265 9217 9270 9366
refl 9261
law 9368
subst 9263 9255 9217 9367 9369
+ 1 9258
= 9259 9371
= 9257 1
* 51 51
* 51 9202
+ 9374 9375
* 51 7873
+ 9374 9377
= 9378 1
+ 51 9375
+ 51 9377
= 9381 223
spec 56 9202 1090
refl 9380
law 9384
subst 9382 9375 9202 9383 9385
+ 1 9377
= 9378 9387
spec 56 51 1090
refl 9376
law 9390
subst 9388 9374 51 9389 9391
subst 9379 9380 9211 9386 9392
* 51 223
+ 9374 55
= 9394 9395
spec 8703 51 8704
spec 9396 9202 9397
subst 9373 9376 9211 9393 9398
refl 9256
law 9400
subst 9372 9254 9211 9399 9401
subst 9260 9261 9218 9370 9402
* 9213 1
+ 55 8222
= 9404 9405
spec 7402 7897 7403
spec 9406 9211 9407
subst 9216 9256 9218 9403 9408
subst 9216 9218 9205 9253 9409
* 9210 405
* 9213 9193
= 9412 9404
= 9193 1
+ 9202 51
+ 1 7873
= 9230 9416
spec 15 9202 1090
spec 9417 51 9418
s 9202
+ 7873 51
= 1 9421
= 9421 1
+ 9202 0
s 9424
+ 7873 0
s 9426
= 9427 193
add0 9202
law 9429
refl 9425
law 9431
subst 9428 9424 9202 9430 9432
addS 9202 0
law 9434
subst 9423 9425 9420 9433 9435
refl 9415
law 9437
subst 9422 9415 9420 9436 9438
= 9193 193
refl 405
law 9441
subst 9440 70 9202 9326 9442
subst 9414 9420 9415 9439 9443
subst 9414 9415 9211 9419 9444
refl 9411
law 9446
subst 9413 405 9211 9445 9447
* 1 9193
= 9207 9449
= 9206 1
+ 7897 51
spec 9268 51 9269
s 7897
+ 7875 51
= 1 9455
= 9455 1
+ 7897 0
s 9458
+ 7875 0
s 9460
= 9461 193
add0 7897
law 9463
refl 9459
law 9465
subst 9462 9458 7897 9464 9466
addS 7897 0
law 9468
subst 9457 9459 9454 9467 9469
refl 9452
law 9471
subst 9456 9452 9454 9470 9472
= 9206 193
spec 9324 5 9325
refl 410
law 9476
subst 9474 69 7897 9475 9477
subst 9451 9454 9452 9473 9478
subst 9451 9452 9210 9453 9479
refl 411
law 9481
subst 9450 410 9210 9480 9482
subst 9209 9411 9212 9448 9483
subst 9209 9212 9205 9410 9484
subst 9208 411 9205 9485 9482
+ 9204 51
+ 7873 7875
+ 9219 9488
+ 9489 51
= 9490 1
+ 51 9203
+ 9201 9492
+ 9219 223
+ 51 9228
= 9494 9495
* 17 7903
+ 9497 8
+ 9497 1
+ 5 9499
= 9498 9500
all 9501
spec 34 9201 1090
spec 9502 51 9503
spec 9496 9203 9504
+ 9203 51
+ 9201 9506
+ 9488 51
+ 9219 9508
= 9509 9228
= 9508 1
+ 9202 9210
+ 7873 223
= 9513 9245
spec 9237 51 9238
spec 9514 7897 9515
+ 9202 9452
+ 7873 9455
= 9518 9230
refl 9517
law 9520
subst 9519 9452 9210 9453 9521
+ 9488 1
+ 7873 9266
= 9523 9524
+ 7898 5
+ 9526 1
= 9527 9233
all 9528
spec 23 9202 1090
spec 9529 7897 9530
spec 9525 51 9531
subst 9511 9517 9512 9522 9532
subst 9511 9512 9492 9516 9533
refl 9507
law 9535
subst 9510 9506 9492 9534 9536
+ 9489 1
+ 9219 9523
= 9538 9539
+ 9497 5
+ 9541 1
= 9542 9498
all 9543
spec 23 9201 1090
spec 9544 9203 9545
spec 9540 51 9546
subst 9491 9507 9493 9537 9547
subst 9491 9493 9205 9505 9548
s 9204
= 1 9490
+ 9204 0
s 9552
+ 9489 0
s 9554
= 9555 193
add0 9204
law 9557
refl 9553
law 9559
subst 9556 9552 9204 9558 9560
addS 9204 0
law 9562
subst 9491 9553 9550 9561 9563
refl 9487
law 9565
subst 9551 9487 9550 9564 9566
= 9197 193
= 9196 1
* 1 7897
+ 9570 5
+ 1 9571
* 17 9572
* 5 7875
+ 9574 17
+ 5 9575
* 112 9576
= 9577 1
* 17 9571
+ 70 9579
* 112 9575
+ 148 9581
= 9582 1
+ 9202 9579
+ 7873 9581
= 9585 9230
= 9581 1
* 17 9570
+ 9588 69
* 112 9574
+ 9590 355
= 9591 1
+ 9201 69
+ 9219 355
= 9594 9228
refl 9593
law 9596
subst 9595 69 7897 9475 9597
+ 1 355
= 9591 9599
= 9590 1
* 17 7897
* 1 9602
* 5 8591
= 9604 59
= 8591 1
* 7897 17
spec 9340 17 9341
* 69 17
= 8597 8391
refl 9609
law 9611
subst 9610 69 7897 9475 9612
= 1 8597
* 355 1
* 112 70
= 9615 9616
spec 8134 5 8135
spec 9617 17 9618
subst 9614 9609 9602 9619 9612
subst 9606 9609 9607 9613 9620
subst 9606 9607 9200 9608 9621
refl 9603
law 9623
subst 9605 9602 9200 9622 9624
* 9202 7897
spec 9318 7897 9319
* 70 7897
* 148 7875
= 9629 7876
refl 9628
law 9631
subst 9630 70 9202 9326 9632
= 1 9629
spec 9301 7897 9331
subst 9634 9628 9588 9635 9632
subst 9601 9628 9626 9633 9636
subst 9601 9626 9603 9627 9637
subst 9601 9603 9201 9625 9638
refl 9589
law 9640
subst 9600 9588 9201 9639 9641
subst 9592 9593 9217 9598 9642
+ 9574 1
* 112 9644
+ 9590 299
= 9645 9646
spec 8101 9570 8102
spec 9647 5 9648
subst 9587 9589 9217 9643 9649
refl 9584
law 9651
subst 9586 9579 9217 9650 9652
+ 1 9581
= 9582 9654
refl 9580
law 9656
subst 9655 70 9202 9326 9657
subst 9583 9584 9223 9653 9658
spec 8101 1 8102
spec 7246 9571 9660
subst 9578 9580 9223 9659 9661
subst 9578 9223 9204 9240 9662
= 9196 299
= 9195 1
+ 9571 1
+ 9575 5
= 9667 1
+ 9570 13
+ 9574 8
+ 5 9644
= 9670 9671
* 17 7900
+ 9673 8
+ 9673 1
+ 5 9675
= 9674 9676
all 9677
spec 34 9570 1090
spec 9678 1 9679
spec 9672 5 9680
+ 9570 8
+ 9574 18
= 9683 9644
refl 9682
law 9685
subst 9684 8 13 7447 9686
+ 9575 1
+ 9574 25
= 9688 9689
+ 9673 5
+ 9691 1
= 9692 9674
all 9693
spec 23 9570 1090
spec 9694 5 9695
spec 9690 1 9696
subst 9668 9682 9669 9687 9697
subst 9668 9669 9572 9681 9698
= 9195 13
= 9194 1
* 5 9211
* 17 9214
= 9703 1
+ 5 9570
spec 6559 9570 6560
* 5 9202
+ 7230 9707
* 17 7873
+ 7233 9709
= 9710 1
+ 5 9707
+ 17 9709
= 9713 25
= 9709 1
* 64 17
spec 8204 17 8205
* 59 17
* 69 112
= 9719 8391
refl 9718
law 9721
subst 9720 59 64 9294 9722
= 1 9719
spec 84 17 9304
subst 9724 9718 9707 9725 9722
subst 9715 9718 9716 9723 9726
subst 9715 9716 9570 9717 9727
refl 9712
law 9729
subst 9714 9707 9570 9728 9730
+ 1 9709
= 9710 9732
refl 9708
law 9734
subst 9733 7230 5 7256 9735
subst 9711 9712 9705 9731 9736
spec 7263 9202 7264
subst 9704 9708 9705 9737 9738
subst 9704 9705 9571 9706 9739
= 9194 70
refl 406
law 9742
subst 9741 405 9211 9445 9743
subst 9701 9702 9571 9740 9744
refl 407
law 9746
subst 9700 406 9571 9745 9747
subst 9665 9666 9572 9699 9748
refl 408
law 9750
subst 9664 407 9572 9749 9751
subst 9569 9573 9204 9663 9752
refl 409
law 9754
subst 9568 408 9204 9753 9755
subst 9198 9550 9487 9567 9756
subst 9198 9487 9205 9549 9757
subst 9198 9205 411 9486 9758
gen 9759
gen 9760
gen 9761
mp 415 9192 9762
intro 9763
* 957 5
* 4671 1
s 9766
= 9765 9767
imp 9768 89
all 9769
imp 9770 89
imp 9771 89
all 9772
imp 9773 89
= 58 371
imp 9775 89
all 9776
spec 5388 193 1090
spec 227 1 1090
mp 227 9778 9779
imp 635 186
imp 1112 9781
spec 1104 17 1105
spec 9782 112 9783
+ 193 5
= 9785 17
spec 424 5 1090
+ 6 17
= 9788 1
+ 51 13
+ 168 5
= 1 9791
= 9791 1
+ 51 17
+ 9794 5
= 9795 1
+ 51 18
= 9797 223
refl 8734
law 9799
subst 9798 8 13 7447 9800
+ 9794 1
+ 51 25
= 9802 9803
spec 9249 5 9250
spec 9804 1 9805
subst 9796 8734 9790 9801 9806
= 9791 13
= 168 1
+ 5 51
spec 6559 51 6560
+ 17 51
= 1 9812
= 9812 1
+ 5 0
s 9815
+ 17 0
s 9817
= 9818 193
add0 5
law 9820
refl 9816
law 9822
subst 9819 9815 5 9821 9823
addS 5 0
law 9825
subst 9814 9816 6 9824 9826
refl 9810
law 9828
subst 9813 9810 6 9827 9829
subst 9809 9810 7398 9811 9830
refl 7
law 9832
subst 9808 6 7398 9831 9833
subst 9793 9247 9790 9807 9834
subst 9792 7 9790 9835 9833
+ 223 5
spec 9249 1 9250
spec 9248 5 9838
= 9788 42
= 6 1
+ 1 51
spec 15 1 1090
spec 14 51 9843
= 1 9810
= 9810 1
+ 1 0
s 9847
= 9816 193
add0 1
law 9850
refl 9848
law 9852
subst 9849 9847 1 9851 9853
addS 1 0
law 9855
subst 9846 9848 193 9854 9856
refl 9842
law 9858
subst 9845 9842 193 9857 9859
subst 9841 9842 223 9844 9860
refl 9785
law 9862
subst 9840 193 223 9861 9863
subst 9789 9837 9790 9839 9864
subst 9789 9790 7 9836 9865
subst 9789 7 17 1090 9866
mp 9786 9787 9867
intro 9868
mp 426 9784 9869
mp 862 9870 1090
mp 879 9780 9871
* 1267 5
s 9115
= 9873 9874
imp 9875 89
all 9876
imp 9877 89
imp 9878 89
all 9879
imp 9880 89
* 957 1
* 956 956
* 956 9883
s 9884
= 9882 9885
imp 9886 89
all 9887
= 223 956
imp 9889 89
all 9890
imp 9891 89
spec 353 383 1090
= 223 568
imp 9894 89
all 9895
imp 9896 89
imp 290 9897
imp 6752 9898
spec 297 168 1090
spec 9899 371 9900
mp 6748 9901 6783
mp 5435 9902 1090
mp 9892 9893 9903
* 1335 5
s 9100
= 9905 9906
imp 9907 89
all 9908
imp 9909 89
imp 9910 89
all 9911
imp 9912 89
* 561 1266
* 1857 9914
+ 9915 5
* 1267 9916
= 9917 9874
imp 9918 89
all 9919
imp 9920 89
* 229 5
* 229 956
* 9922 9923
+ 9924 1
spec 9911 9925 1090
* 957 9925
* 4671 9924
s 9928
= 9927 9929
spec 9919 9924 1090
= 9917 1
* 957 9924
+ 9933 9882
* 1267 9915
+ 9935 9873
= 9936 1
+ 9933 9885
* 1266 1266
* 1266 9939
s 9940
+ 9935 9941
= 9942 1
* 516 9924
s 9944
+ 9933 9945
* 758 9915
s 9947
+ 9935 9948
= 9949 1
+ 957 516
* 9951 9924
s 9952
+ 1267 758
* 9954 9915
s 9955
* 1 9915
s 9957
= 9956 9958
= 1 4700
= 4700 1
+ 229 168
* 9962 515
s 9963
+ 561 229
* 9965 522
s 9966
= 9967 1
+ 956 516
s 9969
= 1 9954
+ 1267 1
+ 1266 1
s 9973
= 9972 9974
spec 11 956 1090
spec 9975 516 9976
refl 9951
law 9978
subst 9971 9951 9970 9977 9979
= 9967 193
* 9965 1
+ 571 234
= 9982 9983
+ 563 5
* 9985 1
+ 6042 59
= 9986 9987
all 9988
spec 80 229 1090
spec 9989 168 9990
spec 9984 515 9991
refl 9964
law 9993
subst 9981 9963 9969 9992 9994
subst 9968 9970 9951 9980 9995
* 1 522
s 9997
= 4700 9998
+ 229 17
s 10000
= 1 9965
addS 229 17
law 10003
refl 9962
law 10005
subst 10002 9962 10001 10004 10006
= 563 193
+ 561 112
= 1 10009
refl 10000
law 10011
subst 10010 10000 127 1090 10012
refl 561
law 10014
subst 10008 127 10000 10013 10015
subst 7410 10001 9962 10007 10016
refl 4671
law 10018
subst 9999 561 9962 10017 10019
subst 9961 9964 9951 9996 10020
subst 9960 4671 9951 10021 10019
refl 9953
law 10023
subst 9959 9951 4671 10022 10024
+ 9933 9944
s 10026
+ 9935 9947
s 10028
= 10029 193
= 1 9955
* 9954 1
* 1267 1
* 758 1
+ 10033 10034
= 10032 10035
+ 1335 5
* 10037 1
* 1335 1
+ 10039 59
= 10038 10040
all 10041
spec 80 957 1090
spec 10042 516 10043
spec 10036 9924 10044
refl 9952
law 10046
subst 10031 9952 10026 10045 10047
refl 10027
law 10049
subst 10030 10026 9952 10048 10050
addS 9933 9944
law 10052
subst 9950 10027 9953 10051 10053
subst 9950 9953 9929 10025 10054
+ 9935 193
= 9942 10056
= 1 9947
= 9947 1
* 168 9922
* 515 9923
* 10060 10061
* 522 9914
* 1 10063
= 10064 9940
* 229 1857
= 1 10066
= 10066 1
* 168 5
* 229 10069
* 229 17
* 561 10071
= 10072 571
refl 10070
law 10074
subst 10073 10069 515 1090 10075
+ 9574 7873
+ 7897 10077
+ 5 10078
= 1 10072
= 10072 1
+ 5 7897
* 8042 10082
* 7379 7880
= 10084 1
+ 10082 10077
+ 7880 1
+ 17 9266
= 10087 10088
spec 7136 7897 7137
spec 10089 10077 10090
* 51 10082
* 112 10082
+ 10092 10093
* 51 7880
* 127 7880
+ 10095 10096
= 10097 1
+ 10082 10093
+ 7880 10096
= 10100 10087
= 10096 1
+ 7873 9574
+ 1 7898
= 9234 10104
spec 15 7873 1090
spec 10105 9574 10106
* 112 7897
+ 148 10108
* 127 7875
+ 146 10110
= 10111 1
+ 7873 10108
+ 7898 10110
= 10114 9234
= 10110 1
* 5 355
* 17 7868
= 10118 70
refl 10117
law 10120
subst 10119 355 7875 8296 10121
* 7873 17
* 7898 1
* 17 7744
= 10124 10125
spec 9302 112 9303
spec 10126 17 10127
* 148 17
* 146 112
= 10130 8391
refl 10129
law 10132
subst 10131 148 7873 8632 10133
= 1 10130
* 146 1
* 127 70
= 10136 10137
spec 8607 5 8608
spec 10138 17 10139
subst 10135 10129 10108 10140 10133
subst 10116 10129 10123 10134 10141
subst 10116 10123 10117 10128 10142
subst 10116 10117 9574 10122 10143
refl 10113
law 10145
subst 10115 10108 9574 10144 10146
+ 1 10110
= 10111 10148
refl 10109
law 10150
subst 10149 148 7873 8632 10151
subst 10112 10113 10103 10147 10152
* 127 25
+ 146 7744
= 10154 10155
* 371 8
+ 7746 7395
= 10157 10158
all 10159
spec 74 112 1090
spec 10160 5 10161
spec 10156 7897 10162
subst 10102 10109 10103 10153 10163
subst 10102 10103 10077 10107 10164
refl 10099
law 10166
subst 10101 10093 10077 10165 10167
+ 1 10096
= 10097 10169
= 10095 1
* 51 7897
+ 7706 10172
+ 1484 8678
= 10174 1
+ 5 10172
+ 17 8678
= 10177 25
spec 56 7897 1090
refl 10176
law 10180
subst 10178 10172 7897 10179 10181
+ 1 8678
= 10174 10183
refl 10173
law 10185
subst 10184 7706 5 8692 10186
subst 10175 10176 10082 10182 10187
spec 8699 7897 8705
subst 10171 10173 10082 10188 10189
refl 10094
law 10191
subst 10170 10092 10082 10190 10192
subst 10098 10099 10086 10168 10193
spec 8800 10082 8801
subst 10085 10094 10086 10194 10195
subst 10085 10086 10079 10091 10196
* 8042 10069
* 7379 10071
= 10199 8798
= 10071 1
* 9794 5
* 8042 17
= 10203 1
+ 7706 69
+ 1484 355
= 10206 1
+ 5 69
+ 17 355
= 10209 25
refl 10208
law 10211
subst 10210 69 7897 9475 10212
= 10206 9599
refl 10205
law 10215
subst 10214 7706 5 8692 10216
subst 10207 10208 10082 10213 10217
= 8779 8782
spec 7402 17 7403
spec 10219 5 10220
subst 10204 10205 10082 10218 10221
= 10071 9202
= 229 1
spec 5128 51 5129
= 1 8250
= 8250 1
= 8255 193
add0 17
law 10229
refl 9818
law 10231
subst 10228 9817 17 10230 10232
addS 17 0
law 10234
subst 10227 9818 168 10233 10235
refl 9812
law 10237
subst 10226 9812 168 10236 10238
subst 10224 9812 9794 10225 10239
refl 10069
law 10241
subst 10223 168 9794 10240 10242
subst 10201 10202 10082 10222 10243
refl 10198
law 10245
subst 10200 10069 10082 10244 10246
* 1 10071
= 10072 10248
subst 10249 229 8042 8268 10075
subst 10081 10198 10083 10247 10250
subst 10081 10083 10079 10197 10251
subst 10080 10070 10079 10252 10075
+ 5 7873
* 9794 10254
+ 17 7898
* 8042 10256
= 10257 1
+ 7897 9574
+ 10254 10259
+ 7875 9673
+ 10256 10261
= 10262 1
+ 7873 10259
+ 5 10264
+ 7898 10261
+ 17 10266
= 10267 25
= 10266 1
+ 7897 10103
+ 7898 9673
+ 7875 10271
= 10272 9266
refl 10270
law 10274
subst 10273 10103 10077 10107 10275
+ 7898 9266
+ 7875 9234
= 10277 10278
+ 8013 8
+ 8013 1
+ 5 10281
= 10280 10282
all 10283
spec 34 7873 1090
spec 10284 7897 10285
spec 10279 9574 10286
subst 10269 10270 10078 10276 10287
refl 10265
law 10289
subst 10268 10264 10078 10288 10290
+ 10256 1
+ 17 9234
= 10292 10293
spec 7136 7873 7137
spec 10294 10259 10295
subst 10263 10265 10079 10291 10296
* 51 10254
* 17 10254
+ 10298 10299
* 51 10256
* 112 10256
+ 10301 10302
= 10303 1
+ 10254 10299
+ 10256 10302
= 10306 10292
= 10302 1
+ 69 9709
* 112 7898
+ 355 10310
= 10311 1
+ 7897 9709
+ 7875 10310
= 10314 9266
= 10310 1
* 7897 112
spec 9340 112 9341
* 355 127
= 10319 7736
refl 9719
law 10321
subst 10320 69 7897 9475 10322
= 1 10319
spec 9617 112 9618
subst 10324 9719 9709 10325 10322
subst 10316 9719 10317 10323 10326
subst 10316 10317 9574 10318 10327
refl 10313
law 10329
subst 10315 9709 9574 10328 10330
+ 1 10310
= 10311 10332
refl 10309
law 10334
subst 10333 69 7897 9475 10335
subst 10312 10313 10259 10331 10336
* 112 25
+ 355 299
= 10338 10339
spec 8101 5 8102
spec 10340 7873 10341
subst 10308 10309 10259 10337 10342
refl 10305
law 10344
subst 10307 10299 10259 10343 10345
+ 1 10302
= 10303 10347
= 10301 1
+ 7706 9377
* 51 7898
+ 1484 10351
= 10352 1
+ 5 9377
+ 17 10351
= 10355 25
spec 56 7873 1090
refl 10354
law 10358
subst 10356 9377 7873 10357 10359
+ 1 10351
= 10352 10361
refl 10350
law 10363
subst 10362 7706 5 8692 10364
subst 10353 10354 10254 10360 10365
spec 8699 7873 8705
subst 10349 10350 10254 10366 10367
refl 10300
law 10369
subst 10348 10298 10254 10368 10370
subst 10304 10305 10260 10346 10371
spec 10219 10254 10220
subst 10258 10300 10260 10372 10373
subst 10258 10260 10079 10297 10374
* 9794 9922
* 8042 1857
= 10377 8779
= 1857 1
* 8042 5
* 7379 17
= 10381 1
+ 7706 148
+ 1484 146
= 10384 1
+ 5 148
+ 17 146
= 10387 25
refl 10386
law 10389
subst 10388 148 7873 8632 10390
+ 1 146
= 10384 10392
refl 10383
law 10394
subst 10393 7706 5 8692 10395
subst 10385 10386 10254 10391 10396
spec 8800 5 8801
subst 10382 10383 10254 10397 10398
= 1857 9202
refl 9922
law 10401
subst 10400 229 8042 8268 10402
subst 10379 10380 10254 10399 10403
refl 10376
law 10405
subst 10378 9922 10254 10404 10406
* 1 1857
= 10066 10408
refl 10060
law 10410
subst 10409 168 9794 10240 10411
subst 10068 10376 10255 10407 10412
subst 10068 10255 10079 10375 10413
subst 10068 10079 10070 10253 10414
subst 10068 10070 956 10076 10415
subst 10067 10060 956 10416 10411
* 1266 1
= 10418 9940
= 1 10063
= 10063 1
* 515 229
* 10422 956
* 522 561
* 10424 1266
* 1 1266
= 10425 10426
* 522 1
= 10428 9997
spec 66 515 1090
spec 10429 229 10430
refl 10423
law 10432
subst 10427 10422 956 10431 10433
= 1 10425
* 10424 1
* 522 571
= 10436 10437
* 690 5
* 10439 1
* 690 59
= 10440 10441
all 10442
spec 86 515 1090
spec 10443 229 10444
spec 10438 956 10445
subst 10435 10423 10061 10446 10433
subst 10421 10423 9883 10434 10447
refl 10061
law 10449
subst 10420 10061 9883 10448 10450
refl 9884
law 10452
subst 10419 9883 10061 10451 10453
subst 10065 956 10060 10417 10454
* 1857 1
* 758 10456
* 10066 10428
= 10457 10458
* 1227 59
* 690 1
* 568 10461
= 10460 10462
all 10463
* 6038 59
* 4825 70
= 10465 10466
all 10467
all 10468
spec 361 168 1090
spec 10469 515 10470
spec 10464 9922 10471
spec 10459 9923 10472
subst 10059 10062 9884 10455 10473
refl 9944
law 10475
subst 10058 9944 9884 10474 10476
refl 9938
law 10478
subst 10057 9884 9944 10477 10479
subst 9943 9946 9929 10055 10480
+ 9935 1
= 9936 10482
refl 9934
law 10484
subst 10483 9882 9885 1090 10485
subst 9937 9938 9929 10481 10486
+ 9915 1
* 1267 10488
+ 9935 10033
= 10489 10490
* 1335 8
+ 9905 10039
= 10492 10493
all 10494
spec 74 957 1090
spec 10495 9924 10496
spec 10491 1 10497
subst 9932 9934 9929 10487 10498
mp 9930 9931 10499
intro 10500
mp 9921 9926 10501
intro 10502
mp 9913 1090 10503
intro 10504
gen 10505
mp 9888 9904 10506
intro 10507
dne 10508
mp 9881 1090 10509
intro 10510
gen 10511
mp 9777 9872 10512
intro 10513
dne 10514
mp 9774 1090 10515
intro 10516
gen 10517
mp 218 1090 10518
intro 10519
dne 10520
intro 10521
intro 10522
intro 10523
intro 10524
gen 10525
gen 10526
gen 10527
gen 10528
mp 404 9764 10529
intro 10530
* 7868 69
= 10532 1
* 112 83
* 112 69
* 127 10535
= 10536 1
* 112 8203
* 146 148
= 1 10539
spec 10138 70 10139
refl 357
law 10542
subst 10540 357 10538 10541 10543
= 10536 7744
= 10535 1
* 17 148
= 1 10547
= 10547 1
= 10547 70
refl 8203
law 10551
subst 10550 70 9202 9326 10552
subst 10549 9707 9570 9728 10553
subst 10548 8203 9570 10554 10552
* 17 64
= 10108 1
* 1 69
= 10117 59
refl 10558
law 10560
subst 10559 69 7897 9475 10561
* 9202 5
spec 9318 5 9319
* 70 5
= 10129 9202
refl 10565
law 10567
subst 10566 70 9202 9326 10568
= 1 10129
spec 9301 5 9331
subst 10570 10565 10556 10571 10568
subst 10557 10565 10563 10569 10572
subst 10557 10563 10558 10564 10573
subst 10557 10558 9570 10562 10574
= 10535 299
refl 83
law 10577
subst 10576 59 64 9294 10578
subst 10546 10556 9570 10575 10579
subst 10546 9570 8203 10555 10580
refl 10534
law 10582
subst 10545 83 8203 10581 10583
subst 10537 10538 357 10544 10584
spec 8606 59 8609
subst 10533 10534 357 10585 10586
gen 10587
gen 10588
gen 10589
gen 10590
mp 362 10531 10591
intro 10592
spec 344 1 1090
mp 290 10594 1090
* 168 1
* 17 9199
s 10597
= 10596 10598
imp 10599 89
all 10600
imp 10601 89
s 59
* 6 10603
= 10604 348
spec 10600 10603 1090
s 64
* 193 10607
* 1 1
* 1 10609
s 10610
= 10608 10611
subst 839 5 193 1090 3561
s 6
* 6 5
s 10615
* 10614 10616
= 10617 1
+ 10609 10610
+ 10609 10619
+ 10609 10620
+ 1 10621
+ 1 10622
+ 1 10623
+ 51 10624
+ 51 10625
* 193 193
* 193 10627
s 10628
* 6 6
* 6 10630
s 10631
= 1 10632
= 10632 1
+ 10625 51
+ 346 347
+ 346 10636
+ 346 10637
+ 5 10638
+ 5 10639
+ 5 10640
+ 51 10641
+ 10642 51
= 10643 1
+ 10624 51
+ 51 10645
+ 10641 51
+ 51 10647
= 10648 223
= 10647 1
+ 51 10623
+ 1 10651
spec 8735 10623 8737
+ 10623 51
+ 1 10654
+ 10640 51
+ 5 10656
= 10657 8
= 10656 1
+ 51 10622
+ 1 10660
spec 8735 10622 8737
+ 10622 51
+ 1 10663
+ 10639 51
+ 5 10665
= 10666 8
= 10665 1
+ 51 10621
+ 1 10669
spec 8735 10621 8737
+ 10621 51
+ 1 10672
+ 10638 51
+ 5 10674
= 10675 8
= 10674 1
+ 51 10620
+ 10609 10678
+ 346 223
+ 346 1
+ 51 10681
= 10680 10682
+ 9199 8
+ 9199 1
+ 5 10685
= 10684 10686
all 10687
spec 34 10609 1090
spec 10688 51 10689
spec 10683 10620 10690
+ 10620 51
+ 10609 10692
+ 10637 51
+ 346 10694
= 10695 10681
= 10694 1
+ 51 10619
+ 10609 10698
spec 10683 10619 10690
+ 10619 51
+ 10609 10701
+ 10636 51
+ 346 10703
= 10704 10681
= 10703 1
+ 51 10610
+ 10609 10707
spec 10683 10610 10690
+ 10610 51
+ 10609 10710
+ 347 51
+ 346 10712
= 10713 10681
+ 347 1
+ 1 347
= 10715 10716
spec 15 10610 1090
spec 10717 51 10718
refl 10711
law 10720
subst 10714 10710 10707 10719 10721
+ 10636 1
+ 346 10715
= 10723 10724
+ 9199 5
+ 10726 1
= 10727 10684
all 10728
spec 23 10609 1090
spec 10729 10610 10730
spec 10725 51 10731
subst 10706 10711 10708 10722 10732
subst 10706 10708 10698 10709 10733
refl 10702
law 10735
subst 10705 10701 10698 10734 10736
+ 10637 1
+ 346 10723
= 10738 10739
spec 10729 10619 10730
spec 10740 51 10741
subst 10697 10702 10699 10737 10742
subst 10697 10699 10678 10700 10743
refl 10693
law 10745
subst 10696 10692 10678 10744 10746
+ 10638 1
+ 346 10738
= 10748 10749
spec 10729 10620 10730
spec 10750 51 10751
subst 10677 10693 10679 10747 10752
subst 10677 10679 10669 10691 10753
refl 10673
law 10755
subst 10676 10672 10669 10754 10756
+ 10639 1
+ 5 10748
= 10758 10759
spec 22 10621 7179
spec 10760 51 10761
subst 10668 10673 10670 10757 10762
subst 10668 10670 10660 10671 10763
refl 10664
law 10765
subst 10667 10663 10660 10764 10766
+ 10640 1
+ 5 10758
= 10768 10769
spec 22 10622 7179
spec 10770 51 10771
subst 10659 10664 10661 10767 10772
subst 10659 10661 10651 10662 10773
refl 10655
law 10775
subst 10658 10654 10651 10774 10776
+ 10641 1
+ 5 10768
= 10778 10779
spec 22 10623 7179
spec 10780 51 10781
subst 10650 10655 10652 10777 10782
subst 10650 10652 10625 10653 10783
refl 10646
law 10785
subst 10649 10645 10625 10784 10786
+ 10642 1
+ 51 10778
= 10788 10789
spec 9249 10624 9250
spec 10790 51 10791
subst 10644 10646 10626 10787 10792
s 10625
= 1 10643
+ 10625 0
s 10796
+ 10642 0
s 10798
= 10799 193
add0 10625
law 10801
refl 10797
law 10803
subst 10800 10796 10625 10802 10804
addS 10625 0
law 10806
subst 10644 10797 10794 10805 10807
refl 10635
law 10809
subst 10795 10635 10794 10808 10810
= 10632 193
= 10631 1
+ 1 10609
+ 1 10814
+ 51 10815
* 223 10816
+ 5 346
+ 5 10818
+ 51 10819
* 7398 10820
= 10821 1
+ 1 10620
+ 10816 10823
+ 5 10637
+ 10820 10825
= 10826 1
+ 10815 10823
+ 51 10828
+ 10819 10825
+ 51 10830
= 10831 223
= 10830 1
+ 10814 10823
+ 1 10834
+ 10818 10825
+ 5 10836
= 10837 8
= 10836 1
+ 10609 10823
+ 1 10840
+ 346 10825
+ 5 10842
= 10843 8
+ 346 8
+ 5 10681
= 10845 10846
spec 10688 1 10689
spec 10847 10620 10848
refl 10841
law 10850
subst 10844 10840 10622 10849 10851
+ 10818 1
= 10853 10846
spec 22 10609 7179
spec 10854 10823 10855
subst 10839 10841 10623 10852 10856
refl 10835
law 10858
subst 10838 10834 10623 10857 10859
+ 10819 1
+ 5 10853
= 10861 10862
spec 22 10814 7179
spec 10863 10823 10864
subst 10833 10835 10624 10860 10865
refl 10829
law 10867
subst 10832 10828 10624 10866 10868
+ 10820 1
+ 51 10861
= 10870 10871
spec 9249 10815 9250
spec 10872 10823 10873
subst 10827 10829 10625 10869 10874
* 51 10816
* 1 10816
+ 10876 10877
* 51 10820
* 5 10820
+ 10879 10880
= 10881 1
+ 10816 10877
+ 10820 10880
= 10884 10870
= 10880 1
* 1 10815
+ 52 10887
* 5 10819
+ 7230 10889
= 10890 1
+ 1 10887
+ 5 10889
= 10893 8
= 10889 1
* 1 10814
+ 10609 10896
* 5 10818
+ 346 10898
= 10899 10681
* 5 8
+ 346 59
= 10901 10902
spec 73 1 7284
spec 10903 10609 10904
refl 10897
law 10906
subst 10900 10896 10619 10905 10907
spec 10903 10814 10904
subst 10895 10897 10620 10908 10909
refl 10892
law 10911
subst 10894 10887 10620 10910 10912
+ 1 10889
= 10890 10914
refl 10888
law 10916
subst 10915 52 1 7292 10917
subst 10891 10892 10823 10913 10918
spec 7299 10815 7300
subst 10886 10888 10823 10919 10920
refl 10883
law 10922
subst 10885 10877 10823 10921 10923
+ 1 10880
= 10881 10925
= 10879 1
* 51 10815
+ 9374 10928
* 51 10819
+ 9374 10930
= 10931 1
+ 51 10928
+ 51 10930
= 10934 223
= 10930 1
* 51 10814
+ 55 10937
* 51 10818
+ 7706 10939
= 10940 1
+ 1 10937
+ 5 10939
= 10943 8
= 10939 1
* 51 10609
+ 55 10946
* 51 346
+ 7706 10948
= 10949 1
+ 1 10946
+ 5 10948
= 10952 8
spec 56 10609 1090
refl 10951
law 10955
subst 10953 10946 10609 10954 10956
+ 1 10948
= 10949 10958
refl 10947
law 10960
subst 10959 55 1 7803 10961
subst 10950 10951 10814 10957 10962
spec 8703 1 8704
spec 8702 10609 10964
subst 10945 10947 10814 10963 10965
refl 10942
law 10967
subst 10944 10937 10814 10966 10968
+ 1 10939
= 10940 10970
refl 10938
law 10972
subst 10971 55 1 7803 10973
subst 10941 10942 10815 10969 10974
spec 8702 10814 10964
subst 10936 10938 10815 10975 10976
refl 10933
law 10978
subst 10935 10928 10815 10977 10979
+ 1 10930
= 10931 10981
refl 10929
law 10983
subst 10982 9374 51 9389 10984
subst 10932 10933 10816 10980 10985
spec 9396 10815 9397
subst 10927 10929 10816 10986 10987
refl 10878
law 10989
subst 10926 10876 10816 10988 10990
subst 10882 10883 10824 10924 10991
spec 7402 1 7403
spec 7401 10816 10993
subst 10822 10878 10824 10992 10994
subst 10822 10824 10625 10875 10995
* 223 10627
* 7398 10630
= 10998 7399
= 10630 1
* 223 223
* 7398 7398
= 11002 1
+ 223 10814
spec 9248 10814 9838
* 1 223
+ 9394 11006
* 51 7398
* 5 7398
+ 11008 11009
= 11010 1
+ 223 11006
+ 7398 11009
= 11013 9247
= 11009 1
+ 52 10609
+ 7230 346
+ 1 346
= 11017 11018
refl 11016
law 11020
subst 11019 52 1 7292 11021
spec 7299 1 7300
subst 11015 11016 10814 11022 11023
refl 11012
law 11025
subst 11014 11006 10814 11024 11026
+ 1 11009
= 11010 11028
= 11008 1
+ 9374 7706
= 11031 1
+ 51 55
+ 51 7706
= 11034 223
refl 11033
law 11036
subst 11035 55 1 7803 11037
+ 1 7706
= 11031 11039
refl 9395
law 11041
subst 11040 9374 51 9389 11042
subst 11032 11033 223 11038 11043
spec 9396 1 9397
subst 11030 9395 223 11044 11045
refl 11007
law 11047
subst 11029 9394 223 11046 11048
subst 11011 11012 11004 11027 11049
spec 7401 223 10993
subst 11003 11007 11004 11050 11051
subst 11003 11004 10816 11005 11052
* 223 193
* 7398 6
= 11055 7399
refl 11054
law 11057
subst 11056 193 223 9861 11058
* 1 6
= 10630 11060
refl 10627
law 11062
subst 11061 193 223 9861 11063
subst 11000 11054 11001 11059 11064
subst 11000 11001 10816 11053 11065
refl 10997
law 11067
subst 10999 10627 10816 11066 11068
* 1 10630
= 10631 11070
refl 10628
law 11072
subst 11071 193 223 9861 11073
subst 10813 10997 10817 11069 11074
subst 10813 10817 10625 10996 11075
refl 10629
law 11077
subst 10812 10628 10625 11076 11078
subst 10634 10794 10635 10811 11079
subst 10634 10635 10626 10793 11080
subst 10633 10629 10626 11081 11078
+ 51 223
+ 51 10814
* 11083 11084
+ 51 7398
+ 51 10818
* 11086 11087
= 11088 1
+ 1 10823
+ 51 11090
+ 11084 11091
+ 5 10825
+ 51 11093
+ 11087 11094
= 11095 1
+ 10814 11091
+ 51 11097
+ 10818 11094
+ 51 11099
= 11100 223
= 11099 1
+ 10609 11091
+ 1 11103
+ 346 11094
+ 5 11105
= 11106 8
= 11105 1
+ 10609 11090
+ 51 11109
+ 346 11093
+ 51 11111
= 11112 223
= 11111 1
spec 10847 10823 10848
subst 11114 10841 10623 10852 11115
refl 11110
law 11117
subst 11113 11109 10623 11116 11118
spec 10683 11090 10690
subst 11108 11110 10651 11119 11120
refl 11104
law 11122
subst 11107 11103 10651 11121 11123
spec 10854 11091 10855
subst 11102 11104 10652 11124 11125
subst 11102 10652 10625 10653 11126
refl 11098
law 11128
subst 11101 11097 10625 11127 11129
+ 11087 1
+ 51 10853
= 11131 11132
spec 9249 10814 9250
spec 11133 11091 11134
subst 11096 11098 10626 11130 11135
* 51 11084
* 223 11084
+ 11137 11138
* 51 11087
* 7398 11087
+ 11140 11141
= 11142 1
+ 11084 11138
+ 11087 11141
= 11145 11131
= 11141 1
+ 1 10619
+ 11084 11148
+ 5 10636
+ 11087 11150
= 11151 1
+ 10814 11148
+ 51 11153
+ 10818 11150
+ 51 11155
= 11156 223
= 11155 1
+ 10609 11148
+ 1 11159
+ 346 11150
+ 5 11161
= 11162 8
spec 10847 10619 10848
refl 11160
law 11165
subst 11163 11159 10823 11164 11166
spec 10854 11148 10855
subst 11158 11160 11090 11167 11168
refl 11154
law 11170
subst 11157 11153 11090 11169 11171
spec 11133 11148 11134
subst 11152 11154 11091 11172 11173
* 1 11084
+ 11137 11175
* 5 11087
+ 11140 11177
= 11178 1
+ 11084 11175
+ 11087 11177
= 11181 11131
= 11177 1
+ 52 10896
+ 7230 10898
= 11185 1
+ 1 10896
+ 5 10898
= 11188 8
refl 11187
law 11190
subst 11189 10896 10619 10905 11191
+ 1 10898
= 11185 11193
refl 11184
law 11195
subst 11194 52 1 7292 11196
subst 11186 11187 11148 11192 11197
spec 7299 10814 7300
subst 11183 11184 11148 11198 11199
refl 11180
law 11201
subst 11182 11175 11148 11200 11202
+ 1 11177
= 11178 11204
= 11140 1
+ 9374 10937
+ 9374 10939
= 11208 1
+ 51 10937
+ 51 10939
= 11211 223
refl 11210
law 11213
subst 11212 10937 10814 10966 11214
= 11208 10970
refl 11207
law 11217
subst 11216 9374 51 9389 11218
subst 11209 11210 11084 11215 11219
spec 9396 10814 9397
subst 11206 11207 11084 11220 11221
refl 11176
law 11223
subst 11205 11137 11084 11222 11224
subst 11179 11180 11149 11203 11225
spec 7401 11084 10993
subst 11147 11176 11149 11226 11227
subst 11147 11149 11091 11174 11228
refl 11144
law 11230
subst 11146 11138 11091 11229 11231
+ 1 11141
= 11142 11233
refl 11139
law 11235
subst 11234 11137 11084 11222 11236
subst 11143 11144 11092 11232 11237
* 11086 1
+ 55 7399
= 11239 11240
spec 7402 223 7403
spec 11241 11084 11242
subst 11089 11139 11092 11238 11243
subst 11089 11092 10626 11136 11244
* 193 1
s 11246
* 11083 11247
* 11086 10616
= 11249 11239
= 10616 1
+ 10814 51
+ 10818 51
= 11253 1
+ 51 10609
+ 1 11255
spec 8735 10609 8737
+ 10609 51
+ 1 11258
+ 346 51
+ 5 11260
= 11261 8
= 10681 11018
spec 15 10609 1090
spec 11263 51 11264
refl 11259
law 11266
subst 11262 11258 11255 11265 11267
spec 10854 51 10855
subst 11254 11259 11256 11268 11269
subst 11254 11256 11084 11257 11270
s 10814
= 1 11253
+ 10814 0
s 11274
+ 10818 0
s 11276
= 11277 193
add0 10814
law 11279
refl 11275
law 11281
subst 11278 11274 10814 11280 11282
addS 10814 0
law 11284
subst 11254 11275 11272 11283 11285
refl 11252
law 11287
subst 11273 11252 11272 11286 11288
= 10616 193
= 10615 1
* 223 1
* 7398 5
= 11293 1
+ 55 10609
+ 7706 346
= 11296 11018
refl 11295
law 11298
subst 11297 55 1 7803 11299
spec 7401 1 10993
subst 11294 11295 10814 11300 11301
= 10615 64
refl 11246
law 11304
subst 11303 193 223 9861 11305
subst 11291 11292 10814 11302 11306
refl 11247
law 11308
subst 11290 11246 10814 11307 11309
subst 11251 11272 11252 11289 11310
subst 11251 11252 11084 11271 11311
refl 11248
law 11313
subst 11250 11247 11084 11312 11314
* 1 10616
= 10617 11316
s 193
= 10614 1
+ 223 51
+ 7398 51
= 11321 1
+ 51 9842
+ 51 9810
= 11324 223
refl 11323
law 11326
subst 11325 9842 223 9844 11327
spec 9248 51 9838
subst 11322 11323 11083 11328 11329
s 223
= 1 11321
+ 223 0
s 11333
+ 7398 0
s 11335
= 11336 193
add0 223
law 11338
refl 11334
law 11340
subst 11337 11333 223 11339 11341
addS 223 0
law 11343
subst 11322 11334 11331 11342 11344
refl 11320
law 11346
subst 11332 11320 11331 11345 11347
= 10614 193
refl 11318
law 11350
subst 11349 193 223 9861 11351
subst 11319 11331 11320 11348 11352
subst 11319 11320 11083 11330 11353
* 11318 11247
refl 11355
law 11356
subst 11317 11318 11083 11354 11357
subst 10618 11248 11085 11315 11358
subst 10618 11085 10626 11245 11359
subst 10618 10626 10629 11082 11360
subst 10612 193 5 10613 11361
mp 10605 10606 11362
intro 11363
mp 10602 1090 11364
intro 11365
gen 11366
mp 196 10595 11367
intro 11368
dne 11369
intro 11370
gen 11371
mp 354 10593 11372
intro 11373
spec 198 1 1090
imp 290 1560
spec 189 0 1090
spec 11376 1 11377
mp 290 11378 1090
subst 842 1 0 1090 3523
mp 1559 11379 11380
intro 11381
mp 192 11375 11382
intro 11383
gen 11384
mp 345 11374 11385
intro 11386
= 8 229
imp 11388 89
all 11389
imp 11390 89
imp 11391 329
imp 290 11392
all 11393
imp 11394 333
imp 11395 89
imp 11396 89
imp 290 11397
imp 11398 89
imp 11399 89
all 11400
imp 11401 89
imp 341 11402
all 11403
imp 1593 329
imp 290 11405
all 11406
imp 11407 200
imp 11408 89
imp 11409 89
imp 290 11410
imp 11411 89
imp 11412 89
all 11413
imp 11414 89
ind 341
= 59 168
imp 11417 89
all 11418
imp 11419 89
imp 1593 11420
imp 290 11421
all 11422
imp 102 89
imp 11423 11424
imp 11425 89
imp 11426 89
imp 227 11427
imp 11428 89
spec 11413 193 1090
mp 227 1090 9779
= 223 0
imp 11432 89
all 11433
imp 11434 89
spec 181 0 1090
imp 108 290
imp 286 11437
all 11438
spec 125 51 1090
spec 11439 1 11440
spec 11438 0 11441
mp 290 11442 1090
mp 1593 11443 1090
mp 11435 11436 11444
intro 11445
dne 11446
intro 11447
intro 11448
gen 11449
mp 11423 1090 11450
mp 102 11451 5817
intro 11452
mp 11426 11431 11453
intro 11454
mp 11429 11430 11455
intro 11456
mp 11415 11416 11457
= 8 561
imp 11459 89
all 11460
imp 11461 89
imp 11462 329
imp 290 11463
all 11464
imp 11465 1304
imp 11466 89
imp 11467 89
imp 290 11468
imp 11469 89
imp 11470 89
all 11471
imp 11472 89
* 5 168
= 223 11474
imp 11475 89
all 11476
imp 11477 89
* 17 229
= 59 11479
imp 11480 89
all 11481
imp 11482 89
imp 11391 11483
imp 290 11484
all 11485
= 113 11474
imp 11487 89
all 11488
imp 11489 89
imp 11490 89
imp 11486 11491
imp 11492 89
imp 11493 89
imp 11478 11494
imp 11495 89
spec 11471 11060 1090
= 223 168
imp 11498 89
all 11499
imp 11500 89
spec 297 1 1090
spec 296 6 11502
mp 290 11503 1090
spec 227 5 1090
mp 11501 11504 11505
mp 11478 1090 11506
= 1 168
imp 11508 89
= 70 112
imp 11510 89
all 11511
imp 11512 89
= 70 148
imp 11514 89
all 11515
imp 11516 89
imp 11513 11517
spec 310 1 1090
spec 309 5 11519
spec 11518 168 11520
imp 370 419
imp 290 11522
spec 11523 1 1090
mp 290 11524 1090
spec 312 17 2773
spec 209 168 9081
mp 11391 11527 1090
mp 11509 11528 1090
mp 233 11526 11529
mp 325 11525 11530
mp 329 11521 11531
mp 11483 1090 11532
intro 11533
= 64 11474
spec 11481 5 1090
= 9202 11479
subst 842 1 168 1090 3523
* 1 229
= 234 11539
spec 66 168 1090
spec 11540 5 11541
subst 11537 168 1 11538 11542
mp 11535 11536 11543
intro 11544
mp 11483 1090 11545
intro 11546
mp 11509 11534 11547
intro 11548
dne 11549
intro 11550
intro 11551
gen 11552
mp 11486 1090 11553
= 8 11474
imp 11555 89
all 11556
imp 11557 89
spec 5120 1 5121
spec 6692 11060 11559
mp 121 11560 1090
spec 320 1 1090
spec 319 6 11562
mp 11501 11563 11505
mp 11558 11561 11564
mp 11490 11554 11565
intro 11566
mp 11493 11507 11567
intro 11568
mp 11496 11497 11569
intro 11570
intro 11571
mp 121 1090 1090
intro 11573
intro 11574
mp 334 1090 11575
intro 11576
dne 11577
mp 121 11572 11578
intro 11579
mp 332 1090 1090
intro 11581
intro 11582
mp 334 1090 11583
intro 11584
dne 11585
mp 332 11580 11586
intro 11587
mp 335 1090 1090
intro 11589
intro 11590
mp 337 1090 11591
intro 11592
dne 11593
mp 335 11588 11594
intro 11595
mp 337 1090 5280
intro 11597
dne 11598
mp 290 11596 11599
intro 11600
mp 338 11601 1090
mp 11473 1090 11602
intro 11603
gen 11604
mp 340 1090 11605
intro 11606
dne 11607
intro 11608
gen 11609
mp 11404 11458 11610
gen 11611
mp 343 11387 11612
intro 11613
+ 7233 1
= 11615 69
imp 11616 89
all 11617
imp 11618 89
= 25 7233
imp 11620 89
all 11621
imp 11622 89
= 113 8087
imp 11624 89
all 11625
imp 11626 89
+ 8087 1
= 11628 5
imp 11629 89
all 11630
imp 11631 89
imp 11632 121
imp 11627 11633
spec 6693 7230 6694
spec 11634 59 11635
= 5 7230
imp 2938 121
spec 110 5 1090
spec 11638 7230 11639
= 1 7233
refl 7230
law 11642
subst 11641 7230 5 7256 11643
mp 11637 11640 11644
mp 11623 11636 11645
= 11628 148
imp 11647 89
all 11648
imp 11649 89
imp 290 11650
imp 8904 11651
= 147 8098
imp 11653 89
all 11654
imp 11655 89
imp 108 11656
imp 6744 11657
all 11658
= 2645 112
imp 11660 89
all 11661
imp 11662 89
* 371 17
+ 11664 1
= 11665 148
imp 11666 89
all 11667
imp 11668 89
imp 108 11669
imp 11663 11670
all 11671
all 11672
spec 157 5 1090
spec 11673 5 11674
spec 11659 51 11675
spec 11652 1 11676
mp 5311 11677 5313
mp 290 11678 1090
mp 11619 11646 11679
intro 11680
gen 11681
gen 11682
mp 321 11614 11683
intro 11684
+ 9812 1
= 11686 9810
imp 11687 89
all 11688
imp 11689 89
= 7965 18
imp 11691 89
all 11692
imp 11693 89
imp 11694 6690
all 11695
spec 166 5 1090
spec 11696 1 11697
spec 164 51 11698
= 169 9810
imp 11700 89
all 11701
imp 11702 89
= 11686 168
imp 11704 89
all 11705
imp 11706 89
+ 8250 1
= 11708 229
imp 11709 89
all 11710
imp 11711 89
= 11708 5
imp 11713 89
all 11714
imp 11715 89
imp 1101 11716
imp 11712 11717
+ 7411 1
= 11719 17
imp 11720 89
all 11721
imp 11722 89
= 11719 5
imp 11724 89
all 11725
imp 11726 89
imp 108 11727
imp 11723 11728
all 11729
spec 125 9810 1090
spec 11730 6 11731
spec 11718 9842 11732
= 9810 6
imp 9814 11716
spec 110 9810 1090
spec 11735 6 11736
refl 6
law 11738
subst 11508 6 7398 9831 11739
subst 9814 7398 6 11740 9811
mp 11734 11737 11741
mp 11707 11733 11742
= 7 9810
imp 11744 89
all 11745
imp 11746 89
= 665 168
imp 11748 89
all 11749
imp 11750 89
imp 186 1101
imp 11751 11752
spec 4012 193 4013
spec 11753 9842 11754
mp 173 11755 1090
= 193 9842
imp 9841 186
spec 110 193 1090
spec 11758 9842 11759
subst 9845 9842 223 9844 9859
subst 9841 223 9842 11761 9861
mp 11757 11760 11762
mp 11747 11756 11763
mp 11703 11743 11764
mp 11690 11699 11765
intro 11766
gen 11767
gen 11768
mp 314 11685 11769
intro 11770
= 7744 355
imp 11772 89
all 11773
imp 11774 89
* 112 64
= 11776 69
spec 11773 64 1090
* 127 7897
= 11779 1
* 299 5
* 8098 17
= 11782 9202
refl 11781
law 11784
subst 11783 299 17 1090 11785
= 1 11782
spec 8607 1 8608
spec 8133 5 11788
subst 11787 11781 11776 11789 11785
subst 11780 11781 69 11786 11790
mp 11777 11778 11791
intro 11792
mp 11775 1090 11793
intro 11794
gen 11795
mp 302 1090 11796
intro 11797
dne 11798
intro 11799
gen 11800
gen 11801
gen 11802
mp 311 11771 11803
intro 11804
+ 9374 1
= 11806 69
imp 11807 89
all 11808
imp 11809 89
= 223 9374
imp 11811 89
all 11812
imp 11813 89
= 11806 5
imp 11815 89
all 11816
imp 11817 89
imp 11818 290
imp 11814 11819
spec 11439 9374 11440
spec 11820 59 11821
= 51 9374
= 51 1
imp 11824 290
spec 110 51 1090
spec 11825 9374 11826
= 1 9374
refl 9374
law 11829
subst 11828 9374 51 9389 11830
mp 11823 11827 11831
mp 11814 11822 11832
= 11806 148
imp 11834 89
all 11835
imp 11836 89
imp 290 11837
imp 496 11838
= 6763 8098
imp 11840 89
all 11841
imp 11842 89
imp 108 11843
imp 366 11844
all 11845
spec 6778 5 6779
spec 11846 51 11847
spec 11839 1 11848
mp 286 11849 1090
mp 290 11850 1090
mp 11810 11833 11851
intro 11852
intro 11853
gen 11854
gen 11855
mp 298 11805 11856
intro 11857
imp 262 89
all 11859
= 5835 17
imp 11861 89
all 11862
imp 11863 89
imp 11864 89
imp 616 11865
imp 11866 89
imp 11867 89
all 11868
imp 11869 89
* 193 5
spec 246 11871 1090
spec 11870 17 11872
imp 624 89
all 11874
imp 11875 89
spec 11874 1 1090
imp 5842 624
* 384 1
+ 11879 5
= 11880 515
imp 11881 89
all 11882
imp 11883 89
imp 11884 89
imp 1116 11885
imp 11886 89
imp 11887 1125
all 11888
= 255 522
imp 11890 89
all 11891
imp 11892 89
imp 11893 89
imp 253 11894
imp 11895 89
imp 11896 1136
all 11897
all 11898
spec 275 112 1090
spec 11899 17 11900
spec 11889 5 11901
spec 11878 1 11902
mp 262 11903 1090
mp 271 11877 11904
intro 11905
mp 11876 1090 11906
intro 11907
gen 11908
mp 11860 11873 11909
intro 11910
dne 11911
gen 11912
gen 11913
gen 11914
mp 282 11858 11915
intro 11916
mp 261 1090 5981
intro 11918
dne 11919
mp 253 1090 11920
mp 259 1090 1090
intro 11922
intro 11923
mp 261 1090 11924
intro 11925
dne 11926
spec 467 1 1090
= 1 5994
subst 11929 255 127 1090 6004
subst 3300 255 264 6005 11930
mp 265 11928 11931
intro 11932
mp 469 1090 11933
intro 11934
gen 11935
mp 258 11927 11936
intro 11937
dne 11938
mp 268 11921 11939
intro 11940
intro 11941
gen 11942
gen 11943
gen 11944
gen 11945
mp 276 11917 11946
intro 11947
= 235 168
imp 11949 89
all 11950
imp 11951 89
imp 11952 89
imp 233 11953
imp 11954 89
imp 11955 89
all 11956
imp 11957 89
imp 245 11958
all 11959
+ 10596 5
= 11961 0
imp 11962 89
all 11963
imp 11964 89
imp 11965 89
imp 3923 11966
imp 11967 89
imp 11968 89
all 11969
imp 11970 89
ind 245
+ 58 0
= 11973 0
imp 11974 89
all 11975
imp 11976 89
imp 11977 89
imp 227 11978
imp 11979 89
spec 11969 0 1090
* 193 0
+ 11982 0
= 11983 0
spec 11975 0 1090
* 6 0
+ 11986 0
= 11987 1
mul0 193
law 11989
add0 11982
law 11991
subst 11988 11982 0 11990 11992
mp 11984 11985 11993
intro 11994
mp 11977 11431 11995
intro 11996
mp 11980 11981 11997
intro 11998
mp 11971 11972 11999
+ 571 5
= 12001 229
imp 12002 89
all 12003
imp 12004 89
imp 12005 89
imp 920 12006
imp 12007 89
imp 12008 89
all 12009
imp 12010 89
mp 239 1090 1090
intro 12012
intro 12013
mp 241 1090 12014
intro 12015
dne 12016
+ 6042 5
= 12018 561
imp 12019 89
all 12020
imp 12021 89
imp 12022 89
imp 2772 12023
imp 12024 89
imp 12025 89
all 12026
imp 12027 89
= 6 229
imp 12029 89
s 168
+ 12031 1
= 12032 561
imp 12033 89
all 12034
imp 12035 89
+ 571 168
= 12037 229
imp 12038 89
all 12039
imp 12040 89
imp 12041 89
imp 12036 12042
imp 12043 89
spec 12026 6 1090
imp 9809 89
s 229
+ 12047 1
= 12048 5
imp 12049 89
all 12050
imp 12051 89
imp 12046 12052
imp 1101 12053
spec 210 6 1090
spec 12054 229 12055
mp 1629 12056 1090
mp 12030 12057 1090
mp 12036 1090 12058
+ 234 6
= 12060 168
spec 12039 1 1090
+ 568 168
= 12063 1
s 235
s 6026
= 12066 193
refl 12065
law 12068
subst 12067 235 17 1090 12069
addS 234 5
law 12071
subst 12064 12065 168 12070 12072
mp 12061 12062 12073
intro 12074
mp 12041 12059 12075
intro 12076
mp 12044 12045 12077
intro 12078
mp 12028 1090 12079
intro 12080
+ 571 0
= 12082 229
imp 12083 89
all 12084
imp 12085 89
imp 12086 89
imp 6752 12087
imp 12088 89
spec 12026 0 1090
spec 227 112 1090
mp 6752 1090 12091
* 229 193
+ 12093 0
= 12094 168
spec 12084 193 1090
+ 6456 0
= 12097 1
+ 234 229
= 6300 1
+ 64 1
+ 64 168
= 12101 12102
= 1 561
subst 11508 6 229 1090 11739
refl 229
law 12106
subst 12104 229 6 12105 12107
+ 58 6
refl 12109
law 12110
subst 12103 6 229 12108 12111
subst 12100 12060 168 12073 12112
mulS 229 1
law 12114
add0 12093
law 12116
subst 12098 12093 12099 12115 12117
subst 12098 12099 168 12113 12118
mp 12095 12096 12119
intro 12120
mp 12086 12092 12121
intro 12122
mp 12089 12090 12123
intro 12124
mp 12028 1090 12125
intro 12126
mp 12030 12081 12127
intro 12128
dne 12129
mp 12028 1090 12130
intro 12131
gen 12132
mp 238 12017 12133
intro 12134
dne 12135
intro 12136
mp 241 1090 6189
intro 12138
dne 12139
mp 233 12137 12140
mp 12011 1090 12141
intro 12142
gen 12143
mp 244 1090 12144
intro 12145
dne 12146
intro 12147
gen 12148
mp 11960 12000 12149
gen 12150
mp 247 11948 12151
intro 12152
imp 97 227
spec 175 0 1090
spec 12154 1 12155
mp 97 12156 1577
gen 12157
mp 228 12153 12158
intro 12159
imp 842 89
spec 209 5 9081
imp 333 325
spec 206 5 1090
spec 12163 1 12164
mp 200 12165 1090
mp 204 12162 12166
spec 11638 1 11639
subst 842 1 5 1090 3523
mp 104 12168 12169
mp 108 1090 12170
intro 12171
mp 12161 12167 12172
intro 12173
gen 12174
gen 12175
mp 222 12160 12176
intro 12177
spec 4012 1 4013
spec 1103 5 12179
spec 3595 1 3596
mp 108 12181 1090
mp 187 12182 1090
mp 186 12180 12183
mp 204 12184 1090
mp 3998 3999 12185
intro 12186
dne 12187
intro 12188
intro 12189
gen 12190
gen 12191
mp 215 12178 12192
intro 12193
mp 192 11375 1090
spec 1365 1 1090
+ 561 5
= 12197 1
= 1 133
refl 135
law 12200
subst 12199 135 17 1090 12201
subst 891 17 135 12202 1595
= 12197 128
+ 51 5127
+ 112 193
+ 127 6
= 1 12207
= 12207 1
+ 112 223
+ 127 7398
= 12211 1
+ 51 113
+ 51 4932
= 12214 223
spec 7636 1 7637
refl 12213
law 12217
subst 12215 113 5127 12216 12218
+ 127 223
+ 51 128
= 12220 12221
spec 7648 51 7649
spec 12222 1 12223
subst 12212 12213 12205 12219 12224
= 12207 128
refl 12206
law 12227
subst 12226 193 223 9861 12228
subst 12209 12210 12205 12225 12229
subst 12208 12206 12205 12230 12228
+ 8042 1
+ 7379 5
= 12233 1
+ 7379 1
= 12235 12221
spec 9249 112 9250
spec 12236 1 12237
subst 12234 12213 12205 12219 12238
= 12197 13
refl 665
law 12241
subst 12240 229 8042 8268 12242
subst 12198 12232 12205 12239 12243
subst 12198 12205 12206 12231 12244
subst 12204 193 5 10613 12245
subst 12198 135 17 12203 12246
mp 1094 12196 12247
intro 12248
mp 1367 1090 12249
intro 12250
gen 12251
mp 196 12195 12252
intro 12253
dne 12254
mp 1097 1090 12255
intro 12256
= 112 113
= 1 8254
refl 9817
law 12260
subst 12259 9817 17 10230 12261
subst 12258 0 1 11380 12262
subst 1391 25 5 1090 12263
mp 37 1090 12264
intro 12265
dne 12266
mp 1097 1090 12267
intro 12268
mp 192 12257 12269
intro 12270
dne 12271
mp 1097 1090 12272
intro 12273
gen 12274
mp 107 1090 12275
intro 12276
dne 12277
intro 12278
intro 12279
gen 12280
gen 12281
mp 211 12194 12282
intro 12283
imp 186 89
= 8 168
imp 12286 89
all 12287
imp 12288 89
imp 12285 12289
all 12290
imp 206 12291
all 12292
imp 97 89
imp 12294 1593
all 12295
ind 206
mp 97 1090 1577
intro 12298
dne 12299
intro 12300
gen 12301
mp 12296 12297 12302
= 25 229
imp 12304 89
all 12305
imp 12306 89
spec 175 1 1090
spec 174 17 12308
imp 1304 370
spec 12310 1 1090
= 562 6
imp 12312 89
all 12313
imp 12314 89
imp 635 12315
spec 175 17 1090
spec 12316 1 12317
mp 121 12318 1090
subst 1396 193 5 10613 12319
mp 1097 1090 12320
intro 12321
mp 333 12311 12322
mp 325 12309 12323
subst 11462 193 5 10613 12324
mp 12307 1090 12325
intro 12326
gen 12327
mp 196 12195 12328
intro 12329
dne 12330
mp 12289 1090 12331
intro 12332
spec 97 6 1090
subst 11391 0 1 11380 12334
mp 12289 1090 12335
intro 12336
mp 192 12333 12337
intro 12338
dne 12339
intro 12340
gen 12341
intro 12342
gen 12343
mp 12293 12303 12344
mp 207 12284 12345
intro 12346
= 193 0
imp 12348 89
= 6 193
imp 12350 89
all 12351
imp 12352 89
imp 12349 12353
imp 198 12354
all 12355
= 0 0
imp 12357 89
= 0 193
imp 12359 89
all 12360
imp 12361 89
imp 12358 12362
ind 198
mp 12357 1090 1569
intro 12365
dne 12366
intro 12367
mp 12363 12364 12368
= 193 193
spec 12351 1 1090
refl 193
law 12372
mp 12370 12371 12373
intro 12374
intro 12375
intro 12376
gen 12377
mp 12356 12369 12378
mp 199 12347 12379
intro 12380
mp 186 12180 1090
spec 110 1 1090
spec 109 5 12383
subst 839 5 1 1090 3561
mp 842 12384 12385
mp 204 12382 12386
mp 3998 3999 12387
intro 12388
intro 12389
gen 12390
gen 12391
mp 190 12381 12392
intro 12393
nz 1
law 12395
+ 5 193
= 12397 9815
+ 1 6
= 12399 9847
= 6 0
imp 12400 12401
+ 1 168
= 12403 13
= 168 5
imp 12404 12405
all 12406
spec 46 193 1090
spec 12407 0 12408
spec 12402 5 12409
+ 17 6
= 12411 1
= 1 9817
refl 9815
law 12414
subst 12413 9815 5 9821 12415
subst 9793 5 9815 12416 1090
+ 17 7398
= 12418 1
+ 17 223
= 12420 9803
spec 7489 51 7490
spec 12421 1 12422
subst 12419 8734 9790 9801 12423
= 12411 25
refl 12397
law 12426
subst 12425 193 223 9861 12427
subst 12412 8733 9790 12424 12428
subst 12412 9790 7 9836 12429
subst 12412 7 9815 12417 12430
mp 12398 12410 12431
mp 12348 12396 12432
mp 89 1090 12433
intro 12434
gen 12435
mp 179 1090 12436
intro 12437
dne 12438
intro 12439
gen 12440
mp 182 12394 12441
intro 12442
spec 11749 1 1090
+ 229 5
= 12445 193
= 1 135
refl 25
law 12448
subst 12447 25 5 1090 12449
subst 839 5 25 12450 3561
= 12445 1
+ 51 42
s 25
s 135
= 1 12455
= 12455 1
+ 42 51
+ 5 112
+ 12459 51
= 12460 1
+ 1 9794
spec 8735 17 8737
+ 1 9812
+ 5 8250
= 12465 8
refl 12464
law 12467
subst 12466 9812 9794 10225 12468
+ 12459 1
= 12470 7487
spec 22 17 7179
spec 12471 51 12472
subst 12461 12464 12462 12469 12473
subst 12461 12462 12453 12463 12474
s 42
= 1 12460
+ 42 0
s 12478
+ 12459 0
s 12480
= 12481 193
add0 42
law 12483
refl 12479
law 12485
subst 12482 12478 42 12484 12486
addS 42 0
law 12488
subst 12461 12479 12476 12487 12489
refl 12458
law 12491
subst 12477 12458 12476 12490 12492
= 12455 193
spec 5128 1 5129
refl 12454
law 12496
subst 12494 25 42 12495 12497
subst 12457 12476 12458 12493 12498
subst 12457 12458 12453 12475 12499
subst 12456 12454 12453 12500 12497
+ 8042 5
= 12502 1
+ 51 135
= 12504 223
refl 9803
law 12506
subst 12505 25 42 12495 12507
= 12232 12213
spec 9249 17 9250
spec 12509 1 12510
subst 12503 9803 12453 12508 12511
= 12445 13
refl 169
law 12514
subst 12513 168 9794 10240 12515
subst 12452 9802 12453 12512 12516
subst 12452 12453 12454 12501 12517
subst 12446 25 5 12451 12518
mp 170 12444 12519
intro 12520
mp 11751 1090 12521
intro 12522
gen 12523
mp 107 1090 12524
intro 12525
dne 12526
intro 12527
gen 12528
gen 12529
mp 176 12443 12530
intro 12531
spec 130 1 1090
+ 113 5
= 12534 18
= 7965 113
= 4932 112
imp 12536 12537
= 4795 8
= 4794 5
imp 12539 12540
all 12541
spec 40 113 1090
spec 12542 17 12543
spec 12538 5 12544
+ 4932 17
= 12546 1
+ 1 12459
+ 133 5
= 1 12549
= 12549 1
+ 17 127
+ 12552 5
= 12553 1
+ 5 5127
spec 32 112 7505
+ 17 4932
= 12557 25
refl 7487
law 12559
subst 12558 113 5127 12216 12560
+ 12552 1
+ 17 128
= 12562 12563
spec 7136 112 7137
spec 12564 1 12565
subst 12554 7487 12555 12561 12566
subst 12554 12555 12548 12556 12567
= 12549 13
spec 7636 5 7637
refl 159
law 12571
subst 12569 135 12459 12570 12572
subst 12551 12470 12548 12568 12573
subst 12550 159 12548 12574 12572
+ 5127 5
+ 5 127
+ 12577 17
= 12578 1
+ 1 135
+ 5 133
= 12581 8
refl 12580
law 12583
subst 12582 135 12459 12570 12584
+ 12577 1
= 12586 7657
spec 22 112 7179
spec 12587 5 12588
subst 12579 12580 12548 12585 12589
= 12546 42
refl 12534
law 12592
subst 12591 113 5127 12216 12593
subst 12547 12576 12548 12590 12594
subst 12547 12548 159 12575 12595
subst 12547 159 18 1090 12596
mp 12535 12545 12597
mp 114 12533 12598
intro 12599
mp 132 1090 12600
intro 12601
gen 12602
mp 162 1090 12603
intro 12604
dne 12605
intro 12606
gen 12607
gen 12608
gen 12609
mp 167 12532 12610
intro 12611
* 371 112
+ 12613 1
= 12614 146
imp 12615 89
all 12616
imp 12617 89
* 515 127
+ 12619 1
= 12620 12613
imp 12621 89
all 12622
imp 12623 89
+ 7873 7744
+ 12613 12625
= 12626 146
spec 12622 12625 1090
+ 7898 64
+ 12619 12629
= 12630 8391
= 1 7020
refl 478
law 12633
subst 12632 478 127 1090 12634
subst 773 127 478 12635 5997
* 7020 5
+ 7898 12637
+ 12619 12638
* 7020 1
= 12639 12640
= 1 4932
refl 113
law 12643
subst 12642 113 17 1090 12644
subst 891 17 113 12645 1595
= 12639 1
+ 7873 8013
+ 7060 12648
+ 64 12649
* 478 113
* 7020 4932
= 1 12652
= 12652 1
+ 5 371
* 12655 5127
+ 17 515
* 12657 12577
= 12658 1
+ 64 7873
+ 7060 8013
+ 12660 12661
+ 7897 7898
* 127 515
+ 7079 12664
+ 12663 12665
= 12666 1
+ 7873 12661
+ 64 12668
+ 7898 12665
+ 7897 12670
= 12671 7916
+ 7898 7106
+ 7079 9234
= 12673 12674
spec 10284 7060 10285
spec 12675 8013 12676
refl 12669
law 12678
subst 12672 12668 12649 12677 12679
+ 12663 1
+ 7897 9234
= 12681 12682
spec 8033 7873 8034
spec 12683 12661 12684
subst 12667 12669 12650 12680 12685
* 5 5127
* 371 5127
+ 12687 12688
* 17 12577
* 515 12577
+ 12690 12691
= 12692 1
+ 12660 12688
+ 12663 12691
= 12695 12681
= 12691 1
+ 7395 12613
+ 7717 12619
= 12699 1
+ 7060 12613
+ 7079 12619
= 12702 7106
spec 7724 112 7725
refl 12701
law 12705
subst 12703 12613 8013 12704 12706
+ 1 12619
= 12699 12708
refl 12698
law 12710
subst 12709 7395 7060 7726 12711
subst 12700 12701 12661 12707 12712
* 515 8
+ 7717 7723
= 12714 12715
* 522 8
* 522 5
+ 12718 10428
= 12717 12719
all 12720
spec 74 371 1090
spec 12721 1 12722
spec 12716 112 12723
subst 12697 12698 12661 12713 12724
refl 12694
law 12726
subst 12696 12688 12661 12725 12727
+ 1 12691
= 12692 12729
= 12690 1
+ 59 7873
+ 69 7898
= 12733 10104
refl 12732
law 12735
subst 12734 59 64 9294 12736
spec 7247 1 7248
spec 72 112 12738
subst 12731 12732 12660 12737 12739
refl 12689
law 12741
subst 12730 12687 12660 12740 12742
subst 12693 12694 12662 12728 12743
* 12657 1
+ 70 7723
= 12745 12746
* 135 1
+ 299 59
= 12748 12749
all 12750
spec 80 5 1090
spec 12751 371 12752
spec 12747 5127 12753
subst 12659 12689 12662 12744 12754
subst 12659 12662 12650 12686 12755
* 12655 113
* 12657 4932
= 12758 12745
refl 12757
law 12760
subst 12759 113 5127 12216 12761
* 1 4932
= 12652 12763
spec 7341 5 7342
refl 12651
law 12766
subst 12764 478 12655 12765 12767
subst 12654 12757 12656 12762 12768
subst 12654 12656 12650 12756 12769
subst 12653 12651 12650 12770 12767
+ 7060 7873
+ 64 12772
+ 8013 12773
+ 7079 7898
+ 7897 12775
+ 12664 12776
= 12777 1
+ 8013 12772
+ 64 12779
+ 12664 12775
+ 7897 12781
= 12782 7916
= 12781 1
+ 8013 7873
+ 7060 12785
+ 12664 7898
+ 7079 12787
= 12788 7106
+ 12664 1
+ 1 12664
= 12790 12791
spec 15 8013 1090
spec 12792 7873 12793
refl 12786
law 12795
subst 12789 12785 12648 12794 12796
+ 12664 7106
+ 7079 12790
= 12798 12799
* 371 522
+ 12801 8
+ 12801 1
+ 5 12803
= 12802 12804
all 12805
spec 34 8013 1090
spec 12806 7060 12807
spec 12800 7873 12808
subst 12784 12786 12649 12797 12809
refl 12780
law 12811
subst 12783 12779 12649 12810 12812
+ 12664 7916
+ 7897 12790
= 12814 12815
spec 12806 64 12807
spec 12816 12772 12817
subst 12778 12780 12650 12813 12818
* 478 1
+ 7873 12820
+ 8013 12821
+ 12664 12638
= 12823 12790
= 12638 1
+ 64 7060
+ 7873 12826
+ 7897 7079
+ 7898 12828
= 12829 1
+ 7873 7060
+ 64 12831
+ 7898 7079
+ 7897 12833
= 12834 7916
spec 10105 7060 10106
refl 12832
law 12837
subst 12835 12831 12772 12836 12838
+ 7898 7916
= 12840 12682
spec 10284 64 10285
spec 12841 7060 12842
subst 12830 12832 12773 12839 12843
= 12638 9234
= 12637 1
* 12655 1
* 12657 5
= 12848 1
+ 59 7395
+ 69 7717
= 12851 1
+ 64 7395
+ 7897 7717
= 12854 7916
refl 12853
law 12856
subst 12855 7395 7060 7726 12857
= 12851 7730
refl 12850
law 12860
subst 12859 59 64 9294 12861
subst 12852 12853 12826 12858 12862
spec 12747 1 12753
subst 12849 12850 12826 12863 12864
= 12637 64
refl 12820
law 12867
subst 12866 478 12655 12765 12868
subst 12846 12847 12826 12865 12869
refl 12821
law 12871
subst 12845 12820 12826 12870 12872
subst 12825 12827 12773 12844 12873
refl 12822
law 12875
subst 12824 12821 12773 12874 12876
+ 1 12638
= 12639 12878
+ 12613 12821
refl 12880
law 12881
subst 12879 12613 8013 12704 12882
subst 12647 12822 12774 12877 12883
subst 12647 12774 12650 12819 12884
subst 12647 12650 12651 12771 12885
subst 12641 113 17 12646 12886
subst 12631 478 127 12636 12887
mp 12627 12628 12888
intro 12889
mp 12624 1090 12890
intro 12891
gen 12892
mp 116 1090 12893
intro 12894
dne 12895
mp 12618 1090 12896
intro 12897
gen 12898
mp 131 1090 12899
intro 12900
dne 12901
intro 12902
intro 12903
gen 12904
gen 12905
gen 12906
gen 12907
mp 158 12612 12908
intro 12909
+ 371 112
+ 12911 1
= 12912 133
imp 12913 89
all 12914
imp 12915 89
+ 515 127
+ 12917 1
= 12918 12911
imp 12919 89
all 12920
imp 12921 89
+ 12911 8
= 12923 133
spec 12920 8 1090
+ 12917 18
= 12926 5127
+ 7020 1
= 12926 12928
= 12926 1
+ 112 371
+ 5 12931
+ 1 12932
+ 478 113
+ 7020 4932
= 1 12935
= 12935 1
+ 12655 5127
+ 12657 12577
= 12939 1
+ 1 12931
+ 5 12941
spec 32 12931 7505
+ 371 5127
+ 5 12944
+ 515 12577
+ 17 12946
= 12947 25
= 12946 1
+ 1 12911
+ 5 12917
= 12951 8
spec 7341 112 7342
refl 12950
law 12954
subst 12952 12911 12931 12953 12955
+ 515 8
+ 5 2050
= 12957 12958
+ 522 8
+ 5 2055
= 12960 12961
all 12962
spec 34 371 1090
spec 12963 1 12964
spec 12959 112 12965
subst 12949 12950 12941 12956 12966
refl 12945
law 12968
subst 12948 12944 12941 12967 12969
+ 12657 1
+ 17 2050
= 12971 12972
spec 7136 371 7137
spec 12973 5127 12974
subst 12940 12945 12942 12970 12975
subst 12940 12942 12933 12943 12976
+ 12655 113
+ 12657 4932
= 12979 12971
refl 12978
law 12981
subst 12980 113 5127 12216 12982
+ 1 4932
= 12935 12984
refl 12934
law 12986
subst 12985 478 12655 12765 12987
subst 12937 12978 12938 12983 12988
subst 12937 12938 12933 12977 12989
subst 12936 12934 12933 12990 12987
+ 12931 13
+ 127 515
+ 12993 7188
= 12994 1
+ 1 12655
+ 112 12996
+ 5 12657
+ 127 12998
= 12999 1
+ 112 12655
+ 1 13001
+ 127 12657
+ 5 13003
= 13004 8
+ 127 25
= 13006 12563
spec 7648 5 7649
spec 13007 371 13008
refl 13002
law 13010
subst 13005 13001 12932 13009 13011
spec 7658 12655 7659
subst 13000 13002 12933 13012 13013
+ 371 13
+ 112 13015
+ 515 7188
+ 127 13017
= 13018 128
= 13017 1
+ 1 478
+ 5 7020
= 13022 8
refl 13021
law 13024
subst 13023 478 12655 12765 13025
spec 12959 5 12965
subst 13020 13021 12996 13026 13027
refl 13016
law 13029
subst 13019 13015 12996 13028 13030
+ 12993 1
+ 127 2050
= 13032 13033
+ 478 1
= 13035 7645
all 13036
spec 23 112 1090
spec 13037 371 13038
spec 13034 13 13039
subst 12995 13016 12997 13031 13040
subst 12995 12997 12933 13014 13041
+ 12931 8
+ 12993 18
= 13044 13032
refl 13043
law 13046
subst 13045 8 13 7447 13047
+ 1 18
= 12926 13049
refl 12923
law 13051
subst 13050 12911 12931 12953 13052
subst 12930 13043 12992 13048 13053
subst 12930 12992 12933 13042 13054
subst 12930 12933 12934 12991 13055
subst 12929 113 17 12646 13056
subst 12927 478 127 12636 13057
mp 12924 12925 13058
intro 13059
mp 12922 1090 13060
intro 13061
gen 13062
mp 116 1090 13063
intro 13064
dne 13065
mp 12916 1090 13066
intro 13067
gen 13068
mp 131 1090 13069
intro 13070
dne 13071
intro 13072
intro 13073
gen 13074
gen 13075
gen 13076
gen 13077
mp 145 12910 13078
intro 13079
= 7656 17
spec 11661 8 1090
+ 371 18
= 13083 1
= 13083 13
= 1 4794
subst 13086 4932 112 1090 4939
subst 971 112 4932 13087 1624
+ 1 12577
+ 4794 5
= 1 13090
= 13090 1
+ 5124 5
= 13093 1
+ 5 6028
spec 32 127 7505
+ 17 478
= 13097 25
spec 7412 1 7413
refl 7657
law 13100
subst 13098 128 6028 13099 13101
+ 5124 1
+ 17 2645
= 13103 13104
spec 7136 127 7137
spec 13105 1 13106
subst 13094 7657 13095 13102 13107
subst 13094 13095 13089 13096 13108
= 13090 13
spec 7412 5 7413
refl 7965
law 13112
subst 13110 4932 12577 13111 13113
subst 13092 12586 13089 13109 13114
subst 13091 7965 13089 13115 13113
+ 127 13
+ 371 7188
= 13118 1
+ 5 4794
= 13120 8
refl 12984
law 13122
subst 13121 4932 12577 13111 13123
all 12959
spec 34 127 1090
spec 13125 1 13126
spec 7647 5 13127
subst 13119 12984 13089 13124 13128
= 13083 2645
refl 7656
law 13131
subst 13130 8 13 7447 13132
subst 13084 13117 13089 13129 13133
subst 13084 13089 7965 13116 13134
subst 13085 4932 112 13088 13135
subst 13084 113 17 12646 13136
mp 13081 13082 13137
intro 13138
mp 11663 1090 13139
intro 13140
gen 13141
mp 116 1090 13142
intro 13143
dne 13144
mp 6690 1090 13145
intro 13146
gen 13147
mp 116 1090 13148
intro 13149
dne 13150
intro 13151
intro 13152
gen 13153
gen 13154
gen 13155
mp 126 13080 13156
intro 13157
= 9815 1
spec 106 0 1090
= 9817 1
subst 13161 5 1 1090 9821
mp 13159 13160 13162
intro 13163
intro 13164
gen 13165
gen 13166
mp 111 13158 13167
intro 13168
= 9842 193
spec 100 51 1090
= 1 6
subst 13172 193 223 9861 12373
subst 9846 223 193 13173 9844
mp 13170 13171 13174
intro 13175
gen 13176
mp 103 13169 13177
intro 13178
spec 95 1 1090
spec 3 1 1090
mp 3 13180 13181
intro 13182
gen 13183
mp 98 13179 13184
intro 13185
= 9847 1
spec 90 0 1090
mp 13187 13188 9851
intro 13189
gen 13190
mp 93 13186 13191
intro 13192
* 69 193
* 5 193
* 17 13195
= 13194 13196
imp 84 13197
all 13198
* 59 0
* 1 0
* 5 13201
= 13200 13202
ind 84
* 69 0
= 13205 1
* 5 0
* 17 0
= 13208 70
= 1 13207
mul0 1
law 13211
refl 13201
law 13213
subst 13210 13201 0 13212 13214
refl 13207
law 13216
subst 13209 0 13201 13215 13217
= 1 13208
mul0 5
law 13220
subst 13219 13207 0 13221 13217
subst 1559 13207 13202 13218 13222
mul0 59
law 13224
subst 13206 0 13202 13223 13225
mp 13203 13204 13226
* 355 6
= 13228 1
+ 82 69
* 355 5
+ 13231 355
= 13232 1
+ 83 69
+ 10535 355
= 13235 1
+ 59 5
* 17 13237
+ 69 17
* 112 13239
= 13240 299
* 17 6
= 1 13242
mulS 5 1
law 13244
refl 13195
law 13246
subst 13243 13195 13237 13245 13247
refl 13238
law 13249
subst 13241 13237 13195 13248 13250
= 1 13240
+ 69 1
* 112 13253
+ 10535 299
= 13254 13255
spec 8101 59 8102
spec 13256 5 13257
subst 13252 13238 13234 13258 13250
subst 13236 13238 13196 13251 13259
= 13232 9599
refl 13230
law 13262
subst 13261 82 83 1090 13263
subst 13233 13234 13196 13260 13264
mulS 69 1
law 13266
subst 13229 13230 13196 13265 13267
intro 13268
gen 13269
mp 13199 13227 13270
gen 13271
gen 13272
mp 87 13193 13273
intro 13274
+ 112 17
* 13276 5
= 13277 1
* 1 18
* 5 13276
= 13280 1
+ 9202 64
+ 7873 7897
= 13283 1
+ 70 64
+ 148 7897
+ 148 1
= 13286 13287
spec 66 1 1090
spec 65 5 13289
refl 13285
law 13291
subst 13288 64 59 13290 13292
+ 1 7897
= 13283 13294
spec 65 17 13289
refl 13282
law 13297
subst 13295 9202 70 13296 13298
subst 13284 13285 77 13293 13299
* 5 113
+ 7873 59
= 13301 13302
spec 73 17 7284
spec 13303 5 13304
subst 13281 13282 77 13300 13305
* 13276 1
* 1 13276
= 13307 13308
spec 66 18 1090
spec 13309 1 13310
subst 13278 13279 77 13306 13311
gen 13312
gen 13313
gen 13314
mp 81 13275 13315
intro 13316
* 17 12397
* 17 193
+ 69 13319
= 13318 13320
imp 72 13321
all 13322
* 5 9847
+ 59 13207
= 13324 13325
ind 72
* 17 9815
= 13328 1
= 69 1
+ 59 0
+ 69 0
= 13332 13253
refl 13331
law 13334
subst 13333 0 13207 13222 13335
= 1 13332
add0 59
law 13338
subst 13337 13331 59 13339 13335
subst 13330 13331 13325 13336 13340
= 13328 70
refl 13324
law 13343
subst 13342 9847 1 9851 13344
subst 13329 59 13325 13341 13345
mp 13326 13327 13346
* 112 12411
= 13348 1
* 17 9
s 18
* 112 13351
= 13352 1
+ 68 17
* 112 18
+ 13355 112
= 13356 1
+ 71 17
+ 355 148
+ 13359 112
= 13360 1
+ 70 17
+ 69 13362
+ 148 112
+ 355 13364
+ 355 1
= 13365 13366
* 112 6
= 1 13368
mulS 17 1
law 13370
refl 13319
law 13372
subst 13369 13319 13362 13371 13373
refl 13363
law 13375
subst 13367 13362 13319 13374 13376
+ 13359 1
+ 355 13287
= 13378 13379
+ 7868 5
+ 13381 1
+ 7868 8
= 13382 13383
all 13384
spec 23 69 1090
spec 13385 70 13386
spec 13380 17 13387
subst 13361 13363 13320 13377 13388
= 13356 5127
refl 13354
law 13391
subst 13390 68 71 1090 13392
subst 13357 13358 13320 13389 13393
mulS 17 8
law 13395
subst 13353 13354 13320 13394 13396
= 13348 299
addS 5 1
law 13399
refl 13318
law 13401
subst 13398 12397 9 13400 13402
subst 13349 13350 13320 13397 13403
intro 13404
gen 13405
mp 13323 13347 13406
gen 13407
gen 13408
mp 75 13317 13409
intro 13410
= 13195 11871
imp 65 13412
all 13413
= 13201 48
ind 65
= 13207 1
* 0 5
= 1 13418
spec 49 1 1090
refl 48
law 13421
subst 13419 48 0 13420 13422
subst 13417 0 48 13423 13212
mp 13415 13416 13424
= 13242 1
= 13239 1
+ 64 5
* 6 17
= 1 13429
spec 62 1 1090
spec 61 5 13431
refl 11871
law 13433
subst 13430 11871 13428 13432 13434
= 13239 42
refl 13237
law 13437
subst 13436 59 64 1090 13438
subst 13427 13428 11871 13435 13439
subst 13426 13237 11871 13440 13245
intro 13441
gen 13442
mp 13414 13425 13443
gen 13444
mp 67 13411 13445
intro 13446
* 6 193
+ 13195 193
= 13448 13449
imp 61 13450
all 13451
+ 13201 0
= 11982 13453
ind 61
= 11986 1
+ 13207 0
= 1 13457
add0 13201
law 13459
refl 13453
law 13461
subst 13458 13453 13201 13460 13462
subst 1559 13201 13453 13463 13215
subst 13456 0 13453 13464 11990
mp 13454 13455 13465
* 168 6
= 13467 1
+ 10069 168
= 13469 1
+ 60 6
+ 69 5
+ 13472 168
= 13473 1
+ 60 5
s 13475
+ 13472 17
s 13477
= 13478 1
+ 13237 1
s 13480
+ 13239 5
s 13482
= 13483 1
+ 13237 193
+ 13239 6
= 13486 12399
refl 13485
law 13488
subst 13487 13237 13195 13248 13489
= 1 13486
addS 13237 1
law 13492
subst 13491 13485 13481 13493 13489
subst 13484 13485 13449 13490 13494
= 13478 193
+ 13472 1
+ 13253 5
= 13497 13498
+ 448 1
+ 13366 5
= 13500 13501
all 13502
spec 29 59 1090
spec 13503 1 13504
spec 13499 5 13505
refl 13476
law 13507
subst 13496 13475 13480 13506 13508
subst 13479 13481 13449 13495 13509
addS 60 5
law 13511
subst 13474 13476 13449 13510 13512
= 13469 12403
subst 13514 58 60 1090 12111
subst 13470 13471 13449 13513 13515
mulS 6 1
law 13517
subst 13468 12109 13449 13516 13518
intro 13519
gen 13520
mp 13452 13466 13521
gen 13522
mp 63 13447 13523
intro 13524
* 51 193
= 13526 193
imp 56 13527
all 13528
* 51 0
= 13530 0
ind 56
mul0 51
law 13533
mp 13531 13532 13534
* 51 6
= 13536 1
+ 55 51
+ 7706 51
= 13539 1
+ 55 0
s 13541
+ 7706 0
s 13543
= 13544 1
s 55
s 7706
= 13547 193
refl 13546
law 13549
subst 13548 55 1 1090 13550
= 13544 193
add0 55
law 13553
refl 13542
law 13555
subst 13552 13541 55 13554 13556
subst 13545 13546 193 13551 13557
addS 55 0
law 13559
subst 13540 13542 193 13558 13560
mulS 51 1
law 13562
subst 13537 13538 193 13561 13563
intro 13564
gen 13565
mp 13529 13535 13566
mp 57 13525 13567
intro 13568
= 7230 1
+ 13201 1
+ 13207 5
= 13572 1
= 13572 13
refl 13571
law 13575
subst 13574 13201 0 13212 13576
subst 13573 2 1 13181 13577
mulS 1 0
law 13579
subst 13570 13571 1 13578 13580
gen 13581
mp 54 13569 13582
intro 13583
* 0 193
= 13585 0
imp 49 13586
all 13587
* 0 0
= 13589 0
ind 49
mul0 0
law 13592
mp 13590 13591 13593
* 0 6
= 13595 1
+ 48 0
+ 13418 0
= 13598 1
add0 48
law 13600
subst 13599 48 0 1090 13601
mulS 0 1
law 13603
subst 13596 13597 0 13602 13604
intro 13605
gen 13606
mp 13588 13594 13607
mp 50 13584 13608
intro 13609
= 113 25
imp 13611 2921
= 128 8
imp 13613 2851
all 13614
spec 40 17 1090
spec 13615 5 13616
spec 13612 1 13617
= 135 1
= 12459 1
spec 14 5 9843
subst 13620 13 8 13621 1090
subst 13619 42 8 13622 12495
mp 36 13618 13623
intro 13624
gen 13625
gen 13626
gen 13627
mp 47 13610 13628
intro 13629
+ 17 193
= 13631 12397
imp 13632 37
imp 38 13633
all 13634
= 9815 9847
imp 13636 104
ind 38
subst 13161 9847 1 9851 1090
subst 2938 9815 1 13639 12416
intro 13640
mp 13637 13638 13641
= 12454 9
inj 25 8
law 13644
+ 112 6
= 13646 1
subst 13647 12397 9 13400 1090
= 1 13646
addS 17 1
law 13650
refl 13631
law 13652
subst 13649 13631 12454 13651 13653
subst 12457 13631 9 13648 13654
mp 13643 13645 13655
mp 36 1090 13656
intro 13657
intro 13658
gen 13659
mp 13635 13642 13660
gen 13661
gen 13662
mp 41 13630 13663
intro 13664
+ 112 18
= 13666 1
+ 13276 5
= 13668 1
+ 7188 1
+ 17 112
+ 13671 1
= 13672 7943
spec 7136 17 7137
spec 13673 1 13674
= 13668 13
spec 5128 5 5129
refl 19
law 13678
subst 13676 18 7188 13677 13679
subst 13669 13670 31 13675 13680
= 1 13668
+ 13276 1
= 13683 7942
spec 7967 5 7968
spec 13684 1 13685
subst 13682 19 20 13686 13679
subst 13667 19 31 13681 13687
gen 13688
gen 13689
gen 13690
mp 35 13665 13691
intro 13692
+ 17 13
+ 135 17
= 1 13695
spec 7967 1 7968
spec 7135 5 13697
refl 26
law 13699
subst 13696 26 13694 13698 13700
= 13666 113
refl 20
law 13703
subst 13702 8 13 7447 13704
subst 13667 13694 26 13701 13705
subst 13669 20 26 13706 13686
gen 13707
gen 13708
gen 13709
mp 30 13693 13710
intro 13711
+ 18 193
+ 17 12397
= 13713 13714
imp 21 13715
all 13716
+ 8 0
+ 5 9847
= 13718 13719
ind 21
+ 18 0
= 13722 1
= 18 25
= 1 9815
refl 9847
law 13726
subst 13725 9847 1 9851 13727
refl 8
law 13729
subst 13724 1 9847 13728 13730
add0 8
law 13732
subst 13723 8 13719 13731 13733
mp 13720 13721 13734
+ 13276 6
= 13736 1
s 19
s 13668
= 13739 1
s 20
s 13666
= 13742 1
+ 17 9
+ 112 13351
= 13745 113
= 1 12411
subst 13747 12397 9 13400 12427
refl 13744
law 13749
subst 13746 9 12397 13748 13750
= 1 13745
addS 17 8
law 13753
subst 13752 13744 13741 13754 13750
subst 13743 13744 13714 13751 13755
= 13739 193
refl 13738
law 13758
subst 13757 19 20 1090 13759
subst 13740 13741 13714 13756 13760
addS 18 1
law 13762
subst 13737 13738 13714 13761 13763
intro 13764
gen 13765
mp 13717 13735 13766
gen 13767
gen 13768
mp 24 13712 13769
intro 13770
= 12397 9785
imp 14 13772
all 13773
= 9847 2
ind 14
+ 0 5
= 1 13777
refl 2
law 13779
subst 13778 2 1 13181 13780
subst 13159 1 2 13781 9851
mp 13775 13776 13782
= 13351 1
s 13
= 1 9788
spec 11 1 1090
spec 10 5 13787
subst 13786 9785 13785 13788 9863
= 13351 193
refl 9
law 13791
subst 13790 8 13 1090 13792
subst 13784 13785 9785 13789 13793
subst 12412 9 9785 13794 13400
intro 13795
gen 13796
mp 13774 13783 13797
gen 13798
mp 16 13771 13799
intro 13800
+ 6 193
s 12397
= 13802 13803
imp 10 13804
all 13805
+ 193 0
= 13807 9848
ind 10
+ 6 0
= 13810 1
subst 12350 1 9847 13728 12373
add0 193
law 13813
subst 13811 193 9848 13812 13814
mp 13808 13809 13815
+ 168 6
= 13817 1
s 7
s 9791
= 13820 1
s 9
s 13351
= 13823 193
refl 13822
law 13825
subst 13824 9 12397 13748 13826
= 13820 193
refl 13819
law 13829
subst 13828 7 9 1090 13830
subst 13821 13822 13803 13827 13831
addS 6 1
law 13833
subst 13818 13819 13803 13832 13834
intro 13835
gen 13836
mp 13806 13816 13837
gen 13838
mp 12 13801 13839
intro 13840
+ 0 193
= 13842 193
imp 3 13843
all 13844
+ 0 0
= 13846 0
ind 3
add0 0
law 13849
mp 13847 13848 13850
+ 0 6
= 13852 1
s 2
s 13777
= 13855 193
refl 13854
law 13857
subst 13856 2 1 1090 13858
addS 0 1
law 13860
subst 13853 13854 193 13859 13861
intro 13862
gen 13863
mp 13845 13851 13864
mp 4 13841 13865"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n2) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n3) → False)) → False))))) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n5) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n2)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (∃ n6 : Nat, (((Nat.succ n5) + n6) = n3)))))) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n5)) ∧ ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) ∧ (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) ∧ ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))))))))))))))) :=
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
