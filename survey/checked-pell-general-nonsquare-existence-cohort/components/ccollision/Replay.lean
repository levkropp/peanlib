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
v n0
+ 1 2
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
* 2 2
= 4 10
imp 11 6
all 12
s 1
+ 14 2
v n1
* 1 16
s 17
= 15 18
imp 19 6
all 20
imp 21 6
* 2 18
+ 23 1
= 4 24
imp 25 6
all 26
imp 27 6
imp 28 6
imp 22 29
imp 30 6
s 4
+ 32 2
v n17
= 33 34
imp 35 6
all 36
imp 37 6
s 16
+ 39 2
v n3
* 32 41
s 42
= 40 43
imp 44 6
all 45
imp 46 6
v n4
* 2 43
+ 49 16
= 48 50
imp 51 6
all 52
imp 53 6
imp 54 6
imp 47 55
imp 56 6
s 14
* 16 58
s 59
+ 60 2
s 32
* 62 41
s 63
= 61 64
imp 65 6
all 66
imp 67 6
* 2 64
+ 69 59
= 48 70
imp 71 6
all 72
imp 73 6
imp 74 6
imp 68 75
imp 76 6
imp 57 77
imp 38 78
all 79
all 80
s 41
+ 82 2
v n15
s 84
* 85 16
s 86
= 83 87
imp 88 6
all 89
imp 90 6
* 2 87
+ 92 41
= 4 93
imp 94 6
all 95
imp 96 6
imp 97 6
imp 91 98
imp 99 6
imp 100 6
imp 81 101
imp 102 6
imp 103 6
imp 31 104
imp 105 6
imp 106 6
all 107
imp 108 6
imp 109 6
all 110
imp 111 6
v n5
= 33 113
imp 114 6
all 115
imp 116 6
s 58
v n18
* 118 119
s 118
+ 120 121
* 16 122
s 123
+ 124 2
= 125 64
imp 126 6
all 127
imp 128 6
+ 69 123
= 48 130
imp 131 6
all 132
imp 133 6
imp 134 6
imp 129 135
imp 136 6
imp 57 137
imp 117 138
all 139
all 140
v n13
s 142
+ 143 2
* 82 16
s 145
= 144 146
imp 147 6
all 148
imp 149 6
* 2 146
+ 151 142
= 4 152
imp 153 6
all 154
imp 155 6
imp 156 6
imp 150 157
imp 158 6
imp 159 6
imp 141 160
imp 161 6
imp 162 6
imp 31 163
imp 164 6
imp 165 6
all 166
imp 167 6
imp 168 6
all 169
imp 170 6
imp 171 6
imp 112 172
imp 173 6
imp 174 6
all 175
imp 176 6
s 34
= 33 178
imp 179 6
all 180
imp 181 6
imp 182 78
all 183
all 184
s 85
* 186 16
s 187
= 83 188
imp 189 6
all 190
imp 191 6
* 2 188
+ 193 41
= 4 194
imp 195 6
all 196
imp 197 6
imp 198 6
imp 192 199
imp 200 6
imp 201 6
imp 185 202
imp 203 6
imp 204 6
imp 31 205
imp 206 6
imp 207 6
all 208
imp 209 6
imp 210 6
all 211
imp 212 6
v n12
s 214
+ 215 2
= 216 146
imp 217 6
all 218
imp 219 6
+ 151 214
= 4 221
imp 222 6
all 223
imp 224 6
imp 225 6
imp 220 226
imp 227 6
imp 228 6
imp 141 229
imp 230 6
imp 231 6
imp 31 232
imp 233 6
imp 234 6
all 235
imp 236 6
imp 237 6
all 238
imp 239 6
imp 240 6
imp 213 241
imp 242 6
imp 243 6
all 244
imp 245 6
v n10
s 247
+ 248 2
v n7
= 249 250
imp 251 6
all 252
imp 253 6
+ 250 2
v n9
= 255 256
imp 257 6
all 258
imp 259 6
v n8
+ 261 2
* 142 250
= 262 263
imp 264 6
all 265
imp 266 6
* 113 48
= 268 0
* 250 250
+ 270 48
v n6
* 272 272
* 214 273
+ 274 113
= 271 275
+ 272 113
= 3 277
imp 278 6
all 279
imp 280 6
s 277
+ 282 2
* 118 142
+ 284 14
= 283 285
imp 286 6
all 287
imp 288 6
imp 289 6
imp 281 290
imp 291 6
imp 292 6
imp 276 293
imp 294 6
imp 295 6
imp 269 296
imp 297 6
s 48
+ 299 2
= 300 277
imp 301 6
all 302
imp 303 6
+ 113 48
* 305 16
+ 306 41
= 307 250
imp 308 6
imp 304 309
imp 310 6
= 83 277
imp 312 6
all 313
imp 314 6
* 305 2
+ 316 4
= 317 272
imp 318 6
imp 315 319
imp 320 6
s 272
+ 322 2
= 323 285
imp 324 6
all 325
imp 326 6
s 113
+ 328 2
= 329 285
imp 330 6
all 331
imp 332 6
= 300 285
imp 334 6
all 335
imp 336 6
= 83 285
imp 338 6
all 339
imp 340 6
* 118 214
+ 342 14
* 343 113
+ 344 48
* 343 345
+ 346 41
* 343 347
+ 348 4
= 247 349
imp 350 6
imp 341 351
imp 352 6
imp 353 6
imp 337 354
imp 355 6
imp 356 6
imp 333 357
imp 358 6
imp 359 6
imp 327 360
imp 361 6
imp 362 6
imp 321 363
imp 364 6
imp 365 6
imp 311 366
imp 367 6
imp 368 6
imp 298 369
imp 370 6
imp 371 6
imp 267 372
imp 373 6
imp 374 6
imp 260 375
imp 376 6
imp 377 6
imp 254 378
imp 379 6
imp 380 6
imp 246 381
imp 382 6
imp 383 6
imp 177 384
imp 385 6
imp 386 6
all 387
imp 388 6
imp 389 6
all 390
imp 391 6
imp 392 6
all 393
imp 394 6
imp 395 6
all 396
imp 397 6
imp 398 6
all 399
imp 400 6
imp 401 6
all 402
imp 403 6
imp 404 6
all 405
imp 406 6
imp 407 6
all 408
imp 409 6
imp 410 6
all 411
imp 412 6
imp 413 6
all 414
imp 415 6
imp 416 6
all 417
imp 418 6
imp 13 419
imp 9 420
all 421
all 422
* 118 41
+ 424 14
* 425 425
* 425 426
* 425 427
= 40 428
imp 429 6
all 430
imp 431 6
imp 416 432
all 433
all 434
all 435
= 40 4
imp 437 6
all 438
imp 439 6
v n19
* 118 441
+ 442 121
* 16 443
s 444
+ 445 2
= 446 64
imp 447 6
all 448
imp 449 6
+ 69 444
= 48 451
imp 452 6
all 453
imp 454 6
imp 455 6
imp 450 456
imp 457 6
imp 57 458
imp 117 459
all 460
all 461
imp 462 160
imp 463 6
imp 464 6
imp 31 465
imp 466 6
imp 467 6
all 468
imp 469 6
imp 470 6
all 471
imp 472 6
imp 473 6
imp 112 474
imp 475 6
imp 476 6
all 477
imp 478 6
imp 462 229
imp 480 6
imp 481 6
imp 31 482
imp 483 6
imp 484 6
all 485
imp 486 6
imp 487 6
all 488
imp 489 6
imp 490 6
imp 213 491
imp 492 6
imp 493 6
all 494
imp 495 6
v n14
* 497 250
= 262 498
imp 499 6
all 500
imp 501 6
* 142 273
+ 503 113
= 271 504
* 118 497
+ 506 14
= 283 507
imp 508 6
all 509
imp 510 6
imp 511 6
imp 281 512
imp 513 6
imp 514 6
imp 505 515
imp 516 6
imp 517 6
imp 269 518
imp 519 6
= 323 507
imp 521 6
all 522
imp 523 6
= 329 507
imp 525 6
all 526
imp 527 6
= 300 507
imp 529 6
all 530
imp 531 6
= 83 507
imp 533 6
all 534
imp 535 6
* 285 113
+ 537 48
* 285 538
+ 539 41
* 285 540
+ 541 4
= 247 542
imp 543 6
imp 536 544
imp 545 6
imp 546 6
imp 532 547
imp 548 6
imp 549 6
imp 528 550
imp 551 6
imp 552 6
imp 524 553
imp 554 6
imp 555 6
imp 321 556
imp 557 6
imp 558 6
imp 311 559
imp 560 6
imp 561 6
imp 520 562
imp 563 6
imp 564 6
imp 502 565
imp 566 6
imp 567 6
imp 260 568
imp 569 6
imp 570 6
imp 254 571
imp 572 6
imp 573 6
imp 496 574
imp 575 6
imp 576 6
imp 479 577
imp 578 6
imp 579 6
all 580
imp 581 6
imp 582 6
all 583
imp 584 6
imp 585 6
all 586
imp 587 6
imp 588 6
all 589
imp 590 6
imp 591 6
all 592
imp 593 6
imp 594 6
all 595
imp 596 6
imp 597 6
all 598
imp 599 6
imp 600 6
all 601
imp 602 6
imp 603 6
all 604
imp 605 6
imp 606 6
all 607
imp 608 6
imp 609 6
all 610
imp 611 6
imp 440 612
all 613
v n21
* 118 615
+ 616 121
* 16 617
s 618
+ 619 2
= 620 64
imp 621 6
all 622
imp 623 6
+ 69 618
= 48 625
imp 626 6
all 627
imp 628 6
imp 629 6
imp 624 630
imp 631 6
imp 57 632
imp 117 633
all 634
all 635
imp 636 160
imp 637 6
imp 638 6
imp 31 639
imp 640 6
imp 641 6
all 642
imp 643 6
imp 644 6
all 645
imp 646 6
imp 647 6
imp 112 648
imp 649 6
imp 650 6
all 651
imp 652 6
imp 636 229
imp 654 6
imp 655 6
imp 31 656
imp 657 6
imp 658 6
all 659
imp 660 6
imp 661 6
all 662
imp 663 6
imp 664 6
imp 213 665
imp 666 6
imp 667 6
all 668
imp 669 6
v n16
* 671 250
= 262 672
imp 673 6
all 674
imp 675 6
* 84 273
+ 677 113
= 271 678
* 118 671
+ 680 14
= 283 681
imp 682 6
all 683
imp 684 6
imp 685 6
imp 281 686
imp 687 6
imp 688 6
imp 679 689
imp 690 6
imp 691 6
imp 269 692
imp 693 6
= 323 681
imp 695 6
all 696
imp 697 6
= 329 681
imp 699 6
all 700
imp 701 6
= 300 681
imp 703 6
all 704
imp 705 6
= 83 681
imp 707 6
all 708
imp 709 6
* 118 84
+ 711 14
* 712 113
+ 713 48
* 712 714
+ 715 41
* 712 716
+ 717 4
= 247 718
imp 719 6
imp 710 720
imp 721 6
imp 722 6
imp 706 723
imp 724 6
imp 725 6
imp 702 726
imp 727 6
imp 728 6
imp 698 729
imp 730 6
imp 731 6
imp 321 732
imp 733 6
imp 734 6
imp 311 735
imp 736 6
imp 737 6
imp 694 738
imp 739 6
imp 740 6
imp 676 741
imp 742 6
imp 743 6
imp 260 744
imp 745 6
imp 746 6
imp 254 747
imp 748 6
imp 749 6
imp 670 750
imp 751 6
imp 752 6
imp 653 753
imp 754 6
imp 755 6
all 756
imp 757 6
imp 758 6
all 759
imp 760 6
imp 761 6
all 762
imp 763 6
imp 764 6
all 765
imp 766 6
imp 767 6
all 768
imp 769 6
imp 770 6
all 771
imp 772 6
imp 773 6
all 774
imp 775 6
imp 776 6
all 777
imp 778 6
imp 779 6
all 780
imp 781 6
imp 782 6
all 783
imp 784 6
imp 57 785
imp 117 786
all 787
all 788
imp 789 6
all 790
imp 791 6
imp 792 6
all 793
imp 794 6
imp 614 795
all 796
all 797
= 33 48
imp 799 6
all 800
imp 801 6
* 32 113
s 803
= 40 804
imp 805 6
all 806
imp 807 6
* 2 804
+ 809 16
= 272 810
imp 811 6
all 812
imp 813 6
imp 814 6
imp 808 815
imp 816 6
= 40 41
imp 818 6
all 819
imp 820 6
imp 817 821
imp 802 822
all 823
all 824
= 83 4
imp 826 6
all 827
imp 828 6
* 82 272
s 830
= 40 831
imp 832 6
all 833
imp 834 6
* 2 831
+ 836 16
= 250 837
imp 838 6
all 839
imp 840 6
imp 841 6
imp 835 842
imp 843 6
* 32 272
s 845
= 40 846
imp 847 6
all 848
imp 849 6
* 2 846
+ 851 16
= 250 852
imp 853 6
all 854
imp 855 6
imp 856 6
imp 850 857
imp 858 6
imp 859 6
imp 844 860
imp 861 6
imp 862 6
imp 117 863
imp 864 6
imp 865 6
imp 829 866
imp 867 6
imp 868 6
all 869
imp 870 6
imp 871 6
all 872
imp 873 6
imp 874 6
all 875
imp 876 6
imp 440 877
imp 825 878
all 879
all 880
all 881
all 882
= 3 16
imp 884 6
all 885
imp 886 6
= 16 10
imp 888 6
all 889
* 118 48
+ 891 14
* 892 892
* 892 893
* 892 894
s 895
= 33 896
imp 897 6
all 898
imp 899 6
= 33 119
imp 901 6
all 902
imp 903 6
imp 904 78
all 905
all 906
s 671
* 908 16
s 909
= 83 910
imp 911 6
all 912
imp 913 6
* 2 910
+ 915 41
= 4 916
imp 917 6
all 918
imp 919 6
imp 920 6
imp 914 921
imp 922 6
imp 923 6
imp 907 924
imp 925 6
imp 926 6
imp 31 927
imp 928 6
imp 929 6
all 930
imp 931 6
imp 932 6
all 933
imp 934 6
imp 935 474
imp 936 6
imp 937 6
all 938
imp 939 6
s 119
= 33 941
imp 942 6
all 943
imp 944 6
imp 945 78
all 946
all 947
s 908
* 949 16
s 950
= 83 951
imp 952 6
all 953
imp 954 6
* 2 951
+ 956 41
= 4 957
imp 958 6
all 959
imp 960 6
imp 961 6
imp 955 962
imp 963 6
imp 964 6
imp 948 965
imp 966 6
imp 967 6
imp 31 968
imp 969 6
imp 970 6
all 971
imp 972 6
imp 973 6
all 974
imp 975 6
imp 976 491
imp 977 6
imp 978 6
all 979
imp 980 6
imp 981 574
imp 982 6
imp 983 6
imp 940 984
imp 985 6
imp 986 6
all 987
imp 988 6
imp 989 6
all 990
imp 991 6
imp 992 6
all 993
imp 994 6
imp 995 6
all 996
imp 997 6
imp 998 6
all 999
imp 1000 6
imp 1001 6
all 1002
imp 1003 6
imp 1004 6
all 1005
imp 1006 6
imp 1007 6
all 1008
imp 1009 6
imp 1010 6
all 1011
imp 1012 6
imp 1013 6
all 1014
imp 1015 6
imp 1016 610
imp 1017 6
imp 1018 6
imp 900 1019
imp 1020 6
imp 1021 6
imp 829 1022
imp 1023 6
imp 1024 6
all 1025
imp 1026 6
imp 1027 6
all 1028
imp 1029 6
imp 1030 6
all 1031
imp 1032 6
imp 890 1033
imp 887 1034
all 1035
imp 883 1036
imp 798 1037
imp 436 1038
imp 423 1039"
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
* 0 1
= 36 0
all 37
s 0
* 1 39
= 40 1
all 41
* 39 1
= 43 1
all 44
* 6 1
* 5 1
+ 47 1
= 46 48
all 49
all 50
* 1 5
= 47 52
all 53
all 54
* 17 8
* 17 5
* 17 1
+ 57 58
= 56 59
all 60
all 61
all 62
* 18 1
+ 58 47
= 64 65
all 66
all 67
all 68
* 57 1
* 17 47
= 70 71
all 72
all 73
all 74
= 8 5
bot
imp 76 77
all 78
imp 79 77
all 80
= 8 6
imp 82 77
all 83
imp 84 77
all 85
v n3
+ 87 1
= 88 17
imp 89 77
all 90
imp 91 77
= 25 5
imp 93 77
all 94
imp 95 77
= 88 5
imp 97 77
all 98
imp 99 77
imp 96 100
imp 92 101
all 102
all 103
all 104
= 7 17
imp 106 77
all 107
imp 108 77
s 39
+ 110 1
* 39 5
s 112
= 111 113
imp 114 77
all 115
imp 116 77
* 1 113
+ 118 39
= 17 119
imp 120 77
all 121
imp 122 77
imp 123 77
imp 117 124
imp 125 77
s 17
+ 127 1
v n17
= 128 129
imp 130 77
all 131
imp 132 77
* 127 87
s 134
= 7 135
imp 136 77
all 137
imp 138 77
v n4
* 1 135
+ 141 5
= 140 142
imp 143 77
all 144
imp 145 77
imp 146 77
imp 139 147
imp 148 77
s 110
* 5 150
s 151
+ 152 1
s 127
* 154 87
s 155
= 153 156
imp 157 77
all 158
imp 159 77
* 1 156
+ 161 151
= 140 162
imp 163 77
all 164
imp 165 77
imp 166 77
imp 160 167
imp 168 77
imp 149 169
imp 133 170
all 171
all 172
s 87
+ 174 1
v n15
s 176
* 177 5
s 178
= 175 179
imp 180 77
all 181
imp 182 77
* 1 179
+ 184 87
= 17 185
imp 186 77
all 187
imp 188 77
imp 189 77
imp 183 190
imp 191 77
imp 192 77
imp 173 193
imp 194 77
imp 195 77
imp 126 196
imp 197 77
imp 198 77
all 199
imp 200 77
imp 201 77
all 202
imp 203 77
v n5
= 128 205
imp 206 77
all 207
imp 208 77
s 150
v n19
* 210 211
s 210
+ 212 213
* 5 214
s 215
+ 216 1
= 217 156
imp 218 77
all 219
imp 220 77
+ 161 215
= 140 222
imp 223 77
all 224
imp 225 77
imp 226 77
imp 221 227
imp 228 77
imp 149 229
imp 209 230
all 231
all 232
v n13
s 234
+ 235 1
* 174 5
s 237
= 236 238
imp 239 77
all 240
imp 241 77
* 1 238
+ 243 234
= 17 244
imp 245 77
all 246
imp 247 77
imp 248 77
imp 242 249
imp 250 77
imp 251 77
imp 233 252
imp 253 77
imp 254 77
imp 126 255
imp 256 77
imp 257 77
all 258
imp 259 77
imp 260 77
all 261
imp 262 77
imp 263 77
imp 204 264
imp 265 77
imp 266 77
all 267
imp 268 77
s 129
= 128 270
imp 271 77
all 272
imp 273 77
imp 274 170
all 275
all 276
s 177
* 278 5
s 279
= 175 280
imp 281 77
all 282
imp 283 77
* 1 280
+ 285 87
= 17 286
imp 287 77
all 288
imp 289 77
imp 290 77
imp 284 291
imp 292 77
imp 293 77
imp 277 294
imp 295 77
imp 296 77
imp 126 297
imp 298 77
imp 299 77
all 300
imp 301 77
imp 302 77
all 303
imp 304 77
v n12
s 306
+ 307 1
= 308 238
imp 309 77
all 310
imp 311 77
+ 243 306
= 17 313
imp 314 77
all 315
imp 316 77
imp 317 77
imp 312 318
imp 319 77
imp 320 77
imp 233 321
imp 322 77
imp 323 77
imp 126 324
imp 325 77
imp 326 77
all 327
imp 328 77
imp 329 77
all 330
imp 331 77
imp 332 77
imp 305 333
imp 334 77
imp 335 77
all 336
imp 337 77
v n10
s 339
+ 340 1
v n7
= 341 342
imp 343 77
all 344
imp 345 77
+ 342 1
v n9
= 347 348
imp 349 77
all 350
imp 351 77
v n8
+ 353 1
v n14
* 355 342
= 354 356
imp 357 77
all 358
imp 359 77
* 205 140
= 361 0
* 342 342
+ 363 140
v n6
* 365 365
* 234 366
+ 367 205
= 364 368
+ 39 1
+ 365 205
= 370 371
imp 372 77
all 373
imp 374 77
s 371
+ 376 1
* 210 355
+ 378 110
= 377 379
imp 380 77
all 381
imp 382 77
imp 383 77
imp 375 384
imp 385 77
imp 386 77
imp 369 387
imp 388 77
imp 389 77
imp 362 390
imp 391 77
s 140
+ 393 1
= 394 371
imp 395 77
all 396
imp 397 77
+ 205 140
* 399 5
+ 400 87
= 401 342
imp 402 77
imp 398 403
imp 404 77
= 175 371
imp 406 77
all 407
imp 408 77
* 399 1
+ 410 17
= 411 365
imp 412 77
imp 409 413
imp 414 77
s 365
+ 416 1
= 417 379
imp 418 77
all 419
imp 420 77
s 205
+ 422 1
= 423 379
imp 424 77
all 425
imp 426 77
= 394 379
imp 428 77
all 429
imp 430 77
= 175 379
imp 432 77
all 433
imp 434 77
* 210 234
+ 436 110
* 437 205
+ 438 140
* 437 439
+ 440 87
* 437 441
+ 442 17
= 339 443
imp 444 77
imp 435 445
imp 446 77
imp 447 77
imp 431 448
imp 449 77
imp 450 77
imp 427 451
imp 452 77
imp 453 77
imp 421 454
imp 455 77
imp 456 77
imp 415 457
imp 458 77
imp 459 77
imp 405 460
imp 461 77
imp 462 77
imp 392 463
imp 464 77
imp 465 77
imp 360 466
imp 467 77
imp 468 77
imp 352 469
imp 470 77
imp 471 77
imp 346 472
imp 473 77
imp 474 77
imp 338 475
imp 476 77
imp 477 77
imp 269 478
imp 479 77
imp 480 77
all 481
imp 482 77
imp 483 77
all 484
imp 485 77
imp 486 77
all 487
imp 488 77
imp 489 77
all 490
imp 491 77
imp 492 77
all 493
imp 494 77
imp 495 77
all 496
imp 497 77
imp 498 77
all 499
imp 500 77
imp 501 77
all 502
imp 503 77
imp 504 77
all 505
imp 506 77
imp 507 77
all 508
imp 509 77
imp 510 77
all 511
imp 512 77
imp 109 513
all 514
v n21
* 210 516
+ 517 213
* 5 518
s 519
+ 520 1
= 521 156
imp 522 77
all 523
imp 524 77
+ 161 519
= 140 526
imp 527 77
all 528
imp 529 77
imp 530 77
imp 525 531
imp 532 77
imp 149 533
imp 209 534
all 535
all 536
imp 537 252
imp 538 77
imp 539 77
imp 126 540
imp 541 77
imp 542 77
all 543
imp 544 77
imp 545 77
all 546
imp 547 77
imp 548 77
imp 204 549
imp 550 77
imp 551 77
all 552
imp 553 77
imp 537 321
imp 555 77
imp 556 77
imp 126 557
imp 558 77
imp 559 77
all 560
imp 561 77
imp 562 77
all 563
imp 564 77
imp 565 77
imp 305 566
imp 567 77
imp 568 77
all 569
imp 570 77
v n16
* 572 342
= 354 573
imp 574 77
all 575
imp 576 77
* 176 366
+ 578 205
= 364 579
* 210 572
+ 581 110
= 377 582
imp 583 77
all 584
imp 585 77
imp 586 77
imp 375 587
imp 588 77
imp 589 77
imp 580 590
imp 591 77
imp 592 77
imp 362 593
imp 594 77
= 417 582
imp 596 77
all 597
imp 598 77
= 423 582
imp 600 77
all 601
imp 602 77
= 394 582
imp 604 77
all 605
imp 606 77
= 175 582
imp 608 77
all 609
imp 610 77
* 210 176
+ 612 110
* 613 205
+ 614 140
* 613 615
+ 616 87
* 613 617
+ 618 17
= 339 619
imp 620 77
imp 611 621
imp 622 77
imp 623 77
imp 607 624
imp 625 77
imp 626 77
imp 603 627
imp 628 77
imp 629 77
imp 599 630
imp 631 77
imp 632 77
imp 415 633
imp 634 77
imp 635 77
imp 405 636
imp 637 77
imp 638 77
imp 595 639
imp 640 77
imp 641 77
imp 577 642
imp 643 77
imp 644 77
imp 352 645
imp 646 77
imp 647 77
imp 346 648
imp 649 77
imp 650 77
imp 571 651
imp 652 77
imp 653 77
imp 554 654
imp 655 77
imp 656 77
all 657
imp 658 77
imp 659 77
all 660
imp 661 77
imp 662 77
all 663
imp 664 77
imp 665 77
all 666
imp 667 77
imp 668 77
all 669
imp 670 77
imp 671 77
all 672
imp 673 77
imp 674 77
all 675
imp 676 77
imp 677 77
all 678
imp 679 77
imp 680 77
all 681
imp 682 77
imp 683 77
all 684
imp 685 77
imp 149 686
imp 209 687
all 688
all 689
imp 690 77
all 691
imp 692 77
imp 693 77
all 694
imp 695 77
imp 515 696
all 697
all 698
imp 699 699
= 370 17
imp 701 77
all 702
imp 703 77
* 1 1
= 17 705
imp 706 77
all 707
v n18
* 210 709
+ 710 213
* 5 711
s 712
+ 713 1
= 714 156
imp 715 77
all 716
imp 717 77
+ 161 712
= 140 719
imp 720 77
all 721
imp 722 77
imp 723 77
imp 718 724
imp 725 77
imp 149 726
imp 209 727
all 728
all 729
imp 730 252
imp 731 77
imp 732 77
imp 126 733
imp 734 77
imp 735 77
all 736
imp 737 77
imp 738 77
all 739
imp 740 77
imp 741 77
imp 204 742
imp 743 77
imp 744 77
all 745
imp 746 77
imp 730 321
imp 748 77
imp 749 77
imp 126 750
imp 751 77
imp 752 77
all 753
imp 754 77
imp 755 77
all 756
imp 757 77
imp 758 77
imp 305 759
imp 760 77
imp 761 77
all 762
imp 763 77
* 234 342
= 354 765
imp 766 77
all 767
imp 768 77
* 306 366
+ 770 205
= 364 771
= 377 437
imp 773 77
all 774
imp 775 77
imp 776 77
imp 375 777
imp 778 77
imp 779 77
imp 772 780
imp 781 77
imp 782 77
imp 362 783
imp 784 77
= 417 437
imp 786 77
all 787
imp 788 77
= 423 437
imp 790 77
all 791
imp 792 77
= 394 437
imp 794 77
all 795
imp 796 77
= 175 437
imp 798 77
all 799
imp 800 77
* 210 306
+ 802 110
* 803 205
+ 804 140
* 803 805
+ 806 87
* 803 807
+ 808 17
= 339 809
imp 810 77
imp 801 811
imp 812 77
imp 813 77
imp 797 814
imp 815 77
imp 816 77
imp 793 817
imp 818 77
imp 819 77
imp 789 820
imp 821 77
imp 822 77
imp 415 823
imp 824 77
imp 825 77
imp 405 826
imp 827 77
imp 828 77
imp 785 829
imp 830 77
imp 831 77
imp 769 832
imp 833 77
imp 834 77
imp 352 835
imp 836 77
imp 837 77
imp 346 838
imp 839 77
imp 840 77
imp 764 841
imp 842 77
imp 843 77
imp 747 844
imp 845 77
imp 846 77
all 847
imp 848 77
imp 849 77
all 850
imp 851 77
imp 852 77
all 853
imp 854 77
imp 855 77
all 856
imp 857 77
imp 858 77
all 859
imp 860 77
imp 861 77
all 862
imp 863 77
imp 864 77
all 865
imp 866 77
imp 867 77
all 868
imp 869 77
imp 870 77
all 871
imp 872 77
imp 873 77
all 874
imp 875 77
imp 876 77
all 877
imp 878 77
imp 708 879
imp 704 880
all 881
all 882
imp 883 883
* 210 87
+ 885 110
* 886 886
* 886 887
* 886 888
= 7 889
imp 890 77
all 891
imp 892 77
imp 876 893
all 894
all 895
all 896
imp 897 897
= 128 140
imp 899 77
all 900
imp 901 77
* 127 205
s 903
= 7 904
imp 905 77
all 906
imp 907 77
* 1 904
+ 909 5
= 365 910
imp 911 77
all 912
imp 913 77
imp 914 77
imp 908 915
imp 916 77
= 7 87
imp 918 77
all 919
imp 920 77
imp 917 921
imp 902 922
all 923
all 924
= 175 17
imp 926 77
all 927
imp 928 77
* 174 365
s 930
= 7 931
imp 932 77
all 933
imp 934 77
* 1 931
+ 936 5
= 342 937
imp 938 77
all 939
imp 940 77
imp 941 77
imp 935 942
imp 943 77
* 127 365
s 945
= 7 946
imp 947 77
all 948
imp 949 77
* 1 946
+ 951 5
= 342 952
imp 953 77
all 954
imp 955 77
imp 956 77
imp 950 957
imp 958 77
imp 959 77
imp 944 960
imp 961 77
imp 962 77
imp 209 963
imp 964 77
imp 965 77
imp 929 966
imp 967 77
imp 968 77
all 969
imp 970 77
imp 971 77
all 972
imp 973 77
imp 974 77
all 975
imp 976 77
imp 109 977
imp 925 978
all 979
all 980
all 981
all 982
imp 983 983
* 210 205
+ 985 110
* 986 986
* 986 987
* 986 988
s 989
= 128 990
imp 991 77
all 992
imp 993 77
v n20
* 210 995
+ 996 213
* 5 997
s 998
+ 999 1
= 1000 156
imp 1001 77
all 1002
imp 1003 77
+ 161 998
= 140 1005
imp 1006 77
all 1007
imp 1008 77
imp 1009 77
imp 1004 1010
imp 1011 77
imp 149 1012
imp 209 1013
all 1014
all 1015
imp 1016 252
imp 1017 77
imp 1018 77
imp 126 1019
imp 1020 77
imp 1021 77
all 1022
imp 1023 77
imp 1024 77
all 1025
imp 1026 77
imp 1027 77
imp 204 1028
imp 1029 77
imp 1030 77
all 1031
imp 1032 77
imp 1016 321
imp 1034 77
imp 1035 77
imp 126 1036
imp 1037 77
imp 1038 77
all 1039
imp 1040 77
imp 1041 77
all 1042
imp 1043 77
imp 1044 77
imp 305 1045
imp 1046 77
imp 1047 77
all 1048
imp 1049 77
* 176 342
= 354 1051
imp 1052 77
all 1053
imp 1054 77
* 355 366
+ 1056 205
= 364 1057
= 377 613
imp 1059 77
all 1060
imp 1061 77
imp 1062 77
imp 375 1063
imp 1064 77
imp 1065 77
imp 1058 1066
imp 1067 77
imp 1068 77
imp 362 1069
imp 1070 77
= 417 613
imp 1072 77
all 1073
imp 1074 77
= 423 613
imp 1076 77
all 1077
imp 1078 77
= 394 613
imp 1080 77
all 1081
imp 1082 77
= 175 613
imp 1084 77
all 1085
imp 1086 77
* 379 205
+ 1088 140
* 379 1089
+ 1090 87
* 379 1091
+ 1092 17
= 339 1093
imp 1094 77
imp 1087 1095
imp 1096 77
imp 1097 77
imp 1083 1098
imp 1099 77
imp 1100 77
imp 1079 1101
imp 1102 77
imp 1103 77
imp 1075 1104
imp 1105 77
imp 1106 77
imp 415 1107
imp 1108 77
imp 1109 77
imp 405 1110
imp 1111 77
imp 1112 77
imp 1071 1113
imp 1114 77
imp 1115 77
imp 1055 1116
imp 1117 77
imp 1118 77
imp 352 1119
imp 1120 77
imp 1121 77
imp 346 1122
imp 1123 77
imp 1124 77
imp 1050 1125
imp 1126 77
imp 1127 77
imp 1033 1128
imp 1129 77
imp 1130 77
all 1131
imp 1132 77
imp 1133 77
all 1134
imp 1135 77
imp 1136 77
all 1137
imp 1138 77
imp 1139 77
all 1140
imp 1141 77
imp 1142 77
all 1143
imp 1144 77
imp 1145 77
all 1146
imp 1147 77
imp 1148 77
all 1149
imp 1150 77
imp 1151 77
all 1152
imp 1153 77
imp 1154 77
all 1155
imp 1156 77
imp 1157 77
all 1158
imp 1159 77
imp 149 1160
imp 994 1161
all 1162
all 1163
imp 1164 77
all 1165
imp 1166 77
imp 1167 77
all 1168
* 210 17
+ 1170 110
* 1171 1171
* 1171 1172
* 1171 1173
s 1174
= 7 1175
imp 1176 77
all 1177
imp 1178 77
imp 1179 879
all 1180
* 210 1
+ 1182 110
* 1183 1183
* 1183 1184
* 1183 1185
s 1186
hyp
mp 699 1188 1188
spec 698 1 1189
spec 697 1187 1190
= 370 87
imp 1192 77
all 1193
imp 1194 77
= 87 705
imp 1196 77
all 1197
imp 1198 513
imp 1195 1199
mp 883 1188 1188
spec 882 5 1201
spec 1200 1 1202
mp 704 1203 1188
mp 708 1204 1188
intro 1205
gen 1206
mp 1181 1191 1207
= 128 709
imp 1209 77
all 1210
imp 1211 77
imp 1212 170
all 1213
all 1214
s 572
* 1216 5
s 1217
= 175 1218
imp 1219 77
all 1220
imp 1221 77
* 1 1218
+ 1223 87
= 17 1224
imp 1225 77
all 1226
imp 1227 77
imp 1228 77
imp 1222 1229
imp 1230 77
imp 1231 77
imp 1215 1232
imp 1233 77
imp 1234 77
imp 126 1235
imp 1236 77
imp 1237 77
all 1238
imp 1239 77
imp 1240 77
all 1241
imp 1242 77
imp 1243 1028
imp 1244 77
imp 1245 77
all 1246
imp 1247 77
s 709
= 128 1249
imp 1250 77
all 1251
imp 1252 77
imp 1253 170
all 1254
all 1255
s 1216
* 1257 5
s 1258
= 175 1259
imp 1260 77
all 1261
imp 1262 77
* 1 1259
+ 1264 87
= 17 1265
imp 1266 77
all 1267
imp 1268 77
imp 1269 77
imp 1263 1270
imp 1271 77
imp 1272 77
imp 1256 1273
imp 1274 77
imp 1275 77
imp 126 1276
imp 1277 77
imp 1278 77
all 1279
imp 1280 77
imp 1281 77
all 1282
imp 1283 77
imp 1284 1045
imp 1285 77
imp 1286 77
all 1287
imp 1288 77
imp 1289 1125
imp 1290 77
imp 1291 77
imp 1248 1292
imp 1293 77
imp 1294 77
all 1295
imp 1296 77
imp 1297 77
all 1298
imp 1299 77
imp 1300 77
all 1301
imp 1302 77
imp 1303 77
all 1304
imp 1305 77
imp 1306 77
all 1307
imp 1308 77
imp 1309 77
all 1310
imp 1311 77
imp 1312 77
all 1313
imp 1314 77
imp 1315 77
all 1316
imp 1317 77
imp 1318 77
all 1319
imp 1320 77
imp 1321 77
all 1322
imp 1323 77
imp 1160 77
imp 1324 1325
imp 1326 77
imp 1327 77
imp 994 1328
imp 1329 77
imp 1330 77
imp 929 1331
imp 1332 77
imp 1333 77
all 1334
imp 1335 77
imp 1336 77
all 1337
imp 1338 77
imp 1339 77
all 1340
imp 1341 77
* 210 365
+ 1343 110
* 1344 1344
* 1344 1345
* 1344 1346
s 1347
= 128 1348
imp 1349 77
all 1350
imp 1351 77
imp 1243 549
imp 1353 77
imp 1354 77
all 1355
imp 1356 77
imp 1284 566
imp 1358 77
imp 1359 77
all 1360
imp 1361 77
imp 1362 651
imp 1363 77
imp 1364 77
imp 1357 1365
imp 1366 77
imp 1367 77
all 1368
imp 1369 77
imp 1370 77
all 1371
imp 1372 77
imp 1373 77
all 1374
imp 1375 77
imp 1376 77
all 1377
imp 1378 77
imp 1379 77
all 1380
imp 1381 77
imp 1382 77
all 1383
imp 1384 77
imp 1385 77
all 1386
imp 1387 77
imp 1388 77
all 1389
imp 1390 77
imp 1391 77
all 1392
imp 1393 77
imp 1394 77
all 1395
imp 1396 77
imp 686 77
imp 1397 1398
imp 1399 77
imp 1400 77
imp 1352 1401
imp 1402 77
imp 1403 77
imp 929 1404
imp 1405 77
imp 1406 77
all 1407
imp 1408 77
imp 1409 77
all 1410
imp 1411 77
imp 1412 77
all 1413
imp 1414 77
* 174 140
s 1416
= 7 1417
imp 1418 77
all 1419
imp 1420 77
* 1 1417
+ 1422 5
= 205 1423
imp 1424 77
all 1425
imp 1426 77
imp 1427 77
imp 1421 1428
imp 1429 77
* 127 140
s 1431
= 7 1432
imp 1433 77
all 1434
imp 1435 77
* 1 1432
+ 1437 5
= 205 1438
imp 1439 77
all 1440
imp 1441 77
imp 1442 77
imp 1436 1443
imp 1444 77
imp 1445 77
imp 1430 1446
imp 1447 77
imp 1448 77
imp 1352 1449
imp 1450 77
imp 1451 77
imp 929 1452
imp 1453 77
imp 1454 77
all 1455
imp 1456 77
imp 1457 77
all 1458
imp 1459 77
imp 1460 77
all 1461
= 7 989
imp 1463 77
all 1464
imp 1465 77
imp 149 1466
imp 994 1467
all 1468
all 1469
s 889
+ 1471 1
= 1472 1471
imp 1473 77
all 1474
imp 1475 77
imp 1445 921
imp 1352 1477
all 1478
all 1479
* 210 140
+ 1481 110
* 1482 1482
* 1482 1483
* 1482 1484
s 1485
= 7 1486
imp 1487 77
all 1488
imp 1489 77
* 210 342
+ 1491 110
* 1492 1492
* 1492 1493
* 1492 1494
s 1495
= 128 1496
imp 1497 77
all 1498
imp 1499 77
* 174 205
s 1501
= 7 1502
imp 1503 77
all 1504
imp 1505 77
* 1 1502
+ 1507 5
= 365 1508
imp 1509 77
all 1510
imp 1511 77
imp 1512 77
imp 1506 1513
imp 1514 77
imp 917 77
imp 1515 1516
imp 1517 77
imp 1518 77
imp 1500 1519
imp 1520 77
imp 1521 77
imp 929 1522
imp 1523 77
imp 1524 77
all 1525
imp 1526 77
imp 1527 77
all 1528
imp 1529 77
imp 1530 77
all 1531
imp 1532 77
imp 1490 1533
imp 1480 1534
= 342 910
imp 1536 77
all 1537
imp 1538 77
imp 1539 77
imp 908 1540
imp 1541 77
imp 1542 921
imp 902 1543
all 1544
all 1545
= 353 937
imp 1547 77
all 1548
imp 1549 77
imp 1550 77
imp 935 1551
imp 1552 77
= 353 952
imp 1554 77
all 1555
imp 1556 77
imp 1557 77
imp 950 1558
imp 1559 77
imp 1560 77
imp 1553 1561
imp 1562 77
imp 1563 77
imp 209 1564
imp 1565 77
imp 1566 77
imp 929 1567
imp 1568 77
imp 1569 77
all 1570
imp 1571 77
imp 1572 77
all 1573
imp 1574 77
imp 1575 77
all 1576
imp 1577 77
imp 109 1578
imp 1546 1579
all 1580
all 1581
mp 983 1188 1188
spec 982 5 1583
spec 1582 1 1584
spec 980 1175 1585
spec 1535 1174 1586
mp 1470 1587 1188
spec 80 1175 1188
mp 1476 1588 1589
intro 1590
= 7 1347
imp 1592 77
all 1593
imp 1594 77
imp 1397 1595
v n22
* 210 1597
+ 1598 213
* 5 1599
s 1600
+ 1601 1
= 1602 156
imp 1603 77
all 1604
imp 1605 77
+ 161 1600
= 140 1607
imp 1608 77
all 1609
imp 1610 77
imp 1611 77
imp 1606 1612
imp 1613 77
imp 149 1614
imp 209 1615
all 1616
all 1617
imp 1618 252
imp 1619 77
imp 1620 77
imp 126 1621
imp 1622 77
imp 1623 77
all 1624
imp 1625 77
imp 1626 77
all 1627
imp 1628 77
imp 1629 77
imp 204 1630
imp 1631 77
imp 1632 77
all 1633
imp 1634 77
imp 1618 321
imp 1636 77
imp 1637 77
imp 126 1638
imp 1639 77
imp 1640 77
all 1641
imp 1642 77
imp 1643 77
all 1644
imp 1645 77
imp 1646 77
imp 305 1647
imp 1648 77
imp 1649 77
all 1650
imp 1651 77
* 129 342
= 354 1653
imp 1654 77
all 1655
imp 1656 77
* 572 366
+ 1658 205
= 364 1659
* 210 129
+ 1661 110
= 377 1662
imp 1663 77
all 1664
imp 1665 77
imp 1666 77
imp 375 1667
imp 1668 77
imp 1669 77
imp 1660 1670
imp 1671 77
imp 1672 77
imp 362 1673
imp 1674 77
= 417 1662
imp 1676 77
all 1677
imp 1678 77
= 423 1662
imp 1680 77
all 1681
imp 1682 77
= 394 1662
imp 1684 77
all 1685
imp 1686 77
= 175 1662
imp 1688 77
all 1689
imp 1690 77
* 582 205
+ 1692 140
* 582 1693
+ 1694 87
* 582 1695
+ 1696 17
= 339 1697
imp 1698 77
imp 1691 1699
imp 1700 77
imp 1701 77
imp 1687 1702
imp 1703 77
imp 1704 77
imp 1683 1705
imp 1706 77
imp 1707 77
imp 1679 1708
imp 1709 77
imp 1710 77
imp 415 1711
imp 1712 77
imp 1713 77
imp 405 1714
imp 1715 77
imp 1716 77
imp 1675 1717
imp 1718 77
imp 1719 77
imp 1657 1720
imp 1721 77
imp 1722 77
imp 352 1723
imp 1724 77
imp 1725 77
imp 346 1726
imp 1727 77
imp 1728 77
imp 1652 1729
imp 1730 77
imp 1731 77
imp 1635 1732
imp 1733 77
imp 1734 77
all 1735
imp 1736 77
imp 1737 77
all 1738
imp 1739 77
imp 1740 77
all 1741
imp 1742 77
imp 1743 77
all 1744
imp 1745 77
imp 1746 77
all 1747
imp 1748 77
imp 1749 77
all 1750
imp 1751 77
imp 1752 77
all 1753
imp 1754 77
imp 1755 77
all 1756
imp 1757 77
imp 1758 77
all 1759
imp 1760 77
imp 1761 77
all 1762
imp 1763 77
= 7 1495
imp 1765 77
all 1766
imp 1767 77
imp 1764 1768
all 1769
mp 897 1188 1188
spec 896 140 1771
spec 1770 5 1772
spec 1596 1 1773
= 175 1348
imp 1775 77
all 1776
imp 1777 77
imp 1430 1397
imp 1778 1779
imp 917 1764
imp 1500 1781
all 1782
spec 1783 5 1188
spec 1780 1 1784
mp 994 1785 1188
mp 149 1786 1188
mp 1160 1774 1787
intro 1788
intro 1789
gen 1790
gen 1791
mp 1470 1591 1792
imp 1243 1630
imp 1794 77
imp 1795 77
all 1796
imp 1797 77
imp 1284 1647
imp 1799 77
imp 1800 77
all 1801
imp 1802 77
imp 1803 1729
imp 1804 77
imp 1805 77
imp 1798 1806
imp 1807 77
imp 1808 77
all 1809
imp 1810 77
imp 1811 77
all 1812
imp 1813 77
imp 1814 77
all 1815
imp 1816 77
imp 1817 77
all 1818
imp 1819 77
imp 1820 77
all 1821
imp 1822 77
imp 1823 77
all 1824
imp 1825 77
imp 1826 77
all 1827
imp 1828 77
imp 1829 77
all 1830
imp 1831 77
imp 1832 77
all 1833
imp 1834 77
imp 1835 77
all 1836
imp 1837 77
imp 1764 77
imp 1838 1839
imp 1840 77
imp 1841 77
imp 1500 1842
imp 1843 77
imp 1844 77
imp 929 1845
imp 1846 77
imp 1847 77
all 1848
imp 1849 77
imp 1850 77
all 1851
imp 1852 77
imp 1853 77
all 1854
imp 1855 77
* 210 353
+ 1857 110
* 1858 1858
* 1858 1859
* 1858 1860
s 1861
= 128 1862
imp 1863 77
all 1864
imp 1865 77
v n23
* 210 1867
+ 1868 213
* 5 1869
s 1870
+ 1871 1
= 1872 156
imp 1873 77
all 1874
imp 1875 77
+ 161 1870
= 140 1877
imp 1878 77
all 1879
imp 1880 77
imp 1881 77
imp 1876 1882
imp 1883 77
imp 149 1884
imp 209 1885
all 1886
all 1887
imp 1888 252
imp 1889 77
imp 1890 77
imp 126 1891
imp 1892 77
imp 1893 77
all 1894
imp 1895 77
imp 1896 77
all 1897
imp 1898 77
imp 1899 77
imp 1243 1900
imp 1901 77
imp 1902 77
all 1903
imp 1904 77
imp 1888 321
imp 1906 77
imp 1907 77
imp 126 1908
imp 1909 77
imp 1910 77
all 1911
imp 1912 77
imp 1913 77
all 1914
imp 1915 77
imp 1916 77
imp 1284 1917
imp 1918 77
imp 1919 77
all 1920
imp 1921 77
* 709 342
= 354 1923
imp 1924 77
all 1925
imp 1926 77
* 129 366
+ 1928 205
= 364 1929
+ 710 110
= 377 1931
imp 1932 77
all 1933
imp 1934 77
imp 1935 77
imp 375 1936
imp 1937 77
imp 1938 77
imp 1930 1939
imp 1940 77
imp 1941 77
imp 362 1942
imp 1943 77
= 417 1931
imp 1945 77
all 1946
imp 1947 77
= 423 1931
imp 1949 77
all 1950
imp 1951 77
= 394 1931
imp 1953 77
all 1954
imp 1955 77
= 175 1931
imp 1957 77
all 1958
imp 1959 77
* 1662 205
+ 1961 140
* 1662 1962
+ 1963 87
* 1662 1964
+ 1965 17
= 339 1966
imp 1967 77
imp 1960 1968
imp 1969 77
imp 1970 77
imp 1956 1971
imp 1972 77
imp 1973 77
imp 1952 1974
imp 1975 77
imp 1976 77
imp 1948 1977
imp 1978 77
imp 1979 77
imp 415 1980
imp 1981 77
imp 1982 77
imp 405 1983
imp 1984 77
imp 1985 77
imp 1944 1986
imp 1987 77
imp 1988 77
imp 1927 1989
imp 1990 77
imp 1991 77
imp 352 1992
imp 1993 77
imp 1994 77
imp 346 1995
imp 1996 77
imp 1997 77
imp 1922 1998
imp 1999 77
imp 2000 77
imp 1905 2001
imp 2002 77
imp 2003 77
all 2004
imp 2005 77
imp 2006 77
all 2007
imp 2008 77
imp 2009 77
all 2010
imp 2011 77
imp 2012 77
all 2013
imp 2014 77
imp 2015 77
all 2016
imp 2017 77
imp 2018 77
all 2019
imp 2020 77
imp 2021 77
all 2022
imp 2023 77
imp 2024 77
all 2025
imp 2026 77
imp 2027 77
all 2028
imp 2029 77
imp 2030 77
all 2031
imp 2032 77
imp 204 1900
imp 2034 77
imp 2035 77
all 2036
imp 2037 77
imp 305 1917
imp 2039 77
imp 2040 77
all 2041
imp 2042 77
imp 2043 1998
imp 2044 77
imp 2045 77
imp 2038 2046
imp 2047 77
imp 2048 77
all 2049
imp 2050 77
imp 2051 77
all 2052
imp 2053 77
imp 2054 77
all 2055
imp 2056 77
imp 2057 77
all 2058
imp 2059 77
imp 2060 77
all 2061
imp 2062 77
imp 2063 77
all 2064
imp 2065 77
imp 2066 77
all 2067
imp 2068 77
imp 2069 77
all 2070
imp 2071 77
imp 2072 77
all 2073
imp 2074 77
imp 2075 77
all 2076
imp 2077 77
imp 2078 77
imp 2033 2079
imp 2080 77
imp 2081 77
imp 1866 2082
imp 2083 77
imp 2084 77
imp 929 2085
imp 2086 77
imp 2087 77
all 2088
imp 2089 77
imp 2090 77
all 2091
imp 2092 77
imp 2093 77
all 2094
imp 2095 77
* 210 348
+ 2097 110
* 2098 2098
* 2098 2099
* 2098 2100
s 2101
= 128 2102
imp 2103 77
all 2104
imp 2105 77
v n24
* 210 2107
+ 2108 213
* 5 2109
s 2110
+ 2111 1
= 2112 156
imp 2113 77
all 2114
imp 2115 77
+ 161 2110
= 140 2117
imp 2118 77
all 2119
imp 2120 77
imp 2121 77
imp 2116 2122
imp 2123 77
imp 149 2124
imp 209 2125
all 2126
all 2127
imp 2128 252
imp 2129 77
imp 2130 77
imp 126 2131
imp 2132 77
imp 2133 77
all 2134
imp 2135 77
imp 2136 77
all 2137
imp 2138 77
imp 2139 77
imp 1243 2140
imp 2141 77
imp 2142 77
all 2143
imp 2144 77
imp 2128 321
imp 2146 77
imp 2147 77
imp 126 2148
imp 2149 77
imp 2150 77
all 2151
imp 2152 77
imp 2153 77
all 2154
imp 2155 77
imp 2156 77
imp 1284 2157
imp 2158 77
imp 2159 77
all 2160
imp 2161 77
* 211 342
= 354 2163
imp 2164 77
all 2165
imp 2166 77
* 709 366
+ 2168 205
= 364 2169
+ 212 110
= 377 2171
imp 2172 77
all 2173
imp 2174 77
imp 2175 77
imp 375 2176
imp 2177 77
imp 2178 77
imp 2170 2179
imp 2180 77
imp 2181 77
imp 362 2182
imp 2183 77
= 417 2171
imp 2185 77
all 2186
imp 2187 77
= 423 2171
imp 2189 77
all 2190
imp 2191 77
= 394 2171
imp 2193 77
all 2194
imp 2195 77
= 175 2171
imp 2197 77
all 2198
imp 2199 77
* 1931 205
+ 2201 140
* 1931 2202
+ 2203 87
* 1931 2204
+ 2205 17
= 339 2206
imp 2207 77
imp 2200 2208
imp 2209 77
imp 2210 77
imp 2196 2211
imp 2212 77
imp 2213 77
imp 2192 2214
imp 2215 77
imp 2216 77
imp 2188 2217
imp 2218 77
imp 2219 77
imp 415 2220
imp 2221 77
imp 2222 77
imp 405 2223
imp 2224 77
imp 2225 77
imp 2184 2226
imp 2227 77
imp 2228 77
imp 2167 2229
imp 2230 77
imp 2231 77
imp 352 2232
imp 2233 77
imp 2234 77
imp 346 2235
imp 2236 77
imp 2237 77
imp 2162 2238
imp 2239 77
imp 2240 77
imp 2145 2241
imp 2242 77
imp 2243 77
all 2244
imp 2245 77
imp 2246 77
all 2247
imp 2248 77
imp 2249 77
all 2250
imp 2251 77
imp 2252 77
all 2253
imp 2254 77
imp 2255 77
all 2256
imp 2257 77
imp 2258 77
all 2259
imp 2260 77
imp 2261 77
all 2262
imp 2263 77
imp 2264 77
all 2265
imp 2266 77
imp 2267 77
all 2268
imp 2269 77
imp 2270 77
all 2271
imp 2272 77
imp 204 2140
imp 2274 77
imp 2275 77
all 2276
imp 2277 77
imp 305 2157
imp 2279 77
imp 2280 77
all 2281
imp 2282 77
imp 2283 2238
imp 2284 77
imp 2285 77
imp 2278 2286
imp 2287 77
imp 2288 77
all 2289
imp 2290 77
imp 2291 77
all 2292
imp 2293 77
imp 2294 77
all 2295
imp 2296 77
imp 2297 77
all 2298
imp 2299 77
imp 2300 77
all 2301
imp 2302 77
imp 2303 77
all 2304
imp 2305 77
imp 2306 77
all 2307
imp 2308 77
imp 2309 77
all 2310
imp 2311 77
imp 2312 77
all 2313
imp 2314 77
imp 2315 77
all 2316
imp 2317 77
imp 2318 77
imp 2273 2319
imp 2320 77
imp 2321 77
imp 2106 2322
imp 2323 77
imp 2324 77
imp 929 2325
imp 2326 77
imp 2327 77
all 2328
imp 2329 77
imp 2330 77
all 2331
imp 2332 77
imp 2333 77
all 2334
imp 2335 77
= 423 17
imp 2337 77
all 2338
imp 2339 77
= 128 995
imp 2341 77
all 2342
imp 2343 77
imp 2344 170
all 2345
all 2346
* 1249 5
s 2348
= 175 2349
imp 2350 77
all 2351
imp 2352 77
* 1 2349
+ 2354 87
= 17 2355
imp 2356 77
all 2357
imp 2358 77
imp 2359 77
imp 2353 2360
imp 2361 77
imp 2362 77
imp 2347 2363
imp 2364 77
imp 2365 77
imp 126 2366
imp 2367 77
imp 2368 77
all 2369
imp 2370 77
imp 2371 77
all 2372
imp 2373 77
imp 2374 1900
imp 2375 77
imp 2376 77
all 2377
imp 2378 77
s 995
= 128 2380
imp 2381 77
all 2382
imp 2383 77
imp 2384 170
all 2385
all 2386
s 1249
* 2388 5
s 2389
= 175 2390
imp 2391 77
all 2392
imp 2393 77
* 1 2390
+ 2395 87
= 17 2396
imp 2397 77
all 2398
imp 2399 77
imp 2400 77
imp 2394 2401
imp 2402 77
imp 2403 77
imp 2387 2404
imp 2405 77
imp 2406 77
imp 126 2407
imp 2408 77
imp 2409 77
all 2410
imp 2411 77
imp 2412 77
all 2413
imp 2414 77
imp 2415 1917
imp 2416 77
imp 2417 77
all 2418
imp 2419 77
imp 2420 1998
imp 2421 77
imp 2422 77
imp 2379 2423
imp 2424 77
imp 2425 77
all 2426
imp 2427 77
imp 2428 77
all 2429
imp 2430 77
imp 2431 77
all 2432
imp 2433 77
imp 2434 77
all 2435
imp 2436 77
imp 2437 77
all 2438
imp 2439 77
imp 2440 77
all 2441
imp 2442 77
imp 2443 77
all 2444
imp 2445 77
imp 2446 77
all 2447
imp 2448 77
imp 2449 77
all 2450
imp 2451 77
imp 2452 77
all 2453
imp 2454 77
imp 2455 2079
imp 2456 77
imp 2457 77
imp 1866 2458
imp 2459 77
imp 2460 77
imp 2340 2461
imp 2462 77
imp 2463 77
all 2464
imp 2465 77
imp 2466 77
all 2467
imp 2468 77
spec 2334 17 1188
= 394 87
imp 2471 77
all 2472
imp 2473 77
= 175 1496
imp 2475 77
all 2476
imp 2477 77
= 128 211
imp 2479 77
all 2480
imp 2481 77
imp 2482 170
all 2483
all 2484
* 270 5
s 2486
= 175 2487
imp 2488 77
all 2489
imp 2490 77
* 1 2487
+ 2492 87
= 17 2493
imp 2494 77
all 2495
imp 2496 77
imp 2497 77
imp 2491 2498
imp 2499 77
imp 2500 77
imp 2485 2501
imp 2502 77
imp 2503 77
imp 126 2504
imp 2505 77
imp 2506 77
all 2507
imp 2508 77
imp 2509 77
all 2510
imp 2511 77
imp 2512 1630
imp 2513 77
imp 2514 77
all 2515
imp 2516 77
s 211
= 128 2518
imp 2519 77
all 2520
imp 2521 77
imp 2522 170
all 2523
all 2524
s 270
* 2526 5
s 2527
= 175 2528
imp 2529 77
all 2530
imp 2531 77
* 1 2528
+ 2533 87
= 17 2534
imp 2535 77
all 2536
imp 2537 77
imp 2538 77
imp 2532 2539
imp 2540 77
imp 2541 77
imp 2525 2542
imp 2543 77
imp 2544 77
imp 126 2545
imp 2546 77
imp 2547 77
all 2548
imp 2549 77
imp 2550 77
all 2551
imp 2552 77
imp 2553 1647
imp 2554 77
imp 2555 77
all 2556
imp 2557 77
imp 2558 1729
imp 2559 77
imp 2560 77
imp 2517 2561
imp 2562 77
imp 2563 77
all 2564
imp 2565 77
imp 2566 77
all 2567
imp 2568 77
imp 2569 77
all 2570
imp 2571 77
imp 2572 77
all 2573
imp 2574 77
imp 2575 77
all 2576
imp 2577 77
imp 2578 77
all 2579
imp 2580 77
imp 2581 77
all 2582
imp 2583 77
imp 2584 77
all 2585
imp 2586 77
imp 2587 77
all 2588
imp 2589 77
imp 2590 77
all 2591
imp 2592 77
imp 1838 77
imp 2593 2594
imp 2595 77
imp 2596 77
imp 2478 2597
imp 2598 77
imp 2599 77
imp 2474 2600
imp 2601 77
imp 2602 77
all 2603
imp 2604 77
spec 2467 5 1188
spec 2603 1 1188
mp 929 1188 1188
mp 1352 1188 1188
= 394 1496
imp 2610 77
all 2611
imp 2612 77
* 393 205
s 2614
= 7 2615
imp 2616 77
all 2617
imp 2618 77
* 1 2615
+ 2620 5
= 365 2621
imp 2622 77
all 2623
imp 2624 77
imp 2625 77
imp 2619 2626
imp 2627 77
imp 2628 2593
imp 2613 2629
imp 959 2078
imp 1866 2631
all 2632
spec 2633 17 1188
spec 2630 1 2634
= 25 1348
imp 2636 77
all 2637
imp 2638 77
= 394 5
imp 2640 77
all 2641
imp 2642 77
imp 100 2643
imp 2474 2644
= 423 5
imp 2646 77
all 2647
imp 2648 77
imp 96 2649
imp 2340 2650
all 2651
spec 104 127 1188
spec 2652 5 2653
spec 2645 990 2654
mp 929 2655 1188
= 25 127
imp 2657 77
all 2658
imp 2659 77
= 88 174
imp 2661 77
all 2662
imp 2663 77
= 175 5
imp 2665 77
all 2666
imp 2667 77
imp 2668 100
imp 2664 2669
+ 140 1
= 2671 17
imp 2672 77
all 2673
imp 2674 77
= 2671 5
imp 2676 77
all 2677
imp 2678 77
imp 96 2679
imp 2675 2680
all 2681
spec 104 5 1188
spec 2682 6 2683
spec 2670 990 2684
spec 85 5 1188
mp 2660 2685 2686
mp 1352 2687 1188
mp 2639 2656 2688
mp 1778 2635 2689
mp 1430 2690 1188
mp 1397 1188 2691
imp 1515 1838
imp 2478 2693
spec 2633 5 1188
spec 2694 1 2695
mp 1352 2696 1188
mp 1445 2697 1188
mp 686 2692 2698
intro 2699
mp 1400 2609 2700
intro 2701
mp 1403 2608 2702
intro 2703
mp 1406 2607 2704
intro 2705
mp 2605 2606 2706
intro 2707
mp 2469 2470 2708
intro 2709
intro 2710
mp 1445 1188 1188
intro 2712
intro 2713
mp 1447 1188 2714
intro 2715
dne 2716
mp 1445 2711 2717
intro 2718
mp 1430 1188 1188
intro 2720
intro 2721
mp 1447 1188 2722
intro 2723
dne 2724
mp 1430 2719 2725
intro 2726
mp 1448 1188 1188
intro 2728
intro 2729
mp 1450 1188 2730
intro 2731
dne 2732
mp 1448 2727 2733
intro 2734
intro 2609
intro 2736
mp 1450 1188 2737
intro 2738
dne 2739
mp 1352 2735 2740
intro 2741
mp 1451 1188 1188
intro 2743
intro 2744
mp 1453 1188 2745
intro 2746
dne 2747
mp 1451 2742 2748
intro 2749
intro 2608
intro 2751
mp 1453 1188 2752
intro 2753
dne 2754
mp 929 2750 2755
intro 2756
mp 1454 2757 1188
mp 2336 1188 2758
intro 2759
gen 2760
mp 1456 1188 2761
intro 2762
dne 2763
mp 2096 1188 2764
intro 2765
gen 2766
mp 1459 1188 2767
intro 2768
dne 2769
mp 1856 1188 2770
intro 2771
gen 2772
mp 1462 1793 2773
intro 2774
dne 2775
mp 1415 1188 2776
intro 2777
gen 2778
mp 1166 1188 2779
intro 2780
dne 2781
mp 1342 1188 2782
intro 2783
gen 2784
mp 1169 1208 2785
intro 2786
dne 2787
intro 2788
intro 2789
gen 2790
intro 2791
intro 2792
intro 2793
intro 2794
intro 2795
intro 1188
mp 984 2796 2797
intro 2798
mp 898 2799 2797
intro 2800
mp 884 2801 2797
intro 2802
mp 700 2803 2797
intro 2804
+ 205 1
= 2806 87
imp 2807 77
all 2808
imp 2809 77
+ 140 8
= 2811 17
spec 2808 8 1188
+ 205 18
= 2814 1
= 1 87
+ 140 5
= 1 2817
refl 88
law 2819
subst 2818 88 17 1188 2820
refl 17
law 2822
subst 2816 17 88 2821 2823
= 2814 13
= 1 140
+ 205 17
= 1 2827
refl 2817
law 2829
subst 2828 2817 87 1188 2830
refl 87
law 2832
subst 2826 87 2817 2831 2833
+ 5 140
+ 1 2835
+ 2817 1
+ 2827 5
= 1 2838
= 2838 1
+ 2835 1
+ 17 205
+ 2842 5
= 2843 1
+ 1 140
+ 5 2845
+ 87 8
+ 5 88
= 2847 2848
all 2849
spec 34 5 1188
spec 2850 1 2851
spec 32 140 2852
+ 5 2671
+ 205 5
+ 17 2855
= 2856 25
+ 1 205
= 2806 2858
spec 15 140 1188
spec 2859 1 2860
refl 2854
law 2862
subst 2857 2671 2845 2861 2863
+ 2842 1
+ 17 2806
= 2865 2866
+ 87 5
+ 2868 1
= 2869 2847
all 2870
spec 23 5 1188
spec 2871 140 2872
spec 2867 1 2873
subst 2844 2854 2846 2864 2874
subst 2844 2846 2836 2853 2875
= 2838 13
spec 2859 5 2860
refl 2837
law 2879
subst 2877 2817 2835 2878 2880
subst 2840 2841 2836 2876 2881
subst 2839 2837 2836 2882 2880
+ 140 13
+ 5 17
+ 205 2885
= 2886 1
+ 1 2817
+ 5 2827
= 2889 8
refl 2888
law 2891
subst 2890 2817 2835 2878 2892
+ 205 8
+ 5 2806
= 2894 2895
+ 365 8
+ 365 1
+ 5 2898
= 2897 2899
all 2900
spec 34 140 1188
spec 2901 1 2902
spec 2896 5 2903
subst 2887 2888 2836 2893 2904
= 2814 2806
+ 1 17
= 25 2907
spec 15 5 1188
spec 2908 1 2909
refl 2811
law 2911
subst 2906 8 13 2910 2912
subst 2815 2884 2836 2905 2913
subst 2815 2836 2837 2883 2914
subst 2825 2817 87 2834 2915
subst 2815 88 17 2824 2916
mp 2812 2813 2917
intro 2918
mp 2810 1188 2919
intro 2920
gen 2921
mp 91 1188 2922
intro 2923
dne 2924
mp 2675 1188 2925
intro 2926
gen 2927
mp 91 1188 2928
intro 2929
dne 2930
intro 2931
intro 2932
gen 2933
gen 2934
gen 2935
mp 105 2805 2936
intro 2937
+ 1 39
s 1
= 2939 2940
spec 83 39 1188
+ 5 39
= 2943 1
= 1 6
= 6 1
spec 15 1 1188
spec 14 39 2947
= 1 2943
+ 1 0
s 2950
+ 5 0
s 2952
= 2953 2940
add0 1
law 2955
refl 2951
law 2957
subst 2954 2950 1 2956 2958
addS 1 0
law 2960
subst 2944 2951 2940 2959 2961
refl 2939
law 2963
subst 2949 2939 2940 2962 2964
subst 2946 2939 370 2948 2965
refl 2940
law 2967
subst 2945 2940 370 2966 2968
subst 2944 370 2940 2969 2948
mp 2941 2942 2970
intro 2971
gen 2972
mp 86 2938 2973
intro 2974
= 2950 1
spec 78 0 1188
mp 2976 2977 2956
intro 2978
gen 2979
mp 81 2975 2980
intro 2981
* 57 2940
* 5 2940
* 17 2984
= 2983 2985
imp 72 2986
all 2987
* 47 0
* 1 0
* 5 2990
= 2989 2991
ind 72
* 57 0
= 2994 1
= 0 1
* 5 0
* 17 0
= 2998 58
= 1 2997
mul0 1
law 3001
refl 2990
law 3003
subst 3000 2990 0 3002 3004
refl 2997
law 3006
subst 2999 0 2990 3005 3007
= 1 2998
mul0 5
law 3010
subst 3009 2997 0 3011 3007
subst 2996 2997 2991 3008 3012
mul0 47
law 3014
subst 2995 0 2991 3013 3015
mp 2992 2993 3016
* 87 17
* 3018 6
= 3019 1
+ 70 57
* 3018 5
+ 3022 3018
= 3023 1
+ 71 57
* 87 57
+ 3026 3018
= 3027 1
+ 47 5
* 17 3029
+ 57 17
* 87 3031
* 87 1
= 3032 3033
* 17 6
= 1 3035
mulS 5 1
law 3037
refl 2984
law 3039
subst 3036 2984 3029 3038 3040
refl 3030
law 3042
subst 3034 3029 2984 3041 3043
= 1 3032
+ 57 1
* 87 3046
+ 3026 3033
= 3047 3048
* 140 8
* 140 5
* 140 1
+ 3051 3052
= 3050 3053
all 3054
spec 62 17 1188
spec 3055 47 3056
spec 3049 5 3057
subst 3045 3030 3025 3058 3043
subst 3028 3030 2985 3044 3059
+ 1 3018
= 3023 3061
refl 3021
law 3063
subst 3062 70 71 1188 3064
subst 3024 3025 2985 3060 3065
mulS 57 1
law 3067
subst 3020 3021 2985 3066 3068
intro 3069
gen 3070
mp 2988 3017 3071
gen 3072
gen 3073
mp 75 2982 3074
intro 3075
+ 87 17
* 3077 5
= 3078 1
* 1 18
* 5 3077
= 3081 1
* 1 17
+ 3083 52
* 5 87
* 5 17
+ 3085 3086
= 3087 1
+ 58 52
* 87 5
+ 3090 3086
+ 3090 1
= 3091 3092
spec 54 1 1188
spec 53 5 3094
refl 3089
law 3096
subst 3093 52 47 3095 3097
+ 1 3086
= 3087 3099
spec 53 17 3094
refl 3084
law 3102
subst 3100 3083 58 3101 3103
subst 3088 3089 65 3098 3104
* 5 88
+ 3085 47
= 3106 3107
spec 62 1 1188
spec 61 17 3109
spec 3108 5 3110
subst 3082 3084 65 3105 3111
* 3077 1
* 1 3077
= 3113 3114
spec 54 18 1188
spec 3115 1 3116
subst 3079 3080 65 3112 3117
gen 3118
gen 3119
gen 3120
mp 69 3076 3121
intro 3122
+ 5 2940
* 17 3124
* 17 2940
+ 57 3126
= 3125 3127
imp 60 3128
all 3129
* 5 2950
+ 47 2997
= 3131 3132
ind 60
* 17 2952
= 3135 1
= 57 1
+ 47 0
+ 57 0
= 3139 3046
refl 3138
law 3141
subst 3140 0 2997 3012 3142
= 1 3139
add0 47
law 3145
subst 3144 3138 47 3146 3142
subst 3137 3138 3132 3143 3147
= 3135 58
refl 3131
law 3150
subst 3149 2950 1 2956 3151
subst 3136 47 3132 3148 3152
mp 3133 3134 3153
+ 17 6
* 87 3155
= 3156 1
* 17 9
s 18
* 87 3159
= 3160 1
+ 56 17
* 87 18
+ 3163 87
= 3164 1
+ 59 17
+ 3018 3090
+ 3167 87
= 3168 1
+ 58 17
+ 57 3170
+ 3090 87
+ 3018 3172
+ 3018 1
= 3173 3174
* 87 6
= 1 3176
mulS 17 1
law 3178
refl 3126
law 3180
subst 3177 3126 3170 3179 3181
refl 3171
law 3183
subst 3175 3170 3126 3182 3184
+ 3167 1
+ 3018 3092
= 3186 3187
* 140 87
+ 3189 5
+ 3190 1
+ 3189 8
= 3191 3192
all 3193
spec 23 57 1188
spec 3194 58 3195
spec 3188 17 3196
subst 3169 3171 3127 3185 3197
+ 1 87
= 3164 3199
refl 3162
law 3201
subst 3200 56 59 1188 3202
subst 3165 3166 3127 3198 3203
mulS 17 8
law 3205
subst 3161 3162 3127 3204 3206
= 3156 3033
addS 5 1
law 3209
refl 3125
law 3211
subst 3208 3124 9 3210 3212
subst 3157 3158 3127 3207 3213
intro 3214
gen 3215
mp 3130 3154 3216
gen 3217
gen 3218
mp 63 3123 3219
intro 3220
* 2940 5
= 2984 3222
imp 53 3223
all 3224
= 2990 36
ind 53
= 2997 1
* 0 5
= 1 3229
spec 37 1 1188
refl 36
law 3232
subst 3230 36 0 3231 3233
subst 3228 0 36 3234 3002
mp 3226 3227 3235
= 3035 1
= 3031 1
+ 52 5
* 6 17
= 1 3240
spec 50 1 1188
spec 49 5 3242
refl 3222
law 3244
subst 3241 3222 3239 3243 3245
= 3031 2907
refl 3029
law 3248
subst 3247 47 52 1188 3249
subst 3238 3239 3222 3246 3250
subst 3237 3029 3222 3251 3038
intro 3252
gen 3253
mp 3225 3236 3254
gen 3255
mp 55 3221 3256
intro 3257
* 6 2940
+ 2984 2940
= 3259 3260
imp 49 3261
all 3262
* 2940 0
+ 2990 0
= 3264 3265
ind 49
* 6 0
= 3268 1
+ 2997 0
= 1 3270
add0 2990
law 3272
refl 3265
law 3274
subst 3271 3265 2990 3273 3275
subst 2996 2990 3265 3276 3005
mul0 2940
law 3278
subst 3269 0 3265 3277 3279
mp 3266 3267 3280
* 127 6
= 3282 1
+ 46 6
* 127 5
+ 3285 127
= 3286 1
+ 48 6
+ 57 5
+ 3289 127
= 3290 1
+ 48 5
s 3292
+ 3289 17
s 3294
= 3295 1
+ 3029 1
s 3297
+ 3031 5
s 3299
= 3300 1
+ 3029 2940
+ 3031 6
+ 1 6
= 3303 3304
refl 3302
law 3306
subst 3305 3029 2984 3041 3307
= 1 3303
addS 3029 1
law 3310
subst 3309 3302 3298 3311 3307
subst 3301 3302 3260 3308 3312
= 3295 2940
+ 3289 1
+ 3046 5
= 3315 3316
+ 3018 5
+ 3318 1
+ 3174 5
= 3319 3320
all 3321
spec 29 47 1188
spec 3322 1 3323
spec 3317 5 3324
refl 3293
law 3326
subst 3314 3292 3297 3325 3327
subst 3296 3298 3260 3313 3328
addS 48 5
law 3330
subst 3291 3293 3260 3329 3331
+ 1 127
= 3286 3333
refl 3284
law 3335
subst 3334 46 48 1188 3336
subst 3287 3288 3260 3332 3337
mulS 6 1
law 3339
subst 3283 3284 3260 3338 3340
intro 3341
gen 3342
mp 3263 3281 3343
gen 3344
mp 51 3258 3345
intro 3346
* 39 2940
= 3348 2940
imp 44 3349
all 3350
* 39 0
= 3352 0
ind 44
mul0 39
law 3355
mp 3353 3354 3356
* 39 6
= 3358 1
+ 43 39
+ 112 39
= 3361 1
+ 43 0
s 3363
+ 112 0
s 3365
= 3366 1
s 43
= 113 2940
refl 3368
law 3370
subst 3369 43 1 1188 3371
= 3366 2940
add0 43
law 3374
refl 3364
law 3376
subst 3373 3363 43 3375 3377
subst 3367 3368 2940 3372 3378
addS 43 0
law 3380
subst 3362 3364 2940 3379 3381
mulS 39 1
law 3383
subst 3359 3360 2940 3382 3384
intro 3385
gen 3386
mp 3351 3357 3387
mp 45 3347 3388
intro 3389
* 5 39
= 3391 1
+ 2990 1
+ 2997 5
= 3394 1
spec 3 1 1188
= 3394 13
refl 3393
law 3398
subst 3397 2990 0 3002 3399
subst 3395 2 1 3396 3400
mulS 1 0
law 3402
subst 3392 3393 1 3401 3403
gen 3404
mp 42 3390 3405
intro 3406
* 0 2940
= 3408 0
imp 37 3409
all 3410
* 0 0
= 3412 0
ind 37
mul0 0
law 3415
mp 3413 3414 3416
* 0 6
= 3418 1
+ 36 0
+ 3229 0
= 3421 1
add0 36
law 3423
subst 3422 36 0 1188 3424
mulS 0 1
law 3426
subst 3419 3420 0 3425 3427
intro 3428
gen 3429
mp 3411 3417 3430
mp 38 3407 3431
intro 3432
+ 87 18
= 3434 1
+ 3077 5
= 3436 1
+ 2885 1
+ 17 87
+ 3439 1
+ 17 88
= 3440 3441
spec 2871 17 2872
spec 3442 1 3443
= 3436 13
= 88 3199
spec 15 17 1188
spec 3446 5 3447
refl 19
law 3449
subst 3445 18 2885 3448 3450
subst 3437 3438 31 3444 3451
= 1 3436
+ 3077 1
+ 87 25
= 3454 3455
= 2837 2811
all 3457
spec 23 17 1188
spec 3458 5 3459
spec 3456 1 3460
subst 3453 19 20 3461 3450
subst 3435 19 31 3452 3462
gen 3463
gen 3464
gen 3465
mp 35 3433 3466
intro 3467
+ 17 13
+ 2868 17
= 1 3470
spec 3458 1 3459
spec 2870 5 3472
refl 26
law 3474
subst 3471 26 3469 3473 3475
= 3434 88
refl 20
law 3478
subst 3477 8 13 2910 3479
subst 3435 3469 26 3476 3480
subst 3437 20 26 3481 3461
gen 3482
gen 3483
gen 3484
mp 30 3468 3485
intro 3486
+ 18 2940
+ 17 3124
= 3488 3489
imp 21 3490
all 3491
+ 8 0
+ 5 2950
= 3493 3494
ind 21
+ 18 0
= 3497 1
= 18 25
= 1 2952
refl 2950
law 3501
subst 3500 2950 1 2956 3502
refl 8
law 3504
subst 3499 1 2950 3503 3505
add0 8
law 3507
subst 3498 8 3494 3506 3508
mp 3495 3496 3509
+ 3077 6
= 3511 1
s 19
s 3436
= 3514 1
s 20
s 3434
= 3517 1
+ 17 9
+ 87 3159
= 3520 88
= 1 3155
refl 3124
law 3523
subst 3522 3124 9 3210 3524
refl 3519
law 3526
subst 3521 9 3124 3525 3527
= 1 3520
addS 17 8
law 3530
subst 3529 3519 3516 3531 3527
subst 3518 3519 3489 3528 3532
= 3514 2940
refl 3513
law 3535
subst 3534 19 20 1188 3536
subst 3515 3516 3489 3533 3537
addS 18 1
law 3539
subst 3512 3513 3489 3538 3540
intro 3541
gen 3542
mp 3492 3510 3543
gen 3544
gen 3545
mp 24 3487 3546
intro 3547
+ 2940 5
= 3124 3549
imp 14 3550
all 3551
= 2950 2
ind 14
= 2952 1
+ 0 5
= 1 3556
refl 2
law 3558
subst 3557 2 1 3396 3559
subst 3555 1 2 3560 2956
mp 3553 3554 3561
= 3155 1
= 3159 1
s 13
+ 6 17
= 1 3566
spec 11 1 1188
spec 10 5 3568
refl 3549
law 3570
subst 3567 3549 3565 3569 3571
= 3159 2940
refl 9
law 3574
subst 3573 8 13 1188 3575
subst 3564 3565 3549 3572 3576
subst 3563 9 3549 3577 3210
intro 3578
gen 3579
mp 3552 3562 3580
gen 3581
mp 16 3548 3582
intro 3583
+ 6 2940
s 3124
= 3585 3586
imp 10 3587
all 3588
+ 2940 0
= 3590 2951
ind 10
+ 6 0
= 3593 1
= 6 2940
subst 3595 1 2950 3503 2968
add0 2940
law 3597
subst 3594 2940 2951 3596 3598
mp 3591 3592 3599
+ 127 6
= 3601 1
s 7
+ 127 5
s 3604
= 3605 1
s 9
s 3159
= 3608 2940
refl 3607
law 3610
subst 3609 9 3124 3525 3611
= 3605 2940
refl 3603
law 3614
subst 3613 7 9 1188 3615
subst 3606 3607 3586 3612 3616
addS 6 1
law 3618
subst 3602 3603 3586 3617 3619
intro 3620
gen 3621
mp 3589 3600 3622
gen 3623
mp 12 3584 3624
intro 3625
+ 0 2940
= 3627 2940
imp 3 3628
all 3629
+ 0 0
= 3631 0
ind 3
add0 0
law 3634
mp 3632 3633 3635
+ 0 6
= 3637 1
s 2
s 3556
= 3640 2940
refl 3639
law 3642
subst 3641 2 1 1188 3643
addS 0 1
law 3645
subst 3638 3639 2940 3644 3646
intro 3647
gen 3648
mp 3630 3636 3649
mp 4 3626 3650"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((n0 = (n2 * n2)) → False)) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((∀ n13 : Nat, (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n1) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n1) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n1) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n13) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n3) + n16) = (Nat.succ ((Nat.succ n13) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n13) * n15))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ n1)) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n13) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n4) + n16) = (Nat.succ ((Nat.succ n13) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n13) * n15))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n3) + n13) = n6) → False)) → False) → (((((∀ n13 : Nat, (((n6 + n13) = n4) → False)) → False) → (((((∀ n13 : Nat, (((n5 + n13) = (n0 * n6)) → False)) → False) → (((((((n7 * n8) = 0) → ((((((n5 * n5) + n8) = ((n0 * (n6 * n6)) + n7)) → (((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = (n7 + n8)) → False)) → False) → (((∀ n13 : Nat, ((((Nat.succ (n7 + n8)) + n13) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (n7 + n8)) → False)) → False) → (((((n7 + n8) * n11) + n9) = n5) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (n7 + n8)) → False)) → False) → (((((n7 + n8) * n12) + n10) = n6) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n7) + n13) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → ((n2 = (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * n7) + n8)) + n9)) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((∀ n13 : Nat, (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n1) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n1) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n1) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n13) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n3) + n16) = (Nat.succ ((Nat.succ n13) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n13) * n15))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ n1)) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n13) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n4) + n16) = (Nat.succ ((Nat.succ n13) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n13) * n15))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n3) + n13) = n6) → False)) → False) → (((((∀ n13 : Nat, (((n6 + n13) = n4) → False)) → False) → (((((∀ n13 : Nat, (((n5 + n13) = (n0 * n6)) → False)) → False) → (((((((n7 * n8) = 0) → ((((((n5 * n5) + n8) = ((n0 * (n6 * n6)) + n7)) → (((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = (n7 + n8)) → False)) → False) → (((∀ n13 : Nat, ((((Nat.succ (n7 + n8)) + n13) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (n7 + n8)) → False)) → False) → (((((n7 + n8) * n11) + n9) = n5) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (n7 + n8)) → False)) → False) → (((((n7 + n8) * n12) + n10) = n6) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n7) + n13) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → ((n2 = (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * n7) + n8)) + n9)) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))))) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((∀ n14 : Nat, (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n2) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n2) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n2) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n14) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n4) + n17) = (Nat.succ ((Nat.succ n14) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n14) * n16))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ n2)) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n14) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n5) + n17) = (Nat.succ ((Nat.succ n14) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n14) * n16))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n4) + n14) = n7) → False)) → False) → (((((∀ n14 : Nat, (((n7 + n14) = n5) → False)) → False) → (((((∀ n14 : Nat, (((n6 + n14) = (n0 * n7)) → False)) → False) → (((((((n8 * n9) = 0) → ((((((n6 * n6) + n9) = ((n0 * (n7 * n7)) + n8)) → (((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (n8 + n9)) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ (n8 + n9)) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (n8 + n9)) → False)) → False) → (((((n8 + n9) * n12) + n10) = n6) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (n8 + n9)) → False)) → False) → (((((n8 + n9) * n13) + n11) = n7) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n8) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → ((n3 = (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * n8) + n9)) + n10)) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n1) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((∀ n16 : Nat, (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n4) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ (n20 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n4) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n4) * n18))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n16) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ (n20 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n6) + n19) = (Nat.succ ((Nat.succ n16) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n16) * n18))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ n4)) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ (n20 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n18))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n16) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ (n20 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n7) + n19) = (Nat.succ ((Nat.succ n16) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n16) * n18))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n6) + n16) = n9) → False)) → False) → (((((∀ n16 : Nat, (((n9 + n16) = n7) → False)) → False) → (((((∀ n16 : Nat, (((n8 + n16) = (n0 * n9)) → False)) → False) → (((((((n10 * n11) = 0) → ((((((n8 * n8) + n11) = ((n0 * (n9 * n9)) + n10)) → (((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (n10 + n11)) → False)) → False) → (((∀ n16 : Nat, ((((Nat.succ (n10 + n11)) + n16) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (n10 + n11)) → False)) → False) → (((((n10 + n11) * n14) + n12) = n8) → False)) → False) → (((((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (n10 + n11)) → False)) → False) → (((((n10 + n11) * n15) + n13) = n9) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n10) + n16) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → ((n5 = (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * n10) + n11)) + n12)) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False)))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n2) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n3) → False)) → False))))) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n5) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, ((n0 = (n1 * n1)) → False)) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n2) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) → False)) → False) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((∀ n14 : Nat, (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n1) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n1) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n1) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n14) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n4) + n17) = (Nat.succ ((Nat.succ n14) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n14) * n16))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ n1)) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n14) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n5) + n17) = (Nat.succ ((Nat.succ n14) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n14) * n16))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n4) + n14) = n7) → False)) → False) → (((((∀ n14 : Nat, (((n7 + n14) = n5) → False)) → False) → (((((∀ n14 : Nat, (((n6 + n14) = (n0 * n7)) → False)) → False) → (((((((n8 * n9) = 0) → ((((((n6 * n6) + n9) = ((n0 * (n7 * n7)) + n8)) → (((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (n8 + n9)) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ (n8 + n9)) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (n8 + n9)) → False)) → False) → (((((n8 + n9) * n12) + n10) = n6) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (n8 + n9)) → False)) → False) → (((((n8 + n9) * n13) + n11) = n7) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n8) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → ((n3 = (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * n8) + n9)) + n10)) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((∀ n14 : Nat, (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n2) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n2) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n2) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n14) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n4) + n17) = (Nat.succ ((Nat.succ n14) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n14) * n16))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ n2)) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n14) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n5) + n17) = (Nat.succ ((Nat.succ n14) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n14) * n16))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n4) + n14) = n7) → False)) → False) → (((((∀ n14 : Nat, (((n7 + n14) = n5) → False)) → False) → (((((∀ n14 : Nat, (((n6 + n14) = (n0 * n7)) → False)) → False) → (((((((n8 * n9) = 0) → ((((((n6 * n6) + n9) = ((n0 * (n7 * n7)) + n8)) → (((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (n8 + n9)) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ (n8 + n9)) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (n8 + n9)) → False)) → False) → (((((n8 + n9) * n12) + n10) = n6) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (n8 + n9)) → False)) → False) → (((((n8 + n9) * n13) + n11) = n7) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n8) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → ((n3 = (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * n8) + n9)) + n10)) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∀ n2 : Nat, ((n0 = (n2 * n2)) → False)) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, ((∃ n13 : Nat, ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n1)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n1) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n1) * n15))) + n13)))))))) ∧ (∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n13)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n3) + n16) = (Nat.succ ((Nat.succ n13) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n13) * n15))) + n3)))))))))) ∧ ((∃ n13 : Nat, ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ n1))) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n15))) + n13)))))))) ∧ (∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n13)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n4) + n16) = (Nat.succ ((Nat.succ n13) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n13) * n15))) + n4)))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n3) + n13) = n6)) ∧ ((∃ n13 : Nat, ((n6 + n13) = n4)) ∧ ((∃ n13 : Nat, ((n5 + n13) = (n0 * n6))) ∧ ((((n7 * n8) = 0) ∧ ((((n5 * n5) + n8) = ((n0 * (n6 * n6)) + n7)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = (n7 + n8))) ∧ (∃ n13 : Nat, (((Nat.succ (n7 + n8)) + n13) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) ∧ (((∃ n13 : Nat, (((Nat.succ n9) + n13) = (n7 + n8))) ∧ ((((n7 + n8) * n11) + n9) = n5)) ∧ (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (n7 + n8))) ∧ ((((n7 + n8) * n12) + n10) = n6)) ∧ ((∃ n13 : Nat, (((Nat.succ n7) + n13) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) ∧ (n2 = (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * n7) + n8)) + n9)) + n10))))))))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, ((∃ n13 : Nat, ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n1)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n1) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n1) * n15))) + n13)))))))) ∧ (∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n13)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n3) + n16) = (Nat.succ ((Nat.succ n13) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n13) * n15))) + n3)))))))))) ∧ ((∃ n13 : Nat, ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ n1))) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n15))) + n13)))))))) ∧ (∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n13)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n4) + n16) = (Nat.succ ((Nat.succ n13) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n13) * n15))) + n4)))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n3) + n13) = n6)) ∧ ((∃ n13 : Nat, ((n6 + n13) = n4)) ∧ ((∃ n13 : Nat, ((n5 + n13) = (n0 * n6))) ∧ ((((n7 * n8) = 0) ∧ ((((n5 * n5) + n8) = ((n0 * (n6 * n6)) + n7)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = (n7 + n8))) ∧ (∃ n13 : Nat, (((Nat.succ (n7 + n8)) + n13) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) ∧ (((∃ n13 : Nat, (((Nat.succ n9) + n13) = (n7 + n8))) ∧ ((((n7 + n8) * n11) + n9) = n5)) ∧ (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (n7 + n8))) ∧ ((((n7 + n8) * n12) + n10) = n6)) ∧ ((∃ n13 : Nat, (((Nat.succ n7) + n13) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) ∧ (n2 = (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * n7) + n8)) + n9)) + n10)))))))))))))))))))))))) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, ((∃ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n2)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n2) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n2) * n16))) + n14)))))))) ∧ (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n14)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n4) + n17) = (Nat.succ ((Nat.succ n14) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n14) * n16))) + n4)))))))))) ∧ ((∃ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ n2))) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n16))) + n14)))))))) ∧ (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n14)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n5) + n17) = (Nat.succ ((Nat.succ n14) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n14) * n16))) + n5)))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n4) + n14) = n7)) ∧ ((∃ n14 : Nat, ((n7 + n14) = n5)) ∧ ((∃ n14 : Nat, ((n6 + n14) = (n0 * n7))) ∧ ((((n8 * n9) = 0) ∧ ((((n6 * n6) + n9) = ((n0 * (n7 * n7)) + n8)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = (n8 + n9))) ∧ (∃ n14 : Nat, (((Nat.succ (n8 + n9)) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) ∧ (((∃ n14 : Nat, (((Nat.succ n10) + n14) = (n8 + n9))) ∧ ((((n8 + n9) * n12) + n10) = n6)) ∧ (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (n8 + n9))) ∧ ((((n8 + n9) * n13) + n11) = n7)) ∧ ((∃ n14 : Nat, (((Nat.succ n8) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) ∧ (n3 = (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * n8) + n9)) + n10)) + n11))))))))))))))))))))))))))) → (∃ n2 : Nat, (∃ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n1)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, ((∃ n16 : Nat, ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n4)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ (n20 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n4) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n4) * n18))) + n16)))))))) ∧ (∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n16)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ (n20 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n6) + n19) = (Nat.succ ((Nat.succ n16) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n16) * n18))) + n6)))))))))) ∧ ((∃ n16 : Nat, ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ n4))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ (n20 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n18))) + n16)))))))) ∧ (∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n16)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ (n20 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n7) + n19) = (Nat.succ ((Nat.succ n16) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n16) * n18))) + n7)))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n6) + n16) = n9)) ∧ ((∃ n16 : Nat, ((n9 + n16) = n7)) ∧ ((∃ n16 : Nat, ((n8 + n16) = (n0 * n9))) ∧ ((((n10 * n11) = 0) ∧ ((((n8 * n8) + n11) = ((n0 * (n9 * n9)) + n10)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = (n10 + n11))) ∧ (∃ n16 : Nat, (((Nat.succ (n10 + n11)) + n16) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) ∧ (((∃ n16 : Nat, (((Nat.succ n12) + n16) = (n10 + n11))) ∧ ((((n10 + n11) * n14) + n12) = n8)) ∧ (((∃ n16 : Nat, (((Nat.succ n13) + n16) = (n10 + n11))) ∧ ((((n10 + n11) * n15) + n13) = n9)) ∧ ((∃ n16 : Nat, (((Nat.succ n10) + n16) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) ∧ ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) ∧ ((∃ n16 : Nat, (((Nat.succ n12) + n16) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) ∧ (n5 = (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * n10) + n11)) + n12)) + n13))))))))))))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n2)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (∃ n6 : Nat, (((Nat.succ n5) + n6) = n3)))))) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n5)) ∧ ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) ∧ (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) ∧ ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))))))))))))))) → (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → ((∀ n1 : Nat, ((n0 = (n1 * n1)) → False)) → (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n1) + n4) = n2)) ∧ ((∃ n4 : Nat, (((Nat.succ n2) + n4) = (Nat.succ ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, ((∃ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n1)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n1) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n1) * n16))) + n14)))))))) ∧ (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n14)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n4) + n17) = (Nat.succ ((Nat.succ n14) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n14) * n16))) + n4)))))))))) ∧ ((∃ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ n1))) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n16))) + n14)))))))) ∧ (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n14)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n5) + n17) = (Nat.succ ((Nat.succ n14) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n14) * n16))) + n5)))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n4) + n14) = n7)) ∧ ((∃ n14 : Nat, ((n7 + n14) = n5)) ∧ ((∃ n14 : Nat, ((n6 + n14) = (n0 * n7))) ∧ ((((n8 * n9) = 0) ∧ ((((n6 * n6) + n9) = ((n0 * (n7 * n7)) + n8)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = (n8 + n9))) ∧ (∃ n14 : Nat, (((Nat.succ (n8 + n9)) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) ∧ (((∃ n14 : Nat, (((Nat.succ n10) + n14) = (n8 + n9))) ∧ ((((n8 + n9) * n12) + n10) = n6)) ∧ (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (n8 + n9))) ∧ ((((n8 + n9) * n13) + n11) = n7)) ∧ ((∃ n14 : Nat, (((Nat.succ n8) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) ∧ (n3 = (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * n8) + n9)) + n10)) + n11)))))))))))))))))))))))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, ((∃ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n2)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n2) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n2) * n16))) + n14)))))))) ∧ (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n14)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n4) + n17) = (Nat.succ ((Nat.succ n14) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n14) * n16))) + n4)))))))))) ∧ ((∃ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ n2))) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n16))) + n14)))))))) ∧ (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n14)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n5) + n17) = (Nat.succ ((Nat.succ n14) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n14) * n16))) + n5)))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n4) + n14) = n7)) ∧ ((∃ n14 : Nat, ((n7 + n14) = n5)) ∧ ((∃ n14 : Nat, ((n6 + n14) = (n0 * n7))) ∧ ((((n8 * n9) = 0) ∧ ((((n6 * n6) + n9) = ((n0 * (n7 * n7)) + n8)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = (n8 + n9))) ∧ (∃ n14 : Nat, (((Nat.succ (n8 + n9)) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) ∧ (((∃ n14 : Nat, (((Nat.succ n10) + n14) = (n8 + n9))) ∧ ((((n8 + n9) * n12) + n10) = n6)) ∧ (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (n8 + n9))) ∧ ((((n8 + n9) * n13) + n11) = n7)) ∧ ((∃ n14 : Nat, (((Nat.succ n8) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) ∧ (n3 = (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * n8) + n9)) + n10)) + n11))))))))))))))))))))))))))))))))))))) :=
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
